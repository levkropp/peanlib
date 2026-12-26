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
+ 0 0
s 10
+ 11 2
+ 4 4
= 12 13
imp 14 6
all 15
imp 16 6
imp 9 17
all 18
all 19
z
s 21
+ 10 22
s 23
+ 24 2
= 25 13
imp 26 6
all 27
imp 28 6
imp 9 29
all 30
all 31
+ 4 2
= 33 0
s 4
+ 35 2
v n3
+ 37 37
= 36 38
imp 39 6
all 40
imp 41 6
= 3 37
imp 43 6
all 44
imp 45 6
imp 42 46
imp 34 47
all 48
all 49
all 50
= 4 21
= 2 0
imp 52 53
+ 22 2
= 55 37
imp 56 6
all 57
imp 58 6
* 37 2
+ 60 0
= 61 4
imp 62 6
all 63
imp 64 6
imp 65 6
imp 46 66
imp 67 6
imp 59 68
imp 69 6
imp 54 70
imp 71 6
= 36 37
imp 73 6
all 74
imp 75 6
imp 76 53
imp 72 77
all 78
all 79
all 80
= 37 21
= 0 4
imp 82 83
v n4
= 55 85
imp 86 6
all 87
imp 88 6
= 36 85
imp 90 6
all 91
imp 92 6
* 85 2
+ 94 4
= 95 37
imp 96 6
all 97
imp 98 6
imp 99 6
imp 93 100
imp 101 6
imp 89 102
imp 103 6
imp 84 104
imp 105 6
+ 37 2
= 107 4
= 3 85
imp 109 6
all 110
imp 111 6
= 0 2
imp 112 113
imp 108 114
imp 106 115
all 116
all 117
all 118
all 119
= 85 21
= 4 37
imp 121 122
v n5
= 55 124
imp 125 6
all 126
imp 127 6
s 37
+ 129 2
= 130 124
imp 131 6
all 132
imp 133 6
* 124 2
+ 135 37
= 136 85
imp 137 6
all 138
imp 139 6
imp 140 6
imp 134 141
imp 142 6
imp 128 143
imp 144 6
imp 123 145
imp 146 6
= 0 22
imp 121 148
= 36 124
imp 150 6
all 151
imp 152 6
+ 135 4
= 154 22
imp 155 6
all 156
imp 157 6
imp 158 6
imp 153 159
imp 160 6
imp 128 161
imp 162 6
imp 149 163
imp 164 6
+ 4 0
= 2 166
imp 121 167
= 3 124
imp 169 6
all 170
imp 171 6
+ 135 0
+ 37 4
= 173 174
imp 175 6
all 176
imp 177 6
imp 178 6
imp 172 179
imp 180 6
imp 128 181
imp 182 6
imp 168 183
imp 184 6
v n6
* 186 0
+ 4 187
+ 124 22
* 186 2
+ 189 190
= 188 191
imp 192 6
all 193
imp 194 6
imp 195 6
all 196
imp 197 6
imp 185 198
imp 165 199
imp 147 200
all 201
all 202
all 203
all 204
all 205
imp 206 6
imp 120 207
imp 208 6
imp 209 6
imp 81 210
imp 211 6
imp 212 6
imp 51 213
imp 214 6
imp 215 6
imp 32 216
imp 217 6
imp 218 6
imp 20 219
imp 220 6"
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
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 161 8
imp 175 95
all 176
imp 177 95
imp 105 95
imp 178 179
all 180
all 181
= 0 1
imp 183 95
s 0
= 8 185
imp 186 95
all 187
imp 188 95
imp 184 189
all 190
imp 109 95
= 11 20
imp 193 95
all 194
imp 195 95
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
imp 196 105
imp 109 204
all 205
all 206
= 10 20
imp 208 95
all 209
imp 210 95
imp 192 211
all 212
all 213
= 113 8
= 20 0
+ 113 20
= 217 11
imp 216 218
imp 215 219
all 220
all 221
all 222
all 223
+ 57 0
= 185 225
all 226
* 1 20
+ 228 0
= 8 229
imp 105 230
all 231
all 232
all 233
* 113 20
= 235 65
imp 216 236
imp 215 237
all 238
all 239
all 240
all 241
v n5
* 243 128
= 244 20
* 243 113
= 246 8
* 128 0
+ 248 113
* 243 249
+ 76 8
= 250 251
imp 247 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
v n6
+ 261 243
= 262 20
+ 128 113
= 264 8
* 261 0
+ 266 128
* 243 0
+ 268 113
+ 267 269
= 270 251
imp 265 271
imp 263 272
all 273
all 274
all 275
all 276
all 277
all 278
all 279
= 225 8
imp 281 95
all 282
imp 283 95
imp 284 189
all 285
s 128
+ 287 0
s 243
= 288 289
imp 290 95
all 291
imp 292 95
* 287 8
+ 294 113
= 295 243
* 287 0
+ 297 20
= 298 243
imp 299 196
imp 296 300
imp 293 301
all 302
all 303
all 304
all 305
all 306
all 307
s 113
+ 309 0
= 310 243
imp 311 95
all 312
imp 313 95
* 128 113
+ 315 20
= 316 243
imp 317 95
imp 314 318
imp 319 95
= 10 243
imp 321 95
all 322
imp 323 95
* 128 8
+ 325 0
= 326 243
imp 327 95
imp 324 328
imp 329 95
imp 216 95
imp 215 331
imp 332 95
imp 330 333
imp 320 334
all 335
all 336
all 337
all 338
all 339
all 340
= 20 1
= 8 113
imp 342 343
= 225 113
imp 345 95
all 346
imp 347 95
= 161 113
imp 349 95
all 350
imp 351 95
* 113 0
+ 353 20
= 354 128
imp 355 95
all 356
imp 357 95
imp 358 95
imp 352 359
imp 360 95
imp 348 361
imp 362 95
imp 344 363
imp 364 95
= 0 113
imp 342 366
= 10 113
imp 368 95
all 369
imp 370 95
+ 353 8
= 372 128
imp 373 95
all 374
imp 375 95
imp 376 95
imp 371 377
imp 378 95
imp 348 379
imp 380 95
imp 367 381
imp 382 95
imp 383 105
imp 365 384
all 385
all 386
all 387
all 388
* 243 8
+ 128 390
+ 113 268
= 391 392
imp 393 95
all 394
imp 395 95
imp 396 95
all 397
imp 398 95
+ 113 390
+ 20 268
= 400 401
imp 402 95
all 403
imp 404 95
imp 405 95
all 406
imp 407 95
= 391 401
imp 409 95
all 410
imp 411 95
imp 412 95
all 413
imp 414 95
imp 408 415
imp 399 416
all 417
all 418
all 419
all 420
= 225 9
imp 422 95
all 423
imp 424 95
all 425
= 10 309
imp 427 95
all 428
imp 429 95
* 309 0
+ 431 8
= 432 20
imp 433 95
all 434
imp 435 95
imp 436 95
imp 430 437
imp 438 95
imp 439 95
all 440
imp 441 95
all 442
all 443
+ 75 0
= 445 113
imp 446 95
imp 371 447
imp 448 95
imp 449 95
all 450
imp 451 95
imp 452 95
all 453
imp 454 95
imp 284 455
all 456
all 457
= 8 1
imp 342 459
= 10 128
imp 461 95
all 462
imp 463 95
+ 235 0
= 465 128
imp 466 95
imp 464 467
imp 468 95
imp 469 95
all 470
imp 471 95
imp 348 472
imp 473 95
imp 460 474
imp 475 95
imp 449 476
all 477
all 478
all 479
all 480
imp 459 183
= 225 20
imp 483 95
all 484
imp 485 95
imp 486 452
imp 487 95
imp 482 488
imp 489 95
imp 490 95
all 491
imp 492 95
all 493
all 494
imp 383 449
imp 476 496
imp 348 497
all 498
all 499
all 500
all 501
imp 383 446
imp 476 503
all 504
all 505
all 506
all 507
= 0 20
imp 459 509
= 251 113
imp 511 95
all 512
imp 513 95
imp 514 95
imp 211 515
imp 516 95
imp 486 517
imp 518 95
imp 510 519
imp 520 95
+ 20 149
+ 128 353
= 522 523
imp 524 95
all 525
imp 526 95
imp 527 95
all 528
imp 529 95
imp 521 530
all 531
all 532
all 533
+ 134 390
+ 217 268
= 535 536
imp 537 95
all 538
imp 539 95
imp 540 95
all 541
imp 542 95
imp 399 543
all 544
all 545
all 546
all 547
+ 20 128
+ 549 390
+ 20 113
+ 551 268
= 550 552
imp 553 95
all 554
imp 555 95
imp 556 95
all 557
imp 558 95
imp 399 559
all 560
all 561
all 562
all 563
* 261 8
+ 243 565
+ 128 266
= 566 567
imp 568 95
all 569
imp 570 95
imp 571 95
all 572
imp 573 95
+ 113 565
+ 20 266
= 575 576
imp 577 95
all 578
imp 579 95
imp 580 95
all 581
imp 582 95
+ 243 113
+ 584 565
+ 134 266
= 585 586
imp 587 95
all 588
imp 589 95
imp 590 95
all 591
imp 592 95
imp 583 593
imp 574 594
all 595
all 596
all 597
all 598
all 599
+ 8 8
+ 601 57
s 602
+ 603 0
+ 20 20
= 604 605
imp 606 95
all 607
imp 608 95
imp 211 609
all 610
all 611
+ 113 113
= 161 613
imp 614 95
all 615
imp 616 95
imp 617 371
imp 106 618
all 619
all 620
all 621
= 0 8
imp 342 623
= 372 20
imp 625 95
all 626
imp 627 95
imp 628 95
imp 371 629
imp 630 95
imp 348 631
imp 632 95
imp 624 633
imp 634 95
imp 352 623
imp 635 636
all 637
all 638
all 639
= 113 1
= 8 20
imp 641 642
= 225 128
imp 644 95
all 645
imp 646 95
= 161 128
imp 648 95
all 649
imp 650 95
+ 248 20
= 652 113
imp 653 95
all 654
imp 655 95
imp 656 95
imp 651 657
imp 658 95
imp 647 659
imp 660 95
imp 643 661
imp 662 95
imp 464 105
imp 115 664
imp 663 665
all 666
all 667
all 668
all 669
= 128 1
= 20 113
imp 671 672
= 225 243
imp 674 95
all 675
imp 676 95
= 269 128
imp 678 95
all 679
imp 680 95
imp 681 95
imp 314 682
imp 683 95
imp 677 684
imp 685 95
imp 673 686
imp 687 95
= 8 57
imp 671 689
= 161 243
imp 691 95
all 692
imp 693 95
+ 268 20
= 695 57
imp 696 95
all 697
imp 698 95
imp 699 95
imp 694 700
imp 701 95
imp 677 702
imp 703 95
imp 690 704
imp 705 95
= 0 21
imp 671 707
+ 268 8
= 709 217
imp 710 95
all 711
imp 712 95
imp 713 95
imp 324 714
imp 715 95
imp 677 716
imp 717 95
imp 708 718
imp 719 95
+ 20 565
+ 243 57
+ 722 266
= 721 723
imp 724 95
all 725
imp 726 95
imp 727 95
all 728
imp 729 95
imp 720 730
imp 706 731
imp 688 732
all 733
all 734
all 735
all 736
all 737
imp 738 95
imp 670 739
imp 740 95
imp 741 95
imp 640 742
imp 743 95
imp 744 95
imp 622 745
imp 746 95
imp 747 95
imp 612 748
imp 749 95
s 601
+ 751 0
= 752 605
imp 753 95
all 754
imp 755 95
imp 211 756
all 757
all 758
hyp
+ 605 0
= 761 601
imp 762 95
all 763
imp 764 95
imp 765 95
+ 613 0
= 767 8
imp 768 95
all 769
imp 770 95
imp 771 95
= 10 613
imp 773 95
all 774
imp 775 95
imp 772 776
+ 0 0
spec 213 601 760
spec 777 778 779
s 57
* 20 781
+ 782 601
s 783
+ 784 0
= 785 783
imp 786 95
all 787
imp 788 95
* 8 781
+ 790 778
spec 173 791 760
* 9 781
+ 793 605
+ 794 0
= 795 783
imp 796 95
all 797
imp 798 95
= 785 794
imp 800 95
all 801
imp 802 95
* 113 781
+ 804 605
s 805
+ 806 0
* 160 781
+ 808 613
= 807 809
imp 810 95
all 811
imp 812 95
+ 809 0
= 814 8
imp 815 95
all 816
imp 817 95
= 807 8
imp 819 95
all 820
imp 821 95
imp 818 822
imp 813 823
* 128 781
+ 825 613
s 826
+ 827 0
= 828 20
imp 829 95
all 830
imp 831 95
= 828 8
imp 833 95
all 834
imp 835 95
imp 109 836
imp 832 837
all 838
* 185 781
+ 840 601
s 791
spec 126 842 760
spec 839 841 843
spec 824 791 844
+ 842 57
= 846 841
spec 801 57 760
+ 784 57
= 849 0
* 781 0
* 781 8
+ 852 781
+ 851 853
= 0 794
= 794 0
* 1 8
+ 857 781
+ 851 858
+ 852 1
+ 54 860
+ 859 861
+ 858 860
= 863 853
+ 781 1
= 865 781
+ 228 781
* 781 20
+ 868 1
+ 867 869
+ 868 781
= 870 871
+ 851 867
+ 54 869
+ 873 874
+ 851 871
= 875 876
imp 872 877
imp 866 878
* 1 113
+ 880 781
* 781 113
+ 882 1
+ 881 883
= 884 8
+ 851 881
+ 54 883
+ 886 887
+ 851 8
= 888 889
imp 885 890
imp 866 891
all 892
= 865 20
* 1 128
+ 895 781
* 781 128
+ 897 1
+ 896 898
= 899 8
+ 851 896
+ 54 898
+ 901 902
= 903 251
imp 900 904
imp 894 905
all 906
all 907
* 1 243
+ 909 781
+ 910 113
= 911 8
+ 851 910
+ 54 113
+ 913 914
= 915 251
imp 912 916
imp 894 917
all 918
all 919
all 920
+ 851 128
+ 922 914
= 923 251
imp 265 924
imp 894 925
all 926
all 927
all 928
all 929
+ 781 243
= 931 20
+ 922 269
= 933 251
imp 265 934
imp 932 935
all 936
all 937
all 938
all 939
all 940
spec 279 781 760
spec 941 1 942
spec 930 858 943
spec 921 860 944
spec 908 781 945
spec 893 853 946
spec 879 0 947
spec 3 781 760
mp 866 948 949
+ 1 781
= 951 781
+ 54 781
+ 851 1
+ 953 954
+ 851 781
= 955 956
imp 866 957
imp 952 958
= 865 8
= 955 889
imp 960 961
imp 952 962
all 963
= 951 20
= 955 251
imp 960 966
imp 965 967
all 968
all 969
+ 781 113
= 971 8
+ 851 113
+ 953 973
= 974 251
imp 972 975
imp 965 976
all 977
all 978
all 979
+ 54 128
+ 981 973
= 982 251
imp 265 983
imp 965 984
all 985
all 986
all 987
all 988
+ 1 243
= 990 20
+ 981 269
= 992 251
imp 265 993
imp 991 994
all 995
all 996
all 997
all 998
all 999
spec 279 1 760
spec 1000 781 1001
spec 989 781 1002
spec 980 1 1003
spec 970 781 1004
spec 964 781 1005
spec 959 8 1006
spec 6 781 760
mp 952 1007 1008
mp 866 1009 949
mp 864 950 1010
= 601 861
= 840 859
+ 852 867
= 793 1014
= 605 0
+ 1014 0
= 794 1017
imp 1016 1018
imp 1015 1019
= 808 8
= 613 0
= 809 11
imp 1022 1023
imp 1021 1024
all 1025
* 309 781
= 1027 8
+ 1027 20
= 1029 11
imp 216 1030
imp 1028 1031
all 1032
all 1033
spec 223 840 760
spec 1034 601 1035
spec 1026 859 1036
spec 1020 861 1037
= 793 0
* 781 185
* 781 9
= 1041 0
+ 857 57
+ 61 1043
* 781 1044
* 781 1043
= 1046 858
* 781 57
= 1048 781
+ 228 57
* 781 1050
= 1051 867
+ 61 1050
* 781 1053
= 1054 873
imp 1052 1055
imp 1049 1056
+ 880 57
* 781 1058
= 1059 8
+ 61 1058
* 781 1061
= 1062 889
imp 1060 1063
imp 1049 1064
all 1065
= 1048 20
+ 895 57
* 781 1068
= 1069 8
+ 61 1068
* 781 1071
= 1072 251
imp 1070 1073
imp 1067 1074
all 1075
all 1076
= 882 8
+ 61 113
* 781 1079
= 1080 251
imp 1078 1081
imp 1067 1082
all 1083
all 1084
all 1085
= 897 20
* 781 249
= 1088 251
imp 1078 1089
imp 1087 1090
all 1091
all 1092
all 1093
all 1094
spec 259 781 760
spec 1095 57 1096
spec 1086 1043 1097
spec 1077 781 1098
spec 1066 858 1099
spec 1057 0 1100
spec 59 781 760
mp 1049 1101 1102
* 781 1
= 1104 1
+ 54 57
* 781 1106
= 1107 953
imp 1049 1108
imp 1105 1109
= 1048 8
+ 54 8
= 1107 1112
imp 1111 1113
imp 1105 1114
all 1115
= 1104 20
= 1107 251
imp 1111 1118
imp 1117 1119
all 1120
all 1121
* 781 914
= 1123 251
imp 1078 1124
imp 1117 1125
all 1126
all 1127
all 1128
spec 1095 1 1096
spec 1129 57 1130
spec 1122 1 1131
spec 1116 781 1132
spec 1110 8 1133
spec 52 781 760
mp 1105 1134 1135
mp 1049 1136 1102
mp 1047 1103 1137
= 185 1044
= 781 781
= 9 0
= 1041 851
imp 1141 1142
imp 1140 1143
= 781 8
= 160 0
* 781 160
= 1147 65
imp 1146 1148
imp 1145 1149
all 1150
= 868 65
imp 216 1152
imp 1145 1153
all 1154
all 1155
spec 241 781 760
spec 1156 185 1157
spec 1151 781 1158
spec 1144 1044 1159
refl 781
law 1161
mp 1140 1160 1162
+ 57 8
= 1164 0
+ 54 1043
+ 857 1
+ 61 1167
+ 1166 1168
+ 1043 1167
= 1170 1043
+ 1 57
= 1172 57
+ 228 1
+ 1050 1174
= 1175 1050
+ 54 1050
+ 61 1174
+ 1177 1178
= 1179 1053
imp 1176 1180
imp 1173 1181
+ 880 1
+ 1058 1183
= 1184 8
+ 54 1058
+ 61 1183
+ 1186 1187
+ 61 8
= 1188 1189
imp 1185 1190
imp 1173 1191
all 1192
= 1172 20
+ 895 1
+ 1068 1195
= 1196 8
+ 54 1068
+ 61 1195
+ 1198 1199
= 1200 251
imp 1197 1201
imp 1194 1202
all 1203
all 1204
+ 909 57
+ 1206 113
= 1207 8
+ 54 1206
+ 1209 1079
= 1210 251
imp 1208 1211
imp 1194 1212
all 1213
all 1214
all 1215
+ 981 1079
= 1217 251
imp 265 1218
imp 1194 1219
all 1220
all 1221
all 1222
all 1223
spec 1000 57 1001
spec 1224 1043 1225
spec 1216 1167 1226
spec 1205 57 1227
spec 1193 1043 1228
spec 1182 0 1229
spec 6 57 760
mp 1173 1230 1231
+ 57 1
= 1233 57
+ 1 1
= 1235 1
+ 54 1
+ 1106 1237
= 1238 1106
imp 1234 1239
imp 1236 1240
= 1233 8
= 1238 1112
imp 1242 1243
imp 1236 1244
all 1245
= 1235 20
= 1238 251
imp 1242 1248
imp 1247 1249
all 1250
all 1251
+ 57 113
= 1253 8
+ 1106 914
= 1255 251
imp 1254 1256
imp 1247 1257
all 1258
all 1259
all 1260
+ 981 914
= 1262 251
imp 265 1263
imp 1247 1264
all 1265
all 1266
all 1267
all 1268
spec 1000 1 1001
spec 1269 57 1270
spec 1261 1 1271
spec 1252 1 1272
spec 1246 57 1273
spec 1241 8 1274
spec 3 1 760
mp 1236 1275 1276
spec 3 57 760
mp 1234 1277 1278
mp 1171 1232 1279
= 0 1168
= 57 1166
+ 857 1050
= 57 1283
+ 1283 0
= 1164 1285
imp 105 1286
imp 1284 1287
= 57 8
+ 57 20
= 1290 11
imp 216 1291
imp 1289 1292
all 1293
all 1294
spec 223 57 760
spec 1295 0 1296
spec 1294 1166 1297
spec 1288 1168 1298
= 57 1043
= 57 0
+ 857 0
= 57 1302
imp 1301 1303
spec 233 0 760
spec 232 57 1305
spec 1304 1043 1306
= 57 57
= 57 229
imp 1301 1309
+ 880 0
= 8 1311
imp 105 1312
all 1313
spec 233 8 760
spec 1314 57 1315
spec 1310 57 1316
refl 57
law 1318
mp 1308 1317 1319
mp 1300 1307 1320
mp 1282 1299 1321
* 57 8
+ 1323 1174
= 0 1324
= 1324 0
add0 0
law 1327
+ 0 1167
+ 8 1174
= 1330 11
= 1174 0
add0 1
law 1333
= 1174 2
spec 55 8 760
refl 1167
law 1337
subst 1335 857 1 1336 1338
subst 1332 1235 1 1334 1339
refl 1329
law 1341
subst 1331 1167 1 1340 1342
+ 0 1174
= 1324 1344
spec 62 0 760
refl 1168
law 1347
subst 1345 61 0 1346 1348
subst 1326 1329 2 1343 1349
subst 1326 2 0 1328 1350
subst 1325 1168 0 1351 1348
mp 1281 1322 1352
subst 1165 1169 1044 1280 1353
spec 226 0 760
subst 1141 225 1044 1354 1355
mp 1139 1163 1356
subst 1042 1045 859 1138 1357
* 0 9
= 64 1359
spec 72 185 760
spec 1360 781 1361
subst 1039 1040 859 1358 1362
mp 1013 1038 1363
+ 1323 1
+ 54 1365
+ 1366 1366
+ 1365 1365
= 1368 860
* 57 20
+ 1370 1
+ 1371 1371
= 1372 869
+ 54 1371
+ 1374 1374
= 1375 874
imp 1373 1376
imp 1236 1377
* 57 113
+ 1379 1
+ 1380 1380
= 1381 8
+ 54 1380
+ 1383 1383
= 1384 1112
imp 1382 1385
imp 1236 1386
all 1387
* 57 128
+ 1389 1
+ 1390 1390
= 1391 8
+ 54 1390
+ 1393 1393
= 1394 251
imp 1392 1395
imp 1247 1396
all 1397
all 1398
* 57 243
+ 1400 1
+ 1401 113
= 1402 8
+ 54 1401
+ 1404 914
= 1405 251
imp 1403 1406
imp 1247 1407
all 1408
all 1409
all 1410
spec 1269 1365 1270
spec 1411 1365 1412
spec 1399 1 1413
spec 1388 860 1414
spec 1378 0 1415
mp 1236 1416 1276
+ 57 57
= 1418 781
+ 61 1
+ 1420 1420
= 1421 954
imp 1236 1422
imp 1419 1423
= 1235 8
= 1421 889
imp 1425 1426
imp 1419 1427
all 1428
= 1418 20
= 1421 251
imp 1425 1431
imp 1430 1432
all 1433
all 1434
+ 1 113
= 1436 8
+ 1420 1079
= 1438 251
imp 1437 1439
imp 1430 1440
all 1441
all 1442
all 1443
+ 61 128
+ 1445 1079
= 1446 251
imp 265 1447
imp 1430 1448
all 1449
all 1450
all 1451
all 1452
+ 57 243
= 1454 20
+ 1445 269
= 1456 251
imp 265 1457
imp 1455 1458
all 1459
all 1460
all 1461
all 1462
all 1463
spec 279 57 760
spec 1464 57 1465
spec 1453 1 1466
spec 1444 1 1467
spec 1435 781 1468
spec 1429 1 1469
spec 1424 8 1470
= 1418 0
s 1233
= 1473 185
refl 1473
law 1475
subst 1474 1233 57 1278 1476
addS 57 1
law 1478
subst 1472 1473 781 1477 1479
mp 1419 1471 1480
mp 1236 1481 1276
mp 1369 1417 1482
= 8 1366
+ 857 1371
= 20 1485
+ 1485 0
= 605 1487
imp 216 1488
imp 1486 1489
= 113 0
= 613 11
imp 1491 1492
imp 215 1493
all 1494
= 128 8
= 134 11
imp 216 1497
imp 1496 1498
all 1499
all 1500
spec 223 8 760
spec 1501 8 1502
spec 1495 1366 1503
spec 1490 1366 1504
= 0 1485
= 1485 0
+ 1 8
spec 6 8 760
+ 1 1365
+ 1 1371
= 1511 5
= 1371 0
+ 8 1
add0 8
law 1515
= 1371 2
spec 62 8 760
refl 1365
law 1519
subst 1517 1323 8 1518 1520
subst 1513 1514 8 1516 1521
refl 1510
law 1523
subst 1512 1365 8 1522 1524
+ 0 1371
= 1485 1526
spec 55 0 760
refl 1366
law 1529
subst 1527 54 1 1528 1530
subst 1507 1510 1508 1525 1531
subst 1507 1508 8 1509 1532
subst 1506 1366 8 1533 1530
mp 1484 1505 1534
mp 1484 1535 1534
subst 1016 1367 861 1483 1536
mp 1012 1364 1537
subst 856 862 854 1011 1538
refl 841
law 1540
subst 855 841 854 1539 1541
+ 852 57
+ 851 1543
+ 1544 1166
+ 1543 1043
= 1546 853
+ 868 57
+ 1548 1050
= 1549 871
+ 851 1548
+ 1551 1177
= 1552 876
imp 1550 1553
imp 866 1554
+ 882 57
+ 1556 1058
= 1557 8
+ 851 1556
+ 1559 1186
= 1560 889
imp 1558 1561
imp 866 1562
all 1563
+ 897 57
+ 1565 1068
= 1566 8
+ 851 1565
+ 1568 1198
= 1569 251
imp 1567 1570
imp 894 1571
all 1572
all 1573
* 781 243
+ 1575 57
+ 1576 113
= 1577 8
+ 851 1576
+ 1579 914
= 1580 251
imp 1578 1581
imp 894 1582
all 1583
all 1584
all 1585
spec 930 1543 943
spec 1586 1043 1587
spec 1574 781 1588
spec 1564 853 1589
spec 1555 0 1590
mp 866 1591 949
+ 851 57
+ 1593 1106
= 1594 956
imp 1419 1595
imp 866 1596
= 1418 8
= 1594 889
imp 1598 1599
imp 866 1600
all 1601
= 1594 251
imp 1598 1603
imp 894 1604
all 1605
all 1606
+ 1593 914
= 1608 251
imp 1254 1609
imp 894 1610
all 1611
all 1612
all 1613
spec 930 57 943
spec 1614 57 1615
spec 1607 781 1616
spec 1602 781 1617
spec 1597 8 1618
mp 866 1619 949
mp 1419 1620 1480
mp 1547 1592 1621
= 842 1544
+ 852 1548
= 784 1624
+ 1624 0
= 849 1626
imp 1301 1627
imp 1625 1628
= 806 8
+ 806 57
= 1631 11
imp 1301 1632
imp 1630 1633
all 1634
= 827 8
+ 827 20
= 1637 11
imp 216 1638
imp 1636 1639
all 1640
all 1641
spec 223 842 760
spec 1642 57 1643
spec 1635 1544 1644
spec 1629 1166 1645
= 784 0
+ 57 791
+ 57 783
= 1649 0
+ 851 860
+ 1166 1651
+ 1043 860
= 1653 1543
+ 1050 869
= 1655 1548
+ 851 869
+ 1177 1657
= 1658 1551
imp 1656 1659
imp 952 1660
+ 1058 883
= 1662 8
+ 851 883
+ 1186 1664
= 1665 889
imp 1663 1666
imp 952 1667
all 1668
+ 1068 898
= 1670 8
+ 851 898
+ 1198 1672
= 1673 251
imp 1671 1674
imp 965 1675
all 1676
all 1677
+ 1209 973
= 1679 251
imp 1208 1680
imp 965 1681
all 1682
all 1683
all 1684
spec 989 1043 1002
spec 1685 860 1686
spec 1678 781 1687
spec 1669 1543 1688
spec 1661 0 1689
mp 952 1690 1008
+ 1106 954
= 1692 1593
imp 1234 1693
imp 952 1694
= 1692 889
imp 1242 1696
imp 952 1697
all 1698
= 1692 251
imp 1242 1700
imp 965 1701
all 1702
all 1703
+ 1106 973
= 1705 251
imp 1254 1706
imp 965 1707
all 1708
all 1709
all 1710
spec 989 57 1002
spec 1711 1 1712
spec 1704 781 1713
spec 1699 57 1714
spec 1695 8 1715
mp 952 1716 1008
mp 1234 1717 1278
mp 1654 1691 1718
= 791 1651
= 783 0
= 1649 1285
imp 1721 1722
imp 1284 1723
= 805 0
+ 57 805
= 1726 11
imp 1725 1727
imp 1289 1728
all 1729
spec 1295 791 1296
spec 1730 1166 1731
spec 1724 1651 1732
mp 1282 1733 1321
+ 851 1167
+ 861 1735
+ 860 1167
= 1737 860
+ 869 1174
= 1739 869
+ 851 1174
+ 874 1741
= 1742 1657
imp 1740 1743
imp 952 1744
+ 883 1183
= 1746 8
+ 851 1183
+ 887 1748
= 1749 889
imp 1747 1750
imp 952 1751
all 1752
+ 898 1195
= 1754 8
+ 851 1195
+ 902 1756
= 1757 251
imp 1755 1758
imp 965 1759
all 1760
all 1761
+ 1575 1
+ 1763 113
= 1764 8
+ 54 1763
+ 1766 973
= 1767 251
imp 1765 1768
imp 965 1769
all 1770
all 1771
all 1772
spec 989 860 1002
spec 1773 1167 1774
spec 1762 781 1775
spec 1753 860 1776
spec 1745 0 1777
mp 952 1778 1008
+ 954 1237
= 1780 954
imp 1236 1781
imp 866 1782
= 1780 889
imp 1425 1784
imp 866 1785
all 1786
= 1780 251
imp 1425 1788
imp 894 1789
all 1790
all 1791
+ 954 914
= 1793 251
imp 1437 1794
imp 894 1795
all 1796
all 1797
all 1798
spec 930 1 943
spec 1799 1 1800
spec 1792 781 1801
spec 1787 1 1802
spec 1783 8 1803
mp 866 1804 949
mp 1236 1805 1276
mp 1738 1779 1806
= 778 1735
= 790 861
+ 857 869
= 782 1810
= 601 0
+ 1810 0
= 783 1813
imp 1812 1814
imp 1811 1815
= 804 8
= 805 11
imp 1016 1818
imp 1817 1819
all 1820
= 825 8
+ 825 20
= 1823 11
imp 216 1824
imp 1822 1825
all 1826
all 1827
spec 223 790 760
spec 1828 778 1829
spec 1821 861 1830
spec 1816 1735 1831
= 782 0
= 868 0
* 781 1366
* 781 1365
= 1836 860
* 781 1371
= 1838 869
* 781 1374
= 1840 874
imp 1839 1841
imp 1105 1842
* 781 1380
= 1844 8
* 781 1383
= 1846 1112
imp 1845 1847
imp 1105 1848
all 1849
* 781 1390
= 1851 8
* 781 1393
= 1853 251
imp 1852 1854
imp 1117 1855
all 1856
all 1857
spec 1129 1365 1130
spec 1858 1 1859
spec 1850 860 1860
spec 1843 0 1861
mp 1105 1862 1135
* 781 1420
= 1864 954
imp 1105 1865
imp 1049 1866
= 1104 8
= 1864 889
imp 1868 1869
imp 1049 1870
all 1871
= 1864 251
imp 1868 1873
imp 1067 1874
all 1875
all 1876
spec 1086 1 1097
spec 1877 781 1878
spec 1872 1 1879
spec 1867 8 1880
mp 1049 1881 1102
mp 1105 1882 1135
mp 1837 1863 1883
= 868 851
imp 216 1885
imp 1140 1886
= 882 65
imp 1491 1888
imp 1145 1889
all 1890
spec 1156 8 1157
spec 1891 781 1892
spec 1887 1366 1893
mp 1140 1894 1162
mp 1484 1895 1534
subst 1834 1835 861 1884 1896
* 0 20
= 76 1898
spec 72 8 760
spec 1899 781 1900
subst 1833 852 861 1897 1901
mp 1809 1832 1902
+ 1168 1168
+ 1167 1167
= 1905 1167
+ 1174 1174
= 1907 1174
+ 1178 1178
= 1909 1741
imp 1908 1910
imp 1419 1911
+ 1183 1183
= 1913 8
+ 1187 1187
= 1915 889
imp 1914 1916
imp 1419 1917
all 1918
+ 1195 1195
= 1920 8
+ 1199 1199
= 1922 251
imp 1921 1923
imp 1430 1924
all 1925
all 1926
+ 909 1
+ 1928 113
= 1929 8
+ 61 1928
+ 1931 1079
= 1932 251
imp 1930 1933
imp 1430 1934
all 1935
all 1936
all 1937
spec 1453 1167 1466
spec 1938 1167 1939
spec 1927 781 1940
spec 1919 1167 1941
spec 1912 0 1942
mp 1419 1943 1480
+ 1237 1237
= 1945 1237
imp 1236 1946
imp 1236 1947
= 1945 1112
imp 1425 1949
imp 1236 1950
all 1951
= 1945 251
imp 1425 1953
imp 1247 1954
all 1955
all 1956
+ 1237 914
= 1958 251
imp 1437 1959
imp 1247 1960
all 1961
all 1962
all 1963
spec 1269 1 1270
spec 1964 1 1965
spec 1957 1 1966
spec 1952 1 1967
spec 1948 8 1968
mp 1236 1969 1276
mp 1236 1970 1276
mp 1906 1944 1971
= 8 1324
+ 1324 0
= 601 1974
imp 105 1975
imp 1973 1976
= 605 11
imp 216 1978
imp 40 1979
all 1980
spec 223 0 760
spec 222 0 1982
spec 1981 1168 1983
spec 1977 1168 1984
mp 1281 1985 1352
mp 1281 1986 1352
subst 1812 1904 1735 1972 1987
mp 1808 1903 1988
subst 1721 1736 1651 1807 1989
mp 1720 1734 1990
subst 1650 1652 1544 1719 1991
spec 226 791 760
subst 1647 1648 1544 1992 1993
mp 1623 1646 1994
mp 1282 1995 1321
subst 850 1545 854 1622 1996
subst 850 854 841 1542 1997
mp 847 848 1998
intro 1999
mp 803 845 2000
+ 793 0
= 2002 782
imp 2003 95
all 2004
imp 2005 95
+ 808 0
= 2007 804
imp 2008 95
all 2009
imp 2010 95
+ 804 8
= 814 2012
imp 2013 95
all 2014
imp 2015 95
imp 771 2016
imp 2011 2017
+ 1027 0
= 2019 825
imp 2020 95
all 2021
imp 2022 95
+ 1029 0
+ 825 8
= 2024 2025
imp 2026 95
all 2027
imp 2028 95
imp 109 2029
imp 2023 2030
all 2031
* 287 781
+ 2033 0
= 2034 113
imp 2035 95
all 2036
imp 2037 95
+ 2033 20
+ 2039 0
= 2040 136
imp 2041 95
all 2042
imp 2043 95
imp 109 2044
imp 2038 2045
all 2046
all 2047
spec 145 840 760
spec 2048 790 2049
spec 2032 601 2050
spec 2018 778 2051
+ 781 0
= 2053 781
imp 2054 95
all 2055
imp 2056 95
= 2053 8
imp 2058 95
all 2059
imp 2060 95
= 2007 149
imp 2062 95
all 2063
imp 2064 95
imp 2061 2065
imp 352 2066
= 310 128
imp 2068 95
all 2069
imp 2070 95
* 309 20
+ 2072 0
= 2073 325
imp 2074 95
all 2075
imp 2076 95
imp 109 2077
imp 2071 2078
all 2079
= 288 113
imp 2081 95
all 2082
imp 2083 95
* 287 20
+ 2085 0
= 2086 149
imp 2087 95
all 2088
imp 2089 95
imp 109 2090
imp 2084 2091
all 2092
all 2093
spec 158 185 760
spec 2094 8 2095
spec 2080 781 2096
spec 2067 781 2097
mp 211 2098 760
spec 98 781 760
mp 2057 2099 2100
mp 2006 2052 2101
mp 765 2102 760
mp 799 2001 2103
mp 789 792 2104
intro 2105
mp 766 780 2106
intro 2107
gen 2108
gen 2109
mp 759 760 2110
= 761 602
imp 2112 95
all 2113
imp 2114 95
imp 2115 95
+ 778 57
spec 777 2117 779
+ 782 602
s 2119
+ 2120 0
= 2121 2119
imp 2122 95
all 2123
imp 2124 95
+ 790 2117
spec 173 2126 760
= 795 2119
imp 2128 95
all 2129
imp 2130 95
= 2121 794
imp 2132 95
all 2133
imp 2134 95
+ 605 57
+ 804 2136
s 2137
+ 2138 0
= 2139 809
imp 2140 95
all 2141
imp 2142 95
= 2139 8
imp 2144 95
all 2145
imp 2146 95
imp 818 2147
imp 2143 2148
+ 613 57
+ 825 2150
s 2151
+ 2152 0
= 2153 20
imp 2154 95
all 2155
imp 2156 95
= 2153 8
imp 2158 95
all 2159
imp 2160 95
imp 109 2161
imp 2157 2162
all 2163
s 2126
spec 126 2165 760
spec 2164 841 2166
spec 2149 2126 2167
+ 2165 1
= 2169 841
spec 2133 1 760
+ 2120 1
= 2172 0
+ 54 1167
+ 854 2174
+ 853 1167
= 2176 853
+ 871 1174
= 2178 871
+ 54 1174
+ 876 2180
= 2181 876
imp 2179 2182
imp 866 2183
+ 882 781
+ 2185 1183
= 2186 8
+ 851 2185
+ 54 1183
+ 2188 2189
= 2190 889
imp 2187 2191
imp 866 2192
all 2193
+ 897 781
+ 2195 1195
= 2196 8
+ 851 2195
+ 54 1195
+ 2198 2199
= 2200 251
imp 2197 2201
imp 894 2202
all 2203
all 2204
+ 1575 781
+ 2206 113
= 2207 8
+ 851 2206
+ 2209 914
= 2210 251
imp 2208 2211
imp 894 2212
all 2213
all 2214
all 2215
spec 930 853 943
spec 2216 1167 2217
spec 2205 781 2218
spec 2194 853 2219
spec 2184 0 2220
mp 866 2221 949
+ 956 1237
= 2223 956
imp 866 2224
imp 866 2225
= 2223 889
imp 960 2227
imp 866 2228
all 2229
= 2223 251
imp 960 2231
imp 894 2232
all 2233
all 2234
+ 956 914
= 2236 251
imp 972 2237
imp 894 2238
all 2239
all 2240
all 2241
spec 930 781 943
spec 2242 1 2243
spec 2235 781 2244
spec 2230 781 2245
spec 2226 8 2246
mp 866 2247 949
mp 866 2248 949
mp 2177 2222 2249
= 1 2174
= 2165 854
+ 852 871
= 2120 2253
= 1 0
+ 2253 0
= 2172 2256
imp 2255 2257
imp 2254 2258
= 2138 8
+ 2138 1
= 2261 11
imp 2255 2262
imp 2260 2263
all 2264
= 2152 8
+ 2152 20
= 2267 11
imp 216 2268
imp 2266 2269
all 2270
all 2271
spec 223 2165 760
spec 2272 1 2273
spec 2265 854 2274
spec 2259 2174 2275
= 2120 0
+ 57 2126
+ 57 2119
= 2279 0
+ 1166 1544
+ 1043 1543
= 2282 853
+ 1050 1548
= 2284 871
+ 1177 1551
= 2286 876
imp 2285 2287
imp 952 2288
+ 1058 1556
= 2290 8
+ 1186 1559
= 2292 889
imp 2291 2293
imp 952 2294
all 2295
+ 1068 1565
= 2297 8
+ 1198 1568
= 2299 251
imp 2298 2300
imp 965 2301
all 2302
all 2303
spec 1685 1543 1686
spec 2304 781 2305
spec 2296 853 2306
spec 2289 0 2307
mp 952 2308 1008
+ 1106 1593
= 2310 956
imp 1419 2311
imp 952 2312
= 2310 889
imp 1598 2314
imp 952 2315
all 2316
= 2310 251
imp 1598 2318
imp 965 2319
all 2320
all 2321
spec 1711 57 1712
spec 2322 781 2323
spec 2317 781 2324
spec 2313 8 2325
mp 952 2326 1008
mp 1419 2327 1480
mp 2283 2309 2328
= 2126 1544
= 2119 0
= 2279 1285
imp 2331 2332
imp 1284 2333
= 2137 0
+ 57 2137
= 2336 11
imp 2335 2337
imp 1289 2338
all 2339
spec 1295 2126 1296
spec 2340 1166 2341
spec 2334 1544 2342
mp 1282 2343 1321
+ 851 1043
+ 861 2345
+ 860 1043
= 2347 1543
+ 869 1050
= 2349 1548
+ 851 1050
+ 874 2351
= 2352 1551
imp 2350 2353
imp 952 2354
+ 883 1058
= 2356 8
+ 851 1058
+ 887 2358
= 2359 889
imp 2357 2360
imp 952 2361
all 2362
+ 898 1068
= 2364 8
+ 851 1068
+ 902 2366
= 2367 251
imp 2365 2368
imp 965 2369
all 2370
all 2371
spec 1773 1043 1774
spec 2372 781 2373
spec 2363 1543 2374
spec 2355 0 2375
mp 952 2376 1008
+ 954 1106
= 2378 1593
imp 1173 2379
imp 866 2380
= 1172 8
= 2378 889
imp 2382 2383
imp 866 2384
all 2385
= 2378 251
imp 2382 2387
imp 894 2388
all 2389
all 2390
spec 1799 57 1800
spec 2391 781 2392
spec 2386 57 2393
spec 2381 8 2394
mp 866 2395 949
mp 1173 2396 1231
mp 2348 2377 2397
= 2117 2345
= 602 0
= 2119 1813
imp 2400 2401
imp 1811 2402
= 2136 0
= 2137 11
imp 2404 2405
imp 1817 2406
all 2407
spec 1828 2117 1829
spec 2408 861 2409
spec 2403 2345 2410
mp 1809 2411 1902
+ 1735 1166
+ 1167 1043
= 2414 1043
+ 1174 1050
= 2416 1050
+ 1741 1177
= 2418 2351
imp 2417 2419
imp 866 2420
+ 1183 1058
= 2422 8
+ 1748 1186
= 2424 889
imp 2423 2425
imp 866 2426
all 2427
+ 1195 1068
= 2429 8
+ 1756 1198
= 2431 251
imp 2430 2432
imp 894 2433
all 2434
all 2435
+ 851 1928
+ 2437 914
= 2438 251
imp 1930 2439
imp 894 2440
all 2441
all 2442
all 2443
spec 930 1167 943
spec 2444 1043 2445
spec 2436 781 2446
spec 2428 1043 2447
spec 2421 0 2448
mp 866 2449 949
+ 1237 1106
= 2451 1106
imp 1173 2452
imp 1236 2453
= 2451 1112
imp 2382 2455
imp 1236 2456
all 2457
= 2451 251
imp 2382 2459
imp 1247 2460
all 2461
all 2462
spec 1964 57 1965
spec 2463 1 2464
spec 2458 57 2465
spec 2454 8 2466
mp 1236 2467 1276
mp 1173 2468 1231
mp 2415 2450 2469
+ 852 1174
= 601 2471
+ 2471 0
= 602 2473
imp 1301 2474
imp 2472 2475
= 605 8
= 2136 11
imp 1301 2478
imp 2477 2479
all 2480
= 613 8
+ 613 20
= 2483 11
imp 216 2484
imp 2482 2485
all 2486
all 2487
spec 223 778 760
spec 2488 57 2489
spec 2481 1735 2490
spec 2476 1166 2491
mp 1808 2492 1988
mp 1282 2493 1321
subst 2400 2413 2345 2470 2494
mp 2399 2412 2495
subst 2331 2346 1544 2398 2496
mp 2330 2344 2497
subst 2280 2281 854 2329 2498
spec 226 2126 760
subst 2277 2278 854 2499 2500
mp 2252 2276 2501
= 1 1167
= 1 1302
imp 2255 2504
spec 232 1 1305
spec 2505 1167 2506
= 1 1
= 1 229
imp 2255 2509
spec 1314 1 1315
spec 2510 1 2511
refl 1
law 2513
mp 2508 2512 2514
mp 2503 2507 2515
mp 2251 2502 2516
subst 2173 2175 854 2250 2517
subst 2173 854 841 1542 2518
mp 2170 2171 2519
intro 2520
mp 2135 2168 2521
spec 2018 2117 2051
mp 2006 2523 2101
mp 2115 2524 760
mp 2131 2522 2525
mp 2125 2127 2526
intro 2527
mp 2116 2118 2528
intro 2529
gen 2530
gen 2531
mp 612 760 2532
imp 122 95
= 129 8
imp 2535 95
all 2536
imp 2537 95
imp 2538 95
imp 2539 464
spec 213 20 760
spec 2540 0 2541
+ 20 613
+ 2543 8
s 2544
+ 2545 0
= 2546 2544
imp 2547 95
all 2548
imp 2549 95
+ 8 605
+ 2551 0
spec 173 2552 760
+ 136 160
+ 2554 113
+ 2555 0
= 2556 2544
imp 2557 95
all 2558
imp 2559 95
= 2546 2555
imp 2561 95
all 2562
imp 2563 95
+ 128 128
+ 113 2565
+ 2566 20
s 2567
+ 2568 0
+ 134 309
+ 2570 128
= 2569 2571
imp 2572 95
all 2573
imp 2574 95
+ 2571 0
= 2576 8
imp 2577 95
all 2578
imp 2579 95
= 2569 8
imp 2581 95
all 2582
imp 2583 95
imp 2580 2584
imp 2575 2585
+ 243 243
+ 128 2587
+ 2588 113
s 2589
+ 2590 0
= 2591 20
imp 2592 95
all 2593
imp 2594 95
= 2591 8
imp 2596 95
all 2597
imp 2598 95
imp 109 2599
imp 2595 2600
all 2601
+ 28 9
+ 2603 20
s 2552
spec 126 2605 760
spec 2602 2604 2606
spec 2586 2552 2607
+ 2605 1
= 2609 2604
spec 2562 1 760
+ 2545 1
= 2612 0
+ 1323 1548
+ 61 2614
= 0 2555
= 2555 0
+ 1370 57
+ 1323 2618
+ 61 2619
+ 54 1485
+ 2620 2621
+ 2619 1485
= 2623 2614
+ 1379 57
+ 1370 2625
+ 228 1380
+ 2626 2627
+ 1370 1556
= 2628 2629
+ 61 2626
+ 54 2627
+ 2631 2632
+ 61 2629
= 2633 2634
imp 2630 2635
imp 1234 2636
+ 1389 57
+ 1379 2638
+ 880 1390
+ 2639 2640
= 2641 8
+ 61 2639
+ 54 2640
+ 2643 2644
= 2645 1189
imp 2642 2646
imp 1234 2647
all 2648
= 1233 20
+ 1400 57
+ 1389 2651
+ 895 1401
+ 2652 2653
= 2654 8
+ 61 2652
+ 54 2653
+ 2656 2657
= 2658 251
imp 2655 2659
imp 2650 2660
all 2661
all 2662
* 57 261
+ 2664 57
+ 1400 2665
+ 2666 113
= 2667 8
+ 61 2666
+ 2669 914
= 2670 251
imp 2668 2671
imp 2650 2672
all 2673
all 2674
all 2675
+ 1445 914
= 2677 251
imp 265 2678
imp 2650 2679
all 2680
all 2681
all 2682
all 2683
spec 1464 1 1465
spec 2684 2619 2685
spec 2676 1485 2686
spec 2663 57 2687
spec 2649 2614 2688
spec 2637 0 2689
mp 1234 2690 1278
+ 2618 1371
= 2692 1548
+ 2625 1380
= 2694 1556
+ 61 2625
+ 2696 1383
+ 61 1556
= 2697 2698
imp 2695 2699
imp 1234 2700
+ 2638 1390
= 2702 8
+ 61 2638
+ 2704 1393
= 2705 1189
imp 2703 2706
imp 1234 2707
all 2708
+ 2651 1401
= 2710 8
+ 61 2651
+ 2712 1404
= 2713 251
imp 2711 2714
imp 2650 2715
all 2716
all 2717
+ 2665 113
= 2719 8
+ 61 2665
+ 2721 914
= 2722 251
imp 2720 2723
imp 2650 2724
all 2725
all 2726
all 2727
spec 2684 2618 2685
spec 2728 1371 2729
spec 2718 57 2730
spec 2709 1548 2731
spec 2701 8 2732
mp 1234 2733 1278
+ 61 57
+ 2735 1420
= 2736 1593
imp 1234 2737
imp 1419 2738
= 2736 889
imp 1242 2740
imp 1419 2741
all 2742
= 2736 251
imp 1242 2744
imp 1430 2745
all 2746
all 2747
+ 2735 1079
= 2749 251
imp 1254 2750
imp 1430 2751
all 2752
all 2753
all 2754
spec 1453 57 1466
spec 2755 1 2756
spec 2748 781 2757
spec 2743 57 2758
spec 2739 20 2759
mp 1419 2760 1480
mp 1234 2761 1278
mp 2693 2734 2762
mp 2624 2691 2763
= 20 2621
= 2603 2620
+ 1323 2626
= 2554 2767
+ 2767 0
= 2555 2769
imp 1491 2770
imp 2768 2771
= 2570 8
= 128 0
= 2571 11
imp 2774 2775
imp 2773 2776
all 2777
+ 584 287
= 2779 8
+ 2779 20
= 2781 11
imp 216 2782
imp 2780 2783
all 2784
all 2785
spec 223 2603 760
spec 2786 20 2787
spec 2778 2620 2788
spec 2772 2621 2789
= 2554 0
+ 61 1485
+ 1323 1050
+ 54 2793
+ 2792 2794
+ 1485 2793
= 2796 2619
+ 1370 1058
+ 2627 2798
= 2799 2626
+ 61 2627
+ 54 2798
+ 2801 2802
= 2803 2631
imp 2800 2804
imp 1234 2805
+ 1379 1068
+ 2640 2807
= 2808 8
+ 61 2640
+ 54 2807
+ 2810 2811
= 2812 1189
imp 2809 2813
imp 1234 2814
all 2815
+ 1389 1206
+ 2653 2817
= 2818 8
+ 61 2653
+ 54 2817
+ 2820 2821
= 2822 251
imp 2819 2823
imp 2650 2824
all 2825
all 2826
+ 2664 1
+ 909 2828
+ 2829 113
= 2830 8
+ 61 2829
+ 2832 914
= 2833 251
imp 2831 2834
imp 2650 2835
all 2836
all 2837
all 2838
spec 2684 1485 2685
spec 2839 2793 2840
spec 2827 57 2841
spec 2816 2619 2842
spec 2806 0 2843
mp 1234 2844 1278
+ 1371 1050
= 2846 2618
+ 1380 1058
= 2848 2625
+ 1383 1061
= 2850 2696
imp 2849 2851
imp 1173 2852
+ 1390 1068
= 2854 8
+ 1393 1071
= 2856 1189
imp 2855 2857
imp 1173 2858
all 2859
+ 1401 1206
= 2861 8
+ 61 1206
+ 1404 2863
= 2864 251
imp 2862 2865
imp 1194 2866
all 2867
all 2868
+ 2828 113
= 2870 8
+ 54 2828
+ 2872 1079
= 2873 251
imp 2871 2874
imp 1194 2875
all 2876
all 2877
all 2878
spec 1224 1371 1225
spec 2879 1050 2880
spec 2869 57 2881
spec 2860 2618 2882
spec 2853 8 2883
mp 1173 2884 1231
+ 1420 1106
= 2886 2735
imp 1173 2887
imp 1234 2888
= 2886 1189
imp 2382 2890
imp 1234 2891
all 2892
= 2886 251
imp 2382 2894
imp 2650 2895
all 2896
all 2897
+ 1420 914
= 2899 251
imp 1437 2900
imp 2650 2901
all 2902
all 2903
all 2904
spec 2684 1 2685
spec 2905 57 2906
spec 2898 57 2907
spec 2893 57 2908
spec 2889 20 2909
mp 1234 2910 1278
mp 1173 2911 1231
mp 2847 2885 2912
mp 2797 2845 2913
= 9 2794
= 28 2792
+ 1323 2627
= 136 2917
+ 2917 0
= 2554 2919
imp 1146 2920
imp 2918 2921
= 134 8
= 309 0
= 2570 11
imp 2924 2925
imp 2923 2926
all 2927
= 584 8
+ 584 20
= 2930 11
imp 216 2931
imp 2929 2932
all 2933
all 2934
spec 223 28 760
spec 2935 9 2936
spec 2928 2792 2937
spec 2922 2794 2938
= 136 0
+ 857 1174
+ 61 2941
+ 2621 2942
+ 1485 2941
= 2944 1485
+ 228 1183
+ 2627 2946
= 2947 2627
+ 61 2946
+ 2632 2949
= 2950 2801
imp 2948 2951
imp 1173 2952
+ 880 1195
+ 2640 2954
= 2955 8
+ 61 2954
+ 2644 2957
= 2958 1189
imp 2956 2959
imp 1173 2960
all 2961
+ 895 1928
+ 2653 2963
= 2964 8
+ 61 2963
+ 2657 2966
= 2967 251
imp 2965 2968
imp 1194 2969
all 2970
all 2971
+ 54 2829
+ 2973 1079
= 2974 251
imp 2831 2975
imp 1194 2976
all 2977
all 2978
all 2979
spec 1224 1485 1225
spec 2980 2941 2981
spec 2972 57 2982
spec 2962 1485 2983
spec 2953 0 2984
mp 1173 2985 1231
+ 1371 1174
= 2987 1371
+ 1380 1183
= 2989 1380
+ 1383 2189
= 2991 1383
imp 2990 2992
imp 1236 2993
+ 1390 1195
= 2995 8
+ 1393 2199
= 2997 1112
imp 2996 2998
imp 1236 2999
all 3000
+ 1401 1928
= 3002 8
+ 54 1928
+ 1404 3004
= 3005 251
imp 3003 3006
imp 1247 3007
all 3008
all 3009
+ 2872 914
= 3011 251
imp 2871 3012
imp 1247 3013
all 3014
all 3015
all 3016
spec 1269 1371 1270
spec 3017 1174 3018
spec 3010 1 3019
spec 3001 1371 3020
spec 2994 8 3021
mp 1236 3022 1276
+ 1420 1237
= 3024 1420
imp 1236 3025
imp 1234 3026
= 3024 1189
imp 1425 3028
imp 1234 3029
all 3030
= 3024 251
imp 1425 3032
imp 2650 3033
all 3034
all 3035
spec 2905 1 2906
spec 3036 57 3037
spec 3031 1 3038
spec 3027 20 3039
mp 1234 3040 1278
mp 1236 3041 1276
mp 2988 3023 3042
mp 2945 2986 3043
= 0 2942
+ 857 2627
= 113 3046
+ 3046 0
= 136 3048
imp 105 3049
imp 3047 3050
= 243 8
+ 243 20
= 3053 11
imp 216 3054
imp 3052 3055
all 3056
all 3057
spec 223 20 760
spec 3058 0 3059
spec 1500 2621 3060
spec 3051 2942 3061
= 0 3046
= 3046 0
+ 1 20
spec 6 20 760
+ 1 1485
+ 1 2627
= 3068 5
= 2627 0
+ 1 1380
= 3071 5
= 1380 0
+ 20 1
add0 20
law 3075
= 1380 2
spec 62 20 760
refl 1371
law 3079
subst 3077 1370 20 3078 3080
subst 3073 3074 20 3076 3081
refl 1511
law 3083
subst 3072 1371 20 3082 3084
+ 0 1380
= 2627 3086
refl 1485
law 3088
subst 3087 857 1 1336 3089
subst 3070 1511 3065 3085 3090
subst 3070 3065 20 3066 3091
refl 3067
law 3093
subst 3069 1485 20 3092 3094
+ 0 2627
= 3046 3096
refl 2621
law 3098
subst 3097 54 1 1528 3099
subst 3064 3067 3065 3095 3100
subst 3064 3065 20 3066 3101
subst 3063 2621 20 3102 3099
mp 2765 3062 3103
+ 1323 2946
= 0 3105
= 3105 0
+ 0 2941
+ 8 2946
= 3109 11
= 2946 0
+ 1 1174
+ 1 1183
= 3113 5
= 1183 0
= 1183 2
spec 55 20 760
refl 1174
law 3118
subst 3116 228 1 3117 3119
subst 3115 1235 1 1334 3120
refl 3112
law 3122
subst 3114 1174 1 3121 3123
+ 0 1183
= 2946 3125
refl 2941
law 3127
subst 3126 857 1 1336 3128
subst 3111 3112 1235 3124 3129
subst 3111 1235 1 1334 3130
refl 3108
law 3132
subst 3110 2941 1 3131 3133
+ 0 2946
= 3105 3135
refl 2942
law 3137
subst 3136 61 0 1346 3138
subst 3107 3108 2 3134 3139
subst 3107 2 0 1328 3140
subst 3106 2942 0 3141 3138
mp 3045 3104 3142
subst 2940 2943 2792 3044 3143
mp 2916 2939 3144
= 1290 0
+ 54 1283
+ 54 1324
+ 3147 3148
+ 1283 1324
= 3150 2793
+ 228 1058
+ 1370 1183
+ 3152 3153
= 3154 2798
+ 54 3152
+ 54 3153
+ 3156 3157
= 3158 2802
imp 3155 3159
imp 1236 3160
+ 880 1068
+ 1379 1195
+ 3162 3163
= 3164 8
+ 54 3162
+ 54 3163
+ 3166 3167
= 3168 1112
imp 3165 3169
imp 1236 3170
all 3171
+ 895 1206
+ 1389 1928
+ 3173 3174
= 3175 8
+ 54 3173
+ 54 3174
+ 3177 3178
= 3179 251
imp 3176 3180
imp 1247 3181
all 3182
all 3183
* 1 261
+ 3185 57
+ 909 3186
+ 3187 113
= 3188 8
+ 54 3187
+ 3190 914
= 3191 251
imp 3189 3192
imp 1247 3193
all 3194
all 3195
all 3196
spec 1269 1283 1270
spec 3197 1324 3198
spec 3184 1 3199
spec 3172 2793 3200
spec 3161 0 3201
mp 1236 3202 1276
= 1184 1058
= 1188 1061
imp 3204 3205
imp 1173 3206
= 1200 1189
imp 1197 3208
imp 1173 3209
all 3210
+ 1206 1928
= 3212 8
+ 1209 1931
= 3214 251
imp 3213 3215
imp 1194 3216
all 3217
all 3218
+ 3186 113
= 3220 8
+ 54 3186
+ 3222 1079
= 3223 251
imp 3221 3224
imp 1194 3225
all 3226
all 3227
all 3228
spec 1224 1050 1225
spec 3229 1174 3230
spec 3219 57 3231
spec 3211 1050 3232
spec 3207 8 3233
mp 1173 3234 1231
spec 1241 20 1274
mp 1236 3236 1276
mp 1234 3237 1278
mp 1176 3235 3238
mp 3151 3203 3239
= 8 3148
= 57 3147
+ 857 3152
= 57 3243
+ 3243 0
= 1290 3245
imp 216 3246
imp 3244 3247
= 1253 11
imp 1491 3249
imp 1289 3250
all 3251
spec 1295 8 1296
spec 3252 3147 3253
spec 3248 3148 3254
spec 1304 1283 1306
= 57 1050
spec 1310 1050 1316
= 57 1311
imp 1301 3259
+ 895 0
= 8 3261
imp 105 3262
all 3263
spec 233 20 760
spec 3264 57 3265
spec 3260 57 3266
mp 1308 3267 1319
mp 3257 3258 3268
mp 1284 3256 3269
mp 3242 3255 3270
+ 857 3153
= 0 3272
= 3272 0
+ 1 1324
+ 1 3153
= 3276 5
= 3153 0
+ 20 1183
= 3279 28
refl 1330
law 3281
subst 3280 1174 1 3121 3282
= 3153 3125
refl 1324
law 3285
subst 3284 1323 8 1518 3286
subst 3278 1330 1514 3283 3287
subst 3278 1514 8 1516 3288
refl 3275
law 3290
subst 3277 1324 8 3289 3291
+ 0 3153
= 3272 3293
refl 3148
law 3295
subst 3294 54 1 1528 3296
subst 3274 3275 1508 3292 3297
subst 3274 1508 8 1509 3298
subst 3273 3148 8 3299 3296
mp 3241 3271 3300
subst 3146 3149 2794 3240 3301
spec 226 8 760
subst 1146 1164 2794 3302 3303
mp 2915 3145 3304
subst 2791 2795 2620 2914 3305
mp 2766 2790 3306
mp 2765 3307 3103
subst 2617 2622 2615 2764 3308
refl 2604
law 3310
subst 2616 2604 2615 3309 3311
+ 54 2941
+ 2615 3313
+ 2614 2941
= 3315 2614
+ 2629 2946
= 3317 2629
+ 54 2946
+ 2634 3319
= 3320 2634
imp 3318 3321
imp 1234 3322
+ 1379 1565
+ 3324 2954
= 3325 8
+ 61 3324
+ 54 2954
+ 3327 3328
= 3329 1189
imp 3326 3330
imp 1234 3331
all 3332
+ 1389 1576
+ 3334 2963
= 3335 8
+ 61 3334
+ 54 2963
+ 3337 3338
= 3339 251
imp 3336 3340
imp 2650 3341
all 3342
all 3343
* 781 261
+ 3345 57
+ 1400 3346
+ 3347 113
= 3348 8
+ 61 3347
+ 3350 914
= 3351 251
imp 3349 3352
imp 2650 3353
all 3354
all 3355
all 3356
spec 2684 2614 2685
spec 3357 2941 3358
spec 3344 57 3359
spec 3333 2614 3360
spec 3323 0 3361
mp 1234 3362 1278
+ 1548 1174
= 3364 1548
+ 1556 1183
= 3366 1556
+ 2698 2189
= 3368 2698
imp 3367 3369
imp 1234 3370
+ 1565 1195
= 3372 8
+ 61 1565
+ 3374 2199
= 3375 1189
imp 3373 3376
imp 1234 3377
all 3378
+ 1576 1928
= 3380 8
+ 61 1576
+ 3382 3004
= 3383 251
imp 3381 3384
imp 2650 3385
all 3386
all 3387
+ 3346 113
= 3389 8
+ 61 3346
+ 3391 914
= 3392 251
imp 3390 3393
imp 2650 3394
all 3395
all 3396
all 3397
spec 2684 1548 2685
spec 3398 1174 3399
spec 3388 57 3400
spec 3379 1548 3401
spec 3371 8 3402
mp 1234 3403 1278
+ 1593 1237
= 3405 1593
imp 1234 3406
imp 866 3407
= 3405 889
imp 1242 3409
imp 866 3410
all 3411
= 3405 251
imp 1242 3413
imp 894 3414
all 3415
all 3416
spec 1614 1 1615
spec 3417 781 3418
spec 3412 57 3419
spec 3408 20 3420
mp 866 3421 949
mp 1234 3422 1278
mp 3365 3404 3423
mp 3316 3363 3424
= 1 3313
= 2605 2615
+ 1323 2629
= 2545 3428
+ 3428 0
= 2612 3430
imp 2255 3431
imp 3429 3432
= 2568 8
+ 2568 1
= 3435 11
imp 2255 3436
imp 3434 3437
all 3438
= 2590 8
+ 2590 20
= 3441 11
imp 216 3442
imp 3440 3443
all 3444
all 3445
spec 223 2605 760
spec 3446 1 3447
spec 3439 2615 3448
spec 3433 3313 3449
= 2545 0
+ 57 2552
+ 57 2544
= 3453 0
+ 1323 869
+ 61 3455
+ 3147 3456
+ 1283 3455
= 3458 2614
+ 1370 883
+ 3152 3460
= 3461 2629
+ 61 3460
+ 3156 3463
= 3464 2634
imp 3462 3465
imp 1173 3466
+ 1379 898
+ 3162 3468
= 3469 8
+ 61 3468
+ 3166 3471
= 3472 1189
imp 3470 3473
imp 1173 3474
all 3475
+ 1389 1763
+ 3173 3477
= 3478 8
+ 61 3477
+ 3177 3480
= 3481 251
imp 3479 3482
imp 1194 3483
all 3484
all 3485
+ 3190 1079
= 3487 251
imp 3189 3488
imp 1194 3489
all 3490
all 3491
all 3492
spec 1224 1283 1225
spec 3493 3455 3494
spec 3486 57 3495
spec 3476 2614 3496
spec 3467 0 3497
mp 1173 3498 1231
= 1662 1556
+ 61 883
+ 1186 3501
= 3502 2698
imp 3500 3503
imp 1173 3504
+ 61 898
+ 1198 3506
= 3507 1189
imp 1671 3508
imp 1173 3509
all 3510
+ 1206 1763
= 3512 8
+ 61 1763
+ 1209 3514
= 3515 251
imp 3513 3516
imp 1194 3517
all 3518
all 3519
spec 3229 869 3230
spec 3520 57 3521
spec 3511 1548 3522
spec 3505 8 3523
mp 1173 3524 1231
spec 1695 20 1715
mp 952 3526 1008
mp 1234 3527 1278
mp 1656 3525 3528
mp 3459 3499 3529
= 2552 3456
= 2544 0
= 3453 3245
imp 3532 3533
imp 3244 3534
= 2567 0
+ 57 2567
= 3537 11
imp 3536 3538
imp 1289 3539
all 3540
spec 1295 2552 1296
spec 3541 3147 3542
spec 3535 3456 3543
mp 3242 3544 3270
+ 54 3455
+ 3546 2942
+ 3455 2941
= 3548 3455
+ 3460 2946
= 3550 3460
+ 54 3460
+ 3552 2949
= 3553 3463
imp 3551 3554
imp 1173 3555
+ 3468 2954
= 3557 8
+ 54 3468
+ 3559 2957
= 3560 1189
imp 3558 3561
imp 1173 3562
all 3563
+ 3477 2963
= 3565 8
+ 54 3477
+ 3567 2966
= 3568 251
imp 3566 3569
imp 1194 3570
all 3571
all 3572
+ 3345 1
+ 1400 3574
+ 3575 113
= 3576 8
+ 54 3575
+ 3578 1079
= 3579 251
imp 3577 3580
imp 1194 3581
all 3582
all 3583
all 3584
spec 1224 3455 1225
spec 3585 2941 3586
spec 3573 57 3587
spec 3564 3455 3588
spec 3556 0 3589
mp 1173 3590 1231
= 1746 883
+ 3501 2189
= 3593 3501
imp 3592 3594
imp 1234 3595
+ 3506 2199
= 3597 1189
imp 1755 3598
imp 1234 3599
all 3600
+ 1763 1928
= 3602 8
+ 3514 3004
= 3604 251
imp 3603 3605
imp 2650 3606
all 3607
all 3608
+ 3574 113
= 3610 8
+ 61 3574
+ 3612 914
= 3613 251
imp 3611 3614
imp 2650 3615
all 3616
all 3617
all 3618
spec 2684 869 2685
spec 3619 1174 3620
spec 3609 57 3621
spec 3601 869 3622
spec 3596 8 3623
mp 1234 3624 1278
spec 1783 20 1803
mp 866 3626 949
mp 1236 3627 1276
mp 1740 3625 3628
mp 3549 3591 3629
= 2551 3546
+ 857 3460
= 2543 3632
+ 3632 0
= 2544 3634
imp 105 3635
imp 3633 3636
= 2566 8
= 2567 11
imp 216 3639
imp 3638 3640
all 3641
= 2588 8
+ 2588 20
= 3644 11
imp 216 3645
imp 3643 3646
all 3647
all 3648
spec 223 2551 760
spec 3649 0 3650
spec 3642 3546 3651
spec 3637 2942 3652
= 2543 0
+ 54 1810
+ 3148 3655
+ 1324 1810
= 3657 3455
+ 228 883
+ 3153 3659
= 3660 3460
+ 54 3659
+ 3157 3662
= 3663 3552
imp 3661 3664
imp 1236 3665
+ 880 898
+ 3163 3667
= 3668 8
+ 54 3667
+ 3167 3670
= 3671 1112
imp 3669 3672
imp 1236 3673
all 3674
+ 895 1763
+ 3174 3676
= 3677 8
+ 54 3676
+ 3178 3679
= 3680 251
imp 3678 3681
imp 1247 3682
all 3683
all 3684
+ 3185 1
+ 1400 3686
+ 3687 113
= 3688 8
+ 54 3687
+ 3690 914
= 3691 251
imp 3689 3692
imp 1247 3693
all 3694
all 3695
all 3696
spec 1269 1324 1270
spec 3697 1810 3698
spec 3685 1 3699
spec 3675 3455 3700
spec 3666 0 3701
mp 1236 3702 1276
+ 1174 869
= 3704 869
+ 1183 883
= 3706 883
+ 1187 887
= 3708 3501
imp 3707 3709
imp 1234 3710
+ 1195 898
= 3712 8
+ 1199 902
= 3714 1189
imp 3713 3715
imp 1234 3716
all 3717
+ 1928 1763
= 3719 8
+ 1931 1766
= 3721 251
imp 3720 3722
imp 2650 3723
all 3724
all 3725
+ 3686 113
= 3727 8
+ 61 3686
+ 3729 914
= 3730 251
imp 3728 3731
imp 2650 3732
all 3733
all 3734
all 3735
spec 2684 1174 2685
spec 3736 869 3737
spec 3726 57 3738
spec 3718 869 3739
spec 3711 8 3740
mp 1234 3741 1278
+ 1237 954
= 3743 954
imp 1236 3744
imp 952 3745
= 3743 889
imp 1425 3747
imp 952 3748
all 3749
= 3743 251
imp 1425 3751
imp 965 3752
all 3753
all 3754
+ 1237 973
= 3756 251
imp 1437 3757
imp 965 3758
all 3759
all 3760
all 3761
spec 989 1 1002
spec 3762 1 3763
spec 3755 781 3764
spec 3750 1 3765
spec 3746 20 3766
mp 952 3767 1008
mp 1236 3768 1276
mp 3705 3742 3769
mp 3658 3703 3770
= 605 3655
= 20 3272
+ 3272 0
= 2543 3774
imp 1022 3775
imp 3773 3776
= 2565 0
= 2566 11
imp 3778 3779
imp 215 3780
all 3781
spec 1501 605 1502
spec 3782 3148 3783
spec 3777 3655 3784
mp 3241 3785 3300
+ 2621 2621
+ 1485 1485
= 3788 1810
+ 2627 2627
= 3790 3659
+ 2632 2632
= 3792 3662
imp 3791 3793
imp 1236 3794
+ 2640 2640
= 3796 8
+ 2644 2644
= 3798 1112
imp 3797 3799
imp 1236 3800
all 3801
+ 2653 2653
= 3803 8
+ 2657 2657
= 3805 251
imp 3804 3806
imp 1247 3807
all 3808
all 3809
+ 2973 914
= 3811 251
imp 2831 3812
imp 1247 3813
all 3814
all 3815
all 3816
spec 1269 1485 1270
spec 3817 1485 3818
spec 3810 1 3819
spec 3802 1810 3820
spec 3795 0 3821
mp 1236 3822 1276
= 1381 883
= 1384 887
imp 3824 3825
imp 1236 3826
= 1394 1112
imp 1392 3828
imp 1236 3829
all 3830
+ 1401 1401
= 3832 8
+ 1404 1404
= 3834 251
imp 3833 3835
imp 1247 3836
all 3837
all 3838
spec 3017 1371 3018
spec 3839 1 3840
spec 3831 869 3841
spec 3827 8 3842
mp 1236 3843 1276
spec 1424 20 1470
mp 1419 3845 1480
mp 1236 3846 1276
mp 1373 3844 3847
mp 3789 3823 3848
= 613 3048
imp 1491 3850
imp 3047 3851
= 2565 11
imp 2774 3853
imp 1496 3854
all 3855
spec 3058 20 3059
spec 3856 2621 3857
spec 3852 2621 3858
mp 2765 3859 3103
mp 2765 3860 3103
subst 1022 3787 3655 3849 3861
mp 3772 3786 3862
subst 3654 3656 3546 3771 3863
mp 3631 3653 3864
mp 3045 3865 3142
subst 3532 3547 3456 3630 3866
mp 3531 3545 3867
subst 3454 3457 2615 3530 3868
spec 226 2552 760
subst 3451 3452 2615 3869 3870
mp 3427 3450 3871
= 1 2941
spec 2505 2941 2506
= 1 1174
spec 2510 1174 2511
= 1 1311
imp 2255 3877
spec 3264 1 3265
spec 3878 1 3879
mp 2508 3880 2514
mp 3875 3876 3881
mp 3873 3874 3882
mp 3426 3872 3883
subst 2613 3314 2615 3425 3884
subst 2613 2615 2604 3312 3885
mp 2610 2611 3886
intro 3887
mp 2564 2608 3888
+ 2554 0
= 3890 2543
imp 3891 95
all 3892
imp 3893 95
+ 2570 0
= 3895 2566
imp 3896 95
all 3897
imp 3898 95
+ 2566 8
= 2576 3900
imp 3901 95
all 3902
imp 3903 95
imp 2538 3904
imp 3899 3905
+ 2779 0
= 3907 2588
imp 3908 95
all 3909
imp 3910 95
+ 2781 0
+ 2588 8
= 3912 3913
imp 3914 95
all 3915
imp 3916 95
imp 109 3917
imp 3911 3918
all 3919
+ 261 128
+ 3921 289
+ 3922 0
= 3923 113
imp 3924 95
all 3925
imp 3926 95
+ 3922 20
+ 3928 0
= 3929 136
imp 3930 95
all 3931
imp 3932 95
imp 109 3933
imp 3927 3934
all 3935
all 3936
spec 145 2603 760
spec 3937 2551 3938
spec 3920 20 3939
spec 3906 0 3940
+ 136 0
= 3942 20
imp 3943 95
all 3944
imp 3945 95
= 135 113
imp 3947 95
all 3948
imp 3949 95
= 310 8
imp 3951 95
all 3952
imp 3953 95
= 3895 136
imp 3955 95
all 3956
imp 3957 95
imp 3954 3958
imp 3950 3959
+ 584 0
= 3961 128
imp 3962 95
all 3963
imp 3964 95
+ 2930 0
+ 128 8
= 3966 3967
imp 3968 95
all 3969
imp 3970 95
imp 109 3971
imp 3965 3972
all 3973
+ 3921 0
= 3975 113
imp 3976 95
all 3977
imp 3978 95
+ 3921 20
+ 3980 0
= 3981 136
imp 3982 95
all 3983
imp 3984 95
imp 109 3985
imp 3979 3986
all 3987
all 3988
spec 145 28 760
spec 3989 8 3990
spec 3974 9 3991
spec 3960 605 3992
= 135 8
imp 3994 95
all 3995
imp 3996 95
imp 2940 3997
spec 111 28 760
spec 3998 8 3999
mp 106 4000 760
mp 3946 3993 4001
mp 617 4002 760
mp 3894 3941 4003
mp 122 4004 760
mp 2560 3889 4005
mp 2550 2553 4006
intro 4007
mp 2534 2542 4008
intro 4009
intro 4010
gen 4011
gen 4012
gen 4013
mp 622 760 4014
= 8 8
imp 342 4016
= 354 20
imp 4018 95
all 4019
imp 4020 95
imp 4021 95
imp 352 4022
imp 4023 95
imp 348 4024
imp 4025 95
imp 4017 4026
imp 4027 95
imp 641 509
+ 248 8
= 4030 113
imp 4031 95
all 4032
imp 4033 95
imp 4034 95
imp 464 4035
imp 4036 95
imp 647 4037
imp 4038 95
imp 4029 4039
imp 4040 95
imp 4041 105
imp 663 4042
imp 671 343
= 695 128
imp 4045 95
all 4046
imp 4047 95
imp 4048 95
imp 694 4049
imp 4050 95
imp 677 4051
imp 4052 95
imp 4044 4053
imp 4054 95
imp 671 366
= 709 128
imp 4057 95
all 4058
imp 4059 95
imp 4060 95
imp 324 4061
imp 4062 95
imp 677 4063
imp 4064 95
imp 4056 4065
imp 4066 95
imp 4067 105
imp 4055 4068
all 4069
= 8 128
imp 342 4071
= 354 243
imp 4073 95
all 4074
imp 4075 95
imp 4076 95
imp 352 4077
imp 4078 95
imp 348 4079
imp 4080 95
imp 4072 4081
imp 4082 95
= 0 128
imp 342 4084
= 372 243
imp 4086 95
all 4087
imp 4088 95
imp 4089 95
imp 371 4090
imp 4091 95
imp 348 4092
imp 4093 95
imp 4085 4094
imp 4095 95
imp 4096 105
imp 4083 4097
all 4098
all 4099
spec 388 8 760
spec 4100 20 4101
spec 4070 0 4102
spec 4043 8 4103
mp 635 4104 760
refl 8
law 4106
intro 4107
mp 4017 760 4108
mp 352 760 760
* 20 1
+ 4111 8
= 4112 8
spec 4019 1 760
* 113 1
+ 4115 20
= 4116 0
= 4116 45
mul0 20
law 4119
refl 4112
law 4121
subst 4118 4111 1 4120 4122
subst 4117 1508 8 1509 4123
mp 4113 4114 4124
intro 4125
mp 4021 4110 4126
intro 4127
intro 4128
mp 4025 4109 4129
intro 4130
mp 4028 4105 4131
intro 4132
intro 4133
gen 4134
gen 4135
gen 4136
mp 640 760 4137
imp 4067 216
imp 688 4139
= 243 1
imp 4141 4071
= 225 261
imp 4143 95
all 4144
imp 4145 95
= 161 261
imp 4147 95
all 4148
imp 4149 95
+ 266 20
= 4151 243
imp 4152 95
all 4153
imp 4154 95
imp 4155 95
imp 4150 4156
imp 4157 95
imp 4146 4158
imp 4159 95
imp 4142 4160
imp 4161 95
imp 4141 4084
= 10 261
imp 4164 95
all 4165
imp 4166 95
+ 266 8
= 4168 243
imp 4169 95
all 4170
imp 4171 95
imp 4172 95
imp 4167 4173
imp 4174 95
imp 4146 4175
imp 4176 95
imp 4163 4177
imp 4178 95
imp 4179 105
imp 4162 4180
all 4181
= 8 243
imp 342 4183
= 354 261
imp 4185 95
all 4186
imp 4187 95
imp 4188 95
imp 352 4189
imp 4190 95
imp 348 4191
imp 4192 95
imp 4184 4193
imp 4194 95
= 0 243
imp 342 4196
= 372 261
imp 4198 95
all 4199
imp 4200 95
imp 4201 95
imp 371 4202
imp 4203 95
imp 348 4204
imp 4205 95
imp 4197 4206
imp 4207 95
imp 4208 105
imp 4195 4209
all 4210
all 4211
spec 388 20 760
spec 4212 113 4213
spec 4182 8 4214
spec 4140 0 4215
mp 663 4216 760
= 8 16
refl 113
law 4219
subst 4084 113 1 760 4220
= 0 1508
spec 6 0 760
refl 5
law 4224
subst 4222 5 0 4223 4225
subst 4218 1 113 4221 4226
subst 105 114 20 760 4227
intro 4228
mp 4029 760 4229
mp 464 760 760
* 113 57
+ 4232 0
= 4233 20
spec 4032 57 760
* 128 57
+ 4236 8
= 4237 0
+ 0 113
= 0 3967
+ 0 128
= 129 4241
spec 18 113 760
spec 4242 0 4243
refl 114
law 4245
subst 4240 114 4239 4244 4246
= 4237 16
spec 59 113 760
refl 4233
law 4250
subst 4248 4232 113 4249 4251
subst 4238 114 4239 4244 4252
subst 4238 4239 114 4247 4253
subst 4238 114 20 760 4254
mp 4234 4235 4255
intro 4256
mp 4034 4231 4257
intro 4258
intro 4259
mp 4038 4230 4260
intro 4261
mp 4041 4217 4262
intro 4263
intro 4264
intro 4265
gen 4266
gen 4267
gen 4268
gen 4269
mp 670 760 4270
+ 264 565
= 4272 723
imp 4273 95
all 4274
imp 4275 95
imp 4276 95
all 4277
imp 4278 95
+ 264 266
= 721 4280
imp 4281 95
all 4282
imp 4283 95
imp 4284 95
all 4285
imp 4286 95
v n7
* 4288 8
+ 113 4289
+ 243 128
* 4288 0
+ 4291 4292
= 4290 4293
imp 4294 95
all 4295
imp 4296 95
imp 4297 95
all 4298
imp 4299 95
+ 4291 4289
+ 20 4292
= 4301 4302
imp 4303 95
all 4304
imp 4305 95
imp 4306 95
all 4307
imp 4308 95
= 4290 4302
imp 4310 95
all 4311
imp 4312 95
imp 4313 95
all 4314
imp 4315 95
imp 4309 4316
imp 4300 4317
+ 113 57
v n8
* 4320 8
+ 128 4321
* 4320 0
+ 113 4323
= 4322 4324
imp 4325 95
all 4326
imp 4327 95
imp 4328 95
all 4329
imp 4330 95
+ 113 4321
+ 20 4323
= 4332 4333
imp 4334 95
all 4335
imp 4336 95
imp 4337 95
all 4338
imp 4339 95
= 4322 4333
imp 4341 95
all 4342
imp 4343 95
imp 4344 95
all 4345
imp 4346 95
imp 4340 4347
imp 4331 4348
all 4349
v n9
* 4351 8
+ 128 4352
* 4351 0
+ 113 4354
= 4353 4355
imp 4356 95
all 4357
imp 4358 95
imp 4359 95
all 4360
imp 4361 95
+ 113 4352
+ 20 4354
= 4363 4364
imp 4365 95
all 4366
imp 4367 95
imp 4368 95
all 4369
imp 4370 95
= 4353 4364
imp 4372 95
all 4373
imp 4374 95
imp 4375 95
all 4376
imp 4377 95
imp 4371 4378
imp 4362 4379
all 4380
all 4381
spec 420 128 760
spec 4382 0 4383
spec 4350 21 4384
spec 4318 4319 4385
= 0 217
imp 4141 4387
= 4168 264
imp 4389 95
all 4390
imp 4391 95
imp 4392 95
imp 4167 4393
imp 4394 95
imp 4146 4395
imp 4396 95
imp 4388 4397
imp 4398 95
+ 20 4289
= 4400 4293
imp 4401 95
all 4402
imp 4403 95
imp 4404 95
all 4405
imp 4406 95
imp 4399 4407
= 0 264
imp 459 4409
= 251 4291
imp 4411 95
all 4412
imp 4413 95
imp 4414 95
imp 211 4415
imp 4416 95
imp 486 4417
imp 4418 95
imp 4410 4419
imp 4420 95
+ 262 353
= 522 4422
imp 4423 95
all 4424
imp 4425 95
imp 4426 95
all 4427
imp 4428 95
imp 4421 4429
all 4430
spec 533 21 760
spec 4431 128 4432
spec 4408 0 4433
mp 720 4434 760
mp 4287 4386 4435
+ 57 266
= 575 4437
imp 4438 95
all 4439
imp 4440 95
imp 4441 95
all 4442
imp 4443 95
+ 128 565
+ 243 266
= 4445 4446
imp 4447 95
all 4448
imp 4449 95
imp 4450 95
all 4451
imp 4452 95
+ 243 4289
+ 261 4292
= 4454 4455
imp 4456 95
all 4457
imp 4458 95
imp 4459 95
all 4460
imp 4461 95
+ 128 4289
= 4463 4302
imp 4464 95
all 4465
imp 4466 95
imp 4467 95
all 4468
imp 4469 95
+ 261 20
+ 4471 4292
= 4301 4472
imp 4473 95
all 4474
imp 4475 95
imp 4476 95
all 4477
imp 4478 95
imp 4470 4479
imp 4462 4480
+ 261 4321
+ 4288 4323
= 4482 4483
imp 4484 95
all 4485
imp 4486 95
imp 4487 95
all 4488
imp 4489 95
+ 261 113
+ 4491 4321
+ 4288 20
+ 4493 4323
= 4492 4494
imp 4495 95
all 4496
imp 4497 95
imp 4498 95
all 4499
imp 4500 95
imp 4340 4501
imp 4490 4502
all 4503
+ 4288 4352
+ 128 4354
= 4505 4506
imp 4507 95
all 4508
imp 4509 95
imp 4510 95
all 4511
imp 4512 95
+ 4288 113
+ 4514 4352
+ 134 4354
= 4515 4516
imp 4517 95
all 4518
imp 4519 95
imp 4520 95
all 4521
imp 4522 95
imp 4371 4523
imp 4513 4524
all 4525
all 4526
v n10
* 4528 8
+ 243 4529
* 4528 0
+ 128 4531
= 4530 4532
imp 4533 95
all 4534
imp 4535 95
imp 4536 95
all 4537
imp 4538 95
+ 113 4529
+ 20 4531
= 4540 4541
imp 4542 95
all 4543
imp 4544 95
imp 4545 95
all 4546
imp 4547 95
+ 584 4529
+ 134 4531
= 4549 4550
imp 4551 95
all 4552
imp 4553 95
imp 4554 95
all 4555
imp 4556 95
imp 4548 4557
imp 4539 4558
all 4559
all 4560
all 4561
spec 599 128 760
spec 4562 20 4563
spec 4527 113 4564
spec 4504 8 4565
spec 4481 57 4566
= 4400 4455
imp 4568 95
all 4569
imp 4570 95
imp 4571 95
all 4572
imp 4573 95
imp 4179 4574
imp 459 4196
= 251 261
imp 4577 95
all 4578
imp 4579 95
imp 4580 95
imp 211 4581
imp 4582 95
imp 486 4583
imp 4584 95
imp 4576 4585
imp 4586 95
+ 4288 353
= 522 4588
imp 4589 95
all 4590
imp 4591 95
imp 4592 95
all 4593
imp 4594 95
imp 4587 4595
all 4596
spec 533 113 760
spec 4597 128 4598
spec 4575 20 4599
mp 688 4600 760
mp 4453 4567 4601
= 0 57
imp 4141 4603
= 4168 57
imp 4605 95
all 4606
imp 4607 95
imp 4608 95
imp 4167 4609
imp 4610 95
imp 4146 4611
imp 4612 95
imp 4604 4613
imp 4614 95
+ 57 4292
= 4400 4616
imp 4617 95
all 4618
imp 4619 95
imp 4620 95
all 4621
imp 4622 95
imp 4615 4623
imp 459 4603
= 251 57
imp 4626 95
all 4627
imp 4628 95
imp 4629 95
imp 211 4630
imp 4631 95
imp 486 4632
imp 4633 95
imp 4625 4634
imp 4635 95
+ 57 353
= 522 4637
imp 4638 95
all 4639
imp 4640 95
imp 4641 95
all 4642
imp 4643 95
imp 4636 4644
all 4645
spec 533 57 760
spec 4646 128 4647
spec 4624 8 4648
mp 706 4649 760
mp 4444 4602 4650
mp 4279 4436 4651
intro 4652
intro 4653
intro 4654
gen 4655
gen 4656
gen 4657
gen 4658
gen 4659
mp 738 4271 4660
intro 4661
mp 741 4138 4662
intro 4663
mp 744 4015 4664
intro 4665
mp 747 2533 4666
intro 4667
mp 750 2111 4668
intro 4669
intro 4670
= 4272 586
imp 4672 95
all 4673
imp 4674 95
imp 4675 95
all 4676
imp 4677 95
= 585 4280
imp 4679 95
all 4680
imp 4681 95
imp 4682 95
all 4683
imp 4684 95
+ 3921 4289
= 4686 4293
imp 4687 95
all 4688
imp 4689 95
imp 4690 95
all 4691
imp 4692 95
= 4686 4302
imp 4694 95
all 4695
imp 4696 95
imp 4697 95
all 4698
imp 4699 95
imp 4309 4700
imp 4693 4701
+ 4288 243
+ 4703 4321
= 4704 4324
imp 4705 95
all 4706
imp 4707 95
imp 4708 95
all 4709
imp 4710 95
= 4704 4333
imp 4712 95
all 4713
imp 4714 95
imp 4715 95
all 4716
imp 4717 95
imp 4340 4718
imp 4711 4719
all 4720
spec 4382 136 4383
spec 4721 21 4722
spec 4702 28 4723
+ 261 4289
+ 243 4292
= 4725 4726
imp 4727 95
all 4728
imp 4729 95
imp 4730 95
all 4731
imp 4732 95
+ 4471 4289
+ 3053 4292
= 4734 4735
imp 4736 95
all 4737
imp 4738 95
imp 4739 95
all 4740
imp 4741 95
imp 4733 4742
+ 4288 4321
= 4744 4324
imp 4745 95
all 4746
imp 4747 95
imp 4748 95
all 4749
imp 4750 95
+ 4493 4321
+ 217 4323
= 4752 4753
imp 4754 95
all 4755
imp 4756 95
imp 4757 95
all 4758
imp 4759 95
imp 4751 4760
all 4761
+ 134 4352
+ 217 4354
= 4763 4764
imp 4765 95
all 4766
imp 4767 95
imp 4768 95
all 4769
imp 4770 95
imp 4362 4771
all 4772
all 4773
spec 547 128 760
spec 4774 113 4775
spec 4762 20 4776
spec 4743 8 4777
mp 574 4778 760
mp 4685 4724 4779
+ 113 4292
= 4463 4781
imp 4782 95
all 4783
imp 4784 95
imp 4785 95
all 4786
imp 4787 95
+ 549 4289
+ 551 4292
= 4789 4790
imp 4791 95
all 4792
imp 4793 95
imp 4794 95
all 4795
imp 4796 95
imp 4788 4797
+ 243 4321
= 4799 4324
imp 4800 95
all 4801
imp 4802 95
imp 4803 95
all 4804
imp 4805 95
+ 20 243
+ 4807 4321
+ 551 4323
= 4808 4809
imp 4810 95
all 4811
imp 4812 95
imp 4813 95
all 4814
imp 4815 95
imp 4806 4816
all 4817
+ 549 4352
+ 551 4354
= 4819 4820
imp 4821 95
all 4822
imp 4823 95
imp 4824 95
all 4825
imp 4826 95
imp 4362 4827
all 4828
all 4829
spec 563 128 760
spec 4830 8 4831
spec 4818 0 4832
spec 4798 20 4833
mp 583 4834 760
mp 4678 4780 4835
intro 4836
intro 4837
gen 4838
gen 4839
gen 4840
gen 4841
gen 4842
mp 600 4671 4843
intro 4844
+ 113 243
+ 4846 565
+ 113 128
+ 4848 266
= 4847 4849
imp 4850 95
all 4851
imp 4852 95
imp 4853 95
all 4854
imp 4855 95
+ 128 261
+ 4857 4289
+ 128 243
+ 4859 4292
= 4858 4860
imp 4861 95
all 4862
imp 4863 95
imp 4864 95
all 4865
imp 4866 95
* 261 20
+ 4846 4868
= 4869 4849
imp 4870 95
all 4871
imp 4872 95
spec 4865 8 760
spec 4871 0 760
= 4869 0
+ 20 391
+ 243 4868
+ 113 4878
= 4879 0
+ 20 392
+ 113 4445
= 4882 0
* 0 243
+ 4884 551
+ 4848 565
= 0 4886
= 4886 0
+ 551 4884
* 8 261
+ 4848 4890
= 4891 0
+ 4884 113
+ 20 4893
+ 4890 0
+ 113 4895
+ 4890 114
= 4896 4897
+ 128 11
+ 8 129
= 4899 4900
all 4901
spec 37 20 760
spec 4902 4884 4903
spec 4898 113 4904
+ 113 4884
+ 20 4906
+ 128 4890
+ 113 4908
= 4909 114
spec 4242 4884 4243
refl 4907
law 4912
subst 4910 4906 4893 4911 4913
+ 4848 0
+ 113 129
= 4915 4916
+ 3967 0
= 4918 4899
all 4919
spec 26 20 760
spec 4920 113 4921
spec 4917 4884 4922
subst 4892 4907 4894 4914 4923
subst 4892 4894 4885 4905 4924
= 4886 4915
* 0 261
= 266 4927
spec 72 243 760
spec 4928 0 4929
refl 552
law 4931
subst 4926 268 4884 4930 4932
subst 4888 4889 4885 4925 4933
subst 4887 552 4885 4934 4932
= 4882 114
= 4445 0
= 4445 129
refl 392
law 4939
subst 4938 268 4884 4930 4940
subst 4937 4906 4893 4911 4941
refl 4881
law 4943
subst 4936 392 4893 4942 4944
subst 4883 4894 4885 4905 4945
subst 4883 4885 552 4935 4946
= 4879 114
refl 4877
law 4949
subst 4948 391 392 760 4950
subst 4880 4881 552 4947 4951
* 8 243
+ 4953 549
= 0 4879
+ 4953 128
+ 20 4956
* 20 261
+ 4958 0
+ 113 4959
+ 4958 114
= 4960 4961
spec 4902 4953 4903
spec 4962 128 4963
= 4878 0
+ 128 4953
+ 243 0
+ 0 243
= 4967 4968
spec 18 128 760
spec 4969 4953 4970
= 4878 4967
spec 4928 8 4929
refl 391
law 4974
subst 4972 390 4953 4973 4975
subst 4965 4966 4956 4971 4976
subst 4948 391 4956 4977 4950
subst 4880 4957 4954 4964 4978
subst 4955 4877 4954 4979 4950
+ 549 4953
+ 4846 4958
= 4982 0
+ 20 4966
+ 243 4958
+ 113 4985
= 4986 114
refl 4984
law 4988
subst 4987 4966 4956 4971 4989
+ 4846 0
+ 113 4967
= 4991 4992
spec 4920 128 4921
spec 4993 4953 4994
subst 4983 4984 4957 4990 4995
subst 4983 4957 4954 4964 4996
= 4869 4991
refl 550
law 4999
subst 4998 390 4953 4973 5000
subst 4876 4981 4954 4997 5001
subst 4876 4954 4877 4980 5002
subst 4876 4877 552 4952 5003
mp 553 4875 5004
intro 5005
mp 4873 4874 5006
intro 5007
mp 4867 760 5008
intro 5009
gen 5010
mp 395 760 5011
intro 5012
dne 5013
mp 4856 760 5014
intro 5015
gen 5016
mp 398 760 5017
intro 5018
dne 5019
intro 5020
gen 5021
gen 5022
gen 5023
gen 5024
mp 564 4845 5025
intro 5026
+ 584 4868
= 5028 4280
imp 5029 95
all 5030
imp 5031 95
spec 4691 8 760
spec 5030 0 760
= 5028 0
+ 391 20
+ 4878 113
= 5037 0
+ 392 20
+ 4445 113
= 5040 0
= 0 4272
= 4272 0
+ 0 565
= 4272 5044
spec 4242 20 4243
refl 536
law 5047
subst 5045 217 551 5046 5048
subst 5043 552 4889 4933 5049
subst 5043 4889 4885 4925 5050
subst 5042 536 4885 5051 5048
+ 4893 20
+ 4890 128
+ 5054 113
= 5055 0
+ 4884 217
+ 4890 264
= 5058 4895
refl 5057
law 5060
subst 5059 217 551 5046 5061
+ 5054 0
+ 4890 129
= 5063 5064
* 20 4288
+ 5066 8
+ 5067 0
+ 5066 11
= 5068 5069
all 5070
spec 26 4884 760
spec 5071 113 5072
spec 5065 20 5073
subst 5056 5057 4885 5062 5074
= 5040 4239
refl 5039
law 5077
subst 5076 392 4893 4942 5078
subst 5041 5053 4885 5075 5079
subst 5041 4885 536 5052 5080
= 5037 4239
refl 5036
law 5083
subst 5082 391 392 760 5084
subst 5038 5039 536 5081 5085
= 0 5037
+ 4956 20
+ 4958 243
+ 5089 113
= 5090 0
+ 4953 134
+ 4958 584
= 5093 4959
spec 4969 20 4970
refl 5092
law 5096
subst 5094 134 549 5095 5097
+ 5089 0
+ 4958 4967
= 5099 5100
* 113 4288
+ 5102 8
+ 5103 0
+ 5102 11
= 5104 5105
all 5106
spec 26 4953 760
spec 5107 128 5108
spec 5101 20 5109
subst 5091 5092 4954 5098 5110
subst 5082 391 4956 4977 5084
subst 5038 5088 4954 5111 5112
subst 5087 5036 4954 5113 5084
+ 0 4868
= 5028 5115
refl 535
law 5117
subst 5116 134 549 5095 5118
subst 5035 550 4981 5001 5119
subst 5035 4981 4954 4997 5120
subst 5035 4954 5036 5114 5121
subst 5035 5036 536 5086 5122
mp 537 5034 5123
intro 5124
mp 5032 5033 5125
intro 5126
mp 4693 760 5127
intro 5128
gen 5129
mp 395 760 5130
intro 5131
dne 5132
mp 4685 760 5133
intro 5134
gen 5135
mp 398 760 5136
intro 5137
dne 5138
intro 5139
gen 5140
gen 5141
gen 5142
gen 5143
mp 548 5027 5144
intro 5145
imp 342 183
+ 149 0
= 5148 128
imp 5149 95
imp 464 5150
imp 5151 95
imp 5152 95
all 5153
imp 5154 95
imp 348 5155
imp 5156 95
imp 5147 5157
imp 5158 95
imp 5159 95
all 5160
= 445 243
imp 5162 95
imp 371 5163
imp 5164 95
imp 5165 95
all 5166
imp 5167 95
imp 486 5168
imp 5169 95
imp 482 5170
imp 5171 95
imp 5172 95
all 5173
imp 5174 95
spec 494 20 760
spec 5175 8 5176
+ 113 325
+ 243 248
= 5178 5179
imp 5180 95
all 5181
imp 5182 95
imp 5183 95
all 5184
imp 5185 95
spec 5184 0 760
+ 8 76
+ 113 4111
= 5188 5189
spec 525 1 760
= 522 0
+ 149 20
= 5193 0
+ 128 4115
= 0 5195
= 5195 0
+ 113 1
add0 113
law 5199
= 5195 129
refl 5189
law 5202
subst 5201 4111 1 4120 5203
subst 5197 5198 113 5200 5204
subst 5196 5189 113 5205 5203
imp 641 459
= 148 243
imp 5208 95
imp 324 5209
imp 5210 95
imp 5211 95
all 5212
imp 5213 95
imp 647 5214
imp 5215 95
imp 5207 5216
imp 5217 95
imp 641 4084
= 4030 243
imp 5220 95
all 5221
imp 5222 95
imp 5223 95
imp 464 5224
imp 5225 95
imp 647 5226
imp 5227 95
imp 5219 5228
imp 5229 95
imp 5230 5149
imp 5218 5231
imp 671 459
* 243 20
+ 5234 0
= 5235 261
imp 5236 95
imp 4167 5237
imp 5238 95
imp 5239 95
all 5240
imp 5241 95
imp 677 5242
imp 5243 95
imp 5233 5244
imp 5245 95
imp 671 4196
= 709 261
imp 5248 95
all 5249
imp 5250 95
imp 5251 95
imp 324 5252
imp 5253 95
imp 677 5254
imp 5255 95
imp 5247 5256
imp 5257 95
imp 5258 327
imp 5246 5259
all 5260
= 465 4288
imp 5262 95
imp 464 5263
imp 5264 95
imp 5265 95
all 5266
imp 5267 95
imp 348 5268
imp 5269 95
imp 460 5270
imp 5271 95
= 0 261
imp 342 5273
= 372 4288
imp 5275 95
all 5276
imp 5277 95
imp 5278 95
imp 371 5279
imp 5280 95
imp 348 5281
imp 5282 95
imp 5274 5283
imp 5284 95
= 445 261
imp 5285 5286
imp 5272 5287
all 5288
all 5289
spec 507 113 760
spec 5290 20 5291
spec 5261 0 5292
spec 5232 8 5293
mp 5159 5294 760
mp 365 5295 760
subst 5194 113 5189 5206 5296
+ 1898 8
= 0 5193
= 5193 45
* 0 113
= 353 5301
spec 72 20 760
spec 5302 0 5303
refl 251
law 5305
subst 5300 76 1898 5304 5306
subst 5299 251 5298 5307 5306
+ 8 1898
= 28 45
spec 18 8 760
spec 5310 1898 5311
= 522 28
refl 5188
law 5314
subst 5313 76 1898 5304 5315
subst 5192 5309 5298 5312 5316
subst 5192 5298 251 5308 5317
subst 5192 251 5189 5297 5318
mp 5190 5191 5319
intro 5320
mp 527 5187 5321
intro 5322
mp 5186 760 5323
intro 5324
gen 5325
mp 5161 5177 5326
intro 5327
dne 5328
intro 5329
gen 5330
gen 5331
gen 5332
mp 534 5146 5333
intro 5334
imp 342 95
imp 641 342
+ 315 0
= 5338 243
imp 5339 95
imp 324 5340
imp 5341 95
imp 5342 95
all 5343
imp 5344 95
imp 647 5345
imp 5346 95
imp 5337 5347
imp 5348 95
imp 5230 469
imp 5349 5350
imp 647 5351
imp 5258 330
imp 5246 5353
imp 677 5354
all 5355
imp 5286 95
imp 371 5357
imp 5358 95
imp 5285 5359
imp 5272 5360
imp 348 5361
all 5362
all 5363
spec 501 113 760
spec 5364 20 5365
spec 5356 8 5366
spec 5352 0 5367
= 1 20
imp 5369 95
= 5 113
imp 5371 95
all 5372
imp 5373 95
imp 2255 95
imp 5375 284
imp 103 5376
spec 202 1 760
spec 5377 20 5378
spec 103 20 760
mp 5374 5379 5380
subst 183 1 20 760 2514
mp 342 760 5382
intro 5383
mp 5370 5381 5384
mp 348 5368 5385
mp 476 5386 760
mp 383 5387 760
mp 446 760 760
intro 5389
intro 5390
mp 448 5388 5391
intro 5392
dne 5393
mp 446 760 5394
intro 5395
+ 235 8
= 5397 0
mp 367 760 760
intro 5399
intro 5400
mp 382 760 5401
intro 5402
dne 5403
mp 342 5404 760
= 5397 16
= 235 0
= 235 1898
refl 75
law 5409
subst 5408 20 1 760 5410
subst 5407 857 1 1336 5411
refl 445
law 5413
subst 5406 75 1 5412 5414
subst 5398 5 0 4223 5415
subst 5398 0 113 5405 5416
mp 446 760 5417
intro 5418
mp 5336 5396 5419
intro 5420
dne 5421
intro 5422
intro 5423
gen 5424
gen 5425
gen 5426
gen 5427
mp 508 5335 5428
intro 5429
mp 473 760 760
intro 5431
intro 5432
mp 475 760 5433
intro 5434
dne 5435
mp 348 5436 760
= 5397 128
imp 5438 95
imp 651 5439
imp 5440 95
= 652 243
imp 5442 95
all 5443
imp 5444 95
imp 5445 95
imp 651 5446
imp 5447 95
imp 314 5443
imp 5449 95
+ 244 0
= 5451 261
imp 5452 95
imp 4167 5453
imp 5454 95
imp 642 95
imp 1491 5456
+ 315 8
= 5458 243
imp 5459 95
imp 694 5460
imp 5461 95
= 310 261
imp 5463 95
all 5464
imp 5465 95
+ 244 20
= 5467 261
imp 5468 95
imp 5466 5469
imp 5470 95
+ 390 0
= 5472 261
imp 5473 95
imp 4167 5474
imp 5475 95
imp 1496 331
imp 5477 95
imp 5476 5478
imp 5471 5479
= 288 4288
imp 5481 95
all 5482
imp 5483 95
* 261 243
+ 5485 113
= 5486 4288
imp 5487 95
imp 5484 5488
imp 5489 95
= 10 4288
imp 5491 95
all 5492
imp 5493 95
+ 565 0
= 5495 4288
imp 5496 95
imp 5494 5497
imp 5498 95
imp 1491 95
imp 3052 5500
imp 5501 95
imp 5499 5502
imp 5490 5503
all 5504
= 310 4320
imp 5506 95
all 5507
imp 5508 95
* 4288 261
+ 5510 20
= 5511 4320
imp 5512 95
imp 5509 5513
imp 5514 95
= 10 4320
imp 5516 95
all 5517
imp 5518 95
+ 4289 0
= 5520 4320
imp 5521 95
imp 5519 5522
imp 5523 95
= 261 8
imp 5525 331
imp 5526 95
imp 5524 5527
imp 5515 5528
all 5529
all 5530
= 310 4351
imp 5532 95
all 5533
imp 5534 95
* 4320 113
+ 5536 20
= 5537 4351
imp 5538 95
imp 5535 5539
imp 5540 95
= 10 4351
imp 5542 95
all 5543
imp 5544 95
+ 4321 0
= 5546 4351
imp 5547 95
imp 5545 5548
imp 5549 95
imp 5550 333
imp 5541 5551
all 5552
all 5553
all 5554
= 316 4528
imp 5556 95
imp 314 5557
imp 5558 95
= 326 4528
imp 5560 95
imp 324 5561
imp 5562 95
imp 5563 333
imp 5559 5564
all 5565
all 5566
all 5567
all 5568
spec 340 243 760
spec 5569 128 5570
spec 5555 113 5571
spec 5531 8 5572
spec 5505 0 5573
spec 5480 20 5574
mp 5462 5575 760
mp 5450 5576 760
mp 642 760 760
intro 5578
intro 5579
mp 5457 5577 5580
intro 5581
dne 5582
subst 5455 8 20 5583 760
intro 5584
mp 314 760 760
mp 5442 5586 760
intro 5587
mp 5450 5585 5588
mp 320 760 5589
intro 5590
gen 5591
mp 5444 760 5592
intro 5593
dne 5594
intro 5595
mp 5445 760 760
intro 5597
intro 5598
mp 5447 760 5599
intro 5600
dne 5601
mp 5445 5596 5602
intro 5603
mp 651 760 760
intro 5605
intro 5606
mp 5447 760 5607
intro 5608
dne 5609
mp 651 5604 5610
intro 5611
imp 641 4071
imp 647 5448
imp 5614 95
imp 5613 5615
mp 5614 760 760
intro 5617
intro 5618
mp 5616 760 5619
intro 5620
dne 5621
mp 647 5622 760
mp 5448 5612 5623
intro 5624
mp 466 760 760
intro 5626
intro 5627
mp 468 760 5628
intro 5629
dne 5630
mp 466 5625 5631
intro 5632
intro 4231
intro 5634
mp 468 760 5635
intro 5636
dne 5637
mp 464 5633 5638
intro 5639
mp 469 5640 760
mp 5441 760 5641
intro 5642
gen 5643
mp 471 5437 5644
intro 5645
dne 5646
intro 5647
intro 5648
intro 5649
gen 5650
gen 5651
gen 5652
gen 5653
mp 502 5430 5654
intro 5655
= 445 128
imp 5657 95
imp 371 5658
imp 5659 95
imp 5660 95
all 5661
imp 5662 95
imp 5663 95
all 5664
imp 5665 95
imp 284 5666
spec 457 8 760
spec 5667 0 5668
spec 5377 0 5378
spec 103 0 760
mp 103 5670 5671
subst 183 1 0 760 2514
mp 183 760 5673
intro 5674
mp 5375 5672 5675
mp 284 5669 5676
imp 5161 95
imp 641 183
imp 330 95
all 5680
imp 5681 95
imp 647 5682
imp 5683 95
imp 5679 5684
imp 5685 95
imp 5686 95
all 5687
imp 5688 95
spec 5687 8 760
imp 469 5349
imp 330 5246
all 5692
imp 5359 5272
all 5694
all 5695
spec 480 113 760
spec 5696 20 5697
spec 5693 8 5698
spec 5691 0 5699
mp 449 5700 760
mp 476 5690 5701
intro 5702
mp 5689 760 5703
intro 5704
gen 5705
mp 451 760 5706
intro 5707
dne 5708
mp 5678 760 5709
intro 5710
gen 5711
mp 454 5677 5712
intro 5713
dne 5714
mp 493 760 5715
intro 5716
imp 183 2508
* 8 1
+ 5719 0
= 5720 20
imp 5721 95
imp 211 5722
imp 5723 95
imp 5724 95
all 5725
imp 5726 95
imp 284 5727
imp 5728 95
imp 5718 5729
imp 5730 95
spec 491 1 760
intro 2514
mp 5718 760 5733
imp 284 5375
spec 181 1 760
spec 5735 0 5736
mp 284 5737 760
refl 0
law 5739
subst 623 0 1 760 5740
mp 2255 5738 5741
intro 5742
dne 5743
intro 5744
mp 5728 5734 5745
intro 5746
mp 5731 5732 5747
intro 5748
mp 493 760 5749
intro 5750
mp 184 5717 5751
intro 5752
dne 5753
gen 5754
gen 5755
mp 495 5656 5756
intro 5757
spec 5735 20 5736
= 225 160
imp 5760 95
all 5761
imp 5762 95
imp 178 284
imp 5763 5764
imp 109 284
imp 486 5766
all 5767
spec 126 57 760
spec 5768 185 5769
spec 5765 20 5770
imp 103 425
spec 167 1 760
spec 5772 0 5773
mp 103 5774 5671
mp 425 5771 5775
mp 371 760 760
intro 5777
intro 5778
mp 448 760 5779
intro 5780
dne 5781
mp 371 5776 5782
mp 348 5759 5783
refl 20
law 5785
subst 366 20 1 760 5786
mp 5369 5784 5787
intro 5788
dne 5789
intro 5790
mp 460 760 5791
spec 470 0 760
mp 449 5793 760
intro 5794
intro 5795
mp 473 5792 5796
intro 5797
intro 5798
gen 5799
gen 5800
gen 5801
gen 5802
mp 481 5758 5803
intro 5804
spec 285 0 760
mp 284 5806 760
imp 5155 95
all 5808
imp 5809 95
imp 5168 95
all 5811
imp 5812 95
subst 509 8 185 760 4107
= 10 160
imp 5815 95
all 5816
imp 5817 95
* 160 0
+ 5819 8
= 5820 128
imp 5821 95
all 5822
imp 5823 95
imp 5824 95
imp 5818 5825
imp 5826 95
imp 5827 95
all 5828
spec 443 0 760
spec 442 20 5830
= 10 287
imp 5832 95
all 5833
imp 5834 95
* 309 8
+ 5836 0
= 5837 243
imp 5838 95
imp 5835 5839
imp 5840 95
imp 5841 95
all 5842
imp 5843 95
imp 5844 95
all 5845
imp 5846 95
= 10 289
imp 5848 95
all 5849
imp 5850 95
+ 294 0
= 5852 261
imp 5853 95
imp 5851 5854
imp 5855 95
imp 5856 95
all 5857
imp 5858 95
imp 5859 95
all 5860
imp 5861 95
spec 5860 0 760
= 161 309
imp 5864 95
all 5865
imp 5866 95
imp 5867 5822
imp 5868 95
spec 5842 8 760
mp 5867 760 760
mp 5821 5871 760
intro 5872
mp 5869 5870 5873
intro 5874
mp 5844 5863 5875
intro 5876
mp 5862 760 5877
intro 5878
gen 5879
mp 5823 760 5880
intro 5881
dne 5882
intro 5883
mp 5824 760 760
intro 5885
intro 5886
mp 5826 760 5887
intro 5888
dne 5889
mp 5824 5884 5890
intro 5891
mp 5818 760 760
intro 5893
intro 5894
mp 5826 760 5895
intro 5896
dne 5897
mp 5818 5892 5898
intro 5899
mp 5827 5900 760
mp 5847 760 5901
intro 5902
gen 5903
mp 5829 5831 5904
intro 5905
dne 5906
subst 5813 185 8 5814 5907
mp 5810 760 5908
intro 5909
gen 5910
mp 188 5807 5911
intro 5912
dne 5913
intro 5914
gen 5915
gen 5916
mp 458 5805 5917
intro 5918
= 432 160
imp 5920 95
all 5921
imp 5922 95
imp 5923 95
imp 430 5924
imp 5925 95
imp 5926 95
all 5927
imp 5928 95
imp 442 5929
all 5930
= 5820 1
imp 5932 95
all 5933
imp 5934 95
imp 5935 95
imp 5818 5936
imp 5937 95
imp 5938 95
all 5939
imp 5940 95
ind 442
+ 64 1
= 5943 1
imp 5944 95
all 5945
imp 5946 95
imp 5947 95
imp 425 5948
imp 5949 95
spec 5939 1 760
spec 425 0 760
mp 425 760 5952
* 185 1
+ 5954 1
= 5955 1
spec 5945 1 760
* 9 1
+ 5958 1
= 5959 0
mul0 185
law 5961
add0 5954
law 5963
subst 5960 5954 1 5962 5964
mp 5956 5957 5965
intro 5966
mp 5947 5953 5967
intro 5968
mp 5950 5951 5969
intro 5970
mp 5941 5942 5971
+ 297 8
= 5973 309
imp 5974 95
all 5975
imp 5976 95
imp 5977 95
imp 5835 5978
imp 5979 95
imp 5980 95
all 5981
imp 5982 95
mp 436 760 760
intro 5984
intro 5985
mp 438 760 5986
intro 5987
dne 5988
* 289 0
+ 5990 8
= 5991 287
imp 5992 95
all 5993
imp 5994 95
imp 5995 95
imp 5851 5996
imp 5997 95
imp 5998 95
all 5999
imp 6000 95
= 9 309
imp 6002 95
s 160
+ 6004 0
= 6005 287
imp 6006 95
all 6007
imp 6008 95
+ 297 160
= 6010 309
imp 6011 95
all 6012
imp 6013 95
imp 6014 95
imp 6009 6015
imp 6016 95
spec 5999 9 760
= 161 287
imp 6019 95
all 6020
imp 6021 95
imp 1146 95
s 309
+ 6024 0
= 6025 8
imp 6026 95
all 6027
imp 6028 95
imp 6023 6029
imp 3954 6030
spec 202 9 760
spec 6031 309 6032
mp 6022 6033 760
mp 6003 6034 760
mp 6009 760 6035
+ 431 9
= 6037 160
spec 6012 0 760
+ 294 160
= 6040 0
s 432
+ 294 20
s 6043
= 6044 185
refl 6042
law 6046
subst 6045 432 20 760 6047
addS 431 8
law 6049
subst 6041 6042 160 6048 6050
mp 6038 6039 6051
intro 6052
mp 6014 6036 6053
intro 6054
mp 6017 6018 6055
intro 6056
mp 6001 760 6057
intro 6058
= 225 287
imp 6060 95
all 6061
imp 6062 95
+ 297 1
= 6064 309
imp 6065 95
all 6066
imp 6067 95
imp 6068 95
imp 6063 6069
imp 6070 95
spec 5999 1 760
spec 425 113 760
mp 6063 760 6073
* 309 185
+ 6075 1
= 6076 160
spec 6066 185 760
* 287 9
+ 6079 1
= 6080 0
+ 431 309
+ 294 287
= 6083 0
+ 70 0
+ 70 160
= 6085 6086
= 0 287
= 0 160
refl 9
law 6090
subst 6089 9 309 760 6091
refl 309
law 6093
subst 6088 309 9 6092 6094
+ 64 9
refl 6096
law 6097
subst 6087 9 309 6095 6098
subst 6084 6037 160 6051 6099
mulS 309 0
law 6101
add0 6075
law 6103
subst 6081 6075 6082 6102 6104
subst 6081 6082 160 6100 6105
mp 6077 6078 6106
intro 6107
mp 6068 6074 6108
intro 6109
mp 6071 6072 6110
intro 6111
mp 6001 760 6112
intro 6113
mp 6003 6059 6114
intro 6115
dne 6116
mp 6001 760 6117
intro 6118
gen 6119
mp 435 5989 6120
intro 6121
dne 6122
intro 6123
mp 430 760 760
intro 6125
intro 6126
mp 438 760 6127
intro 6128
dne 6129
mp 430 6124 6130
mp 5983 760 6131
intro 6132
gen 6133
mp 441 760 6134
intro 6135
dne 6136
intro 6137
gen 6138
mp 5931 5972 6139
gen 6140
mp 444 5919 6141
intro 6142
gen 5775
mp 426 6143 6144
intro 6145
+ 113 266
= 566 6147
imp 6148 95
all 6149
imp 6150 95
imp 6151 95
all 6152
imp 6153 95
+ 128 4292
= 4725 6155
imp 6156 95
all 6157
imp 6158 95
imp 6159 95
all 6160
imp 6161 95
= 4454 6155
imp 6163 95
all 6164
imp 6165 95
imp 6166 95
all 6167
+ 243 4323
= 4744 6169
imp 6170 95
all 6171
imp 6172 95
imp 6173 95
all 6174
imp 6175 95
+ 4320 4352
+ 261 4354
= 6177 6178
imp 6179 95
all 6180
imp 6181 95
imp 6182 95
all 6183
imp 6184 95
* 4320 134
+ 4288 6186
= 6187 6169
imp 6188 95
all 6189
imp 6190 95
spec 6183 136 760
* 4288 136
+ 261 6193
* 4288 28
+ 128 6195
= 6194 6196
spec 6189 28 760
= 6187 0
* 4288 113
+ 261 6200
+ 6201 4289
* 4320 128
+ 4288 6203
* 4320 20
+ 6204 6205
= 6206 0
* 4288 20
+ 243 6208
+ 6209 4289
+ 261 5536
+ 6211 6205
= 6212 0
+ 4454 6208
+ 261 6205
+ 6215 5536
= 6216 0
+ 6155 6208
+ 4799 5536
= 6219 0
* 0 4288
+ 5066 128
+ 6221 6222
* 4320 136
+ 243 6224
= 0 6225
= 6225 0
+ 6221 5066
+ 128 6228
* 8 4320
* 113 4320
+ 6230 6231
+ 243 6232
= 6233 0
+ 128 5066
+ 6221 6235
+ 243 6231
+ 6230 6237
+ 6230 0
= 6238 6239
spec 4969 5066 4970
refl 6236
law 6242
subst 6240 6235 6222 6241 6243
+ 243 6239
+ 6230 4967
= 6245 6246
+ 261 11
+ 261 0
+ 8 6249
= 6248 6250
all 6251
spec 37 128 760
spec 6252 6221 6253
spec 6247 5066 6254
subst 6234 6236 6223 6244 6255
= 6225 4967
= 6224 0
* 4288 45
+ 8 113
* 4320 6260
= 6261 0
+ 4292 6208
+ 4321 5536
= 6264 0
+ 6221 6208
+ 6230 5536
= 6267 6239
* 0 4320
= 4323 6269
spec 72 4288 760
spec 6270 20 6271
refl 6266
law 6273
subst 6268 6208 5066 6272 6274
+ 0 5536
= 6264 6276
spec 6270 0 6271
refl 6263
law 6279
subst 6277 4292 6221 6278 6280
subst 6265 6266 6228 6275 6281
* 4320 11
+ 4321 4323
= 6283 6284
* 4351 11
+ 4352 4354
= 6286 6287
all 6288
spec 80 4288 760
spec 6289 0 6290
spec 6285 20 6291
subst 6262 6263 6228 6282 6292
= 6224 4323
= 114 4239
spec 18 20 760
spec 6295 0 6296
refl 6195
law 6298
subst 6294 28 45 6297 6299
subst 6258 6259 6228 6293 6300
refl 6196
law 6302
subst 6257 6195 6228 6301 6303
subst 6227 6229 6223 6256 6304
subst 6226 6196 6223 6305 6303
+ 6221 128
+ 6307 5066
+ 6230 243
+ 6309 6231
= 6310 0
+ 6309 0
= 6312 6246
* 20 4351
+ 6314 8
+ 6315 0
+ 6314 11
= 6316 6317
all 6318
spec 26 6221 760
spec 6319 128 6320
spec 6313 5066 6321
subst 6311 6236 6223 6244 6322
+ 6307 6208
+ 6309 5536
= 6325 6312
refl 6324
law 6327
subst 6326 6208 5066 6272 6328
= 6219 6276
= 4799 0
+ 128 6221
spec 4969 6221 4970
= 4799 4967
refl 6155
law 6335
subst 6334 4292 6221 6278 6336
subst 6331 6332 6307 6333 6337
refl 6218
law 6339
subst 6330 6155 6307 6338 6340
subst 6220 6324 6308 6329 6341
subst 6220 6308 6223 6323 6342
subst 6220 6223 6196 6306 6343
= 6216 6276
refl 6214
law 6346
subst 6345 4454 6155 760 6347
subst 6217 6218 6196 6344 6348
* 8 4288
+ 5066 243
+ 6350 6351
= 0 6216
+ 6350 243
+ 6354 5066
* 20 4320
+ 6356 261
+ 6357 6231
= 6358 0
+ 243 5066
+ 6350 6360
+ 261 6231
+ 6356 6362
+ 6356 0
= 6363 6364
+ 0 261
= 6249 6366
spec 18 243 760
spec 6367 5066 6368
refl 6361
law 6370
subst 6365 6360 6351 6369 6371
+ 6357 0
+ 6356 6249
= 6373 6374
* 113 4351
+ 6376 8
+ 6377 0
+ 6376 11
= 6378 6379
all 6380
spec 26 6350 760
spec 6381 243 6382
spec 6375 5066 6383
subst 6359 6361 6352 6372 6384
+ 6354 6208
+ 6357 5536
= 6387 6373
refl 6386
law 6389
subst 6388 6208 5066 6272 6390
= 6215 0
+ 243 6350
spec 6367 6350 6368
= 6215 6249
spec 6270 8 6271
refl 4454
law 6397
subst 6395 4289 6350 6396 6398
subst 6392 6393 6354 6394 6399
subst 6345 4454 6354 6400 6347
subst 6217 6386 6355 6391 6401
subst 6217 6355 6352 6385 6402
subst 6353 6214 6352 6403 6347
+ 6351 6350
+ 6231 261
+ 6406 6356
= 6407 0
+ 5066 6354
+ 6231 6364
+ 6231 0
+ 6356 6411
= 6410 6412
* 128 4351
+ 6414 11
+ 6414 0
+ 8 6416
= 6415 6417
all 6418
spec 37 5066 760
spec 6419 6350 6420
spec 6413 243 6421
+ 5066 6393
+ 261 6356
+ 6231 6424
= 6425 6411
refl 6423
law 6427
subst 6426 6393 6354 6394 6428
+ 6406 0
+ 6231 6249
= 6430 6431
+ 6414 8
+ 6433 0
= 6434 6415
all 6435
spec 26 5066 760
spec 6436 243 6437
spec 6432 6350 6438
subst 6408 6423 6409 6429 6439
subst 6408 6409 6352 6422 6440
+ 6351 4289
+ 6406 6205
= 6443 6430
refl 6442
law 6445
subst 6444 4289 6350 6396 6446
+ 0 6205
= 6212 6448
= 6211 0
= 6211 6249
refl 6209
law 6452
subst 6451 6208 5066 6272 6453
subst 6450 6360 6351 6369 6454
refl 6210
law 6456
subst 6449 6209 6351 6455 6457
subst 6213 6442 6405 6447 6458
subst 6213 6405 6352 6441 6459
subst 6213 6352 6214 6404 6460
subst 6213 6214 6196 6349 6461
= 6206 6448
refl 6202
law 6464
subst 6463 6201 6209 760 6465
subst 6207 6210 6196 6462 6466
+ 5102 261
+ 6350 6468
= 0 6206
+ 6468 6350
* 128 4320
+ 6472 4288
+ 6473 6356
= 6474 0
+ 6350 261
+ 5102 6476
+ 6472 6364
+ 6472 0
+ 6356 6479
= 6478 6480
* 243 4351
+ 6482 11
+ 6482 0
+ 8 6484
= 6483 6485
all 6486
spec 37 5102 760
spec 6487 6350 6488
spec 6481 261 6489
+ 261 6350
+ 5102 6491
+ 4288 6356
+ 6472 6493
= 6494 6479
+ 4288 0
+ 0 4288
= 6496 6497
spec 18 261 760
spec 6498 6350 6499
refl 6492
law 6501
subst 6495 6491 6476 6500 6502
+ 6473 0
+ 6472 6496
= 6504 6505
+ 6482 8
+ 6507 0
= 6508 6483
all 6509
spec 26 5102 760
spec 6510 261 6511
spec 6506 6350 6512
subst 6475 6492 6477 6503 6513
subst 6475 6477 6469 6490 6514
+ 6468 4289
+ 6473 6205
= 6517 6504
refl 6516
law 6519
subst 6518 4289 6350 6396 6520
= 6204 0
+ 261 5102
spec 6498 5102 6499
= 6204 6496
spec 6270 113 6271
refl 6201
law 6527
subst 6525 6200 5102 6526 6528
subst 6522 6523 6468 6524 6529
subst 6463 6201 6468 6530 6465
subst 6207 6516 6471 6521 6531
subst 6207 6471 6469 6515 6532
subst 6470 6202 6469 6533 6465
+ 6350 5102
+ 261 6535
+ 6356 6472
+ 4288 6537
= 6538 0
+ 6350 6523
+ 4288 6472
+ 6356 6541
= 6542 6364
refl 6540
law 6544
subst 6543 6523 6468 6524 6545
+ 4288 6364
+ 6356 6496
= 6547 6548
+ 4320 11
+ 4320 0
+ 8 6551
= 6550 6552
all 6553
spec 37 261 760
spec 6554 6350 6555
spec 6549 5102 6556
subst 6539 6540 6469 6546 6557
= 6187 6496
= 6186 0
* 4288 6260
* 4320 549
= 6562 0
+ 4289 6200
+ 6205 6203
= 6565 0
+ 6350 6200
+ 6356 6203
= 6568 6364
refl 6567
law 6570
subst 6569 6200 5102 6526 6571
+ 0 6203
= 6565 6573
refl 6564
law 6575
subst 6574 4289 6350 6396 6576
subst 6566 6567 6535 6572 6577
* 4320 28
+ 6205 4323
= 6579 6580
spec 6289 8 6290
spec 6581 113 6582
subst 6563 6564 6535 6578 6583
= 6186 4323
spec 4242 8 4243
refl 6193
law 6587
subst 6585 136 6260 6586 6588
subst 6560 6561 6535 6584 6589
refl 6194
law 6591
subst 6559 6193 6535 6590 6592
subst 6199 6536 6469 6558 6593
subst 6199 6469 6202 6534 6594
subst 6199 6202 6196 6467 6595
mp 6197 6198 6596
intro 6597
mp 6191 6192 6598
intro 6599
mp 6185 760 6600
intro 6601
gen 6602
mp 6165 760 6603
intro 6604
dne 6605
mp 6176 760 6606
intro 6607
gen 6608
mp 6168 760 6609
intro 6610
dne 6611
mp 6162 760 6612
intro 6613
gen 6614
mp 395 760 6615
intro 6616
dne 6617
mp 6154 760 6618
intro 6619
gen 6620
mp 398 760 6621
intro 6622
dne 6623
intro 6624
intro 6625
gen 6626
gen 6627
gen 6628
gen 6629
mp 421 6146 6630
intro 6631
imp 2071 356
imp 6633 95
= 113 20
imp 6635 95
imp 105 6636
= 288 243
imp 6638 95
all 6639
imp 6640 95
+ 325 113
= 6642 243
imp 6643 95
imp 6641 6644
imp 6645 95
+ 289 0
= 6647 261
imp 6648 95
all 6649
imp 6650 95
+ 5234 128
= 6652 261
imp 6653 95
imp 6651 6654
imp 6655 95
imp 2774 95
imp 40 6657
imp 6658 95
imp 5476 6659
imp 6656 6660
s 261
+ 6662 0
= 6663 4288
imp 6664 95
all 6665
imp 6666 95
* 261 113
+ 6668 243
= 6669 4288
imp 6670 95
imp 6667 6671
imp 6672 95
= 243 0
imp 6674 95
imp 215 6675
imp 6676 95
imp 5499 6677
imp 6673 6678
all 6679
* 4288 128
+ 6681 20
= 6682 4320
imp 6683 95
imp 5509 6684
imp 6685 95
imp 5524 5478
imp 6686 6687
all 6688
all 6689
spec 5555 8 5571
spec 6690 113 6691
spec 6680 0 6692
spec 6661 20 6693
mp 6646 6694 760
mp 5450 6695 760
mp 6635 760 760
intro 6697
intro 6698
mp 6637 6696 6699
intro 6700
dne 6701
intro 6702
mp 5450 6703 5588
mp 6635 760 6704
intro 6705
gen 6706
mp 5444 760 6707
intro 6708
dne 6709
intro 6710
mp 5445 6711 5602
intro 6712
mp 651 6713 5610
intro 6714
= 1 113
imp 6716 95
= 5 128
imp 6718 95
all 6719
imp 6720 95
spec 5377 113 5378
spec 103 113 760
mp 6721 6722 6723
subst 183 1 113 760 2514
mp 641 760 6725
intro 6726
mp 6717 6724 6727
mp 647 5622 6728
mp 5448 6715 6729
intro 6730
mp 2071 760 760
mp 355 6732 760
intro 6733
mp 6634 6731 6734
mp 40 760 6735
intro 6736
gen 6737
mp 357 760 6738
intro 6739
dne 6740
intro 6741
mp 358 760 760
intro 6743
intro 6744
mp 360 760 6745
intro 6746
dne 6747
mp 358 6742 6748
intro 6749
intro 4110
intro 6751
mp 360 760 6752
intro 6753
dne 6754
mp 352 6750 6755
intro 6756
mp 362 760 760
intro 6758
intro 6759
mp 364 760 6760
intro 6761
dne 6762
mp 348 6763 5385
mp 361 6757 6764
mp 105 760 6765
intro 6766
subst 623 0 113 5405 5740
mp 344 760 760
intro 6769
intro 6770
mp 364 760 6771
intro 6772
dne 6773
mp 342 6774 760
subst 216 113 0 6768 6775
mp 105 760 6776
intro 6777
mp 5336 6767 6778
intro 6779
dne 6780
intro 6781
intro 6782
gen 6783
gen 6784
gen 6785
gen 6786
mp 389 6632 6787
intro 6788
= 243 185
imp 6790 95
all 6791
spec 285 128 760
= 225 309
imp 6794 95
all 6795
imp 6796 95
= 288 8
imp 6798 95
all 6799
imp 6800 95
imp 6801 284
imp 6063 6802
spec 5768 160 5769
spec 6803 128 6804
spec 5772 20 5773
mp 5374 6806 5380
mp 6797 6805 6807
intro 5586
intro 6809
mp 319 760 6810
intro 6811
dne 6812
mp 314 6808 6813
mp 677 6793 6814
= 128 20
imp 215 95
imp 6816 6817
imp 6818 95
= 288 9
imp 6820 95
all 6821
imp 6822 95
* 185 128
+ 6824 113
= 6825 261
imp 6826 95
imp 6823 6827
imp 6828 95
* 185 20
+ 6830 8
= 6831 261
imp 6832 95
imp 165 6833
imp 6834 95
= 114 243
imp 6836 95
all 6837
imp 6838 95
= 4967 113
imp 6840 95
all 6841
imp 6842 95
= 6249 8
imp 6844 95
all 6845
imp 6846 95
= 11 261
imp 6848 95
all 6849
imp 6850 95
imp 6851 6674
imp 6847 6852
spec 206 128 760
spec 6853 20 6854
= 310 160
imp 6856 95
all 6857
imp 6858 95
* 9 113
+ 6860 20
= 6861 4288
+ 64 128
= 6863 4288
= 11 128
imp 6865 95
all 6866
imp 6867 95
imp 6864 6868
imp 6862 6869
imp 6859 6870
= 288 309
imp 6872 95
all 6873
imp 6874 95
* 160 8
+ 6876 113
= 6877 4320
+ 5819 243
= 6879 4320
imp 6880 196
imp 6878 6881
imp 6875 6882
all 6883
= 6647 287
imp 6885 95
all 6886
imp 6887 95
+ 5836 128
= 6889 4351
+ 431 20
= 6891 4351
imp 6892 196
imp 6890 6893
imp 6888 6894
all 6895
all 6896
= 295 4528
= 298 4528
imp 6899 196
imp 6898 6900
imp 293 6901
all 6902
all 6903
all 6904
v n11
= 295 6906
= 298 6906
imp 6908 196
imp 6907 6909
imp 293 6910
all 6911
all 6912
all 6913
all 6914
spec 307 261 760
spec 6915 0 6916
spec 6905 8 6917
spec 6897 113 6918
spec 6884 20 6919
spec 6871 128 6920
mp 165 6921 760
mp 6832 6922 760
mp 6826 6923 760
mp 6843 6855 6924
= 6647 160
imp 6926 95
all 6927
imp 6928 95
* 9 243
+ 6930 128
= 6931 4288
+ 64 20
= 6933 4288
imp 6934 6851
imp 6932 6935
imp 6929 6936
= 6663 309
imp 6938 95
all 6939
imp 6940 95
+ 6876 243
= 6942 4320
+ 5819 113
= 6944 4320
imp 6945 196
imp 6943 6946
imp 6941 6947
all 6948
s 4288
+ 6950 0
= 6951 287
imp 6952 95
all 6953
imp 6954 95
+ 5836 261
= 6956 4351
imp 6957 6893
imp 6955 6958
all 6959
all 6960
spec 6905 113 6917
spec 6961 8 6962
spec 6949 128 6963
spec 6937 20 6964
mp 6823 6965 760
mp 6826 6966 760
mp 6832 6967 760
mp 6839 6925 6968
mp 6816 760 6969
+ 6824 8
= 6825 6971
= 4241 45
imp 6973 6816
= 4968 16
imp 6975 3052
all 6976
spec 49 113 760
spec 6977 8 6978
spec 6974 6824 6979
= 6931 0
= 4288 0
= 6861 6933
refl 128
law 6984
subst 4196 128 20 6969 6985
refl 6831
law 6987
subst 6983 20 128 6986 6988
= 0 6861
subst 6990 6831 261 760 6988
subst 6982 6831 6971 6989 6991
subst 6981 261 6971 6992 760
mp 6972 6980 6993
mp 215 6970 6994
intro 6995
intro 6996
mp 6832 760 760
intro 6998
intro 6999
mp 6834 760 7000
intro 7001
dne 7002
mp 6832 6997 7003
intro 7004
mp 165 760 760
intro 7006
intro 7007
mp 6834 760 7008
intro 7009
dne 7010
mp 165 7005 7011
intro 7012
+ 5301 20
= 7014 4288
imp 7015 95
imp 3954 7016
imp 7017 95
subst 7018 243 185 760 760
mp 6835 7013 7019
intro 7020
mp 6826 760 760
intro 7022
intro 7023
mp 6828 760 7024
intro 7025
dne 7026
mp 6826 7021 7027
intro 7028
mp 6823 760 760
intro 7030
intro 7031
mp 6828 760 7032
intro 7033
dne 7034
mp 6823 7029 7035
intro 7036
= 6647 8
imp 7038 95
all 7039
imp 7040 95
+ 4884 128
= 7042 4288
imp 7043 95
imp 7041 7044
imp 7045 95
subst 7046 243 185 760 760
mp 6829 7037 7047
mp 6819 760 7048
intro 7049
gen 7050
mp 6792 6815 7051
intro 7052
dne 7053
intro 7054
intro 7055
gen 7056
gen 7057
gen 7058
gen 7059
gen 7060
gen 7061
mp 341 6789 7062
intro 7063
* 289 20
+ 7065 128
s 7066
+ 7067 0
= 7068 7066
imp 7069 95
all 7070
imp 7071 95
spec 173 295 760
* 289 8
+ 7074 113
+ 7075 0
= 7076 7066
imp 7077 95
all 7078
imp 7079 95
= 7068 7075
imp 7081 95
all 7082
imp 7083 95
* 6662 113
+ 7085 243
s 7086
+ 7087 0
* 6662 20
+ 7089 128
= 7088 7090
imp 7091 95
all 7092
imp 7093 95
+ 7090 0
= 7095 8
imp 7096 95
all 7097
imp 7098 95
= 7088 8
imp 7100 95
all 7101
imp 7102 95
imp 7099 7103
imp 7094 7104
* 6950 128
+ 7106 261
s 7107
+ 7108 0
= 7109 20
imp 7110 95
all 7111
imp 7112 95
= 7109 8
imp 7114 95
all 7115
imp 7116 95
imp 109 7117
imp 7113 7118
all 7119
s 295
spec 126 7121 760
spec 7120 298 7122
spec 7105 295 7123
+ 7065 289
+ 7125 0
= 7126 7075
imp 7127 95
all 7128
imp 7129 95
= 7068 7125
imp 7131 95
all 7132
imp 7133 95
+ 7085 6662
= 7088 7135
imp 7136 95
all 7137
imp 7138 95
+ 7135 0
= 7140 8
imp 7141 95
all 7142
imp 7143 95
imp 7144 7103
imp 7139 7145
spec 7120 6083 7122
spec 7146 298 7147
+ 7065 287
+ 7149 0
= 7150 7125
imp 7151 95
all 7152
imp 7153 95
= 7068 7149
imp 7155 95
all 7156
imp 7157 95
+ 7085 289
= 7088 7159
imp 7160 95
all 7161
imp 7162 95
+ 7159 0
= 7164 8
imp 7165 95
all 7166
imp 7167 95
imp 7168 7103
imp 7163 7169
+ 294 309
spec 7120 7171 7122
spec 7170 6083 7172
= 7121 7171
= 7067 0
imp 7175 7103
spec 111 7121 760
spec 7176 7171 7177
= 0 7149
addS 294 113
law 7180
refl 7171
law 7182
subst 7179 7171 7121 7181 7183
mp 7174 7178 7184
mp 7158 7173 7185
+ 7065 0
= 7187 7065
imp 7188 95
all 7189
imp 7190 95
+ 7085 0
= 7192 7085
imp 7193 95
all 7194
imp 7195 95
+ 7085 8
= 7164 7197
imp 7198 95
all 7199
imp 7200 95
imp 7041 7201
imp 7196 7202
+ 7106 0
= 7204 7106
imp 7205 95
all 7206
imp 7207 95
+ 7106 20
+ 7209 0
+ 7106 8
= 7210 7211
imp 7212 95
all 7213
imp 7214 95
imp 109 7215
imp 7208 7216
all 7217
s 4320
* 7219 243
+ 7220 0
= 7221 113
imp 7222 95
all 7223
imp 7224 95
+ 7220 20
+ 7226 0
= 7227 136
imp 7228 95
all 7229
imp 7230 95
imp 109 7231
imp 7225 7232
all 7233
all 7234
spec 145 294 760
spec 7235 294 7236
spec 7218 309 7237
spec 7203 287 7238
spec 98 294 760
mp 7191 7239 7240
mp 293 7241 760
mp 7154 7186 7242
mp 7134 7148 7243
+ 7074 0
= 7245 7075
imp 7246 95
all 7247
imp 7248 95
= 7126 7074
imp 7250 95
all 7251
imp 7252 95
= 7140 7089
imp 7254 95
all 7255
imp 7256 95
+ 7089 0
= 7258 8
imp 7259 95
all 7260
imp 7261 95
imp 7262 7144
imp 7257 7263
+ 7106 6950
+ 7265 0
= 7266 20
imp 7267 95
all 7268
imp 7269 95
= 7266 8
imp 7271 95
all 7272
imp 7273 95
imp 109 7274
imp 7270 7275
all 7276
spec 126 6083 760
spec 7277 297 7278
spec 7264 298 7279
* 289 160
+ 7281 0
= 7282 7074
imp 7283 95
all 7284
imp 7285 95
= 7126 7281
imp 7287 95
all 7288
imp 7289 95
* 6662 309
= 7140 7291
imp 7292 95
all 7293
imp 7294 95
+ 7291 0
= 7296 8
imp 7297 95
all 7298
imp 7299 95
imp 7300 7144
imp 7295 7301
spec 7277 6079 7278
spec 7302 297 7303
= 6083 6079
= 7125 0
imp 7306 7144
spec 111 6083 760
spec 7307 6079 7308
= 0 7281
mulS 287 8
law 7311
refl 6079
law 7313
subst 7310 6079 6083 7312 7314
mp 7305 7309 7315
mp 7290 7304 7316
= 6647 289
imp 7318 95
all 7319
imp 7320 95
= 6663 6662
imp 7322 95
all 7323
imp 7324 95
* 6662 8
= 7296 7326
imp 7327 95
all 7328
imp 7329 95
imp 3954 7330
imp 7325 7331
= 6951 6950
imp 7333 95
all 7334
imp 7335 95
* 6950 20
+ 7337 0
* 6950 8
= 7338 7339
imp 7340 95
all 7341
imp 7342 95
imp 109 7343
imp 7336 7344
all 7345
+ 7219 0
= 7347 113
imp 7348 95
all 7349
imp 7350 95
* 7219 20
+ 7352 0
= 7353 149
imp 7354 95
all 7355
imp 7356 95
imp 109 7357
imp 7351 7358
all 7359
all 7360
spec 158 287 760
spec 7361 287 7362
spec 7346 9 7363
spec 7332 0 7364
spec 98 287 760
mp 7321 7365 7366
mp 178 7367 760
mp 7286 7317 7368
mp 7253 7280 7369
= 298 298
spec 7247 20 760
refl 298
law 7373
mp 7371 7372 7374
intro 7375
mp 7249 7370 7376
mp 7130 7244 7377
mp 7084 7124 7378
= 298 295
= 7075 0
imp 7381 7099
spec 111 298 760
spec 7382 295 7383
= 0 7066
refl 295
law 7386
subst 7385 295 243 760 7387
subst 7381 243 295 7388 760
mp 7380 7384 7389
mp 7080 7379 7390
mp 7072 7073 7391
intro 7392
imp 196 95
spec 213 0 760
spec 212 8 7395
mp 7394 7396 760
mp 178 7393 7397
intro 7398
dne 7399
intro 7400
intro 7401
intro 7402
gen 7403
gen 7404
gen 7405
gen 7406
gen 7407
gen 7408
mp 308 7064 7409
intro 7410
spec 190 0 760
mp 184 7412 5743
intro 7413
gen 7414
mp 286 7411 7415
intro 7416
+ 4289 243
+ 565 128
+ 7418 7419
= 7420 0
* 262 0
+ 7422 264
+ 4288 261
* 7424 8
+ 7425 4291
= 7426 0
+ 76 264
+ 149 4291
= 7429 5148
refl 7428
law 7431
subst 7430 264 8 760 7432
+ 70 4291
= 7426 7434
refl 7423
law 7436
subst 7435 262 20 760 7437
subst 7427 7428 251 7433 7438
+ 4927 4848
+ 4884 7440
= 0 7426
+ 4884 4927
+ 7443 4848
+ 4890 6350
+ 7445 0
+ 6350 0
+ 4890 7447
= 7446 7448
spec 5071 4927 5072
spec 7449 4848 7450
+ 7443 264
+ 7445 4291
= 7453 7446
spec 4969 113 4970
refl 7452
law 7456
subst 7454 264 4848 7455 7457
+ 0 4291
= 7426 7459
= 7425 0
+ 243 261
* 7462 0
+ 261 4288
* 7464 8
= 7465 0
+ 268 266
+ 565 4289
= 7468 0
+ 4884 266
+ 4890 4289
= 7471 4895
= 4292 6221
spec 72 261 760
spec 7473 0 7474
refl 7470
law 7476
subst 7472 266 4927 7475 7477
+ 0 4289
= 7468 7479
refl 7467
law 7481
subst 7480 268 4884 4930 7482
subst 7469 7470 7443 7478 7483
* 7464 0
+ 266 4292
= 7485 7486
+ 4288 8
* 7488 0
+ 4292 65
= 7489 7490
all 7491
spec 86 243 760
spec 7492 261 7493
spec 7487 0 7494
subst 7466 7467 7443 7484 7495
= 7425 70
spec 6498 243 6499
refl 7422
law 7499
subst 7497 262 7462 7498 7500
subst 7461 7463 7443 7496 7501
subst 7460 7422 7443 7502 7437
subst 7427 7452 7444 7458 7503
subst 7427 7444 7441 7451 7504
subst 7442 7423 7441 7505 7437
+ 4927 128
+ 7507 4893
+ 6354 5054
= 7509 0
+ 4884 4848
+ 4927 7511
+ 6350 4895
= 7513 7448
+ 6356 11
+ 8 6364
= 7515 7516
all 7517
spec 37 4927 760
spec 7518 4884 7519
spec 7514 4848 7520
+ 128 4893
+ 4927 7522
+ 243 5054
+ 6350 7524
= 7525 7447
= 7524 0
+ 4884 264
+ 4890 4291
= 7529 4895
refl 7528
law 7531
subst 7530 264 4848 7455 7532
+ 243 4895
+ 4890 4967
= 7534 7535
spec 6252 4884 6253
spec 7536 113 7537
subst 7527 7528 7511 7533 7538
refl 7523
law 7540
subst 7526 7522 7511 7539 7541
+ 6354 0
+ 6350 4967
= 7543 7544
+ 6356 8
+ 7546 0
= 7547 7515
all 7548
spec 26 4927 760
spec 7549 128 7550
spec 7545 4893 7551
subst 7510 7523 7512 7542 7552
subst 7510 7512 7441 7521 7553
+ 7507 269
+ 6354 7419
= 7556 7543
= 7419 4241
refl 269
law 7559
subst 7558 268 4884 4930 7560
refl 7555
law 7562
subst 7557 269 4893 7561 7563
+ 0 7419
= 7420 7565
= 7418 4968
refl 267
law 7568
subst 7567 266 4927 7475 7569
refl 270
law 7571
subst 7566 267 7507 7570 7572
subst 7421 7555 7508 7564 7573
subst 7421 7508 7441 7554 7574
subst 7421 7441 7423 7506 7575
subst 7421 7423 251 7439 7576
intro 7577
intro 7578
gen 7579
gen 7580
gen 7581
gen 7582
gen 7583
gen 7584
gen 7585
mp 280 7417 7586
intro 7587
+ 390 128
* 261 7589
= 7590 0
* 244 0
+ 7592 246
* 5485 8
* 261 128
+ 7594 7595
= 7596 0
+ 76 246
+ 149 7595
= 7599 5148
refl 7598
law 7601
subst 7600 246 8 760 7602
+ 70 7595
= 7596 7604
refl 7593
law 7606
subst 7605 244 20 760 7607
subst 7597 7598 251 7603 7608
* 128 243
* 0 7610
* 113 243
+ 7611 7612
= 0 7596
+ 7611 246
* 243 261
* 8 7616
+ 7617 7595
+ 7617 0
= 7618 7619
spec 4928 113 4929
refl 7615
law 7622
subst 7620 246 7612 7621 7623
+ 0 7595
= 7596 7625
= 7594 0
* 7610 0
* 7616 8
= 7629 0
* 128 4884
* 243 4890
= 7632 0
* 0 128
* 7634 243
* 4953 0
* 8 268
= 7636 7637
spec 92 0 760
spec 91 128 7639
spec 7638 243 7640
* 248 243
* 390 261
= 7643 4927
= 268 4884
spec 72 128 760
spec 7645 0 7646
refl 7642
law 7648
subst 7644 248 7634 7647 7649
= 0 7643
* 390 0
* 243 65
= 7652 7653
* 565 0
* 261 65
= 7655 7656
all 7657
spec 92 128 760
spec 7658 0 7659
spec 7654 243 7660
subst 7651 7642 7631 7661 7649
subst 7633 7642 7635 7650 7662
subst 7633 7635 7611 7641 7663
* 128 268
* 243 565
= 7666 268
refl 7665
law 7668
subst 7667 268 4884 4930 7669
* 7616 0
* 243 266
= 7671 7672
spec 7658 243 7659
spec 7673 0 7674
subst 7630 7665 7631 7670 7675
subst 7630 7631 7611 7664 7676
= 7594 70
spec 4928 128 4929
refl 7592
law 7680
subst 7678 244 7610 7679 7681
subst 7627 7628 7611 7677 7682
subst 7626 7592 7611 7683 7607
subst 7597 7615 7613 7624 7684
subst 7614 7593 7613 7685 7607
+ 7634 113
* 243 7687
* 261 4956
= 7689 0
* 243 7634
+ 7691 246
* 261 4953
+ 7693 7595
= 7694 0
= 7694 7625
= 7693 0
* 0 244
* 8 5485
= 7699 65
refl 7698
law 7701
subst 7700 244 7610 7679 7702
* 4884 128
* 4890 0
* 8 266
= 7705 7706
spec 91 243 7639
spec 7707 128 7708
* 268 128
* 565 243
= 7711 4884
refl 7710
law 7713
subst 7712 268 4884 4930 7714
= 0 7711
* 4289 0
* 4288 65
= 7717 7718
all 7719
spec 92 243 760
spec 7720 0 7721
spec 7657 128 7722
subst 7716 7710 7691 7723 7714
subst 7697 7710 7704 7715 7724
subst 7697 7704 7698 7709 7725
subst 7697 7698 7611 7703 7726
refl 7692
law 7728
subst 7696 7691 7611 7727 7729
subst 7695 7615 7613 7624 7730
+ 4953 0
* 261 7732
+ 7693 266
= 7733 7734
* 4288 11
+ 4289 4292
= 7736 7737
all 7738
spec 80 243 760
spec 7739 7634 7740
spec 7735 113 7741
subst 7690 7692 7613 7731 7742
= 7590 266
= 7589 4241
refl 249
law 7746
subst 7745 248 7634 7647 7747
refl 250
law 7749
subst 7744 249 7687 7748 7750
subst 7591 7688 7613 7743 7751
subst 7591 7613 7593 7686 7752
subst 7591 7593 251 7609 7753
intro 7754
intro 7755
gen 7756
gen 7757
gen 7758
gen 7759
gen 7760
gen 7761
mp 260 7588 7762
intro 7763
= 315 0
* 8 20
* 20 113
= 7767 76
refl 7766
law 7769
subst 7768 20 0 760 7770
= 315 5301
refl 235
law 7773
subst 7772 113 8 760 7774
subst 7765 7766 65 7771 7775
intro 7776
intro 7777
gen 7778
gen 7779
gen 7780
gen 7781
mp 242 7764 7782
intro 7783
+ 880 8
= 0 7785
= 7785 0
= 7785 16
refl 229
law 7789
subst 7788 228 1 3117 7790
subst 7787 5 0 4223 7791
subst 7786 229 0 7792 7790
subst 216 0 229 7793 760
intro 7794
gen 7795
gen 7796
gen 7797
mp 234 7784 7798
intro 7799
+ 0 57
spec 18 0 760
spec 17 57 7802
+ 8 57
= 0 7804
= 7804 0
s 2
s 1514
= 7808 185
refl 7807
law 7810
subst 7809 2 0 1328 7811
addS 0 1
law 7813
subst 7806 7807 185 7812 7814
refl 7801
law 7816
subst 7805 7801 185 7815 7817
subst 1141 7801 225 7803 7818
gen 7819
mp 227 7800 7820
intro 7821
= 264 0
+ 8 20
= 551 28
refl 7824
law 7826
subst 7825 20 0 760 7827
= 264 4239
refl 217
law 7830
subst 7829 113 8 760 7831
subst 7823 7824 11 7828 7832
intro 7833
intro 7834
gen 7835
gen 7836
gen 7837
gen 7838
mp 224 7822 7839
intro 7840
imp 623 95
spec 202 0 760
spec 201 8 7843
= 11 113
imp 7845 95
all 7846
imp 7847 95
imp 2534 7848
spec 198 8 760
spec 7849 0 7850
mp 192 7851 760
mp 196 7844 7852
imp 216 122
spec 111 8 760
spec 7854 0 7855
subst 623 0 8 760 5740
mp 105 7856 7857
mp 109 760 7858
intro 7859
mp 7842 7853 7860
intro 7861
gen 7862
gen 7863
mp 214 7841 7864
intro 7865
= 161 20
imp 7867 95
all 7868
imp 7869 95
spec 173 8 760
= 310 20
imp 7872 95
all 7873
imp 7874 95
imp 109 3954
imp 7875 7876
= 288 20
imp 7878 95
all 7879
imp 7880 95
imp 109 6801
imp 7881 7882
all 7883
spec 126 9 760
spec 7884 0 7885
spec 7877 8 7886
imp 331 3954
imp 122 7888
spec 202 8 760
spec 7889 0 7890
mp 109 7891 760
mp 179 7892 760
mp 178 7887 7893
mp 196 7894 760
mp 7870 7871 7895
intro 7896
dne 7897
intro 7898
intro 7899
gen 7900
gen 7901
mp 207 7866 7902
intro 7903
mp 184 7412 760
spec 2082 0 760
+ 287 8
= 7907 0
= 0 134
refl 136
law 7910
subst 7909 136 20 760 7911
subst 366 20 136 7912 5786
= 7907 129
+ 57 4239
+ 113 185
+ 128 9
= 0 7917
= 7917 0
+ 113 225
+ 128 1164
= 7921 0
+ 57 114
+ 57 3967
= 7924 225
refl 7923
law 7926
subst 7925 114 4239 4244 7927
+ 128 225
+ 57 129
= 7929 7930
+ 243 11
+ 8 4967
= 7932 7933
all 7934
spec 37 113 760
spec 7935 57 7936
spec 7931 0 7937
subst 7922 7923 7915 7928 7938
= 7917 129
refl 7916
law 7941
subst 7940 185 225 7819 7942
subst 7919 7920 7915 7939 7943
subst 7918 7916 7915 7944 7942
+ 1253 0
+ 57 128
+ 7947 8
= 7948 0
+ 7947 0
= 7950 7930
+ 1164 0
+ 57 11
= 7952 7953
all 7954
spec 26 57 760
spec 7955 113 7956
spec 7951 0 7957
subst 7949 7923 7915 7928 7958
= 7907 16
= 287 0
spec 4242 57 4243
+ 128 57
= 0 7963
= 7963 0
s 5198
+ 128 1
s 7967
= 7968 185
refl 7966
law 7970
subst 7969 5198 113 5200 7971
addS 113 1
law 7973
subst 7965 7966 309 7972 7974
refl 4319
law 7976
subst 7964 4319 309 7975 7977
subst 7961 4319 1253 7962 7978
refl 310
law 7980
subst 7960 309 1253 7979 7981
subst 7908 7946 7915 7959 7982
subst 7908 7915 7916 7945 7983
subst 7914 185 8 5814 7984
subst 7908 136 20 7913 7985
mp 7872 7906 7986
intro 7987
mp 2084 760 7988
intro 7989
gen 7990
mp 188 7905 7991
intro 7992
dne 7993
mp 7875 760 7994
intro 7995
= 113 114
= 0 5198
refl 3074
law 7999
subst 7998 3074 20 3076 8000
subst 7997 1 0 5741 8001
subst 1491 28 8 760 8002
mp 40 760 8003
intro 8004
dne 8005
mp 7875 760 8006
intro 8007
mp 184 7996 8008
intro 8009
dne 8010
mp 7875 760 8011
intro 8012
gen 8013
mp 108 760 8014
intro 8015
dne 8016
intro 8017
intro 8018
gen 8019
gen 8020
mp 203 7904 8021
intro 8022
imp 178 95
= 11 160
imp 8025 95
all 8026
imp 8027 95
imp 8024 8028
all 8029
imp 198 8030
all 8031
imp 103 95
= 11 1
imp 8034 95
all 8035
imp 8036 95
imp 8033 8037
all 8038
ind 198
mp 103 760 5671
intro 8041
dne 8042
intro 8043
gen 8044
mp 8039 8040 8045
= 28 309
imp 8047 95
all 8048
imp 8049 95
= 11 287
imp 8051 95
all 8052
imp 8053 95
spec 167 0 760
spec 166 20 8055
imp 2539 6868
spec 8057 0 760
imp 2538 6823
spec 167 20 760
spec 8059 0 8060
mp 122 8061 760
subst 6801 185 8 5814 8062
mp 7875 760 8063
intro 8064
mp 2534 8058 8065
mp 7848 8056 8066
subst 8054 185 8 5814 8067
mp 8050 760 8068
intro 8069
gen 8070
mp 188 7905 8071
intro 8072
dne 8073
mp 8028 760 8074
intro 8075
= 11 309
imp 8077 95
all 8078
imp 8079 95
spec 103 9 760
subst 8080 1 0 5741 8081
mp 8028 760 8082
intro 8083
mp 184 8076 8084
intro 8085
dne 8086
intro 8087
gen 8088
intro 8089
gen 8090
mp 8032 8046 8091
mp 199 8023 8092
intro 8093
= 185 1
imp 8095 95
= 9 185
imp 8097 95
all 8098
imp 8099 95
imp 8096 8100
imp 190 8101
all 8102
imp 2508 95
= 1 185
imp 8105 95
all 8106
imp 8107 95
imp 8104 8108
ind 190
mp 2508 760 2514
intro 8111
dne 8112
intro 8113
mp 8109 8110 8114
= 185 185
spec 8098 0 760
refl 185
law 8118
mp 8116 8117 8119
intro 8120
intro 8121
intro 8122
gen 8123
mp 8103 8115 8124
mp 191 8094 8125
intro 8126
mp 178 7887 760
spec 111 0 760
spec 110 8 8129
subst 509 8 0 760 4107
mp 623 8130 8131
mp 196 8128 8132
mp 7870 7871 8133
intro 8134
intro 8135
gen 8136
gen 8137
mp 182 8127 8138
intro 8139
nz 0
law 8141
+ 8 185
= 8143 1514
+ 0 9
= 8145 2
= 9 1
imp 8146 8147
+ 0 160
= 8149 16
= 160 8
imp 8150 8151
all 8152
spec 49 185 760
spec 8153 1 8154
spec 8148 8 8155
+ 20 9
= 8157 0
+ 160 8
= 8159 0
= 0 3074
refl 1514
law 8162
subst 8161 1514 8 1516 8163
subst 8160 8 1514 8164 760
+ 57 16
= 0 8159
+ 1290 8
= 8168 0
+ 57 21
= 8170 225
spec 5310 0 5311
refl 7953
law 8173
subst 8171 11 16 8172 8174
+ 1290 0
+ 57 28
= 8176 8177
spec 7955 8 7956
spec 8178 0 8179
subst 8169 7953 8166 8175 8180
= 8159 16
spec 5310 57 5311
+ 20 57
= 0 8184
= 8184 0
s 3074
= 8187 185
refl 7808
law 8189
subst 8188 1514 8 1516 8190
addS 8 1
law 8192
subst 8186 7808 9 8191 8193
refl 7804
law 8195
subst 8185 7804 9 8194 8196
subst 1146 7804 1164 8183 8197
refl 10
law 8199
subst 8182 9 1164 8198 8200
subst 8160 7952 8166 8181 8201
subst 8167 10 8166 8202 8200
+ 8 225
+ 20 1164
= 8205 0
+ 20 225
= 8207 8177
+ 113 11
+ 8 114
= 8209 8210
all 8211
spec 37 8 760
spec 8212 57 8213
spec 8208 0 8214
subst 8206 7953 8166 8175 8215
= 8157 28
refl 8143
law 8218
subst 8217 185 225 7819 8219
subst 8158 8204 8166 8216 8220
subst 8158 8166 10 8203 8221
subst 8158 10 1514 8165 8222
mp 8144 8156 8223
mp 8095 8142 8224
mp 95 760 8225
intro 8226
gen 8227
mp 171 760 8228
intro 8229
dne 8230
intro 8231
gen 8232
mp 174 8140 8233
intro 8234
spec 6857 0 760
+ 309 8
= 8237 185
= 0 136
refl 28
law 8240
subst 8239 28 8 760 8241
subst 509 8 28 8242 4107
= 8237 0
+ 57 45
s 28
s 136
= 0 8247
= 8247 0
+ 45 57
+ 6260 57
= 8251 0
+ 0 1290
= 8204 7953
spec 37 0 760
spec 36 57 8255
spec 8254 20 8256
+ 0 8184
+ 8 4319
= 8259 11
spec 6295 57 6296
refl 8258
law 8262
subst 8260 8184 1290 8261 8263
+ 6260 0
= 8265 8210
spec 26 0 760
spec 25 20 8267
spec 8266 57 8268
subst 8252 8258 8253 8264 8269
subst 8252 8253 8245 8257 8270
s 45
= 0 8251
+ 45 1
s 8274
+ 6260 1
s 8276
= 8277 185
add0 45
law 8279
refl 8275
law 8281
subst 8278 8274 45 8280 8282
addS 45 1
law 8284
subst 8252 8275 8272 8283 8285
refl 8250
law 8287
subst 8273 8250 8272 8286 8288
= 8247 185
refl 8246
law 8291
subst 8290 28 45 6297 8292
subst 8249 8272 8250 8289 8293
subst 8249 8250 8245 8271 8294
subst 8248 8246 8245 8295 8292
+ 1253 8
= 8297 0
+ 57 136
= 8299 225
refl 8177
law 8301
subst 8300 28 45 6297 8302
= 7946 7923
spec 7955 20 7956
spec 8304 0 8305
subst 8298 8177 8245 8303 8306
= 8237 16
= 0 4319
= 4319 0
= 7966 185
refl 8187
law 8312
subst 8311 3074 20 3076 8313
addS 20 1
law 8315
subst 8310 8187 160 8314 8316
refl 8184
law 8318
subst 8309 8184 160 8317 8319
subst 2924 8184 1290 8261 8320
refl 161
law 8322
subst 8308 160 1290 8321 8323
subst 8244 8176 8245 8307 8324
subst 8244 8245 8246 8296 8325
subst 8238 28 8 8243 8326
mp 162 8236 8327
intro 8328
mp 6859 760 8329
intro 8330
gen 8331
mp 108 760 8332
intro 8333
dne 8334
intro 8335
gen 8336
gen 8337
mp 168 8235 8338
intro 8339
+ 246 0
= 8341 147
imp 8342 95
all 8343
imp 8344 95
+ 7595 0
= 8346 246
imp 8347 95
all 8348
imp 8349 95
* 8 113
+ 8351 248
+ 246 8352
= 8353 147
spec 8348 8352 760
* 20 128
+ 8356 70
+ 7595 8357
= 8358 5301
+ 243 8
= 0 4471
refl 8360
law 8362
subst 8361 8360 128 760 8363
subst 4196 128 8360 8364 6985
* 4471 8
+ 8356 8366
+ 7595 8367
* 4471 0
= 8368 8369
subst 4240 114 20 760 4246
subst 366 20 114 8371 5786
= 8368 0
+ 8351 7612
+ 4884 8374
+ 70 8375
* 8360 114
* 4471 3967
= 0 8378
= 8378 0
+ 8 243
* 8381 4239
+ 20 261
+ 8 128
* 8383 8384
= 8385 0
+ 70 8351
+ 4884 7612
+ 8387 8388
+ 7766 8356
* 128 261
+ 4890 8391
+ 8390 8392
= 8393 0
+ 8351 8388
+ 70 8395
+ 8356 8392
+ 7766 8397
+ 7766 0
= 8398 8399
+ 8356 4895
+ 8356 0
+ 4890 8402
= 8401 8403
+ 7612 11
+ 7612 0
+ 8 8406
= 8405 8407
all 8408
spec 37 8351 760
spec 8409 4884 8410
spec 8404 7612 8411
refl 8396
law 8413
subst 8400 8395 8375 8412 8414
+ 8390 0
+ 7766 8402
= 8416 8417
+ 7767 8
+ 8419 0
+ 7767 11
= 8420 8421
all 8422
spec 26 70 760
spec 8423 8351 8424
spec 8418 8388 8425
subst 8394 8396 8376 8415 8426
* 8 4239
* 243 4239
+ 8428 8429
* 20 8384
* 261 8384
+ 8431 8432
= 8433 0
+ 8387 8429
+ 8390 8432
= 8436 8416
= 8432 0
+ 268 246
+ 565 7595
= 8440 0
+ 4884 246
+ 4890 7595
= 8443 4895
refl 8442
law 8445
subst 8444 246 7612 7621 8446
= 8440 7625
refl 8439
law 8449
subst 8448 268 4884 4930 8450
subst 8441 8442 8388 8447 8451
* 261 11
+ 565 266
= 8453 8454
spec 7739 0 7740
spec 8455 113 8456
subst 8438 8439 8388 8452 8457
refl 8435
law 8459
subst 8437 8429 8388 8458 8460
+ 0 8432
= 8433 8462
= 8431 0
+ 65 8351
+ 75 8356
+ 0 8356
= 8466 8467
spec 1899 0 1900
refl 8465
law 8470
subst 8468 65 70 8469 8471
* 113 11
+ 149 353
= 8473 8474
all 8475
spec 80 8 760
spec 8476 0 8477
spec 78 113 8478
subst 8464 8465 8387 8472 8479
refl 8430
law 8481
subst 8463 8428 8387 8480 8482
subst 8434 8435 8389 8461 8483
* 8383 0
+ 76 266
= 8485 8486
* 136 0
+ 353 65
= 8488 8489
all 8490
spec 86 8 760
spec 8491 243 8492
spec 8487 4239 8493
subst 8386 8430 8389 8484 8494
subst 8386 8389 8376 8427 8495
* 8381 114
* 8383 3967
= 8498 8485
refl 8497
law 8500
subst 8499 114 4239 4244 8501
* 0 3967
= 8378 8503
spec 6367 8 6368
refl 8377
law 8506
subst 8504 8360 8381 8505 8507
subst 8380 8497 8382 8502 8508
subst 8380 8382 8376 8496 8509
subst 8379 8377 8376 8510 8507
+ 4884 8351
+ 70 8512
+ 7612 8513
+ 4890 8356
+ 7766 8515
+ 8391 8516
= 8517 0
+ 7612 8512
+ 70 8519
+ 8391 8515
+ 7766 8521
= 8522 8399
= 8521 0
+ 7612 8351
+ 4884 8525
+ 8391 8356
+ 4890 8527
= 8528 4895
+ 8391 0
+ 0 8391
= 8530 8531
spec 18 7612 760
spec 8532 8351 8533
refl 8526
law 8535
subst 8529 8525 8374 8534 8536
+ 8391 4895
+ 4890 8530
= 8538 8539
* 243 4288
+ 8541 11
+ 8541 0
+ 8 8543
= 8542 8544
all 8545
spec 37 7612 760
spec 8546 4884 8547
spec 8540 8351 8548
subst 8524 8526 8375 8537 8549
refl 8520
law 8551
subst 8523 8519 8375 8550 8552
+ 8391 8399
+ 7766 8530
= 8554 8555
spec 8546 70 8547
spec 8556 8512 8557
subst 8518 8520 8376 8553 8558
* 8360 0
+ 8351 8560
+ 7612 8561
+ 8391 8367
= 8563 8530
= 8367 0
+ 70 4884
+ 8351 8566
+ 7766 4890
+ 8356 8568
= 8569 0
+ 8351 4884
+ 70 8571
+ 8356 4890
+ 7766 8573
= 8574 8399
= 8402 8467
spec 18 8351 760
spec 8576 4884 8577
refl 8572
law 8579
subst 8575 8571 8512 8578 8580
+ 8356 8399
= 8582 8417
spec 8409 70 8410
spec 8583 4884 8584
subst 8570 8572 8513 8581 8585
= 8367 8402
= 8366 0
* 8381 0
* 8383 8
= 8590 0
+ 65 268
+ 75 565
= 8593 0
+ 70 268
+ 7766 565
= 8596 8399
refl 8595
law 8598
subst 8597 268 4884 4930 8599
= 8593 5044
refl 8592
law 8602
subst 8601 65 70 8469 8603
subst 8594 8595 8566 8600 8604
spec 8487 0 8493
subst 8591 8592 8566 8605 8606
= 8366 70
refl 8560
law 8609
subst 8608 8360 8381 8505 8610
subst 8588 8589 8566 8607 8611
refl 8561
law 8613
subst 8587 8560 8566 8612 8614
subst 8565 8567 8513 8586 8615
refl 8562
law 8617
subst 8564 8561 8513 8616 8618
+ 0 8367
= 8368 8620
+ 246 8561
refl 8622
law 8623
subst 8621 246 7612 7621 8624
subst 8373 8562 8514 8619 8625
subst 8373 8514 8376 8559 8626
subst 8373 8376 8377 8511 8627
subst 8370 114 20 8372 8628
subst 8359 8360 128 8365 8629
mp 8354 8355 8630
intro 8631
mp 8350 760 8632
intro 8633
gen 8634
mp 117 760 8635
intro 8636
dne 8637
mp 8345 760 8638
intro 8639
gen 8640
mp 132 760 8641
intro 8642
dne 8643
intro 8644
intro 8645
gen 8646
gen 8647
gen 8648
gen 8649
mp 159 8340 8650
intro 8651
= 3961 134
imp 8653 95
all 8654
imp 8655 95
= 3975 584
imp 8657 95
all 8658
imp 8659 95
+ 584 11
= 8661 134
spec 8658 11 760
+ 3921 21
= 8664 4239
+ 4471 0
= 8664 8666
= 8664 0
+ 8 4846
+ 0 8669
+ 8360 114
+ 4471 3967
= 0 8672
= 8672 0
+ 8381 4239
+ 8383 8384
= 8676 0
+ 0 4846
+ 8 8678
spec 8212 0 8213
spec 35 4846 8680
+ 243 4239
+ 8 8682
+ 261 8384
+ 20 8684
= 8685 28
= 8684 0
+ 0 584
+ 8 3921
= 8689 11
spec 6367 113 6368
refl 8688
law 8692
subst 8690 584 4846 8691 8693
+ 4288 11
+ 8 6496
= 8695 8696
all 8697
spec 37 243 760
spec 8698 0 8699
spec 6251 113 8700
subst 8687 8688 8678 8694 8701
refl 8683
law 8703
subst 8686 8682 8678 8702 8704
+ 8383 0
+ 20 6249
= 8706 8707
= 3942 8209
all 8709
spec 26 8 760
spec 8710 243 8711
spec 8708 4239 8712
subst 8677 8683 8679 8705 8713
subst 8677 8679 8670 8681 8714
+ 8381 114
+ 8383 3967
= 8717 8706
refl 8716
law 8719
subst 8718 114 4239 4244 8720
+ 0 3967
= 8672 8722
refl 8671
law 8724
subst 8723 8360 8381 8505 8725
subst 8674 8716 8675 8721 8726
subst 8674 8675 8670 8715 8727
subst 8673 8671 8670 8728 8725
+ 4846 16
+ 4857 7824
= 8731 0
+ 0 8381
+ 113 8733
+ 8 8383
+ 128 8735
= 8736 0
+ 113 8381
+ 0 8738
+ 128 8383
+ 8 8740
= 8741 11
+ 128 28
+ 20 129
= 8743 8744
spec 7935 8 7936
spec 8745 243 8746
refl 8739
law 8748
subst 8742 8738 8669 8747 8749
spec 7935 0 7936
spec 4901 8381 8751
subst 8737 8739 8670 8750 8752
+ 243 16
+ 113 8754
+ 261 7824
+ 128 8756
= 8757 129
= 8756 0
+ 0 8360
+ 8 4471
= 8761 11
refl 8760
law 8763
subst 8762 8360 8381 8505 8764
spec 6251 8 8700
subst 8759 8760 8733 8765 8766
refl 8755
law 8768
subst 8758 8754 8733 8767 8769
+ 4857 0
+ 128 6249
= 8771 8772
+ 8360 0
= 8774 7932
all 8775
spec 26 113 760
spec 8776 243 8777
spec 8773 16 8778
subst 8732 8755 8734 8770 8779
subst 8732 8734 8670 8753 8780
+ 4846 11
+ 4857 21
= 8783 8771
refl 8782
law 8785
subst 8784 11 16 8172 8786
+ 0 21
= 8664 8788
refl 8661
law 8790
subst 8789 584 4846 8691 8791
subst 8668 8782 8730 8787 8792
subst 8668 8730 8670 8781 8793
subst 8668 8670 8671 8729 8794
subst 8667 114 20 8372 8795
subst 8665 8360 128 8365 8796
mp 8662 8663 8797
intro 8798
mp 8660 760 8799
intro 8800
gen 8801
mp 117 760 8802
intro 8803
dne 8804
mp 8656 760 8805
intro 8806
gen 8807
mp 132 760 8808
intro 8809
dne 8810
intro 8811
intro 8812
gen 8813
gen 8814
gen 8815
gen 8816
mp 146 8652 8817
intro 8818
= 129 20
imp 8820 95
all 8821
imp 8822 95
= 4899 20
spec 6841 11 760
+ 243 21
= 8826 0
= 8826 16
= 0 3053
refl 3967
law 8830
subst 8829 3967 113 760 8831
subst 4084 113 3967 8832 4220
+ 0 8384
+ 3053 8
= 0 8835
= 8835 0
+ 8384 0
+ 4807 8
= 8839 0
+ 8 4241
spec 35 128 8680
+ 20 8360
= 8843 28
spec 4969 0 4970
refl 4900
law 8846
subst 8844 129 4241 8845 8847
+ 4807 0
+ 20 4967
= 8849 8850
spec 8710 128 8711
spec 8851 0 8852
subst 8840 4900 8841 8848 8853
subst 8840 8841 8834 8842 8854
= 8835 16
spec 4969 8 4970
refl 4918
law 8858
subst 8856 3967 8384 8857 8859
subst 8837 8838 8834 8855 8860
subst 8836 4918 8834 8861 8859
+ 128 16
+ 243 7824
= 8864 0
+ 8 3053
= 8866 11
refl 8722
law 8868
subst 8867 3967 8384 8857 8869
spec 6252 0 6253
spec 7934 8 8871
subst 8865 8722 8834 8870 8872
= 8826 4967
refl 4899
law 8875
subst 8874 11 16 8172 8876
subst 8827 8863 8834 8873 8877
subst 8827 8834 4918 8862 8878
subst 8828 3967 113 8833 8879
subst 8827 114 20 8372 8880
mp 8824 8825 8881
intro 8882
mp 6843 760 8883
intro 8884
gen 8885
mp 117 760 8886
intro 8887
dne 8888
mp 8823 760 8889
intro 8890
gen 8891
mp 117 760 8892
intro 8893
dne 8894
intro 8895
intro 8896
gen 8897
gen 8898
gen 8899
mp 127 8819 8900
intro 8901
= 1514 0
spec 107 1 760
= 3074 0
subst 8905 8 0 760 1516
mp 8903 8904 8906
intro 8907
intro 8908
gen 8909
gen 8910
mp 112 8902 8911
intro 8912
spec 101 0 760
mp 6 8914 4223
intro 8915
gen 8916
mp 104 8913 8917
intro 8918
spec 96 1 760
mp 3 8920 1328
intro 8921
gen 8922
mp 99 8919 8923
intro 8924
* 75 185
* 8 185
* 20 8927
= 8926 8928
imp 90 8929
all 8930
* 65 1
* 8 51
= 8932 8933
ind 90
* 75 1
= 8936 0
= 4111 76
= 0 5719
mul0 0
law 8940
refl 51
law 8942
subst 8939 51 1 8941 8943
refl 5719
law 8945
subst 8938 1 51 8944 8946
= 0 4111
mul0 8
law 8949
subst 8948 5719 1 8950 8946
subst 2255 5719 8933 8947 8951
mul0 65
law 8953
subst 8937 1 8933 8952 8954
mp 8934 8935 8955
* 235 9
= 8957 0
+ 88 75
* 235 8
+ 8960 235
= 8961 0
+ 89 75
* 113 75
+ 8964 235
= 8965 0
+ 65 8
* 20 8967
+ 75 20
* 113 8969
= 8970 353
* 20 9
= 0 8972
mulS 8 0
law 8974
refl 8927
law 8976
subst 8973 8927 8967 8975 8977
refl 8968
law 8979
subst 8971 8967 8927 8978 8980
= 0 8970
* 113 445
+ 8964 353
= 8983 8984
* 128 11
+ 325 248
= 8986 8987
all 8988
spec 80 20 760
spec 8989 65 8990
spec 8985 8 8991
subst 8982 8968 8963 8992 8980
subst 8966 8968 8928 8981 8993
+ 0 235
= 8961 8995
refl 8959
law 8997
subst 8996 88 89 760 8998
subst 8962 8963 8928 8994 8999
mulS 75 0
law 9001
subst 8958 8959 8928 9000 9002
intro 9003
gen 9004
mp 8931 8956 9005
gen 9006
gen 9007
mp 93 8925 9008
intro 9009
* 217 8
= 9011 0
* 0 21
* 8 217
= 9014 0
+ 1898 70
+ 8351 7766
= 9017 0
+ 76 70
+ 149 7766
= 9020 5148
spec 72 0 760
spec 71 8 9022
refl 9019
law 9024
subst 9021 70 65 9023 9025
+ 0 7766
= 9017 9027
spec 71 20 9022
refl 9016
law 9030
subst 9028 1898 76 9029 9031
subst 9018 9019 83 9026 9032
* 8 114
+ 8351 65
= 9034 9035
spec 80 0 760
spec 79 20 9037
spec 9036 8 9038
subst 9015 9016 83 9033 9039
* 217 0
* 0 217
= 9041 9042
spec 72 21 760
spec 9043 0 9044
subst 9012 9013 83 9040 9045
gen 9046
gen 9047
gen 9048
mp 87 9010 9049
intro 9050
* 20 8143
* 20 185
+ 75 9053
= 9052 9054
imp 78 9055
all 9056
* 8 2
+ 65 5719
= 9058 9059
ind 78
* 20 1514
= 9062 0
= 75 0
+ 65 1
+ 75 1
= 9066 445
refl 9065
law 9068
subst 9067 1 5719 8951 9069
= 0 9066
add0 65
law 9072
subst 9071 9065 65 9073 9069
subst 9064 9065 9059 9070 9074
= 9062 76
refl 9058
law 9077
subst 9076 2 0 1328 9078
subst 9063 65 9059 9075 9079
mp 9060 9061 9080
* 113 8157
= 9082 0
* 20 12
s 21
* 113 9085
= 9086 0
+ 74 20
* 113 21
+ 9089 113
= 9090 0
+ 77 20
+ 235 149
+ 9093 113
= 9094 0
+ 76 20
+ 75 9096
+ 149 113
+ 235 9098
= 9099 465
* 113 9
= 0 9101
mulS 20 0
law 9103
refl 9053
law 9105
subst 9102 9053 9096 9104 9106
refl 9097
law 9108
subst 9100 9096 9053 9107 9109
+ 9093 0
+ 235 5148
= 9111 9112
+ 5458 0
+ 315 11
= 9114 9115
all 9116
spec 26 75 760
spec 9117 76 9118
spec 9113 20 9119
subst 9095 9097 9054 9110 9120
= 9090 4239
refl 9088
law 9123
subst 9122 74 77 760 9124
subst 9091 9092 9054 9121 9125
mulS 20 11
law 9127
subst 9087 9088 9054 9126 9128
= 9082 353
addS 8 0
law 9131
refl 9052
law 9133
subst 9130 8143 12 9132 9134
subst 9083 9084 9054 9129 9135
intro 9136
gen 9137
mp 9057 9081 9138
gen 9139
gen 9140
mp 81 9051 9141
intro 9142
* 185 8
= 8927 9144
imp 71 9145
all 9146
= 51 54
ind 71
= 5719 0
= 0 857
refl 54
law 9152
subst 9151 54 1 1528 9153
subst 9150 1 54 9154 8941
mp 9148 9149 9155
= 8972 0
= 8969 0
+ 70 8
* 9 20
= 0 9160
spec 68 0 760
spec 67 8 9162
refl 9144
law 9164
subst 9161 9144 9159 9163 9165
= 8969 45
refl 8967
law 9168
subst 9167 65 70 760 9169
subst 9158 9159 9144 9166 9170
subst 9157 8967 9144 9171 8975
intro 9172
gen 9173
mp 9147 9156 9174
gen 9175
mp 73 9143 9176
intro 9177
* 9 185
+ 8927 185
= 9179 9180
imp 67 9181
all 9182
+ 51 1
= 5954 9184
ind 67
= 5958 0
+ 5719 1
= 0 9188
add0 51
law 9190
refl 9184
law 9192
subst 9189 9184 51 9191 9193
subst 2255 51 9184 9194 8944
subst 9187 1 9184 9195 5962
mp 9185 9186 9196
* 160 9
= 9198 0
+ 6876 160
= 9200 0
+ 66 9
+ 75 8
+ 9203 160
= 9204 0
+ 66 8
s 9206
+ 9203 20
s 9208
= 9209 0
+ 8967 0
s 9211
+ 8969 8
s 9213
= 9214 0
+ 8967 185
+ 8969 9
= 9217 8145
refl 9216
law 9219
subst 9218 8967 8927 8978 9220
= 0 9217
addS 8967 0
law 9223
subst 9222 9216 9212 9224 9220
subst 9215 9216 9180 9221 9225
= 9209 185
+ 9203 0
+ 445 8
= 9228 9229
+ 5397 0
+ 465 8
= 9231 9232
all 9233
spec 32 65 760
spec 9234 0 9235
spec 9230 8 9236
refl 9207
law 9238
subst 9227 9206 9211 9237 9239
subst 9210 9212 9180 9226 9240
addS 66 8
law 9242
subst 9205 9207 9180 9241 9243
= 9200 8149
subst 9245 64 66 760 6098
subst 9201 9202 9180 9244 9246
mulS 9 0
law 9248
subst 9199 6096 9180 9247 9249
intro 9250
gen 9251
mp 9183 9197 9252
gen 9253
mp 69 9178 9254
intro 9255
* 57 185
= 9257 185
imp 62 9258
all 9259
* 57 1
= 9261 1
ind 62
mul0 57
law 9264
mp 9262 9263 9265
* 57 9
= 9267 0
+ 1323 57
= 9269 0
s 1420
s 1365
= 9272 0
s 61
s 1323
= 9275 185
refl 9274
law 9277
subst 9276 61 0 760 9278
= 9272 185
add0 61
law 9281
refl 9271
law 9283
subst 9280 1420 61 9282 9284
subst 9273 9274 185 9279 9285
addS 61 1
law 9287
subst 9270 9271 185 9286 9288
mulS 57 0
law 9290
subst 9268 2735 185 9289 9291
intro 9292
gen 9293
mp 9260 9266 9294
mp 63 9256 9295
intro 9296
* 8 57
= 9298 0
+ 51 0
+ 5719 8
= 9301 0
= 9301 16
refl 9300
law 9304
subst 9303 51 1 8941 9305
subst 9302 5 0 4223 9306
mulS 0 1
law 9308
subst 9299 9300 0 9307 9309
gen 9310
mp 60 9297 9311
intro 9312
* 1 185
= 9314 1
imp 55 9315
all 9316
* 1 1
= 9318 1
ind 55
mul0 1
law 9321
mp 9319 9320 9322
* 1 9
= 9324 0
= 1167 0
add0 54
law 9327
subst 9326 54 1 760 9328
mulS 1 0
law 9330
subst 9325 1237 1 9329 9331
intro 9332
gen 9333
mp 9317 9323 9334
mp 56 9313 9335
intro 9336
gen 8941
mp 53 9337 9338
intro 9339
= 114 28
imp 9341 6635
= 129 11
imp 9343 1496
all 9344
spec 43 20 760
spec 9345 8 9346
spec 9342 0 9347
= 6260 0
spec 17 8 7802
subst 9349 16 11 9350 760
subst 2940 45 11 9351 6297
mp 39 9348 9352
intro 9353
gen 9354
gen 9355
gen 9356
mp 50 9340 9357
intro 9358
+ 20 185
= 9360 8143
imp 9361 40
imp 41 9362
all 9363
= 1514 2
imp 9365 105
ind 41
subst 8905 2 0 1328 760
subst 216 1514 0 9368 8164
intro 9369
mp 9366 9367 9370
= 8246 12
inj 28 11
law 9373
+ 113 9
= 9375 0
subst 9376 8143 12 9132 760
= 0 9375
addS 20 0
law 9379
refl 9360
law 9381
subst 9378 9360 8246 9380 9382
subst 8249 9360 12 9377 9383
mp 9372 9374 9384
mp 39 760 9385
intro 9386
intro 9387
gen 9388
mp 9364 9371 9389
gen 9390
gen 9391
mp 44 9359 9392
intro 9393
+ 113 21
= 9395 0
+ 217 8
= 9397 0
+ 7824 0
+ 551 0
+ 20 114
= 9400 9401
spec 8710 20 8711
spec 9402 0 9403
= 9397 16
spec 6295 8 6296
refl 22
law 9407
subst 9405 21 7824 9406 9408
subst 9398 9399 34 9404 9409
= 0 9397
+ 217 0
+ 113 28
= 9412 9413
spec 4920 8 4921
spec 9414 0 9415
subst 9411 22 23 9416 9408
subst 9396 22 34 9410 9417
gen 9418
gen 9419
gen 9420
mp 38 9394 9421
intro 9422
+ 20 16
+ 136 20
= 0 9425
spec 4920 0 4921
spec 8709 8 9427
refl 29
law 9429
subst 9426 29 9424 9428 9430
= 9395 114
refl 23
law 9433
subst 9432 11 16 8172 9434
subst 9396 9424 29 9431 9435
subst 9398 23 29 9436 9416
gen 9437
gen 9438
gen 9439
mp 33 9423 9440
intro 9441
+ 21 185
+ 20 8143
= 9443 9444
imp 24 9445
all 9446
+ 11 1
+ 8 2
= 9448 9449
ind 24
+ 21 1
= 9452 0
= 21 28
= 0 1514
refl 2
law 9456
subst 9455 2 0 1328 9457
refl 11
law 9459
subst 9454 0 2 9458 9460
add0 11
law 9462
subst 9453 11 9449 9461 9463
mp 9450 9451 9464
+ 217 9
= 9466 0
s 22
s 9397
= 9469 0
s 23
s 9395
= 9472 0
+ 20 12
+ 113 9085
= 9475 114
= 0 8157
subst 9477 8143 12 9132 8219
refl 9474
law 9479
subst 9476 12 8143 9478 9480
= 0 9475
addS 20 11
law 9483
subst 9482 9474 9471 9484 9480
subst 9473 9474 9444 9481 9485
= 9469 185
refl 9468
law 9488
subst 9487 22 23 760 9489
subst 9470 9471 9444 9486 9490
addS 21 0
law 9492
subst 9467 9468 9444 9491 9493
intro 9494
gen 9495
mp 9447 9465 9496
gen 9497
gen 9498
mp 27 9442 9499
intro 9500
+ 185 8
= 8143 9502
imp 17 9503
all 9504
= 2 5
ind 17
subst 8903 0 5 4226 1328
mp 9506 9507 9508
= 9085 0
s 16
+ 9 20
= 0 9512
spec 14 0 760
spec 13 8 9514
refl 9502
law 9516
subst 9513 9502 9511 9515 9517
= 9085 185
refl 12
law 9520
subst 9519 11 16 760 9521
subst 9510 9511 9502 9518 9522
subst 8158 12 9502 9523 9132
intro 9524
gen 9525
mp 9505 9509 9526
gen 9527
mp 19 9501 9528
intro 9529
+ 9 185
s 8143
= 9531 9532
imp 13 9533
all 9534
+ 185 1
= 9536 7807
ind 13
+ 9 1
= 9539 0
subst 8097 0 2 9458 8119
add0 185
law 9542
subst 9540 185 7807 9541 9543
mp 9537 9538 9544
+ 160 9
= 9546 0
s 10
s 8159
= 9549 0
s 12
s 9085
= 9552 185
refl 9551
law 9554
subst 9553 12 8143 9478 9555
= 9549 185
refl 9548
law 9558
subst 9557 10 12 760 9559
subst 9550 9551 9532 9556 9560
addS 9 0
law 9562
subst 9547 9548 9532 9561 9563
intro 9564
gen 9565
mp 9535 9545 9566
gen 9567
mp 15 9530 9568
intro 9569
+ 1 185
= 9571 185
imp 6 9572
all 9573
ind 6
mp 1236 9575 1334
+ 1 9
= 9577 0
s 5
s 1508
= 9580 185
refl 9579
law 9582
subst 9581 5 0 760 9583
addS 1 0
law 9585
subst 9578 9579 185 9584 9586
intro 9587
gen 9588
mp 9574 9576 9589
mp 7 9570 9590
intro 9591
gen 1328
mp 4 9592 9593"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 9 result3 bodyOk))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (n1 + n1)) + n2) = (n0 + n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ ((n1 + n1) + (Nat.succ 0))) + n2) = (n0 + n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + n0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n0 + n3) = n1) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (n2 = n3)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (Nat.succ 0))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n3) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = (n2 + n3))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n4) = (n2 + n3)) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((n1 + (Nat.succ 0)) + (n0 * n6))) → False)) → False) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (n1 + n1)) + n2) = (n0 + n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ ((n1 + n1) + (Nat.succ 0))) + n2) = (n0 + n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + n0))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = n1))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = n1))))) → (((n0 + n3) = n1) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → (n2 = n3)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n2) = n1))))) → ((((n0 = 0) → (n3 = (Nat.succ 0))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n3) = (Nat.succ 0)))))) → ((((n0 = 0) → (n4 = (n2 + n3))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n4) = (n2 + n3)))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((n1 + (Nat.succ 0)) + (n0 * n6)))))))))))))))))) :=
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
