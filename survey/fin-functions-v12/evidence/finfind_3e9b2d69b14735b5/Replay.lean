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
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
= 32 0
imp 82 10
all 83
imp 84 10
z
s 86
s 87
+ 88 2
* 31 4
s 90
= 89 91
imp 92 10
all 93
imp 94 10
v n5
* 2 91
+ 97 87
= 96 98
imp 99 10
all 100
imp 101 10
imp 102 10
imp 95 103
imp 104 10
imp 105 10
imp 85 106
all 107
* 31 0
s 109
= 89 110
imp 111 10
all 112
imp 113 10
* 2 110
+ 115 87
= 4 116
imp 117 10
all 118
imp 119 10
imp 120 10
imp 114 121
imp 122 10
+ 14 2
= 124 6
imp 125 10
all 126
imp 127 10
imp 123 128
imp 108 129
all 130
all 131
all 132
all 133
= 32 14
imp 135 10
all 136
imp 137 10
imp 123 10
imp 138 139
imp 140 10
imp 141 10
all 142
imp 143 10
imp 138 106
all 145
imp 146 10
imp 123 147
imp 148 10
imp 149 10
imp 138 150
imp 151 10
imp 152 10
all 153
imp 154 10
imp 144 155
all 156
all 157
all 158
imp 159 10
imp 134 160
imp 161 10
imp 162 10
imp 81 163
imp 164 10"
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
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
imp 186 89
imp 717 204
all 718
all 719
s 51
+ 721 1
= 722 425
imp 723 89
all 724
imp 725 89
* 1 425
+ 727 51
= 364 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
imp 735 89
imp 423 736
all 737
* 6 112
s 739
= 722 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 51
= 127 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
imp 753 108
imp 738 754
all 755
all 756
all 757
all 758
imp 753 89
imp 379 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 379 736
all 766
imp 767 89
imp 753 768
imp 769 89
imp 770 89
imp 379 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 765 776
all 777
all 778
all 779
imp 780 89
imp 759 781
imp 782 89
hyp
mp 716 784 784
imp 379 89
spec 719 1 784
spec 718 5 787
spec 737 1 784
mp 379 789 784
mp 753 790 784
intro 791
mp 786 788 792
intro 793
intro 794
gen 795
gen 796
gen 797
gen 798
mp 759 784 799
= 7 168
imp 801 89
all 802
imp 803 89
imp 804 760
imp 805 89
imp 806 89
all 807
imp 808 89
imp 804 771
imp 810 89
imp 811 89
all 812
imp 813 89
imp 809 814
imp 777 815
all 816
= 7 0
imp 818 89
all 819
imp 820 89
* 6 17
s 822
= 722 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 51
= 112 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
imp 836 89
imp 821 837
imp 838 89
imp 839 89
all 840
imp 841 89
all 761
imp 843 89
imp 836 844
imp 845 89
imp 846 89
imp 821 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 842 852
ind 777
imp 821 771
imp 855 89
imp 856 89
all 857
imp 858 89
spec 181 1 784
= 169 0
imp 861 89
all 862
imp 863 89
imp 97 186
imp 864 865
= 665 17
imp 867 89
all 868
imp 869 89
= 665 5
imp 871 89
all 872
imp 873 89
imp 108 874
imp 870 875
all 876
spec 125 193 784
spec 877 0 878
spec 866 1 879
mp 821 880 784
spec 97 1 784
mp 97 881 882
mp 180 860 883
intro 884
dne 885
intro 886
mp 836 784 784
intro 888
intro 889
mp 838 784 890
intro 891
dne 892
mp 836 887 893
intro 894
mp 821 784 784
intro 896
intro 897
mp 838 784 898
intro 899
dne 900
mp 821 895 901
intro 902
mp 839 903 784
mp 859 784 904
intro 905
gen 906
mp 841 784 907
intro 908
dne 909
intro 910
mp 853 854 911
imp 765 89
* 6 364
s 914
= 722 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 51
= 512 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
imp 928 89
imp 379 929
all 930
imp 931 89
imp 735 932
imp 933 89
imp 934 89
imp 287 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 1 5
imp 941 89
imp 737 89
imp 943 89
all 944
imp 945 89
spec 944 1 784
spec 210 1 784
spec 209 5 948
spec 252 1 784
spec 251 5 950
mp 804 951 784
mp 204 949 952
mp 942 953 784
mp 379 784 954
mp 753 955 784
intro 956
mp 762 947 957
intro 958
mp 946 784 959
intro 960
dne 961
mp 940 784 962
intro 963
= 169 168
imp 965 89
all 966
imp 967 89
= 722 303
imp 969 89
all 970
imp 971 89
+ 317 51
= 127 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 738 89
imp 980 981
imp 982 89
imp 983 89
imp 968 984
imp 985 89
spec 938 5 784
spec 92 6 784
mp 968 784 988
subst 735 1 5 784 784
mp 980 784 990
= 7 127
imp 992 89
all 993
imp 994 89
imp 995 929
imp 996 89
imp 997 89
all 998
imp 999 89
spec 998 1 784
mp 423 784 784
mp 735 1002 784
intro 1003
mp 943 1001 1004
intro 1005
mp 1000 784 1006
intro 1007
intro 1008
gen 1009
mp 738 991 1010
intro 1011
mp 983 989 1012
intro 1013
mp 986 987 1014
intro 1015
mp 940 784 1016
intro 1017
mp 942 964 1018
intro 1019
dne 1020
intro 1021
mp 753 784 784
intro 1023
intro 1024
mp 805 784 1025
intro 1026
dne 1027
mp 753 1022 1028
intro 1029
mp 804 784 784
intro 1031
intro 1032
mp 805 784 1033
intro 1034
dne 1035
mp 804 1030 1036
intro 1037
mp 806 1038 784
mp 940 784 1039
intro 1040
gen 1041
mp 808 784 1042
intro 1043
dne 1044
mp 814 784 1045
intro 1046
mp 765 784 784
spec 938 1 784
= 25 168
imp 1050 89
all 1051
imp 1052 89
= 169 112
imp 1054 89
all 1055
imp 1056 89
imp 121 186
imp 1057 1058
spec 877 5 878
spec 1059 6 1060
mp 379 1061 784
spec 102 5 784
mp 1053 1062 1063
mp 804 784 1064
mp 767 1023 784
intro 1066
mp 770 1065 1067
intro 1068
mp 811 1049 1069
intro 1070
intro 1071
mp 767 784 784
intro 1073
intro 1074
mp 769 784 1075
intro 1076
dne 1077
mp 767 1072 1078
intro 1079
mp 769 784 1025
intro 1081
dne 1082
mp 753 1080 1083
intro 1084
mp 770 784 784
intro 1086
intro 1087
mp 772 784 1088
intro 1089
dne 1090
mp 770 1085 1091
intro 1092
mp 379 784 784
intro 1094
intro 1095
mp 772 784 1096
intro 1097
dne 1098
mp 379 1093 1099
intro 1100
mp 773 1101 784
mp 940 784 1102
intro 1103
gen 1104
mp 775 1048 1105
intro 1106
dne 1107
mp 814 784 1108
intro 1109
mp 913 1047 1110
intro 1111
dne 1112
intro 1113
intro 1114
gen 1115
mp 817 912 1116
gen 1117
gen 1118
mp 780 800 1119
intro 1120
mp 783 785 1121
intro 1122
intro 1123
imp 204 89
spec 559 1 784
spec 558 5 1126
mp 1125 1127 784
mp 186 784 1128
intro 1129
dne 1130
intro 1131
gen 1132
gen 1133
mp 720 1124 1134
intro 1135
imp 363 268
imp 229 1137
all 1138
+ 364 17
+ 1140 1
= 1141 5
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1139 1146
imp 1147 89
imp 1148 89
imp 229 1149
imp 1150 89
imp 1151 89
all 1152
+ 512 112
+ 1154 1
= 1155 5
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 271 1160
imp 1161 89
imp 1162 89
imp 229 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
spec 281 113 784
spec 1168 5 1169
* 563 5
s 1171
= 562 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
= 169 519
imp 1186 89
all 1187
imp 1188 89
* 168 690
s 1190
= 7 1191
imp 1192 89
all 1193
imp 1194 89
v n9
* 1 1191
+ 1197 5
= 1196 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1195 1203
imp 1204 89
imp 1205 325
imp 1189 1206
all 1207
all 1208
imp 1209 89
imp 1185 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 699 650
imp 683 1219
all 1220
all 1221
imp 1222 89
all 1223
+ 364 1
= 1225 5
imp 1226 89
all 1227
imp 1228 89
= 8 364
imp 1230 89
all 1231
imp 1232 89
imp 1233 268
imp 229 1234
all 1235
+ 512 1
= 1237 5
imp 1238 89
all 1239
imp 1240 89
imp 1205 650
imp 1189 1242
all 1243
all 1244
imp 1245 89
all 1246
imp 1247 89
imp 1241 1248
imp 1236 1249
imp 229 1250
+ 519 1
= 1252 5
imp 1253 89
all 1254
imp 1255 89
* 168 1196
s 1257
= 7 1258
imp 1259 89
all 1260
imp 1261 89
v n10
* 1 1258
+ 1264 5
= 1263 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1262 1270
imp 1271 89
imp 1272 650
imp 511 1273
all 1274
all 1275
imp 1276 89
all 1277
imp 1278 89
imp 1256 1279
imp 271 1280
imp 229 1281
all 1282
+ 690 1
= 1284 5
imp 1285 89
all 1286
imp 1287 89
v n11
= 1289 521
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 518 1294
imp 1295 89
imp 1296 650
imp 511 1297
all 1298
all 1299
imp 1300 89
all 1301
imp 1302 89
imp 1288 1303
imp 271 1304
imp 229 1305
all 1306
all 1307
spec 663 127 784
spec 1308 112 1309
spec 1283 17 1310
spec 1251 1 1311
mp 229 1312 784
mp 1139 1313 784
= 1225 1140
imp 1315 89
all 1316
imp 1317 89
= 1237 1154
imp 1319 89
all 1320
imp 1321 89
imp 1159 1241
imp 1322 1323
= 1252 17
imp 1325 89
all 1326
imp 1327 89
imp 108 1256
imp 1328 1329
all 1330
+ 127 5
spec 125 127 784
spec 1331 1332 1333
spec 1324 1 1334
= 1332 1332
spec 1316 5 784
refl 1332
law 1338
mp 1336 1337 1339
intro 1340
mp 1318 1335 1341
mp 1145 1342 784
mp 1229 1314 1343
+ 563 1
s 512
* 1346 5
s 1347
= 1345 1348
imp 1349 89
all 1350
imp 1351 89
* 1 1348
+ 1353 364
= 17 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1352 1359
imp 1360 89
= 169 690
imp 1362 89
all 1363
imp 1364 89
imp 1272 325
imp 1365 1366
all 1367
all 1368
imp 1369 89
imp 1361 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 563 112
s 1379
= 562 1380
imp 1381 89
all 1382
imp 1383 89
* 1 1380
+ 1385 127
= 5 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1384 1391
imp 1392 89
= 7 381
imp 1394 89
all 1395
imp 1396 89
* 1 381
+ 1398 5
= 127 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
= 112 1399
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1397 1411
imp 1412 89
imp 1406 1413
imp 1189 1414
all 1415
all 1416
imp 1417 89
imp 1393 1418
imp 1419 89
imp 1420 89
all 1421
imp 1233 416
imp 229 1423
all 1424
= 8 512
imp 1426 89
all 1427
imp 1428 89
imp 1429 497
imp 229 1430
all 1431
* 1346 127
s 1433
= 169 1434
imp 1435 89
all 1436
imp 1437 89
* 1 1434
+ 1439 17
= 5 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1438 1445
imp 1446 89
= 364 521
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 518 1452
imp 1453 89
imp 1454 535
imp 1365 1455
all 1456
all 1457
imp 1458 89
imp 1447 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 264 1464
imp 1432 1465
imp 493 1466
imp 264 368
imp 229 1468
all 1469
= 169 384
imp 1471 89
all 1472
imp 1473 89
* 1 384
+ 1475 17
= 5 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
= 512 692
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 689 1488
imp 1489 89
= 112 692
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 689 1495
imp 1496 89
imp 1490 1497
imp 511 1498
all 1499
all 1500
imp 1501 89
imp 1483 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 363 1507
imp 1470 1508
imp 359 1509
all 1510
spec 551 1 784
spec 550 5 1512
spec 1511 112 1513
spec 1467 17 1514
mp 225 1515 784
mp 1425 1516 784
= 1155 17
imp 1518 89
all 1519
imp 1520 89
= 113 1154
imp 1522 89
all 1523
imp 1524 89
+ 519 127
= 128 1526
imp 1527 89
all 1528
imp 1529 89
+ 1526 1
= 1531 5
imp 1532 89
all 1533
imp 1534 89
imp 1535 635
imp 1530 1536
= 1225 17
imp 1538 89
all 1539
imp 1540 89
imp 108 1229
imp 1541 1542
all 1543
spec 125 17 784
spec 1544 1140 1545
spec 1537 5 1546
+ 17 364
= 1548 1140
spec 1523 364 784
+ 1 112
= 113 1551
spec 15 17 784
spec 1552 364 1553
mp 1549 1550 1554
intro 1555
mp 1525 1547 1556
mp 1521 1557 784
mp 117 1517 1558
+ 1346 1
s 519
* 1561 5
s 1562
= 1560 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 512
= 17 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
= 169 1196
imp 1577 89
all 1578
imp 1579 89
* 168 1263
s 1581
= 7 1582
imp 1583 89
all 1584
imp 1585 89
* 1 1582
+ 1587 5
= 1289 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1586 1593
imp 1594 89
imp 1595 325
imp 1580 1596
all 1597
all 1598
imp 1599 89
imp 1576 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
spec 1606 1 784
imp 1205 1413
imp 1189 1610
all 1611
all 1612
imp 1613 89
imp 1393 1614
imp 1615 89
spec 1373 17 784
mp 1393 784 784
= 665 690
imp 1619 89
all 1620
imp 1621 89
* 283 512
s 1623
= 7 1624
imp 1625 89
all 1626
imp 1627 89
* 1 1624
+ 1629 5
= 364 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1628 1635
imp 1636 89
= 127 1630
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1628 1642
imp 1643 89
imp 1637 1644
imp 1622 1645
= 364 692
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 689 1651
imp 1652 89
imp 1490 1653
imp 1580 1654
all 1655
spec 1656 5 784
spec 1646 1 1657
mp 1189 1658 784
* 283 1196
s 1660
= 7 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 5
= 1263 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1674 1637
imp 1622 1675
imp 1595 1490
imp 1580 1677
all 1678
spec 1679 5 784
spec 1676 1 1680
mp 1189 1681 784
mp 1205 1682 784
mp 1406 1659 1683
intro 1684
intro 1685
gen 1686
gen 1687
mp 1613 1618 1688
intro 1689
mp 1616 1617 1690
intro 1691
mp 1375 1609 1692
intro 1693
intro 1694
mp 1417 784 784
intro 1696
intro 1697
mp 1419 784 1698
intro 1699
dne 1700
mp 1417 1695 1701
intro 1702
intro 1618
intro 1704
mp 1419 784 1705
intro 1706
dne 1707
mp 1393 1703 1708
intro 1709
mp 1420 1710 784
mp 1608 784 1711
intro 1712
gen 1713
mp 1422 1559 1714
intro 1715
dne 1716
mp 1378 784 1717
intro 1718
gen 1719
mp 1224 1344 1720
intro 1721
dne 1722
intro 1723
mp 1145 784 784
intro 1725
intro 1726
mp 1147 784 1727
intro 1728
dne 1729
mp 1145 1724 1730
intro 1731
mp 1139 784 784
intro 1733
intro 1734
mp 1147 784 1735
intro 1736
dne 1737
mp 1139 1732 1738
intro 1739
mp 1148 784 784
intro 1741
intro 1742
mp 1150 784 1743
intro 1744
dne 1745
mp 1148 1740 1746
intro 1747
mp 229 784 784
intro 1749
intro 1750
mp 1150 784 1751
intro 1752
dne 1753
mp 229 1748 1754
intro 1755
mp 1151 1756 784
mp 1218 784 1757
intro 1758
gen 1759
mp 1153 1170 1760
intro 1761
dne 1762
gen 1763
gen 1764
gen 1765
gen 1766
mp 716 1136 1767
intro 1768
= 169 127
imp 1770 89
all 1771
imp 1772 89
imp 699 1413
imp 1773 1774
all 1775
all 1776
imp 1777 89
all 1778
imp 1779 89
imp 264 1780
all 1781
= 25 17
imp 1783 89
all 1784
imp 1785 89
spec 1781 5 784
spec 92 5 784
mp 1786 1787 1788
intro 1789
= 169 561
imp 1791 89
all 1792
imp 1793 89
imp 1794 1774
all 1795
all 1796
imp 1797 89
all 1798
imp 1799 89
imp 423 1800
imp 1781 1801
all 1802
= 2 17
imp 1804 89
all 1805
imp 1806 89
imp 864 651
all 1808
all 1809
imp 1810 89
all 1811
imp 1812 89
imp 1807 1813
ind 1781
= 512 1399
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1397 1820
imp 1821 89
= 0 318
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 307 1827
imp 1828 89
imp 1822 1829
imp 864 1830
all 1831
all 1832
spec 1811 0 784
= 169 17
imp 1835 89
all 1836
imp 1837 89
spec 181 5 784
= 665 0
imp 1840 89
all 1841
imp 1842 89
imp 97 874
imp 1843 1844
= 562 17
imp 1846 89
all 1847
imp 1848 89
= 562 5
imp 1850 89
all 1851
imp 1852 89
imp 108 1853
imp 1849 1854
all 1855
spec 125 6 784
spec 1856 0 1857
spec 1845 5 1858
mp 864 1859 784
spec 97 5 784
mp 1807 1860 1861
mp 1838 1839 1862
intro 1863
dne 1864
intro 1865
intro 1866
gen 1867
gen 1868
mp 1833 1834 1869
intro 1870
intro 1871
mp 1814 1815 1872
mp 264 784 784
= 169 563
imp 1875 89
all 1876
imp 1877 89
imp 1205 535
imp 1878 1879
all 1880
all 1881
imp 1882 89
all 1883
imp 1884 89
= 519 1630
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1628 1890
imp 1891 89
imp 1892 89
all 1893
imp 699 89
all 1895
imp 1896 89
= 1196 318
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 307 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
all 1907
spec 335 364 784
spec 1908 127 1909
spec 1897 5 1910
= 169 1346
imp 1912 89
all 1913
imp 1914 89
imp 1272 1497
imp 1915 1916
all 1917
all 1918
imp 1919 89
all 1920
imp 1921 89
* 561 364
s 1923
= 169 1924
imp 1925 89
all 1926
imp 1927 89
* 1 1924
+ 1929 17
= 5 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1928 1935
imp 1936 89
imp 1653 1497
imp 683 1938
all 1939
all 1940
imp 1941 89
imp 1937 1942
imp 1943 89
imp 1944 89
all 1945
= 216 364
imp 1947 89
all 1948
imp 1949 89
= 59 512
imp 1951 89
all 1952
imp 1953 89
imp 1233 1954
imp 229 1955
all 1956
* 563 512
s 1958
= 169 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 17
= 5 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
= 512 1198
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1195 1977
imp 1978 89
= 112 1198
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1195 1984
imp 1985 89
imp 1979 1986
imp 1189 1987
all 1988
all 1989
imp 1990 89
imp 1972 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1233 1996
imp 1957 1997
imp 1950 1998
= 216 512
imp 2000 89
all 2001
imp 2002 89
= 59 519
imp 2004 89
all 2005
imp 2006 89
imp 264 2007
imp 229 2008
all 2009
* 283 519
s 2011
= 169 2012
imp 2013 89
all 2014
imp 2015 89
* 1 2012
+ 2017 17
= 5 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2016 2023
imp 2024 89
= 519 1265
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 1262 2030
imp 2031 89
= 112 1265
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 1262 2037
imp 2038 89
imp 2032 2039
imp 511 2040
all 2041
all 2042
imp 2043 89
imp 2025 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 1429 2049
imp 2010 2050
imp 2003 2051
all 2052
= 690 521
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 518 2058
imp 2059 89
imp 2060 535
imp 511 2061
all 2062
all 2063
imp 2064 89
imp 507 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 264 2070
imp 500 2071
imp 493 2072
all 2073
all 2074
spec 551 5 784
spec 2075 112 2076
spec 2053 17 2077
spec 1999 1 2078
mp 359 2079 784
= 8 519
imp 2081 89
all 2082
imp 2083 89
imp 2084 1954
imp 229 2085
spec 2086 1 784
mp 229 2087 784
= 128 512
imp 2089 89
all 2090
imp 2091 89
= 25 364
imp 2093 89
all 2094
imp 2095 89
imp 1229 108
imp 2096 2097
spec 125 1 784
spec 124 112 2099
spec 2098 364 2100
mp 363 2101 784
mp 2092 2102 784
mp 1429 2088 2103
intro 2104
intro 2105
gen 2106
mp 371 2080 2107
= 1252 127
imp 2109 89
all 2110
imp 2111 89
= 25 690
imp 2113 89
all 2114
imp 2115 89
imp 1288 108
imp 2116 2117
spec 124 512 2099
spec 2118 112 2119
* 561 519
s 2121
= 7 2122
imp 2123 89
all 2124
imp 2125 89
* 1 2122
+ 2127 5
= 690 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2126 2133
imp 2134 89
= 8 690
imp 2136 89
all 2137
imp 2138 89
imp 2135 2139
= 8 1196
imp 2141 89
all 2142
imp 2143 89
imp 1205 2144
all 2145
= 1263 318
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 307 2151
imp 2152 89
= 8 1263
imp 2154 89
all 2155
imp 2156 89
imp 2153 2157
all 2158
all 2159
spec 556 512 784
spec 2160 364 2161
spec 2146 17 2162
spec 2140 1 2163
mp 1892 2164 784
mp 2084 2120 2165
mp 2112 2166 784
mp 363 2108 2167
= 169 1561
imp 2169 89
all 2170
imp 2171 89
imp 1595 1986
imp 2172 2173
all 2174
all 2175
imp 2176 89
all 2177
imp 2178 89
spec 2177 1 784
= 5 364
imp 2181 89
= 665 519
imp 2183 89
all 2184
imp 2185 89
* 283 690
s 2187
= 7 2188
imp 2189 89
all 2190
imp 2191 89
* 1 2188
+ 2193 5
= 512 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2192 2199
imp 2200 89
= 127 2194
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2192 2206
imp 2207 89
imp 2201 2208
imp 2186 2209
= 364 1265
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 1262 2215
imp 2216 89
imp 2032 2217
imp 1365 2218
all 2219
spec 2220 5 784
spec 2210 1 2221
mp 683 2222 784
* 283 1263
s 2224
= 7 2225
imp 2226 89
all 2227
imp 2228 89
* 1 2225
+ 2230 5
= 1289 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
imp 2238 2201
imp 2186 2239
* 168 1289
s 2241
= 7 2242
imp 2243 89
all 2244
imp 2245 89
v n12
* 1 2242
+ 2248 5
= 2247 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2246 2254
imp 2255 89
imp 2256 2032
imp 1365 2257
all 2258
spec 2259 5 784
spec 2240 1 2260
mp 683 2261 784
mp 1272 2262 784
mp 1653 2223 2263
intro 2264
= 25 512
imp 2266 89
all 2267
imp 2268 89
= 17 1
imp 2270 89
imp 2271 874
imp 121 2272
spec 210 5 784
spec 2273 364 2274
= 665 6
imp 2276 89
all 2277
imp 2278 89
imp 2279 121
spec 252 5 784
spec 2280 364 2281
mp 1915 2282 784
mp 2269 2275 2283
mp 2182 2284 784
mp 683 2265 2285
mp 1497 784 2286
intro 2287
* 6 690
s 2289
= 169 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 17
= 127 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
= 1 17
refl 5
law 2305
subst 2304 5 364 784 2306
* 1346 1196
s 2308
= 7 2309
imp 2310 89
all 2311
imp 2312 89
* 1 2309
+ 2314 5
= 1263 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2313 2320
imp 2321 89
* 1561 690
s 2323
= 7 2324
imp 2325 89
all 2326
imp 2327 89
* 1 2324
+ 2329 5
= 127 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2328 2335
imp 2336 89
= 562 2309
imp 2338 89
all 2339
imp 2340 89
+ 2314 127
= 1263 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2341 2347
imp 2348 89
* 1561 1263
s 2350
= 1345 2351
imp 2352 89
all 2353
imp 2354 89
* 1 2351
+ 2356 364
= 1289 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2355 2362
imp 2363 89
= 7 2351
imp 2365 89
all 2366
imp 2367 89
+ 2356 5
= 1289 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2368 2374
imp 2375 89
= 127 1
imp 2376 2377
imp 2364 2378
s 690
* 2380 1289
s 2381
= 169 2382
imp 2383 89
all 2384
imp 2385 89
* 1 2382
+ 2387 17
= 2247 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2386 2393
imp 2394 89
= 7 2382
imp 2396 89
all 2397
imp 2398 89
+ 2387 5
= 2247 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2399 2405
imp 2406 89
imp 2407 104
imp 2395 2408
all 2409
* 283 2247
s 2411
= 169 2412
imp 2413 89
all 2414
imp 2415 89
v n13
* 1 2412
+ 2418 17
= 2417 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2416 2424
imp 2425 89
= 7 2412
imp 2427 89
all 2428
imp 2429 89
+ 2418 5
= 2417 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 2438 104
imp 2426 2439
all 2440
all 2441
v n14
= 2443 462
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 460 2448
imp 2449 89
= 2443 617
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 616 2455
imp 2456 89
imp 2457 104
imp 2450 2458
all 2459
all 2460
all 2461
spec 630 1196 784
spec 2462 690 2463
spec 2442 364 2464
spec 2410 112 2465
spec 2379 1 2466
mp 2349 2467 784
mp 2322 2468 784
subst 2337 112 1 2469 784
intro 2470
* 6 1263
s 2472
= 169 2473
imp 2474 89
all 2475
imp 2476 89
* 1 2473
+ 2478 17
= 1289 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2477 2484
imp 2485 89
= 1 512
refl 364
law 2488
subst 2487 364 5 2307 2489
subst 2486 5 364 2490 784
mp 2322 2471 2491
subst 2303 364 5 2307 2492
mp 1497 784 2493
intro 2494
mp 2182 2288 2495
intro 2496
dne 2497
intro 2498
intro 2499
gen 2500
gen 2501
mp 1919 2180 2502
intro 2503
intro 2504
mp 1941 784 784
intro 2506
intro 2507
mp 1943 784 2508
intro 2509
dne 2510
mp 1941 2505 2511
intro 2512
mp 1937 784 784
intro 2514
intro 2515
mp 1943 784 2516
intro 2517
dne 2518
mp 1937 2513 2519
intro 2520
mp 1944 2521 784
mp 2179 784 2522
intro 2523
gen 2524
mp 1946 2168 2525
intro 2526
dne 2527
mp 1922 784 2528
intro 2529
gen 2530
mp 1894 1911 2531
intro 2532
dne 2533
mp 1885 784 2534
intro 2535
gen 2536
mp 1779 1874 2537
intro 2538
dne 2539
intro 2540
imp 186 108
imp 1053 2542
spec 124 193 2099
spec 2543 17 2544
spec 102 1 784
mp 102 2545 2546
mp 423 2547 784
mp 264 2541 2548
intro 2549
intro 2550
gen 2551
mp 1803 1873 2552
mp 1782 1790 2553
intro 2554
intro 2555
intro 2556
gen 2557
gen 2558
gen 2559
gen 2560
mp 664 1769 2561
intro 2562
+ 470 5
= 2564 364
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 616 2569
imp 2570 89
+ 470 17
= 2572 364
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 460 2577
imp 2578 89
= 665 1924
imp 2580 89
all 2581
imp 2582 89
* 1924 1
+ 2584 112
= 2585 512
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
= 7 1924
imp 2593 89
all 2594
imp 2595 89
+ 2584 5
= 2597 512
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 2604 2270
imp 2592 2605
* 1959 1
+ 2607 17
= 2608 519
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 1963 2613
imp 2614 89
= 7 1959
imp 2616 89
all 2617
imp 2618 89
+ 2607 5
= 2620 519
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2619 2625
imp 2626 89
imp 2627 104
imp 2615 2628
all 2629
= 587 690
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 586 2635
imp 2636 89
= 289 690
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 287 2642
imp 2643 89
imp 2644 104
imp 2637 2645
all 2646
all 2647
spec 606 127 784
spec 2648 302 2649
spec 2630 5 2650
spec 2606 1 2651
+ 1929 5
= 512 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2596 2658
imp 2659 89
imp 2660 2604
* 514 1
+ 2662 5
= 2663 519
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 518 2668
imp 2669 89
imp 528 2670
all 2671
= 690 318
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 307 2677
imp 2678 89
= 309 690
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 307 2684
imp 2685 89
imp 2679 2686
all 2687
all 2688
spec 611 127 784
spec 2689 112 2690
spec 2672 17 2691
spec 2661 5 2692
mp 469 2693 784
mp 2579 2652 2694
spec 2661 1 2692
mp 624 2696 784
mp 2571 2695 2697
intro 2698
intro 2699
gen 2700
gen 2701
gen 2702
gen 2703
gen 2704
mp 631 2563 2705
intro 2706
mp 307 784 784
intro 2708
intro 2709
mp 324 784 2710
intro 2711
dne 2712
mp 307 784 2713
mp 322 784 784
intro 2715
intro 2716
mp 324 784 2717
intro 2718
dne 2719
spec 2574 1 784
* 428 5
+ 2722 17
= 2723 1
= 1 364
refl 127
law 2726
subst 2725 127 318 784 2727
= 2723 42
= 470 461
spec 66 303 784
spec 2730 1 2731
refl 309
law 2733
subst 2729 308 317 2732 2734
subst 2724 318 127 2728 2735
mp 310 2721 2736
intro 2737
mp 2576 784 2738
intro 2739
gen 2740
mp 321 2720 2741
intro 2742
dne 2743
mp 313 2714 2744
intro 2745
intro 2746
gen 2747
gen 2748
gen 2749
gen 2750
mp 612 2707 2751
intro 2752
imp 573 89
all 2754
= 112 17
+ 568 17
= 569 2757
+ 1 127
= 2759 1551
= 127 112
imp 2760 2761
+ 1 364
= 2763 13
= 364 5
imp 2764 2765
all 2766
spec 46 112 784
spec 2767 17 2768
spec 2762 568 2769
* 563 17
+ 2771 127
= 2772 1
= 512 1
* 563 1
+ 2775 112
+ 2771 112
= 2776 2777
imp 264 2270
imp 121 2779
spec 214 5 784
spec 2780 1 2781
= 665 563
imp 2783 89
all 2784
imp 2785 89
= 562 1346
imp 2787 89
all 2788
imp 2789 89
+ 1171 112
= 2791 512
+ 2775 127
= 2793 512
imp 2794 204
imp 2792 2795
imp 2790 2796
= 1345 1561
imp 2798 89
all 2799
imp 2800 89
+ 1347 127
= 2802 519
* 1346 1
+ 2804 364
= 2805 519
imp 2806 204
imp 2803 2807
imp 2801 2808
all 2809
= 1560 2380
imp 2811 89
all 2812
imp 2813 89
+ 1562 364
= 2815 690
* 1561 1
+ 2817 17
= 2818 690
imp 2819 204
imp 2816 2820
imp 2814 2821
all 2822
all 2823
s 1196
= 562 2825
imp 2826 89
all 2827
imp 2828 89
* 2380 5
+ 2830 112
= 2831 1196
* 2380 1
+ 2833 17
= 2834 1196
imp 2835 204
imp 2832 2836
imp 2829 2837
all 2838
all 2839
all 2840
= 569 1263
= 572 1263
imp 2843 204
imp 2842 2844
imp 567 2845
all 2846
all 2847
all 2848
all 2849
spec 581 364 784
spec 2850 127 2851
spec 2841 17 2852
spec 2824 112 2853
spec 2810 1 2854
spec 2797 5 2855
mp 2786 2856 784
mp 573 2857 784
mp 570 2858 784
mp 108 2782 2859
= 1345 1346
imp 2861 89
all 2862
imp 2863 89
= 2772 512
= 2776 512
imp 2866 264
imp 2865 2867
imp 2864 2868
= 1560 1561
imp 2870 89
all 2871
imp 2872 89
+ 1347 364
= 2874 519
+ 2804 127
= 2876 519
imp 2877 204
imp 2875 2878
imp 2873 2879
all 2880
+ 1561 1
= 2882 2380
imp 2883 89
all 2884
imp 2885 89
+ 1562 512
= 2887 690
imp 2888 2820
imp 2886 2889
all 2890
all 2891
spec 2841 112 2852
spec 2892 17 2893
spec 2881 5 2894
spec 2869 1 2895
mp 567 2896 784
mp 570 2897 784
mp 573 2898 784
mp 204 2860 2899
subst 2304 5 1 2900 2306
refl 1
law 2902
subst 941 1 5 2901 2903
refl 2757
law 2905
subst 2778 5 1 2904 2906
= 1 2791
refl 572
law 2909
subst 2908 572 364 784 2910
subst 2774 572 2757 2907 2911
subst 2773 364 2757 2912 784
mp 2758 2770 2913
mp 2756 784 2914
intro 2915
gen 2916
mp 2755 784 2917
intro 2918
dne 2919
mp 37 784 2920
intro 2921
gen 2922
mp 590 784 2923
intro 2924
dne 2925
intro 2926
mp 598 784 784
intro 2928
intro 2929
mp 600 784 2930
intro 2931
dne 2932
mp 598 2927 2933
intro 2934
mp 287 784 784
intro 2936
intro 2937
mp 600 784 2938
intro 2939
dne 2940
mp 287 2935 2941
intro 2942
mp 601 2943 784
intro 2944
mp 591 784 784
intro 2946
intro 2947
mp 593 784 2948
intro 2949
dne 2950
mp 591 2945 2951
intro 2952
mp 586 784 784
intro 2954
intro 2955
mp 593 784 2956
intro 2957
dne 2958
mp 586 2953 2959
intro 2960
mp 594 2961 784
intro 2962
intro 2963
gen 2964
gen 2965
gen 2966
gen 2967
mp 607 2753 2968
intro 2969
s 2772
+ 2971 1
= 2972 2772
imp 2973 89
all 2974
imp 2975 89
spec 181 569 784
+ 2791 1
= 2978 2772
imp 2979 89
all 2980
imp 2981 89
= 2972 2791
imp 2983 89
all 2984
imp 2985 89
* 1346 112
+ 2987 364
s 2988
+ 2989 1
* 1346 17
+ 2991 127
= 2990 2992
imp 2993 89
all 2994
imp 2995 89
+ 2992 1
= 2997 5
imp 2998 89
all 2999
imp 3000 89
= 2990 5
imp 3002 89
all 3003
imp 3004 89
imp 3001 3005
imp 2996 3006
* 1561 127
+ 3008 512
s 3009
+ 3010 1
= 3011 17
imp 3012 89
all 3013
imp 3014 89
= 3011 5
imp 3016 89
all 3017
imp 3018 89
imp 108 3019
imp 3015 3020
all 3021
s 569
spec 125 3023 784
spec 3022 572 3024
spec 3007 569 3025
+ 2771 563
+ 3027 1
= 3028 2791
imp 3029 89
all 3030
imp 3031 89
= 2972 3027
imp 3033 89
all 3034
imp 3035 89
+ 2987 1346
= 2990 3037
imp 3038 89
all 3039
imp 3040 89
+ 3037 1
= 3042 5
imp 3043 89
all 3044
imp 3045 89
imp 3046 3005
imp 3041 3047
+ 568 561
spec 3022 3049 3024
spec 3048 572 3050
+ 2771 561
+ 3052 1
= 3053 3027
imp 3054 89
all 3055
imp 3056 89
= 2972 3052
imp 3058 89
all 3059
imp 3060 89
+ 2987 563
= 2990 3062
imp 3063 89
all 3064
imp 3065 89
+ 3062 1
= 3067 5
imp 3068 89
all 3069
imp 3070 89
imp 3071 3005
imp 3066 3072
+ 568 283
spec 3022 3074 3024
spec 3073 3049 3075
= 3023 3074
= 2971 1
imp 3078 3005
spec 110 3023 784
spec 3079 3074 3080
= 1 3052
addS 568 112
law 3083
refl 3074
law 3085
subst 3082 3074 3023 3084 3086
mp 3077 3081 3087
mp 3061 3076 3088
+ 2771 1
= 3090 2771
imp 3091 89
all 3092
imp 3093 89
+ 2987 1
= 3095 2987
imp 3096 89
all 3097
imp 3098 89
= 1345 5
imp 3100 89
all 3101
imp 3102 89
+ 2987 5
= 3067 3104
imp 3105 89
all 3106
imp 3107 89
imp 3103 3108
imp 3099 3109
+ 3008 1
= 3111 3008
imp 3112 89
all 3113
imp 3114 89
+ 3008 17
+ 3116 1
+ 3008 5
= 3117 3118
imp 3119 89
all 3120
imp 3121 89
imp 108 3122
imp 3115 3123
all 3124
* 2380 364
+ 3126 1
= 3127 112
imp 3128 89
all 3129
imp 3130 89
+ 3126 17
+ 3132 1
= 3133 135
imp 3134 89
all 3135
imp 3136 89
imp 108 3137
imp 3131 3138
all 3139
all 3140
spec 144 568 784
spec 3141 568 3142
spec 3125 283 3143
spec 3110 561 3144
spec 92 568 784
mp 3094 3145 3146
mp 567 3147 784
mp 3057 3089 3148
mp 3036 3051 3149
+ 1171 1
= 3151 2791
imp 3152 89
all 3153
imp 3154 89
= 3028 1171
imp 3156 89
all 3157
imp 3158 89
= 3042 2991
imp 3160 89
all 3161
imp 3162 89
+ 2991 1
= 3164 5
imp 3165 89
all 3166
imp 3167 89
imp 3168 3046
imp 3163 3169
+ 3008 1561
+ 3171 1
= 3172 17
imp 3173 89
all 3174
imp 3175 89
= 3172 5
imp 3177 89
all 3178
imp 3179 89
imp 108 3180
imp 3176 3181
all 3182
spec 125 3049 784
spec 3183 571 3184
spec 3170 572 3185
* 563 168
+ 3187 1
= 3188 1171
imp 3189 89
all 3190
imp 3191 89
= 3028 3187
imp 3193 89
all 3194
imp 3195 89
* 1346 283
= 3042 3197
imp 3198 89
all 3199
imp 3200 89
+ 3197 1
= 3202 5
imp 3203 89
all 3204
imp 3205 89
imp 3206 3046
imp 3201 3207
* 561 6
spec 3183 3209 3184
spec 3208 571 3210
= 3049 3209
= 3027 1
imp 3213 3046
spec 110 3049 784
spec 3214 3209 3215
= 1 3187
mulS 561 5
law 3218
refl 3209
law 3220
subst 3217 3209 3049 3219 3221
mp 3212 3216 3222
mp 3196 3211 3223
= 1345 563
imp 3225 89
all 3226
imp 3227 89
= 1560 1346
imp 3229 89
all 3230
imp 3231 89
= 3202 1347
imp 3233 89
all 3234
imp 3235 89
imp 874 3236
imp 3232 3237
= 2882 1561
imp 3239 89
all 3240
imp 3241 89
* 1561 17
+ 3243 1
= 3244 1562
imp 3245 89
all 3246
imp 3247 89
imp 108 3248
imp 3242 3249
all 3250
+ 2380 1
= 3252 112
imp 3253 89
all 3254
imp 3255 89
* 2380 17
+ 3257 1
= 3258 148
imp 3259 89
all 3260
imp 3261 89
imp 108 3262
imp 3256 3263
all 3264
all 3265
spec 157 561 784
spec 3266 561 3267
spec 3251 6 3268
spec 3238 1 3269
spec 92 561 784
mp 3228 3270 3271
mp 186 3272 784
mp 3192 3224 3273
mp 3159 3186 3274
= 572 572
spec 3153 17 784
mp 3276 3277 2910
intro 3278
mp 3155 3275 3279
mp 3032 3150 3280
mp 2986 3026 3281
= 572 569
= 2791 1
imp 3284 3001
spec 110 572 784
spec 3285 569 3286
= 1 2772
refl 569
law 3289
subst 3288 569 364 784 3290
subst 3284 364 569 3291 784
mp 3283 3287 3292
mp 2982 3282 3293
mp 2976 2977 3294
intro 3295
mp 186 3296 1128
intro 3297
dne 3298
intro 3299
intro 3300
intro 3301
gen 3302
gen 3303
gen 3304
gen 3305
gen 3306
gen 3307
mp 582 2970 3308
intro 3309
imp 272 264
spec 206 5 784
spec 3311 1 3312
mp 200 3313 784
mp 204 949 3314
imp 2270 121
spec 110 5 784
spec 3316 1 3317
subst 941 1 5 784 2903
mp 104 3318 3319
mp 108 784 3320
intro 3321
mp 942 3315 3322
intro 3323
gen 3324
gen 3325
mp 560 3310 3326
intro 3327
+ 5 317
= 3329 127
spec 2094 317 784
* 5 428
+ 17 3332
= 3333 1
= 25 42
spec 15 5 784
spec 3335 317 3336
subst 3334 318 127 2728 3337
mp 3330 3331 3338
intro 3339
mp 2096 784 3340
intro 3341
gen 3342
mp 321 2720 3343
intro 3344
dne 3345
intro 3346
gen 3347
gen 3348
gen 3349
gen 3350
mp 557 3328 3351
intro 3352
* 915 1
* 1924 17
s 3355
= 3354 3356
imp 3357 89
all 3358
imp 3359 89
imp 995 3360
all 3361
imp 3362 89
all 3363
imp 204 368
imp 229 3365
all 3366
* 6 512
s 3368
* 3369 1
* 1624 17
s 3371
= 3370 3372
imp 3373 89
all 3374
imp 3375 89
imp 423 3376
all 3377
imp 3378 89
all 3379
imp 3380 89
imp 3367 3381
imp 359 3382
spec 442 17 784
spec 3383 5 3384
mp 493 3385 784
mp 500 3386 784
+ 1929 112
= 5 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 2583 3393
imp 3394 89
imp 699 1497
imp 683 3396
all 3397
all 3398
imp 3399 89
imp 3395 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
s 2722
* 427 364
+ 3407 17
* 3406 3408
+ 364 3409
= 3410 462
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 460 3415
imp 3416 89
* 1959 112
s 3418
* 1958 519
+ 3420 127
* 3419 3421
+ 519 3422
= 3423 521
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 518 3428
imp 3429 89
imp 528 3430
imp 511 3431
all 3432
all 3433
imp 3434 89
imp 3417 3435
imp 3436 89
s 308
* 302 127
+ 3439 5
* 3438 3440
+ 127 3441
spec 3403 3442 784
= 25 427
imp 3444 89
all 3445
imp 3446 89
imp 121 2279
spec 175 5 784
spec 3448 302 3449
= 128 427
imp 3451 89
all 3452
imp 3453 89
= 25 127
imp 3455 89
all 3456
imp 3457 89
= 113 364
imp 3459 89
all 3460
imp 3461 89
imp 1229 121
imp 3462 3463
= 128 17
imp 3465 89
all 3466
imp 3467 89
imp 108 635
imp 3468 3469
all 3470
spec 125 5 784
spec 3471 112 3472
spec 3464 302 3473
mp 3458 3474 784
* 51 127
+ 3476 1
= 3477 427
imp 3478 89
all 3479
imp 3480 89
= 128 3476
imp 3482 89
all 3483
imp 3484 89
* 51 364
= 1225 3486
imp 3487 89
all 3488
imp 3489 89
+ 3486 1
= 3491 5
imp 3492 89
all 3493
imp 3494 89
imp 3495 1229
imp 3490 3496
= 1237 17
imp 3498 89
all 3499
imp 3500 89
imp 108 1241
imp 3501 3502
all 3503
* 51 112
spec 125 112 784
spec 3504 3505 3506
spec 3497 302 3507
= 112 3505
imp 2377 1229
spec 110 112 784
spec 3510 3505 3511
= 1 3476
spec 56 112 784
refl 3505
law 3515
subst 3513 3505 112 3514 3516
mp 3509 3512 3517
mp 3485 3508 3518
= 128 127
imp 3520 89
all 3521
imp 3522 89
= 216 283
imp 3524 89
all 3525
imp 3526 89
= 216 561
imp 3528 89
all 3529
imp 3530 89
= 3491 568
imp 3532 89
all 3533
imp 3534 89
imp 1229 3535
imp 3531 3536
= 216 563
imp 3538 89
all 3539
imp 3540 89
* 51 17
+ 3542 1
= 3543 1171
imp 3544 89
all 3545
imp 3546 89
imp 108 3547
imp 3541 3548
all 3549
= 3543 148
imp 3551 89
all 3552
imp 3553 89
imp 108 3554
imp 493 3555
all 3556
all 3557
spec 157 51 784
spec 3558 168 3559
spec 3550 112 3560
spec 3537 112 3561
spec 220 17 784
mp 3527 3562 3563
spec 92 112 784
mp 3523 3564 3565
mp 3481 3519 3566
mp 3454 3475 3567
mp 3447 3450 3568
mp 460 784 3569
* 1 3440
+ 3571 127
* 3572 303
+ 3573 5
= 3442 3574
spec 3412 3572 784
s 470
* 3577 3408
+ 364 3578
* 1 3408
+ 3580 364
* 3581 428
+ 3582 17
= 3579 3583
s 2584
* 1923 512
+ 3586 5
* 3585 3587
+ 512 3588
* 1 3587
+ 3590 512
* 3591 1924
+ 3592 5
= 3589 3593
all 3594
s 2607
* 1958 17
+ 3597 5
* 3596 3598
+ 17 3599
* 1 3598
+ 3601 17
* 3602 1959
+ 3603 5
= 3600 3604
all 3605
all 3606
spec 455 302 784
spec 3607 127 3608
spec 3595 5 3609
spec 3584 1 3610
mp 3575 3576 3611
intro 3612
mp 3414 3570 3613
intro 3614
mp 3417 784 3615
= 2662 3422
imp 3617 89
all 3618
imp 3619 89
= 690 2018
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 2016 3625
imp 3626 89
* 2012 1
= 3628 5
imp 3629 89
all 3630
imp 3631 89
+ 690 5
= 3633 2018
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 2016 3638
imp 3639 89
imp 3632 3640
imp 3627 3641
+ 3586 112
* 3356 3643
* 561 690
s 3645
= 169 3646
imp 3647 89
all 3648
imp 3649 89
* 1 3646
+ 3651 17
= 1196 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3650 3657
imp 3658 89
* 3646 1
= 3660 5
imp 3661 89
all 3662
imp 3663 89
+ 1196 5
= 3665 3652
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3650 3670
imp 3671 89
imp 3664 3672
imp 3659 3673
all 3674
= 169 1661
imp 3676 89
all 3677
imp 3678 89
+ 1666 17
= 1263 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
* 1661 1
= 3688 5
imp 3689 89
all 3690
imp 3691 89
+ 1263 5
= 3693 3680
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3679 3698
imp 3699 89
imp 3692 3700
imp 3687 3701
all 3702
all 3703
= 1289 462
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 460 3709
imp 3710 89
+ 1289 5
= 3712 462
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 460 3717
imp 3718 89
imp 474 3719
imp 3711 3720
all 3721
all 3722
all 3723
spec 488 512 784
spec 3724 364 3725
spec 3704 5 3726
spec 3675 1 3727
spec 3642 3644 3728
mp 528 3729 784
= 2662 3419
imp 3731 89
all 3732
imp 3733 89
* 1346 519
s 3735
* 3736 127
s 3737
= 3628 3738
imp 3739 89
all 3740
imp 3741 89
* 3738 5
= 3628 3743
imp 3744 89
all 3745
imp 3746 89
imp 3742 3747
= 3660 17
imp 3749 89
all 3750
imp 3751 89
= 3660 69
imp 3753 89
all 3754
imp 3755 89
imp 3752 3756
all 3757
spec 249 915 784
spec 3758 3356 3759
spec 3748 3643 3760
= 7 512
imp 3762 89
all 3763
imp 3764 89
* 6 519
s 3766
* 3767 1
= 3768 3738
imp 3769 89
all 3770
imp 3771 89
imp 3765 3772
spec 3773 5 784
mp 511 3774 784
mp 3734 3761 3775
mp 3620 3730 3776
intro 3777
intro 3778
gen 3779
gen 3780
mp 3434 3616 3781
intro 3782
mp 3437 3443 3783
intro 3784
mp 3405 784 3785
intro 3786
gen 3787
mp 3364 3387 3788
intro 3789
dne 3790
intro 3791
intro 3792
intro 3793
gen 3794
gen 3795
gen 3796
gen 3797
mp 552 3353 3798
intro 3799
mp 460 784 784
intro 3801
intro 3802
mp 468 784 3803
intro 3804
dne 3805
mp 460 784 3806
mp 466 784 784
intro 3808
intro 3809
mp 468 784 3810
intro 3811
dne 3812
+ 512 17
= 3814 3388
imp 3815 89
all 3816
imp 3817 89
= 2584 17
imp 3819 89
all 3820
+ 519 112
+ 1964 127
= 3822 3823
imp 3824 89
all 3825
imp 3826 89
* 8 1924
+ 3828 112
= 3814 3829
spec 3825 8 784
* 18 1959
+ 3832 127
= 1551 3833
* 5 1924
+ 3835 112
= 1 519
refl 512
law 3838
subst 3837 512 3836 784 3839
* 17 1959
+ 3841 127
+ 3842 1
= 3843 3833
= 1 112
* 1959 5
= 1 3846
refl 2584
law 3848
subst 3847 2584 17 784 3849
refl 17
law 3851
subst 3845 17 2584 3850 3852
+ 3842 3846
= 3854 1
* 127 364
* 1 3856
* 1 364
* 5 3856
* 5 364
+ 3860 112
+ 3859 3861
+ 5 3862
+ 3858 3863
+ 3857 3864
+ 1 3865
= 1 3833
= 3833 1
+ 3859 3860
+ 5 3869
+ 3858 3870
+ 3857 3871
+ 1 3872
+ 3873 112
* 364 512
* 5 3875
* 5 512
* 17 3875
* 17 512
+ 3878 3879
+ 17 3880
+ 3877 3881
+ 3876 3882
+ 5 3883
+ 3884 127
= 3885 1
+ 3872 112
+ 1 3887
+ 3883 127
+ 5 3889
= 3890 8
= 3889 1
+ 3871 112
+ 3857 3893
+ 3882 127
+ 3876 3895
+ 3876 1
= 3896 3897
= 3895 1
+ 3870 112
+ 3858 3900
+ 3881 127
+ 3877 3902
+ 3877 1
= 3903 3904
= 3902 1
+ 3869 112
+ 5 3907
+ 3880 127
+ 17 3909
= 3910 25
+ 3880 1
+ 3879 1
+ 3878 3913
= 3912 3914
* 512 519
* 112 3916
+ 3917 5
+ 3918 1
+ 3917 8
= 3919 3920
all 3921
spec 23 3859 784
spec 3922 3860 3923
spec 3915 112 3924
refl 3908
law 3926
subst 3911 3907 3862 3925 3927
+ 3881 1
+ 17 3912
= 3929 3930
+ 112 8
= 159 3932
all 3933
spec 23 5 784
spec 3934 3869 3935
spec 3931 112 3936
subst 3906 3908 3863 3928 3937
refl 3901
law 3939
subst 3905 3900 3863 3938 3940
+ 3882 1
+ 3877 3929
= 3942 3943
* 17 519
+ 3945 5
+ 3946 1
+ 3945 8
= 3947 3948
all 3949
spec 23 3858 784
spec 3950 3870 3951
spec 3944 112 3952
subst 3899 3901 3864 3941 3953
refl 3894
law 3955
subst 3898 3893 3864 3954 3956
+ 3883 1
+ 3876 3942
= 3958 3959
* 17 3916
+ 3961 5
+ 3962 1
+ 3961 8
= 3963 3964
all 3965
spec 23 3857 784
spec 3966 3871 3967
spec 3960 112 3968
subst 3892 3894 3865 3957 3969
refl 3888
law 3971
subst 3891 3887 3865 3970 3972
+ 3884 1
+ 5 3958
= 3974 3975
spec 23 1 784
spec 22 3872 3977
spec 3976 112 3978
subst 3886 3888 3866 3973 3979
= 3833 2759
= 3832 1
+ 3856 364
+ 51 3983
* 13 3984
+ 5 17
+ 3875 512
+ 51 3987
* 3986 3988
= 3989 1
+ 3857 3858
+ 1 3991
+ 3992 3870
+ 3876 3877
+ 5 3994
+ 3995 3881
= 3996 1
+ 3991 3870
+ 1 3998
+ 3994 3881
+ 5 4000
= 4001 8
+ 3994 1
+ 3876 3904
= 4003 4004
spec 3966 3858 3967
spec 4005 3870 4006
refl 3999
law 4008
subst 4002 3998 3872 4007 4009
+ 3995 1
+ 5 4003
= 4011 4012
spec 22 3991 3977
spec 4013 3870 4014
subst 3997 3999 3873 4010 4015
* 1 3984
* 5 3984
+ 4017 4018
* 5 3988
* 17 3988
+ 4020 4021
= 4022 1
+ 3992 4018
+ 3995 4021
= 4025 4011
= 4021 1
* 5 51
* 5 3983
+ 4028 4029
* 17 51
* 17 3987
+ 4031 4032
= 4033 1
+ 5 4029
+ 17 4032
= 4036 25
+ 3875 1
* 17 4038
+ 3878 70
= 4039 4040
* 112 8
+ 148 238
= 4042 4043
all 4044
spec 74 5 784
spec 4045 3856 4046
spec 4041 364 4047
refl 4035
law 4049
subst 4037 4029 3869 4048 4050
+ 1 4032
= 4033 4052
spec 53 5 784
refl 4030
law 4055
subst 4053 4028 5 4054 4056
subst 4034 4035 3870 4051 4057
* 17 216
+ 4031 70
= 4059 4060
spec 4045 51 4046
spec 4061 3983 4062
subst 4027 4030 3870 4058 4063
refl 4024
law 4065
subst 4026 4018 3870 4064 4066
+ 1 4021
= 4022 4068
= 4020 1
* 1 3983
+ 52 4071
* 5 3987
+ 4028 4073
= 4074 1
+ 1 4071
+ 5 4073
= 4077 8
* 5 4038
+ 3876 59
= 4079 4080
spec 74 1 784
spec 73 3856 4082
spec 4081 364 4083
refl 4076
law 4085
subst 4078 4071 3991 4084 4086
+ 1 4073
= 4074 4088
spec 53 1 784
refl 4072
law 4091
subst 4089 52 1 4090 4092
subst 4075 4076 3992 4087 4093
* 5 216
+ 4028 59
= 4095 4096
spec 73 51 4082
spec 4097 3983 4098
subst 4070 4072 3992 4094 4099
refl 4019
law 4101
subst 4069 4017 3992 4100 4102
subst 4023 4024 3993 4067 4103
* 3986 1
+ 59 70
= 4105 4106
spec 80 1 784
spec 79 5 4108
spec 4107 3984 4109
subst 3990 4019 3993 4104 4110
subst 3990 3993 3873 4016 4111
* 13 1924
* 3986 1959
= 4114 4105
= 1959 1
+ 3983 51
+ 3987 51
= 4118 1
+ 51 364
+ 3856 4120
+ 3875 216
+ 51 4038
= 4122 4123
+ 3916 8
+ 3916 1
+ 5 4126
= 4125 4127
all 4128
spec 34 3856 784
spec 4129 51 4130
spec 4124 364 4131
+ 364 51
+ 3856 4133
+ 512 51
+ 3875 4135
= 4136 4038
+ 1 512
= 1237 4138
spec 15 364 784
spec 4139 51 4140
refl 4134
law 4142
subst 4137 4133 4120 4141 4143
+ 3987 1
+ 3875 1237
= 4145 4146
+ 3916 5
+ 4148 1
= 4149 4125
all 4150
spec 23 3856 784
spec 4151 364 4152
spec 4147 51 4153
subst 4119 4134 4121 4144 4154
subst 4119 4121 3984 4132 4155
s 3983
= 1 4118
+ 3983 0
s 4159
+ 3987 0
s 4161
= 4162 193
add0 3983
law 4164
refl 4160
law 4166
subst 4163 4159 3983 4165 4167
addS 3983 0
law 4169
subst 4119 4160 4157 4168 4170
refl 4117
law 4172
subst 4158 4117 4157 4171 4173
= 1959 193
= 1958 1
+ 51 127
* 4177 364
* 4120 512
= 4179 1
+ 364 3856
spec 4139 3856 4140
+ 3486 3856
* 51 512
+ 4184 3875
+ 1 3875
= 4185 4186
spec 56 364 784
refl 4183
law 4189
subst 4187 3486 364 4188 4190
* 4120 1
* 364 1
+ 55 4193
= 4192 4194
+ 51 5
* 4196 1
+ 55 59
= 4197 4198
all 4199
spec 80 51 784
spec 4200 127 4201
spec 4195 364 4202
subst 4180 4183 4181 4191 4203
subst 4180 4181 3983 4182 4204
* 1 512
= 1958 4206
= 563 1
+ 127 51
= 1225 2763
spec 15 127 784
spec 4210 51 4211
= 1 4133
= 4133 1
+ 127 0
s 4215
+ 364 0
s 4217
= 4218 193
add0 127
law 4220
refl 4216
law 4222
subst 4219 4215 127 4221 4223
addS 127 0
law 4225
subst 4214 4216 561 4224 4226
refl 4209
law 4228
subst 4213 4209 561 4227 4229
subst 4208 4209 4177 4212 4230
refl 1923
law 4232
subst 4207 561 4177 4231 4233
subst 4176 4178 3983 4205 4234
refl 1924
law 4236
subst 4175 1923 3983 4235 4237
subst 4116 4157 4117 4174 4238
subst 4116 4117 3984 4156 4239
refl 4113
law 4241
subst 4115 1924 3984 4240 4242
= 3832 1964
spec 3335 1 3336
refl 3828
law 4246
subst 4244 8 13 4245 4247
subst 3982 4113 3985 4243 4248
subst 3982 3985 3873 4112 4249
refl 3829
law 4251
subst 3981 3828 3873 4250 4252
subst 3868 3874 3866 3980 4253
subst 3867 3829 3866 4254 4252
+ 3863 3992
+ 3879 127
+ 3878 4257
+ 17 4258
+ 4259 3995
= 4260 1
+ 3858 3862
+ 3857 4262
+ 1 4263
+ 5 4264
+ 3877 4258
+ 3876 4266
+ 5 4267
+ 17 4268
= 4269 1
+ 5 4263
+ 1 4271
+ 17 4267
+ 5 4273
= 4274 8
= 4273 1
+ 5 4262
+ 3857 4277
+ 17 4266
+ 3876 4279
= 4280 3897
+ 17 3904
+ 3877 25
= 4282 4283
+ 5 113
= 3932 4285
all 4286
spec 34 5 784
spec 4287 3858 4288
spec 4284 3862 4289
refl 4278
law 4291
subst 4281 4277 3864 4290 4292
+ 17 3897
+ 3876 25
= 4294 4295
spec 4287 3857 4288
spec 4296 4262 4297
subst 4276 4278 3865 4293 4298
refl 4272
law 4300
subst 4275 4271 3865 4299 4301
spec 4287 1 4288
spec 32 4263 4303
subst 4270 4272 3866 4302 4304
+ 3862 3992
+ 5 4306
+ 4258 3995
+ 17 4308
= 4309 25
= 4308 1
+ 3858 3861
+ 3857 4312
+ 1 4313
+ 3859 4314
+ 3877 4257
+ 3876 4316
+ 5 4317
+ 3878 4318
= 4319 1
+ 3859 4313
+ 1 4321
+ 3878 4317
+ 5 4323
= 4324 8
= 4323 1
+ 3859 4312
+ 3857 4327
+ 3878 4316
+ 3876 4329
= 4330 3897
+ 3878 3904
+ 3878 1
+ 3877 4333
= 4332 4334
+ 3917 1
+ 5 4336
= 3920 4337
all 4338
spec 34 3859 784
spec 4339 3858 4340
spec 4335 3861 4341
refl 4328
law 4343
subst 4331 4327 4262 4342 4344
+ 3878 3897
+ 3876 4333
= 4346 4347
spec 4339 3857 4340
spec 4348 4312 4349
subst 4326 4328 4263 4345 4350
refl 4322
law 4352
subst 4325 4321 4263 4351 4353
+ 3878 8
+ 5 4333
= 4355 4356
spec 4339 1 4340
spec 4357 4313 4358
subst 4320 4322 4264 4354 4359
+ 3861 3992
+ 3859 4361
+ 4257 3995
+ 3878 4363
= 4364 4333
= 4363 1
+ 3858 112
+ 3857 4367
+ 1 4368
+ 3860 4369
+ 3877 127
+ 3876 4371
+ 5 4372
+ 3879 4373
= 4374 1
+ 3860 4368
+ 1 4376
+ 3879 4372
+ 5 4378
= 4379 8
= 4378 1
+ 3860 4367
+ 3857 4382
+ 3879 4371
+ 3876 4384
= 4385 3897
+ 3879 3904
+ 3877 3913
= 4387 4388
* 112 519
+ 4390 8
+ 4390 1
+ 5 4392
= 4391 4393
all 4394
spec 34 3860 784
spec 4395 3858 4396
spec 4389 112 4397
refl 4383
law 4399
subst 4386 4382 4312 4398 4400
+ 3879 3897
+ 3876 3913
= 4402 4403
spec 4395 3857 4396
spec 4404 4367 4405
subst 4381 4383 4313 4401 4406
refl 4377
law 4408
subst 4380 4376 4313 4407 4409
+ 3879 8
+ 5 3913
= 4411 4412
spec 4395 1 4396
spec 4413 4368 4414
subst 4375 4377 4314 4410 4415
+ 112 3992
+ 3860 4417
+ 127 3995
+ 3879 4419
= 4420 3913
= 4419 1
+ 112 3991
+ 1 4423
+ 127 3994
+ 5 4425
= 4426 8
= 4425 1
+ 112 3858
+ 3857 4429
+ 127 3877
+ 3876 4431
= 4432 3897
= 128 2759
spec 15 112 784
spec 4434 3858 4435
refl 4430
law 4437
subst 4433 4429 4367 4436 4438
+ 127 3897
+ 3876 128
= 4440 4441
+ 364 8
+ 5 1225
= 4443 4444
all 4445
spec 34 112 784
spec 4446 3857 4447
spec 4442 3858 4448
subst 4428 4430 4368 4439 4449
refl 4424
law 4451
subst 4427 4423 4368 4450 4452
+ 127 8
+ 5 128
= 4454 4455
spec 4446 1 4447
spec 4456 3991 4457
subst 4422 4424 4369 4453 4458
refl 4418
law 4460
subst 4421 4417 4369 4459 4461
+ 4257 1
+ 3879 128
= 4463 4464
+ 4390 5
+ 4466 1
= 4467 4391
all 4468
spec 23 3860 784
spec 4469 112 4470
spec 4465 3992 4471
subst 4366 4418 4370 4462 4472
subst 4366 4370 4314 4416 4473
refl 4362
law 4475
subst 4365 4361 4314 4474 4476
+ 4258 1
+ 3878 4463
= 4478 4479
spec 3922 3861 3923
spec 4480 3992 4481
subst 4311 4362 4315 4477 4482
subst 4311 4315 4264 4360 4483
refl 4307
law 4485
subst 4310 4306 4264 4484 4486
+ 4259 1
+ 17 4478
= 4488 4489
spec 3934 3862 3935
spec 4490 3992 4491
subst 4261 4307 4265 4487 4492
subst 4261 4265 3866 4305 4493
+ 3863 2584
+ 4259 3846
= 4496 4488
= 3846 1
* 3984 1
* 3988 5
= 4500 1
* 3983 1
+ 55 4502
* 51 5
* 3987 5
+ 4504 4505
= 4506 1
+ 1 4502
+ 5 4505
= 4509 8
= 4505 1
* 3856 1
+ 4512 4193
* 3875 5
* 512 5
+ 4514 4515
= 4516 1
+ 3857 4193
+ 3876 4515
= 4519 3897
* 512 1
= 4521 4206
spec 66 364 784
spec 4522 1 4523
refl 4518
law 4525
subst 4520 4193 3858 4524 4526
+ 1 4515
= 4516 4528
= 4514 1
* 127 3858
* 364 3877
= 4532 1
* 1 127
* 4534 364
* 3860 1
* 5 4193
= 4536 4537
spec 86 1 784
spec 85 127 4539
spec 4538 364 4540
* 127 1
* 4542 364
* 364 5
* 4544 512
= 4545 4206
= 4193 3858
spec 66 127 784
spec 4547 1 4548
refl 4543
law 4550
subst 4546 4542 4534 4549 4551
= 1 4545
* 4544 1
* 364 59
= 4554 4555
* 4515 1
* 512 59
= 4557 4558
all 4559
spec 86 127 784
spec 4560 1 4561
spec 4556 364 4562
subst 4553 4543 4531 4563 4551
subst 4533 4543 4535 4552 4564
subst 4533 4535 3857 4541 4565
* 127 4193
* 364 4515
= 4568 4193
refl 4567
law 4570
subst 4569 4193 3858 4524 4571
* 3875 1
* 364 4521
= 4573 4574
spec 4560 364 4561
spec 4575 1 4576
subst 4530 4567 4531 4572 4577
subst 4530 4531 3857 4566 4578
refl 4513
law 4580
subst 4529 4512 3857 4579 4581
subst 4517 4518 3991 4527 4582
* 3987 1
+ 4573 4521
= 4584 4585
* 4148 1
* 3916 1
+ 4588 59
= 4587 4589
all 4590
spec 80 3856 784
spec 4591 364 4592
spec 4586 1 4593
subst 4511 4513 3991 4583 4594
refl 4508
law 4596
subst 4510 4502 3991 4595 4597
+ 1 4505
= 4506 4599
spec 56 1 784
refl 4503
law 4602
subst 4600 55 1 4601 4603
subst 4507 4508 3992 4598 4604
* 3988 1
+ 55 4584
= 4606 4607
spec 4200 3983 4201
spec 4608 1 4609
subst 4501 4503 3992 4605 4610
= 3846 64
subst 4612 1924 3984 4240 3849
subst 4498 4499 3992 4611 4613
refl 4495
law 4615
subst 4497 2584 3992 4614 4616
+ 1 3846
= 3854 4618
= 3842 1
= 3842 2759
= 3841 1
= 3841 70
refl 3835
law 4624
subst 4623 1924 3984 4240 4625
subst 4622 4018 3870 4064 4626
refl 3836
law 4628
subst 4621 3835 3870 4627 4629
subst 4620 3900 3863 3938 4630
+ 3836 2584
refl 4632
law 4633
subst 4619 3836 3863 4631 4634
subst 3855 4495 4256 4617 4635
subst 3855 4256 3866 4494 4636
subst 3855 3866 3829 4255 4637
subst 3844 2584 17 3853 4638
subst 3834 3836 512 3840 4639
mp 3830 3831 4640
intro 4641
mp 3827 784 4642
intro 4643
gen 4644
mp 3821 784 4645
intro 4646
dne 4647
mp 3818 784 4648
intro 4649
gen 4650
mp 465 3813 4651
intro 4652
dne 4653
mp 479 3807 4654
intro 4655
intro 4656
intro 4657
gen 4658
gen 4659
gen 4660
gen 4661
gen 4662
mp 489 3800 4663
intro 4664
* 127 112
+ 4666 17
* 666 4667
+ 112 4668
= 4669 1
* 5 112
* 1 4671
* 17 112
* 1 4673
* 112 112
* 17 4675
* 1 4676
+ 17 4673
+ 5 4678
+ 4677 4679
+ 4674 4680
+ 4672 4681
+ 64 4682
* 5 4667
+ 4684 112
* 4685 561
+ 4686 17
= 1 4687
= 4687 1
+ 4677 4678
+ 4674 4690
+ 4672 4691
+ 64 4692
+ 4693 5
* 5 17
* 17 127
* 5 4696
* 112 127
* 5 4698
* 127 127
* 112 4700
* 5 4701
+ 112 4698
+ 4702 4703
+ 4699 4704
+ 4697 4705
+ 4695 4706
+ 4707 17
= 4708 1
+ 4692 5
+ 64 4710
+ 4706 17
+ 4695 4712
+ 4695 1
= 4713 4714
= 4712 1
+ 4691 5
+ 4672 4717
+ 4705 17
+ 4697 4719
+ 4697 1
= 4720 4721
= 4719 1
+ 4690 5
+ 4674 4724
+ 4704 17
+ 4699 4726
+ 4699 1
= 4727 4728
= 4726 1
+ 4678 5
+ 4677 4731
+ 4703 17
+ 4702 4733
+ 4702 1
= 4734 4735
= 4733 1
+ 5 4673
+ 17 4738
+ 112 25
+ 17 113
= 4740 4741
all 4456
spec 34 17 784
spec 4743 5 4744
spec 4742 4673 4745
+ 4673 5
+ 17 4747
+ 4698 17
+ 112 4749
= 4750 113
+ 4698 1
+ 1 4698
= 4752 4753
spec 15 4673 784
spec 4754 5 4755
refl 4748
law 4757
subst 4751 4747 4738 4756 4758
+ 4703 1
+ 112 4752
= 4760 4761
+ 1332 1
= 4763 4454
all 4764
spec 23 17 784
spec 4765 4673 4766
spec 4762 5 4767
subst 4737 4748 4739 4759 4768
subst 4737 4739 4679 4746 4769
refl 4732
law 4771
subst 4736 4731 4679 4770 4772
+ 4704 1
+ 4702 4760
= 4774 4775
* 364 364
* 127 4777
* 17 4778
+ 4779 5
+ 4780 1
+ 4779 8
= 4781 4782
all 4783
spec 23 4677 784
spec 4784 4678 4785
spec 4776 5 4786
subst 4730 4732 4680 4773 4787
refl 4725
law 4789
subst 4729 4724 4680 4788 4790
+ 4705 1
+ 4699 4774
= 4792 4793
* 17 3856
+ 4795 5
+ 4796 1
+ 4795 8
= 4797 4798
all 4799
spec 23 4674 784
spec 4800 4690 4801
spec 4794 5 4802
subst 4723 4725 4681 4791 4803
refl 4718
law 4805
subst 4722 4717 4681 4804 4806
+ 4706 1
+ 4697 4792
= 4808 4809
* 112 364
* 17 4811
+ 4812 5
+ 4813 1
+ 4812 8
= 4814 4815
all 4816
spec 23 4672 784
spec 4817 4691 4818
spec 4810 5 4819
subst 4716 4718 4682 4807 4820
refl 4711
law 4822
subst 4715 4710 4682 4821 4823
+ 4707 1
+ 4695 4808
= 4825 4826
+ 4747 1
+ 4673 8
= 4828 4829
all 4830
spec 23 64 784
spec 4831 4692 4832
spec 4827 5 4833
subst 4709 4711 4683 4824 4834
= 4687 42
= 4686 1
+ 4674 17
+ 64 4838
+ 51 112
* 4839 4840
+ 4699 112
+ 4695 4842
* 4843 4177
= 4844 1
+ 64 4672
+ 4846 4691
+ 4695 4697
+ 4848 1
+ 4695 4721
= 4849 4850
spec 4831 4672 4832
spec 4851 4691 4852
* 64 4840
* 4838 4840
+ 4854 4855
* 4695 4177
* 4842 4177
+ 4857 4858
= 4859 1
+ 4846 4855
+ 4848 4858
= 4862 4849
= 4858 1
+ 4674 4677
+ 4865 4678
+ 4699 4702
+ 4867 1
+ 4699 4735
= 4868 4869
spec 4800 4677 4801
spec 4870 4678 4871
* 4674 4840
* 17 4840
+ 4873 4874
* 4699 4177
* 112 4177
+ 4876 4877
= 4878 1
+ 4865 4874
+ 4867 4877
= 4881 4868
= 4877 1
+ 4031 4673
* 112 51
+ 4885 4698
= 4886 4753
spec 53 17 784
refl 4884
law 4889
subst 4887 4031 17 4888 4890
* 112 216
+ 4885 238
= 4892 4893
* 127 8
* 127 5
+ 4896 4542
= 4895 4897
all 4898
spec 74 17 784
spec 4899 51 4900
spec 4894 112 4901
subst 4883 4884 4678 4891 4902
refl 4880
law 4904
subst 4882 4874 4678 4903 4905
+ 1 4877
= 4878 4907
= 4876 1
* 4674 51
* 4674 112
+ 4910 4911
* 4699 51
* 4699 127
+ 4913 4914
= 4915 1
+ 4674 4911
+ 4699 4914
= 4918 4728
= 4914 1
* 4673 112
* 1 4921
* 4698 127
* 5 4923
= 4924 59
* 4698 1
* 112 4542
= 4926 4927
* 4896 1
* 127 59
= 4929 4930
all 4931
spec 86 17 784
spec 4932 112 4933
spec 4928 112 4934
refl 4922
law 4936
subst 4925 4921 4676 4935 4937
* 4699 1
* 5 4926
= 4939 4940
spec 85 4673 4539
spec 4941 112 4942
subst 4920 4922 4677 4938 4943
refl 4917
law 4945
subst 4919 4911 4677 4944 4946
+ 1 4914
= 4915 4948
spec 53 4674 784
refl 4912
law 4951
subst 4949 4910 4674 4950 4952
subst 4916 4917 4865 4947 4953
* 4699 216
+ 4913 4939
= 4955 4956
* 4795 8
* 4795 5
* 4795 1
+ 4959 4960
= 4958 4961
all 4962
spec 74 4674 784
spec 4963 51 4964
spec 4957 112 4965
subst 4909 4912 4865 4954 4966
refl 4875
law 4968
subst 4908 4873 4865 4967 4969
subst 4879 4880 4866 4906 4970
* 4842 1
+ 4939 238
= 4972 4973
* 4796 1
+ 4960 59
= 4975 4976
all 4977
spec 80 4674 784
spec 4978 17 4979
spec 4974 4840 4980
subst 4864 4875 4866 4971 4981
subst 4864 4866 4691 4872 4982
refl 4861
law 4984
subst 4863 4855 4691 4983 4985
+ 1 4858
= 4859 4987
= 4857 1
* 64 51
* 64 112
+ 4990 4991
* 4695 51
* 4695 127
+ 4993 4994
= 4995 1
+ 64 4991
+ 4695 4994
= 4998 4714
* 4695 1
* 5 70
= 5000 5001
spec 85 5 4539
spec 5002 112 5003
refl 4997
law 5005
subst 4999 4991 4672 5004 5006
+ 1 4994
= 4995 5008
spec 53 64 784
refl 4992
law 5011
subst 5009 4990 64 5010 5012
subst 4996 4997 4846 5007 5013
* 4695 216
+ 4993 5000
= 5015 5016
* 4673 8
* 4673 5
* 4673 1
+ 5019 5020
= 5018 5021
all 5022
spec 74 64 784
spec 5023 51 5024
spec 5017 112 5025
subst 4989 4992 4846 5014 5026
refl 4856
law 5028
subst 4988 4854 4846 5027 5029
subst 4860 4861 4847 4986 5030
* 4843 1
+ 5000 4972
= 5032 5033
* 4747 1
+ 5020 59
= 5035 5036
all 5037
spec 80 64 784
spec 5038 4838 5039
spec 5034 4840 5040
subst 4845 4856 4847 5031 5041
subst 4845 4847 4693 4853 5042
* 4839 283
* 4843 561
= 5045 5032
= 561 1
+ 112 51
spec 4434 51 4435
= 1 4209
= 4209 1
+ 112 0
s 5052
= 4216 193
add0 112
law 5055
refl 5053
law 5057
subst 5054 5052 112 5056 5058
addS 112 0
law 5060
subst 5051 5053 283 5059 5061
refl 5048
law 5063
subst 5050 5048 283 5062 5064
subst 5047 5048 4840 5049 5065
refl 5044
law 5067
subst 5046 283 4840 5066 5068
* 1 561
= 4686 5070
= 4685 1
+ 64 4674
+ 5073 17
+ 4695 4699
+ 5075 1
+ 4695 4728
= 5076 5077
spec 4831 4674 4832
spec 5078 17 5079
= 4685 1551
= 4684 1
* 1 4738
* 5 25
+ 4695 59
= 5084 5085
spec 73 5 4082
spec 5086 4673 5087
= 4684 59
= 4667 1
= 4667 42
= 4542 4534
spec 66 112 784
spec 5092 17 5093
refl 445
law 5095
subst 5091 348 4673 5094 5096
subst 5090 4747 4738 4756 5097
refl 448
law 5099
subst 5089 445 4738 5098 5100
subst 5082 5083 5073 5088 5101
refl 449
law 5103
subst 5081 448 5073 5102 5104
subst 5072 5074 4839 5080 5105
refl 450
law 5107
subst 5071 449 4839 5106 5108
subst 4837 5044 4841 5069 5109
subst 4837 4841 4693 5043 5110
refl 451
law 5112
subst 4836 450 4693 5111 5113
subst 4689 4694 4683 4835 5114
subst 4688 451 4683 5115 5113
+ 4677 4738
+ 4674 5117
+ 4672 5118
+ 64 5119
+ 17 5120
+ 17 4698
+ 4702 5122
+ 4699 5123
+ 4697 5124
+ 4695 5125
+ 112 5126
= 5127 1
+ 17 5119
+ 64 5129
+ 112 5125
+ 4695 5131
= 5132 4714
= 5131 1
+ 17 5118
+ 4672 5135
+ 112 5124
+ 4697 5137
= 5138 4721
= 5137 1
+ 17 5117
+ 4674 5141
+ 112 5123
+ 4699 5143
= 5144 4728
= 5143 1
+ 4677 4739
+ 112 5122
+ 4702 5148
= 5149 4735
refl 5147
law 5151
subst 5150 4739 4679 4746 5152
+ 112 4735
+ 4702 113
= 5154 5155
spec 4743 4677 4744
spec 5156 4738 5157
subst 5146 5147 4680 5153 5158
refl 5142
law 5160
subst 5145 5141 4680 5159 5161
+ 112 4728
+ 4699 113
= 5163 5164
spec 4743 4674 4744
spec 5165 5117 5166
subst 5140 5142 4681 5162 5167
refl 5136
law 5169
subst 5139 5135 4681 5168 5170
+ 112 4721
+ 4697 113
= 5172 5173
spec 4743 4672 4744
spec 5174 5118 5175
subst 5134 5136 4682 5171 5176
refl 5130
law 5178
subst 5133 5129 4682 5177 5179
+ 112 4714
+ 4695 113
= 5181 5182
spec 4743 64 4744
spec 5183 5119 5184
subst 5128 5130 4683 5180 5185
= 4669 113
= 4668 1
* 1 112
+ 1 5189
+ 51 5190
* 5191 4738
* 5 127
+ 5 5193
+ 51 5194
* 5195 5122
= 5196 1
+ 4672 4865
+ 64 5198
+ 4738 5199
+ 4697 4867
+ 4695 5201
+ 5122 5202
= 5203 1
+ 4677 4673
+ 4674 5205
+ 4672 5206
+ 64 5207
+ 5 5208
+ 4702 4698
+ 4699 5210
+ 4697 5211
+ 4695 5212
+ 17 5213
= 5214 1
+ 5 5207
+ 64 5216
+ 17 5212
+ 4695 5218
= 5219 4714
= 5218 1
+ 5 5206
+ 4672 5222
+ 17 5211
+ 4697 5224
= 5225 4721
= 5224 1
+ 5 5205
+ 4674 5228
+ 17 5210
+ 4699 5230
= 5231 4728
+ 17 4735
+ 4702 25
= 5233 5234
spec 4287 4677 4288
spec 5235 4673 5236
refl 5229
law 5238
subst 5232 5228 5117 5237 5239
+ 17 4728
+ 4699 25
= 5241 5242
spec 4287 4674 4288
spec 5243 5205 5244
subst 5227 5229 5118 5240 5245
refl 5223
law 5247
subst 5226 5222 5118 5246 5248
+ 17 4721
+ 4697 25
= 5250 5251
spec 4287 4672 4288
spec 5252 5206 5253
subst 5221 5223 5119 5249 5254
refl 5217
law 5256
subst 5220 5216 5119 5255 5257
+ 17 4714
+ 4695 25
= 5259 5260
spec 4287 64 4288
spec 5261 5207 5262
subst 5215 5217 5120 5258 5263
+ 4673 5199
+ 5 5265
+ 4698 5202
+ 17 5267
= 5268 25
= 5267 1
+ 4673 5198
+ 64 5271
+ 4698 5201
+ 4695 5273
= 5274 4714
= 5273 1
+ 4673 4865
+ 4672 5277
+ 4698 4867
+ 4697 5279
= 5280 4721
= 5279 1
+ 4673 4677
+ 4674 5283
+ 4698 4702
+ 4699 5285
= 5286 4728
spec 4754 4677 4755
refl 5284
law 5289
subst 5287 5283 5205 5288 5290
+ 4698 4728
+ 4699 4752
= 5292 5293
+ 3856 8
+ 3856 1
+ 5 5296
= 5295 5297
all 5298
spec 34 4673 784
spec 5299 4674 5300
spec 5294 4677 5301
subst 5282 5284 5206 5291 5302
refl 5278
law 5304
subst 5281 5277 5206 5303 5305
+ 4698 4721
+ 4697 4752
= 5307 5308
spec 5299 4672 5300
spec 5309 4865 5310
subst 5276 5278 5207 5306 5311
refl 5272
law 5313
subst 5275 5271 5207 5312 5314
+ 4698 4714
+ 4695 4752
= 5316 5317
spec 5299 64 5300
spec 5318 5198 5319
subst 5270 5272 5208 5315 5320
refl 5266
law 5322
subst 5269 5265 5208 5321 5323
+ 5122 1
+ 17 4752
= 5325 5326
spec 3934 4673 3935
spec 5327 5199 5328
subst 5204 5266 5209 5324 5329
subst 5204 5209 5120 5264 5330
* 51 4738
* 5190 4738
+ 5332 5333
* 51 5122
* 5194 5122
+ 5335 5336
= 5337 1
+ 4738 5333
+ 5122 5336
= 5340 5325
= 5336 1
+ 4672 4677
+ 5073 5343
+ 4697 4702
+ 5075 5345
= 5346 1
+ 4674 5343
+ 64 5348
+ 4699 5345
+ 4695 5350
= 5351 4714
+ 4699 4721
+ 4697 4728
= 5353 5354
+ 4795 1
+ 5 5356
= 4798 5357
all 5358
spec 34 4674 784
spec 5359 4672 5360
spec 5355 4677 5361
refl 5349
law 5363
subst 5352 5348 5198 5362 5364
spec 5078 5343 5079
subst 5347 5349 5199 5365 5366
* 5189 4738
+ 5083 5368
* 5 5122
* 5193 5122
+ 5370 5371
= 5372 1
+ 5073 5368
+ 5075 5371
= 5375 5076
= 5371 1
* 5189 5
* 5189 4673
+ 5378 5379
* 5193 17
* 5193 4698
+ 5381 5382
= 5383 1
+ 4672 5379
+ 4697 5382
= 5386 4721
= 5382 1
* 112 4673
* 1 5389
* 127 4698
* 5 5391
= 5392 59
= 5391 1
* 348 112
* 4666 127
= 5396 4534
refl 5395
law 5398
subst 5397 348 4673 5094 5399
= 1 5396
* 4666 1
* 127 238
= 5402 5403
all 4556
spec 86 112 784
spec 5405 17 5406
spec 5404 112 5407
subst 5401 5395 5389 5408 5399
subst 5394 5395 4921 5400 5409
subst 5394 4921 4676 4935 5410
refl 5390
law 5412
subst 5393 5389 4676 5411 5413
* 5193 1
* 5 4542
= 5415 5416
spec 85 112 4539
spec 5417 4673 5418
subst 5388 5390 4677 5414 5419
refl 5385
law 5421
subst 5387 5379 4677 5420 5422
+ 1 5382
= 5383 5424
= 5381 1
* 1 148
* 5 146
= 5428 59
spec 5092 5 5093
refl 5427
law 5431
subst 5429 148 4671 5430 5432
spec 5417 5 5418
subst 5426 5427 4672 5433 5434
refl 5380
law 5436
subst 5425 5378 4672 5435 5437
subst 5384 5385 5343 5423 5438
* 5193 25
+ 5381 5415
= 5440 5441
* 17 364
* 5443 8
* 5443 5
* 5443 1
+ 5445 5446
= 5444 5447
all 5448
spec 74 5189 784
spec 5449 5 5450
spec 5442 4673 5451
subst 5377 5380 5343 5439 5452
refl 5374
law 5454
subst 5376 5368 5343 5453 5455
+ 1 5371
= 5372 5457
refl 5369
law 5459
subst 5458 5083 5073 5088 5460
subst 5373 5374 5344 5456 5461
* 5194 1
+ 59 5415
= 5463 5464
spec 79 5189 4108
spec 5465 4738 5466
subst 5342 5369 5344 5462 5467
subst 5342 5344 5199 5367 5468
refl 5339
law 5470
subst 5341 5333 5199 5469 5471
+ 1 5336
= 5337 5473
= 5335 1
* 51 4673
+ 4504 5476
* 51 4698
+ 3542 5478
= 5479 1
+ 5 5476
+ 17 5478
= 5482 25
spec 56 4673 784
refl 5481
law 5485
subst 5483 5476 4673 5484 5486
+ 1 5478
= 5479 5488
spec 56 5 784
refl 5477
law 5491
subst 5489 4504 5 5490 5492
subst 5480 5481 4738 5487 5493
* 51 25
+ 3542 55
= 5495 5496
* 51 8
+ 4504 55
= 5498 5499
all 5500
spec 74 51 784
spec 5501 5 5502
spec 5497 4673 5503
subst 5475 5477 4738 5494 5504
refl 5334
law 5506
subst 5474 5332 4738 5505 5507
subst 5338 5339 5200 5472 5508
* 5195 1
+ 55 5463
= 5510 5511
spec 4200 5190 4201
spec 5512 4738 5513
subst 5197 5334 5200 5509 5514
subst 5197 5200 5120 5331 5515
* 5191 445
* 5195 4667
= 5518 5510
refl 5517
law 5520
subst 5519 445 4738 5098 5521
* 1 4667
= 4668 5523
= 666 1
+ 5190 51
+ 5194 51
= 5527 1
+ 51 5189
+ 1 5529
+ 5 216
+ 51 8
= 5531 5532
spec 34 1 784
spec 33 51 5534
spec 5533 5189 5535
+ 5189 51
+ 1 5537
+ 5193 51
+ 5 5539
= 5540 8
+ 5193 1
+ 1 5193
= 5542 5543
spec 15 5189 784
spec 5544 51 5545
refl 5538
law 5547
subst 5541 5537 5529 5546 5548
+ 5194 1
+ 5 5542
= 5550 5551
spec 22 5189 3977
spec 5552 51 5553
subst 5528 5538 5530 5549 5554
subst 5528 5530 5191 5536 5555
s 5190
= 1 5527
+ 5190 0
s 5559
+ 5194 0
s 5561
= 5562 193
add0 5190
law 5564
refl 5560
law 5566
subst 5563 5559 5190 5565 5567
addS 5190 0
law 5569
subst 5528 5560 5557 5568 5570
refl 5526
law 5572
subst 5558 5526 5557 5571 5573
= 666 193
= 568 1
* 4840 1
* 4177 5
= 5578 1
+ 55 238
+ 4504 4896
= 5581 1
+ 1 238
+ 5 4896
= 5584 8
spec 5092 1 5093
refl 5583
law 5587
subst 5585 238 5189 5586 5588
+ 1 4896
= 5581 5590
refl 5580
law 5592
subst 5591 55 1 4601 5593
subst 5582 5583 5190 5589 5594
* 4177 1
+ 55 4542
= 5596 5597
spec 4200 112 4201
spec 5598 1 5599
subst 5579 5580 5190 5595 5600
= 568 64
refl 288
law 5603
subst 5602 283 4840 5066 5604
subst 5576 5577 5190 5601 5605
refl 444
law 5607
subst 5575 288 5190 5606 5608
subst 5525 5557 5526 5574 5609
subst 5525 5526 5191 5556 5610
refl 446
law 5612
subst 5524 444 5191 5611 5613
subst 5188 5517 5192 5522 5614
subst 5188 5192 5120 5516 5615
refl 447
law 5617
subst 5187 446 5120 5616 5618
subst 4670 5121 4683 5186 5619
subst 4670 4683 451 5116 5620
gen 5621
gen 5622
gen 5623
gen 5624
mp 456 4665 5625
intro 5626
imp 423 3360
all 5628
imp 5629 89
all 5630
imp 5631 89
imp 204 5632
all 5633
spec 5633 1 784
spec 92 1 784
mp 92 5635 5636
intro 5637
imp 287 3360
all 5639
imp 5640 89
all 5641
imp 5642 89
imp 379 5643
imp 5633 5644
all 5645
imp 821 434
all 5647
imp 5648 89
all 5649
imp 5650 89
imp 97 5651
ind 5633
* 740 1
* 303 0
s 5655
= 5654 5656
imp 5657 89
all 5658
imp 5659 89
imp 821 5660
all 5661
spec 5649 0 784
gen 887
mp 5662 5663 5664
intro 5665
intro 5666
mp 5652 5653 5667
spec 2543 5 2544
mp 102 5669 2546
mp 379 5670 784
mp 204 784 5671
= 7 561
imp 5673 89
all 5674
imp 5675 89
* 1959 17
s 5677
= 3370 5678
imp 5679 89
all 5680
imp 5681 89
imp 5676 5682
all 5683
imp 5684 89
all 5685
imp 5686 89
* 384 5
= 5688 3585
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
= 113 112
imp 5695 89
all 5696
imp 5697 89
* 514 5
= 5699 3596
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 995 5706
imp 3523 5707
imp 1957 5708
imp 1950 5709
imp 1429 2007
imp 229 5711
all 5712
* 685 5
s 3628
= 5714 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 379 5722
imp 2096 5723
imp 5713 5724
imp 2003 5725
all 5726
= 216 519
imp 5728 89
all 5729
imp 5730 89
= 59 690
imp 5732 89
all 5733
imp 5734 89
imp 363 5735
imp 229 5736
all 5737
* 1191 5
* 2188 1
s 5740
= 5739 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 379 5748
imp 375 5749
imp 5738 5750
imp 5731 5751
all 5752
all 5753
spec 400 112 784
spec 5754 17 5755
spec 5727 17 5756
spec 5710 5 5757
mp 359 5758 784
mp 371 5759 784
spec 92 17 784
mp 5698 5760 5761
mp 1057 5762 784
= 7 563
imp 5764 89
all 5765
imp 5766 89
* 3736 17
s 5768
= 3768 5769
imp 5770 89
all 5771
imp 5772 89
imp 5767 5773
all 5774
imp 5775 89
all 5776
imp 5777 89
= 7 1346
imp 5779 89
all 5780
imp 5781 89
* 2290 1
* 2324 17
s 5784
= 5783 5785
imp 5786 89
all 5787
imp 5788 89
imp 5782 5789
all 5790
imp 5791 89
all 5792
imp 5793 89
* 127 5769
+ 5795 17
* 3736 5796
s 5797
= 3768 5798
imp 5799 89
all 5800
imp 5801 89
imp 5767 5802
all 5803
* 17 3585
+ 5805 1
spec 5792 5806 784
* 1191 1
= 5808 5
imp 5809 89
all 5810
imp 5811 89
s 3846
* 3419 5813
* 112 5813
+ 5815 5
* 1959 5816
s 5817
= 1 5798
* 3736 1
s 5820
* 127 5821
+ 5822 1
* 3736 5823
s 5824
* 3738 5821
= 5825 5826
* 2324 1
s 5828
* 5 5829
+ 5830 1
* 2324 5831
s 5832
* 2324 5
s 5834
* 5835 5829
= 5833 5836
all 5837
spec 411 1959 784
spec 5838 112 5839
spec 5827 5 5840
refl 5818
law 5842
subst 5819 5818 5814 5841 5843
= 1 127
imp 5845 89
* 3738 5769
= 3768 5847
imp 5848 89
all 5849
imp 5850 89
* 2324 364
s 5852
= 5808 5853
imp 5854 89
all 5855
imp 5856 89
* 5853 5
= 5808 5858
imp 5859 89
all 5860
imp 5861 89
imp 5857 5862
= 3688 17
imp 5864 89
all 5865
imp 5866 89
= 3688 69
imp 5868 89
all 5869
imp 5870 89
imp 5867 5871
all 5872
* 193 512
s 5874
spec 249 5875 784
spec 5873 3419 5876
spec 5863 5813 5877
= 7 364
imp 5879 89
all 5880
imp 5881 89
= 5783 5853
imp 5883 89
all 5884
imp 5885 89
imp 3765 5886
spec 5887 1 784
spec 209 127 948
spec 251 127 950
mp 5767 5890 784
mp 1233 5889 5891
mp 5846 5892 784
mp 5882 5888 5893
mp 3772 5878 5894
mp 5851 784 5895
intro 5896
* 2324 112
s 5898
* 5853 5899
= 5783 5900
imp 5901 89
all 5902
imp 5903 89
subst 941 1 127 784 2903
* 1346 690
s 5906
* 5907 1
= 5908 5
imp 5909 89
all 5910
imp 5911 89
* 5813 3419
= 1 5847
* 3738 1
* 1 3738
= 5915 5916
spec 66 3419 784
spec 5917 5813 5918
refl 5814
law 5920
subst 5914 5814 5913 5919 5921
* 563 519
s 5923
* 5924 1
= 5925 5769
imp 5926 89
all 5927
imp 5928 89
= 5908 5899
imp 5930 89
all 5931
imp 5932 89
* 5899 5
= 5908 5934
imp 5935 89
all 5936
imp 5937 89
imp 5933 5938
* 1561 1196
s 5940
* 5941 1
= 5942 17
imp 5943 89
all 5944
imp 5945 89
= 5942 69
imp 5947 89
all 5948
imp 5949 89
imp 5946 5950
all 5951
* 561 512
s 5953
spec 249 5954 784
spec 5952 5813 5955
spec 5939 3419 5956
* 5954 17
= 5958 5813
spec 5927 17 784
mp 5959 5960 784
intro 5961
mp 5929 5957 5962
subst 5912 5913 5814 5922 5963
subst 5904 127 1 5905 5964
mp 5851 784 5965
intro 5966
mp 5846 5897 5967
intro 5968
dne 5969
subst 5812 5814 5818 5844 5970
intro 5971
gen 5972
mp 5804 5807 5973
intro 5974
mp 5794 784 5975
intro 5976
gen 5977
mp 5691 784 5978
intro 5979
dne 5980
mp 5778 784 5981
intro 5982
gen 5983
mp 5694 5763 5984
intro 5985
dne 5986
mp 5687 784 5987
intro 5988
gen 5989
mp 5631 5672 5990
intro 5991
dne 5992
intro 5993
intro 5994
gen 5995
mp 5646 5668 5996
mp 5634 5638 5997
intro 5998
intro 5999
gen 6000
gen 6001
mp 443 5627 6002
intro 6003
s 148
* 17 6005
+ 6006 5
* 112 6007
s 6008
= 6009 1
* 17 17
* 5 6011
* 1 6012
* 1 17
+ 6014 4695
+ 6013 6015
+ 51 6016
s 348
* 6018 6005
= 1 6019
= 6019 1
+ 51 4695
+ 51 6014
* 6022 6023
+ 51 4673
+ 51 4671
* 6025 6026
= 6027 1
+ 6013 4695
+ 6023 6029
* 5 4676
+ 6031 4673
+ 6026 6032
= 6033 1
+ 6014 6029
+ 51 6035
+ 4671 6032
+ 51 6037
= 6038 216
+ 6031 1
+ 4671 6040
+ 4671 1
+ 6031 6042
= 6041 6043
+ 4696 8
+ 4696 1
+ 5 6046
= 6045 6047
all 6048
spec 34 6014 784
spec 6049 6013 6050
spec 6044 4695 6051
refl 6036
law 6053
subst 6039 6035 6016 6052 6054
+ 6026 1
+ 51 6042
= 6056 6057
+ 4196 1
= 6059 5532
all 6060
spec 23 51 784
spec 6061 6014 6062
spec 6058 6029 6063
subst 6034 6036 6017 6055 6064
* 51 6023
* 4695 6023
+ 6066 6067
* 51 6026
* 4673 6026
+ 6069 6070
= 6071 1
+ 6023 6067
+ 6026 6070
= 6074 6056
= 6070 1
+ 4695 6013
+ 4673 1
+ 1 4673
= 6078 6079
spec 15 4695 784
spec 6080 6013 6081
* 4695 6014
+ 4993 6083
* 4673 51
* 4673 4671
+ 6085 6086
= 6087 1
+ 4695 6083
+ 4673 6086
= 6090 6078
= 6086 1
* 1 6011
* 5 6093
* 5 4675
* 17 6095
= 6096 1
* 64 6011
spec 5002 6011 5003
* 59 6011
* 69 4675
* 1 4675
= 6101 6102
= 70 6014
spec 66 5 784
spec 6104 1 6105
refl 6100
law 6107
subst 6103 59 64 6106 6108
= 1 6101
* 148 1
* 112 59
= 6111 6112
all 6113
spec 86 5 784
spec 6114 1 6115
spec 84 6011 6116
subst 6110 6100 6094 6117 6108
subst 6097 6100 6098 6109 6118
subst 6097 6098 6013 6099 6119
* 17 6014
* 5 6121
* 112 4671
* 17 6123
= 6124 70
= 6123 1
* 6014 17
* 4671 1
* 5 238
= 6128 6129
spec 85 17 4539
spec 6130 17 6131
* 70 17
* 148 112
= 6134 5189
= 238 5189
spec 66 17 784
spec 6136 1 6137
refl 6133
law 6139
subst 6135 70 6014 6138 6140
= 1 6134
spec 4932 1 4933
spec 6113 17 6143
subst 6142 6133 6121 6144 6140
subst 6126 6133 6127 6141 6145
subst 6126 6127 6093 6132 6146
refl 6122
law 6148
subst 6125 6121 6093 6147 6149
* 17 238
= 5020 6151
spec 6114 17 6115
spec 6152 6014 6153
subst 6092 6122 6094 6150 6154
subst 6092 6094 6013 6120 6155
refl 6089
law 6157
subst 6091 6083 6013 6156 6158
+ 1 6086
= 6087 6160
spec 53 4695 784
refl 6084
law 6163
subst 6161 4993 4695 6162 6164
subst 6088 6089 6077 6159 6165
* 4673 216
+ 6085 5020
= 6167 6168
* 4698 8
* 4698 5
+ 6171 4926
= 6170 6172
all 6173
spec 74 4695 784
spec 6174 51 6175
spec 6169 6014 6176
subst 6076 6084 6077 6166 6177
subst 6076 6077 6029 6082 6178
refl 6073
law 6180
subst 6075 6067 6029 6179 6181
+ 1 6070
= 6071 6183
= 6069 1
* 51 51
* 51 6014
+ 6186 6187
* 51 4671
+ 6186 6189
= 6190 1
+ 51 6187
+ 51 6189
= 6193 216
spec 56 6014 784
refl 6192
law 6196
subst 6194 6187 6014 6195 6197
+ 1 6189
= 6190 6199
spec 56 51 784
refl 6188
law 6202
subst 6200 6186 51 6201 6203
subst 6191 6192 6023 6198 6204
* 51 216
+ 6186 55
= 6206 6207
spec 5501 51 5502
spec 6208 6014 6209
subst 6185 6188 6023 6205 6210
refl 6068
law 6212
subst 6184 6066 6023 6211 6213
subst 6072 6073 6030 6182 6214
* 6025 1
+ 55 5020
= 6216 6217
spec 4200 4695 4201
spec 6218 6023 6219
subst 6028 6068 6030 6215 6220
subst 6028 6030 6017 6065 6221
* 6022 402
* 6025 6005
= 6224 6216
= 6005 1
+ 6014 51
+ 1 4671
= 6042 6228
spec 15 6014 784
spec 6229 51 6230
s 6014
+ 4671 51
= 1 6233
= 6233 1
+ 6014 0
s 6236
+ 4671 0
s 6238
= 6239 193
add0 6014
law 6241
refl 6237
law 6243
subst 6240 6236 6014 6242 6244
addS 6014 0
law 6246
subst 6235 6237 6232 6245 6247
refl 6227
law 6249
subst 6234 6227 6232 6248 6250
= 6005 193
refl 402
law 6253
subst 6252 70 6014 6138 6254
subst 6226 6232 6227 6251 6255
subst 6226 6227 6023 6231 6256
refl 6223
law 6258
subst 6225 402 6023 6257 6259
* 1 6005
= 6019 6261
= 6018 1
+ 4695 51
spec 6080 51 6081
s 4695
+ 4673 51
= 1 6267
= 6267 1
+ 4695 0
s 6270
+ 4673 0
s 6272
= 6273 193
add0 4695
law 6275
refl 6271
law 6277
subst 6274 6270 4695 6276 6278
addS 4695 0
law 6280
subst 6269 6271 6266 6279 6281
refl 6264
law 6283
subst 6268 6264 6266 6282 6284
= 6018 193
spec 6136 5 6137
refl 407
law 6288
subst 6286 69 4695 6287 6289
subst 6263 6266 6264 6285 6290
subst 6263 6264 6022 6265 6291
refl 408
law 6293
subst 6262 407 6022 6292 6294
subst 6021 6223 6024 6260 6295
subst 6021 6024 6017 6222 6296
subst 6020 408 6017 6297 6294
+ 6016 51
+ 4671 4673
+ 6031 6300
+ 6301 51
= 6302 1
+ 51 6015
+ 6013 6304
+ 6031 216
+ 51 6040
= 6306 6307
* 17 4701
+ 6309 8
+ 6309 1
+ 5 6311
= 6310 6312
all 6313
spec 34 6013 784
spec 6314 51 6315
spec 6308 6015 6316
+ 6015 51
+ 6013 6318
+ 6300 51
+ 6031 6320
= 6321 6040
= 6320 1
+ 6014 6022
+ 4671 216
= 6325 6057
spec 6049 51 6050
spec 6326 4695 6327
+ 6014 6264
+ 4671 6267
= 6330 6042
refl 6329
law 6332
subst 6331 6264 6022 6265 6333
+ 6300 1
+ 4671 6078
= 6335 6336
+ 4696 5
+ 6338 1
= 6339 6045
all 6340
spec 23 6014 784
spec 6341 4695 6342
spec 6337 51 6343
subst 6323 6329 6324 6334 6344
subst 6323 6324 6304 6328 6345
refl 6319
law 6347
subst 6322 6318 6304 6346 6348
+ 6301 1
+ 6031 6335
= 6350 6351
+ 6309 5
+ 6353 1
= 6354 6310
all 6355
spec 23 6013 784
spec 6356 6015 6357
spec 6352 51 6358
subst 6303 6319 6305 6349 6359
subst 6303 6305 6017 6317 6360
s 6016
= 1 6302
+ 6016 0
s 6364
+ 6301 0
s 6366
= 6367 193
add0 6016
law 6369
refl 6365
law 6371
subst 6368 6364 6016 6370 6372
addS 6016 0
law 6374
subst 6303 6365 6362 6373 6375
refl 6299
law 6377
subst 6363 6299 6362 6376 6378
= 6009 193
= 6008 1
* 1 4695
+ 6382 5
+ 1 6383
* 17 6384
* 5 4673
+ 6386 17
+ 5 6387
* 112 6388
= 6389 1
* 17 6383
+ 70 6391
* 112 6387
+ 148 6393
= 6394 1
+ 6014 6391
+ 4671 6393
= 6397 6042
= 6393 1
* 17 6382
+ 6400 69
* 112 6386
+ 6402 348
= 6403 1
+ 6013 69
+ 6031 348
= 6406 6040
refl 6405
law 6408
subst 6407 69 4695 6287 6409
+ 1 348
= 6403 6411
= 6402 1
* 17 4695
* 1 6414
* 5 5389
= 6416 59
= 5389 1
* 4695 17
spec 6152 17 6153
* 69 17
= 5395 5189
refl 6421
law 6423
subst 6422 69 4695 6287 6424
= 1 5395
* 348 1
* 112 70
= 6427 6428
spec 4932 5 4933
spec 6429 17 6430
subst 6426 6421 6414 6431 6424
subst 6418 6421 6419 6425 6432
subst 6418 6419 6012 6420 6433
refl 6415
law 6435
subst 6417 6414 6012 6434 6436
* 6014 4695
spec 6130 4695 6131
* 70 4695
* 148 4673
= 6441 4674
refl 6440
law 6443
subst 6442 70 6014 6138 6444
= 1 6441
spec 6113 4695 6143
subst 6446 6440 6400 6447 6444
subst 6413 6440 6438 6445 6448
subst 6413 6438 6415 6439 6449
subst 6413 6415 6013 6437 6450
refl 6401
law 6452
subst 6412 6400 6013 6451 6453
subst 6404 6405 6029 6410 6454
+ 6386 1
* 112 6456
+ 6402 238
= 6457 6458
spec 4899 6382 4900
spec 6459 5 6460
subst 6399 6401 6029 6455 6461
refl 6396
law 6463
subst 6398 6391 6029 6462 6464
+ 1 6393
= 6394 6466
refl 6392
law 6468
subst 6467 70 6014 6138 6469
subst 6395 6396 6035 6465 6470
spec 4899 1 4900
spec 4044 6383 6472
subst 6390 6392 6035 6471 6473
subst 6390 6035 6016 6052 6474
= 6008 238
= 6007 1
+ 6383 1
+ 6387 5
= 6479 1
+ 6382 13
+ 6386 8
+ 5 6456
= 6482 6483
* 17 4698
+ 6485 8
+ 6485 1
+ 5 6487
= 6486 6488
all 6489
spec 34 6382 784
spec 6490 1 6491
spec 6484 5 6492
+ 6382 8
+ 6386 18
= 6495 6456
refl 6494
law 6497
subst 6496 8 13 4245 6498
+ 6387 1
+ 6386 25
= 6500 6501
+ 6485 5
+ 6503 1
= 6504 6486
all 6505
spec 23 6382 784
spec 6506 5 6507
spec 6502 1 6508
subst 6480 6494 6481 6499 6509
subst 6480 6481 6384 6493 6510
= 6007 13
= 6006 1
* 5 6023
* 17 6026
= 6515 1
+ 5 6382
spec 3335 6382 3336
* 5 6014
+ 4028 6519
* 17 4671
+ 4031 6521
= 6522 1
+ 5 6519
+ 17 6521
= 6525 25
= 6521 1
* 64 17
spec 5002 17 5003
* 59 17
* 69 112
= 6531 5189
refl 6530
law 6533
subst 6532 59 64 6106 6534
= 1 6531
spec 84 17 6116
subst 6536 6530 6519 6537 6534
subst 6527 6530 6528 6535 6538
subst 6527 6528 6382 6529 6539
refl 6524
law 6541
subst 6526 6519 6382 6540 6542
+ 1 6521
= 6522 6544
refl 6520
law 6546
subst 6545 4028 5 4054 6547
subst 6523 6524 6517 6543 6548
spec 4061 6014 4062
subst 6516 6520 6517 6549 6550
subst 6516 6517 6383 6518 6551
= 6006 70
refl 403
law 6554
subst 6553 402 6023 6257 6555
subst 6513 6514 6383 6552 6556
refl 404
law 6558
subst 6512 403 6383 6557 6559
subst 6477 6478 6384 6511 6560
refl 405
law 6562
subst 6476 404 6384 6561 6563
subst 6381 6385 6016 6475 6564
refl 406
law 6566
subst 6380 405 6016 6565 6567
subst 6010 6362 6299 6379 6568
subst 6010 6299 6017 6361 6569
subst 6010 6017 408 6298 6570
gen 6571
gen 6572
gen 6573
mp 412 6004 6574
intro 6575
* 1624 5
* 5954 1
s 6578
= 6577 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
= 58 364
imp 6587 89
all 6588
spec 1956 193 784
spec 220 1 784
mp 220 6590 6591
= 113 127
imp 6593 89
all 6594
imp 6595 89
imp 635 186
imp 1773 6597
spec 877 17 878
spec 6598 112 6599
+ 193 5
= 6601 17
spec 421 5 784
+ 6 17
= 6604 1
+ 51 13
+ 168 5
= 1 6607
= 6607 1
+ 51 17
+ 6610 5
= 6611 1
+ 51 18
= 6613 216
refl 5532
law 6615
subst 6614 8 13 4245 6616
+ 6610 1
+ 51 25
= 6618 6619
spec 6061 5 6062
spec 6620 1 6621
subst 6612 5532 6606 6617 6622
= 6607 13
= 168 1
+ 5 51
spec 3335 51 3336
+ 17 51
= 1 6628
= 6628 1
+ 5 0
s 6631
+ 17 0
s 6633
= 6634 193
add0 5
law 6636
refl 6632
law 6638
subst 6635 6631 5 6637 6639
addS 5 0
law 6641
subst 6630 6632 6 6640 6642
refl 6626
law 6644
subst 6629 6626 6 6643 6645
subst 6625 6626 4196 6627 6646
refl 7
law 6648
subst 6624 6 4196 6647 6649
subst 6609 6059 6606 6623 6650
subst 6608 7 6606 6651 6649
+ 216 5
spec 6061 1 6062
spec 6060 5 6654
= 6604 42
= 6 1
+ 1 51
spec 15 1 784
spec 14 51 6659
= 1 6626
= 6626 1
+ 1 0
s 6663
= 6632 193
add0 1
law 6666
refl 6664
law 6668
subst 6665 6663 1 6667 6669
addS 1 0
law 6671
subst 6662 6664 193 6670 6672
refl 6658
law 6674
subst 6661 6658 193 6673 6675
subst 6657 6658 216 6660 6676
refl 6601
law 6678
subst 6656 193 216 6677 6679
subst 6605 6653 6606 6655 6680
subst 6605 6606 7 6652 6681
subst 6605 7 17 784 6682
mp 6602 6603 6683
intro 6684
mp 423 6600 6685
mp 6596 6686 784
mp 995 6592 6687
* 2122 5
s 5925
= 6689 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
* 1624 1
* 1623 1623
* 1623 6699
s 6700
= 6698 6701
imp 6702 89
all 6703
= 216 1623
imp 6705 89
all 6706
imp 6707 89
spec 346 380 784
= 216 568
imp 6710 89
all 6711
imp 6712 89
imp 229 6713
imp 3531 6714
spec 236 168 784
spec 6715 364 6716
mp 3527 6717 3563
mp 2003 6718 784
mp 6708 6709 6719
* 563 690
s 6721
* 6722 5
s 5908
= 6723 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
* 561 17
* 561 2121
* 6732 6733
+ 6734 5
* 2122 6735
= 6736 6690
imp 6737 89
all 6738
imp 6739 89
* 283 5
* 283 1623
* 6741 6742
+ 6743 1
spec 6729 6744 784
* 1624 6744
* 5954 6743
s 6747
= 6746 6748
spec 6738 6743 784
= 6736 1
* 1624 6743
+ 6752 6698
* 2122 6734
+ 6754 6689
= 6755 1
+ 6752 6701
* 2121 2121
* 2121 6758
s 6759
+ 6754 6760
= 6761 1
* 513 6743
s 6763
+ 6752 6764
* 2011 6734
s 6766
+ 6754 6767
= 6768 1
+ 1624 513
* 6770 6743
s 6771
+ 2122 2011
* 6773 6734
s 6774
* 1 6734
s 6776
= 6775 6777
= 1 5924
= 5924 1
+ 283 168
* 6781 512
s 6782
+ 561 283
* 6784 519
s 6785
= 6786 1
+ 1623 513
s 6788
= 1 6773
+ 2122 1
+ 2121 1
s 6792
= 6791 6793
spec 11 1623 784
spec 6794 513 6795
refl 6770
law 6797
subst 6790 6770 6789 6796 6798
= 6786 193
* 6784 1
+ 571 288
= 6801 6802
+ 563 5
* 6804 1
+ 2775 59
= 6805 6806
all 6807
spec 80 283 784
spec 6808 168 6809
spec 6803 512 6810
refl 6783
law 6812
subst 6800 6782 6788 6811 6813
subst 6787 6789 6770 6799 6814
* 1 519
s 6816
= 5924 6817
+ 283 17
s 6819
= 1 6784
addS 283 17
law 6822
refl 6781
law 6824
subst 6821 6781 6820 6823 6825
= 563 193
+ 561 112
= 1 6828
refl 6819
law 6830
subst 6829 6819 127 784 6831
refl 561
law 6833
subst 6827 127 6819 6832 6834
subst 4208 6820 6781 6826 6835
refl 5954
law 6837
subst 6818 561 6781 6836 6838
subst 6780 6783 6770 6815 6839
subst 6779 5954 6770 6840 6838
refl 6772
law 6842
subst 6778 6770 5954 6841 6843
+ 6752 6763
s 6845
+ 6754 6766
s 6847
= 6848 193
= 1 6774
* 6773 1
* 2122 1
* 2011 1
+ 6852 6853
= 6851 6854
+ 6722 5
* 6856 1
* 6722 1
+ 6858 59
= 6857 6859
all 6860
spec 80 1624 784
spec 6861 513 6862
spec 6855 6743 6863
refl 6771
law 6865
subst 6850 6771 6845 6864 6866
refl 6846
law 6868
subst 6849 6845 6771 6867 6869
addS 6752 6763
law 6871
subst 6769 6846 6772 6870 6872
subst 6769 6772 6748 6844 6873
+ 6754 193
= 6761 6875
= 1 6766
= 6766 1
* 168 6741
* 512 6742
* 6879 6880
* 519 6733
* 1 6882
= 6883 6759
* 283 6732
= 1 6885
= 6885 1
* 168 5
* 283 6888
* 283 17
* 561 6890
= 6891 571
refl 6889
law 6893
subst 6892 6888 512 784 6894
+ 6386 4671
+ 4695 6896
+ 5 6897
= 1 6891
= 6891 1
+ 5 4695
* 4840 6901
* 4177 4678
= 6903 1
+ 6901 6896
+ 4678 1
+ 17 6078
= 6906 6907
spec 3934 4695 3935
spec 6908 6896 6909
* 51 6901
* 112 6901
+ 6911 6912
* 51 4678
* 127 4678
+ 6914 6915
= 6916 1
+ 6901 6912
+ 4678 6915
= 6919 6906
= 6915 1
+ 4671 6386
+ 1 4696
= 6046 6923
spec 15 4671 784
spec 6924 6386 6925
* 112 4695
+ 148 6927
* 127 4673
+ 146 6929
= 6930 1
+ 4671 6927
+ 4696 6929
= 6933 6046
= 6929 1
* 5 348
* 17 4666
= 6937 70
refl 6936
law 6939
subst 6938 348 4673 5094 6940
* 4671 17
* 4696 1
* 17 4542
= 6943 6944
spec 6114 112 6115
spec 6945 17 6946
* 148 17
* 146 112
= 6949 5189
refl 6948
law 6951
subst 6950 148 4671 5430 6952
= 1 6949
* 146 1
* 127 70
= 6955 6956
spec 5405 5 5406
spec 6957 17 6958
subst 6954 6948 6927 6959 6952
subst 6935 6948 6942 6953 6960
subst 6935 6942 6936 6947 6961
subst 6935 6936 6386 6941 6962
refl 6932
law 6964
subst 6934 6927 6386 6963 6965
+ 1 6929
= 6930 6967
refl 6928
law 6969
subst 6968 148 4671 5430 6970
subst 6931 6932 6922 6966 6971
* 127 25
+ 146 4542
= 6973 6974
* 364 8
+ 4544 4193
= 6976 6977
all 6978
spec 74 112 784
spec 6979 5 6980
spec 6975 4695 6981
subst 6921 6928 6922 6972 6982
subst 6921 6922 6896 6926 6983
refl 6918
law 6985
subst 6920 6912 6896 6984 6986
+ 1 6915
= 6916 6988
= 6914 1
* 51 4695
+ 4504 6991
+ 3542 5476
= 6993 1
+ 5 6991
+ 17 5476
= 6996 25
spec 56 4695 784
refl 6995
law 6999
subst 6997 6991 4695 6998 7000
+ 1 5476
= 6993 7002
refl 6992
law 7004
subst 7003 4504 5 5490 7005
subst 6994 6995 6901 7001 7006
spec 5497 4695 5503
subst 6990 6992 6901 7007 7008
refl 6913
law 7010
subst 6989 6911 6901 7009 7011
subst 6917 6918 6905 6987 7012
spec 5598 6901 5599
subst 6904 6913 6905 7013 7014
subst 6904 6905 6898 6910 7015
* 4840 6888
* 4177 6890
= 7018 5596
= 6890 1
* 6610 5
* 4840 17
= 7022 1
+ 4504 69
+ 3542 348
= 7025 1
+ 5 69
+ 17 348
= 7028 25
refl 7027
law 7030
subst 7029 69 4695 6287 7031
= 7025 6411
refl 7024
law 7034
subst 7033 4504 5 5490 7035
subst 7026 7027 6901 7032 7036
= 5577 5580
spec 4200 17 4201
spec 7038 5 7039
subst 7023 7024 6901 7037 7040
= 6890 6014
= 283 1
spec 1552 51 1553
= 1 5048
= 5048 1
= 5053 193
add0 17
law 7048
refl 6634
law 7050
subst 7047 6633 17 7049 7051
addS 17 0
law 7053
subst 7046 6634 168 7052 7054
refl 6628
law 7056
subst 7045 6628 168 7055 7057
subst 7043 6628 6610 7044 7058
refl 6888
law 7060
subst 7042 168 6610 7059 7061
subst 7020 7021 6901 7041 7062
refl 7017
law 7064
subst 7019 6888 6901 7063 7065
* 1 6890
= 6891 7067
subst 7068 283 4840 5066 6894
subst 6900 7017 6902 7066 7069
subst 6900 6902 6898 7016 7070
subst 6899 6889 6898 7071 6894
+ 5 4671
* 6610 7073
+ 17 4696
* 4840 7075
= 7076 1
+ 4695 6386
+ 7073 7078
+ 4673 6485
+ 7075 7080
= 7081 1
+ 4671 7078
+ 5 7083
+ 4696 7080
+ 17 7085
= 7086 25
= 7085 1
+ 4695 6922
+ 4696 6485
+ 4673 7090
= 7091 6078
refl 7089
law 7093
subst 7092 6922 6896 6926 7094
+ 4696 6078
+ 4673 6046
= 7096 7097
+ 4811 8
+ 4811 1
+ 5 7100
= 7099 7101
all 7102
spec 34 4671 784
spec 7103 4695 7104
spec 7098 6386 7105
subst 7088 7089 6897 7095 7106
refl 7084
law 7108
subst 7087 7083 6897 7107 7109
+ 7075 1
+ 17 6046
= 7111 7112
spec 3934 4671 3935
spec 7113 7078 7114
subst 7082 7084 6898 7110 7115
* 51 7073
* 17 7073
+ 7117 7118
* 51 7075
* 112 7075
+ 7120 7121
= 7122 1
+ 7073 7118
+ 7075 7121
= 7125 7111
= 7121 1
+ 69 6521
* 112 4696
+ 348 7129
= 7130 1
+ 4695 6521
+ 4673 7129
= 7133 6078
= 7129 1
* 4695 112
spec 6152 112 6153
* 348 127
= 7138 4534
refl 6531
law 7140
subst 7139 69 4695 6287 7141
= 1 7138
spec 6429 112 6430
subst 7143 6531 6521 7144 7141
subst 7135 6531 7136 7142 7145
subst 7135 7136 6386 7137 7146
refl 7132
law 7148
subst 7134 6521 6386 7147 7149
+ 1 7129
= 7130 7151
refl 7128
law 7153
subst 7152 69 4695 6287 7154
subst 7131 7132 7078 7150 7155
* 112 25
+ 348 238
= 7157 7158
spec 4899 5 4900
spec 7159 4671 7160
subst 7127 7128 7078 7156 7161
refl 7124
law 7163
subst 7126 7118 7078 7162 7164
+ 1 7121
= 7122 7166
= 7120 1
+ 4504 6189
* 51 4696
+ 3542 7170
= 7171 1
+ 5 6189
+ 17 7170
= 7174 25
spec 56 4671 784
refl 7173
law 7177
subst 7175 6189 4671 7176 7178
+ 1 7170
= 7171 7180
refl 7169
law 7182
subst 7181 4504 5 5490 7183
subst 7172 7173 7073 7179 7184
spec 5497 4671 5503
subst 7168 7169 7073 7185 7186
refl 7119
law 7188
subst 7167 7117 7073 7187 7189
subst 7123 7124 7079 7165 7190
spec 7038 7073 7039
subst 7077 7119 7079 7191 7192
subst 7077 7079 6898 7116 7193
* 6610 6741
* 4840 6732
= 7196 5577
= 6732 1
* 4840 5
* 4177 17
= 7200 1
+ 4504 148
+ 3542 146
= 7203 1
+ 5 148
+ 17 146
= 7206 25
refl 7205
law 7208
subst 7207 148 4671 5430 7209
+ 1 146
= 7203 7211
refl 7202
law 7213
subst 7212 4504 5 5490 7214
subst 7204 7205 7073 7210 7215
spec 5598 5 5599
subst 7201 7202 7073 7216 7217
= 6732 6014
refl 6741
law 7220
subst 7219 283 4840 5066 7221
subst 7198 7199 7073 7218 7222
refl 7195
law 7224
subst 7197 6741 7073 7223 7225
* 1 6732
= 6885 7227
refl 6879
law 7229
subst 7228 168 6610 7059 7230
subst 6887 7195 7074 7226 7231
subst 6887 7074 6898 7194 7232
subst 6887 6898 6889 7072 7233
subst 6887 6889 1623 6895 7234
subst 6886 6879 1623 7235 7230
* 2121 1
= 7237 6759
= 1 6882
= 6882 1
* 512 283
* 7241 1623
* 519 561
* 7243 2121
* 1 2121
= 7244 7245
* 519 1
= 7247 6816
spec 66 512 784
spec 7248 283 7249
refl 7242
law 7251
subst 7246 7241 1623 7250 7252
= 1 7244
* 7243 1
* 519 571
= 7255 7256
* 690 5
* 7258 1
* 690 59
= 7259 7260
all 7261
spec 86 512 784
spec 7262 283 7263
spec 7257 1623 7264
subst 7254 7242 6880 7265 7252
subst 7240 7242 6699 7253 7266
refl 6880
law 7268
subst 7239 6880 6699 7267 7269
refl 6700
law 7271
subst 7238 6699 6880 7270 7272
subst 6884 1623 6879 7236 7273
* 6732 1
* 2011 7275
* 6885 7247
= 7276 7277
* 3645 59
* 690 1
* 568 7280
= 7279 7281
all 7282
* 2771 59
* 1171 70
= 7284 7285
all 7286
all 7287
spec 354 168 784
spec 7288 512 7289
spec 7283 6741 7290
spec 7278 6742 7291
subst 6878 6881 6700 7274 7292
refl 6763
law 7294
subst 6877 6763 6700 7293 7295
refl 6757
law 7297
subst 6876 6700 6763 7296 7298
subst 6762 6765 6748 6874 7299
+ 6754 1
= 6755 7301
refl 6753
law 7303
subst 7302 6698 6701 784 7304
subst 6756 6757 6748 7300 7305
+ 6734 1
* 2122 7307
+ 6754 6852
= 7308 7309
* 6722 8
+ 6723 6858
= 7311 7312
all 7313
spec 74 1624 784
spec 7314 6743 7315
spec 7310 1 7316
subst 6751 6753 6748 7306 7317
mp 6749 6750 7318
intro 7319
mp 6740 6745 7320
intro 7321
mp 6731 784 7322
intro 7323
gen 7324
mp 6704 6720 7325
intro 7326
dne 7327
mp 6697 784 7328
intro 7329
gen 7330
mp 6589 6688 7331
intro 7332
dne 7333
mp 6586 784 7334
intro 7335
gen 7336
mp 378 784 7337
intro 7338
dne 7339
intro 7340
intro 7341
intro 7342
intro 7343
gen 7344
gen 7345
gen 7346
gen 7347
mp 401 6576 7348
intro 7349
* 4666 69
= 7351 1
* 112 83
* 112 69
* 127 7354
= 7355 1
* 112 5001
* 146 148
= 1 7358
spec 6957 70 6958
refl 350
law 7361
subst 7359 350 7357 7360 7362
= 7355 4542
= 7354 1
* 17 148
= 1 7366
= 7366 1
= 7366 70
refl 5001
law 7370
subst 7369 70 6014 6138 7371
subst 7368 6519 6382 6540 7372
subst 7367 5001 6382 7373 7371
* 17 64
= 6927 1
* 1 69
= 6936 59
refl 7377
law 7379
subst 7378 69 4695 6287 7380
* 6014 5
spec 6130 5 6131
* 70 5
= 6948 6014
refl 7384
law 7386
subst 7385 70 6014 6138 7387
= 1 6948
spec 6113 5 6143
subst 7389 7384 7375 7390 7387
subst 7376 7384 7382 7388 7391
subst 7376 7382 7377 7383 7392
subst 7376 7377 6382 7381 7393
= 7354 238
refl 83
law 7396
subst 7395 59 64 6106 7397
subst 7365 7375 6382 7394 7398
subst 7365 6382 5001 7374 7399
refl 7353
law 7401
subst 7364 83 5001 7400 7402
subst 7356 7357 350 7363 7403
spec 5404 59 5407
subst 7352 7353 350 7404 7405
gen 7406
gen 7407
gen 7408
gen 7409
mp 355 7350 7410
intro 7411
spec 337 1 784
mp 229 7413 784
* 168 1
* 17 6011
s 7416
= 7415 7417
imp 7418 89
all 7419
imp 7420 89
s 59
* 6 7422
= 7423 341
spec 7419 7422 784
s 64
* 193 7426
* 1 1
* 1 7428
s 7429
= 7427 7430
subst 2304 5 193 784 2306
s 6
* 6 5
s 7434
* 7433 7435
= 7436 1
+ 7428 7429
+ 7428 7438
+ 7428 7439
+ 1 7440
+ 1 7441
+ 1 7442
+ 51 7443
+ 51 7444
* 193 193
* 193 7446
s 7447
* 6 6
* 6 7449
s 7450
= 1 7451
= 7451 1
+ 7444 51
+ 339 340
+ 339 7455
+ 339 7456
+ 5 7457
+ 5 7458
+ 5 7459
+ 51 7460
+ 7461 51
= 7462 1
+ 7443 51
+ 51 7464
+ 7460 51
+ 51 7466
= 7467 216
= 7466 1
+ 51 7442
+ 1 7470
spec 5533 7442 5535
+ 7442 51
+ 1 7473
+ 7459 51
+ 5 7475
= 7476 8
= 7475 1
+ 51 7441
+ 1 7479
spec 5533 7441 5535
+ 7441 51
+ 1 7482
+ 7458 51
+ 5 7484
= 7485 8
= 7484 1
+ 51 7440
+ 1 7488
spec 5533 7440 5535
+ 7440 51
+ 1 7491
+ 7457 51
+ 5 7493
= 7494 8
= 7493 1
+ 51 7439
+ 7428 7497
+ 339 216
+ 339 1
+ 51 7500
= 7499 7501
+ 6011 8
+ 6011 1
+ 5 7504
= 7503 7505
all 7506
spec 34 7428 784
spec 7507 51 7508
spec 7502 7439 7509
+ 7439 51
+ 7428 7511
+ 7456 51
+ 339 7513
= 7514 7500
= 7513 1
+ 51 7438
+ 7428 7517
spec 7502 7438 7509
+ 7438 51
+ 7428 7520
+ 7455 51
+ 339 7522
= 7523 7500
= 7522 1
+ 51 7429
+ 7428 7526
spec 7502 7429 7509
+ 7429 51
+ 7428 7529
+ 340 51
+ 339 7531
= 7532 7500
+ 340 1
+ 1 340
= 7534 7535
spec 15 7429 784
spec 7536 51 7537
refl 7530
law 7539
subst 7533 7529 7526 7538 7540
+ 7455 1
+ 339 7534
= 7542 7543
+ 6011 5
+ 7545 1
= 7546 7503
all 7547
spec 23 7428 784
spec 7548 7429 7549
spec 7544 51 7550
subst 7525 7530 7527 7541 7551
subst 7525 7527 7517 7528 7552
refl 7521
law 7554
subst 7524 7520 7517 7553 7555
+ 7456 1
+ 339 7542
= 7557 7558
spec 7548 7438 7549
spec 7559 51 7560
subst 7516 7521 7518 7556 7561
subst 7516 7518 7497 7519 7562
refl 7512
law 7564
subst 7515 7511 7497 7563 7565
+ 7457 1
+ 339 7557
= 7567 7568
spec 7548 7439 7549
spec 7569 51 7570
subst 7496 7512 7498 7566 7571
subst 7496 7498 7488 7510 7572
refl 7492
law 7574
subst 7495 7491 7488 7573 7575
+ 7458 1
+ 5 7567
= 7577 7578
spec 22 7440 3977
spec 7579 51 7580
subst 7487 7492 7489 7576 7581
subst 7487 7489 7479 7490 7582
refl 7483
law 7584
subst 7486 7482 7479 7583 7585
+ 7459 1
+ 5 7577
= 7587 7588
spec 22 7441 3977
spec 7589 51 7590
subst 7478 7483 7480 7586 7591
subst 7478 7480 7470 7481 7592
refl 7474
law 7594
subst 7477 7473 7470 7593 7595
+ 7460 1
+ 5 7587
= 7597 7598
spec 22 7442 3977
spec 7599 51 7600
subst 7469 7474 7471 7596 7601
subst 7469 7471 7444 7472 7602
refl 7465
law 7604
subst 7468 7464 7444 7603 7605
+ 7461 1
+ 51 7597
= 7607 7608
spec 6061 7443 6062
spec 7609 51 7610
subst 7463 7465 7445 7606 7611
s 7444
= 1 7462
+ 7444 0
s 7615
+ 7461 0
s 7617
= 7618 193
add0 7444
law 7620
refl 7616
law 7622
subst 7619 7615 7444 7621 7623
addS 7444 0
law 7625
subst 7463 7616 7613 7624 7626
refl 7454
law 7628
subst 7614 7454 7613 7627 7629
= 7451 193
= 7450 1
+ 1 7428
+ 1 7633
+ 51 7634
* 216 7635
+ 5 339
+ 5 7637
+ 51 7638
* 4196 7639
= 7640 1
+ 1 7439
+ 7635 7642
+ 5 7456
+ 7639 7644
= 7645 1
+ 7634 7642
+ 51 7647
+ 7638 7644
+ 51 7649
= 7650 216
= 7649 1
+ 7633 7642
+ 1 7653
+ 7637 7644
+ 5 7655
= 7656 8
= 7655 1
+ 7428 7642
+ 1 7659
+ 339 7644
+ 5 7661
= 7662 8
+ 339 8
+ 5 7500
= 7664 7665
spec 7507 1 7508
spec 7666 7439 7667
refl 7660
law 7669
subst 7663 7659 7441 7668 7670
+ 7637 1
= 7672 7665
spec 22 7428 3977
spec 7673 7642 7674
subst 7658 7660 7442 7671 7675
refl 7654
law 7677
subst 7657 7653 7442 7676 7678
+ 7638 1
+ 5 7672
= 7680 7681
spec 22 7633 3977
spec 7682 7642 7683
subst 7652 7654 7443 7679 7684
refl 7648
law 7686
subst 7651 7647 7443 7685 7687
+ 7639 1
+ 51 7680
= 7689 7690
spec 6061 7634 6062
spec 7691 7642 7692
subst 7646 7648 7444 7688 7693
* 51 7635
* 1 7635
+ 7695 7696
* 51 7639
* 5 7639
+ 7698 7699
= 7700 1
+ 7635 7696
+ 7639 7699
= 7703 7689
= 7699 1
* 1 7634
+ 52 7706
* 5 7638
+ 4028 7708
= 7709 1
+ 1 7706
+ 5 7708
= 7712 8
= 7708 1
* 1 7633
+ 7428 7715
* 5 7637
+ 339 7717
= 7718 7500
* 5 8
+ 339 59
= 7720 7721
spec 73 1 4082
spec 7722 7428 7723
refl 7716
law 7725
subst 7719 7715 7438 7724 7726
spec 7722 7633 7723
subst 7714 7716 7439 7727 7728
refl 7711
law 7730
subst 7713 7706 7439 7729 7731
+ 1 7708
= 7709 7733
refl 7707
law 7735
subst 7734 52 1 4090 7736
subst 7710 7711 7642 7732 7737
spec 4097 7634 4098
subst 7705 7707 7642 7738 7739
refl 7702
law 7741
subst 7704 7696 7642 7740 7742
+ 1 7699
= 7700 7744
= 7698 1
* 51 7634
+ 6186 7747
* 51 7638
+ 6186 7749
= 7750 1
+ 51 7747
+ 51 7749
= 7753 216
= 7749 1
* 51 7633
+ 55 7756
* 51 7637
+ 4504 7758
= 7759 1
+ 1 7756
+ 5 7758
= 7762 8
= 7758 1
* 51 7428
+ 55 7765
* 51 339
+ 4504 7767
= 7768 1
+ 1 7765
+ 5 7767
= 7771 8
spec 56 7428 784
refl 7770
law 7774
subst 7772 7765 7428 7773 7775
+ 1 7767
= 7768 7777
refl 7766
law 7779
subst 7778 55 1 4601 7780
subst 7769 7770 7633 7776 7781
spec 5501 1 5502
spec 5500 7428 7783
subst 7764 7766 7633 7782 7784
refl 7761
law 7786
subst 7763 7756 7633 7785 7787
+ 1 7758
= 7759 7789
refl 7757
law 7791
subst 7790 55 1 4601 7792
subst 7760 7761 7634 7788 7793
spec 5500 7633 7783
subst 7755 7757 7634 7794 7795
refl 7752
law 7797
subst 7754 7747 7634 7796 7798
+ 1 7749
= 7750 7800
refl 7748
law 7802
subst 7801 6186 51 6201 7803
subst 7751 7752 7635 7799 7804
spec 6208 7634 6209
subst 7746 7748 7635 7805 7806
refl 7697
law 7808
subst 7745 7695 7635 7807 7809
subst 7701 7702 7643 7743 7810
spec 4200 1 4201
spec 4199 7635 7812
subst 7641 7697 7643 7811 7813
subst 7641 7643 7444 7694 7814
* 216 7446
* 4196 7449
= 7817 4197
= 7449 1
* 216 216
* 4196 4196
= 7821 1
+ 216 7633
spec 6060 7633 6654
* 1 216
+ 6206 7825
* 51 4196
* 5 4196
+ 7827 7828
= 7829 1
+ 216 7825
+ 4196 7828
= 7832 6059
= 7828 1
+ 52 7428
+ 4028 339
+ 1 339
= 7836 7837
refl 7835
law 7839
subst 7838 52 1 4090 7840
spec 4097 1 4098
subst 7834 7835 7633 7841 7842
refl 7831
law 7844
subst 7833 7825 7633 7843 7845
+ 1 7828
= 7829 7847
= 7827 1
+ 6186 4504
= 7850 1
+ 51 55
+ 51 4504
= 7853 216
refl 7852
law 7855
subst 7854 55 1 4601 7856
+ 1 4504
= 7850 7858
refl 6207
law 7860
subst 7859 6186 51 6201 7861
subst 7851 7852 216 7857 7862
spec 6208 1 6209
subst 7849 6207 216 7863 7864
refl 7826
law 7866
subst 7848 6206 216 7865 7867
subst 7830 7831 7823 7846 7868
spec 4199 216 7812
subst 7822 7826 7823 7869 7870
subst 7822 7823 7635 7824 7871
* 216 193
* 4196 6
= 7874 4197
refl 7873
law 7876
subst 7875 193 216 6677 7877
* 1 6
= 7449 7879
refl 7446
law 7881
subst 7880 193 216 6677 7882
subst 7819 7873 7820 7878 7883
subst 7819 7820 7635 7872 7884
refl 7816
law 7886
subst 7818 7446 7635 7885 7887
* 1 7449
= 7450 7889
refl 7447
law 7891
subst 7890 193 216 6677 7892
subst 7632 7816 7636 7888 7893
subst 7632 7636 7444 7815 7894
refl 7448
law 7896
subst 7631 7447 7444 7895 7897
subst 7453 7613 7454 7630 7898
subst 7453 7454 7445 7612 7899
subst 7452 7448 7445 7900 7897
+ 51 216
+ 51 7633
* 7902 7903
+ 51 4196
+ 51 7637
* 7905 7906
= 7907 1
+ 1 7642
+ 51 7909
+ 7903 7910
+ 5 7644
+ 51 7912
+ 7906 7913
= 7914 1
+ 7633 7910
+ 51 7916
+ 7637 7913
+ 51 7918
= 7919 216
= 7918 1
+ 7428 7910
+ 1 7922
+ 339 7913
+ 5 7924
= 7925 8
= 7924 1
+ 7428 7909
+ 51 7928
+ 339 7912
+ 51 7930
= 7931 216
= 7930 1
spec 7666 7642 7667
subst 7933 7660 7442 7671 7934
refl 7929
law 7936
subst 7932 7928 7442 7935 7937
spec 7502 7909 7509
subst 7927 7929 7470 7938 7939
refl 7923
law 7941
subst 7926 7922 7470 7940 7942
spec 7673 7910 7674
subst 7921 7923 7471 7943 7944
subst 7921 7471 7444 7472 7945
refl 7917
law 7947
subst 7920 7916 7444 7946 7948
+ 7906 1
+ 51 7672
= 7950 7951
spec 6061 7633 6062
spec 7952 7910 7953
subst 7915 7917 7445 7949 7954
* 51 7903
* 216 7903
+ 7956 7957
* 51 7906
* 4196 7906
+ 7959 7960
= 7961 1
+ 7903 7957
+ 7906 7960
= 7964 7950
= 7960 1
+ 1 7438
+ 7903 7967
+ 5 7455
+ 7906 7969
= 7970 1
+ 7633 7967
+ 51 7972
+ 7637 7969
+ 51 7974
= 7975 216
= 7974 1
+ 7428 7967
+ 1 7978
+ 339 7969
+ 5 7980
= 7981 8
spec 7666 7438 7667
refl 7979
law 7984
subst 7982 7978 7642 7983 7985
spec 7673 7967 7674
subst 7977 7979 7909 7986 7987
refl 7973
law 7989
subst 7976 7972 7909 7988 7990
spec 7952 7967 7953
subst 7971 7973 7910 7991 7992
* 1 7903
+ 7956 7994
* 5 7906
+ 7959 7996
= 7997 1
+ 7903 7994
+ 7906 7996
= 8000 7950
= 7996 1
+ 52 7715
+ 4028 7717
= 8004 1
+ 1 7715
+ 5 7717
= 8007 8
refl 8006
law 8009
subst 8008 7715 7438 7724 8010
+ 1 7717
= 8004 8012
refl 8003
law 8014
subst 8013 52 1 4090 8015
subst 8005 8006 7967 8011 8016
spec 4097 7633 4098
subst 8002 8003 7967 8017 8018
refl 7999
law 8020
subst 8001 7994 7967 8019 8021
+ 1 7996
= 7997 8023
= 7959 1
+ 6186 7756
+ 6186 7758
= 8027 1
+ 51 7756
+ 51 7758
= 8030 216
refl 8029
law 8032
subst 8031 7756 7633 7785 8033
= 8027 7789
refl 8026
law 8036
subst 8035 6186 51 6201 8037
subst 8028 8029 7903 8034 8038
spec 6208 7633 6209
subst 8025 8026 7903 8039 8040
refl 7995
law 8042
subst 8024 7956 7903 8041 8043
subst 7998 7999 7968 8022 8044
spec 4199 7903 7812
subst 7966 7995 7968 8045 8046
subst 7966 7968 7910 7993 8047
refl 7963
law 8049
subst 7965 7957 7910 8048 8050
+ 1 7960
= 7961 8052
refl 7958
law 8054
subst 8053 7956 7903 8041 8055
subst 7962 7963 7911 8051 8056
* 7905 1
+ 55 4197
= 8058 8059
spec 4200 216 4201
spec 8060 7903 8061
subst 7908 7958 7911 8057 8062
subst 7908 7911 7445 7955 8063
* 193 1
s 8065
* 7902 8066
* 7905 7435
= 8068 8058
= 7435 1
+ 7633 51
+ 7637 51
= 8072 1
+ 51 7428
+ 1 8074
spec 5533 7428 5535
+ 7428 51
+ 1 8077
+ 339 51
+ 5 8079
= 8080 8
= 7500 7837
spec 15 7428 784
spec 8082 51 8083
refl 8078
law 8085
subst 8081 8077 8074 8084 8086
spec 7673 51 7674
subst 8073 8078 8075 8087 8088
subst 8073 8075 7903 8076 8089
s 7633
= 1 8072
+ 7633 0
s 8093
+ 7637 0
s 8095
= 8096 193
add0 7633
law 8098
refl 8094
law 8100
subst 8097 8093 7633 8099 8101
addS 7633 0
law 8103
subst 8073 8094 8091 8102 8104
refl 8071
law 8106
subst 8092 8071 8091 8105 8107
= 7435 193
= 7434 1
* 216 1
* 4196 5
= 8112 1
+ 55 7428
+ 4504 339
= 8115 7837
refl 8114
law 8117
subst 8116 55 1 4601 8118
spec 4199 1 7812
subst 8113 8114 7633 8119 8120
= 7434 64
refl 8065
law 8123
subst 8122 193 216 6677 8124
subst 8110 8111 7633 8121 8125
refl 8066
law 8127
subst 8109 8065 7633 8126 8128
subst 8070 8091 8071 8108 8129
subst 8070 8071 7903 8090 8130
refl 8067
law 8132
subst 8069 8066 7903 8131 8133
* 1 7435
= 7436 8135
s 193
= 7433 1
+ 216 51
+ 4196 51
= 8140 1
+ 51 6658
+ 51 6626
= 8143 216
refl 8142
law 8145
subst 8144 6658 216 6660 8146
spec 6060 51 6654
subst 8141 8142 7902 8147 8148
s 216
= 1 8140
+ 216 0
s 8152
+ 4196 0
s 8154
= 8155 193
add0 216
law 8157
refl 8153
law 8159
subst 8156 8152 216 8158 8160
addS 216 0
law 8162
subst 8141 8153 8150 8161 8163
refl 8139
law 8165
subst 8151 8139 8150 8164 8166
= 7433 193
refl 8137
law 8169
subst 8168 193 216 6677 8170
subst 8138 8150 8139 8167 8171
subst 8138 8139 7902 8149 8172
* 8137 8066
refl 8174
law 8175
subst 8136 8137 7902 8173 8176
subst 7437 8067 7904 8134 8177
subst 7437 7904 7445 8064 8178
subst 7437 7445 7448 7901 8179
subst 7431 193 5 7432 8180
mp 7424 7425 8181
intro 8182
mp 7421 784 8183
intro 8184
gen 8185
mp 196 7414 8186
intro 8187
dne 8188
intro 8189
gen 8190
mp 347 7412 8191
intro 8192
spec 198 1 784
= 0 1
imp 8195 89
imp 229 8196
spec 189 0 784
spec 8197 1 8198
mp 229 8199 784
subst 941 1 0 784 2903
mp 8195 8200 8201
intro 8202
mp 192 8194 8203
intro 8204
gen 8205
mp 338 8193 8206
intro 8207
imp 316 89
all 8209
= 2564 17
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 616 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
* 193 5
spec 300 8221 784
spec 8220 17 8222
imp 624 89
all 8224
imp 8225 89
spec 8224 1 784
imp 2571 624
* 381 1
+ 8229 5
= 8230 512
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 1397 8235
imp 8236 89
imp 8237 1822
all 8238
= 309 519
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 307 8244
imp 8245 89
= 519 318
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 307 8251
imp 8252 89
imp 8246 8253
all 8254
all 8255
spec 329 112 784
spec 8256 17 8257
spec 8239 5 8258
spec 8228 1 8259
mp 316 8260 784
mp 325 8227 8261
intro 8262
mp 8226 784 8263
intro 8264
gen 8265
mp 8210 8223 8266
intro 8267
dne 8268
gen 8269
gen 8270
gen 8271
mp 336 8208 8272
intro 8273
mp 315 784 2710
intro 8275
dne 8276
mp 307 784 8277
mp 313 784 784
intro 8279
intro 8280
mp 315 784 8281
intro 8282
dne 8283
spec 464 1 784
= 364 1
= 1 2723
subst 8287 309 127 784 2734
subst 8286 309 318 2735 8288
mp 319 8285 8289
intro 8290
mp 466 784 8291
intro 8292
gen 8293
mp 312 8284 8294
intro 8295
dne 8296
mp 322 8278 8297
intro 8298
intro 8299
gen 8300
gen 8301
gen 8302
gen 8303
mp 330 8274 8304
intro 8305
= 289 168
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 287 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 299 8316
all 8317
+ 7415 5
= 8319 0
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 804 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
ind 299
+ 58 0
= 8331 0
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 220 8336
imp 8337 89
spec 8327 0 784
mp 220 784 6591
* 193 0
+ 8341 0
= 8342 0
spec 8333 0 784
* 6 0
+ 8345 0
= 8346 1
mul0 193
law 8348
add0 8341
law 8350
subst 8347 8341 0 8349 8351
mp 8343 8344 8352
intro 8353
mp 8335 8340 8354
intro 8355
mp 8338 8339 8356
intro 8357
mp 8329 8330 8358
+ 571 5
= 8360 283
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 5676 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
mp 293 784 784
intro 8371
intro 8372
mp 295 784 8373
intro 8374
dne 8375
+ 2775 5
= 8377 561
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 5767 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
= 6 283
imp 8388 89
s 168
+ 8390 1
= 8391 561
imp 8392 89
all 8393
imp 8394 89
+ 571 168
= 8396 283
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 8395 8401
imp 8402 89
spec 8385 6 784
imp 6625 89
s 283
+ 8406 1
= 8407 5
imp 8408 89
all 8409
imp 8410 89
imp 8405 8411
imp 874 8412
spec 210 6 784
spec 8413 283 8414
mp 1794 8415 784
mp 8389 8416 784
mp 8395 784 8417
+ 288 6
= 8419 168
spec 8398 1 784
+ 568 168
= 8422 1
s 289
s 2757
= 8425 193
refl 8424
law 8427
subst 8426 289 17 784 8428
addS 288 5
law 8430
subst 8423 8424 168 8429 8431
mp 8420 8421 8432
intro 8433
mp 8400 8418 8434
intro 8435
mp 8403 8404 8436
intro 8437
mp 8387 784 8438
intro 8439
+ 571 0
= 8441 283
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 3531 8446
imp 8447 89
spec 8385 0 784
spec 220 112 784
mp 3531 784 8450
* 283 193
+ 8452 0
= 8453 168
spec 8443 193 784
+ 3209 0
= 8456 1
+ 288 283
= 3049 1
+ 64 1
+ 64 168
= 8460 8461
= 1 561
= 1 168
refl 6
law 8465
subst 8464 6 283 784 8466
refl 283
law 8468
subst 8463 283 6 8467 8469
+ 58 6
refl 8471
law 8472
subst 8462 6 283 8470 8473
subst 8459 8419 168 8432 8474
mulS 283 1
law 8476
add0 8452
law 8478
subst 8457 8452 8458 8477 8479
subst 8457 8458 168 8475 8480
mp 8454 8455 8481
intro 8482
mp 8445 8451 8483
intro 8484
mp 8448 8449 8485
intro 8486
mp 8387 784 8487
intro 8488
mp 8389 8440 8489
intro 8490
dne 8491
mp 8387 784 8492
intro 8493
gen 8494
mp 292 8376 8495
intro 8496
dne 8497
intro 8498
mp 295 784 2938
intro 8500
dne 8501
mp 287 8499 8502
mp 8370 784 8503
intro 8504
gen 8505
mp 298 784 8506
intro 8507
dne 8508
intro 8509
gen 8510
mp 8318 8359 8511
gen 8512
mp 301 8306 8513
intro 8514
= 8 283
imp 8516 89
all 8517
imp 8518 89
imp 8519 268
imp 229 8520
all 8521
imp 8522 272
imp 8523 89
imp 8524 89
imp 229 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 280 8530
all 8531
= 8 0
imp 8533 89
all 8534
imp 8535 89
imp 8536 268
imp 229 8537
all 8538
imp 8539 200
imp 8540 89
imp 8541 89
imp 229 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
ind 280
= 59 168
imp 8549 89
all 8550
imp 8551 89
imp 8536 8552
imp 229 8553
all 8554
imp 102 89
imp 8555 8556
imp 8557 89
imp 8558 89
imp 220 8559
imp 8560 89
spec 8545 193 784
= 216 0
imp 8563 89
all 8564
imp 8565 89
spec 181 0 784
imp 108 229
imp 225 8568
all 8569
spec 125 51 784
spec 8570 1 8571
spec 8569 0 8572
mp 229 8573 784
mp 8536 8574 784
mp 8566 8567 8575
intro 8576
dne 8577
intro 8578
intro 8579
gen 8580
mp 8555 784 8581
mp 102 8582 2546
intro 8583
mp 8558 8340 8584
intro 8585
mp 8561 8562 8586
intro 8587
mp 8547 8548 8588
= 8 561
imp 8590 89
all 8591
imp 8592 89
imp 8593 268
imp 229 8594
all 8595
imp 635 89
imp 8596 8597
imp 8598 89
imp 8599 89
imp 229 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
* 5 168
= 216 8606
imp 8607 89
all 8608
imp 8609 89
* 17 283
= 59 8611
imp 8612 89
all 8613
imp 8614 89
imp 8519 8615
imp 229 8616
all 8617
= 113 8606
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8618 8623
imp 8624 89
imp 8625 89
imp 8610 8626
imp 8627 89
spec 8603 7879 784
= 216 168
imp 8630 89
all 8631
imp 8632 89
spec 236 1 784
spec 235 6 8634
mp 229 8635 784
spec 220 5 784
mp 8633 8636 8637
mp 8610 784 8638
imp 8464 89
= 70 112
imp 8641 89
all 8642
imp 8643 89
= 70 148
imp 8645 89
all 8646
imp 8647 89
imp 8644 8648
spec 249 1 784
spec 248 5 8650
spec 8649 168 8651
imp 363 416
imp 229 8653
spec 8654 1 784
mp 229 8655 784
spec 251 17 950
spec 209 168 948
mp 8519 8658 784
mp 8640 8659 784
mp 287 8657 8660
mp 264 8656 8661
mp 268 8652 8662
mp 8615 784 8663
intro 8664
= 64 8606
spec 8613 5 784
= 6014 8611
subst 941 1 168 784 2903
* 1 283
= 288 8670
spec 66 168 784
spec 8671 5 8672
subst 8668 168 1 8669 8673
mp 8666 8667 8674
intro 8675
mp 8615 784 8676
intro 8677
mp 8640 8665 8678
intro 8679
dne 8680
intro 8681
intro 8682
gen 8683
mp 8618 784 8684
= 8 8606
imp 8686 89
all 8687
imp 8688 89
spec 1544 1 1545
spec 3470 7879 8690
mp 121 8691 784
spec 259 1 784
spec 258 6 8693
mp 8633 8694 8637
mp 8689 8692 8695
mp 8622 8685 8696
intro 8697
mp 8625 8639 8698
intro 8699
mp 8628 8629 8700
intro 8701
intro 8702
mp 121 784 784
intro 8704
intro 8705
mp 273 784 8706
intro 8707
dne 8708
mp 121 8703 8709
intro 8710
mp 271 784 784
intro 8712
intro 8713
mp 273 784 8714
intro 8715
dne 8716
mp 271 8711 8717
intro 8718
mp 274 784 784
intro 8720
intro 8721
mp 276 784 8722
intro 8723
dne 8724
mp 274 8719 8725
intro 8726
mp 276 784 1751
intro 8728
dne 8729
mp 229 8727 8730
intro 8731
mp 277 8732 784
mp 8605 784 8733
intro 8734
gen 8735
mp 279 784 8736
intro 8737
dne 8738
intro 8739
gen 8740
mp 8532 8589 8741
gen 8742
mp 282 8515 8743
intro 8744
+ 4031 1
= 8746 69
imp 8747 89
all 8748
imp 8749 89
= 25 4031
imp 8751 89
all 8752
imp 8753 89
= 113 4885
imp 8755 89
all 8756
imp 8757 89
+ 4885 1
= 8759 5
imp 8760 89
all 8761
imp 8762 89
imp 8763 121
imp 8758 8764
spec 3471 4028 3472
spec 8765 59 8766
= 5 4028
spec 3316 4028 3317
= 1 4031
refl 4028
law 8771
subst 8770 4028 5 4054 8772
mp 8768 8769 8773
mp 8754 8767 8774
= 8759 148
imp 8776 89
all 8777
imp 8778 89
imp 229 8779
imp 5698 8780
= 147 4896
imp 8782 89
all 8783
imp 8784 89
imp 108 8785
imp 3523 8786
all 8787
= 1225 112
imp 8789 89
all 8790
imp 8791 89
* 364 17
+ 8793 1
= 8794 148
imp 8795 89
all 8796
imp 8797 89
imp 108 8798
imp 8792 8799
all 8800
all 8801
spec 157 5 784
spec 8802 5 8803
spec 8788 51 8804
spec 8781 1 8805
mp 1786 8806 1788
mp 229 8807 784
mp 8750 8775 8808
intro 8809
gen 8810
gen 8811
mp 260 8745 8812
intro 8813
+ 6628 1
= 8815 6626
imp 8816 89
all 8817
imp 8818 89
= 4763 18
imp 8820 89
all 8821
imp 8822 89
imp 8823 3468
all 8824
spec 166 5 784
spec 8825 1 8826
spec 164 51 8827
= 169 6626
imp 8829 89
all 8830
imp 8831 89
= 8815 168
imp 8833 89
all 8834
imp 8835 89
+ 5048 1
= 8837 283
imp 8838 89
all 8839
imp 8840 89
= 8837 5
imp 8842 89
all 8843
imp 8844 89
imp 874 8845
imp 8841 8846
+ 4209 1
= 8848 17
imp 8849 89
all 8850
imp 8851 89
= 8848 5
imp 8853 89
all 8854
imp 8855 89
imp 108 8856
imp 8852 8857
all 8858
spec 125 6626 784
spec 8859 6 8860
spec 8847 6658 8861
= 6626 6
imp 6630 8845
spec 110 6626 784
spec 8864 6 8865
subst 8464 6 4196 6647 8466
subst 6630 4196 6 8867 6627
mp 8863 8866 8868
mp 8836 8862 8869
= 7 6626
imp 8871 89
all 8872
imp 8873 89
= 665 168
imp 8875 89
all 8876
imp 8877 89
imp 186 874
imp 8878 8879
spec 1856 193 1857
spec 8880 6658 8881
mp 173 8882 784
= 193 6658
imp 6657 186
spec 110 193 784
spec 8885 6658 8886
subst 6661 6658 216 6660 6675
subst 6657 216 6658 8888 6677
mp 8884 8887 8889
mp 8874 8883 8890
mp 8832 8870 8891
mp 8819 8828 8892
intro 8893
gen 8894
gen 8895
mp 253 8814 8896
intro 8897
= 4542 348
imp 8899 89
all 8900
imp 8901 89
* 112 64
= 8903 69
spec 8900 64 784
* 127 4695
= 8906 1
* 238 5
* 4896 17
= 8909 6014
refl 8908
law 8911
subst 8910 238 17 784 8912
= 1 8909
spec 5405 1 5406
spec 4931 5 8915
subst 8914 8908 8903 8916 8912
subst 8907 8908 69 8913 8917
mp 8904 8905 8918
intro 8919
mp 8902 784 8920
intro 8921
gen 8922
mp 241 784 8923
intro 8924
dne 8925
intro 8926
gen 8927
gen 8928
gen 8929
mp 250 8898 8930
intro 8931
+ 6186 1
= 8933 69
imp 8934 89
all 8935
imp 8936 89
= 216 6186
imp 8938 89
all 8939
imp 8940 89
= 8933 5
imp 8942 89
all 8943
imp 8944 89
imp 8945 229
imp 8941 8946
spec 8570 6186 8571
spec 8947 59 8948
= 51 6186
= 51 1
imp 8951 229
spec 110 51 784
spec 8952 6186 8953
= 1 6186
refl 6186
law 8956
subst 8955 6186 51 6201 8957
mp 8950 8954 8958
mp 8941 8949 8959
= 8933 148
imp 8961 89
all 8962
imp 8963 89
imp 229 8964
imp 493 8965
= 3543 4896
imp 8967 89
all 8968
imp 8969 89
imp 108 8970
imp 359 8971
all 8972
spec 3558 5 3559
spec 8973 51 8974
spec 8966 1 8975
mp 225 8976 784
mp 229 8977 784
mp 8937 8960 8978
intro 8979
intro 8980
gen 8981
gen 8982
mp 237 8932 8983
intro 8984
imp 97 220
spec 175 0 784
spec 8986 1 8987
mp 97 8988 882
gen 8989
mp 221 8985 8990
intro 8991
spec 1856 1 1857
spec 876 5 8993
spec 2273 1 2274
mp 108 8995 784
mp 187 8996 784
mp 186 8994 8997
mp 204 8998 784
mp 1838 1839 8999
intro 9000
dne 9001
intro 9002
intro 9003
gen 9004
gen 9005
mp 215 8992 9006
intro 9007
mp 192 8194 784
= 562 112
imp 9010 89
all 9011
imp 9012 89
spec 9011 1 784
+ 561 5
= 9015 1
= 1 133
refl 135
law 9018
subst 9017 135 17 784 9019
subst 3845 17 135 9020 3852
= 9015 128
+ 51 1551
+ 112 193
+ 127 6
= 1 9025
= 9025 1
+ 112 216
+ 127 4196
= 9029 1
+ 51 113
+ 51 1332
= 9032 216
spec 4434 1 4435
refl 9031
law 9035
subst 9033 113 1551 9034 9036
+ 127 216
+ 51 128
= 9038 9039
spec 4446 51 4447
spec 9040 1 9041
subst 9030 9031 9023 9037 9042
= 9025 128
refl 9024
law 9045
subst 9044 193 216 6677 9046
subst 9027 9028 9023 9043 9047
subst 9026 9024 9023 9048 9046
+ 4840 1
+ 4177 5
= 9051 1
+ 4177 1
= 9053 9039
spec 6061 112 6062
spec 9054 1 9055
subst 9052 9031 9023 9037 9056
= 9015 13
refl 665
law 9059
subst 9058 283 4840 5066 9060
subst 9016 9050 9023 9057 9061
subst 9016 9023 9024 9049 9062
subst 9022 193 5 7432 9063
subst 9016 135 17 9021 9064
mp 867 9014 9065
intro 9066
mp 9013 784 9067
intro 9068
gen 9069
mp 196 9009 9070
intro 9071
dne 9072
mp 870 784 9073
intro 9074
= 112 1
= 112 113
= 1 5052
refl 6633
law 9079
subst 9078 6633 17 7049 9080
subst 9077 0 1 8201 9081
subst 9076 25 5 784 9082
mp 37 784 9083
intro 9084
dne 9085
mp 870 784 9086
intro 9087
mp 192 9075 9088
intro 9089
dne 9090
mp 870 784 9091
intro 9092
gen 9093
mp 107 784 9094
intro 9095
dne 9096
intro 9097
intro 9098
gen 9099
gen 9100
mp 211 9008 9101
intro 9102
= 8 168
imp 9104 89
all 9105
imp 9106 89
imp 717 9107
all 9108
imp 206 9109
all 9110
imp 97 89
imp 9112 8536
all 9113
ind 206
mp 97 784 882
intro 9116
dne 9117
intro 9118
gen 9119
mp 9114 9115 9120
= 25 283
imp 9122 89
all 9123
imp 9124 89
spec 175 1 784
spec 174 17 9126
imp 8597 363
spec 9128 1 784
= 562 6
imp 9130 89
all 9131
imp 9132 89
imp 635 9133
spec 175 17 784
spec 9134 1 9135
mp 121 9136 784
subst 1853 193 5 7432 9137
mp 870 784 9138
intro 9139
mp 272 9129 9140
mp 264 9127 9141
subst 8593 193 5 7432 9142
mp 9125 784 9143
intro 9144
gen 9145
mp 196 9009 9146
intro 9147
dne 9148
mp 9107 784 9149
intro 9150
spec 97 6 784
subst 8519 0 1 8201 9152
mp 9107 784 9153
intro 9154
mp 192 9151 9155
intro 9156
dne 9157
intro 9158
gen 9159
intro 9160
gen 9161
mp 9111 9121 9162
mp 207 9103 9163
intro 9164
= 193 0
imp 9166 89
= 6 193
imp 9168 89
all 9169
imp 9170 89
imp 9167 9171
imp 198 9172
all 9173
= 0 0
imp 9175 89
= 0 193
imp 9177 89
all 9178
imp 9179 89
imp 9176 9180
ind 198
refl 0
law 9183
mp 9175 784 9184
intro 9185
dne 9186
intro 9187
mp 9181 9182 9188
= 193 193
spec 9169 1 784
refl 193
law 9192
mp 9190 9191 9193
intro 9194
intro 9195
intro 9196
gen 9197
mp 9174 9189 9198
mp 199 9165 9199
intro 9200
mp 186 8994 784
spec 110 1 784
spec 109 5 9203
subst 2304 5 1 784 2306
mp 941 9204 9205
mp 204 9202 9206
mp 1838 1839 9207
intro 9208
intro 9209
gen 9210
gen 9211
mp 190 9201 9212
intro 9213
nz 1
law 9215
+ 5 193
= 9217 6631
+ 1 6
= 9219 6663
= 6 0
imp 9220 9221
+ 1 168
= 9223 13
= 168 5
imp 9224 9225
all 9226
spec 46 193 784
spec 9227 0 9228
spec 9222 5 9229
+ 17 6
= 9231 1
= 1 6633
refl 6631
law 9234
subst 9233 6631 5 6637 9235
subst 6609 5 6631 9236 784
+ 17 4196
= 9238 1
+ 17 216
= 9240 6619
spec 4287 51 4288
spec 9241 1 9242
subst 9239 5532 6606 6617 9243
= 9231 25
refl 9217
law 9246
subst 9245 193 216 6677 9247
subst 9232 5531 6606 9244 9248
subst 9232 6606 7 6652 9249
subst 9232 7 6631 9237 9250
mp 9218 9230 9251
mp 9166 9216 9252
mp 89 784 9253
intro 9254
gen 9255
mp 179 784 9256
intro 9257
dne 9258
intro 9259
gen 9260
mp 182 9214 9261
intro 9262
spec 8876 1 784
+ 283 5
= 9265 193
= 1 135
refl 25
law 9268
subst 9267 25 5 784 9269
subst 2304 5 25 9270 2306
= 9265 1
+ 51 42
s 25
s 135
= 1 9275
= 9275 1
+ 42 51
+ 5 112
+ 9279 51
= 9280 1
+ 1 6610
spec 5533 17 5535
+ 1 6628
+ 5 5048
= 9285 8
refl 9284
law 9287
subst 9286 6628 6610 7044 9288
+ 9279 1
= 9290 4285
spec 22 17 3977
spec 9291 51 9292
subst 9281 9284 9282 9289 9293
subst 9281 9282 9273 9283 9294
s 42
= 1 9280
+ 42 0
s 9298
+ 9279 0
s 9300
= 9301 193
add0 42
law 9303
refl 9299
law 9305
subst 9302 9298 42 9304 9306
addS 42 0
law 9308
subst 9281 9299 9296 9307 9309
refl 9278
law 9311
subst 9297 9278 9296 9310 9312
= 9275 193
spec 1552 1 1553
refl 9274
law 9316
subst 9314 25 42 9315 9317
subst 9277 9296 9278 9313 9318
subst 9277 9278 9273 9295 9319
subst 9276 9274 9273 9320 9317
+ 4840 5
= 9322 1
+ 51 135
= 9324 216
refl 6619
law 9326
subst 9325 25 42 9315 9327
= 9050 9031
spec 6061 17 6062
spec 9329 1 9330
subst 9323 6619 9273 9328 9331
= 9265 13
refl 169
law 9334
subst 9333 168 6610 7059 9335
subst 9272 6618 9273 9332 9336
subst 9272 9273 9274 9321 9337
subst 9266 25 5 9271 9338
mp 170 9264 9339
intro 9340
mp 8878 784 9341
intro 9342
gen 9343
mp 107 784 9344
intro 9345
dne 9346
intro 9347
gen 9348
gen 9349
mp 176 9263 9350
intro 9351
spec 130 1 784
+ 113 5
= 9354 18
= 4763 113
= 1332 112
imp 9356 9357
= 1141 8
= 1140 5
imp 9359 9360
all 9361
spec 40 113 784
spec 9362 17 9363
spec 9358 5 9364
+ 1332 17
= 9366 1
+ 1 9279
+ 133 5
= 1 9369
= 9369 1
+ 17 127
+ 9372 5
= 9373 1
+ 5 1551
spec 32 112 4303
+ 17 1332
= 9377 25
refl 4285
law 9379
subst 9378 113 1551 9034 9380
+ 9372 1
+ 17 128
= 9382 9383
spec 3934 112 3935
spec 9384 1 9385
subst 9374 4285 9375 9381 9386
subst 9374 9375 9368 9376 9387
= 9369 13
spec 4434 5 4435
refl 159
law 9391
subst 9389 135 9279 9390 9392
subst 9371 9290 9368 9388 9393
subst 9370 159 9368 9394 9392
+ 1551 5
+ 5 127
+ 9397 17
= 9398 1
+ 1 135
+ 5 133
= 9401 8
refl 9400
law 9403
subst 9402 135 9279 9390 9404
+ 9397 1
= 9406 4455
spec 22 112 3977
spec 9407 5 9408
subst 9399 9400 9368 9405 9409
= 9366 42
refl 9354
law 9412
subst 9411 113 1551 9034 9413
subst 9367 9396 9368 9410 9414
subst 9367 9368 159 9395 9415
subst 9367 159 18 784 9416
mp 9355 9365 9417
mp 114 9353 9418
intro 9419
mp 132 784 9420
intro 9421
gen 9422
mp 162 784 9423
intro 9424
dne 9425
intro 9426
gen 9427
gen 9428
gen 9429
mp 167 9352 9430
intro 9431
* 364 112
+ 9433 1
= 9434 146
imp 9435 89
all 9436
imp 9437 89
* 512 127
+ 9439 1
= 9440 9433
imp 9441 89
all 9442
imp 9443 89
+ 4671 4542
+ 9433 9445
= 9446 146
spec 9442 9445 784
+ 4696 64
+ 9439 9449
= 9450 5189
= 1 3814
refl 475
law 9453
subst 9452 475 127 784 9454
subst 2725 127 475 9455 2727
* 3814 5
+ 4696 9457
+ 9439 9458
* 3814 1
= 9459 9460
= 1 1332
refl 113
law 9463
subst 9462 113 17 784 9464
subst 3845 17 113 9465 3852
= 9459 1
+ 4671 4811
+ 3858 9468
+ 64 9469
* 475 113
* 3814 1332
= 1 9472
= 9472 1
+ 5 364
* 9475 1551
+ 17 512
* 9477 9397
= 9478 1
+ 64 4671
+ 3858 4811
+ 9480 9481
+ 4695 4696
* 127 512
+ 3877 9484
+ 9483 9485
= 9486 1
+ 4671 9481
+ 64 9488
+ 4696 9485
+ 4695 9490
= 9491 4714
+ 4696 3904
+ 3877 6046
= 9493 9494
spec 7103 3858 7104
spec 9495 4811 9496
refl 9489
law 9498
subst 9492 9488 9469 9497 9499
+ 9483 1
+ 4695 6046
= 9501 9502
spec 4831 4671 4832
spec 9503 9481 9504
subst 9487 9489 9470 9500 9505
* 5 1551
* 364 1551
+ 9507 9508
* 17 9397
* 512 9397
+ 9510 9511
= 9512 1
+ 9480 9508
+ 9483 9511
= 9515 9501
= 9511 1
+ 4193 9433
+ 4515 9439
= 9519 1
+ 3858 9433
+ 3877 9439
= 9522 3904
spec 4522 112 4523
refl 9521
law 9525
subst 9523 9433 4811 9524 9526
+ 1 9439
= 9519 9528
refl 9518
law 9530
subst 9529 4193 3858 4524 9531
subst 9520 9521 9481 9527 9532
* 512 8
+ 4515 4521
= 9534 9535
* 519 8
* 519 5
+ 9538 7247
= 9537 9539
all 9540
spec 74 364 784
spec 9541 1 9542
spec 9536 112 9543
subst 9517 9518 9481 9533 9544
refl 9514
law 9546
subst 9516 9508 9481 9545 9547
+ 1 9511
= 9512 9549
= 9510 1
+ 59 4671
+ 69 4696
= 9553 6923
refl 9552
law 9555
subst 9554 59 64 6106 9556
spec 4045 1 4046
spec 72 112 9558
subst 9551 9552 9480 9557 9559
refl 9509
law 9561
subst 9550 9507 9480 9560 9562
subst 9513 9514 9482 9548 9563
* 9477 1
+ 70 4521
= 9565 9566
* 135 1
+ 238 59
= 9568 9569
all 9570
spec 80 5 784
spec 9571 364 9572
spec 9567 1551 9573
subst 9479 9509 9482 9564 9574
subst 9479 9482 9470 9506 9575
* 9475 113
* 9477 1332
= 9578 9565
refl 9577
law 9580
subst 9579 113 1551 9034 9581
* 1 1332
= 9472 9583
spec 4139 5 4140
refl 9471
law 9586
subst 9584 475 9475 9585 9587
subst 9474 9577 9476 9582 9588
subst 9474 9476 9470 9576 9589
subst 9473 9471 9470 9590 9587
+ 3858 4671
+ 64 9592
+ 4811 9593
+ 3877 4696
+ 4695 9595
+ 9484 9596
= 9597 1
+ 4811 9592
+ 64 9599
+ 9484 9595
+ 4695 9601
= 9602 4714
= 9601 1
+ 4811 4671
+ 3858 9605
+ 9484 4696
+ 3877 9607
= 9608 3904
+ 9484 1
+ 1 9484
= 9610 9611
spec 15 4811 784
spec 9612 4671 9613
refl 9606
law 9615
subst 9609 9605 9468 9614 9616
+ 9484 3904
+ 3877 9610
= 9618 9619
* 364 519
+ 9621 8
+ 9621 1
+ 5 9623
= 9622 9624
all 9625
spec 34 4811 784
spec 9626 3858 9627
spec 9620 4671 9628
subst 9604 9606 9469 9617 9629
refl 9600
law 9631
subst 9603 9599 9469 9630 9632
+ 9484 4714
+ 4695 9610
= 9634 9635
spec 9626 64 9627
spec 9636 9592 9637
subst 9598 9600 9470 9633 9638
* 475 1
+ 4671 9640
+ 4811 9641
+ 9484 9458
= 9643 9610
= 9458 1
+ 64 3858
+ 4671 9646
+ 4695 3877
+ 4696 9648
= 9649 1
+ 4671 3858
+ 64 9651
+ 4696 3877
+ 4695 9653
= 9654 4714
spec 6924 3858 6925
refl 9652
law 9657
subst 9655 9651 9592 9656 9658
+ 4696 4714
= 9660 9502
spec 7103 64 7104
spec 9661 3858 9662
subst 9650 9652 9593 9659 9663
= 9458 6046
= 9457 1
* 9475 1
* 9477 5
= 9668 1
+ 59 4193
+ 69 4515
= 9671 1
+ 64 4193
+ 4695 4515
= 9674 4714
refl 9673
law 9676
subst 9675 4193 3858 4524 9677
= 9671 4528
refl 9670
law 9680
subst 9679 59 64 6106 9681
subst 9672 9673 9646 9678 9682
spec 9567 1 9573
subst 9669 9670 9646 9683 9684
= 9457 64
refl 9640
law 9687
subst 9686 475 9475 9585 9688
subst 9666 9667 9646 9685 9689
refl 9641
law 9691
subst 9665 9640 9646 9690 9692
subst 9645 9647 9593 9664 9693
refl 9642
law 9695
subst 9644 9641 9593 9694 9696
+ 1 9458
= 9459 9698
+ 9433 9641
refl 9700
law 9701
subst 9699 9433 4811 9524 9702
subst 9467 9642 9594 9697 9703
subst 9467 9594 9470 9639 9704
subst 9467 9470 9471 9591 9705
subst 9461 113 17 9466 9706
subst 9451 475 127 9456 9707
mp 9447 9448 9708
intro 9709
mp 9444 784 9710
intro 9711
gen 9712
mp 116 784 9713
intro 9714
dne 9715
mp 9438 784 9716
intro 9717
gen 9718
mp 131 784 9719
intro 9720
dne 9721
intro 9722
intro 9723
gen 9724
gen 9725
gen 9726
gen 9727
mp 158 9432 9728
intro 9729
+ 364 112
+ 9731 1
= 9732 133
imp 9733 89
all 9734
imp 9735 89
+ 512 127
+ 9737 1
= 9738 9731
imp 9739 89
all 9740
imp 9741 89
+ 9731 8
= 9743 133
spec 9740 8 784
+ 9737 18
= 9746 1551
+ 3814 1
= 9746 9748
= 9746 1
+ 112 364
+ 5 9751
+ 1 9752
+ 475 113
+ 3814 1332
= 1 9755
= 9755 1
+ 9475 1551
+ 9477 9397
= 9759 1
+ 1 9751
+ 5 9761
spec 32 9751 4303
+ 364 1551
+ 5 9764
+ 512 9397
+ 17 9766
= 9767 25
= 9766 1
+ 1 9731
+ 5 9737
= 9771 8
spec 4139 112 4140
refl 9770
law 9774
subst 9772 9731 9751 9773 9775
+ 512 8
+ 5 1237
= 9777 9778
+ 519 8
+ 5 1252
= 9780 9781
all 9782
spec 34 364 784
spec 9783 1 9784
spec 9779 112 9785
subst 9769 9770 9761 9776 9786
refl 9765
law 9788
subst 9768 9764 9761 9787 9789
+ 9477 1
+ 17 1237
= 9791 9792
spec 3934 364 3935
spec 9793 1551 9794
subst 9760 9765 9762 9790 9795
subst 9760 9762 9753 9763 9796
+ 9475 113
+ 9477 1332
= 9799 9791
refl 9798
law 9801
subst 9800 113 1551 9034 9802
+ 1 1332
= 9755 9804
refl 9754
law 9806
subst 9805 475 9475 9585 9807
subst 9757 9798 9758 9803 9808
subst 9757 9758 9753 9797 9809
subst 9756 9754 9753 9810 9807
+ 9751 13
+ 127 512
+ 9813 3986
= 9814 1
+ 1 9475
+ 112 9816
+ 5 9477
+ 127 9818
= 9819 1
+ 112 9475
+ 1 9821
+ 127 9477
+ 5 9823
= 9824 8
+ 127 25
= 9826 9383
spec 4446 5 4447
spec 9827 364 9828
refl 9822
law 9830
subst 9825 9821 9752 9829 9831
spec 4456 9475 4457
subst 9820 9822 9753 9832 9833
+ 364 13
+ 112 9835
+ 512 3986
+ 127 9837
= 9838 128
= 9837 1
+ 1 475
+ 5 3814
= 9842 8
refl 9841
law 9844
subst 9843 475 9475 9585 9845
spec 9779 5 9785
subst 9840 9841 9816 9846 9847
refl 9836
law 9849
subst 9839 9835 9816 9848 9850
+ 9813 1
+ 127 1237
= 9852 9853
+ 475 1
= 9855 4443
all 9856
spec 23 112 784
spec 9857 364 9858
spec 9854 13 9859
subst 9815 9836 9817 9851 9860
subst 9815 9817 9753 9834 9861
+ 9751 8
+ 9813 18
= 9864 9852
refl 9863
law 9866
subst 9865 8 13 4245 9867
+ 1 18
= 9746 9869
refl 9743
law 9871
subst 9870 9731 9751 9773 9872
subst 9750 9863 9812 9868 9873
subst 9750 9812 9753 9862 9874
subst 9750 9753 9754 9811 9875
subst 9749 113 17 9466 9876
subst 9747 475 127 9456 9877
mp 9744 9745 9878
intro 9879
mp 9742 784 9880
intro 9881
gen 9882
mp 116 784 9883
intro 9884
dne 9885
mp 9736 784 9886
intro 9887
gen 9888
mp 131 784 9889
intro 9890
dne 9891
intro 9892
intro 9893
gen 9894
gen 9895
gen 9896
gen 9897
mp 145 9730 9898
intro 9899
= 4454 17
spec 8790 8 784
+ 364 18
= 9903 1
= 9903 13
= 1 1140
subst 9906 1332 112 784 1339
refl 112
law 9908
subst 5845 112 1332 9907 9909
+ 1 9397
+ 1140 5
= 1 9912
= 9912 1
+ 1548 5
= 9915 1
+ 5 2759
spec 32 127 4303
+ 17 475
= 9919 25
spec 4210 1 4211
refl 4455
law 9922
subst 9920 128 2759 9921 9923
+ 1548 1
+ 17 1225
= 9925 9926
spec 3934 127 3935
spec 9927 1 9928
subst 9916 4455 9917 9924 9929
subst 9916 9917 9911 9918 9930
= 9912 13
spec 4210 5 4211
refl 4763
law 9934
subst 9932 1332 9397 9933 9935
subst 9914 9406 9911 9931 9936
subst 9913 4763 9911 9937 9935
+ 127 13
+ 364 3986
= 9940 1
+ 5 1140
= 9942 8
refl 9804
law 9944
subst 9943 1332 9397 9933 9945
all 9779
spec 34 127 784
spec 9947 1 9948
spec 4445 5 9949
subst 9941 9804 9911 9946 9950
= 9903 1225
refl 4454
law 9953
subst 9952 8 13 4245 9954
subst 9904 9939 9911 9951 9955
subst 9904 9911 4763 9938 9956
subst 9905 1332 112 9910 9957
subst 9904 113 17 9466 9958
mp 9901 9902 9959
intro 9960
mp 8792 784 9961
intro 9962
gen 9963
mp 116 784 9964
intro 9965
dne 9966
mp 3468 784 9967
intro 9968
gen 9969
mp 116 784 9970
intro 9971
dne 9972
intro 9973
intro 9974
gen 9975
gen 9976
gen 9977
mp 126 9900 9978
intro 9979
= 6631 1
spec 106 0 784
= 6633 1
subst 9983 5 1 784 6637
mp 9981 9982 9984
intro 9985
intro 9986
gen 9987
gen 9988
mp 111 9980 9989
intro 9990
= 6658 193
spec 100 51 784
= 1 6
subst 9994 193 216 6677 9193
subst 6662 216 193 9995 6660
mp 9992 9993 9996
intro 9997
gen 9998
mp 103 9991 9999
intro 10000
spec 95 1 784
spec 3 1 784
mp 3 10002 10003
intro 10004
gen 10005
mp 98 10001 10006
intro 10007
= 6663 1
spec 90 0 784
mp 10009 10010 6667
intro 10011
gen 10012
mp 93 10008 10013
intro 10014
* 69 193
* 5 193
* 17 10017
= 10016 10018
imp 84 10019
all 10020
* 59 0
* 1 0
* 5 10023
= 10022 10024
ind 84
* 69 0
= 10027 1
* 5 0
* 17 0
= 10030 70
= 1 10029
mul0 1
law 10033
refl 10023
law 10035
subst 10032 10023 0 10034 10036
refl 10029
law 10038
subst 10031 0 10023 10037 10039
= 1 10030
mul0 5
law 10042
subst 10041 10029 0 10043 10039
subst 8195 10029 10024 10040 10044
mul0 59
law 10046
subst 10028 0 10024 10045 10047
mp 10025 10026 10048
* 348 6
= 10050 1
+ 82 69
* 348 5
+ 10053 348
= 10054 1
+ 83 69
+ 7354 348
= 10057 1
+ 59 5
* 17 10059
+ 69 17
* 112 10061
= 10062 238
* 17 6
= 1 10064
mulS 5 1
law 10066
refl 10017
law 10068
subst 10065 10017 10059 10067 10069
refl 10060
law 10071
subst 10063 10059 10017 10070 10072
= 1 10062
+ 69 1
* 112 10075
+ 7354 238
= 10076 10077
spec 4899 59 4900
spec 10078 5 10079
subst 10074 10060 10056 10080 10072
subst 10058 10060 10018 10073 10081
= 10054 6411
refl 10052
law 10084
subst 10083 82 83 784 10085
subst 10055 10056 10018 10082 10086
mulS 69 1
law 10088
subst 10051 10052 10018 10087 10089
intro 10090
gen 10091
mp 10021 10049 10092
gen 10093
gen 10094
mp 87 10015 10095
intro 10096
+ 112 17
* 10098 5
= 10099 1
* 1 18
* 5 10098
= 10102 1
+ 6014 64
+ 4671 4695
= 10105 1
+ 70 64
+ 148 4695
+ 148 1
= 10108 10109
spec 66 1 784
spec 65 5 10111
refl 10107
law 10113
subst 10110 64 59 10112 10114
+ 1 4695
= 10105 10116
spec 65 17 10111
refl 10104
law 10119
subst 10117 6014 70 10118 10120
subst 10106 10107 77 10115 10121
* 5 113
+ 4671 59
= 10123 10124
spec 73 17 4082
spec 10125 5 10126
subst 10103 10104 77 10122 10127
* 10098 1
* 1 10098
= 10129 10130
spec 66 18 784
spec 10131 1 10132
subst 10100 10101 77 10128 10133
gen 10134
gen 10135
gen 10136
mp 81 10097 10137
intro 10138
* 17 9217
* 17 193
+ 69 10141
= 10140 10142
imp 72 10143
all 10144
* 5 6663
+ 59 10029
= 10146 10147
ind 72
* 17 6631
= 10150 1
= 69 1
+ 59 0
+ 69 0
= 10154 10075
refl 10153
law 10156
subst 10155 0 10029 10044 10157
= 1 10154
add0 59
law 10160
subst 10159 10153 59 10161 10157
subst 10152 10153 10147 10158 10162
= 10150 70
refl 10146
law 10165
subst 10164 6663 1 6667 10166
subst 10151 59 10147 10163 10167
mp 10148 10149 10168
* 112 9231
= 10170 1
* 17 9
s 18
* 112 10173
= 10174 1
+ 68 17
* 112 18
+ 10177 112
= 10178 1
+ 71 17
+ 348 148
+ 10181 112
= 10182 1
+ 70 17
+ 69 10184
+ 148 112
+ 348 10186
+ 348 1
= 10187 10188
* 112 6
= 1 10190
mulS 17 1
law 10192
refl 10141
law 10194
subst 10191 10141 10184 10193 10195
refl 10185
law 10197
subst 10189 10184 10141 10196 10198
+ 10181 1
+ 348 10109
= 10200 10201
+ 4666 5
+ 10203 1
+ 4666 8
= 10204 10205
all 10206
spec 23 69 784
spec 10207 70 10208
spec 10202 17 10209
subst 10183 10185 10142 10199 10210
= 10178 1551
refl 10176
law 10213
subst 10212 68 71 784 10214
subst 10179 10180 10142 10211 10215
mulS 17 8
law 10217
subst 10175 10176 10142 10216 10218
= 10170 238
addS 5 1
law 10221
refl 10140
law 10223
subst 10220 9217 9 10222 10224
subst 10171 10172 10142 10219 10225
intro 10226
gen 10227
mp 10145 10169 10228
gen 10229
gen 10230
mp 75 10139 10231
intro 10232
= 10017 8221
imp 65 10234
all 10235
= 10023 48
ind 65
= 10029 1
* 0 5
= 1 10240
spec 49 1 784
refl 48
law 10243
subst 10241 48 0 10242 10244
subst 10239 0 48 10245 10034
mp 10237 10238 10246
= 10064 1
= 10061 1
+ 64 5
= 1 822
spec 62 1 784
spec 61 5 10252
refl 8221
law 10254
subst 10251 8221 10250 10253 10255
= 10061 42
refl 10059
law 10258
subst 10257 59 64 784 10259
subst 10249 10250 8221 10256 10260
subst 10248 10059 8221 10261 10067
intro 10262
gen 10263
mp 10236 10247 10264
gen 10265
mp 67 10233 10266
intro 10267
* 6 193
+ 10017 193
= 10269 10270
imp 61 10271
all 10272
+ 10023 0
= 8341 10274
ind 61
= 8345 1
+ 10029 0
= 1 10278
add0 10023
law 10280
refl 10274
law 10282
subst 10279 10274 10023 10281 10283
subst 8195 10023 10274 10284 10037
subst 10277 0 10274 10285 8349
mp 10275 10276 10286
* 168 6
= 10288 1
+ 6888 168
= 10290 1
+ 60 6
+ 69 5
+ 10293 168
= 10294 1
+ 60 5
s 10296
+ 10293 17
s 10298
= 10299 1
+ 10059 1
s 10301
+ 10061 5
s 10303
= 10304 1
+ 10059 193
+ 10061 6
= 10307 9219
refl 10306
law 10309
subst 10308 10059 10017 10070 10310
= 1 10307
addS 10059 1
law 10313
subst 10312 10306 10302 10314 10310
subst 10305 10306 10270 10311 10315
= 10299 193
+ 10293 1
+ 10075 5
= 10318 10319
+ 445 1
+ 10188 5
= 10321 10322
all 10323
spec 29 59 784
spec 10324 1 10325
spec 10320 5 10326
refl 10297
law 10328
subst 10317 10296 10301 10327 10329
subst 10300 10302 10270 10316 10330
addS 60 5
law 10332
subst 10295 10297 10270 10331 10333
= 10290 9223
subst 10335 58 60 784 8473
subst 10291 10292 10270 10334 10336
mulS 6 1
law 10338
subst 10289 8471 10270 10337 10339
intro 10340
gen 10341
mp 10273 10287 10342
gen 10343
mp 63 10268 10344
intro 10345
* 51 193
= 10347 193
imp 56 10348
all 10349
* 51 0
= 10351 0
ind 56
mul0 51
law 10354
mp 10352 10353 10355
* 51 6
= 10357 1
+ 55 51
+ 4504 51
= 10360 1
+ 55 0
s 10362
+ 4504 0
s 10364
= 10365 1
s 55
s 4504
= 10368 193
refl 10367
law 10370
subst 10369 55 1 784 10371
= 10365 193
add0 55
law 10374
refl 10363
law 10376
subst 10373 10362 55 10375 10377
subst 10366 10367 193 10372 10378
addS 55 0
law 10380
subst 10361 10363 193 10379 10381
mulS 51 1
law 10383
subst 10358 10359 193 10382 10384
intro 10385
gen 10386
mp 10350 10356 10387
mp 57 10346 10388
intro 10389
= 4028 1
+ 10023 1
+ 10029 5
= 10393 1
= 10393 13
refl 10392
law 10396
subst 10395 10023 0 10034 10397
subst 10394 2 1 10003 10398
mulS 1 0
law 10400
subst 10391 10392 1 10399 10401
gen 10402
mp 54 10390 10403
intro 10404
* 0 193
= 10406 0
imp 49 10407
all 10408
* 0 0
= 10410 0
ind 49
mul0 0
law 10413
mp 10411 10412 10414
* 0 6
= 10416 1
+ 48 0
+ 10240 0
= 10419 1
add0 48
law 10421
subst 10420 48 0 784 10422
mulS 0 1
law 10424
subst 10417 10418 0 10423 10425
intro 10426
gen 10427
mp 10409 10415 10428
mp 50 10405 10429
intro 10430
= 113 25
imp 10432 2756
= 128 8
= 127 5
imp 10434 10435
all 10436
spec 40 17 784
spec 10437 5 10438
spec 10433 1 10439
= 135 1
= 9279 1
spec 14 5 6659
subst 10442 13 8 10443 784
subst 10441 42 8 10444 9315
mp 36 10440 10445
intro 10446
gen 10447
gen 10448
gen 10449
mp 47 10431 10450
intro 10451
+ 17 193
= 10453 9217
imp 10454 37
imp 38 10455
all 10456
= 6631 6663
imp 10458 104
ind 38
subst 9983 6663 1 6667 784
subst 2270 6631 1 10461 9236
intro 10462
mp 10459 10460 10463
= 9274 9
inj 25 8
law 10466
+ 112 6
= 10468 1
subst 10469 9217 9 10222 784
= 1 10468
addS 17 1
law 10472
refl 10453
law 10474
subst 10471 10453 9274 10473 10475
subst 9277 10453 9 10470 10476
mp 10465 10467 10477
mp 36 784 10478
intro 10479
intro 10480
gen 10481
mp 10457 10464 10482
gen 10483
gen 10484
mp 41 10452 10485
intro 10486
+ 112 18
= 10488 1
+ 10098 5
= 10490 1
+ 3986 1
+ 17 112
+ 10493 1
= 10494 4741
spec 3934 17 3935
spec 10495 1 10496
= 10490 13
spec 1552 5 1553
refl 19
law 10500
subst 10498 18 3986 10499 10501
subst 10491 10492 31 10497 10502
= 1 10490
+ 10098 1
= 10505 4740
spec 4765 5 4766
spec 10506 1 10507
subst 10504 19 20 10508 10501
subst 10489 19 31 10503 10509
gen 10510
gen 10511
gen 10512
mp 35 10487 10513
intro 10514
+ 17 13
+ 135 17
= 1 10517
spec 4765 1 4766
spec 3933 5 10519
refl 26
law 10521
subst 10518 26 10516 10520 10522
= 10488 113
refl 20
law 10525
subst 10524 8 13 4245 10526
subst 10489 10516 26 10523 10527
subst 10491 20 26 10528 10508
gen 10529
gen 10530
gen 10531
mp 30 10515 10532
intro 10533
+ 18 193
+ 17 9217
= 10535 10536
imp 21 10537
all 10538
+ 8 0
+ 5 6663
= 10540 10541
ind 21
+ 18 0
= 10544 1
= 18 25
= 1 6631
refl 6663
law 10548
subst 10547 6663 1 6667 10549
refl 8
law 10551
subst 10546 1 6663 10550 10552
add0 8
law 10554
subst 10545 8 10541 10553 10555
mp 10542 10543 10556
+ 10098 6
= 10558 1
s 19
s 10490
= 10561 1
s 20
s 10488
= 10564 1
+ 17 9
+ 112 10173
= 10567 113
= 1 9231
subst 10569 9217 9 10222 9247
refl 10566
law 10571
subst 10568 9 9217 10570 10572
= 1 10567
addS 17 8
law 10575
subst 10574 10566 10563 10576 10572
subst 10565 10566 10536 10573 10577
= 10561 193
refl 10560
law 10580
subst 10579 19 20 784 10581
subst 10562 10563 10536 10578 10582
addS 18 1
law 10584
subst 10559 10560 10536 10583 10585
intro 10586
gen 10587
mp 10539 10557 10588
gen 10589
gen 10590
mp 24 10534 10591
intro 10592
= 9217 6601
imp 14 10594
all 10595
= 6663 2
ind 14
+ 0 5
= 1 10599
refl 2
law 10601
subst 10600 2 1 10003 10602
subst 9981 1 2 10603 6667
mp 10597 10598 10604
= 10173 1
s 13
= 1 6604
spec 11 1 784
spec 10 5 10609
subst 10608 6601 10607 10610 6679
= 10173 193
refl 9
law 10613
subst 10612 8 13 784 10614
subst 10606 10607 6601 10611 10615
subst 9232 9 6601 10616 10222
intro 10617
gen 10618
mp 10596 10605 10619
gen 10620
mp 16 10593 10621
intro 10622
+ 6 193
s 9217
= 10624 10625
imp 10 10626
all 10627
+ 193 0
= 10629 6664
ind 10
+ 6 0
= 10632 1
subst 9168 1 6663 10550 9193
add0 193
law 10635
subst 10633 193 6664 10634 10636
mp 10630 10631 10637
+ 168 6
= 10639 1
s 7
s 6607
= 10642 1
s 9
s 10173
= 10645 193
refl 10644
law 10647
subst 10646 9 9217 10570 10648
= 10642 193
refl 10641
law 10651
subst 10650 7 9 784 10652
subst 10643 10644 10625 10649 10653
addS 6 1
law 10655
subst 10640 10641 10625 10654 10656
intro 10657
gen 10658
mp 10628 10638 10659
gen 10660
mp 12 10623 10661
intro 10662
+ 0 193
= 10664 193
imp 3 10665
all 10666
+ 0 0
= 10668 0
ind 3
add0 0
law 10671
mp 10669 10670 10672
+ 0 6
= 10674 1
s 2
s 10599
= 10677 193
refl 10676
law 10679
subst 10678 2 1 784 10680
addS 0 1
law 10682
subst 10675 10676 193 10681 10683
intro 10684
gen 10685
mp 10667 10673 10686
mp 4 10663 10687"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))))) → False))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))))) → False)))))))))))) :=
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
