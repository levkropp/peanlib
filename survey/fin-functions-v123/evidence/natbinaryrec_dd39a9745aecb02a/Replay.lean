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
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
s 4
= 10 3
= 1 3
imp 11 12
+ 4 1
= 14 10
imp 15 6
all 16
imp 17 6
v n1
s 19
+ 20 1
= 21 10
imp 22 6
all 23
imp 24 6
* 10 19
+ 26 1
v n3
* 10 28
+ 29 0
= 27 30
imp 31 6
imp 25 32
imp 33 6
imp 34 6
all 35
imp 36 6
imp 18 37
imp 38 6
imp 13 39
imp 40 6
= 1 0
imp 41 42
imp 9 43
all 44
all 45
all 46
* 10 0
+ 48 19
= 1 49
imp 11 50
* 10 1
+ 52 19
= 53 30
imp 54 6
all 55
imp 56 6
imp 57 6
imp 25 58
imp 59 6
imp 18 60
imp 61 6
imp 51 62
imp 63 6
= 1 19
imp 64 65
imp 9 66
all 67
all 68
all 69
= 27 3
= 19 3
imp 71 72
all 73
all 74
imp 71 12
all 76
all 77
imp 78 6
imp 75 79
imp 80 6
imp 81 6
imp 70 82
imp 83 6
imp 84 6
imp 47 85
imp 86 6"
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
+ 57 0
= 208 8
imp 209 95
all 210
imp 211 95
imp 212 189
all 213
= 10 20
imp 215 95
all 216
imp 217 95
imp 192 218
all 219
all 220
s 128
+ 222 0
v n5
s 224
= 223 225
imp 226 95
all 227
imp 228 95
* 222 8
+ 230 113
= 231 224
* 222 0
+ 233 20
= 234 224
imp 235 196
imp 232 236
imp 229 237
all 238
all 239
all 240
all 241
all 242
all 243
s 113
+ 245 0
= 246 224
imp 247 95
all 248
imp 249 95
* 128 113
+ 251 20
= 252 224
imp 253 95
imp 250 254
imp 255 95
= 10 224
imp 257 95
all 258
imp 259 95
* 128 8
+ 261 0
= 262 224
imp 263 95
imp 260 264
imp 265 95
= 113 8
= 20 0
imp 268 95
imp 267 269
imp 270 95
imp 266 271
imp 256 272
all 273
all 274
all 275
all 276
all 277
all 278
= 20 1
= 8 1
imp 280 281
= 208 113
imp 283 95
all 284
imp 285 95
= 10 128
imp 287 95
all 288
imp 289 95
* 113 20
+ 291 0
= 292 128
imp 293 95
imp 290 294
imp 295 95
imp 296 95
all 297
imp 298 95
imp 286 299
imp 300 95
imp 282 301
imp 302 95
imp 280 183
+ 149 0
= 305 128
imp 306 95
imp 290 307
imp 308 95
imp 309 95
all 310
imp 311 95
imp 286 312
imp 313 95
imp 304 314
imp 315 95
imp 316 105
imp 303 317
all 318
all 319
all 320
all 321
= 10 113
imp 323 95
all 324
imp 325 95
+ 75 0
= 327 113
imp 328 95
imp 326 329
imp 330 95
imp 331 303
all 332
all 333
all 334
all 335
= 8 113
imp 280 337
= 161 113
imp 339 95
all 340
imp 341 95
* 113 0
+ 343 20
= 344 128
imp 345 95
all 346
imp 347 95
imp 348 95
imp 342 349
imp 350 95
imp 286 351
imp 352 95
imp 338 353
imp 354 95
= 0 113
imp 280 356
+ 343 8
= 358 128
imp 359 95
all 360
imp 361 95
imp 362 95
imp 326 363
imp 364 95
imp 286 365
imp 366 95
imp 357 367
imp 368 95
imp 369 105
imp 355 370
all 371
all 372
all 373
all 374
imp 331 369
all 376
all 377
all 378
all 379
imp 178 95
imp 381 196
all 382
all 383
+ 113 20
= 385 11
imp 268 386
imp 267 387
all 388
all 389
all 390
all 391
= 185 208
all 393
* 1 20
+ 395 0
= 8 396
imp 105 397
all 398
all 399
all 400
= 291 65
imp 268 402
imp 267 403
all 404
all 405
all 406
all 407
* 224 128
= 409 20
* 224 113
= 411 8
* 128 0
+ 413 113
* 224 414
+ 76 8
= 415 416
imp 412 417
imp 410 418
all 419
all 420
all 421
all 422
all 423
all 424
v n6
+ 426 224
= 427 20
+ 128 113
= 429 8
* 426 0
+ 431 128
* 224 0
+ 433 113
+ 432 434
= 435 416
imp 430 436
imp 428 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
= 28 57
imp 446 95
all 447
imp 448 95
s 57
= 450 1
* 450 20
+ 452 8
= 0 453
imp 451 454
= 208 450
imp 456 95
all 457
imp 458 95
= 10 450
imp 460 95
all 461
imp 462 95
* 450 0
+ 464 8
* 450 113
+ 466 20
= 465 467
imp 468 95
all 469
imp 470 95
imp 471 95
imp 463 472
imp 473 95
imp 459 474
imp 475 95
imp 455 476
imp 477 95
= 0 8
imp 478 479
imp 449 480
all 481
all 482
all 483
* 450 8
+ 485 0
= 486 1
imp 487 281
all 488
all 489
imp 487 183
all 491
all 492
imp 493 95
imp 490 494
imp 495 95
imp 496 95
imp 484 497
imp 498 95
imp 451 183
= 486 467
imp 501 95
imp 463 502
imp 503 95
imp 504 95
all 505
imp 506 95
imp 459 507
imp 508 95
imp 500 509
imp 510 95
= 0 20
imp 511 512
imp 449 513
all 514
all 515
all 516
hyp
imp 451 280
+ 466 0
= 520 467
imp 521 95
imp 463 522
imp 523 95
imp 524 95
all 525
imp 526 95
imp 459 527
imp 528 95
imp 519 529
imp 530 95
imp 451 281
+ 452 0
* 450 128
+ 534 113
= 533 535
imp 536 95
imp 463 537
imp 538 95
imp 539 95
all 540
imp 541 95
imp 459 542
imp 543 95
imp 532 544
imp 545 95
= 486 535
imp 547 95
imp 463 548
imp 549 95
imp 550 95
all 551
imp 552 95
imp 459 553
imp 554 95
imp 500 555
imp 556 95
imp 557 105
imp 546 558
* 450 224
+ 560 128
= 533 561
imp 562 95
imp 463 563
imp 564 95
imp 565 95
all 566
imp 567 95
imp 459 568
imp 569 95
imp 532 570
imp 571 95
= 486 561
imp 573 95
imp 463 574
imp 575 95
imp 576 95
all 577
imp 578 95
imp 459 579
imp 580 95
imp 500 581
imp 582 95
imp 583 105
imp 572 584
all 585
* 450 426
+ 587 224
= 292 588
imp 589 95
imp 290 590
imp 591 95
imp 592 95
all 593
imp 594 95
imp 286 595
imp 596 95
imp 282 597
imp 598 95
= 305 588
imp 600 95
imp 290 601
imp 602 95
imp 603 95
all 604
imp 605 95
imp 286 606
imp 607 95
imp 304 608
imp 609 95
imp 610 105
imp 599 611
all 612
all 613
spec 321 453 518
spec 614 450 615
spec 586 0 616
spec 559 20 617
mp 511 618 518
= 161 450
imp 620 95
all 621
imp 622 95
= 453 453
imp 624 95
imp 623 625
imp 626 95
= 113 1
imp 451 628
+ 534 0
= 630 535
imp 631 95
imp 463 632
imp 633 95
imp 634 95
all 635
imp 636 95
imp 459 637
imp 638 95
imp 629 639
imp 640 95
imp 524 641
imp 550 572
all 643
= 327 561
imp 645 95
imp 326 646
imp 647 95
imp 648 599
all 649
all 650
spec 335 453 518
spec 651 450 652
spec 644 20 653
spec 642 8 654
= 246 9
imp 656 95
all 657
imp 658 95
imp 122 659
spec 167 8 518
spec 660 57 661
mp 449 662 518
mp 623 518 663
refl 453
law 665
mp 624 664 666
intro 667
mp 627 655 668
mp 531 619 669
intro 670
intro 671
gen 672
gen 673
gen 674
mp 517 518 675
= 8 453
imp 451 677
+ 464 20
= 679 467
imp 680 95
all 681
imp 682 95
imp 683 95
imp 623 684
imp 685 95
imp 459 686
imp 687 95
imp 678 688
imp 689 95
= 8 467
imp 451 691
= 679 535
imp 693 95
all 694
imp 695 95
imp 696 95
imp 623 697
imp 698 95
imp 459 699
imp 700 95
imp 692 701
imp 702 95
= 0 467
imp 451 704
= 465 535
imp 706 95
all 707
imp 708 95
imp 709 95
imp 463 710
imp 711 95
imp 459 712
imp 713 95
imp 705 714
imp 715 95
imp 716 105
imp 703 717
= 8 535
imp 451 719
= 679 561
imp 721 95
all 722
imp 723 95
imp 724 95
imp 623 725
imp 726 95
imp 459 727
imp 728 95
imp 720 729
imp 730 95
= 0 535
imp 451 732
= 465 561
imp 734 95
all 735
imp 736 95
imp 737 95
imp 463 738
imp 739 95
imp 459 740
imp 741 95
imp 733 742
imp 743 95
imp 744 105
imp 731 745
all 746
= 8 561
imp 280 748
= 344 588
imp 750 95
all 751
imp 752 95
imp 753 95
imp 342 754
imp 755 95
imp 286 756
imp 757 95
imp 749 758
imp 759 95
= 0 561
imp 280 761
= 358 588
imp 763 95
all 764
imp 765 95
imp 766 95
imp 326 767
imp 768 95
imp 286 769
imp 770 95
imp 762 771
imp 772 95
imp 773 105
imp 760 774
all 775
all 776
spec 374 453 518
spec 777 450 778
spec 747 0 779
spec 718 8 780
mp 478 781 518
imp 524 716
imp 550 744
all 784
imp 648 773
all 786
all 787
spec 379 453 518
spec 788 450 789
spec 785 20 790
spec 783 8 791
mp 627 792 668
mp 690 782 793
intro 794
intro 795
gen 796
gen 797
gen 798
mp 484 518 799
= 5 20
imp 801 95
all 802
imp 803 95
= 28 1
imp 805 95
all 806
imp 807 95
= 11 113
imp 809 95
all 810
imp 811 95
imp 812 268
imp 122 813
spec 206 8 518
spec 814 1 815
= 208 20
imp 817 95
all 818
imp 819 95
imp 820 95
imp 212 95
= 11 1
imp 823 95
all 824
imp 825 95
imp 822 826
spec 383 1 518
spec 827 8 828
* 20 450
+ 1 830
s 831
+ 832 0
= 833 831
imp 834 95
all 835
imp 836 95
* 8 450
+ 1 838
spec 173 839 518
* 57 450
+ 453 841
+ 842 0
= 843 831
imp 844 95
all 845
imp 846 95
= 833 842
imp 848 95
all 849
imp 850 95
* 113 450
+ 1 852
s 853
+ 854 0
+ 467 841
= 855 856
imp 857 95
all 858
imp 859 95
+ 856 0
= 861 8
imp 862 95
all 863
imp 864 95
= 855 8
imp 866 95
all 867
imp 868 95
imp 865 869
imp 860 870
* 128 450
+ 1 872
s 873
+ 874 0
= 875 20
imp 876 95
all 877
imp 878 95
= 875 8
imp 880 95
all 881
imp 882 95
imp 109 883
imp 879 884
all 885
+ 486 841
s 839
spec 126 888 518
spec 886 887 889
spec 871 839 890
+ 888 208
= 892 887
spec 849 208 518
+ 57 8
+ 832 895
= 896 0
+ 485 450
+ 61 898
= 0 842
= 842 0
+ 485 1
+ 61 902
* 1 8
+ 904 450
+ 54 905
+ 903 906
+ 902 905
= 908 898
+ 57 1
= 910 57
+ 452 1
+ 395 450
+ 912 913
+ 452 450
= 914 915
+ 61 912
+ 54 913
+ 917 918
+ 61 915
= 919 920
imp 916 921
imp 911 922
+ 466 1
* 1 113
+ 925 450
+ 924 926
= 927 8
+ 61 924
+ 54 926
+ 929 930
+ 61 8
= 931 932
imp 928 933
imp 911 934
all 935
= 910 20
+ 534 1
* 1 128
+ 939 450
+ 938 940
= 941 8
+ 61 938
+ 54 940
+ 943 944
= 945 416
imp 942 946
imp 937 947
all 948
all 949
+ 560 1
+ 951 113
= 952 8
+ 61 951
+ 54 113
+ 954 955
= 956 416
imp 953 957
imp 937 958
all 959
all 960
all 961
+ 61 128
+ 963 955
= 964 416
imp 430 965
imp 937 966
all 967
all 968
all 969
all 970
+ 57 224
= 972 20
+ 963 434
= 974 416
imp 430 975
imp 973 976
all 977
all 978
all 979
all 980
all 981
spec 444 57 518
spec 982 1 983
spec 971 902 984
spec 962 905 985
spec 950 57 986
spec 936 898 987
spec 923 0 988
spec 3 57 518
mp 911 989 990
+ 1 450
= 992 450
+ 450 1
= 994 450
+ 464 1
+ 54 450
+ 996 997
+ 464 450
= 998 999
imp 993 1000
imp 995 1001
= 992 8
= 998 465
imp 1003 1004
imp 995 1005
all 1006
= 994 20
= 998 416
imp 1003 1009
imp 1008 1010
all 1011
all 1012
+ 1 113
= 1014 8
+ 996 955
= 1016 416
imp 1015 1017
imp 1008 1018
all 1019
all 1020
all 1021
+ 464 128
+ 1023 955
= 1024 416
imp 430 1025
imp 1008 1026
all 1027
all 1028
all 1029
all 1030
+ 450 224
= 1032 20
+ 1023 434
= 1034 416
imp 430 1035
imp 1033 1036
all 1037
all 1038
all 1039
all 1040
all 1041
spec 444 450 518
spec 1042 1 1043
spec 1031 1 1044
spec 1022 450 1045
spec 1013 450 1046
spec 1007 450 1047
spec 1002 8 1048
spec 3 450 518
mp 995 1049 1050
spec 6 450 518
mp 993 1051 1052
mp 909 991 1053
= 841 906
= 486 903
* 57 8
+ 1057 912
= 453 1058
= 841 0
+ 1058 0
= 842 1061
imp 1060 1062
imp 1059 1063
= 467 8
= 856 11
imp 1060 1066
imp 1065 1067
all 1068
= 535 8
+ 535 20
= 1071 11
imp 268 1072
imp 1070 1073
all 1074
all 1075
spec 391 486 518
spec 1076 841 1077
spec 1069 903 1078
spec 1064 906 1079
= 453 0
+ 54 902
+ 904 1
+ 61 1083
+ 1082 1084
+ 902 1083
= 1086 902
+ 1 57
= 1088 57
+ 395 1
+ 912 1090
= 1091 912
+ 54 912
+ 61 1090
+ 1093 1094
= 1095 917
imp 1092 1096
imp 1089 1097
+ 925 1
+ 924 1099
= 1100 8
+ 54 924
+ 61 1099
+ 1102 1103
= 1104 932
imp 1101 1105
imp 1089 1106
all 1107
= 1088 20
+ 939 1
+ 938 1110
= 1111 8
+ 54 938
+ 61 1110
+ 1113 1114
= 1115 416
imp 1112 1116
imp 1109 1117
all 1118
all 1119
+ 54 951
+ 61 113
+ 1121 1122
= 1123 416
imp 953 1124
imp 1109 1125
all 1126
all 1127
all 1128
+ 54 128
+ 1130 1122
= 1131 416
imp 430 1132
imp 1109 1133
all 1134
all 1135
all 1136
all 1137
+ 1 224
= 1139 20
+ 1130 434
= 1141 416
imp 430 1142
imp 1140 1143
all 1144
all 1145
all 1146
all 1147
all 1148
spec 444 1 518
spec 1149 57 1150
spec 1138 902 1151
spec 1129 1083 1152
spec 1120 57 1153
spec 1108 902 1154
spec 1098 0 1155
spec 6 57 518
mp 1089 1156 1157
+ 1 1
= 1159 1
+ 54 1
+ 996 1161
= 1162 996
imp 1160 1163
imp 995 1164
= 1159 8
= 1162 465
imp 1166 1167
imp 995 1168
all 1169
= 1162 416
imp 1166 1171
imp 1008 1172
all 1173
all 1174
spec 1022 1 1045
spec 1175 450 1176
spec 1170 1 1177
spec 1165 8 1178
mp 995 1179 1050
spec 3 1 518
mp 1160 1180 1181
mp 1087 1158 1182
= 0 1084
= 485 1082
+ 904 912
= 452 1186
+ 1186 0
= 453 1188
imp 105 1189
imp 1187 1190
= 466 8
= 467 11
imp 268 1193
imp 1192 1194
all 1195
= 534 8
+ 534 20
= 1198 11
imp 268 1199
imp 1197 1200
all 1201
all 1202
spec 391 485 518
spec 1203 0 1204
spec 1196 1082 1205
spec 1191 1084 1206
= 452 0
+ 1057 1
+ 54 1209
* 450 1210
* 450 1209
= 1212 902
* 450 1
= 1214 1
* 57 20
+ 1216 1
* 450 1217
= 1218 912
+ 54 1217
* 450 1220
= 1221 1093
imp 1219 1222
imp 1215 1223
* 57 113
+ 1225 1
* 450 1226
= 1227 8
+ 54 1226
* 450 1229
+ 54 8
= 1230 1231
imp 1228 1232
imp 1215 1233
all 1234
= 1214 20
* 57 128
+ 1237 1
* 450 1238
= 1239 8
+ 54 1238
* 450 1241
= 1242 416
imp 1240 1243
imp 1236 1244
all 1245
all 1246
* 450 955
= 1248 416
imp 1192 1249
imp 1236 1250
all 1251
all 1252
all 1253
= 534 20
* 450 414
= 1256 416
imp 1192 1257
imp 1255 1258
all 1259
all 1260
all 1261
all 1262
spec 424 450 518
spec 1263 1 1264
spec 1254 1209 1265
spec 1247 1 1266
spec 1235 902 1267
spec 1224 0 1268
spec 52 450 518
mp 1215 1269 1270
* 450 57
= 1272 450
+ 61 1
* 450 1274
= 1275 996
imp 1215 1276
imp 1273 1277
= 1214 8
= 1275 465
imp 1279 1280
imp 1273 1281
all 1282
= 1272 20
= 1275 416
imp 1279 1285
imp 1284 1286
all 1287
all 1288
* 450 1122
= 1290 416
imp 1192 1291
imp 1284 1292
all 1293
all 1294
all 1295
spec 1263 57 1264
spec 1296 1 1297
spec 1289 450 1298
spec 1283 1 1299
spec 1278 8 1300
spec 59 450 518
mp 1273 1301 1302
mp 1215 1303 1270
mp 1213 1271 1304
= 8 1210
= 450 450
= 452 464
imp 268 1308
imp 1307 1309
= 450 8
= 113 0
= 466 65
imp 1312 1313
imp 1311 1314
all 1315
= 452 65
imp 268 1317
imp 1311 1318
all 1319
all 1320
spec 407 450 518
spec 1321 8 1322
spec 1316 450 1323
spec 1310 1210 1324
refl 450
law 1326
mp 1307 1325 1327
+ 904 1217
= 0 1329
= 1329 0
+ 1 8
spec 6 8 518
+ 1 1209
+ 1 1217
= 1335 5
= 1217 0
+ 8 1
add0 8
law 1339
= 1217 2
spec 62 8 518
refl 1209
law 1343
subst 1341 1057 8 1342 1344
subst 1337 1338 8 1340 1345
refl 1334
law 1347
subst 1336 1209 8 1346 1348
+ 0 1217
= 1329 1350
spec 55 0 518
refl 1210
law 1353
subst 1351 54 1 1352 1354
subst 1331 1334 1332 1349 1355
subst 1331 1332 8 1333 1356
subst 1330 1210 8 1357 1354
mp 1306 1328 1358
subst 1208 1211 1082 1305 1359
mp 1185 1207 1360
+ 1057 1090
= 0 1362
= 1362 0
add0 0
law 1365
+ 0 1083
+ 8 1090
= 1368 11
= 1090 0
add0 1
law 1371
= 1090 2
spec 55 8 518
refl 1083
law 1375
subst 1373 904 1 1374 1376
subst 1370 1159 1 1372 1377
refl 1367
law 1379
subst 1369 1083 1 1378 1380
+ 0 1090
= 1362 1382
spec 62 0 518
refl 1084
law 1385
subst 1383 61 0 1384 1386
subst 1364 1367 2 1381 1387
subst 1364 2 0 1366 1388
subst 1363 1084 0 1389 1386
mp 1184 1361 1390
subst 1081 1085 903 1183 1391
mp 1056 1080 1392
* 57 906
* 57 905
= 1395 905
* 57 1
= 1397 1
* 57 913
= 1399 913
* 57 918
= 1401 918
imp 1400 1402
imp 1398 1403
* 57 926
= 1405 8
* 57 930
= 1407 1231
imp 1406 1408
imp 1398 1409
all 1410
= 1397 20
* 57 940
= 1413 8
* 57 944
= 1415 416
imp 1414 1416
imp 1412 1417
all 1418
all 1419
= 1225 8
* 57 955
= 1422 416
imp 1421 1423
imp 1412 1424
all 1425
all 1426
all 1427
= 1237 20
* 57 414
= 1430 416
imp 1421 1431
imp 1429 1432
all 1433
all 1434
all 1435
all 1436
spec 424 57 518
spec 1437 1 1438
spec 1428 905 1439
spec 1420 1 1440
spec 1411 905 1441
spec 1404 0 1442
spec 52 57 518
mp 1398 1443 1444
= 841 450
* 57 997
= 1447 997
imp 1446 1448
imp 1398 1449
= 841 8
= 1447 1231
imp 1451 1452
imp 1398 1453
all 1454
= 1447 416
imp 1451 1456
imp 1412 1457
all 1458
all 1459
spec 1428 450 1439
spec 1460 1 1461
spec 1455 450 1462
spec 1450 8 1463
mp 1398 1464 1444
spec 62 450 518
mp 1446 1465 1466
mp 1396 1445 1467
= 450 906
= 57 57
= 450 0
= 841 61
imp 1471 1472
imp 1470 1473
= 57 8
= 841 65
imp 1471 1476
imp 1475 1477
all 1478
= 1216 65
imp 268 1480
imp 1475 1481
all 1482
all 1483
spec 407 57 518
spec 1484 450 1485
spec 1479 57 1486
spec 1474 906 1487
= 57 0
+ 904 57
+ 54 1490
= 0 57
= 57 1490
+ 904 0
= 57 1494
imp 1489 1495
spec 400 0 518
spec 399 57 1497
spec 1496 1490 1498
= 57 396
imp 1489 1500
+ 925 0
= 8 1502
imp 105 1503
all 1504
spec 400 8 518
spec 1505 57 1506
spec 1501 57 1507
refl 57
law 1509
mp 1470 1508 1510
mp 1493 1499 1511
subst 1492 57 1491 1512 1510
= 910 0
+ 54 1083
+ 1491 1515
+ 1490 1083
= 1517 1490
+ 395 57
+ 1519 1090
= 1520 1519
+ 54 1519
+ 54 1090
+ 1522 1523
= 1524 1522
imp 1521 1525
imp 1160 1526
+ 925 57
+ 1528 1099
= 1529 8
+ 54 1528
+ 54 1099
+ 1531 1532
= 1533 1231
imp 1530 1534
imp 1160 1535
all 1536
= 1159 20
+ 939 57
+ 1539 1110
= 1540 8
+ 54 1539
+ 54 1110
+ 1542 1543
= 1544 416
imp 1541 1545
imp 1538 1546
all 1547
all 1548
* 1 224
+ 1550 57
+ 1551 113
= 1552 8
+ 54 1551
+ 1554 955
= 1555 416
imp 1553 1556
imp 1538 1557
all 1558
all 1559
all 1560
+ 1130 955
= 1562 416
imp 430 1563
imp 1538 1564
all 1565
all 1566
all 1567
all 1568
spec 1149 1 1150
spec 1569 1490 1570
spec 1561 1083 1571
spec 1549 1 1572
spec 1537 1490 1573
spec 1527 0 1574
mp 1160 1575 1181
+ 54 57
+ 1577 1161
= 1578 1577
imp 911 1579
imp 1160 1580
= 910 8
= 1578 1231
imp 1582 1583
imp 1160 1584
all 1585
= 1578 416
imp 1582 1587
imp 1538 1588
all 1589
all 1590
+ 57 113
= 1592 8
+ 1577 955
= 1594 416
imp 1593 1595
imp 1538 1596
all 1597
all 1598
all 1599
spec 1569 57 1570
spec 1600 1 1601
spec 1591 1 1602
spec 1586 57 1603
spec 1581 8 1604
mp 1160 1605 1181
mp 911 1606 990
mp 1518 1576 1607
= 1 1515
= 57 1491
+ 904 1519
= 57 1611
= 1 0
+ 1611 0
= 910 1614
imp 1613 1615
imp 1612 1616
= 910 11
imp 1613 1618
imp 1475 1619
all 1620
+ 57 20
= 1622 11
imp 268 1623
imp 1475 1624
all 1625
all 1626
spec 391 57 518
spec 1627 1 1628
spec 1621 1491 1629
spec 1617 1515 1630
mp 1610 1631 1512
= 1 1083
= 1 1494
imp 1613 1634
spec 399 1 1497
spec 1635 1083 1636
= 1 1
= 1 396
imp 1613 1639
spec 1505 1 1506
spec 1640 1 1641
refl 1
law 1643
mp 1638 1642 1644
mp 1633 1637 1645
mp 1609 1632 1646
subst 1514 1516 1491 1608 1647
spec 393 1 518
subst 1489 910 1491 1648 1649
subst 1489 1491 57 1513 1650
mp 1470 1488 1651
= 450 905
= 450 1494
imp 1471 1654
spec 399 450 1497
spec 1655 905 1656
= 450 396
imp 1471 1658
spec 1505 450 1506
spec 1659 450 1660
mp 1307 1661 1327
mp 1653 1657 1662
mp 1469 1652 1663
subst 1060 1394 906 1468 1664
mp 1055 1393 1665
subst 901 907 899 1054 1666
refl 887
law 1668
subst 900 887 899 1667 1669
+ 485 57
+ 54 1671
+ 61 1490
+ 1672 1673
+ 1671 1490
= 1675 898
+ 452 57
+ 1677 1519
= 1678 915
+ 54 1677
+ 61 1519
+ 1680 1681
= 1682 920
imp 1679 1683
imp 1089 1684
+ 466 57
+ 1686 1528
= 1687 8
+ 54 1686
+ 61 1528
+ 1689 1690
= 1691 932
imp 1688 1692
imp 1089 1693
all 1694
+ 534 57
+ 1696 1539
= 1697 8
+ 54 1696
+ 61 1539
+ 1699 1700
= 1701 416
imp 1698 1702
imp 1109 1703
all 1704
all 1705
+ 560 57
+ 1707 113
= 1708 8
+ 54 1707
+ 1710 1122
= 1711 416
imp 1709 1712
imp 1109 1713
all 1714
all 1715
all 1716
spec 1138 1671 1151
spec 1717 1490 1718
spec 1706 57 1719
spec 1695 898 1720
spec 1685 0 1721
mp 1089 1722 1157
+ 57 57
= 1724 450
+ 464 57
+ 1726 1577
= 1727 999
imp 1725 1728
imp 995 1729
= 1724 8
= 1727 465
imp 1731 1732
imp 995 1733
all 1734
= 1727 416
imp 1731 1736
imp 1008 1737
all 1738
all 1739
+ 1726 955
= 1741 416
imp 1593 1742
imp 1008 1743
all 1744
all 1745
all 1746
spec 1031 57 1044
spec 1747 57 1748
spec 1740 450 1749
spec 1735 450 1750
spec 1730 8 1751
mp 995 1752 1050
= 1724 0
s 910
= 1755 185
refl 1755
law 1757
subst 1756 910 57 990 1758
addS 57 1
law 1760
subst 1754 1755 450 1759 1761
mp 1725 1753 1762
mp 1676 1723 1763
= 208 1673
= 888 1672
+ 904 1677
= 832 1767
= 895 0
+ 1767 0
= 896 1770
imp 1769 1771
imp 1768 1772
= 854 8
= 1622 0
+ 854 1622
= 1776 11
imp 1775 1777
imp 1774 1778
all 1779
= 874 8
+ 874 20
= 1782 11
imp 268 1783
imp 1781 1784
all 1785
all 1786
spec 391 888 518
spec 1787 208 1788
spec 1780 1672 1789
spec 1773 1673 1790
= 832 0
+ 57 839
+ 57 831
= 1794 0
+ 1491 1082
+ 1490 902
= 1797 1671
+ 1519 912
= 1799 1677
+ 1522 1093
= 1801 1680
imp 1800 1802
imp 1160 1803
+ 1528 924
= 1805 8
+ 1531 1102
= 1807 1231
imp 1806 1808
imp 1160 1809
all 1810
+ 1539 938
= 1812 8
+ 1542 1113
= 1814 416
imp 1813 1815
imp 1538 1816
all 1817
all 1818
spec 1561 902 1571
spec 1819 1 1820
spec 1811 1671 1821
spec 1804 0 1822
mp 1160 1823 1181
+ 1577 996
= 1825 1726
imp 911 1826
imp 993 1827
= 1825 465
imp 1582 1829
imp 993 1830
all 1831
= 992 20
= 1825 416
imp 1582 1834
imp 1833 1835
all 1836
all 1837
+ 464 113
+ 1577 1839
= 1840 416
imp 1593 1841
imp 1833 1842
all 1843
all 1844
all 1845
+ 1130 1839
= 1847 416
imp 430 1848
imp 1833 1849
all 1850
all 1851
all 1852
all 1853
spec 1149 450 1150
spec 1854 57 1855
spec 1846 1 1856
spec 1838 450 1857
spec 1832 57 1858
spec 1828 8 1859
mp 993 1860 1052
mp 911 1861 990
mp 1798 1824 1862
= 839 1082
= 831 0
= 1794 1614
imp 1865 1866
imp 1612 1867
= 853 0
+ 57 853
= 1870 11
imp 1869 1871
imp 1475 1872
all 1873
spec 1627 839 1628
spec 1874 1491 1875
spec 1868 1082 1876
mp 1610 1877 1512
+ 1515 1082
+ 1083 902
= 1880 902
+ 1090 912
= 1882 912
+ 1523 1093
= 1884 1093
imp 1883 1885
imp 1160 1886
+ 1099 924
= 1888 8
+ 1532 1102
= 1890 1231
imp 1889 1891
imp 1160 1892
all 1893
+ 1110 938
= 1895 8
+ 1543 1113
= 1897 416
imp 1896 1898
imp 1538 1899
all 1900
all 1901
+ 1550 1
+ 1903 113
= 1904 8
+ 54 1903
+ 1906 955
= 1907 416
imp 1905 1908
imp 1538 1909
all 1910
all 1911
all 1912
spec 1569 1083 1570
spec 1913 902 1914
spec 1902 1 1915
spec 1894 902 1916
spec 1887 0 1917
mp 1160 1918 1181
+ 1161 996
= 1920 996
imp 1160 1921
imp 993 1922
= 1920 465
imp 1166 1924
imp 993 1925
all 1926
= 1920 416
imp 1166 1928
imp 1833 1929
all 1930
all 1931
+ 1161 1839
= 1933 416
imp 1015 1934
imp 1833 1935
all 1936
all 1937
all 1938
spec 1854 1 1855
spec 1939 1 1940
spec 1932 450 1941
spec 1927 1 1942
spec 1923 8 1943
mp 993 1944 1052
mp 1160 1945 1181
mp 1881 1919 1946
= 838 1082
+ 904 1090
= 1 1949
= 830 0
+ 1949 0
= 831 1952
imp 1951 1953
imp 1950 1954
= 1 8
= 852 0
= 853 11
imp 1957 1958
imp 1956 1959
all 1960
+ 1 20
= 1962 11
imp 268 1963
imp 1956 1964
all 1965
all 1966
spec 391 1 518
spec 1967 838 1968
spec 1961 1515 1969
spec 1955 1082 1970
mp 1609 1971 1646
* 0 20
= 76 1973
spec 72 8 518
spec 1974 450 1975
subst 1951 485 1082 1360 1976
mp 1948 1972 1977
subst 1865 1879 1082 1947 1978
mp 1864 1878 1979
subst 1795 1796 1672 1863 1980
spec 393 839 518
subst 1792 1793 1672 1981 1982
mp 1766 1791 1983
+ 1491 1084
+ 1522 1094
= 1986 1681
imp 1521 1987
imp 1089 1988
+ 1531 1103
= 1990 932
imp 1530 1991
imp 1089 1992
all 1993
+ 1542 1114
= 1995 416
imp 1541 1996
imp 1109 1997
all 1998
all 1999
+ 1554 1122
= 2001 416
imp 1553 2002
imp 1109 2003
all 2004
all 2005
all 2006
spec 1138 1490 1151
spec 2007 1083 2008
spec 2000 57 2009
spec 1994 1490 2010
spec 1989 0 2011
mp 1089 2012 1157
mp 1518 2013 1607
= 895 1614
imp 105 2015
imp 1612 2016
spec 1627 0 1628
spec 1626 1491 2018
spec 2017 1084 2019
mp 1610 2020 1512
mp 1184 2021 1390
subst 1769 1985 1673 2014 2022
mp 1765 1984 2023
subst 897 1674 899 1764 2024
subst 897 899 887 1670 2025
mp 893 894 2026
intro 2027
mp 851 891 2028
+ 841 0
= 2030 830
imp 2031 95
all 2032
imp 2033 95
+ 453 0
= 2035 1
imp 2036 95
all 2037
imp 2038 95
+ 467 0
= 2040 1
imp 2041 95
all 2042
imp 2043 95
= 2030 8
imp 2045 95
all 2046
imp 2047 95
= 861 1332
imp 2049 95
all 2050
imp 2051 95
imp 2048 2052
imp 2044 2053
+ 535 0
= 2055 1
imp 2056 95
all 2057
imp 2058 95
+ 1071 0
= 2060 1332
imp 2061 95
all 2062
imp 2063 95
imp 109 2064
imp 2059 2065
all 2066
+ 561 0
= 2068 113
imp 2069 95
all 2070
imp 2071 95
+ 561 20
+ 2073 0
= 2074 136
imp 2075 95
all 2076
imp 2077 95
imp 109 2078
imp 2072 2079
all 2080
all 2081
spec 145 486 518
spec 2082 1 2083
spec 2067 841 2084
spec 2054 838 2085
= 2040 8
imp 2087 95
all 2088
imp 2089 95
imp 1081 2090
spec 111 486 518
spec 2091 1 2092
mp 487 2093 518
mp 2039 2086 2094
+ 450 0
= 2096 450
imp 2097 95
all 2098
imp 2099 95
= 2096 8
imp 2101 95
all 2102
imp 2103 95
= 2030 149
imp 2105 95
all 2106
imp 2107 95
imp 2104 2108
imp 286 2109
= 208 128
imp 2111 95
all 2112
imp 2113 95
+ 1216 0
= 2115 261
imp 2116 95
all 2117
imp 2118 95
imp 109 2119
imp 2114 2120
all 2121
= 2115 149
imp 2123 95
all 2124
imp 2125 95
imp 109 2126
imp 286 2127
all 2128
all 2129
spec 158 57 518
spec 2130 8 2131
spec 2122 450 2132
spec 2110 450 2133
mp 820 2134 518
spec 98 450 518
mp 2100 2135 2136
mp 2034 2095 2137
mp 847 2029 2138
mp 837 840 2139
intro 2140
mp 821 829 2141
mp 808 816 2142
= 161 1
imp 2144 95
all 2145
imp 2146 95
imp 2147 95
= 246 8
imp 2149 95
all 2150
imp 2151 95
imp 2152 95
imp 2153 812
spec 383 8 518
spec 2154 1 2155
= 208 1
imp 2157 95
all 2158
imp 2159 95
spec 173 1 518
= 208 160
imp 2162 95
all 2163
imp 2164 95
= 208 245
imp 2166 95
all 2167
imp 2168 95
imp 2152 212
imp 2169 2170
imp 109 212
imp 820 2172
all 2173
spec 126 57 518
spec 2174 9 2175
spec 2171 1 2176
= 895 9
spec 2163 8 518
+ 1057 57
+ 54 2180
= 0 160
= 160 0
+ 1491 1210
+ 1490 1209
= 2185 2180
+ 1519 1217
+ 1216 57
= 2187 2188
+ 1522 1220
+ 54 2188
= 2190 2191
imp 2189 2192
imp 1160 2193
+ 1528 1226
= 2195 8
+ 1531 1229
= 2197 1231
imp 2196 2198
imp 1160 2199
all 2200
+ 1539 1238
= 2202 8
+ 1542 1241
= 2204 416
imp 2203 2205
imp 1538 2206
all 2207
all 2208
spec 1561 1209 1571
spec 2209 1 2210
spec 2201 2180 2211
spec 2194 0 2212
mp 1160 2213 1181
+ 1577 1274
+ 61 57
= 2215 2216
imp 911 2217
imp 1089 2218
= 2215 932
imp 1582 2220
imp 1089 2221
all 2222
= 2215 416
imp 1582 2224
imp 1109 2225
all 2226
all 2227
+ 1577 1122
= 2229 416
imp 1593 2230
imp 1109 2231
all 2232
all 2233
all 2234
spec 1138 57 1151
spec 2235 1 2236
spec 2228 57 2237
spec 2223 57 2238
spec 2219 8 2239
mp 1089 2240 1157
mp 911 2241 990
mp 2186 2214 2242
= 1622 1614
imp 268 2244
imp 1612 2245
= 1592 11
imp 1312 2247
imp 1475 2248
all 2249
spec 1627 8 1628
spec 2250 1491 2251
spec 2246 1210 2252
mp 1610 2253 1512
mp 1306 2254 1358
subst 1775 2184 2181 2243 2255
spec 393 8 518
subst 2183 895 2181 2256 2257
refl 9
law 2259
subst 2182 9 2181 2258 2260
mp 1610 2253 1650
mp 1306 2262 1358
subst 1775 2184 2181 2243 2263
subst 1775 2181 9 2261 2264
mp 2178 2179 2265
intro 2266
mp 2165 2177 2267
mp 2147 2268 518
mp 2160 2161 2269
intro 2270
mp 2148 2156 2271
mp 804 2143 2272
intro 2273
gen 2274
gen 2275
mp 490 518 2276
spec 206 0 518
spec 205 1 2278
spec 827 0 828
s 1332
+ 2281 0
= 2282 1332
imp 2283 95
all 2284
imp 2285 95
spec 173 5 518
+ 453 57
+ 2288 0
= 2289 1332
imp 2290 95
all 2291
imp 2292 95
= 2282 2288
imp 2294 95
all 2295
imp 2296 95
s 1962
+ 2298 0
+ 467 57
= 2299 2300
imp 2301 95
all 2302
imp 2303 95
+ 2300 0
= 2305 8
imp 2306 95
all 2307
imp 2308 95
= 2299 8
imp 2310 95
all 2311
imp 2312 95
imp 2309 2313
imp 2304 2314
s 1014
+ 2316 0
= 2317 20
imp 2318 95
all 2319
imp 2320 95
= 2317 8
imp 2322 95
all 2323
imp 2324 95
imp 109 2325
imp 2321 2326
all 2327
+ 486 57
s 5
spec 126 2330 518
spec 2328 2329 2331
spec 2315 5 2332
+ 2330 485
= 2334 2329
spec 2295 485 518
+ 2281 452
= 2337 0
+ 61 1671
= 0 2288
= 2288 0
+ 903 1491
+ 902 1490
= 2343 1671
+ 912 1519
= 2345 1677
+ 917 1522
+ 61 1677
= 2347 2348
imp 2346 2349
imp 911 2350
+ 924 1528
= 2352 8
+ 929 1531
= 2354 932
imp 2353 2355
imp 911 2356
all 2357
+ 938 1539
= 2359 8
+ 943 1542
= 2361 416
imp 2360 2362
imp 937 2363
all 2364
all 2365
spec 962 1490 985
spec 2366 57 2367
spec 2358 1671 2368
spec 2351 0 2369
mp 911 2370 990
+ 996 1577
= 2372 1726
imp 1089 2373
imp 995 2374
= 1088 8
= 2372 465
imp 2376 2377
imp 995 2378
all 2379
= 2372 416
imp 2376 2381
imp 1008 2382
all 2383
all 2384
spec 1022 57 1045
spec 2385 450 2386
spec 2380 57 2387
spec 2375 8 2388
mp 995 2389 1050
mp 1089 2390 1157
mp 2344 2371 2391
= 2288 1061
imp 1489 2393
imp 1059 2394
= 2300 11
imp 1489 2396
imp 1065 2397
all 2398
spec 1076 57 1077
spec 2399 903 2400
spec 2395 1491 2401
mp 1056 2402 1392
mp 1610 2403 1650
subst 2341 2342 2339 2392 2404
refl 2329
law 2406
subst 2340 2329 2339 2405 2407
+ 1673 1082
+ 1681 1093
= 2410 2348
imp 1800 2411
imp 911 2412
+ 1690 1102
= 2414 932
imp 1806 2415
imp 911 2416
all 2417
+ 1700 1113
= 2419 416
imp 1813 2420
imp 937 2421
all 2422
all 2423
+ 61 1551
+ 2425 955
= 2426 416
imp 1553 2427
imp 937 2428
all 2429
all 2430
all 2431
spec 971 1490 984
spec 2432 902 2433
spec 2424 57 2434
spec 2418 1671 2435
spec 2413 0 2436
mp 911 2437 990
mp 1798 2438 1862
= 2330 1673
+ 1057 1519
= 2281 2441
+ 2441 0
= 2337 2443
imp 1208 2444
imp 2442 2445
= 2298 8
= 466 0
+ 2298 466
= 2449 11
imp 2448 2450
imp 2447 2451
all 2452
= 2316 8
+ 2316 20
= 2455 11
imp 268 2456
imp 2454 2457
all 2458
all 2459
spec 391 2330 518
spec 2460 485 2461
spec 2453 1673 2462
spec 2446 1082 2463
= 2281 0
+ 57 5
+ 57 1332
= 2467 0
= 5 1084
= 1332 0
= 2467 1614
imp 2470 2471
imp 1612 2472
= 1962 0
+ 57 1962
= 2475 11
imp 2474 2476
imp 1475 2477
all 2478
spec 1627 5 1628
spec 2479 1491 2480
spec 2473 1084 2481
mp 1610 2482 1512
+ 1515 1084
+ 1083 1083
= 2485 1083
+ 1090 1090
= 2487 1090
+ 1523 1094
= 2489 1094
imp 2488 2490
imp 1089 2491
+ 1099 1099
= 2493 8
+ 1532 1103
= 2495 932
imp 2494 2496
imp 1089 2497
all 2498
+ 1110 1110
= 2500 8
+ 1543 1114
= 2502 416
imp 2501 2503
imp 1109 2504
all 2505
all 2506
+ 1906 1122
= 2508 416
imp 1905 2509
imp 1109 2510
all 2511
all 2512
all 2513
spec 1138 1083 1151
spec 2514 1083 2515
spec 2507 57 2516
spec 2499 1083 2517
spec 2492 0 2518
mp 1089 2519 1157
+ 1161 1161
= 2521 1161
imp 1160 2522
imp 1160 2523
= 2521 1231
imp 1166 2525
imp 1160 2526
all 2527
= 2521 416
imp 1166 2529
imp 1538 2530
all 2531
all 2532
+ 1161 955
= 2534 416
imp 1015 2535
imp 1538 2536
all 2537
all 2538
all 2539
spec 1569 1 1570
spec 2540 1 2541
spec 2533 1 2542
spec 2528 1 2543
spec 2524 8 2544
mp 1160 2545 1181
mp 1160 2546 1181
mp 2486 2520 2547
= 1332 1952
imp 105 2549
imp 1950 2550
spec 1967 0 1968
spec 1966 1515 2552
spec 2551 1084 2553
mp 1609 2554 1646
mp 1184 2555 1390
subst 2470 2484 1084 2548 2556
mp 2469 2483 2557
subst 2468 1985 1673 2014 2558
spec 393 5 518
subst 2465 2466 1673 2559 2560
mp 2440 2464 2561
mp 1185 2562 1360
subst 2338 2409 2339 2439 2563
subst 2338 2339 2329 2408 2564
mp 2335 2336 2565
intro 2566
mp 2297 2333 2567
= 2305 1332
imp 2569 95
all 2570
imp 2571 95
imp 212 2572
imp 2044 2573
spec 2067 57 2084
spec 2574 0 2575
mp 2039 2576 2094
mp 212 2577 518
mp 2293 2568 2578
mp 2286 2287 2579
intro 2580
mp 822 2280 2581
mp 826 2279 2582
= 10 1
imp 2584 95
all 2585
imp 2586 95
imp 2587 95
spec 383 0 518
spec 382 1 2589
= 208 9
imp 2591 95
all 2592
imp 2593 95
imp 178 212
imp 2165 2595
spec 2174 185 2175
spec 2596 1 2597
= 208 185
spec 2592 0 518
= 0 9
= 9 0
spec 393 0 518
subst 2602 208 1673 2023 2603
refl 185
law 2605
subst 2601 185 1673 2604 2606
mp 1610 2020 1650
mp 1184 2608 1390
subst 1769 1985 1673 2014 2609
subst 1769 1673 185 2607 2610
mp 2599 2600 2611
intro 2612
mp 2594 2598 2613
mp 2587 2614 518
mp 2160 2161 2615
intro 2616
mp 2588 2590 2617
mp 103 2583 2618
intro 2619
gen 2620
gen 2621
mp 493 2277 2622
intro 2623
mp 496 800 2624
intro 2625
mp 499 676 2626
intro 2627
intro 2628
v n7
* 2630 8
+ 2631 224
* 426 8
+ 2633 128
+ 2632 2634
= 2635 0
* 427 0
+ 2637 429
+ 2630 426
* 2639 8
+ 224 128
+ 2640 2641
= 2642 0
+ 76 429
+ 149 2641
= 2645 305
refl 2644
law 2647
subst 2646 429 8 518 2648
+ 70 2641
= 2642 2650
refl 2638
law 2652
subst 2651 427 20 518 2653
subst 2643 2644 416 2649 2654
* 0 224
* 0 426
+ 113 128
+ 2657 2658
+ 2656 2659
= 0 2642
+ 2656 2657
+ 2662 2658
* 8 426
* 8 2630
+ 2664 2665
+ 2666 0
+ 2665 0
+ 2664 2668
= 2667 2669
* 20 2630
+ 2671 8
+ 2672 0
+ 2671 11
= 2673 2674
all 2675
spec 26 2656 518
spec 2676 2657 2677
spec 2670 2658 2678
+ 2662 429
+ 2666 2641
= 2681 2667
+ 224 0
+ 0 224
= 2683 2684
spec 18 128 518
spec 2685 113 2686
refl 2680
law 2688
subst 2682 429 2658 2687 2689
+ 0 2641
= 2642 2691
= 2640 0
+ 224 426
* 2694 0
+ 426 2630
* 2696 8
= 2697 0
+ 433 431
+ 2633 2631
= 2700 0
+ 2656 431
+ 2664 2631
+ 2664 0
= 2703 2704
* 2630 0
* 0 2630
= 2706 2707
spec 72 426 518
spec 2708 0 2709
refl 2702
law 2711
subst 2705 431 2657 2710 2712
+ 0 2631
= 2700 2714
= 431 2657
spec 72 224 518
spec 2716 0 2717
refl 2699
law 2719
subst 2715 433 2656 2718 2720
subst 2701 2702 2662 2713 2721
* 2696 0
+ 431 2706
= 2723 2724
+ 2630 8
* 2726 0
+ 2706 65
= 2727 2728
all 2729
spec 86 224 518
spec 2730 426 2731
spec 2725 0 2732
subst 2698 2699 2662 2722 2733
= 2640 70
+ 2630 0
+ 0 2630
= 2736 2737
spec 18 426 518
spec 2738 224 2739
refl 2637
law 2741
subst 2735 427 2694 2740 2742
subst 2693 2695 2662 2734 2743
subst 2692 2637 2662 2744 2653
subst 2643 2680 2663 2690 2745
subst 2643 2663 2660 2679 2746
subst 2661 2638 2660 2747 2653
+ 2657 128
+ 2656 113
+ 2749 2750
+ 2665 224
+ 2664 128
+ 2752 2753
= 2754 0
+ 2656 2658
+ 2657 2756
+ 2665 2704
= 2758 2669
v n8
* 20 2760
+ 2761 11
+ 2761 0
+ 8 2763
= 2762 2764
all 2765
spec 37 2657 518
spec 2766 2656 2767
spec 2759 2658 2768
+ 128 2750
+ 2657 2770
+ 224 2753
+ 2665 2772
= 2773 2668
= 2772 0
+ 2656 429
+ 2664 2641
= 2777 2704
refl 2776
law 2779
subst 2778 429 2658 2687 2780
+ 224 2704
+ 2664 2683
= 2782 2783
+ 426 11
+ 426 0
+ 8 2786
= 2785 2787
all 2788
spec 37 128 518
spec 2789 2656 2790
spec 2784 113 2791
subst 2775 2776 2756 2781 2792
refl 2771
law 2794
subst 2774 2770 2756 2793 2795
+ 2752 0
+ 2665 2683
= 2797 2798
+ 2761 8
+ 2800 0
= 2801 2762
all 2802
spec 26 2657 518
spec 2803 128 2804
spec 2799 2750 2805
subst 2755 2771 2757 2796 2806
subst 2755 2757 2660 2769 2807
+ 2749 434
+ 2752 2634
= 2810 2797
+ 0 128
= 2634 2812
refl 434
law 2814
subst 2813 433 2656 2718 2815
refl 2809
law 2817
subst 2811 434 2750 2816 2818
+ 0 2634
= 2635 2820
= 2632 2684
refl 432
law 2823
subst 2822 431 2657 2710 2824
refl 435
law 2826
subst 2821 432 2749 2825 2827
subst 2636 2809 2751 2819 2828
subst 2636 2751 2660 2808 2829
subst 2636 2660 2638 2748 2830
subst 2636 2638 416 2655 2831
intro 2832
intro 2833
gen 2834
gen 2835
gen 2836
gen 2837
gen 2838
gen 2839
gen 2840
mp 445 2629 2841
intro 2842
* 224 8
+ 2844 128
* 426 2845
= 2846 0
* 409 0
+ 2848 411
* 426 224
* 2850 8
* 426 128
+ 2851 2852
= 2853 0
+ 76 411
+ 149 2852
= 2856 305
refl 2855
law 2858
subst 2857 411 8 518 2859
+ 70 2852
= 2853 2861
refl 2849
law 2863
subst 2862 409 20 518 2864
subst 2854 2855 416 2860 2865
* 128 224
* 0 2867
* 113 224
+ 2868 2869
= 0 2853
+ 2868 411
* 224 426
* 8 2873
+ 2874 2852
+ 2874 0
= 2875 2876
spec 2716 113 2717
refl 2872
law 2879
subst 2877 411 2869 2878 2880
+ 0 2852
= 2853 2882
= 2851 0
* 2867 0
* 2873 8
= 2886 0
* 128 2656
* 224 2664
= 2889 0
* 0 128
* 2891 224
* 8 224
* 2893 0
* 8 433
= 2894 2895
spec 92 0 518
spec 91 128 2897
spec 2896 224 2898
* 413 224
* 2844 426
= 2901 2657
= 433 2656
spec 72 128 518
spec 2903 0 2904
refl 2900
law 2906
subst 2902 413 2891 2905 2907
= 0 2901
* 2844 0
* 224 65
= 2910 2911
* 2633 0
* 426 65
= 2913 2914
all 2915
spec 92 128 518
spec 2916 0 2917
spec 2912 224 2918
subst 2909 2900 2888 2919 2907
subst 2890 2900 2892 2908 2920
subst 2890 2892 2868 2899 2921
* 128 433
* 224 2633
= 2924 433
refl 2923
law 2926
subst 2925 433 2656 2718 2927
* 2873 0
* 224 431
= 2929 2930
spec 2916 224 2917
spec 2931 0 2932
subst 2887 2923 2888 2928 2933
subst 2887 2888 2868 2922 2934
= 2851 70
spec 2716 128 2717
refl 2848
law 2938
subst 2936 409 2867 2937 2939
subst 2884 2885 2868 2935 2940
subst 2883 2848 2868 2941 2864
subst 2854 2872 2870 2881 2942
subst 2871 2849 2870 2943 2864
+ 2891 113
* 224 2945
+ 2893 128
* 426 2947
= 2948 0
* 224 2891
+ 2950 411
* 426 2893
+ 2952 2852
= 2953 0
= 2953 2882
= 2952 0
* 0 409
* 8 2850
= 2958 65
refl 2957
law 2960
subst 2959 409 2867 2937 2961
* 2656 128
* 2664 0
* 8 431
= 2964 2965
spec 91 224 2897
spec 2966 128 2967
* 433 128
* 2633 224
= 2970 2656
refl 2969
law 2972
subst 2971 433 2656 2718 2973
= 0 2970
* 2631 0
* 2630 65
= 2976 2977
all 2978
spec 92 224 518
spec 2979 0 2980
spec 2915 128 2981
subst 2975 2969 2950 2982 2973
subst 2956 2969 2963 2974 2983
subst 2956 2963 2957 2968 2984
subst 2956 2957 2868 2962 2985
refl 2951
law 2987
subst 2955 2950 2868 2986 2988
subst 2954 2872 2870 2881 2989
+ 2893 0
* 426 2991
+ 2952 431
= 2992 2993
* 2630 11
+ 2631 2706
= 2995 2996
all 2997
spec 80 224 518
spec 2998 2891 2999
spec 2994 113 3000
subst 2949 2951 2870 2990 3001
= 2846 431
= 2845 2812
refl 414
law 3005
subst 3004 413 2891 2905 3006
refl 415
law 3008
subst 3003 414 2945 3007 3009
subst 2847 2946 2870 3002 3010
subst 2847 2870 2849 2944 3011
subst 2847 2849 416 2866 3012
intro 3013
intro 3014
gen 3015
gen 3016
gen 3017
gen 3018
gen 3019
gen 3020
mp 425 2843 3021
intro 3022
= 251 0
* 8 20
* 20 113
= 3026 76
refl 3025
law 3028
subst 3027 20 0 518 3029
* 0 113
= 251 3031
refl 291
law 3033
subst 3032 113 8 518 3034
subst 3024 3025 65 3030 3035
intro 3036
intro 3037
gen 3038
gen 3039
gen 3040
gen 3041
mp 408 3023 3042
intro 3043
+ 925 8
= 0 3045
= 3045 0
spec 6 0 518
= 3045 16
spec 55 20 518
refl 396
law 3051
subst 3049 395 1 3050 3052
subst 3047 5 0 3048 3053
subst 3046 396 0 3054 3052
subst 268 0 396 3055 518
intro 3056
gen 3057
gen 3058
gen 3059
mp 401 3044 3060
intro 3061
+ 0 57
spec 18 0 518
spec 17 57 3064
+ 8 57
= 0 3066
= 3066 0
s 2
s 1338
= 3070 185
refl 3069
law 3072
subst 3071 2 0 1366 3073
addS 0 1
law 3075
subst 3068 3069 185 3074 3076
refl 3063
law 3078
subst 3067 3063 185 3077 3079
subst 2602 3063 208 3065 3080
gen 3081
mp 394 3062 3082
intro 3083
= 429 0
+ 8 20
+ 20 113
= 3087 28
refl 3086
law 3089
subst 3088 20 0 518 3090
+ 0 113
= 429 3092
refl 385
law 3094
subst 3093 113 8 518 3095
subst 3085 3086 11 3091 3096
intro 3097
intro 3098
gen 3099
gen 3100
gen 3101
gen 3102
mp 392 3084 3103
intro 3104
imp 196 95
spec 220 0 518
spec 219 8 3107
mp 3106 3108 518
mp 178 518 3109
intro 3110
dne 3111
intro 3112
gen 3113
gen 3114
mp 384 3105 3115
intro 3116
= 1 20
imp 1613 95
imp 212 3119
spec 181 1 518
spec 3120 20 3121
spec 2596 20 2597
imp 103 2594
spec 167 1 518
spec 3124 0 3125
spec 103 0 518
mp 103 3126 3127
mp 2594 3123 3128
mp 326 518 518
intro 3130
intro 3131
mp 330 518 3132
intro 3133
dne 3134
mp 326 3129 3135
mp 286 3122 3136
refl 20
law 3138
subst 356 20 1 518 3139
mp 3118 3137 3140
intro 3141
dne 3142
intro 3143
mp 357 518 3144
mp 326 518 3135
spec 360 8 518
mp 328 518 518
intro 3148
intro 3149
mp 330 518 3150
intro 3151
dne 3152
mp 328 3147 3153
intro 3154
mp 362 3146 3155
intro 3156
intro 3157
mp 366 3145 3158
intro 3159
intro 3160
gen 3161
gen 3162
gen 3163
gen 3164
mp 380 3117 3165
intro 3166
imp 280 95
= 246 128
imp 3169 95
all 3170
imp 3171 95
imp 3172 346
imp 3173 95
= 161 128
imp 3175 95
all 3176
imp 3177 95
+ 413 20
= 3179 224
imp 3180 95
all 3181
imp 3182 95
imp 3183 95
imp 3178 3184
imp 3185 95
= 113 20
imp 250 3181
imp 3188 95
imp 3187 95
imp 105 3190
= 223 224
imp 3192 95
all 3193
imp 3194 95
+ 261 113
= 3196 224
imp 3197 95
imp 3195 3198
imp 3199 95
+ 225 0
= 3201 426
imp 3202 95
all 3203
imp 3204 95
* 224 20
+ 3206 128
= 3207 426
imp 3208 95
imp 3205 3209
imp 3210 95
= 10 426
imp 3212 95
all 3213
imp 3214 95
+ 2844 0
= 3216 426
imp 3217 95
imp 3215 3218
imp 3219 95
= 128 0
imp 3221 95
imp 40 3222
imp 3223 95
imp 3220 3224
imp 3211 3225
s 426
+ 3227 0
= 3228 2630
imp 3229 95
all 3230
imp 3231 95
* 426 113
+ 3233 224
= 3234 2630
imp 3235 95
imp 3232 3236
imp 3237 95
= 10 2630
imp 3239 95
all 3240
imp 3241 95
+ 2633 0
= 3243 2630
imp 3244 95
imp 3242 3245
imp 3246 95
= 224 0
imp 3248 95
imp 267 3249
imp 3250 95
imp 3247 3251
imp 3238 3252
all 3253
= 246 2760
imp 3255 95
all 3256
imp 3257 95
* 2630 128
+ 3259 20
= 3260 2760
imp 3261 95
imp 3258 3262
imp 3263 95
= 10 2760
imp 3265 95
all 3266
imp 3267 95
+ 2631 0
= 3269 2760
imp 3270 95
imp 3268 3271
imp 3272 95
= 128 8
imp 3274 269
imp 3275 95
imp 3273 3276
imp 3264 3277
all 3278
all 3279
v n9
= 246 3281
imp 3282 95
all 3283
imp 3284 95
* 2760 113
+ 3286 20
= 3287 3281
imp 3288 95
imp 3285 3289
imp 3290 95
= 10 3281
imp 3292 95
all 3293
imp 3294 95
* 2760 8
+ 3296 0
= 3297 3281
imp 3298 95
imp 3295 3299
imp 3300 95
imp 3301 271
imp 3291 3302
all 3303
all 3304
all 3305
v n10
= 252 3307
imp 3308 95
imp 250 3309
imp 3310 95
= 262 3307
imp 3312 95
imp 260 3313
imp 3314 95
imp 3315 271
imp 3311 3316
all 3317
all 3318
all 3319
all 3320
spec 278 224 518
spec 3321 128 3322
spec 3306 8 3323
spec 3280 113 3324
spec 3254 0 3325
spec 3226 20 3326
mp 3200 3327 518
mp 3189 3328 518
mp 3187 518 518
intro 3330
intro 3331
mp 3191 3329 3332
intro 3333
dne 3334
intro 3335
mp 250 518 518
mp 3180 3337 518
intro 3338
mp 3189 3336 3339
mp 3187 518 3340
intro 3341
gen 3342
mp 3182 518 3343
intro 3344
dne 3345
intro 3346
mp 3183 518 518
intro 3348
intro 3349
mp 3185 518 3350
intro 3351
dne 3352
mp 3183 3347 3353
intro 3354
mp 3178 518 518
intro 3356
intro 3357
mp 3185 518 3358
intro 3359
dne 3360
mp 3178 3355 3361
intro 3362
= 8 128
imp 628 3364
imp 2114 3186
imp 3366 95
imp 3365 3367
mp 3366 518 518
intro 3369
intro 3370
mp 3368 518 3371
intro 3372
dne 3373
= 1 113
imp 3375 95
= 5 128
imp 3377 95
all 3378
imp 3379 95
imp 3119 212
imp 103 3381
spec 202 1 518
spec 3382 113 3383
spec 103 113 518
mp 3380 3384 3385
subst 183 1 113 518 1644
mp 628 518 3387
intro 3388
mp 3376 3386 3389
mp 2114 3374 3390
mp 3186 3363 3391
intro 3392
mp 3172 518 518
mp 345 3394 518
intro 3395
mp 3174 3393 3396
mp 40 518 3397
intro 3398
gen 3399
mp 347 518 3400
intro 3401
dne 3402
intro 3403
mp 348 518 518
intro 3405
intro 3406
mp 350 518 3407
intro 3408
dne 3409
mp 348 3404 3410
intro 3411
mp 342 518 518
intro 3413
intro 3414
mp 350 518 3415
intro 3416
dne 3417
mp 342 3412 3418
intro 3419
mp 352 518 518
intro 3421
intro 3422
mp 354 518 3423
intro 3424
dne 3425
imp 3118 95
= 5 113
imp 3428 95
all 3429
imp 3430 95
spec 3382 20 3383
spec 103 20 518
mp 3431 3432 3433
subst 183 1 20 518 1644
mp 280 518 3435
intro 3436
mp 3427 3434 3437
mp 286 3426 3438
mp 351 3420 3439
mp 105 518 3440
intro 3441
mp 357 518 518
intro 3443
intro 3444
mp 368 518 3445
intro 3446
dne 3447
mp 280 3448 518
refl 0
law 3450
subst 479 0 113 3449 3451
mp 338 518 518
intro 3453
intro 3454
mp 354 518 3455
intro 3456
dne 3457
mp 280 3458 518
subst 268 113 0 3452 3459
mp 105 518 3460
intro 3461
mp 3168 3442 3462
intro 3463
dne 3464
intro 3465
intro 3466
gen 3467
gen 3468
gen 3469
gen 3470
mp 375 3167 3471
intro 3472
mp 282 518 3144
spec 297 0 518
mp 331 3475 518
intro 3476
intro 3477
mp 300 3474 3478
intro 3479
intro 3480
gen 3481
gen 3482
gen 3483
gen 3484
mp 336 3473 3485
intro 3486
mp 300 518 518
intro 3488
intro 3489
mp 302 518 3490
intro 3491
dne 3492
mp 286 3493 3438
= 148 224
imp 3495 95
imp 260 3496
imp 3497 95
imp 3498 95
all 3499
imp 628 281
imp 3500 95
imp 2114 3502
imp 3503 95
imp 3501 3504
mp 3503 518 518
intro 3506
intro 3507
mp 3505 518 3508
intro 3509
dne 3510
mp 2114 3511 3390
imp 3187 179
= 161 224
imp 3514 95
all 3515
imp 3516 95
+ 251 8
= 3518 224
imp 3519 95
imp 3517 3520
imp 3521 95
= 246 426
imp 3523 95
all 3524
imp 3525 95
+ 409 20
= 3527 426
imp 3528 95
imp 3526 3529
imp 3530 95
+ 411 0
= 3532 426
imp 3533 95
imp 3215 3534
imp 3535 95
= 128 113
imp 3537 269
imp 3538 95
imp 3536 3539
imp 3531 3540
= 223 2630
imp 3542 95
all 3543
imp 3544 95
+ 2850 113
= 3546 2630
imp 3547 95
imp 3545 3548
imp 3549 95
= 224 8
imp 1312 95
imp 3551 3552
imp 3553 95
imp 3247 3554
imp 3550 3555
all 3556
* 2630 426
+ 3558 20
= 3559 2760
imp 3560 95
imp 3258 3561
imp 3562 95
= 426 8
imp 3564 269
imp 3565 95
imp 3273 3566
imp 3563 3567
all 3568
all 3569
spec 3306 113 3323
spec 3570 8 3571
spec 3557 20 3572
spec 3541 0 3573
mp 3522 3574 518
mp 3498 3575 518
mp 3513 3576 3332
intro 3577
dne 3578
intro 3579
mp 3495 518 518
intro 3581
intro 3582
mp 3497 518 3583
intro 3584
dne 3585
mp 3495 3580 3586
intro 3587
mp 260 518 518
intro 3589
intro 3590
mp 3497 518 3591
intro 3592
dne 3593
mp 260 3588 3594
intro 3595
mp 3498 3596 518
mp 3187 518 3597
intro 3598
gen 3599
mp 3500 3512 3600
intro 3601
dne 3602
intro 3603
mp 293 518 518
intro 3605
intro 3606
mp 295 518 3607
intro 3608
dne 3609
mp 293 3604 3610
intro 3611
mp 290 518 518
intro 3613
intro 3614
mp 295 518 3615
intro 3616
dne 3617
mp 290 3612 3618
intro 3619
mp 296 3620 518
mp 40 518 3621
intro 3622
gen 3623
mp 298 3494 3624
intro 3625
dne 3626
mp 105 518 3627
intro 3628
mp 304 518 518
intro 3630
intro 3631
mp 315 518 3632
intro 3633
dne 3634
mp 280 3635 518
subst 479 0 1 3636 3451
mp 282 518 518
intro 3638
intro 3639
mp 302 518 3640
intro 3641
dne 3642
mp 280 3643 518
subst 268 1 0 3637 3644
mp 105 518 3645
intro 3646
mp 3168 3629 3647
intro 3648
dne 3649
intro 3650
intro 3651
gen 3652
gen 3653
gen 3654
gen 3655
mp 322 3487 3656
intro 3657
= 224 185
imp 3659 95
all 3660
= 208 224
imp 3662 95
all 3663
imp 3664 95
spec 213 128 518
= 208 222
imp 3667 95
all 3668
imp 3669 95
= 223 8
imp 3671 95
all 3672
imp 3673 95
imp 3674 212
imp 3670 3675
spec 2174 160 2175
spec 3676 128 3677
spec 3124 20 3125
mp 3431 3679 3433
mp 2169 3678 3680
intro 3337
intro 3682
mp 255 518 3683
intro 3684
dne 3685
mp 250 3681 3686
mp 3665 3666 3687
= 128 20
imp 267 95
imp 3689 3690
imp 3691 95
= 223 9
imp 3693 95
all 3694
imp 3695 95
* 185 128
+ 3697 113
= 3698 426
imp 3699 95
imp 3696 3700
imp 3701 95
* 185 20
+ 3703 8
= 3704 426
imp 3705 95
imp 165 3706
imp 3707 95
= 114 224
imp 3709 95
all 3710
imp 3711 95
= 2683 113
imp 3713 95
all 3714
imp 3715 95
= 2786 8
imp 3717 95
all 3718
imp 3719 95
= 11 426
imp 3721 95
all 3722
imp 3723 95
imp 3724 3248
imp 3720 3725
spec 206 128 518
spec 3726 20 3727
= 246 160
imp 3729 95
all 3730
imp 3731 95
* 9 113
+ 3733 20
= 3734 2630
+ 64 128
= 3736 2630
= 11 128
imp 3738 95
all 3739
imp 3740 95
imp 3737 3741
imp 3735 3742
imp 3732 3743
= 223 245
imp 3745 95
all 3746
imp 3747 95
* 160 8
+ 3749 113
= 3750 2760
* 160 0
+ 3752 224
= 3753 2760
imp 3754 196
imp 3751 3755
imp 3748 3756
all 3757
= 3201 222
imp 3759 95
all 3760
imp 3761 95
* 245 8
+ 3763 128
= 3764 3281
* 245 0
+ 3766 20
= 3767 3281
imp 3768 196
imp 3765 3769
imp 3762 3770
all 3771
all 3772
= 231 3307
= 234 3307
imp 3775 196
imp 3774 3776
imp 229 3777
all 3778
all 3779
all 3780
v n11
= 231 3782
= 234 3782
imp 3784 196
imp 3783 3785
imp 229 3786
all 3787
all 3788
all 3789
all 3790
spec 243 426 518
spec 3791 0 3792
spec 3781 8 3793
spec 3773 113 3794
spec 3758 20 3795
spec 3744 128 3796
mp 165 3797 518
mp 3705 3798 518
mp 3699 3799 518
mp 3716 3728 3800
= 3201 160
imp 3802 95
all 3803
imp 3804 95
* 9 224
+ 3806 128
= 3807 2630
+ 64 20
= 3809 2630
imp 3810 3724
imp 3808 3811
imp 3805 3812
= 3228 245
imp 3814 95
all 3815
imp 3816 95
+ 3749 224
= 3818 2760
+ 3752 113
= 3820 2760
imp 3821 196
imp 3819 3822
imp 3817 3823
all 3824
s 2630
+ 3826 0
= 3827 222
imp 3828 95
all 3829
imp 3830 95
+ 3763 426
= 3832 3281
imp 3833 3769
imp 3831 3834
all 3835
all 3836
spec 3781 113 3793
spec 3837 8 3838
spec 3825 128 3839
spec 3813 20 3840
mp 3696 3841 518
mp 3699 3842 518
mp 3705 3843 518
mp 3712 3801 3844
mp 3689 518 3845
+ 3697 8
= 3698 3847
= 2812 45
imp 3849 3689
= 2684 16
imp 3851 3551
all 3852
spec 49 113 518
spec 3853 8 3854
spec 3850 3697 3855
= 3807 0
= 2630 0
= 3734 3809
= 0 224
refl 128
law 3861
subst 3860 128 20 3845 3862
refl 3704
law 3864
subst 3859 20 128 3863 3865
= 0 3734
subst 3867 3704 426 518 3865
subst 3858 3704 3847 3866 3868
subst 3857 426 3847 3869 518
mp 3848 3856 3870
mp 267 3846 3871
intro 3872
intro 3873
mp 3705 518 518
intro 3875
intro 3876
mp 3707 518 3877
intro 3878
dne 3879
mp 3705 3874 3880
intro 3881
mp 165 518 518
intro 3883
intro 3884
mp 3707 518 3885
intro 3886
dne 3887
mp 165 3882 3888
intro 3889
+ 3031 20
= 3891 2630
imp 3892 95
imp 2152 3893
imp 3894 95
subst 3895 224 185 518 518
mp 3708 3890 3896
intro 3897
mp 3699 518 518
intro 3899
intro 3900
mp 3701 518 3901
intro 3902
dne 3903
mp 3699 3898 3904
intro 3905
mp 3696 518 518
intro 3907
intro 3908
mp 3701 518 3909
intro 3910
dne 3911
mp 3696 3906 3912
intro 3913
= 3201 8
imp 3915 95
all 3916
imp 3917 95
+ 2656 128
= 3919 2630
imp 3920 95
imp 3918 3921
imp 3922 95
subst 3923 224 185 518 518
mp 3702 3914 3924
mp 3692 518 3925
intro 3926
gen 3927
mp 3661 3688 3928
intro 3929
dne 3930
intro 3931
intro 3932
gen 3933
gen 3934
gen 3935
gen 3936
gen 3937
gen 3938
mp 279 3658 3939
intro 3940
* 225 20
+ 3942 128
s 3943
+ 3944 0
= 3945 3943
imp 3946 95
all 3947
imp 3948 95
spec 173 231 518
* 225 8
+ 3951 113
+ 3952 0
= 3953 3943
imp 3954 95
all 3955
imp 3956 95
= 3945 3952
imp 3958 95
all 3959
imp 3960 95
* 3227 113
+ 3962 224
s 3963
+ 3964 0
* 3227 20
+ 3966 128
= 3965 3967
imp 3968 95
all 3969
imp 3970 95
+ 3967 0
= 3972 8
imp 3973 95
all 3974
imp 3975 95
= 3965 8
imp 3977 95
all 3978
imp 3979 95
imp 3976 3980
imp 3971 3981
* 3826 128
+ 3983 426
s 3984
+ 3985 0
= 3986 20
imp 3987 95
all 3988
imp 3989 95
= 3986 8
imp 3991 95
all 3992
imp 3993 95
imp 109 3994
imp 3990 3995
all 3996
s 231
spec 126 3998 518
spec 3997 234 3999
spec 3982 231 4000
+ 3942 225
+ 4002 0
= 4003 3952
imp 4004 95
all 4005
imp 4006 95
= 3945 4002
imp 4008 95
all 4009
imp 4010 95
+ 3962 3227
= 3965 4012
imp 4013 95
all 4014
imp 4015 95
+ 4012 0
= 4017 8
imp 4018 95
all 4019
imp 4020 95
imp 4021 3980
imp 4016 4022
+ 230 222
spec 3997 4024 3999
spec 4023 234 4025
+ 3942 222
+ 4027 0
= 4028 4002
imp 4029 95
all 4030
imp 4031 95
= 3945 4027
imp 4033 95
all 4034
imp 4035 95
+ 3962 225
= 3965 4037
imp 4038 95
all 4039
imp 4040 95
+ 4037 0
= 4042 8
imp 4043 95
all 4044
imp 4045 95
imp 4046 3980
imp 4041 4047
+ 230 245
spec 3997 4049 3999
spec 4048 4024 4050
= 3998 4049
= 3944 0
imp 4053 3980
spec 111 3998 518
spec 4054 4049 4055
= 0 4027
addS 230 113
law 4058
refl 4049
law 4060
subst 4057 4049 3998 4059 4061
mp 4052 4056 4062
mp 4036 4051 4063
+ 3942 0
= 4065 3942
imp 4066 95
all 4067
imp 4068 95
+ 3962 0
= 4070 3962
imp 4071 95
all 4072
imp 4073 95
+ 3962 8
= 4042 4075
imp 4076 95
all 4077
imp 4078 95
imp 3918 4079
imp 4074 4080
+ 3983 0
= 4082 3983
imp 4083 95
all 4084
imp 4085 95
+ 3983 20
+ 4087 0
+ 3983 8
= 4088 4089
imp 4090 95
all 4091
imp 4092 95
imp 109 4093
imp 4086 4094
all 4095
s 2760
* 4097 224
+ 4098 0
= 4099 113
imp 4100 95
all 4101
imp 4102 95
+ 4098 20
+ 4104 0
= 4105 136
imp 4106 95
all 4107
imp 4108 95
imp 109 4109
imp 4103 4110
all 4111
all 4112
spec 145 230 518
spec 4113 230 4114
spec 4096 245 4115
spec 4081 222 4116
spec 98 230 518
mp 4069 4117 4118
mp 229 4119 518
mp 4032 4064 4120
mp 4011 4026 4121
+ 3951 0
= 4123 3952
imp 4124 95
all 4125
imp 4126 95
= 4003 3951
imp 4128 95
all 4129
imp 4130 95
= 4017 3966
imp 4132 95
all 4133
imp 4134 95
+ 3966 0
= 4136 8
imp 4137 95
all 4138
imp 4139 95
imp 4140 4021
imp 4135 4141
+ 3983 3826
+ 4143 0
= 4144 20
imp 4145 95
all 4146
imp 4147 95
= 4144 8
imp 4149 95
all 4150
imp 4151 95
imp 109 4152
imp 4148 4153
all 4154
spec 126 4024 518
spec 4155 233 4156
spec 4142 234 4157
* 225 160
+ 4159 0
= 4160 3951
imp 4161 95
all 4162
imp 4163 95
= 4003 4159
imp 4165 95
all 4166
imp 4167 95
* 3227 245
= 4017 4169
imp 4170 95
all 4171
imp 4172 95
+ 4169 0
= 4174 8
imp 4175 95
all 4176
imp 4177 95
imp 4178 4021
imp 4173 4179
* 222 9
spec 4155 4181 4156
spec 4180 233 4182
= 4024 4181
= 4002 0
imp 4185 4021
spec 111 4024 518
spec 4186 4181 4187
= 0 4159
mulS 222 8
law 4190
refl 4181
law 4192
subst 4189 4181 4024 4191 4193
mp 4184 4188 4194
mp 4168 4183 4195
= 3201 225
imp 4197 95
all 4198
imp 4199 95
= 3228 3227
imp 4201 95
all 4202
imp 4203 95
* 3227 8
= 4174 4205
imp 4206 95
all 4207
imp 4208 95
imp 2152 4209
imp 4204 4210
= 3827 3826
imp 4212 95
all 4213
imp 4214 95
* 3826 20
+ 4216 0
* 3826 8
= 4217 4218
imp 4219 95
all 4220
imp 4221 95
imp 109 4222
imp 4215 4223
all 4224
+ 4097 0
= 4226 113
imp 4227 95
all 4228
imp 4229 95
* 4097 20
+ 4231 0
= 4232 149
imp 4233 95
all 4234
imp 4235 95
imp 109 4236
imp 4230 4237
all 4238
all 4239
spec 158 222 518
spec 4240 222 4241
spec 4225 9 4242
spec 4211 0 4243
spec 98 222 518
mp 4200 4244 4245
mp 178 4246 518
mp 4164 4196 4247
mp 4131 4158 4248
= 234 234
spec 4125 20 518
refl 234
law 4252
mp 4250 4251 4253
intro 4254
mp 4127 4249 4255
mp 4007 4122 4256
mp 3961 4001 4257
= 234 231
= 3952 0
imp 4260 3976
spec 111 234 518
spec 4261 231 4262
= 0 3943
refl 231
law 4265
subst 4264 231 224 518 4266
subst 4260 224 231 4267 518
mp 4259 4263 4268
mp 3957 4258 4269
mp 3949 3950 4270
intro 4271
mp 178 4272 3109
intro 4273
dne 4274
intro 4275
intro 4276
intro 4277
gen 4278
gen 4279
gen 4280
gen 4281
gen 4282
gen 4283
mp 244 3941 4284
intro 4285
imp 479 95
spec 202 0 518
spec 201 8 4288
imp 122 95
imp 4290 812
spec 198 8 518
spec 4291 0 4292
mp 192 4293 518
mp 196 4289 4294
imp 268 122
spec 111 8 518
spec 4296 0 4297
subst 479 0 8 518 3451
mp 105 4298 4299
mp 109 518 4300
intro 4301
mp 4287 4295 4302
intro 4303
gen 4304
gen 4305
mp 221 4286 4306
intro 4307
spec 190 0 518
spec 3120 0 3121
mp 212 4310 518
subst 479 0 1 518 3451
mp 1613 4311 4312
intro 4313
mp 184 4309 4314
intro 4315
gen 4316
mp 214 4308 4317
intro 4318
= 161 20
imp 4320 95
all 4321
imp 4322 95
spec 173 8 518
= 246 20
imp 4325 95
all 4326
imp 4327 95
imp 109 2152
imp 4328 4329
= 223 20
imp 4331 95
all 4332
imp 4333 95
imp 109 3674
imp 4334 4335
all 4336
spec 126 9 518
spec 4337 0 4338
spec 4330 8 4339
imp 269 2152
imp 122 4341
spec 202 8 518
spec 4342 0 4343
mp 109 4344 518
mp 179 4345 518
mp 178 4340 4346
mp 196 4347 518
mp 4323 4324 4348
intro 4349
dne 4350
intro 4351
intro 4352
gen 4353
gen 4354
mp 207 4319 4355
intro 4356
mp 184 4309 518
= 223 113
imp 4359 95
all 4360
imp 4361 95
spec 4360 0 518
+ 222 8
= 4364 0
= 0 134
refl 136
law 4367
subst 4366 136 20 518 4368
subst 356 20 136 4369 3139
= 4364 129
refl 8
law 4372
subst 512 8 185 518 4373
+ 57 3092
+ 113 185
+ 128 9
= 0 4377
= 4377 0
+ 113 208
+ 128 895
= 4381 0
+ 57 114
+ 128 8
+ 57 4384
= 4385 208
= 129 2812
spec 18 113 518
spec 4387 0 4388
refl 4383
law 4390
subst 4386 114 3092 4389 4391
+ 128 208
+ 57 129
= 4393 4394
+ 224 11
+ 8 2683
= 4396 4397
all 4398
spec 37 113 518
spec 4399 57 4400
spec 4395 0 4401
subst 4382 4383 4375 4392 4402
= 4377 129
refl 4376
law 4405
subst 4404 185 208 3081 4406
subst 4379 4380 4375 4403 4407
subst 4378 4376 4375 4408 4406
+ 1592 0
+ 57 128
+ 4411 8
= 4412 0
+ 4411 0
= 4414 4394
+ 895 0
+ 57 11
= 4416 4417
all 4418
spec 26 57 518
spec 4419 113 4420
spec 4415 0 4421
subst 4413 4383 4375 4392 4422
= 4364 16
= 222 0
+ 113 57
spec 4387 57 4388
+ 128 57
= 0 4428
= 4428 0
+ 113 1
s 4431
+ 128 1
s 4433
= 4434 185
add0 113
law 4436
refl 4432
law 4438
subst 4435 4431 113 4437 4439
addS 113 1
law 4441
subst 4430 4432 245 4440 4442
refl 4426
law 4444
subst 4429 4426 245 4443 4445
subst 4425 4426 1592 4427 4446
refl 246
law 4448
subst 4424 245 1592 4447 4449
subst 4365 4410 4375 4423 4450
subst 4365 4375 4376 4409 4451
subst 4371 185 8 4374 4452
subst 4365 136 20 4370 4453
mp 4325 4363 4454
intro 4455
mp 4362 518 4456
intro 4457
gen 4458
mp 188 4358 4459
intro 4460
dne 4461
mp 4328 518 4462
intro 4463
= 113 114
= 0 4431
+ 20 1
add0 20
law 4468
refl 4467
law 4470
subst 4466 4467 20 4469 4471
subst 4465 1 0 4312 4472
subst 1312 28 8 518 4473
mp 40 518 4474
intro 4475
dne 4476
mp 4328 518 4477
intro 4478
mp 184 4464 4479
intro 4480
dne 4481
mp 4328 518 4482
intro 4483
gen 4484
mp 108 518 4485
intro 4486
dne 4487
intro 4488
intro 4489
gen 4490
gen 4491
mp 203 4357 4492
intro 4493
= 11 160
imp 4495 95
all 4496
imp 4497 95
imp 381 4498
all 4499
imp 198 4500
all 4501
imp 103 95
imp 4503 826
all 4504
ind 198
mp 103 518 3127
intro 4507
dne 4508
intro 4509
gen 4510
mp 4505 4506 4511
= 28 245
imp 4513 95
all 4514
imp 4515 95
= 11 222
imp 4517 95
all 4518
imp 4519 95
spec 167 0 518
spec 166 20 4521
= 129 8
imp 4523 95
all 4524
imp 4525 95
imp 4526 95
imp 4527 3741
spec 4528 0 518
imp 4526 3696
spec 167 20 518
spec 4530 0 4531
mp 122 4532 518
subst 3674 185 8 4374 4533
mp 4328 518 4534
intro 4535
mp 4290 4529 4536
mp 812 4522 4537
subst 4520 185 8 4374 4538
mp 4516 518 4539
intro 4540
gen 4541
mp 188 4358 4542
intro 4543
dne 4544
mp 4498 518 4545
intro 4546
= 11 245
imp 4548 95
all 4549
imp 4550 95
spec 103 9 518
subst 4551 1 0 4312 4552
mp 4498 518 4553
intro 4554
mp 184 4547 4555
intro 4556
dne 4557
intro 4558
gen 4559
intro 4560
gen 4561
mp 4502 4512 4562
mp 199 4494 4563
intro 4564
= 185 1
imp 4566 95
= 9 185
imp 4568 95
all 4569
imp 4570 95
imp 4567 4571
imp 190 4572
all 4573
imp 1638 95
= 1 185
imp 4576 95
all 4577
imp 4578 95
imp 4575 4579
ind 190
mp 1638 518 1644
intro 4582
dne 4583
intro 4584
mp 4580 4581 4585
= 185 185
spec 4569 0 518
mp 4587 4588 2606
intro 4589
intro 4590
intro 4591
gen 4592
mp 4574 4586 4593
mp 191 4565 4594
intro 4595
mp 178 4340 518
spec 111 0 518
spec 110 8 4598
subst 512 8 0 518 4373
mp 479 4599 4600
mp 196 4597 4601
mp 4323 4324 4602
intro 4603
intro 4604
gen 4605
gen 4606
mp 182 4596 4607
intro 4608
nz 0
law 4610
+ 8 185
= 4612 1338
+ 0 9
= 4614 2
= 9 1
imp 4615 4616
+ 0 160
= 4618 16
= 160 8
imp 4619 4620
all 4621
spec 49 185 518
spec 4622 1 4623
spec 4617 8 4624
+ 20 9
= 4626 0
+ 160 8
= 4628 0
= 0 4467
refl 1338
law 4631
subst 4630 1338 8 1340 4632
subst 4629 8 1338 4633 518
+ 57 16
= 0 4628
+ 1622 8
= 4637 0
+ 57 21
= 4639 208
= 28 45
spec 18 8 518
spec 4641 0 4642
refl 4417
law 4644
subst 4640 11 16 4643 4645
+ 1622 0
+ 57 28
= 4647 4648
spec 4419 8 4420
spec 4649 0 4650
subst 4638 4417 4635 4646 4651
= 4628 16
spec 4641 57 4642
+ 20 57
= 0 4655
= 4655 0
s 4467
= 4658 185
refl 3070
law 4660
subst 4659 1338 8 1340 4661
addS 8 1
law 4663
subst 4657 3070 9 4662 4664
refl 3066
law 4666
subst 4656 3066 9 4665 4667
subst 2183 3066 895 4654 4668
refl 10
law 4670
subst 4653 9 895 4669 4671
subst 4629 4416 4635 4652 4672
subst 4636 10 4635 4673 4671
+ 8 208
+ 20 895
= 4676 0
+ 20 208
= 4678 4648
+ 113 11
+ 8 114
= 4680 4681
all 4682
spec 37 8 518
spec 4683 57 4684
spec 4679 0 4685
subst 4677 4417 4635 4646 4686
= 4626 28
refl 4612
law 4689
subst 4688 185 208 3081 4690
subst 4627 4675 4635 4687 4691
subst 4627 4635 10 4674 4692
subst 4627 10 1338 4634 4693
mp 4613 4625 4694
mp 4566 4611 4695
mp 95 518 4696
intro 4697
gen 4698
mp 171 518 4699
intro 4700
dne 4701
intro 4702
gen 4703
mp 174 4609 4704
intro 4705
spec 3730 0 518
+ 245 8
= 4708 185
= 0 136
refl 28
law 4711
subst 4710 28 8 518 4712
subst 512 8 28 4713 4373
= 4708 0
+ 57 45
s 28
s 136
= 0 4718
= 4718 0
+ 45 57
+ 8 113
+ 4722 57
= 4723 0
+ 0 1622
= 4675 4417
spec 37 0 518
spec 36 57 4727
spec 4726 20 4728
+ 0 4655
+ 8 4426
= 4731 11
= 114 3092
spec 18 20 518
spec 4733 57 4734
refl 4730
law 4736
subst 4732 4655 1622 4735 4737
+ 4722 0
= 4739 4681
spec 26 0 518
spec 25 20 4741
spec 4740 57 4742
subst 4724 4730 4725 4738 4743
subst 4724 4725 4716 4729 4744
s 45
= 0 4723
+ 45 1
s 4748
+ 4722 1
s 4750
= 4751 185
add0 45
law 4753
refl 4749
law 4755
subst 4752 4748 45 4754 4756
addS 45 1
law 4758
subst 4724 4749 4746 4757 4759
refl 4721
law 4761
subst 4747 4721 4746 4760 4762
= 4718 185
spec 4733 0 4734
refl 4717
law 4766
subst 4764 28 45 4765 4767
subst 4720 4746 4721 4763 4768
subst 4720 4721 4716 4745 4769
subst 4719 4717 4716 4770 4767
+ 1592 8
= 4772 0
+ 57 136
= 4774 208
refl 4648
law 4776
subst 4775 28 45 4765 4777
= 4410 4383
spec 4419 20 4420
spec 4779 0 4780
subst 4773 4648 4716 4778 4781
= 4708 16
= 245 0
= 0 4426
= 4426 0
= 4432 185
refl 4658
law 4788
subst 4787 4467 20 4469 4789
addS 20 1
law 4791
subst 4786 4658 160 4790 4792
refl 4655
law 4794
subst 4785 4655 160 4793 4795
subst 4784 4655 1622 4735 4796
refl 161
law 4798
subst 4783 160 1622 4797 4799
subst 4715 4647 4716 4782 4800
subst 4715 4716 4717 4771 4801
subst 4709 28 8 4714 4802
mp 162 4707 4803
intro 4804
mp 3732 518 4805
intro 4806
gen 4807
mp 108 518 4808
intro 4809
dne 4810
intro 4811
gen 4812
gen 4813
mp 168 4706 4814
intro 4815
= 3532 147
imp 4817 95
all 4818
imp 4819 95
+ 2852 0
= 4821 411
imp 4822 95
all 4823
imp 4824 95
* 8 113
+ 4826 413
+ 411 4827
= 4828 147
spec 4823 4827 518
* 20 128
+ 4831 70
+ 2852 4832
= 4833 3031
+ 224 8
+ 426 20
= 0 4836
refl 4835
law 4838
subst 4837 4835 128 518 4839
subst 3860 128 4835 4840 3862
* 4836 8
+ 4831 4842
+ 2852 4843
* 4836 0
= 4844 4845
= 0 4384
refl 114
law 4848
subst 4847 114 20 518 4849
subst 356 20 114 4850 3139
= 4844 0
+ 4826 2869
+ 2656 4853
+ 70 4854
* 4835 114
* 4836 4384
= 0 4857
= 4857 0
+ 8 224
* 4860 3092
+ 20 426
+ 8 128
* 4862 4863
= 4864 0
+ 70 4826
+ 2656 2869
+ 4866 4867
+ 3025 4831
* 128 426
+ 2664 4870
+ 4869 4871
= 4872 0
+ 4826 4867
+ 70 4874
+ 4831 4871
+ 3025 4876
+ 3025 0
= 4877 4878
+ 4831 2704
+ 4831 0
+ 2664 4881
= 4880 4882
+ 2869 11
+ 2869 0
+ 8 4885
= 4884 4886
all 4887
spec 37 4826 518
spec 4888 2656 4889
spec 4883 2869 4890
refl 4875
law 4892
subst 4879 4874 4854 4891 4893
+ 4869 0
+ 3025 4881
= 4895 4896
+ 3026 8
+ 4898 0
+ 3026 11
= 4899 4900
all 4901
spec 26 70 518
spec 4902 4826 4903
spec 4897 4867 4904
subst 4873 4875 4855 4894 4905
* 8 3092
* 224 3092
+ 4907 4908
* 20 4863
* 426 4863
+ 4910 4911
= 4912 0
+ 4866 4908
+ 4869 4911
= 4915 4895
= 4911 0
+ 433 411
+ 2633 2852
= 4919 0
+ 2656 411
+ 2664 2852
= 4922 2704
refl 4921
law 4924
subst 4923 411 2869 2878 4925
= 4919 2882
refl 4918
law 4928
subst 4927 433 2656 2718 4929
subst 4920 4921 4867 4926 4930
* 426 11
+ 2633 431
= 4932 4933
spec 2998 0 2999
spec 4934 113 4935
subst 4917 4918 4867 4931 4936
refl 4914
law 4938
subst 4916 4908 4867 4937 4939
+ 0 4911
= 4912 4941
= 4910 0
+ 65 4826
+ 75 4831
+ 0 4831
= 4945 4946
spec 1974 0 1975
refl 4944
law 4949
subst 4947 65 70 4948 4950
* 113 11
+ 149 343
= 4952 4953
all 4954
spec 80 8 518
spec 4955 0 4956
spec 78 113 4957
subst 4943 4944 4866 4951 4958
refl 4909
law 4960
subst 4942 4907 4866 4959 4961
subst 4913 4914 4868 4940 4962
* 4862 0
+ 76 431
= 4964 4965
* 136 0
+ 343 65
= 4967 4968
all 4969
spec 86 8 518
spec 4970 224 4971
spec 4966 3092 4972
subst 4865 4909 4868 4963 4973
subst 4865 4868 4855 4906 4974
* 4860 114
* 4862 4384
= 4977 4964
refl 4976
law 4979
subst 4978 114 3092 4389 4980
* 0 4384
= 4857 4982
+ 0 426
= 2786 4984
spec 18 224 518
spec 4985 8 4986
refl 4856
law 4988
subst 4983 4835 4860 4987 4989
subst 4859 4976 4861 4981 4990
subst 4859 4861 4855 4975 4991
subst 4858 4856 4855 4992 4989
+ 2656 4826
+ 70 4994
+ 2869 4995
+ 2664 4831
+ 3025 4997
+ 4870 4998
= 4999 0
+ 2869 4994
+ 70 5001
+ 4870 4997
+ 3025 5003
= 5004 4878
= 5003 0
+ 2869 4826
+ 2656 5007
+ 4870 4831
+ 2664 5009
= 5010 2704
+ 4870 0
+ 0 4870
= 5012 5013
spec 18 2869 518
spec 5014 4826 5015
refl 5008
law 5017
subst 5011 5007 4853 5016 5018
+ 4870 2704
+ 2664 5012
= 5020 5021
* 224 2630
+ 5023 11
+ 5023 0
+ 8 5025
= 5024 5026
all 5027
spec 37 2869 518
spec 5028 2656 5029
spec 5022 4826 5030
subst 5006 5008 4854 5019 5031
refl 5002
law 5033
subst 5005 5001 4854 5032 5034
+ 4870 4878
+ 3025 5012
= 5036 5037
spec 5028 70 5029
spec 5038 4994 5039
subst 5000 5002 4855 5035 5040
* 4835 0
+ 4826 5042
+ 2869 5043
+ 4870 4843
= 5045 5012
= 4843 0
+ 70 2656
+ 4826 5048
+ 3025 2664
+ 4831 5050
= 5051 0
+ 4826 2656
+ 70 5053
+ 4831 2664
+ 3025 5055
= 5056 4878
= 4881 4946
spec 18 4826 518
spec 5058 2656 5059
refl 5054
law 5061
subst 5057 5053 4994 5060 5062
+ 4831 4878
= 5064 4896
spec 4888 70 4889
spec 5065 2656 5066
subst 5052 5054 4995 5063 5067
= 4843 4881
= 4842 0
* 4860 0
* 4862 8
= 5072 0
+ 65 433
+ 75 2633
= 5075 0
+ 70 433
+ 3025 2633
= 5078 4878
refl 5077
law 5080
subst 5079 433 2656 2718 5081
+ 0 2633
= 5075 5083
refl 5074
law 5085
subst 5084 65 70 4948 5086
subst 5076 5077 5048 5082 5087
spec 4966 0 4972
subst 5073 5074 5048 5088 5089
= 4842 70
refl 5042
law 5092
subst 5091 4835 4860 4987 5093
subst 5070 5071 5048 5090 5094
refl 5043
law 5096
subst 5069 5042 5048 5095 5097
subst 5047 5049 4995 5068 5098
refl 5044
law 5100
subst 5046 5043 4995 5099 5101
+ 0 4843
= 4844 5103
+ 411 5043
refl 5105
law 5106
subst 5104 411 2869 2878 5107
subst 4852 5044 4996 5102 5108
subst 4852 4996 4855 5041 5109
subst 4852 4855 4856 4993 5110
subst 4846 114 20 4851 5111
subst 4834 4835 128 4841 5112
mp 4829 4830 5113
intro 5114
mp 4825 518 5115
intro 5116
gen 5117
mp 117 518 5118
intro 5119
dne 5120
mp 4820 518 5121
intro 5122
gen 5123
mp 132 518 5124
intro 5125
dne 5126
intro 5127
intro 5128
gen 5129
gen 5130
gen 5131
gen 5132
mp 159 4816 5133
intro 5134
+ 224 113
+ 5136 0
= 5137 134
imp 5138 95
all 5139
imp 5140 95
+ 426 128
+ 5142 0
= 5143 5136
imp 5144 95
all 5145
imp 5146 95
+ 5136 11
= 5148 134
spec 5145 11 518
+ 5142 21
= 5151 3092
+ 4836 0
= 5151 5153
= 5151 0
+ 113 224
+ 8 5156
+ 0 5157
+ 4835 114
+ 4836 4384
= 0 5160
= 5160 0
+ 4860 3092
+ 4862 4863
= 5164 0
+ 0 5156
+ 8 5166
spec 4683 0 4684
spec 35 5156 5168
+ 224 3092
+ 8 5170
+ 426 4863
+ 20 5172
= 5173 28
= 5172 0
+ 0 5136
+ 8 5142
= 5177 11
spec 4985 113 4986
refl 5176
law 5180
subst 5178 5136 5156 5179 5181
+ 2630 11
+ 8 2736
= 5183 5184
all 5185
spec 37 224 518
spec 5186 0 5187
spec 2788 113 5188
subst 5175 5176 5166 5182 5189
refl 5171
law 5191
subst 5174 5170 5166 5190 5192
+ 4862 0
+ 20 2786
= 5194 5195
+ 136 0
= 5197 4680
all 5198
spec 26 8 518
spec 5199 224 5200
spec 5196 3092 5201
subst 5165 5171 5167 5193 5202
subst 5165 5167 5158 5169 5203
+ 4860 114
+ 4862 4384
= 5206 5194
refl 5205
law 5208
subst 5207 114 3092 4389 5209
+ 0 4384
= 5160 5211
refl 5159
law 5213
subst 5212 4835 4860 4987 5214
subst 5162 5205 5163 5210 5215
subst 5162 5163 5158 5204 5216
subst 5161 5159 5158 5217 5214
+ 5156 16
+ 128 426
+ 5220 3086
= 5221 0
+ 0 4860
+ 113 5223
+ 8 4862
+ 128 5225
= 5226 0
+ 113 4860
+ 0 5228
+ 128 4862
+ 8 5230
= 5231 11
+ 128 28
+ 20 129
= 5233 5234
spec 4399 8 4400
spec 5235 224 5236
refl 5229
law 5238
subst 5232 5228 5157 5237 5239
+ 128 11
+ 8 129
= 5241 5242
spec 4399 0 4400
spec 5243 4860 5244
subst 5227 5229 5158 5240 5245
+ 224 16
+ 113 5247
+ 426 3086
+ 128 5249
= 5250 129
= 5249 0
+ 0 4835
+ 8 4836
= 5254 11
refl 5253
law 5256
subst 5255 4835 4860 4987 5257
spec 2788 8 5188
subst 5252 5253 5223 5258 5259
refl 5248
law 5261
subst 5251 5247 5223 5260 5262
+ 5220 0
+ 128 2786
= 5264 5265
+ 4835 0
= 5267 4396
all 5268
spec 26 113 518
spec 5269 224 5270
spec 5266 16 5271
subst 5222 5248 5224 5263 5272
subst 5222 5224 5158 5246 5273
+ 5156 11
+ 5220 21
= 5276 5264
refl 5275
law 5278
subst 5277 11 16 4643 5279
+ 0 21
= 5151 5281
refl 5148
law 5283
subst 5282 5136 5156 5179 5284
subst 5155 5275 5219 5280 5285
subst 5155 5219 5158 5274 5286
subst 5155 5158 5159 5218 5287
subst 5154 114 20 4851 5288
subst 5152 4835 128 4841 5289
mp 5149 5150 5290
intro 5291
mp 5147 518 5292
intro 5293
gen 5294
mp 117 518 5295
intro 5296
dne 5297
mp 5141 518 5298
intro 5299
gen 5300
mp 132 518 5301
intro 5302
dne 5303
intro 5304
intro 5305
gen 5306
gen 5307
gen 5308
gen 5309
mp 146 5135 5310
intro 5311
= 129 20
imp 5313 95
all 5314
imp 5315 95
= 5241 20
spec 3714 11 518
+ 224 21
= 5319 0
= 5319 16
= 0 128
+ 224 20
= 0 5323
refl 4384
law 5325
subst 5324 4384 113 518 5326
refl 113
law 5328
subst 5322 113 4384 5327 5329
+ 0 4863
+ 4384 0
+ 5323 8
= 0 5333
= 5333 0
+ 4863 0
+ 20 224
+ 5337 8
= 5338 0
+ 8 2812
spec 35 128 5168
+ 20 4835
= 5342 28
spec 2685 0 2686
refl 5242
law 5345
subst 5343 129 2812 5344 5346
+ 5337 0
+ 20 2683
= 5348 5349
spec 5199 128 5200
spec 5350 0 5351
subst 5339 5242 5340 5347 5352
subst 5339 5340 5331 5341 5353
= 5333 16
spec 2685 8 2686
refl 5332
law 5357
subst 5355 4384 4863 5356 5358
subst 5335 5336 5331 5354 5359
subst 5334 5332 5331 5360 5358
+ 128 16
+ 224 3086
= 5363 0
+ 8 5323
= 5365 11
refl 5211
law 5367
subst 5366 4384 4863 5356 5368
spec 2789 0 2790
spec 4398 8 5370
subst 5364 5211 5331 5369 5371
= 5319 2683
refl 5241
law 5374
subst 5373 11 16 4643 5375
subst 5320 5362 5331 5372 5376
subst 5320 5331 5332 5361 5377
subst 5321 4384 113 5330 5378
subst 5320 114 20 4851 5379
mp 5317 5318 5380
intro 5381
mp 3716 518 5382
intro 5383
gen 5384
mp 117 518 5385
intro 5386
dne 5387
mp 5316 518 5388
intro 5389
gen 5390
mp 117 518 5391
intro 5392
dne 5393
intro 5394
intro 5395
gen 5396
gen 5397
gen 5398
mp 127 5312 5399
intro 5400
= 1338 0
spec 107 1 518
= 4467 0
subst 5404 8 0 518 1340
mp 5402 5403 5405
intro 5406
intro 5407
gen 5408
gen 5409
mp 112 5401 5410
intro 5411
spec 101 0 518
mp 6 5413 3048
intro 5414
gen 5415
mp 104 5412 5416
intro 5417
spec 96 1 518
mp 3 5419 1366
intro 5420
gen 5421
mp 99 5418 5422
intro 5423
* 75 185
* 8 185
* 20 5426
= 5425 5427
imp 90 5428
all 5429
* 65 1
* 8 51
= 5431 5432
ind 90
* 75 1
= 5435 0
* 8 1
* 20 1
= 5438 76
= 0 5437
mul0 0
law 5441
refl 51
law 5443
subst 5440 51 1 5442 5444
refl 5437
law 5446
subst 5439 1 51 5445 5447
= 0 5438
mul0 8
law 5450
subst 5449 5437 1 5451 5447
subst 1613 5437 5432 5448 5452
mul0 65
law 5454
subst 5436 1 5432 5453 5455
mp 5433 5434 5456
* 291 9
= 5458 0
+ 88 75
* 291 8
+ 5461 291
= 5462 0
+ 89 75
* 113 75
+ 5465 291
= 5466 0
+ 65 8
* 20 5468
+ 75 20
* 113 5470
= 5471 343
* 20 9
= 0 5473
mulS 8 0
law 5475
refl 5426
law 5477
subst 5474 5426 5468 5476 5478
refl 5469
law 5480
subst 5472 5468 5426 5479 5481
= 0 5471
* 113 327
+ 5465 343
= 5484 5485
* 128 11
+ 261 413
= 5487 5488
all 5489
spec 80 20 518
spec 5490 65 5491
spec 5486 8 5492
subst 5483 5469 5464 5493 5481
subst 5467 5469 5427 5482 5494
+ 0 291
= 5462 5496
refl 5460
law 5498
subst 5497 88 89 518 5499
subst 5463 5464 5427 5495 5500
mulS 75 0
law 5502
subst 5459 5460 5427 5501 5503
intro 5504
gen 5505
mp 5430 5457 5506
gen 5507
gen 5508
mp 93 5424 5509
intro 5510
* 385 8
= 5512 0
* 0 21
* 8 385
= 5515 0
+ 1973 70
+ 4826 3025
= 5518 0
+ 76 70
+ 149 3025
= 5521 305
spec 72 0 518
spec 71 8 5523
refl 5520
law 5525
subst 5522 70 65 5524 5526
+ 0 3025
= 5518 5528
spec 71 20 5523
refl 5517
law 5531
subst 5529 1973 76 5530 5532
subst 5519 5520 83 5527 5533
* 8 114
+ 4826 65
= 5535 5536
spec 80 0 518
spec 79 20 5538
spec 5537 8 5539
subst 5516 5517 83 5534 5540
* 385 0
* 0 385
= 5542 5543
spec 72 21 518
spec 5544 0 5545
subst 5513 5514 83 5541 5546
gen 5547
gen 5548
gen 5549
mp 87 5511 5550
intro 5551
* 20 4612
* 20 185
+ 75 5554
= 5553 5555
imp 78 5556
all 5557
* 8 2
+ 65 5437
= 5559 5560
ind 78
* 20 1338
= 5563 0
= 75 0
+ 65 1
+ 75 1
= 5567 327
refl 5566
law 5569
subst 5568 1 5437 5452 5570
= 0 5567
add0 65
law 5573
subst 5572 5566 65 5574 5570
subst 5565 5566 5560 5571 5575
= 5563 76
refl 5559
law 5578
subst 5577 2 0 1366 5579
subst 5564 65 5560 5576 5580
mp 5561 5562 5581
* 113 4626
= 5583 0
* 20 12
s 21
* 113 5586
= 5587 0
+ 74 20
* 113 21
+ 5590 113
= 5591 0
+ 77 20
+ 291 149
+ 5594 113
= 5595 0
+ 76 20
+ 75 5597
+ 149 113
+ 291 5599
= 5600 292
* 113 9
= 0 5602
mulS 20 0
law 5604
refl 5554
law 5606
subst 5603 5554 5597 5605 5607
refl 5598
law 5609
subst 5601 5597 5554 5608 5610
+ 5594 0
+ 291 305
= 5612 5613
+ 3518 0
+ 251 11
= 5615 5616
all 5617
spec 26 75 518
spec 5618 76 5619
spec 5614 20 5620
subst 5596 5598 5555 5611 5621
= 5591 3092
refl 5589
law 5624
subst 5623 74 77 518 5625
subst 5592 5593 5555 5622 5626
mulS 20 11
law 5628
subst 5588 5589 5555 5627 5629
= 5583 343
addS 8 0
law 5632
refl 5553
law 5634
subst 5631 4612 12 5633 5635
subst 5584 5585 5555 5630 5636
intro 5637
gen 5638
mp 5558 5582 5639
gen 5640
gen 5641
mp 81 5552 5642
intro 5643
* 185 8
= 5426 5645
imp 71 5646
all 5647
= 51 54
ind 71
= 5437 0
= 0 904
refl 54
law 5653
subst 5652 54 1 1352 5654
subst 5651 1 54 5655 5442
mp 5649 5650 5656
= 5473 0
= 5470 0
+ 70 8
* 9 20
= 0 5661
spec 68 0 518
spec 67 8 5663
refl 5645
law 5665
subst 5662 5645 5660 5664 5666
= 5470 45
refl 5468
law 5669
subst 5668 65 70 518 5670
subst 5659 5660 5645 5667 5671
subst 5658 5468 5645 5672 5476
intro 5673
gen 5674
mp 5648 5657 5675
gen 5676
mp 73 5644 5677
intro 5678
* 9 185
+ 5426 185
= 5680 5681
imp 67 5682
all 5683
* 185 1
+ 51 1
= 5685 5686
ind 67
* 9 1
= 5689 0
+ 5437 1
= 0 5691
add0 51
law 5693
refl 5686
law 5695
subst 5692 5686 51 5694 5696
subst 1613 51 5686 5697 5445
mul0 185
law 5699
subst 5690 1 5686 5698 5700
mp 5687 5688 5701
* 160 9
= 5703 0
+ 64 9
+ 3749 160
= 5706 0
+ 66 9
+ 75 8
+ 5709 160
= 5710 0
+ 66 8
s 5712
+ 5709 20
s 5714
= 5715 0
+ 5468 0
s 5717
+ 5470 8
s 5719
= 5720 0
+ 5468 185
+ 5470 9
= 5723 4614
refl 5722
law 5725
subst 5724 5468 5426 5479 5726
= 0 5723
addS 5468 0
law 5729
subst 5728 5722 5718 5730 5726
subst 5721 5722 5681 5727 5731
= 5715 185
+ 5709 0
+ 327 8
= 5734 5735
+ 291 8
+ 5737 0
+ 292 8
= 5738 5739
all 5740
spec 32 65 518
spec 5741 0 5742
spec 5736 8 5743
refl 5713
law 5745
subst 5733 5712 5717 5744 5746
subst 5716 5718 5681 5732 5747
addS 66 8
law 5749
subst 5711 5713 5681 5748 5750
= 5706 4618
refl 5705
law 5753
subst 5752 64 66 518 5754
subst 5707 5708 5681 5751 5755
mulS 9 0
law 5757
subst 5704 5705 5681 5756 5758
intro 5759
gen 5760
mp 5684 5702 5761
gen 5762
mp 69 5679 5763
intro 5764
* 57 185
= 5766 185
imp 62 5767
all 5768
ind 62
mul0 57
law 5771
mp 1398 5770 5772
* 57 9
= 5774 0
= 2180 0
s 1274
s 1209
= 5778 0
s 61
s 1057
= 5781 185
refl 5780
law 5783
subst 5782 61 0 518 5784
= 5778 185
add0 61
law 5787
refl 5777
law 5789
subst 5786 1274 61 5788 5790
subst 5779 5780 185 5785 5791
addS 61 1
law 5793
subst 5776 5777 185 5792 5794
mulS 57 0
law 5796
subst 5775 2216 185 5795 5797
intro 5798
gen 5799
mp 5769 5773 5800
mp 63 5765 5801
intro 5802
* 8 57
= 5804 0
+ 51 0
+ 5437 8
= 5807 0
= 5807 16
refl 5806
law 5810
subst 5809 51 1 5442 5811
subst 5808 5 0 3048 5812
mulS 0 1
law 5814
subst 5805 5806 0 5813 5815
gen 5816
mp 60 5803 5817
intro 5818
* 1 185
= 5820 1
imp 55 5821
all 5822
* 1 1
= 5824 1
ind 55
mul0 1
law 5827
mp 5825 5826 5828
* 1 9
= 5830 0
= 1083 0
add0 54
law 5833
subst 5832 54 1 518 5834
mulS 1 0
law 5836
subst 5831 1161 1 5835 5837
intro 5838
gen 5839
mp 5823 5829 5840
mp 56 5819 5841
intro 5842
gen 5442
mp 53 5843 5844
intro 5845
= 114 28
imp 5847 3187
= 129 11
imp 5849 3274
all 5850
spec 43 20 518
spec 5851 8 5852
spec 5848 0 5853
= 136 0
= 4722 0
spec 17 8 3064
subst 5856 16 11 5857 518
subst 5855 45 11 5858 4765
mp 39 5854 5859
intro 5860
gen 5861
gen 5862
gen 5863
mp 50 5846 5864
intro 5865
+ 20 185
= 5867 4612
imp 5868 40
imp 41 5869
all 5870
= 1338 2
imp 5872 105
ind 41
subst 5404 2 0 1366 518
subst 268 1338 0 5875 4633
intro 5876
mp 5873 5874 5877
= 4717 12
inj 28 11
law 5880
+ 113 9
= 5882 0
subst 5883 4612 12 5633 518
= 0 5882
addS 20 0
law 5886
refl 5867
law 5888
subst 5885 5867 4717 5887 5889
subst 4720 5867 12 5884 5890
mp 5879 5881 5891
mp 39 518 5892
intro 5893
intro 5894
gen 5895
mp 5871 5878 5896
gen 5897
gen 5898
mp 44 5866 5899
intro 5900
+ 113 21
= 5902 0
+ 385 8
= 5904 0
+ 3086 0
+ 3087 0
+ 20 114
= 5907 5908
spec 5199 20 5200
spec 5909 0 5910
= 5904 16
spec 4733 8 4734
refl 22
law 5914
subst 5912 21 3086 5913 5915
subst 5905 5906 34 5911 5916
= 0 5904
+ 385 0
+ 113 28
= 5919 5920
= 5332 5241
all 5922
spec 26 20 518
spec 5923 8 5924
spec 5921 0 5925
subst 5918 22 23 5926 5915
subst 5903 22 34 5917 5927
gen 5928
gen 5929
gen 5930
mp 38 5901 5931
intro 5932
+ 20 16
+ 136 20
= 0 5935
spec 5923 0 5924
spec 5198 8 5937
refl 29
law 5939
subst 5936 29 5934 5938 5940
= 5902 114
refl 23
law 5943
subst 5942 11 16 4643 5944
subst 5903 5934 29 5941 5945
subst 5905 23 29 5946 5926
gen 5947
gen 5948
gen 5949
mp 33 5933 5950
intro 5951
+ 21 185
+ 20 4612
= 5953 5954
imp 24 5955
all 5956
+ 11 1
+ 8 2
= 5958 5959
ind 24
+ 21 1
= 5962 0
= 21 28
= 0 1338
refl 2
law 5966
subst 5965 2 0 1366 5967
refl 11
law 5969
subst 5964 0 2 5968 5970
add0 11
law 5972
subst 5963 11 5959 5971 5973
mp 5960 5961 5974
+ 385 9
= 5976 0
s 22
s 5904
= 5979 0
s 23
s 5902
= 5982 0
+ 20 12
+ 113 5586
= 5985 114
= 0 4626
subst 5987 4612 12 5633 4690
refl 5984
law 5989
subst 5986 12 4612 5988 5990
= 0 5985
addS 20 11
law 5993
subst 5992 5984 5981 5994 5990
subst 5983 5984 5954 5991 5995
= 5979 185
refl 5978
law 5998
subst 5997 22 23 518 5999
subst 5980 5981 5954 5996 6000
addS 21 0
law 6002
subst 5977 5978 5954 6001 6003
intro 6004
gen 6005
mp 5957 5975 6006
gen 6007
gen 6008
mp 27 5952 6009
intro 6010
+ 185 8
= 4612 6012
imp 17 6013
all 6014
= 2 5
ind 17
= 0 1332
refl 5
law 6019
subst 6018 5 0 3048 6020
subst 5402 0 5 6021 1366
mp 6016 6017 6022
= 5586 0
s 16
+ 9 20
= 0 6026
spec 14 0 518
spec 13 8 6028
refl 6012
law 6030
subst 6027 6012 6025 6029 6031
= 5586 185
refl 12
law 6034
subst 6033 11 16 518 6035
subst 6024 6025 6012 6032 6036
subst 4627 12 6012 6037 5633
intro 6038
gen 6039
mp 6015 6023 6040
gen 6041
mp 19 6011 6042
intro 6043
+ 9 185
s 4612
= 6045 6046
imp 13 6047
all 6048
+ 185 1
= 6050 3069
ind 13
+ 9 1
= 6053 0
subst 4568 0 2 5968 2606
add0 185
law 6056
subst 6054 185 3069 6055 6057
mp 6051 6052 6058
+ 160 9
= 6060 0
s 10
s 4628
= 6063 0
s 12
s 5586
= 6066 185
refl 6065
law 6068
subst 6067 12 4612 5988 6069
= 6063 185
refl 6062
law 6072
subst 6071 10 12 518 6073
subst 6064 6065 6046 6070 6074
addS 9 0
law 6076
subst 6061 6062 6046 6075 6077
intro 6078
gen 6079
mp 6049 6059 6080
gen 6081
mp 15 6044 6082
intro 6083
+ 1 185
= 6085 185
imp 6 6086
all 6087
ind 6
mp 1160 6089 1372
+ 1 9
= 6091 0
= 2281 185
refl 2330
law 6094
subst 6093 5 0 518 6095
addS 1 0
law 6097
subst 6092 2330 185 6096 6098
intro 6099
gen 6100
mp 6088 6090 6101
mp 7 6084 6102
intro 6103
gen 1366
mp 4 6104 6105"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2 bodyOk)))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = (Nat.succ 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = (Nat.succ 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n0) + n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n0) + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0) → (n0 = 0)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0) → (n1 = 0)))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = (Nat.succ 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + n1)))))) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = (Nat.succ 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (((Nat.succ (Nat.succ 0)) * n0) + n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = (((Nat.succ (Nat.succ 0)) * n0) + n1)))))) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0) → (n0 = 0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + n1) = 0) → (n1 = 0))))))) :=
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
