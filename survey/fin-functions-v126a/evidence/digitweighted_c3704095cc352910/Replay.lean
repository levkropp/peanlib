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
z
s 1
+ 0 2
s 3
v n0
+ 4 5
v n2
+ 7 2
= 6 8
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 5
= 15 7
imp 16 10
all 17
imp 18 10
imp 13 19
all 20
all 21
v n3
* 0 7
* 23 24
* 7 5
+ 25 26
* 23 0
+ 28 5
* 7 29
= 27 30
all 31
all 32
all 33
all 34
imp 35 10
imp 22 36
imp 37 10"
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
* 69 0
* 20 59
= 82 83
all 84
all 85
all 86
= 5 8
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 0
= 28 8
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 0
= 103 20
imp 104 89
all 105
imp 106 89
= 103 8
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
v n4
+ 117 0
= 118 102
imp 119 89
all 120
imp 121 89
+ 117 20
+ 123 0
+ 102 8
= 124 125
imp 126 89
all 127
imp 128 89
imp 98 129
imp 122 130
all 131
all 132
all 133
all 134
s 20
+ 136 0
= 137 9
imp 138 89
all 139
imp 140 89
imp 98 141
all 142
all 143
= 10 8
imp 145 89
all 146
imp 147 89
imp 148 89
all 149
= 0 1
imp 151 89
s 0
= 8 153
imp 154 89
all 155
imp 156 89
imp 152 157
all 158
imp 98 89
= 11 20
imp 161 89
all 162
imp 163 89
imp 160 164
all 165
all 166
imp 94 89
= 137 8
imp 169 89
all 170
imp 171 89
imp 168 172
imp 98 173
all 174
all 175
= 10 20
imp 177 89
all 178
imp 179 89
imp 160 180
all 181
all 182
= 102 8
= 20 0
+ 102 20
= 186 11
imp 185 187
imp 184 188
all 189
all 190
all 191
all 192
+ 54 0
= 153 194
all 195
* 1 20
+ 197 0
= 8 198
imp 94 199
all 200
all 201
all 202
v n6
v n5
+ 204 205
= 206 20
+ 117 102
= 208 8
* 204 0
+ 210 117
* 205 0
+ 212 102
+ 211 213
+ 70 8
= 214 215
imp 209 216
imp 207 217
all 218
all 219
all 220
all 221
all 222
all 223
all 224
* 8 20
* 102 226
+ 227 70
* 102 8
+ 229 0
* 20 230
= 228 231
all 232
all 233
all 234
all 235
+ 8 54
s 237
+ 238 0
+ 20 54
= 239 240
imp 241 89
all 242
imp 243 89
imp 244 180
all 245
all 246
hyp
imp 111 89
= 10 102
imp 250 89
all 251
imp 252 89
imp 249 253
spec 182 8 248
spec 254 0 255
+ 240 8
s 257
+ 258 0
= 259 257
imp 260 89
all 261
imp 262 89
+ 237 0
spec 149 264 248
+ 238 20
+ 266 0
= 267 257
imp 268 89
all 269
imp 270 89
= 259 266
imp 272 89
all 273
imp 274 89
+ 102 54
+ 276 20
s 277
+ 278 0
s 240
+ 280 102
= 279 281
imp 282 89
all 283
imp 284 89
+ 281 0
= 286 8
imp 287 89
all 288
imp 289 89
= 279 8
imp 291 89
all 292
imp 293 89
imp 290 294
imp 285 295
+ 117 54
+ 297 102
s 298
+ 299 0
= 300 20
imp 301 89
all 302
imp 303 89
= 300 8
imp 305 89
all 306
imp 307 89
imp 98 308
imp 304 309
all 310
+ 0 54
s 312
+ 313 8
s 264
spec 115 315 248
spec 311 314 316
spec 296 264 317
+ 315 1
= 319 314
spec 273 1 248
+ 258 1
= 322 0
* 54 8
s 54
+ 324 325
+ 55 326
= 0 266
= 266 0
* 1 8
+ 330 325
+ 55 331
+ 324 1
+ 51 333
+ 332 334
+ 331 333
= 336 326
+ 54 1
= 338 54
+ 197 325
* 54 20
+ 341 1
+ 340 342
+ 341 325
= 343 344
+ 55 340
+ 51 342
+ 346 347
+ 55 344
= 348 349
imp 345 350
imp 339 351
* 1 102
+ 353 325
* 54 102
+ 355 1
+ 354 356
= 357 8
+ 55 354
+ 51 356
+ 359 360
+ 55 8
= 361 362
imp 358 363
imp 339 364
all 365
= 338 20
* 1 117
+ 368 325
* 54 117
+ 370 1
+ 369 371
= 372 8
+ 55 369
+ 51 371
+ 374 375
= 376 215
imp 373 377
imp 367 378
all 379
all 380
* 1 205
+ 382 325
+ 383 102
= 384 8
+ 55 383
+ 51 102
+ 386 387
= 388 215
imp 385 389
imp 367 390
all 391
all 392
all 393
+ 55 117
+ 395 387
= 396 215
imp 209 397
imp 367 398
all 399
all 400
all 401
all 402
+ 54 205
= 404 20
+ 395 213
= 406 215
imp 209 407
imp 405 408
all 409
all 410
all 411
all 412
all 413
spec 224 54 248
spec 414 1 415
spec 403 331 416
spec 394 333 417
spec 381 54 418
spec 366 326 419
spec 352 0 420
spec 3 54 248
mp 339 421 422
+ 325 1
= 424 325
+ 1 54
= 426 54
+ 51 325
+ 55 1
+ 428 429
+ 55 325
= 430 431
imp 425 432
imp 427 433
= 424 8
= 430 362
imp 435 436
imp 427 437
all 438
= 426 20
= 430 215
imp 435 441
imp 440 442
all 443
all 444
+ 325 102
= 446 8
+ 55 102
+ 428 448
= 449 215
imp 447 450
imp 440 451
all 452
all 453
all 454
+ 51 117
+ 456 448
= 457 215
imp 209 458
imp 440 459
all 460
all 461
all 462
all 463
+ 1 205
= 465 20
+ 456 213
= 467 215
imp 209 468
imp 466 469
all 470
all 471
all 472
all 473
all 474
spec 224 1 248
spec 475 54 476
spec 464 325 477
spec 455 1 478
spec 445 54 479
spec 439 325 480
spec 434 8 481
spec 6 54 248
mp 427 482 483
spec 3 325 248
mp 425 484 485
mp 337 423 486
= 8 334
= 313 332
+ 324 340
= 238 490
+ 490 0
= 266 492
imp 185 493
imp 491 494
= 280 8
= 102 0
= 281 11
imp 497 498
imp 496 499
all 500
s 276
= 502 8
+ 502 20
= 504 11
imp 185 505
imp 503 506
all 507
all 508
spec 192 313 248
spec 509 8 510
spec 501 332 511
spec 495 334 512
= 238 0
+ 54 312
+ 54 237
= 516 0
+ 330 54
+ 51 518
+ 55 518
+ 519 520
+ 518 518
= 522 331
+ 197 54
+ 524 524
= 525 340
+ 51 524
+ 55 524
+ 527 528
= 529 346
imp 526 530
imp 427 531
+ 353 54
+ 533 533
= 534 8
+ 51 533
+ 55 533
+ 536 537
= 538 362
imp 535 539
imp 427 540
all 541
+ 368 54
+ 543 543
= 544 8
+ 51 543
+ 55 543
+ 546 547
= 548 215
imp 545 549
imp 440 550
all 551
all 552
+ 382 54
+ 554 102
= 555 8
+ 51 554
+ 557 448
= 558 215
imp 556 559
imp 440 560
all 561
all 562
all 563
spec 464 518 477
spec 564 518 565
spec 553 54 566
spec 542 331 567
spec 532 0 568
mp 427 569 483
+ 54 54
= 571 325
+ 1 1
= 573 1
+ 51 54
+ 575 575
= 576 428
imp 572 577
imp 574 578
= 571 8
+ 51 8
= 576 581
imp 580 582
imp 574 583
all 584
= 573 20
= 576 215
imp 580 587
imp 586 588
all 589
all 590
+ 54 102
= 592 8
+ 575 387
= 594 215
imp 593 595
imp 586 596
all 597
all 598
all 599
+ 456 387
= 601 215
imp 209 602
imp 586 603
all 604
all 605
all 606
all 607
spec 475 1 476
spec 608 54 609
spec 600 54 610
spec 591 1 611
spec 585 325 612
spec 579 8 613
spec 3 1 248
mp 574 614 615
= 571 0
s 338
= 618 153
refl 618
law 620
subst 619 338 54 422 621
addS 54 1
law 623
subst 617 618 325 622 624
mp 572 616 625
mp 523 570 626
= 312 520
= 54 519
+ 330 524
= 54 630
= 237 0
+ 630 0
= 516 633
imp 632 634
imp 631 635
= 54 8
= 240 0
+ 54 240
= 639 11
imp 638 640
imp 637 641
all 642
+ 54 20
= 644 11
imp 185 645
imp 637 646
all 647
all 648
spec 192 54 248
spec 649 312 650
spec 643 519 651
spec 636 520 652
= 54 518
= 54 0
+ 330 0
= 54 656
imp 655 657
spec 202 0 248
spec 201 54 659
spec 658 518 660
= 54 54
= 54 198
imp 655 663
+ 353 0
= 8 665
imp 94 666
all 667
spec 202 8 248
spec 668 54 669
spec 664 54 670
refl 54
law 672
mp 662 671 673
mp 654 661 674
mp 629 653 675
+ 330 1
+ 55 677
+ 678 519
+ 677 518
= 680 518
+ 197 1
+ 682 524
= 683 524
+ 55 682
+ 685 527
= 686 528
imp 684 687
imp 339 688
+ 353 1
+ 690 533
= 691 8
+ 55 690
+ 693 536
= 694 362
imp 692 695
imp 339 696
all 697
+ 368 1
+ 699 543
= 700 8
+ 55 699
+ 702 546
= 703 215
imp 701 704
imp 367 705
all 706
all 707
+ 382 1
+ 709 102
= 710 8
+ 55 709
+ 712 387
= 713 215
imp 711 714
imp 367 715
all 716
all 717
all 718
spec 403 677 416
spec 719 518 720
spec 708 54 721
spec 698 518 722
spec 689 0 723
mp 339 724 422
+ 51 1
+ 726 575
= 727 575
imp 427 728
imp 574 729
= 426 8
= 727 581
imp 731 732
imp 574 733
all 734
= 727 215
imp 731 736
imp 586 737
all 738
all 739
+ 1 102
= 741 8
+ 726 387
= 743 215
imp 742 744
imp 586 745
all 746
all 747
all 748
spec 608 1 609
spec 749 54 750
spec 740 1 751
spec 735 54 752
spec 730 8 753
mp 574 754 615
mp 427 755 483
mp 681 725 756
= 0 678
+ 324 682
= 8 759
+ 759 0
= 237 761
imp 655 762
imp 760 763
= 240 11
imp 655 765
imp 40 766
all 767
spec 192 0 248
spec 191 54 769
spec 768 678 770
spec 764 519 771
= 0 759
= 759 0
add0 0
law 775
+ 0 677
+ 8 682
= 778 11
= 682 0
add0 1
law 781
= 682 2
spec 52 8 248
refl 677
law 785
subst 783 330 1 784 786
subst 780 573 1 782 787
refl 777
law 789
subst 779 677 1 788 790
+ 0 682
= 759 792
spec 56 0 248
refl 678
law 795
subst 793 55 0 794 796
subst 774 777 2 791 797
subst 774 2 0 776 798
subst 773 678 0 799 796
mp 758 772 800
mp 629 801 675
subst 632 679 520 757 802
mp 628 676 803
subst 517 521 332 627 804
spec 195 312 248
subst 514 515 332 805 806
mp 489 513 807
+ 330 342
= 0 809
= 809 0
+ 1 8
spec 6 8 248
+ 1 333
+ 1 342
= 815 5
= 342 0
+ 8 1
add0 8
law 819
= 342 2
spec 56 8 248
refl 333
law 823
subst 821 324 8 822 824
subst 817 818 8 820 825
refl 814
law 827
subst 816 333 8 826 828
+ 0 342
= 809 830
spec 52 0 248
refl 334
law 833
subst 831 51 1 832 834
subst 811 814 812 829 835
subst 811 812 8 813 836
subst 810 334 8 837 834
mp 488 808 838
subst 329 335 327 487 839
refl 314
law 841
subst 328 314 327 840 842
+ 51 677
+ 327 844
+ 326 677
= 846 326
+ 344 682
= 848 344
+ 51 682
+ 349 850
= 851 349
imp 849 852
imp 339 853
+ 355 325
+ 855 690
= 856 8
+ 55 855
+ 51 690
+ 858 859
= 860 362
imp 857 861
imp 339 862
all 863
+ 370 325
+ 865 699
= 866 8
+ 55 865
+ 51 699
+ 868 869
= 870 215
imp 867 871
imp 367 872
all 873
all 874
* 54 205
+ 876 325
+ 877 102
= 878 8
+ 55 877
+ 880 387
= 881 215
imp 879 882
imp 367 883
all 884
all 885
all 886
spec 403 326 416
spec 887 677 888
spec 875 54 889
spec 864 326 890
spec 854 0 891
mp 339 892 422
+ 431 726
= 894 431
imp 425 895
imp 339 896
= 894 362
imp 435 898
imp 339 899
all 900
= 894 215
imp 435 902
imp 367 903
all 904
all 905
+ 431 387
= 907 215
imp 447 908
imp 367 909
all 910
all 911
all 912
spec 403 325 416
spec 913 1 914
spec 906 54 915
spec 901 325 916
spec 897 8 917
mp 339 918 422
mp 425 919 485
mp 847 893 920
= 1 844
= 315 327
+ 324 344
= 258 924
= 1 0
+ 924 0
= 322 927
imp 926 928
imp 925 929
= 278 8
+ 278 1
= 932 11
imp 926 933
imp 931 934
all 935
= 299 8
+ 299 20
= 938 11
imp 185 939
imp 937 940
all 941
all 942
spec 192 315 248
spec 943 1 944
spec 936 327 945
spec 930 844 946
= 258 0
+ 54 264
+ 54 257
= 950 0
+ 324 54
+ 55 952
+ 519 953
+ 518 952
= 955 326
+ 341 54
+ 524 957
= 958 344
+ 55 957
+ 527 960
= 961 349
imp 959 962
imp 427 963
+ 355 54
+ 533 965
= 966 8
+ 55 965
+ 536 968
= 969 362
imp 967 970
imp 427 971
all 972
+ 370 54
+ 543 974
= 975 8
+ 55 974
+ 546 977
= 978 215
imp 976 979
imp 440 980
all 981
all 982
spec 564 952 565
spec 983 54 984
spec 973 326 985
spec 964 0 986
mp 427 987 483
+ 55 54
+ 575 989
= 990 431
imp 572 991
imp 427 992
= 990 362
imp 580 994
imp 427 995
all 996
= 990 215
imp 580 998
imp 440 999
all 1000
all 1001
+ 575 448
= 1003 215
imp 593 1004
imp 440 1005
all 1006
all 1007
all 1008
spec 464 54 477
spec 1009 54 1010
spec 1002 54 1011
spec 997 325 1012
spec 993 8 1013
mp 427 1014 483
mp 572 1015 625
mp 956 988 1016
= 264 953
= 257 0
= 950 633
imp 1019 1020
imp 631 1021
= 277 0
+ 54 277
= 1024 11
imp 1023 1025
imp 637 1026
all 1027
spec 649 264 650
spec 1028 519 1029
spec 1022 953 1030
mp 629 1031 675
+ 51 952
+ 1033 678
+ 952 677
= 1035 952
+ 957 682
= 1037 957
+ 51 957
+ 1039 685
= 1040 960
imp 1038 1041
imp 427 1042
+ 965 690
= 1044 8
+ 51 965
+ 1046 693
= 1047 362
imp 1045 1048
imp 427 1049
all 1050
+ 974 699
= 1052 8
+ 51 974
+ 1054 702
= 1055 215
imp 1053 1056
imp 440 1057
all 1058
all 1059
+ 876 54
+ 1061 102
= 1062 8
+ 51 1061
+ 1064 448
= 1065 215
imp 1063 1066
imp 440 1067
all 1068
all 1069
all 1070
spec 464 952 477
spec 1071 677 1072
spec 1060 54 1073
spec 1051 952 1074
spec 1043 0 1075
mp 427 1076 483
+ 989 726
= 1078 989
imp 339 1079
imp 339 1080
= 338 8
= 1078 362
imp 1082 1083
imp 339 1084
all 1085
= 1078 215
imp 1082 1087
imp 367 1088
all 1089
all 1090
+ 989 387
= 1092 215
imp 593 1093
imp 367 1094
all 1095
all 1096
all 1097
spec 403 54 416
spec 1098 1 1099
spec 1091 54 1100
spec 1086 54 1101
spec 1081 8 1102
mp 339 1103 422
mp 339 1104 422
mp 1036 1077 1105
= 237 1033
+ 330 957
= 240 1108
+ 1108 0
= 257 1110
imp 94 1111
imp 1109 1112
= 276 8
= 277 11
imp 185 1115
imp 1114 1116
all 1117
= 297 8
+ 297 20
= 1120 11
imp 185 1121
imp 1119 1122
all 1123
all 1124
spec 192 237 248
spec 1125 0 1126
spec 1118 1033 1127
spec 1113 678 1128
+ 334 519
+ 333 518
= 1131 952
+ 342 524
= 1133 957
+ 347 527
= 1135 1039
imp 1134 1136
imp 574 1137
+ 356 533
= 1139 8
+ 360 536
= 1141 581
imp 1140 1142
imp 574 1143
all 1144
+ 371 543
= 1146 8
+ 375 546
= 1148 215
imp 1147 1149
imp 586 1150
all 1151
all 1152
+ 876 1
+ 1154 102
= 1155 8
+ 51 1154
+ 1157 387
= 1158 215
imp 1156 1159
imp 586 1160
all 1161
all 1162
all 1163
spec 608 333 609
spec 1164 518 1165
spec 1153 1 1166
spec 1145 952 1167
spec 1138 0 1168
mp 574 1169 615
+ 429 575
= 1171 989
imp 427 1172
imp 339 1173
= 1171 362
imp 731 1175
imp 339 1176
all 1177
= 1171 215
imp 731 1179
imp 367 1180
all 1181
all 1182
+ 429 387
= 1184 215
imp 742 1185
imp 367 1186
all 1187
all 1188
all 1189
spec 403 1 416
spec 1190 54 1191
spec 1183 54 1192
spec 1178 54 1193
spec 1174 8 1194
mp 339 1195 422
mp 427 1196 483
mp 1132 1170 1197
= 20 809
+ 809 0
= 240 1200
imp 655 1201
imp 1199 1202
= 276 11
imp 655 1204
imp 184 1205
all 1206
= 117 8
= 123 11
imp 185 1209
imp 1208 1210
all 1211
all 1212
spec 192 8 248
spec 1213 54 1214
spec 1207 334 1215
spec 1203 519 1216
mp 488 1217 838
mp 629 1218 675
subst 638 1130 1033 1198 1219
mp 1107 1129 1220
mp 758 1221 800
subst 1019 1034 953 1106 1222
mp 1018 1032 1223
subst 951 954 327 1017 1224
spec 195 264 248
subst 948 949 327 1225 1226
mp 923 947 1227
= 1 677
= 1 656
imp 926 1230
spec 201 1 659
spec 1231 677 1232
= 1 1
= 1 198
imp 926 1235
spec 668 1 669
spec 1236 1 1237
refl 1
law 1239
mp 1234 1238 1240
mp 1229 1233 1241
mp 922 1228 1242
subst 323 845 327 921 1243
subst 323 327 314 843 1244
mp 320 321 1245
intro 1246
mp 275 318 1247
+ 280 0
= 1249 276
imp 1250 89
all 1251
imp 1252 89
+ 276 8
= 286 1254
imp 1255 89
all 1256
imp 1257 89
imp 111 1258
imp 1253 1259
+ 502 0
= 1261 297
imp 1262 89
all 1263
imp 1264 89
+ 504 0
+ 297 8
= 1266 1267
imp 1268 89
all 1269
imp 1270 89
imp 98 1271
imp 1265 1272
all 1273
s 297
+ 1275 0
= 1276 102
imp 1277 89
all 1278
imp 1279 89
+ 1275 20
+ 1281 0
= 1282 125
imp 1283 89
all 1284
imp 1285 89
imp 98 1286
imp 1280 1287
all 1288
all 1289
spec 134 313 248
spec 1290 237 1291
spec 1274 8 1292
spec 1260 0 1293
mp 244 1294 248
mp 98 1295 248
mp 271 1248 1296
mp 263 265 1297
intro 1298
mp 160 256 1299
intro 1300
gen 1301
gen 1302
mp 247 248 1303
* 20 102
* 117 1305
+ 1306 229
= 1307 0
* 0 20
* 8 1305
+ 1309 1310
* 117 20
+ 1312 8
* 102 1313
= 0 1314
= 1314 0
* 8 102
+ 0 1317
* 20 1318
* 20 117
+ 8 1320
* 102 1321
= 1322 0
* 20 1317
+ 70 1324
* 102 1320
+ 229 1326
= 1327 0
+ 1309 1324
+ 1317 1326
+ 1317 0
= 1330 1331
= 1326 0
* 226 102
* 1305 0
* 102 0
* 20 1336
= 1335 1337
* 229 0
* 102 59
= 1339 1340
all 1341
spec 86 8 248
spec 1342 20 1343
spec 1338 102 1344
* 69 102
* 102 20
* 1347 117
* 0 117
= 1348 1349
* 0 102
= 1336 1351
spec 66 20 248
spec 1352 8 1353
refl 1346
law 1355
subst 1350 69 226 1354 1356
= 0 1348
* 1347 0
* 102 70
= 1359 1360
* 117 8
* 1362 0
* 117 59
= 1363 1364
all 1365
spec 86 20 248
spec 1366 8 1367
spec 1361 102 1368
subst 1358 1346 1324 1369 1356
subst 1333 1346 1334 1357 1370
subst 1333 1334 1310 1345 1371
refl 1329
law 1373
subst 1332 1324 1310 1372 1374
+ 0 1326
= 1327 1376
spec 1352 0 1353
refl 1325
law 1379
subst 1377 70 1309 1378 1380
subst 1328 1329 1311 1375 1381
* 102 11
+ 229 1336
= 1383 1384
* 117 11
* 117 0
+ 1362 1387
= 1386 1388
all 1389
spec 74 20 248
spec 1390 0 1391
spec 1385 1317 1392
subst 1323 1325 1311 1382 1393
= 1314 1336
= 1313 0
+ 1320 0
+ 0 1320
= 1397 1398
spec 18 1317 248
spec 1399 0 1400
= 1313 16
= 1387 1349
spec 66 102 248
spec 1403 8 1404
refl 230
law 1406
subst 1402 229 1317 1405 1407
subst 1396 1331 1318 1401 1408
refl 231
law 1410
subst 1395 230 1318 1409 1411
subst 1316 1319 1311 1394 1412
subst 1315 231 1311 1413 1411
+ 1310 1309
* 102 117
* 20 1416
+ 1417 0
+ 0 1417
= 1418 1419
spec 18 1310 248
spec 1420 1309 1421
+ 1310 70
+ 1417 229
= 1424 1418
refl 1423
law 1426
subst 1425 70 1309 1378 1427
+ 0 229
= 1307 1429
= 1306 0
* 8 1347
* 117 102
* 20 1433
= 1434 70
spec 1403 20 1404
refl 1432
law 1437
subst 1435 1347 1305 1436 1438
* 1317 20
* 1320 0
* 20 1387
= 1441 1442
spec 1342 102 1343
spec 1443 20 1444
* 229 20
* 1312 102
= 1447 1351
refl 1446
law 1449
subst 1448 229 1317 1405 1450
= 0 1447
* 1312 0
* 117 70
= 1453 1454
* 205 8
* 1456 0
* 205 59
= 1457 1458
all 1459
spec 86 102 248
spec 1460 8 1461
spec 1455 20 1462
subst 1452 1446 227 1463 1450
subst 1431 1446 1440 1451 1464
subst 1431 1440 1432 1445 1465
subst 1431 1432 1310 1439 1466
refl 228
law 1468
subst 1430 227 1310 1467 1469
subst 1308 1423 1415 1428 1470
subst 1308 1415 1311 1422 1471
subst 1308 1311 231 1414 1472
gen 1473
gen 1474
gen 1475
gen 1476
mp 236 1304 1477
intro 1478
intro 1479
v n7
* 1481 8
+ 1482 205
* 204 8
+ 1484 117
+ 1483 1485
= 1486 0
* 206 0
+ 1488 208
+ 1481 204
* 1490 8
+ 205 117
+ 1491 1492
= 1493 0
+ 70 208
+ 229 1492
= 1496 230
refl 1495
law 1498
subst 1497 208 8 248 1499
+ 64 1492
= 1493 1501
refl 1489
law 1503
subst 1502 206 20 248 1504
subst 1494 1495 215 1500 1505
* 0 205
* 0 204
+ 102 117
+ 1508 1509
+ 1507 1510
= 0 1493
+ 1507 1508
+ 1513 1509
* 8 204
* 8 1481
+ 1515 1516
+ 1517 0
+ 1516 0
+ 1515 1519
= 1518 1520
* 20 1481
+ 1522 8
+ 1523 0
+ 1522 11
= 1524 1525
all 1526
spec 26 1507 248
spec 1527 1508 1528
spec 1521 1509 1529
+ 1513 208
+ 1517 1492
= 1532 1518
+ 205 0
+ 0 205
= 1534 1535
spec 18 117 248
spec 1536 102 1537
refl 1531
law 1539
subst 1533 208 1509 1538 1540
+ 0 1492
= 1493 1542
= 1491 0
+ 205 204
* 1545 0
+ 204 1481
* 1547 8
= 1548 0
+ 212 210
+ 1484 1482
= 1551 0
+ 1507 210
+ 1515 1482
+ 1515 0
= 1554 1555
* 1481 0
* 0 1481
= 1557 1558
spec 66 204 248
spec 1559 0 1560
refl 1553
law 1562
subst 1556 210 1508 1561 1563
+ 0 1482
= 1551 1565
= 210 1508
spec 66 205 248
spec 1567 0 1568
refl 1550
law 1570
subst 1566 212 1507 1569 1571
subst 1552 1553 1513 1564 1572
* 1547 0
+ 210 1557
= 1574 1575
+ 1481 8
* 1577 0
+ 1557 59
= 1578 1579
all 1580
spec 80 205 248
spec 1581 204 1582
spec 1576 0 1583
subst 1549 1550 1513 1573 1584
= 1491 64
+ 1481 0
+ 0 1481
= 1587 1588
spec 18 204 248
spec 1589 205 1590
refl 1488
law 1592
subst 1586 206 1545 1591 1593
subst 1544 1546 1513 1585 1594
subst 1543 1488 1513 1595 1504
subst 1494 1531 1514 1541 1596
subst 1494 1514 1511 1530 1597
subst 1512 1489 1511 1598 1504
+ 1508 117
+ 1507 102
+ 1600 1601
+ 1516 205
+ 1515 117
+ 1603 1604
= 1605 0
+ 1507 1509
+ 1508 1607
+ 1516 1555
= 1609 1520
v n8
* 20 1611
+ 1612 11
+ 1612 0
+ 8 1614
= 1613 1615
all 1616
spec 37 1508 248
spec 1617 1507 1618
spec 1610 1509 1619
+ 117 1601
+ 1508 1621
+ 205 1604
+ 1516 1623
= 1624 1519
= 1623 0
+ 1507 208
+ 1515 1492
= 1628 1555
refl 1627
law 1630
subst 1629 208 1509 1538 1631
+ 205 1555
+ 1515 1534
= 1633 1634
+ 204 11
+ 204 0
+ 8 1637
= 1636 1638
all 1639
spec 37 117 248
spec 1640 1507 1641
spec 1635 102 1642
subst 1626 1627 1607 1632 1643
refl 1622
law 1645
subst 1625 1621 1607 1644 1646
+ 1603 0
+ 1516 1534
= 1648 1649
+ 1612 8
+ 1651 0
= 1652 1613
all 1653
spec 26 1508 248
spec 1654 117 1655
spec 1650 1601 1656
subst 1606 1622 1608 1647 1657
subst 1606 1608 1511 1620 1658
+ 1600 213
+ 1603 1485
= 1661 1648
+ 0 117
= 1485 1663
refl 213
law 1665
subst 1664 212 1507 1569 1666
refl 1660
law 1668
subst 1662 213 1601 1667 1669
+ 0 1485
= 1486 1671
= 1483 1535
refl 211
law 1674
subst 1673 210 1508 1561 1675
refl 214
law 1677
subst 1672 211 1600 1676 1678
subst 1487 1660 1602 1670 1679
subst 1487 1602 1511 1659 1680
subst 1487 1511 1489 1599 1681
subst 1487 1489 215 1506 1682
intro 1683
intro 1684
gen 1685
gen 1686
gen 1687
gen 1688
gen 1689
gen 1690
gen 1691
mp 225 1480 1692
intro 1693
+ 353 8
= 0 1695
= 1695 0
spec 6 0 248
= 1695 16
spec 52 20 248
refl 198
law 1701
subst 1699 197 1 1700 1702
subst 1697 5 0 1698 1703
subst 1696 198 0 1704 1702
subst 185 0 198 1705 248
intro 1706
gen 1707
gen 1708
gen 1709
mp 203 1694 1710
intro 1711
= 9 0
spec 18 0 248
spec 17 54 1714
= 0 237
s 2
s 818
= 1718 153
refl 1717
law 1720
subst 1719 2 0 776 1721
addS 0 1
law 1723
subst 632 1717 153 1722 1724
refl 312
law 1726
subst 1716 312 153 1725 1727
subst 1713 312 194 1715 1728
gen 1729
mp 196 1712 1730
intro 1731
= 208 0
+ 8 20
+ 20 102
= 1735 28
refl 1734
law 1737
subst 1736 20 0 248 1738
+ 0 102
= 208 1740
refl 186
law 1742
subst 1741 102 8 248 1743
subst 1733 1734 11 1739 1744
intro 1745
intro 1746
gen 1747
gen 1748
gen 1749
gen 1750
mp 193 1732 1751
intro 1752
= 0 8
imp 1754 89
spec 175 0 248
spec 174 8 1756
= 11 102
imp 1758 89
all 1759
imp 1760 89
imp 249 1761
spec 166 8 248
spec 1762 0 1763
mp 160 1764 248
mp 164 1757 1765
imp 185 111
spec 100 8 248
spec 1767 0 1768
refl 0
law 1770
subst 1754 0 8 248 1771
mp 94 1769 1772
mp 98 248 1773
intro 1774
mp 1755 1766 1775
intro 1776
gen 1777
gen 1778
mp 183 1753 1779
intro 1780
s 102
+ 1782 0
= 1783 20
imp 1784 89
all 1785
imp 1786 89
spec 158 0 248
mp 152 1788 248
s 117
+ 1790 0
= 1791 102
imp 1792 89
all 1793
imp 1794 89
spec 1793 0 248
+ 1790 8
= 1797 0
= 0 102
= 0 123
refl 125
law 1801
subst 1800 125 20 248 1802
refl 20
law 1804
subst 1799 20 125 1803 1805
= 1797 118
= 0 20
refl 8
law 1809
subst 1808 8 153 248 1810
+ 54 1740
+ 102 153
+ 117 9
= 0 1814
= 1814 0
+ 102 194
+ 54 8
+ 117 1818
= 1819 0
+ 54 103
+ 117 8
+ 54 1822
= 1823 194
= 118 1663
spec 18 102 248
spec 1825 0 1826
refl 1821
law 1828
subst 1824 103 1740 1827 1829
+ 117 194
+ 54 118
= 1831 1832
+ 205 11
+ 8 1534
= 1834 1835
all 1836
spec 37 102 248
spec 1837 54 1838
spec 1833 0 1839
subst 1820 1821 1812 1830 1840
= 1814 118
refl 1813
law 1843
subst 1842 153 194 1729 1844
subst 1816 1817 1812 1841 1845
subst 1815 1813 1812 1846 1844
+ 592 0
+ 54 117
+ 1849 8
= 1850 0
+ 1849 0
= 1852 1832
+ 1818 0
+ 54 11
= 1854 1855
all 1856
spec 26 54 248
spec 1857 102 1858
spec 1853 0 1859
subst 1851 1821 1812 1830 1860
= 1797 16
= 1790 0
spec 1825 54 1826
= 0 297
= 297 0
+ 102 1
s 1867
+ 117 1
s 1869
= 1870 153
add0 102
law 1872
refl 1868
law 1874
subst 1871 1867 102 1873 1875
addS 102 1
law 1877
subst 1866 1868 1782 1876 1878
refl 276
law 1880
subst 1865 276 1782 1879 1881
subst 1863 276 592 1864 1882
refl 1783
law 1884
subst 1862 1782 592 1883 1885
subst 1798 1848 1812 1861 1886
subst 1798 1812 1813 1847 1887
subst 1807 153 8 1811 1888
subst 1798 125 20 1806 1889
mp 1784 1796 1890
intro 1891
mp 1795 248 1892
intro 1893
gen 1894
mp 156 1789 1895
intro 1896
dne 1897
mp 1787 248 1898
intro 1899
= 102 103
subst 1754 0 1 248 1771
= 0 1867
+ 20 1
add0 20
law 1905
refl 1904
law 1907
subst 1903 1904 20 1906 1908
subst 1901 1 0 1902 1909
subst 497 28 8 248 1910
mp 40 248 1911
intro 1912
dne 1913
mp 1787 248 1914
intro 1915
mp 152 1900 1916
intro 1917
dne 1918
mp 1787 248 1919
intro 1920
gen 1921
mp 97 248 1922
intro 1923
dne 1924
intro 1925
intro 1926
gen 1927
gen 1928
mp 176 1781 1929
intro 1930
imp 172 89
= 11 136
imp 1933 89
all 1934
imp 1935 89
imp 1932 1936
all 1937
imp 166 1938
all 1939
imp 92 89
= 11 1
imp 1942 89
all 1943
imp 1944 89
imp 1941 1945
all 1946
ind 166
spec 92 0 248
mp 92 248 1949
intro 1950
dne 1951
intro 1952
gen 1953
mp 1947 1948 1954
= 28 1782
imp 1956 89
all 1957
imp 1958 89
= 11 1790
imp 1960 89
all 1961
imp 1962 89
spec 143 0 248
spec 142 20 1964
= 118 8
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
= 11 117
imp 1971 89
all 1972
imp 1973 89
imp 1970 1974
spec 1975 0 248
= 1791 8
imp 1977 89
all 1978
imp 1979 89
= 1791 9
imp 1981 89
all 1982
imp 1983 89
imp 1969 1984
spec 143 20 248
spec 1985 0 1986
mp 111 1987 248
subst 1980 153 8 1811 1988
mp 1787 248 1989
intro 1990
mp 249 1976 1991
mp 1761 1965 1992
subst 1963 153 8 1811 1993
mp 1959 248 1994
intro 1995
gen 1996
mp 156 1789 1997
intro 1998
dne 1999
mp 1936 248 2000
intro 2001
= 11 1782
imp 2003 89
all 2004
imp 2005 89
spec 92 9 248
subst 2006 1 0 1902 2007
mp 1936 248 2008
intro 2009
mp 152 2002 2010
intro 2011
dne 2012
intro 2013
gen 2014
intro 2015
gen 2016
mp 1940 1955 2017
mp 167 1931 2018
intro 2019
= 153 1
imp 2021 89
= 9 153
imp 2023 89
all 2024
imp 2025 89
imp 2022 2026
imp 158 2027
all 2028
imp 1234 89
= 1 153
imp 2031 89
all 2032
imp 2033 89
imp 2030 2034
ind 158
mp 1234 248 1240
intro 2037
dne 2038
intro 2039
mp 2035 2036 2040
= 153 153
spec 2024 0 248
refl 153
law 2044
mp 2042 2043 2045
intro 2046
intro 2047
intro 2048
gen 2049
mp 2029 2041 2050
mp 159 2020 2051
intro 2052
nz 0
law 2054
+ 8 153
= 2056 818
+ 0 9
= 2058 2
= 9 1
imp 2059 2060
+ 0 136
= 2062 16
= 136 8
imp 2063 2064
all 2065
spec 49 153 248
spec 2066 1 2067
spec 2061 8 2068
+ 20 9
= 2070 0
+ 136 8
= 2072 0
= 0 1904
refl 818
law 2075
subst 2074 818 8 820 2076
subst 2073 8 818 2077 248
+ 54 16
= 0 2072
+ 644 8
= 2081 0
+ 54 21
= 2083 194
= 28 45
spec 18 8 248
spec 2085 0 2086
refl 1855
law 2088
subst 2084 11 16 2087 2089
+ 644 0
+ 54 28
= 2091 2092
spec 1857 8 1858
spec 2093 0 2094
subst 2082 1855 2079 2090 2095
= 2072 16
= 136 0
spec 2085 54 2086
= 0 240
s 1904
= 2101 153
refl 1718
law 2103
subst 2102 818 8 820 2104
addS 8 1
law 2106
subst 638 1718 9 2105 2107
refl 237
law 2109
subst 2100 237 9 2108 2110
subst 2098 237 1818 2099 2111
refl 10
law 2113
subst 2097 9 1818 2112 2114
subst 2073 1854 2079 2096 2115
subst 2080 10 2079 2116 2114
+ 8 194
+ 20 1818
= 2119 0
+ 20 194
= 2121 2092
+ 102 11
+ 8 103
= 2123 2124
all 2125
spec 37 8 248
spec 2126 54 2127
spec 2122 0 2128
subst 2120 1855 2079 2090 2129
= 2070 28
refl 2056
law 2132
subst 2131 153 194 1729 2133
subst 2071 2118 2079 2130 2134
subst 2071 2079 10 2117 2135
subst 2071 10 818 2078 2136
mp 2057 2069 2137
mp 2021 2055 2138
mp 89 248 2139
intro 2140
gen 2141
mp 147 248 2142
intro 2143
dne 2144
intro 2145
gen 2146
mp 150 2053 2147
intro 2148
= 1783 136
imp 2150 89
all 2151
imp 2152 89
spec 2151 0 248
+ 1782 8
= 2155 153
= 0 125
refl 28
law 2158
subst 2157 28 8 248 2159
subst 1808 8 28 2160 1810
= 2155 0
+ 54 45
s 28
s 125
= 0 2165
= 2165 0
+ 45 54
+ 8 102
+ 2169 54
= 2170 0
+ 0 644
= 2118 1855
spec 37 0 248
spec 36 54 2174
spec 2173 20 2175
+ 0 240
+ 8 276
= 2178 11
= 103 1740
spec 18 20 248
spec 2180 54 2181
refl 2177
law 2183
subst 2179 240 644 2182 2184
+ 2169 0
= 2186 2124
spec 26 0 248
spec 25 20 2188
spec 2187 54 2189
subst 2171 2177 2172 2185 2190
subst 2171 2172 2163 2176 2191
s 45
= 0 2170
+ 45 1
s 2195
+ 2169 1
s 2197
= 2198 153
add0 45
law 2200
refl 2196
law 2202
subst 2199 2195 45 2201 2203
addS 45 1
law 2205
subst 2171 2196 2193 2204 2206
refl 2168
law 2208
subst 2194 2168 2193 2207 2209
= 2165 153
spec 2180 0 2181
refl 2164
law 2213
subst 2211 28 45 2212 2214
subst 2167 2193 2168 2210 2215
subst 2167 2168 2163 2192 2216
subst 2166 2164 2163 2217 2214
+ 592 8
= 2219 0
+ 54 125
= 2221 194
refl 2092
law 2223
subst 2222 28 45 2212 2224
= 1848 1821
spec 1857 20 1858
spec 2226 0 2227
subst 2220 2092 2163 2225 2228
= 2155 16
= 1782 0
= 0 276
= 276 0
= 1868 153
refl 2101
law 2235
subst 2234 1904 20 1906 2236
addS 20 1
law 2238
subst 2233 2101 136 2237 2239
refl 240
law 2241
subst 2232 240 136 2240 2242
subst 2231 240 644 2182 2243
refl 137
law 2245
subst 2230 136 644 2244 2246
subst 2162 2091 2163 2229 2247
subst 2162 2163 2164 2218 2248
subst 2156 28 8 2161 2249
mp 138 2154 2250
intro 2251
mp 2153 248 2252
intro 2253
gen 2254
mp 97 248 2255
intro 2256
dne 2257
intro 2258
gen 2259
gen 2260
mp 144 2149 2261
intro 2262
+ 205 102
+ 2264 0
= 2265 123
imp 2266 89
all 2267
imp 2268 89
+ 204 117
+ 2270 0
= 2271 2264
imp 2272 89
all 2273
imp 2274 89
+ 2264 11
= 2276 123
spec 2273 11 248
+ 2270 21
= 2279 1740
+ 205 8
= 0 205
+ 204 20
= 0 2283
refl 2281
law 2285
subst 2284 2281 117 248 2286
refl 117
law 2288
subst 2282 117 2281 2287 2289
+ 2283 0
= 2279 2291
= 0 1822
refl 103
law 2294
subst 2293 103 20 248 2295
subst 1799 20 103 2296 1805
= 2279 0
+ 102 205
+ 8 2299
+ 0 2300
+ 2281 103
+ 2283 1822
= 0 2303
= 2303 0
+ 8 205
+ 2306 1740
+ 20 204
+ 8 117
+ 2308 2309
= 2310 0
+ 0 2299
+ 8 2312
spec 2126 0 2127
spec 35 2299 2314
+ 205 1740
+ 8 2316
+ 204 2309
+ 20 2318
= 2319 28
= 2318 0
+ 0 2264
+ 8 2270
= 2323 11
+ 0 204
= 1637 2325
spec 18 205 248
spec 2326 102 2327
refl 2322
law 2329
subst 2324 2264 2299 2328 2330
+ 1481 11
+ 8 1587
= 2332 2333
all 2334
spec 37 205 248
spec 2335 0 2336
spec 1639 102 2337
subst 2321 2322 2312 2331 2338
refl 2317
law 2340
subst 2320 2316 2312 2339 2341
+ 2308 0
+ 20 1637
= 2343 2344
+ 125 0
= 2346 2123
all 2347
spec 26 8 248
spec 2348 205 2349
spec 2345 1740 2350
subst 2311 2317 2313 2342 2351
subst 2311 2313 2301 2315 2352
+ 2306 103
+ 2308 1822
= 2355 2343
refl 2354
law 2357
subst 2356 103 1740 1827 2358
+ 0 1822
= 2303 2360
spec 2326 8 2327
refl 2302
law 2363
subst 2361 2281 2306 2362 2364
subst 2305 2354 2307 2359 2365
subst 2305 2307 2301 2353 2366
subst 2304 2302 2301 2367 2364
+ 2299 16
+ 117 204
+ 2370 1734
= 2371 0
+ 0 2306
+ 102 2373
+ 8 2308
+ 117 2375
= 2376 0
+ 102 2306
+ 0 2378
+ 117 2308
+ 8 2380
= 2381 11
+ 117 28
+ 20 118
= 2383 2384
spec 1837 8 1838
spec 2385 205 2386
refl 2379
law 2388
subst 2382 2378 2300 2387 2389
+ 117 11
+ 8 118
= 2391 2392
spec 1837 0 1838
spec 2393 2306 2394
subst 2377 2379 2301 2390 2395
+ 205 16
+ 102 2397
+ 204 1734
+ 117 2399
= 2400 118
= 2399 0
+ 0 2281
+ 8 2283
= 2404 11
refl 2403
law 2406
subst 2405 2281 2306 2362 2407
spec 1639 8 2337
subst 2402 2403 2373 2408 2409
refl 2398
law 2411
subst 2401 2397 2373 2410 2412
+ 2370 0
+ 117 1637
= 2414 2415
+ 2281 0
= 2417 1834
all 2418
spec 26 102 248
spec 2419 205 2420
spec 2416 16 2421
subst 2372 2398 2374 2413 2422
subst 2372 2374 2301 2396 2423
+ 2299 11
+ 2370 21
= 2426 2414
refl 2425
law 2428
subst 2427 11 16 2087 2429
+ 0 21
= 2279 2431
refl 2276
law 2433
subst 2432 2264 2299 2328 2434
subst 2298 2425 2369 2430 2435
subst 2298 2369 2301 2424 2436
subst 2298 2301 2302 2368 2437
subst 2292 103 20 2297 2438
subst 2280 2281 117 2290 2439
mp 2277 2278 2440
intro 2441
mp 2275 248 2442
intro 2443
gen 2444
mp 106 248 2445
intro 2446
dne 2447
mp 2269 248 2448
intro 2449
gen 2450
mp 121 248 2451
intro 2452
dne 2453
intro 2454
intro 2455
gen 2456
gen 2457
gen 2458
gen 2459
mp 135 2263 2460
intro 2461
= 118 20
imp 2463 89
all 2464
imp 2465 89
= 1534 102
imp 2467 89
all 2468
imp 2469 89
= 2391 20
spec 2468 11 248
+ 205 21
= 2473 0
= 2473 16
= 0 117
+ 205 20
= 0 2477
refl 1822
law 2479
subst 2478 1822 102 248 2480
refl 102
law 2482
subst 2476 102 1822 2481 2483
+ 0 2309
+ 1822 0
+ 2477 8
= 0 2487
= 2487 0
+ 2309 0
+ 20 205
+ 2491 8
= 2492 0
+ 8 1663
spec 35 117 2314
+ 20 2281
= 2496 28
spec 1536 0 1537
refl 2392
law 2499
subst 2497 118 1663 2498 2500
+ 2491 0
+ 20 1534
= 2502 2503
spec 2348 117 2349
spec 2504 0 2505
subst 2493 2392 2494 2501 2506
subst 2493 2494 2485 2495 2507
= 2487 16
spec 1536 8 1537
refl 2486
law 2511
subst 2509 1822 2309 2510 2512
subst 2489 2490 2485 2508 2513
subst 2488 2486 2485 2514 2512
+ 117 16
+ 205 1734
= 2517 0
+ 8 2477
= 2519 11
refl 2360
law 2521
subst 2520 1822 2309 2510 2522
spec 1640 0 1641
spec 1836 8 2524
subst 2518 2360 2485 2523 2525
= 2473 1534
refl 2391
law 2528
subst 2527 11 16 2087 2529
subst 2474 2516 2485 2526 2530
subst 2474 2485 2486 2515 2531
subst 2475 1822 102 2484 2532
subst 2474 103 20 2297 2533
mp 2471 2472 2534
intro 2535
mp 2470 248 2536
intro 2537
gen 2538
mp 106 248 2539
intro 2540
dne 2541
mp 2466 248 2542
intro 2543
gen 2544
mp 106 248 2545
intro 2546
dne 2547
intro 2548
intro 2549
gen 2550
gen 2551
gen 2552
mp 116 2462 2553
intro 2554
= 818 0
spec 96 1 248
= 1904 0
subst 2558 8 0 248 820
mp 2556 2557 2559
intro 2560
intro 2561
gen 2562
gen 2563
mp 101 2555 2564
intro 2565
spec 90 0 248
mp 6 2567 1698
intro 2568
gen 2569
mp 93 2566 2570
intro 2571
* 69 153
* 8 153
* 20 2574
= 2573 2575
imp 84 2576
all 2577
* 59 1
* 0 1
* 8 2580
= 2579 2581
ind 84
* 69 1
= 2584 0
* 8 1
* 20 1
= 2587 70
= 0 2586
mul0 0
law 2590
refl 2580
law 2592
subst 2589 2580 1 2591 2593
refl 2586
law 2595
subst 2588 1 2580 2594 2596
= 0 2587
mul0 8
law 2599
subst 2598 2586 1 2600 2596
subst 926 2586 2581 2597 2601
mul0 59
law 2603
subst 2585 1 2581 2602 2604
mp 2582 2583 2605
* 1347 9
= 2607 0
+ 82 69
* 1347 8
+ 2610 1347
= 2611 0
+ 83 69
* 102 69
+ 2614 1347
= 2615 0
+ 59 8
* 20 2617
+ 69 20
* 102 2619
= 2620 1336
* 20 9
= 0 2622
mulS 8 0
law 2624
refl 2574
law 2626
subst 2623 2574 2617 2625 2627
refl 2618
law 2629
subst 2621 2617 2574 2628 2630
= 0 2620
+ 69 0
* 102 2633
+ 2614 1336
= 2634 2635
spec 1390 59 1391
spec 2636 8 2637
subst 2632 2618 2613 2638 2630
subst 2616 2618 2575 2631 2639
+ 0 1347
= 2611 2641
refl 2609
law 2643
subst 2642 82 83 248 2644
subst 2612 2613 2575 2640 2645
mulS 69 0
law 2647
subst 2608 2609 2575 2646 2648
intro 2649
gen 2650
mp 2578 2606 2651
gen 2652
gen 2653
mp 87 2572 2654
intro 2655
* 186 8
= 2657 0
* 0 21
* 8 186
= 2660 0
+ 1309 64
+ 1317 226
= 2663 0
+ 70 64
+ 229 226
= 2666 230
spec 66 0 248
spec 65 8 2668
refl 2665
law 2670
subst 2667 64 59 2669 2671
+ 0 226
= 2663 2673
spec 65 20 2668
refl 2662
law 2676
subst 2674 1309 70 2675 2677
subst 2664 2665 77 2672 2678
* 8 103
+ 1317 59
= 2680 2681
spec 74 0 248
spec 73 20 2683
spec 2682 8 2684
subst 2661 2662 77 2679 2685
* 186 0
* 0 186
= 2687 2688
spec 66 21 248
spec 2689 0 2690
subst 2658 2659 77 2686 2691
gen 2692
gen 2693
gen 2694
mp 81 2656 2695
intro 2696
* 20 2056
* 20 153
+ 69 2699
= 2698 2700
imp 72 2701
all 2702
* 8 2
+ 59 2586
= 2704 2705
ind 72
* 20 818
= 2708 0
= 69 0
+ 59 1
+ 69 1
= 2712 2633
refl 2711
law 2714
subst 2713 1 2586 2601 2715
= 0 2712
add0 59
law 2718
subst 2717 2711 59 2719 2715
subst 2710 2711 2705 2716 2720
= 2708 70
refl 2704
law 2723
subst 2722 2 0 776 2724
subst 2709 59 2705 2721 2725
mp 2706 2707 2726
* 102 2070
= 2728 0
* 20 12
s 21
* 102 2731
= 2732 0
+ 68 20
* 102 21
+ 2735 102
= 2736 0
+ 71 20
+ 1347 229
+ 2739 102
= 2740 0
+ 70 20
+ 69 2742
+ 229 102
+ 1347 2744
+ 1347 0
= 2745 2746
* 102 9
= 0 2748
mulS 20 0
law 2750
refl 2699
law 2752
subst 2749 2699 2742 2751 2753
refl 2743
law 2755
subst 2747 2742 2699 2754 2756
+ 2739 0
+ 1347 230
= 2758 2759
+ 1433 8
+ 2761 0
+ 1433 11
= 2762 2763
all 2764
spec 26 69 248
spec 2765 70 2766
spec 2760 20 2767
subst 2741 2743 2700 2757 2768
= 2736 1740
refl 2734
law 2771
subst 2770 68 71 248 2772
subst 2737 2738 2700 2769 2773
mulS 20 11
law 2775
subst 2733 2734 2700 2774 2776
= 2728 1336
addS 8 0
law 2779
refl 2698
law 2781
subst 2778 2056 12 2780 2782
subst 2729 2730 2700 2777 2783
intro 2784
gen 2785
mp 2703 2727 2786
gen 2787
gen 2788
mp 75 2697 2789
intro 2790
* 153 8
= 2574 2792
imp 65 2793
all 2794
= 2580 51
ind 65
= 2586 0
= 0 330
refl 51
law 2800
subst 2799 51 1 832 2801
subst 2798 1 51 2802 2591
mp 2796 2797 2803
= 2622 0
= 2619 0
+ 64 8
* 9 20
= 0 2808
spec 62 0 248
spec 61 8 2810
refl 2792
law 2812
subst 2809 2792 2807 2811 2813
= 2619 45
refl 2617
law 2816
subst 2815 59 64 248 2817
subst 2806 2807 2792 2814 2818
subst 2805 2617 2792 2819 2625
intro 2820
gen 2821
mp 2795 2804 2822
gen 2823
mp 67 2791 2824
intro 2825
* 9 153
+ 2574 153
= 2827 2828
imp 61 2829
all 2830
* 153 1
+ 2580 1
= 2832 2833
ind 61
* 9 1
= 2836 0
+ 2586 1
= 0 2838
add0 2580
law 2840
refl 2833
law 2842
subst 2839 2833 2580 2841 2843
subst 926 2580 2833 2844 2594
mul0 153
law 2846
subst 2837 1 2833 2845 2847
mp 2834 2835 2848
* 136 9
= 2850 0
+ 58 9
* 136 8
+ 2853 136
= 2854 0
+ 60 9
+ 69 8
+ 2857 136
= 2858 0
+ 60 8
s 2860
+ 2857 20
s 2862
= 2863 0
+ 2617 0
s 2865
+ 2619 8
s 2867
= 2868 0
+ 2617 153
+ 2619 9
= 2871 2058
refl 2870
law 2873
subst 2872 2617 2574 2628 2874
= 0 2871
addS 2617 0
law 2877
subst 2876 2870 2866 2878 2874
subst 2869 2870 2828 2875 2879
= 2863 153
+ 2857 0
+ 2633 8
= 2882 2883
+ 1347 8
+ 2885 0
+ 2746 8
= 2886 2887
all 2888
spec 32 59 248
spec 2889 0 2890
spec 2884 8 2891
refl 2861
law 2893
subst 2881 2860 2865 2892 2894
subst 2864 2866 2828 2880 2895
addS 60 8
law 2897
subst 2859 2861 2828 2896 2898
= 2854 2062
refl 2852
law 2901
subst 2900 58 60 248 2902
subst 2855 2856 2828 2899 2903
mulS 9 0
law 2905
subst 2851 2852 2828 2904 2906
intro 2907
gen 2908
mp 2831 2849 2909
gen 2910
mp 63 2826 2911
intro 2912
* 54 153
= 2914 153
imp 56 2915
all 2916
* 54 1
= 2918 1
ind 56
mul0 54
law 2921
mp 2919 2920 2922
* 54 9
= 2924 0
= 952 0
s 429
s 333
= 2928 0
s 55
s 324
= 2931 153
refl 2930
law 2933
subst 2932 55 0 248 2934
= 2928 153
add0 55
law 2937
refl 2927
law 2939
subst 2936 429 55 2938 2940
subst 2929 2930 153 2935 2941
addS 55 1
law 2943
subst 2926 2927 153 2942 2944
mulS 54 0
law 2946
subst 2925 989 153 2945 2947
intro 2948
gen 2949
mp 2917 2923 2950
mp 57 2913 2951
intro 2952
* 1 153
= 2954 1
imp 52 2955
all 2956
* 1 1
= 2958 1
ind 52
mul0 1
law 2961
mp 2959 2960 2962
* 1 9
= 2964 0
= 677 0
add0 51
law 2967
subst 2966 51 1 248 2968
mulS 1 0
law 2970
subst 2965 726 1 2969 2971
intro 2972
gen 2973
mp 2957 2963 2974
mp 53 2953 2975
intro 2976
= 103 28
= 102 20
imp 2978 2979
= 118 11
imp 2981 1208
all 2982
spec 43 20 248
spec 2983 8 2984
spec 2980 0 2985
= 125 0
= 2169 0
spec 17 8 1714
subst 2988 16 11 2989 248
subst 2987 45 11 2990 2212
mp 39 2986 2991
intro 2992
gen 2993
gen 2994
gen 2995
mp 50 2977 2996
intro 2997
+ 20 153
= 2999 2056
imp 3000 40
imp 41 3001
all 3002
= 818 2
imp 3004 94
ind 41
subst 2558 2 0 776 248
subst 185 818 0 3007 2077
intro 3008
mp 3005 3006 3009
= 2164 12
inj 28 11
law 3012
+ 102 9
= 3014 0
subst 3015 2056 12 2780 248
= 0 3014
addS 20 0
law 3018
refl 2999
law 3020
subst 3017 2999 2164 3019 3021
subst 2167 2999 12 3016 3022
mp 3011 3013 3023
mp 39 248 3024
intro 3025
intro 3026
gen 3027
mp 3003 3010 3028
gen 3029
gen 3030
mp 44 2998 3031
intro 3032
+ 102 21
= 3034 0
+ 186 8
= 3036 0
+ 1734 0
+ 1735 0
+ 20 103
= 3039 3040
spec 2348 20 2349
spec 3041 0 3042
= 3036 16
spec 2180 8 2181
refl 22
law 3046
subst 3044 21 1734 3045 3047
subst 3037 3038 34 3043 3048
= 0 3036
+ 186 0
+ 102 28
= 3051 3052
= 2486 2391
all 3054
spec 26 20 248
spec 3055 8 3056
spec 3053 0 3057
subst 3050 22 23 3058 3047
subst 3035 22 34 3049 3059
gen 3060
gen 3061
gen 3062
mp 38 3033 3063
intro 3064
+ 20 16
+ 125 20
= 0 3067
spec 3055 0 3056
spec 2347 8 3069
refl 29
law 3071
subst 3068 29 3066 3070 3072
= 3034 103
refl 23
law 3075
subst 3074 11 16 2087 3076
subst 3035 3066 29 3073 3077
subst 3037 23 29 3078 3058
gen 3079
gen 3080
gen 3081
mp 33 3065 3082
intro 3083
+ 21 153
+ 20 2056
= 3085 3086
imp 24 3087
all 3088
+ 11 1
+ 8 2
= 3090 3091
ind 24
+ 21 1
= 3094 0
= 21 28
= 0 818
refl 2
law 3098
subst 3097 2 0 776 3099
refl 11
law 3101
subst 3096 0 2 3100 3102
add0 11
law 3104
subst 3095 11 3091 3103 3105
mp 3092 3093 3106
+ 186 9
= 3108 0
s 22
s 3036
= 3111 0
s 23
s 3034
= 3114 0
+ 20 12
+ 102 2731
= 3117 103
= 0 2070
subst 3119 2056 12 2780 2133
refl 3116
law 3121
subst 3118 12 2056 3120 3122
= 0 3117
addS 20 11
law 3125
subst 3124 3116 3113 3126 3122
subst 3115 3116 3086 3123 3127
= 3111 153
refl 3110
law 3130
subst 3129 22 23 248 3131
subst 3112 3113 3086 3128 3132
addS 21 0
law 3134
subst 3109 3110 3086 3133 3135
intro 3136
gen 3137
mp 3089 3107 3138
gen 3139
gen 3140
mp 27 3084 3141
intro 3142
+ 153 8
= 2056 3144
imp 17 3145
all 3146
= 2 5
ind 17
= 0 812
refl 5
law 3151
subst 3150 5 0 1698 3152
subst 2556 0 5 3153 776
mp 3148 3149 3154
= 2731 0
s 16
+ 9 20
= 0 3158
spec 14 0 248
spec 13 8 3160
refl 3144
law 3162
subst 3159 3144 3157 3161 3163
= 2731 153
refl 12
law 3166
subst 3165 11 16 248 3167
subst 3156 3157 3144 3164 3168
subst 2071 12 3144 3169 2780
intro 3170
gen 3171
mp 3147 3155 3172
gen 3173
mp 19 3143 3174
intro 3175
+ 9 153
s 2056
= 3177 3178
imp 13 3179
all 3180
+ 153 1
= 3182 1717
ind 13
+ 9 1
= 3185 0
subst 2023 0 2 3100 2045
add0 153
law 3188
subst 3186 153 1717 3187 3189
mp 3183 3184 3190
+ 136 9
= 3192 0
s 10
s 2072
= 3195 0
s 12
s 2731
= 3198 153
refl 3197
law 3200
subst 3199 12 2056 3120 3201
= 3195 153
refl 3194
law 3204
subst 3203 10 12 248 3205
subst 3196 3197 3178 3202 3206
addS 9 0
law 3208
subst 3193 3194 3178 3207 3209
intro 3210
gen 3211
mp 3181 3191 3212
gen 3213
mp 15 3176 3214
intro 3215
+ 1 153
= 3217 153
imp 6 3218
all 3219
ind 6
mp 574 3221 782
+ 1 9
= 3223 0
s 5
s 812
= 3226 153
refl 3225
law 3228
subst 3227 5 0 248 3229
addS 1 0
law 3231
subst 3224 3225 153 3230 3232
intro 3233
gen 3234
mp 3220 3222 3235
mp 7 3216 3236
intro 3237
gen 776
mp 4 3238 3239"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * (n2 * n1)) + (n1 * n3)) = (n1 * ((n0 * n2) + n3))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n2) = (n0 + (Nat.succ 0)))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * (n2 * n1)) + (n1 * n3)) = (n1 * ((n0 * n2) + n3)))))))) :=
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
