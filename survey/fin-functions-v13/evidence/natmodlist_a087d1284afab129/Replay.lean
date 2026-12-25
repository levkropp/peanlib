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
v n5
= 3 82
imp 83 10
all 84
imp 85 10
* 1 40
s 87
= 25 88
imp 89 10
all 90
imp 91 10
v n9
* 2 88
+ 94 14
= 93 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 92 100
imp 101 10
* 1 26
s 103
= 32 104
imp 105 10
all 106
imp 107 10
* 2 104
+ 109 6
= 33 110
imp 111 10
all 112
imp 113 10
imp 114 10
imp 108 115
imp 116 10
+ 6 14
s 118
+ 119 2
s 1
* 121 26
s 122
= 120 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 118
= 33 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
imp 117 136
imp 102 137
imp 86 138
all 139
all 140
all 141
z
s 143
+ 144 2
* 144 0
s 146
= 145 147
imp 148 10
all 149
imp 150 10
* 2 147
+ 152 143
= 4 153
imp 154 10
all 155
imp 156 10
imp 157 10
imp 151 158
imp 159 10
= 25 4
imp 161 10
all 162
imp 163 10
* 4 6
+ 14 165
* 4 2
+ 143 167
= 166 168
imp 169 10
all 170
imp 171 10
imp 172 10
all 173
imp 174 10
imp 49 175
imp 164 176
all 177
all 178
+ 14 2
= 180 4
imp 181 10
all 182
imp 183 10
* 24 82
s 185
= 32 186
imp 187 10
all 188
imp 189 10
* 2 186
+ 191 6
= 26 192
imp 193 10
all 194
imp 195 10
imp 196 10
imp 190 197
imp 198 10
imp 199 175
imp 184 200
all 201
all 202
imp 179 203
imp 160 204
imp 142 205
all 206
all 207
all 208
all 209
all 210
all 211
* 6 14
s 213
+ 214 2
= 215 123
imp 216 10
all 217
imp 218 10
+ 128 213
= 33 220
imp 221 10
all 222
imp 223 10
imp 224 10
imp 219 225
imp 226 10
imp 117 227
imp 102 228
imp 86 229
all 230
all 231
all 232
s 144
+ 234 2
= 235 147
imp 236 10
all 237
imp 238 10
+ 152 144
= 4 240
imp 241 10
all 242
imp 243 10
imp 244 10
imp 239 245
imp 246 10
+ 144 167
= 166 248
imp 249 10
all 250
imp 251 10
imp 252 10
all 253
imp 254 10
imp 49 255
imp 164 256
all 257
all 258
imp 199 255
imp 184 260
all 261
all 262
imp 259 263
imp 247 264
imp 233 265
all 266
all 267
all 268
all 269
all 270
all 271
imp 272 10
imp 212 273
imp 274 10
imp 275 10
imp 81 276
imp 277 10"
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
+ 17 148
+ 17 238
= 717 718
imp 719 89
all 720
imp 721 89
imp 722 89
all 723
imp 724 89
all 725
all 726
* 364 5
+ 127 728
* 364 1
+ 112 730
= 729 731
imp 732 89
all 733
imp 734 89
imp 735 89
all 736
imp 737 89
+ 112 728
+ 17 730
= 739 740
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
= 729 740
imp 748 89
all 749
imp 750 89
imp 751 89
all 752
imp 753 89
imp 747 754
imp 738 755
all 756
all 757
all 758
all 759
+ 133 728
+ 112 17
+ 762 730
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 738 770
all 771
all 772
all 773
all 774
+ 17 127
+ 776 728
+ 17 112
+ 778 730
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 738 786
all 787
all 788
all 789
all 790
* 512 5
+ 364 792
* 512 1
+ 127 794
= 793 795
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
+ 112 792
+ 17 794
= 803 804
imp 805 89
all 806
imp 807 89
imp 808 89
all 809
imp 810 89
+ 364 112
+ 812 792
+ 133 794
= 813 814
imp 815 89
all 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 811 821
imp 802 822
all 823
all 824
all 825
all 826
all 827
+ 146 728
+ 348 730
= 829 830
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 738 837
all 838
all 839
all 840
all 841
* 17 127
+ 843 728
* 17 112
+ 845 730
= 844 846
imp 847 89
all 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 738 853
all 854
all 855
all 856
all 857
* 364 112
+ 859 792
+ 146 794
= 860 861
imp 862 89
all 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 811 868
imp 802 869
all 870
all 871
all 872
all 873
all 874
= 665 364
imp 876 89
all 877
imp 878 89
* 283 690
s 880
= 169 881
imp 882 89
all 883
imp 884 89
v n9
* 1 881
+ 887 17
= 886 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 885 893
imp 894 89
* 283 512
s 896
= 7 897
imp 898 89
all 899
imp 900 89
* 1 897
+ 902 5
= 519 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 901 908
imp 909 89
+ 5 17
s 911
+ 912 1
s 283
* 914 512
s 915
= 913 916
imp 917 89
all 918
imp 919 89
* 1 916
+ 921 911
= 519 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 920 927
imp 928 89
imp 910 929
imp 895 930
imp 879 931
all 932
all 933
all 934
* 51 112
s 936
= 216 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 0
= 127 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
= 169 127
imp 951 89
all 952
imp 953 89
* 127 5
+ 17 955
* 127 1
+ 0 957
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 699 965
imp 954 966
all 967
all 968
= 25 127
imp 970 89
all 971
imp 972 89
= 7 381
imp 974 89
all 975
imp 976 89
* 1 381
+ 978 5
= 512 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 965
imp 973 987
all 988
all 989
imp 969 990
imp 950 991
imp 935 992
all 993
all 994
all 995
all 996
all 997
all 998
* 5 17
s 1000
+ 1001 1
= 1002 916
imp 1003 89
all 1004
imp 1005 89
+ 921 1000
= 519 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1006 1012
imp 1013 89
imp 910 1014
imp 895 1015
imp 879 1016
all 1017
all 1018
all 1019
s 51
+ 1021 1
= 1022 937
imp 1023 89
all 1024
imp 1025 89
+ 942 51
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
+ 51 957
= 956 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 699 1042
imp 954 1043
all 1044
all 1045
imp 986 1042
imp 973 1047
all 1048
all 1049
imp 1046 1050
imp 1034 1051
imp 1020 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
imp 1059 89
imp 999 1060
imp 1061 89
hyp
mp 716 1063 1063
s 168
* 1065 364
s 1066
= 7 1067
imp 1068 89
all 1069
imp 1070 89
* 1 1067
+ 1072 5
= 512 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1071 1078
imp 1079 89
imp 1080 965
imp 954 1081
all 1082
imp 989 1083
all 1084
= 2 112
imp 1086 89
all 1087
imp 1088 89
* 51 127
s 1090
= 7 1091
imp 1092 89
all 1093
imp 1094 89
* 1 1091
+ 1096 5
= 364 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1095 1102
imp 1103 89
+ 0 238
= 717 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1104 1112
imp 1089 1113
all 1114
ind 989
= 1 5
= 216 1091
imp 1118 89
all 1119
imp 1120 89
+ 1096 0
= 364 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1121 1127
imp 1128 89
* 51 364
s 1130
= 169 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 17
= 512 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
= 7 1131
imp 1145 89
all 1146
imp 1147 89
+ 1136 5
= 512 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1148 1154
imp 1155 89
imp 1156 104
imp 1144 1157
* 51 512
s 1159
= 169 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 17
= 519 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
= 7 1160
imp 1174 89
all 1175
imp 1176 89
+ 1165 5
= 519 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1177 1183
imp 1184 89
imp 1185 104
imp 1173 1186
all 1187
* 283 519
s 1189
= 169 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 17
= 690 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
= 7 1190
imp 1204 89
all 1205
imp 1206 89
+ 1195 5
= 690 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1207 1213
imp 1214 89
imp 1215 104
imp 1203 1216
all 1217
all 1218
= 886 462
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 460 1224
imp 1225 89
= 886 617
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 616 1231
imp 1232 89
imp 1233 104
imp 1226 1234
all 1235
all 1236
all 1237
spec 630 127 1063
spec 1238 112 1239
spec 1219 0 1240
spec 1188 1 1241
spec 1158 0 1242
mp 1104 1243 1063
mp 1129 1244 1063
refl 1
law 1246
subst 1117 1 0 1245 1247
+ 17 957
= 956 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
spec 726 5 1063
spec 1256 0 1257
subst 965 0 1 1248 1258
intro 1259
intro 1260
gen 1261
mp 1115 1116 1262
= 7 881
imp 1264 89
all 1265
imp 1266 89
+ 887 5
= 886 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 89
all 1276
* 168 886
s 1278
= 7 1279
imp 1280 89
all 1281
imp 1282 89
v n10
* 1 1279
+ 1285 5
= 1284 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1283 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
v n11
= 1297 318
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 307 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
all 1307
spec 335 519 1063
spec 1308 512 1309
spec 1296 5 1310
+ 0 730
= 739 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
* 561 519
s 1320
= 7 1321
imp 1322 89
all 1323
imp 1324 89
* 1 1321
+ 1326 5
= 690 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1325 1332
imp 1333 89
imp 1334 89
all 1335
* 168 690
s 1337
= 7 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 5
= 886 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
= 1284 318
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 307 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
all 1364
spec 335 512 1063
spec 1365 364 1366
spec 1354 17 1367
+ 127 792
+ 0 794
= 1369 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
* 519 5
+ 17 1378
* 519 1
+ 0 1380
= 1379 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
= 1 112
s 561
* 1390 519
s 1391
= 913 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 911
= 690 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
= 665 1392
imp 1406 89
all 1407
imp 1408 89
+ 1397 112
= 690 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1409 1415
imp 1416 89
s 563
* 1418 690
s 1419
= 562 1420
imp 1421 89
all 1422
imp 1423 89
* 1 1420
+ 1425 127
= 886 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1424 1431
imp 1432 89
= 7 1420
imp 1434 89
all 1435
imp 1436 89
+ 1425 5
= 886 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1437 1443
imp 1444 89
= 112 1
imp 1445 1446
imp 1433 1447
s 512
s 1449
* 1450 886
s 1451
= 169 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 17
= 1284 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
= 7 1452
imp 1466 89
all 1467
imp 1468 89
+ 1457 5
= 1284 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1469 1475
imp 1476 89
imp 1477 104
imp 1465 1478
all 1479
* 283 1284
s 1481
= 169 1482
imp 1483 89
all 1484
imp 1485 89
* 1 1482
+ 1487 17
= 1297 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1486 1493
imp 1494 89
= 7 1482
imp 1496 89
all 1497
imp 1498 89
+ 1487 5
= 1297 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1499 1505
imp 1506 89
imp 1507 104
imp 1495 1508
all 1509
all 1510
v n12
= 1512 462
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 460 1517
imp 1518 89
= 1512 617
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 616 1524
imp 1525 89
imp 1526 104
imp 1519 1527
all 1528
all 1529
all 1530
spec 630 519 1063
spec 1531 512 1532
spec 1511 283 1533
spec 1480 17 1534
spec 1448 13 1535
mp 1417 1536 1063
* 561 886
s 1538
= 169 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 17
= 1284 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
= 562 512
imp 1553 89
all 1554
imp 1555 89
+ 563 1
= 1557 519
imp 1558 89
all 1559
imp 1560 89
* 563 1284
s 1562
= 665 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 112
= 1297 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
* 563 690
s 1577
= 7 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 5
= 886 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
+ 5 112
s 1592
+ 1593 1
= 1594 1420
imp 1595 89
all 1596
imp 1597 89
+ 1425 1592
= 886 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1598 1604
imp 1605 89
imp 1591 1606
imp 1576 1607
imp 1561 1608
+ 1449 1
= 1610 690
imp 1611 89
all 1612
imp 1613 89
* 1449 1297
s 1615
= 169 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 17
= 1512 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
* 1449 886
s 1630
= 7 1631
imp 1632 89
all 1633
imp 1634 89
* 1 1631
+ 1636 5
= 1284 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1635 1642
imp 1643 89
= 913 1452
imp 1645 89
all 1646
imp 1647 89
+ 1457 911
= 1284 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 1644 1656
imp 1629 1657
imp 1614 1658
all 1659
= 665 886
imp 1661 89
all 1662
imp 1663 89
* 283 1512
s 1665
= 169 1666
imp 1667 89
all 1668
imp 1669 89
v n13
* 1 1666
+ 1672 17
= 1671 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1670 1678
imp 1679 89
* 914 1284
s 1681
= 913 1682
imp 1683 89
all 1684
imp 1685 89
* 1 1682
+ 1687 911
= 1297 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1686 1693
imp 1694 89
imp 1507 1695
imp 1680 1696
imp 1664 1697
all 1698
all 1699
spec 1700 112 1063
spec 1660 5 1701
spec 1609 1 1702
mp 1556 1703 1063
mp 1552 1704 1063
mp 1334 1705 1063
mp 1405 1537 1706
refl 17
law 1708
subst 1389 17 13 1707 1709
+ 112 127
+ 1711 1378
+ 17 1380
= 1712 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
+ 0 0
add0 0
law 1722
= 803 1370
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
+ 17 792
= 1731 1370
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
+ 112 1378
= 1739 1381
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
+ 127 1378
= 1747 1713
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
+ 0 17
+ 1755 1380
= 1712 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1754 1763
imp 1746 1764
* 690 5
+ 127 1766
* 690 1
+ 0 1768
= 1767 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
+ 112 1766
+ 17 1768
= 1777 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 127 112
+ 1786 1766
+ 1755 1768
= 1787 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1785 1795
imp 1776 1796
all 1797
* 886 5
+ 364 1799
* 886 1
+ 127 1801
= 1800 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
+ 112 1799
+ 17 1801
= 1810 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
+ 812 1799
+ 133 1801
= 1819 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1818 1827
imp 1809 1828
all 1829
all 1830
* 1284 5
+ 364 1832
* 1284 1
+ 127 1834
= 1833 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
+ 112 1832
+ 17 1834
= 1843 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
+ 812 1832
+ 133 1834
= 1852 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1851 1860
imp 1842 1861
all 1862
all 1863
all 1864
spec 827 127 1063
spec 1865 1 1866
spec 1831 0 1867
spec 1798 5 1868
spec 1765 0 1869
= 128 512
imp 1871 89
all 1872
imp 1873 89
+ 364 1
= 1875 519
imp 1876 89
all 1877
imp 1878 89
imp 1591 1388
imp 1879 1880
spec 1881 1 1063
= 128 561
imp 1883 89
all 1884
imp 1885 89
= 1875 563
imp 1887 89
all 1888
imp 1889 89
= 1557 5
imp 1891 89
all 1892
imp 1893 89
= 1875 5
imp 1895 89
all 1896
imp 1897 89
imp 1894 1898
imp 1890 1899
+ 512 1
= 1901 17
imp 1902 89
all 1903
imp 1904 89
= 1901 5
imp 1906 89
all 1907
imp 1908 89
imp 108 1909
imp 1905 1910
all 1911
spec 125 112 1063
spec 1912 283 1913
spec 1900 364 1914
spec 102 112 1063
mp 1886 1915 1916
mp 1556 1917 1063
mp 1874 1882 1918
mp 1334 1919 1063
mp 1738 1870 1920
= 7 1563
imp 1922 89
all 1923
imp 1924 89
+ 1568 5
= 1297 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1925 1931
imp 1932 89
imp 1933 1388
imp 1561 1934
= 169 690
imp 1936 89
all 1937
imp 1938 89
* 168 1297
s 1940
= 7 1941
imp 1942 89
all 1943
imp 1944 89
* 1 1941
+ 1946 5
= 1512 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1945 1952
imp 1953 89
+ 17 1766
= 1955 1769
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1954 1962
imp 1939 1963
all 1964
spec 1965 112 1063
spec 1935 5 1966
mp 1556 1967 1063
mp 1552 1968 1063
mp 1730 1921 1969
subst 1720 1721 0 1723 1970
subst 1388 13 17 1710 1971
mp 1377 1063 1972
intro 1973
gen 1974
mp 1336 1368 1975
intro 1976
dne 1977
mp 1319 1063 1978
intro 1979
gen 1980
mp 1277 1311 1981
intro 1982
dne 1983
intro 1984
intro 1985
gen 1986
intro 1987
gen 1988
mp 1085 1263 1989
intro 1990
intro 1991
intro 1992
gen 1993
gen 1994
gen 1995
gen 1996
gen 1997
gen 1998
mp 999 1063 1999
imp 1080 1042
imp 954 2001
all 2002
imp 1049 2003
all 2004
+ 51 238
= 717 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 1104 2013
imp 1089 2014
all 2015
ind 1049
= 1022 1091
imp 2018 89
all 2019
imp 2020 89
+ 1096 51
= 364 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2021 2027
imp 2028 89
spec 1158 51 1242
mp 1104 2030 1063
mp 2029 2031 1063
subst 1117 1 51 2032 1247
spec 1256 51 1257
subst 1042 51 1 2033 2034
intro 2035
intro 2036
gen 2037
mp 2016 2017 2038
+ 51 730
= 739 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
+ 51 794
= 1369 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
+ 51 1380
= 1379 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
= 1002 1392
imp 2064 89
all 2065
imp 2066 89
+ 1397 1000
= 690 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
spec 1448 64 1535
mp 1417 2076 1063
* 5 112
s 2078
+ 2079 1
= 2080 1420
imp 2081 89
all 2082
imp 2083 89
+ 1425 2078
= 886 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 1591 2092
imp 1576 2093
imp 1561 2094
= 1002 1452
imp 2096 89
all 2097
imp 2098 89
+ 1457 1000
= 1284 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 1644 2107
imp 1629 2108
imp 1614 2109
all 2110
= 1002 1682
imp 2112 89
all 2113
imp 2114 89
+ 1687 1000
= 1297 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2115 2121
imp 2122 89
imp 1507 2123
imp 1680 2124
imp 1664 2125
all 2126
all 2127
spec 2128 112 1063
spec 2111 5 2129
spec 2095 1 2130
mp 1556 2131 1063
mp 1552 2132 1063
mp 1334 2133 1063
mp 2075 2077 2134
subst 1389 17 64 2135 1709
* 112 127
+ 2137 1378
= 2138 1713
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
* 51 51
spec 56 51 1063
= 803 2048
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
= 1731 2048
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
= 1739 2056
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
* 51 17
+ 2169 1380
= 2138 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 1754 2177
imp 2168 2178
+ 51 1768
= 1767 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
* 127 112
+ 2188 1766
+ 2169 1768
= 2189 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 1785 2197
imp 2187 2198
all 2199
+ 859 1799
+ 146 1801
= 2201 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 1818 2209
imp 1809 2210
all 2211
all 2212
+ 859 1832
+ 146 1834
= 2214 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 1851 2222
imp 1842 2223
all 2224
all 2225
all 2226
spec 874 127 1063
spec 2227 1 2228
spec 2213 51 2229
spec 2200 5 2230
spec 2179 51 2231
imp 1591 2063
imp 1879 2233
spec 2234 1 1063
mp 1874 2235 1918
mp 1334 2236 1063
mp 2161 2232 2237
imp 1933 2063
imp 1561 2239
= 1955 2180
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 1954 2247
imp 1939 2248
all 2249
spec 2250 112 1063
spec 2240 5 2251
mp 1556 2252 1063
mp 1552 2253 1063
mp 2154 2238 2254
subst 2145 2146 51 2147 2255
subst 2063 64 17 2136 2256
mp 2055 1063 2257
intro 2258
gen 2259
mp 1336 1368 2260
intro 2261
dne 2262
mp 2047 1063 2263
intro 2264
gen 2265
mp 1277 1311 2266
intro 2267
dne 2268
intro 2269
intro 2270
gen 2271
intro 2272
gen 2273
mp 2005 2039 2274
intro 2275
intro 2276
intro 2277
gen 2278
gen 2279
gen 2280
gen 2281
gen 2282
gen 2283
mp 1059 2000 2284
intro 2285
mp 1062 1064 2286
intro 2287
intro 2288
+ 2188 792
= 2290 861
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
+ 2188 794
= 860 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
* 512 127
+ 2306 1378
* 364 127
+ 2308 1380
= 2307 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
+ 2308 1378
= 2317 1713
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
= 2307 1713
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2324 2331
imp 2316 2332
* 519 364
+ 2334 1766
+ 112 1768
= 2335 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
= 2335 1778
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 1785 2350
imp 2343 2351
all 2352
+ 127 1799
+ 112 1801
= 2354 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
= 2354 1811
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 1818 2369
imp 2362 2370
all 2371
all 2372
spec 759 127 1063
spec 2373 148 2374
spec 2353 69 2375
spec 2333 70 2376
+ 512 1378
+ 364 1380
= 2378 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
* 512 17
+ 2387 1378
* 364 17
+ 2389 1380
= 2388 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2386 2397
+ 519 1766
= 2399 2336
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
* 519 17
+ 2407 1766
+ 348 1768
= 2408 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2406 2416
all 2417
+ 146 1799
+ 348 1801
= 2419 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2362 2427
all 2428
all 2429
spec 841 127 1063
spec 2430 112 2431
spec 2418 17 2432
spec 2398 5 2433
mp 802 2434 1063
mp 2305 2377 2435
+ 112 1380
= 1747 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
+ 843 1378
+ 845 1380
= 2445 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2444 2453
+ 364 1766
= 2455 2336
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
* 17 364
+ 2463 1766
+ 845 1768
= 2464 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2462 2472
all 2473
+ 843 1799
+ 845 1801
= 2475 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2362 2483
all 2484
all 2485
spec 857 127 1063
spec 2486 5 2487
spec 2474 1 2488
spec 2454 17 2489
mp 811 2490 1063
mp 2297 2436 2491
intro 2492
intro 2493
gen 2494
gen 2495
gen 2496
gen 2497
gen 2498
mp 875 2289 2499
intro 2500
* 112 364
+ 2502 792
+ 2137 794
= 2503 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
* 127 512
+ 2512 1378
* 127 364
+ 2514 1380
= 2513 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
* 512 348
+ 2502 2523
= 2524 2504
imp 2525 89
all 2526
imp 2527 89
spec 2520 69 1063
* 364 69
+ 843 2530
* 364 70
+ 845 2532
= 2531 2533
spec 2526 70 1063
= 2524 1
* 17 729
+ 364 2387
* 112 2538
= 2539 1
* 17 731
* 112 1369
= 2542 1
* 1 2463
+ 2544 845
* 512 148
+ 2137 2546
= 1 2547
= 2547 1
+ 845 2544
+ 2137 1
+ 1 2137
= 2551 2552
spec 15 845 1063
spec 2553 2544 2554
= 2547 2551
= 2546 1
* 1 17
* 364 2558
* 512 2078
= 2560 1
* 1 2389
* 512 112
* 5 2563
= 2564 59
* 1 512
= 794 2566
spec 66 364 1063
spec 2567 17 2568
refl 2562
law 2570
subst 2565 2389 2463 2569 2571
* 1 364
* 2573 17
* 5 512
* 2575 1
* 5 794
= 2576 2577
spec 86 1 1063
spec 85 364 2579
spec 2578 17 2580
* 730 17
* 792 112
* 1 112
= 2583 2584
spec 2567 1 2568
refl 2582
law 2587
subst 2585 730 2573 2586 2588
= 1 2583
* 792 1
* 512 59
= 2591 2592
* 1378 1
* 519 59
= 2594 2595
all 2596
spec 86 364 1063
spec 2597 1 2598
spec 2593 17 2599
subst 2590 2582 2559 2600 2588
subst 2561 2582 2574 2589 2601
subst 2561 2574 2562 2581 2602
subst 2561 2562 2544 2572 2603
= 2546 794
= 238 2584
spec 66 17 1063
spec 2606 1 2607
refl 2532
law 2609
subst 2605 70 2558 2608 2610
subst 2557 2559 2544 2604 2611
refl 2533
law 2613
subst 2556 2532 2544 2612 2614
subst 2549 2550 2545 2555 2615
subst 2548 2533 2545 2616 2614
+ 2573 112
* 17 2618
+ 2575 127
* 112 2620
= 2621 1
* 17 2573
+ 2623 845
* 112 2575
+ 2625 2137
= 2626 2552
= 2625 1
* 2558 364
* 2078 1
* 5 238
= 2630 2631
spec 85 17 2579
spec 2632 364 2633
* 70 364
* 148 512
= 2636 2566
refl 2635
law 2638
subst 2637 70 2558 2608 2639
= 1 2636
* 148 1
* 112 59
= 2642 2643
* 955 1
* 127 59
= 2645 2646
all 2647
spec 86 17 1063
spec 2648 1 2649
spec 2644 364 2650
subst 2641 2635 2623 2651 2639
subst 2628 2635 2629 2640 2652
subst 2628 2629 2544 2634 2653
refl 2624
law 2655
subst 2627 2623 2544 2654 2656
+ 2575 1
* 112 2658
+ 2625 238
= 2659 2660
* 127 8
+ 955 957
= 2662 2663
all 2664
spec 74 17 1063
spec 2665 2573 2666
spec 2661 112 2667
subst 2622 2624 2545 2657 2668
= 2542 238
= 1369 1
+ 112 2573
+ 1 127
= 128 2673
spec 15 112 1063
spec 2674 2573 2675
= 1369 128
refl 731
law 2678
subst 2677 730 2573 2586 2679
subst 2671 2672 2618 2676 2680
refl 2541
law 2682
subst 2670 731 2618 2681 2683
subst 2543 2619 2545 2669 2684
subst 2543 2545 2533 2617 2685
= 2539 238
refl 2537
law 2688
subst 2687 729 731 1063 2689
subst 2540 2541 2533 2686 2690
* 5 2463
+ 2692 843
= 1 2539
* 5 364
+ 2695 127
* 17 2696
* 17 512
+ 2698 364
* 112 2699
= 2700 1
* 17 2695
+ 2702 843
* 112 2698
+ 2704 2502
+ 1 2502
= 2705 2706
= 2704 1
* 1000 364
* 845 1
* 17 238
= 2710 2711
all 2644
spec 86 5 1063
spec 2713 17 2714
spec 2712 364 2715
* 69 364
* 348 512
= 2718 2566
spec 2606 5 2607
refl 2717
law 2721
subst 2719 69 1000 2720 2722
= 1 2718
* 348 1
* 112 70
= 2725 2726
spec 2648 5 2649
spec 2727 364 2728
subst 2724 2717 2702 2729 2722
subst 2708 2717 2709 2723 2730
subst 2708 2709 2692 2716 2731
refl 2703
law 2733
subst 2707 2702 2692 2732 2734
+ 2698 1
* 112 2736
+ 2704 238
= 2737 2738
spec 2665 2695 2666
spec 2739 127 2740
subst 2701 2703 2693 2735 2741
= 2538 1
+ 127 2695
+ 1 364
= 1875 2745
spec 15 127 1063
spec 2746 2695 2747
= 2538 1875
spec 2567 5 2568
refl 729
law 2751
subst 2749 728 2695 2750 2752
subst 2743 2744 2696 2748 2753
subst 2687 729 2696 2754 2689
subst 2540 2697 2693 2742 2755
subst 2694 2537 2693 2756 2689
+ 843 2692
+ 2502 1
= 2759 2706
spec 15 843 1063
spec 2760 2692 2761
= 2524 2759
= 2523 1
* 364 1000
* 512 845
= 2766 1
* 5 2389
* 17 2563
= 2769 70
refl 2768
law 2771
subst 2770 2389 2463 2569 2772
* 2695 17
* 2698 1
* 17 794
= 2775 2776
spec 2713 364 2714
spec 2777 17 2778
* 728 17
* 2387 112
= 2781 2584
refl 2780
law 2783
subst 2782 728 2695 2750 2784
= 1 2781
* 2387 1
* 512 70
= 2787 2788
spec 2597 5 2598
spec 2789 17 2790
subst 2786 2780 2765 2791 2784
subst 2767 2780 2774 2785 2792
subst 2767 2774 2768 2779 2793
subst 2767 2768 2692 2773 2794
= 2523 794
refl 2530
law 2797
subst 2796 69 1000 2720 2798
subst 2764 2765 2692 2795 2799
refl 2531
law 2801
subst 2763 2530 2692 2800 2802
subst 2536 2758 2693 2762 2803
subst 2536 2693 2537 2757 2804
subst 2536 2537 2533 2691 2805
mp 2534 2535 2806
intro 2807
mp 2528 2529 2808
intro 2809
mp 2522 1063 2810
intro 2811
gen 2812
mp 734 1063 2813
intro 2814
dne 2815
mp 2511 1063 2816
intro 2817
gen 2818
mp 737 1063 2819
intro 2820
dne 2821
intro 2822
gen 2823
gen 2824
gen 2825
gen 2826
mp 858 2501 2827
intro 2828
+ 859 2523
= 2830 2298
imp 2831 89
all 2832
imp 2833 89
spec 2314 69 1063
+ 146 2530
+ 348 2532
= 2836 2837
spec 2832 70 1063
= 2830 1
* 729 17
* 2538 112
= 2842 1
* 731 17
* 1369 112
= 2845 1
+ 2188 2546
= 1 2847
= 2847 1
+ 1 2546
= 2847 2850
* 1 127
= 957 2852
spec 66 112 1063
spec 2853 17 2854
refl 2837
law 2856
subst 2851 348 845 2855 2857
subst 2849 2533 2550 2615 2858
subst 2849 2550 2545 2555 2859
subst 2848 2837 2545 2860 2857
* 2618 17
* 2620 112
= 2863 1
+ 2574 348
* 2575 112
+ 2866 2188
= 2867 1
+ 2544 348
* 112 512
* 5 2870
+ 2871 2188
+ 2871 1
= 2872 2873
refl 2869
law 2875
subst 2874 348 845 2855 2876
+ 1 2188
= 2867 2878
= 2866 1
subst 2880 2562 2544 2572 2581
refl 2865
law 2882
subst 2879 2574 2544 2881 2883
subst 2868 2869 2545 2877 2884
* 2620 1
+ 2576 957
= 2886 2887
* 17 519
+ 2889 5
* 2890 1
* 2889 1
+ 2892 59
= 2891 2893
all 2894
spec 80 2573 1063
spec 2895 112 2896
spec 2888 17 2897
subst 2864 2865 2545 2885 2898
= 2845 2584
refl 2844
law 2901
subst 2900 731 2618 2681 2902
subst 2846 2862 2545 2899 2903
subst 2846 2545 2837 2861 2904
= 2842 2584
refl 2841
law 2907
subst 2906 729 731 1063 2908
subst 2843 2844 2837 2905 2909
= 1 2842
* 2696 17
* 2699 112
= 2913 1
+ 2774 146
* 2698 112
+ 2916 859
= 2917 1
+ 2692 146
* 17 2870
+ 2920 859
+ 2920 1
= 2921 2922
= 730 2573
spec 66 127 1063
spec 2924 17 2925
refl 2919
law 2927
subst 2923 146 843 2926 2928
+ 1 859
= 2917 2930
= 2916 1
subst 2932 2768 2692 2773 2779
refl 2915
law 2934
subst 2931 2774 2692 2933 2935
subst 2918 2919 2693 2929 2936
* 2699 1
+ 2775 730
= 2938 2939
* 112 519
+ 2941 5
* 2942 1
* 2941 1
+ 2944 59
= 2943 2945
all 2946
spec 80 2695 1063
spec 2947 127 2948
spec 2940 17 2949
subst 2914 2915 2693 2937 2950
subst 2906 729 2696 2754 2908
subst 2843 2912 2693 2951 2952
subst 2911 2841 2693 2953 2908
+ 1 2523
= 2830 2955
refl 2836
law 2957
subst 2956 146 843 2926 2958
subst 2840 2531 2758 2803 2959
subst 2840 2758 2693 2762 2960
subst 2840 2693 2841 2954 2961
subst 2840 2841 2837 2910 2962
mp 2838 2839 2963
intro 2964
mp 2834 2835 2965
intro 2966
mp 2316 1063 2967
intro 2968
gen 2969
mp 734 1063 2970
intro 2971
dne 2972
mp 2305 1063 2973
intro 2974
gen 2975
mp 737 1063 2976
intro 2977
dne 2978
intro 2979
gen 2980
gen 2981
gen 2982
gen 2983
mp 842 2829 2984
intro 2985
+ 1786 792
= 2987 814
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
+ 1786 794
= 813 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
+ 512 127
+ 3003 1378
+ 364 127
+ 3005 1380
= 3004 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
+ 3005 1378
= 3014 1713
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
= 3004 1713
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3021 3028
imp 3013 3029
+ 519 364
+ 3031 1766
= 3032 2336
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
= 3032 1778
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 1785 3046
imp 3039 3047
all 3048
spec 2373 135 2374
spec 3049 18 3050
spec 3030 25 3051
+ 512 17
+ 3053 1378
+ 364 17
+ 3055 1380
= 3054 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 2386 3063
+ 519 17
+ 3065 1766
+ 762 1768
= 3066 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 2406 3074
all 3075
+ 133 1799
+ 762 1801
= 3077 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 2362 3085
all 3086
all 3087
spec 774 127 1063
spec 3088 112 3089
spec 3076 17 3090
spec 3064 5 3091
mp 802 3092 1063
mp 3002 3052 3093
+ 776 1378
+ 778 1380
= 3095 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 2444 3103
+ 17 364
+ 3105 1766
+ 778 1768
= 3106 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 2462 3114
all 3115
+ 776 1799
+ 778 1801
= 3117 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 2362 3125
all 3126
all 3127
spec 790 127 1063
spec 3128 5 3129
spec 3116 1 3130
spec 3104 17 3131
mp 811 3132 1063
mp 2994 3094 3133
intro 3134
intro 3135
gen 3136
gen 3137
gen 3138
gen 3139
gen 3140
mp 828 2986 3141
intro 3142
+ 112 364
+ 3144 792
+ 1711 794
= 3145 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
+ 127 512
+ 3154 1378
+ 127 364
+ 3156 1380
= 3155 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
+ 3144 2387
= 3165 3146
imp 3166 89
all 3167
imp 3168 89
spec 3162 5 1063
spec 3167 1 1063
= 3165 1
+ 17 729
+ 112 2538
= 3174 1
+ 17 731
+ 112 1369
= 3177 1
+ 2573 778
+ 1711 792
= 1 3180
= 3180 1
+ 778 2573
+ 1711 2575
= 3184 1
+ 17 2618
+ 112 2658
+ 2575 113
= 3187 3188
+ 127 8
+ 5 128
= 3190 3191
all 3192
spec 34 17 1063
spec 3193 2573 3194
spec 3189 112 3195
+ 17 2672
+ 127 2575
+ 112 3198
= 3199 113
refl 3197
law 3201
subst 3200 2672 2618 2676 3202
+ 1711 1
+ 112 128
= 3204 3205
+ 127 5
+ 3207 1
= 3208 3190
all 3209
spec 23 17 1063
spec 3210 112 3211
spec 3206 2573 3212
subst 3185 3197 3186 3203 3213
subst 3185 3186 3179 3196 3214
= 3180 3204
refl 779
law 3217
subst 3216 730 2573 2586 3218
subst 3182 3183 3179 3215 3219
subst 3181 779 3179 3220 3218
= 3177 113
refl 3176
law 3223
subst 3222 731 2618 2681 3224
subst 3178 3186 3179 3196 3225
subst 3178 3179 779 3221 3226
= 3174 113
refl 3173
law 3229
subst 3228 729 731 1063 3230
subst 3175 3176 779 3227 3231
+ 2695 776
= 1 3174
+ 17 2696
+ 112 2736
+ 2698 113
= 3236 3237
spec 3193 2695 3194
spec 3238 127 3239
subst 3228 729 2696 2754 3230
subst 3175 3235 3233 3240 3241
subst 3234 3173 3233 3242 3230
+ 776 2695
+ 3144 2698
= 3245 1
+ 17 2744
+ 364 2698
+ 112 3248
= 3249 113
refl 3247
law 3251
subst 3250 2744 2696 2748 3252
+ 3144 1
+ 112 1875
= 3254 3255
spec 3210 127 3211
spec 3256 2695 3257
subst 3246 3247 3235 3253 3258
subst 3246 3235 3233 3240 3259
= 3165 3254
refl 777
law 3262
subst 3261 728 2695 2750 3263
subst 3172 3244 3233 3260 3264
subst 3172 3233 3173 3243 3265
subst 3172 3173 779 3232 3266
mp 780 3171 3267
intro 3268
mp 3169 3170 3269
intro 3270
mp 3164 1063 3271
intro 3272
gen 3273
mp 734 1063 3274
intro 3275
dne 3276
mp 3153 1063 3277
intro 3278
gen 3279
mp 737 1063 3280
intro 3281
dne 3282
intro 3283
gen 3284
gen 3285
gen 3286
gen 3287
mp 791 3143 3288
intro 3289
+ 812 2387
= 3291 2995
imp 3292 89
all 3293
imp 3294 89
spec 3011 5 1063
spec 3293 1 1063
= 3291 1
+ 729 17
+ 2538 112
= 3300 1
+ 731 17
+ 1369 112
= 3303 1
= 1 2987
= 2987 1
+ 1 792
= 2987 3307
spec 2674 17 2675
refl 763
law 3310
subst 3308 762 778 3309 3311
subst 3306 779 3183 3219 3312
subst 3306 3183 3179 3215 3313
subst 3305 763 3179 3314 3311
+ 2618 17
+ 2620 112
= 3317 1
+ 2573 762
+ 2575 1786
= 3320 2658
refl 3319
law 3322
subst 3321 762 778 3309 3323
+ 2620 1
+ 2575 128
= 3325 3326
+ 2890 1
+ 2889 8
= 3328 3329
all 3330
spec 23 2573 1063
spec 3331 112 3332
spec 3327 17 3333
subst 3318 3319 3179 3324 3334
+ 1 112
= 3303 3336
refl 3302
law 3338
subst 3337 731 2618 2681 3339
subst 3304 3316 3179 3335 3340
subst 3304 3179 763 3315 3341
= 3300 3336
refl 3299
law 3344
subst 3343 729 731 1063 3345
subst 3301 3302 763 3342 3346
= 1 3300
+ 2696 17
+ 2699 112
= 3350 1
+ 2695 133
+ 2698 812
= 3353 2736
spec 2746 17 2747
refl 3352
law 3356
subst 3354 133 776 3355 3357
+ 2699 1
+ 2698 1875
= 3359 3360
+ 2942 1
+ 2941 8
= 3362 3363
all 3364
spec 23 2695 1063
spec 3365 127 3366
spec 3361 17 3367
subst 3351 3352 3233 3358 3368
subst 3343 729 2696 2754 3345
subst 3301 3349 3233 3369 3370
subst 3348 3299 3233 3371 3345
+ 1 2387
= 3291 3373
refl 761
law 3375
subst 3374 133 776 3355 3376
subst 3298 777 3244 3264 3377
subst 3298 3244 3233 3260 3378
subst 3298 3233 3299 3372 3379
subst 3298 3299 763 3347 3380
mp 764 3297 3381
intro 3382
mp 3295 3296 3383
intro 3384
mp 3013 1063 3385
intro 3386
gen 3387
mp 734 1063 3388
intro 3389
dne 3390
mp 3002 1063 3391
intro 3392
gen 3393
mp 737 1063 3394
intro 3395
dne 3396
intro 3397
gen 3398
gen 3399
gen 3400
gen 3401
mp 775 3290 3402
intro 3403
+ 112 794
= 793 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
+ 127 1380
= 2378 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
+ 364 1378
= 3421 3413
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
+ 364 1768
= 2399 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
+ 690 1799
+ 512 1801
= 3436 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
* 690 133
+ 519 3445
= 3446 3428
imp 3447 89
all 3448
imp 3449 89
spec 3442 135 1063
* 519 135
+ 512 3452
* 519 25
+ 127 3454
= 3453 3455
spec 3448 25 1063
= 3446 1
* 519 112
+ 512 3459
+ 3460 1378
* 690 127
+ 519 3462
* 690 17
+ 3463 3464
= 3465 1
+ 364 2407
+ 3467 1378
* 690 112
+ 512 3469
+ 3470 3464
= 3471 1
+ 3421 2407
+ 512 3464
+ 3474 3469
= 3475 1
+ 3413 2407
+ 2455 3469
= 3478 1
* 1 519
+ 2889 127
+ 3480 3481
* 690 135
+ 364 3483
= 1 3484
= 3484 1
+ 3480 2889
+ 127 3487
* 5 690
* 112 690
+ 3489 3490
+ 364 3491
= 3492 1
+ 127 2889
+ 3480 3494
+ 364 3490
+ 3489 3496
+ 3489 1
= 3497 3498
spec 2746 2889 2747
refl 3495
law 3501
subst 3499 3494 3481 3500 3502
+ 364 3498
+ 3489 1875
= 3504 3505
+ 512 8
+ 5 1901
= 3507 3508
all 3509
spec 34 127 1063
spec 3510 3480 3511
spec 3506 2889 3512
subst 3493 3495 3482 3503 3513
= 3484 1875
= 3483 1
* 519 42
* 690 1592
= 3518 1
+ 1380 2407
+ 1766 3469
= 3521 1
+ 3480 2407
+ 3489 3469
= 3524 3498
* 1 690
= 1768 3526
spec 66 519 1063
spec 3527 17 3528
refl 3523
law 3530
subst 3525 2407 2889 3529 3531
+ 1 3469
= 3521 3533
spec 3527 1 3528
refl 3520
law 3536
subst 3534 1380 3480 3535 3537
subst 3522 3523 3487 3532 3538
* 690 8
+ 1766 1768
= 3540 3541
* 886 8
+ 1799 1801
= 3543 3544
all 3545
spec 74 519 1063
spec 3546 1 3547
spec 3542 17 3548
subst 3519 3520 3487 3539 3549
= 3483 1768
= 113 3336
spec 15 17 1063
spec 3552 1 3553
refl 3454
law 3555
subst 3551 25 42 3554 3556
subst 3516 3517 3487 3550 3557
refl 3455
law 3559
subst 3515 3454 3487 3558 3560
subst 3486 3488 3482 3514 3561
subst 3485 3455 3482 3562 3560
+ 3480 127
+ 3564 2889
+ 3489 364
+ 3566 3490
= 3567 1
+ 3566 1
= 3569 3505
* 17 886
+ 3571 5
+ 3572 1
+ 3571 8
= 3573 3574
all 3575
spec 23 3480 1063
spec 3576 127 3577
spec 3570 2889 3578
subst 3568 3495 3482 3503 3579
+ 3564 2407
+ 3566 3469
= 3582 3569
refl 3581
law 3584
subst 3583 2407 2889 3529 3585
= 3478 3533
= 2455 1
+ 127 3480
spec 2746 3480 2747
= 2455 1875
refl 3413
law 3592
subst 3591 1380 3480 3535 3593
subst 3588 3589 3564 3590 3594
refl 3477
law 3596
subst 3587 3413 3564 3595 3597
subst 3479 3581 3565 3586 3598
subst 3479 3565 3482 3580 3599
subst 3479 3482 3455 3563 3600
= 3475 3533
refl 3473
law 3603
subst 3602 3421 3413 1063 3604
subst 3476 3477 3455 3601 3605
* 5 519
+ 2889 364
+ 3607 3608
= 1 3475
+ 3607 364
+ 3611 2889
* 17 690
+ 3613 512
+ 3614 3490
= 3615 1
+ 364 2889
+ 3607 3617
+ 512 3490
+ 3613 3619
+ 3613 1
= 3620 3621
+ 1 512
= 1901 3623
spec 15 364 1063
spec 3624 2889 3625
refl 3618
law 3627
subst 3622 3617 3608 3626 3628
+ 3614 1
+ 3613 1901
= 3630 3631
* 112 886
+ 3633 5
+ 3634 1
+ 3633 8
= 3635 3636
all 3637
spec 23 3607 1063
spec 3638 364 3639
spec 3632 2889 3640
subst 3616 3618 3609 3629 3641
+ 3611 2407
+ 3614 3469
= 3644 3630
refl 3643
law 3646
subst 3645 2407 2889 3529 3647
= 3474 1
+ 364 3607
spec 3624 3607 3625
= 3474 1901
spec 3527 5 3528
refl 3421
law 3654
subst 3652 1378 3607 3653 3655
subst 3649 3650 3611 3651 3656
subst 3602 3421 3611 3657 3604
subst 3476 3643 3612 3648 3658
subst 3476 3612 3609 3642 3659
subst 3610 3473 3609 3660 3604
+ 3608 3607
+ 3490 512
+ 3663 3613
= 3664 1
+ 2889 3611
+ 3490 3621
+ 3490 1
+ 3613 3668
= 3667 3669
* 127 886
+ 3671 8
+ 3671 1
+ 5 3673
= 3672 3674
all 3675
spec 34 2889 1063
spec 3676 3607 3677
spec 3670 364 3678
+ 2889 3650
+ 512 3613
+ 3490 3681
= 3682 3668
refl 3680
law 3684
subst 3683 3650 3611 3651 3685
+ 3663 1
+ 3490 1901
= 3687 3688
+ 3671 5
+ 3690 1
= 3691 3672
all 3692
spec 23 2889 1063
spec 3693 364 3694
spec 3689 3607 3695
subst 3665 3680 3666 3686 3696
subst 3665 3666 3609 3679 3697
+ 3608 1378
+ 3663 3464
= 3700 3687
refl 3699
law 3702
subst 3701 1378 3607 3653 3703
+ 1 3464
= 3471 3705
= 3470 1
= 3470 1901
refl 3467
law 3709
subst 3708 2407 2889 3529 3710
subst 3707 3617 3608 3626 3711
refl 3468
law 3713
subst 3706 3467 3608 3712 3714
subst 3472 3699 3662 3704 3715
subst 3472 3662 3609 3698 3716
subst 3472 3609 3473 3661 3717
subst 3472 3473 3455 3606 3718
= 3465 3705
refl 3461
law 3721
subst 3720 3460 3467 1063 3722
subst 3466 3468 3455 3719 3723
+ 2941 512
+ 3607 3725
= 1 3465
+ 3725 3607
* 127 690
+ 3729 519
+ 3730 3613
= 3731 1
+ 3607 512
+ 2941 3733
+ 3729 3621
+ 3729 1
+ 3613 3736
= 3735 3737
* 364 886
+ 3739 8
+ 3739 1
+ 5 3741
= 3740 3742
all 3743
spec 34 2941 1063
spec 3744 3607 3745
spec 3738 512 3746
+ 512 3607
+ 2941 3748
+ 519 3613
+ 3729 3750
= 3751 3736
+ 519 1
+ 1 519
= 3753 3754
spec 15 512 1063
spec 3755 3607 3756
refl 3749
law 3758
subst 3752 3748 3733 3757 3759
+ 3730 1
+ 3729 3753
= 3761 3762
+ 3739 5
+ 3764 1
= 3765 3740
all 3766
spec 23 2941 1063
spec 3767 512 3768
spec 3763 3607 3769
subst 3732 3749 3734 3760 3770
subst 3732 3734 3726 3747 3771
+ 3725 1378
+ 3730 3464
= 3774 3761
refl 3773
law 3776
subst 3775 1378 3607 3653 3777
= 3463 1
+ 512 2941
spec 3755 2941 3756
= 3463 3753
spec 3527 112 3528
refl 3460
law 3784
subst 3782 3459 2941 3783 3785
subst 3779 3780 3725 3781 3786
subst 3720 3460 3725 3787 3722
subst 3466 3773 3728 3778 3788
subst 3466 3728 3726 3772 3789
subst 3727 3461 3726 3790 3722
+ 3607 2941
+ 512 3792
+ 3613 3729
+ 519 3794
= 3795 1
+ 3607 3780
+ 519 3729
+ 3613 3798
= 3799 3621
refl 3797
law 3801
subst 3800 3780 3725 3781 3802
+ 519 3621
+ 3613 3753
= 3804 3805
+ 690 8
+ 690 1
+ 5 3808
= 3807 3809
all 3810
spec 34 512 1063
spec 3811 3607 3812
spec 3806 2941 3813
subst 3796 3797 3726 3803 3814
= 3446 3753
= 3445 1
* 519 1592
* 690 776
= 3819 1
+ 1378 3459
+ 3464 3462
= 3822 1
+ 3607 3459
+ 3613 3462
= 3825 3621
refl 3824
law 3827
subst 3826 3459 2941 3783 3828
+ 1 3462
= 3822 3830
refl 3821
law 3832
subst 3831 1378 3607 3653 3833
subst 3823 3824 3792 3829 3834
* 690 25
+ 3464 1768
= 3836 3837
spec 3546 5 3547
spec 3838 112 3839
subst 3820 3821 3792 3835 3840
= 3445 1768
spec 2674 5 2675
refl 3452
law 3844
subst 3842 135 1592 3843 3845
subst 3817 3818 3792 3841 3846
refl 3453
law 3848
subst 3816 3452 3792 3847 3849
subst 3458 3793 3726 3815 3850
subst 3458 3726 3461 3791 3851
subst 3458 3461 3455 3724 3852
mp 3456 3457 3853
intro 3854
mp 3450 3451 3855
intro 3856
mp 3444 1063 3857
intro 3858
gen 3859
mp 3424 1063 3860
intro 3861
dne 3862
mp 3435 1063 3863
intro 3864
gen 3865
mp 3427 1063 3866
intro 3867
dne 3868
mp 3420 1063 3869
intro 3870
gen 3871
mp 734 1063 3872
intro 3873
dne 3874
mp 3412 1063 3875
intro 3876
gen 3877
mp 737 1063 3878
intro 3879
dne 3880
intro 3881
intro 3882
gen 3883
gen 3884
gen 3885
gen 3886
mp 760 3404 3887
intro 3888
* 17 0
+ 5 3890
+ 5 70
= 3891 3892
imp 3893 89
all 3894
imp 3895 89
spec 723 0 1063
* 5 0
+ 1 3898
= 3899 3899
spec 3894 0 1063
refl 3899
law 3902
mp 3900 3901 3903
intro 3904
mp 3896 3897 3905
intro 3906
gen 3907
gen 3908
mp 727 3889 3909
intro 3910
imp 363 268
imp 229 3912
all 3913
+ 3055 1
= 3915 5
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3914 3920
imp 3921 89
imp 3922 89
imp 229 3923
imp 3924 89
imp 3925 89
all 3926
+ 512 112
+ 3928 1
= 3929 5
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 271 3934
imp 3935 89
imp 3936 89
imp 229 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
spec 281 113 1063
spec 3942 5 3943
* 563 5
s 3945
= 562 3946
imp 3947 89
all 3948
imp 3949 89
* 1 3946
+ 3951 127
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
= 169 519
imp 3960 89
all 3961
imp 3962 89
imp 1351 325
imp 3963 3964
all 3965
all 3966
imp 3967 89
imp 3959 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 699 650
imp 683 3977
all 3978
all 3979
imp 3980 89
all 3981
= 8 364
imp 3983 89
all 3984
imp 3985 89
imp 3986 268
imp 229 3987
all 3988
imp 1351 650
imp 3963 3990
all 3991
all 3992
imp 3993 89
all 3994
imp 3995 89
imp 1909 3996
imp 3989 3997
imp 229 3998
= 3753 5
imp 4000 89
all 4001
imp 4002 89
imp 1293 650
imp 511 4004
all 4005
all 4006
imp 4007 89
all 4008
imp 4009 89
imp 4003 4010
imp 271 4011
imp 229 4012
all 4013
= 3808 5
imp 4015 89
all 4016
imp 4017 89
= 1297 521
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 518 4023
imp 4024 89
imp 4025 650
imp 511 4026
all 4027
all 4028
imp 4029 89
all 4030
imp 4031 89
imp 4018 4032
imp 271 4033
imp 229 4034
all 4035
all 4036
spec 663 127 1063
spec 4037 112 4038
spec 4014 17 4039
spec 3999 1 4040
mp 229 4041 1063
mp 3914 4042 1063
= 1875 3055
imp 4044 89
all 4045
imp 4046 89
= 1901 3928
imp 4048 89
all 4049
imp 4050 89
imp 3933 1909
imp 4051 4052
= 3753 17
imp 4054 89
all 4055
imp 4056 89
imp 108 4003
imp 4057 4058
all 4059
spec 125 127 1063
spec 4060 3207 4061
spec 4053 1 4062
= 3207 3207
spec 4045 5 1063
refl 3207
law 4066
mp 4064 4065 4067
intro 4068
mp 4047 4063 4069
mp 3919 4070 1063
mp 1898 4043 4071
* 1449 5
s 4073
= 1557 4074
imp 4075 89
all 4076
imp 4077 89
* 1 4074
+ 4079 364
= 17 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4078 4085
imp 4086 89
imp 1293 325
imp 1939 4088
all 4089
all 4090
imp 4091 89
imp 4087 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
* 563 112
s 4101
= 562 4102
imp 4103 89
all 4104
imp 4105 89
* 1 4102
+ 4107 127
= 5 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4106 4113
imp 4114 89
= 127 979
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 977 4120
imp 4121 89
= 112 979
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 977 4127
imp 4128 89
imp 4122 4129
imp 3963 4130
all 4131
all 4132
imp 4133 89
imp 4115 4134
imp 4135 89
imp 4136 89
all 4137
imp 3986 416
imp 229 4139
all 4140
= 8 512
imp 4142 89
all 4143
imp 4144 89
imp 4145 497
imp 229 4146
all 4147
* 1449 127
s 4149
= 169 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 17
= 5 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
= 364 521
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 518 4168
imp 4169 89
imp 4170 535
imp 1939 4171
all 4172
all 4173
imp 4174 89
imp 4163 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 264 4180
imp 4148 4181
imp 493 4182
imp 264 368
imp 229 4184
all 4185
= 169 384
imp 4187 89
all 4188
imp 4189 89
* 1 384
+ 4191 17
= 5 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
= 512 692
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 689 4204
imp 4205 89
= 112 692
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 689 4211
imp 4212 89
imp 4206 4213
imp 511 4214
all 4215
all 4216
imp 4217 89
imp 4199 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 363 4223
imp 4186 4224
imp 359 4225
all 4226
spec 551 1 1063
spec 550 5 4228
spec 4227 112 4229
spec 4183 17 4230
mp 225 4231 1063
mp 4141 4232 1063
= 3929 17
imp 4234 89
all 4235
imp 4236 89
= 113 3928
imp 4238 89
all 4239
imp 4240 89
+ 519 127
= 128 4242
imp 4243 89
all 4244
imp 4245 89
+ 4242 1
= 4247 5
imp 4248 89
all 4249
imp 4250 89
imp 4251 635
imp 4246 4252
= 1875 17
imp 4254 89
all 4255
imp 4256 89
imp 108 1898
imp 4257 4258
all 4259
spec 125 17 1063
spec 4260 3055 4261
spec 4253 5 4262
= 3105 3055
spec 4239 364 1063
spec 3552 364 3553
mp 4264 4265 4266
intro 4267
mp 4241 4263 4268
mp 4237 4269 1063
mp 117 4233 4270
s 519
* 4272 5
s 4273
= 1610 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 512
= 17 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
= 169 886
imp 4288 89
all 4289
imp 4290 89
* 168 1284
s 4292
= 7 4293
imp 4294 89
all 4295
imp 4296 89
* 1 4293
+ 4298 5
= 1297 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
imp 4297 4304
imp 4305 89
imp 4306 325
imp 4291 4307
all 4308
all 4309
imp 4310 89
imp 4287 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
spec 4317 1 1063
imp 1351 4129
imp 3963 4321
all 4322
all 4323
imp 4324 89
imp 4115 4325
imp 4326 89
spec 4095 17 1063
mp 4115 1063 1063
= 665 690
imp 4330 89
all 4331
imp 4332 89
= 364 903
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 901 4338
imp 4339 89
= 127 903
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 901 4345
imp 4346 89
imp 4340 4347
imp 4333 4348
= 364 692
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 689 4354
imp 4355 89
imp 4206 4356
imp 4291 4357
all 4358
spec 4359 5 1063
spec 4349 1 4360
mp 3963 4361 1063
* 283 886
s 4363
= 7 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 5
= 1284 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
imp 4377 4340
imp 4333 4378
imp 4306 4206
imp 4291 4380
all 4381
spec 4382 5 1063
spec 4379 1 4383
mp 3963 4384 1063
mp 1351 4385 1063
mp 4122 4362 4386
intro 4387
intro 4388
gen 4389
gen 4390
mp 4324 4329 4391
intro 4392
mp 4327 4328 4393
intro 4394
mp 4097 4320 4395
intro 4396
intro 4397
mp 4133 1063 1063
intro 4399
intro 4400
mp 4135 1063 4401
intro 4402
dne 4403
mp 4133 4398 4404
intro 4405
intro 4329
intro 4407
mp 4135 1063 4408
intro 4409
dne 4410
mp 4115 4406 4411
intro 4412
mp 4136 4413 1063
mp 4319 1063 4414
intro 4415
gen 4416
mp 4138 4271 4417
intro 4418
dne 4419
mp 4100 1063 4420
intro 4421
gen 4422
mp 3982 4072 4423
intro 4424
dne 4425
intro 4426
mp 3919 1063 1063
intro 4428
intro 4429
mp 3921 1063 4430
intro 4431
dne 4432
mp 3919 4427 4433
intro 4434
mp 3914 1063 1063
intro 4436
intro 4437
mp 3921 1063 4438
intro 4439
dne 4440
mp 3914 4435 4441
intro 4442
mp 3922 1063 1063
intro 4444
intro 4445
mp 3924 1063 4446
intro 4447
dne 4448
mp 3922 4443 4449
intro 4450
mp 229 1063 1063
intro 4452
intro 4453
mp 3924 1063 4454
intro 4455
dne 4456
mp 229 4451 4457
intro 4458
mp 3925 4459 1063
mp 3976 1063 4460
intro 4461
gen 4462
mp 3927 3944 4463
intro 4464
dne 4465
gen 4466
gen 4467
gen 4468
gen 4469
mp 716 3911 4470
intro 4471
imp 699 4129
imp 954 4473
all 4474
all 4475
imp 4476 89
all 4477
imp 4478 89
imp 264 4479
all 4480
= 25 17
imp 4482 89
all 4483
imp 4484 89
spec 4480 5 1063
spec 92 5 1063
mp 4485 4486 4487
intro 4488
= 169 561
imp 4490 89
all 4491
imp 4492 89
imp 4493 4473
all 4494
all 4495
imp 4496 89
all 4497
imp 4498 89
imp 423 4499
imp 4480 4500
all 4501
= 2 17
imp 4503 89
all 4504
imp 4505 89
= 169 0
imp 4507 89
all 4508
imp 4509 89
imp 4510 651
all 4511
all 4512
imp 4513 89
all 4514
imp 4515 89
imp 4506 4516
ind 4480
= 0 318
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 307 4523
imp 4524 89
imp 986 4525
imp 4510 4526
all 4527
all 4528
spec 4514 0 1063
= 169 17
imp 4531 89
all 4532
imp 4533 89
spec 181 5 1063
= 665 0
imp 4536 89
all 4537
imp 4538 89
= 665 5
imp 4540 89
all 4541
imp 4542 89
imp 97 4543
imp 4539 4544
= 562 17
imp 4546 89
all 4547
imp 4548 89
= 562 5
imp 4550 89
all 4551
imp 4552 89
imp 108 4553
imp 4549 4554
all 4555
spec 125 6 1063
spec 4556 0 4557
spec 4545 5 4558
mp 4510 4559 1063
spec 97 5 1063
mp 4506 4560 4561
mp 4534 4535 4562
intro 4563
dne 4564
intro 4565
intro 4566
gen 4567
gen 4568
mp 4529 4530 4569
intro 4570
intro 4571
mp 4517 4518 4572
mp 264 1063 1063
= 169 563
imp 4575 89
all 4576
imp 4577 89
imp 1351 535
imp 4578 4579
all 4580
all 4581
imp 4582 89
all 4583
imp 4584 89
imp 910 89
all 4586
imp 699 89
all 4588
imp 4589 89
= 886 318
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 307 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
all 4600
spec 335 364 1063
spec 4601 127 4602
spec 4590 5 4603
= 169 1449
imp 4605 89
all 4606
imp 4607 89
imp 1293 4213
imp 4608 4609
all 4610
all 4611
imp 4612 89
all 4613
imp 4614 89
* 561 364
s 4616
= 169 4617
imp 4618 89
all 4619
imp 4620 89
* 1 4617
+ 4622 17
= 5 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4621 4628
imp 4629 89
imp 4356 4213
imp 683 4631
all 4632
all 4633
imp 4634 89
imp 4630 4635
imp 4636 89
imp 4637 89
all 4638
= 216 364
imp 4640 89
all 4641
imp 4642 89
= 59 512
imp 4644 89
all 4645
imp 4646 89
imp 3986 4647
imp 229 4648
all 4649
* 563 512
s 4651
= 169 4652
imp 4653 89
all 4654
imp 4655 89
* 1 4652
+ 4657 17
= 5 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4656 4663
imp 4664 89
= 512 1344
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
imp 1342 4670
imp 4671 89
= 112 1344
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 1342 4677
imp 4678 89
imp 4672 4679
imp 3963 4680
all 4681
all 4682
imp 4683 89
imp 4665 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 3986 4689
imp 4650 4690
imp 4643 4691
= 216 512
imp 4693 89
all 4694
imp 4695 89
= 59 519
imp 4697 89
all 4698
imp 4699 89
imp 264 4700
imp 229 4701
all 4702
= 5 1196
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 1194 4708
imp 4709 89
= 519 1286
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 1283 4715
imp 4716 89
= 112 1286
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 1283 4722
imp 4723 89
imp 4717 4724
imp 511 4725
all 4726
all 4727
imp 4728 89
imp 4710 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4145 4734
imp 4703 4735
imp 4696 4736
all 4737
= 690 521
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 518 4743
imp 4744 89
imp 4745 535
imp 511 4746
all 4747
all 4748
imp 4749 89
imp 507 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 264 4755
imp 500 4756
imp 493 4757
all 4758
all 4759
spec 551 5 1063
spec 4760 112 4761
spec 4738 17 4762
spec 4692 1 4763
mp 359 4764 1063
= 8 519
imp 4766 89
all 4767
imp 4768 89
imp 4769 4647
imp 229 4770
spec 4771 1 1063
mp 229 4772 1063
= 25 364
imp 4774 89
all 4775
imp 4776 89
imp 1898 108
imp 4777 4778
spec 125 1 1063
spec 124 112 4780
spec 4779 364 4781
mp 363 4782 1063
mp 1874 4783 1063
mp 4145 4773 4784
intro 4785
intro 4786
gen 4787
mp 371 4765 4788
= 3753 127
imp 4790 89
all 4791
imp 4792 89
= 25 690
imp 4794 89
all 4795
imp 4796 89
imp 4018 108
imp 4797 4798
spec 124 512 4780
spec 4799 112 4800
= 8 690
imp 4802 89
all 4803
imp 4804 89
imp 1334 4805
= 8 886
imp 4807 89
all 4808
imp 4809 89
imp 1351 4810
all 4811
= 8 1284
imp 4813 89
all 4814
imp 4815 89
imp 1361 4816
all 4817
all 4818
spec 556 512 1063
spec 4819 364 4820
spec 4812 17 4821
spec 4806 1 4822
mp 910 4823 1063
mp 4769 4801 4824
mp 4793 4825 1063
mp 363 4789 4826
= 169 4272
imp 4828 89
all 4829
imp 4830 89
imp 4306 4679
imp 4831 4832
all 4833
all 4834
imp 4835 89
all 4836
imp 4837 89
spec 4836 1 1063
= 5 364
imp 4840 89
= 665 519
imp 4842 89
all 4843
imp 4844 89
= 512 1268
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 1267 4850
imp 4851 89
= 127 1268
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 1267 4857
imp 4858 89
imp 4852 4859
imp 4845 4860
= 364 1286
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 1283 4866
imp 4867 89
imp 4717 4868
imp 1939 4869
all 4870
spec 4871 5 1063
spec 4861 1 4872
mp 683 4873 1063
imp 1507 4852
imp 4845 4875
imp 1954 4717
imp 1939 4877
all 4878
spec 4879 5 1063
spec 4876 1 4880
mp 683 4881 1063
mp 1293 4882 1063
mp 4356 4874 4883
intro 4884
= 25 512
imp 4886 89
all 4887
imp 4888 89
= 17 1
imp 4890 89
imp 4891 4543
imp 121 4892
spec 210 5 1063
spec 4893 364 4894
= 665 6
imp 4896 89
all 4897
imp 4898 89
imp 4899 121
spec 252 5 1063
spec 4900 364 4901
mp 4608 4902 1063
mp 4889 4895 4903
mp 4841 4904 1063
mp 683 4885 4905
mp 4213 1063 4906
intro 4907
* 6 690
s 4909
= 169 4910
imp 4911 89
all 4912
imp 4913 89
* 1 4910
+ 4915 17
= 127 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4914 4921
imp 4922 89
= 1 17
refl 5
law 4925
subst 4924 5 364 1063 4926
* 4272 690
s 4928
= 7 4929
imp 4930 89
all 4931
imp 4932 89
* 1 4929
+ 4934 5
= 127 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4933 4940
imp 4941 89
= 562 1631
imp 4943 89
all 4944
imp 4945 89
+ 1636 127
= 1284 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4946 4952
imp 4953 89
* 4272 1284
s 4955
= 1557 4956
imp 4957 89
all 4958
imp 4959 89
* 1 4956
+ 4961 364
= 1297 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4960 4967
imp 4968 89
= 7 4956
imp 4970 89
all 4971
imp 4972 89
+ 4961 5
= 1297 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4973 4979
imp 4980 89
= 127 1
imp 4981 4982
imp 4969 4983
s 690
* 4985 1297
s 4986
= 169 4987
imp 4988 89
all 4989
imp 4990 89
* 1 4987
+ 4992 17
= 1512 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4991 4998
imp 4999 89
= 7 4987
imp 5001 89
all 5002
imp 5003 89
+ 4992 5
= 1512 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5004 5010
imp 5011 89
imp 5012 104
imp 5000 5013
all 5014
= 7 1666
imp 5016 89
all 5017
imp 5018 89
+ 1672 5
= 1671 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5019 5025
imp 5026 89
imp 5027 104
imp 1680 5028
all 5029
all 5030
v n14
= 5032 462
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 460 5037
imp 5038 89
= 5032 617
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 616 5044
imp 5045 89
imp 5046 104
imp 5039 5047
all 5048
all 5049
all 5050
spec 630 886 1063
spec 5051 690 5052
spec 5031 364 5053
spec 5015 112 5054
spec 4984 1 5055
mp 4954 5056 1063
mp 1644 5057 1063
subst 4942 112 1 5058 1063
intro 5059
* 6 1284
s 5061
= 169 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 17
= 1297 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
= 1 512
refl 364
law 5077
subst 5076 364 5 4927 5078
subst 5075 5 364 5079 1063
mp 1644 5060 5080
subst 4923 364 5 4927 5081
mp 4213 1063 5082
intro 5083
mp 4841 4908 5084
intro 5085
dne 5086
intro 5087
intro 5088
gen 5089
gen 5090
mp 4612 4839 5091
intro 5092
intro 5093
mp 4634 1063 1063
intro 5095
intro 5096
mp 4636 1063 5097
intro 5098
dne 5099
mp 4634 5094 5100
intro 5101
mp 4630 1063 1063
intro 5103
intro 5104
mp 4636 1063 5105
intro 5106
dne 5107
mp 4630 5102 5108
intro 5109
mp 4637 5110 1063
mp 4838 1063 5111
intro 5112
gen 5113
mp 4639 4827 5114
intro 5115
dne 5116
mp 4615 1063 5117
intro 5118
gen 5119
mp 4587 4604 5120
intro 5121
dne 5122
mp 4585 1063 5123
intro 5124
gen 5125
mp 4478 4574 5126
intro 5127
dne 5128
intro 5129
= 25 168
imp 5131 89
all 5132
imp 5133 89
imp 186 108
imp 5134 5135
spec 124 193 4780
spec 5136 17 5137
spec 102 1 1063
mp 102 5138 5139
mp 423 5140 1063
mp 264 5130 5141
intro 5142
intro 5143
gen 5144
mp 4502 4573 5145
mp 4481 4489 5146
intro 5147
intro 5148
intro 5149
gen 5150
gen 5151
gen 5152
gen 5153
mp 664 4472 5154
intro 5155
+ 470 5
= 5157 364
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 616 5162
imp 5163 89
+ 470 17
= 5165 364
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 460 5170
imp 5171 89
= 665 4617
imp 5173 89
all 5174
imp 5175 89
* 4617 1
+ 5177 112
= 5178 512
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5176 5183
imp 5184 89
= 7 4617
imp 5186 89
all 5187
imp 5188 89
+ 5177 5
= 5190 512
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5189 5195
imp 5196 89
imp 5197 4890
imp 5185 5198
* 4652 1
+ 5200 17
= 5201 519
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 4656 5206
imp 5207 89
= 7 4652
imp 5209 89
all 5210
imp 5211 89
+ 5200 5
= 5213 519
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5212 5218
imp 5219 89
imp 5220 104
imp 5208 5221
all 5222
= 587 690
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 586 5228
imp 5229 89
= 289 690
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 287 5235
imp 5236 89
imp 5237 104
imp 5230 5238
all 5239
all 5240
spec 606 127 1063
spec 5241 302 5242
spec 5223 5 5243
spec 5199 1 5244
+ 4622 5
= 512 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5189 5251
imp 5252 89
imp 5253 5197
* 514 1
+ 5255 5
= 5256 519
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 518 5261
imp 5262 89
imp 528 5263
all 5264
= 690 318
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 307 5270
imp 5271 89
= 309 690
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 307 5277
imp 5278 89
imp 5272 5279
all 5280
all 5281
spec 611 127 1063
spec 5282 112 5283
spec 5265 17 5284
spec 5254 5 5285
mp 469 5286 1063
mp 5172 5245 5287
spec 5254 1 5285
mp 624 5289 1063
mp 5164 5288 5290
intro 5291
intro 5292
gen 5293
gen 5294
gen 5295
gen 5296
gen 5297
mp 631 5156 5298
intro 5299
mp 307 1063 1063
intro 5301
intro 5302
mp 324 1063 5303
intro 5304
dne 5305
mp 307 1063 5306
mp 322 1063 1063
intro 5308
intro 5309
mp 324 1063 5310
intro 5311
dne 5312
spec 5167 1 1063
* 428 5
+ 5315 17
= 5316 1
= 1 364
refl 127
law 5319
subst 5318 127 318 1063 5320
= 5316 42
= 470 461
spec 66 303 1063
spec 5323 1 5324
refl 309
law 5326
subst 5322 308 317 5325 5327
subst 5317 318 127 5321 5328
mp 310 5314 5329
intro 5330
mp 5169 1063 5331
intro 5332
gen 5333
mp 321 5313 5334
intro 5335
dne 5336
mp 313 5307 5337
intro 5338
intro 5339
gen 5340
gen 5341
gen 5342
gen 5343
mp 612 5300 5344
intro 5345
imp 573 89
all 5347
= 112 17
+ 568 17
= 569 5350
= 2673 3336
= 127 112
imp 5352 5353
= 2745 13
= 364 5
imp 5355 5356
all 5357
spec 46 112 1063
spec 5358 17 5359
spec 5354 568 5360
* 563 17
+ 5362 127
= 5363 1
= 512 1
* 563 1
+ 5366 112
+ 5362 112
= 5367 5368
imp 264 4890
imp 121 5370
spec 214 5 1063
spec 5371 1 5372
= 665 563
imp 5374 89
all 5375
imp 5376 89
= 562 1449
imp 5378 89
all 5379
imp 5380 89
+ 3945 112
= 5382 512
+ 5366 127
= 5384 512
imp 5385 204
imp 5383 5386
imp 5381 5387
= 1557 4272
imp 5389 89
all 5390
imp 5391 89
+ 4073 127
= 5393 519
* 1449 1
+ 5395 364
= 5396 519
imp 5397 204
imp 5394 5398
imp 5392 5399
all 5400
= 1610 4985
imp 5402 89
all 5403
imp 5404 89
+ 4273 364
= 5406 690
* 4272 1
+ 5408 17
= 5409 690
imp 5410 204
imp 5407 5411
imp 5405 5412
all 5413
all 5414
s 886
= 562 5416
imp 5417 89
all 5418
imp 5419 89
* 4985 5
+ 5421 112
= 5422 886
* 4985 1
+ 5424 17
= 5425 886
imp 5426 204
imp 5423 5427
imp 5420 5428
all 5429
all 5430
all 5431
= 569 1284
= 572 1284
imp 5434 204
imp 5433 5435
imp 567 5436
all 5437
all 5438
all 5439
all 5440
spec 581 364 1063
spec 5441 127 5442
spec 5432 17 5443
spec 5415 112 5444
spec 5401 1 5445
spec 5388 5 5446
mp 5377 5447 1063
mp 573 5448 1063
mp 570 5449 1063
mp 108 5373 5450
= 1557 1449
imp 5452 89
all 5453
imp 5454 89
= 5363 512
= 5367 512
imp 5457 264
imp 5456 5458
imp 5455 5459
= 1610 4272
imp 5461 89
all 5462
imp 5463 89
+ 4073 364
= 5465 519
+ 5395 127
= 5467 519
imp 5468 204
imp 5466 5469
imp 5464 5470
all 5471
+ 4272 1
= 5473 4985
imp 5474 89
all 5475
imp 5476 89
+ 4273 512
= 5478 690
imp 5479 5411
imp 5477 5480
all 5481
all 5482
spec 5432 112 5443
spec 5483 17 5484
spec 5472 5 5485
spec 5460 1 5486
mp 567 5487 1063
mp 570 5488 1063
mp 573 5489 1063
mp 204 5451 5490
subst 4924 5 1 5491 4926
subst 1117 1 5 5492 1247
refl 5350
law 5494
subst 5369 5 1 5493 5495
= 1 5382
refl 572
law 5498
subst 5497 572 364 1063 5499
subst 5365 572 5350 5496 5500
subst 5364 364 5350 5501 1063
mp 5351 5361 5502
mp 5349 1063 5503
intro 5504
gen 5505
mp 5348 1063 5506
intro 5507
dne 5508
mp 37 1063 5509
intro 5510
gen 5511
mp 590 1063 5512
intro 5513
dne 5514
intro 5515
mp 598 1063 1063
intro 5517
intro 5518
mp 600 1063 5519
intro 5520
dne 5521
mp 598 5516 5522
intro 5523
mp 287 1063 1063
intro 5525
intro 5526
mp 600 1063 5527
intro 5528
dne 5529
mp 287 5524 5530
intro 5531
mp 601 5532 1063
intro 5533
mp 591 1063 1063
intro 5535
intro 5536
mp 593 1063 5537
intro 5538
dne 5539
mp 591 5534 5540
intro 5541
mp 586 1063 1063
intro 5543
intro 5544
mp 593 1063 5545
intro 5546
dne 5547
mp 586 5542 5548
intro 5549
mp 594 5550 1063
intro 5551
intro 5552
gen 5553
gen 5554
gen 5555
gen 5556
mp 607 5346 5557
intro 5558
s 5363
+ 5560 1
= 5561 5363
imp 5562 89
all 5563
imp 5564 89
spec 181 569 1063
+ 5382 1
= 5567 5363
imp 5568 89
all 5569
imp 5570 89
= 5561 5382
imp 5572 89
all 5573
imp 5574 89
* 1449 112
+ 5576 364
s 5577
+ 5578 1
* 1449 17
+ 5580 127
= 5579 5581
imp 5582 89
all 5583
imp 5584 89
+ 5581 1
= 5586 5
imp 5587 89
all 5588
imp 5589 89
= 5579 5
imp 5591 89
all 5592
imp 5593 89
imp 5590 5594
imp 5585 5595
* 4272 127
+ 5597 512
s 5598
+ 5599 1
= 5600 17
imp 5601 89
all 5602
imp 5603 89
= 5600 5
imp 5605 89
all 5606
imp 5607 89
imp 108 5608
imp 5604 5609
all 5610
s 569
spec 125 5612 1063
spec 5611 572 5613
spec 5596 569 5614
+ 5362 563
+ 5616 1
= 5617 5382
imp 5618 89
all 5619
imp 5620 89
= 5561 5616
imp 5622 89
all 5623
imp 5624 89
+ 5576 1449
= 5579 5626
imp 5627 89
all 5628
imp 5629 89
+ 5626 1
= 5631 5
imp 5632 89
all 5633
imp 5634 89
imp 5635 5594
imp 5630 5636
+ 568 561
spec 5611 5638 5613
spec 5637 572 5639
+ 5362 561
+ 5641 1
= 5642 5616
imp 5643 89
all 5644
imp 5645 89
= 5561 5641
imp 5647 89
all 5648
imp 5649 89
+ 5576 563
= 5579 5651
imp 5652 89
all 5653
imp 5654 89
+ 5651 1
= 5656 5
imp 5657 89
all 5658
imp 5659 89
imp 5660 5594
imp 5655 5661
+ 568 283
spec 5611 5663 5613
spec 5662 5638 5664
= 5612 5663
= 5560 1
imp 5667 5594
spec 110 5612 1063
spec 5668 5663 5669
= 1 5641
addS 568 112
law 5672
refl 5663
law 5674
subst 5671 5663 5612 5673 5675
mp 5666 5670 5676
mp 5650 5665 5677
+ 5362 1
= 5679 5362
imp 5680 89
all 5681
imp 5682 89
+ 5576 1
= 5684 5576
imp 5685 89
all 5686
imp 5687 89
+ 5576 5
= 5656 5689
imp 5690 89
all 5691
imp 5692 89
imp 1894 5693
imp 5688 5694
+ 5597 1
= 5696 5597
imp 5697 89
all 5698
imp 5699 89
+ 5597 17
+ 5701 1
+ 5597 5
= 5702 5703
imp 5704 89
all 5705
imp 5706 89
imp 108 5707
imp 5700 5708
all 5709
* 4985 364
+ 5711 1
= 5712 112
imp 5713 89
all 5714
imp 5715 89
+ 5711 17
+ 5717 1
= 5718 135
imp 5719 89
all 5720
imp 5721 89
imp 108 5722
imp 5716 5723
all 5724
all 5725
spec 144 568 1063
spec 5726 568 5727
spec 5710 283 5728
spec 5695 561 5729
spec 92 568 1063
mp 5683 5730 5731
mp 567 5732 1063
mp 5646 5678 5733
mp 5625 5640 5734
+ 3945 1
= 5736 5382
imp 5737 89
all 5738
imp 5739 89
= 5617 3945
imp 5741 89
all 5742
imp 5743 89
= 5631 5580
imp 5745 89
all 5746
imp 5747 89
+ 5580 1
= 5749 5
imp 5750 89
all 5751
imp 5752 89
imp 5753 5635
imp 5748 5754
+ 5597 4272
+ 5756 1
= 5757 17
imp 5758 89
all 5759
imp 5760 89
= 5757 5
imp 5762 89
all 5763
imp 5764 89
imp 108 5765
imp 5761 5766
all 5767
spec 125 5638 1063
spec 5768 571 5769
spec 5755 572 5770
* 563 168
+ 5772 1
= 5773 3945
imp 5774 89
all 5775
imp 5776 89
= 5617 5772
imp 5778 89
all 5779
imp 5780 89
* 1449 283
= 5631 5782
imp 5783 89
all 5784
imp 5785 89
+ 5782 1
= 5787 5
imp 5788 89
all 5789
imp 5790 89
imp 5791 5635
imp 5786 5792
* 561 6
spec 5768 5794 5769
spec 5793 571 5795
= 5638 5794
= 5616 1
imp 5798 5635
spec 110 5638 1063
spec 5799 5794 5800
= 1 5772
mulS 561 5
law 5803
refl 5794
law 5805
subst 5802 5794 5638 5804 5806
mp 5797 5801 5807
mp 5781 5796 5808
= 1557 563
imp 5810 89
all 5811
imp 5812 89
= 1610 1449
imp 5814 89
all 5815
imp 5816 89
= 5787 4073
imp 5818 89
all 5819
imp 5820 89
imp 4543 5821
imp 5817 5822
= 5473 4272
imp 5824 89
all 5825
imp 5826 89
* 4272 17
+ 5828 1
= 5829 4273
imp 5830 89
all 5831
imp 5832 89
imp 108 5833
imp 5827 5834
all 5835
+ 4985 1
= 5837 112
imp 5838 89
all 5839
imp 5840 89
* 4985 17
+ 5842 1
= 5843 148
imp 5844 89
all 5845
imp 5846 89
imp 108 5847
imp 5841 5848
all 5849
all 5850
spec 157 561 1063
spec 5851 561 5852
spec 5836 6 5853
spec 5823 1 5854
spec 92 561 1063
mp 5813 5855 5856
mp 186 5857 1063
mp 5777 5809 5858
mp 5744 5771 5859
= 572 572
spec 5738 17 1063
mp 5861 5862 5499
intro 5863
mp 5740 5860 5864
mp 5621 5735 5865
mp 5575 5615 5866
= 572 569
= 5382 1
imp 5869 5590
spec 110 572 1063
spec 5870 569 5871
= 1 5363
refl 569
law 5874
subst 5873 569 364 1063 5875
subst 5869 364 569 5876 1063
mp 5868 5872 5877
mp 5571 5867 5878
mp 5565 5566 5879
intro 5880
imp 204 89
spec 559 1 1063
spec 558 5 5883
mp 5882 5884 1063
mp 186 5881 5885
intro 5886
dne 5887
intro 5888
intro 5889
intro 5890
gen 5891
gen 5892
gen 5893
gen 5894
gen 5895
gen 5896
mp 582 5559 5897
intro 5898
imp 1117 89
spec 210 1 1063
spec 209 5 5901
imp 272 264
spec 206 5 1063
spec 5903 1 5904
mp 200 5905 1063
mp 204 5902 5906
imp 4890 121
spec 110 5 1063
spec 5908 1 5909
subst 1117 1 5 1063 1247
mp 104 5910 5911
mp 108 1063 5912
intro 5913
mp 5900 5907 5914
intro 5915
gen 5916
gen 5917
mp 560 5899 5918
intro 5919
+ 5 317
= 5921 127
spec 4775 317 1063
* 5 428
+ 17 5924
= 5925 1
= 25 42
spec 15 5 1063
spec 5927 317 5928
subst 5926 318 127 5321 5929
mp 5922 5923 5930
intro 5931
mp 4777 1063 5932
intro 5933
gen 5934
mp 321 5313 5935
intro 5936
dne 5937
intro 5938
gen 5939
gen 5940
gen 5941
gen 5942
mp 557 5920 5943
intro 5944
= 7 127
imp 5946 89
all 5947
imp 5948 89
* 6 364
s 5950
* 5951 1
* 4617 17
s 5953
= 5952 5954
imp 5955 89
all 5956
imp 5957 89
imp 5949 5958
all 5959
imp 5960 89
all 5961
imp 204 368
imp 229 5963
all 5964
* 6 512
s 5966
* 5967 1
* 897 17
s 5969
= 5968 5970
imp 5971 89
all 5972
imp 5973 89
imp 423 5974
all 5975
imp 5976 89
all 5977
imp 5978 89
imp 5965 5979
imp 359 5980
spec 442 17 1063
spec 5981 5 5982
mp 493 5983 1063
mp 500 5984 1063
+ 4622 112
= 5 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5176 5991
imp 5992 89
imp 699 4213
imp 683 5994
all 5995
all 5996
imp 5997 89
imp 5993 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
s 5315
* 427 364
+ 6005 17
* 6004 6006
+ 364 6007
= 6008 462
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 460 6013
imp 6014 89
* 4652 112
s 6016
* 4651 519
+ 6018 127
* 6017 6019
+ 519 6020
= 6021 521
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 518 6026
imp 6027 89
imp 528 6028
imp 511 6029
all 6030
all 6031
imp 6032 89
imp 6015 6033
imp 6034 89
s 308
* 302 127
+ 6037 5
* 6036 6038
+ 127 6039
spec 6001 6040 1063
= 25 427
imp 6042 89
all 6043
imp 6044 89
imp 121 4899
spec 175 5 1063
spec 6046 302 6047
= 128 427
imp 6049 89
all 6050
imp 6051 89
= 113 364
imp 6053 89
all 6054
imp 6055 89
imp 1898 121
imp 6056 6057
= 128 17
imp 6059 89
all 6060
imp 6061 89
imp 108 635
imp 6062 6063
all 6064
spec 125 5 1063
spec 6065 112 6066
spec 6058 302 6067
mp 973 6068 1063
+ 1090 1
= 6070 427
imp 6071 89
all 6072
imp 6073 89
= 128 1090
imp 6075 89
all 6076
imp 6077 89
= 1875 1130
imp 6079 89
all 6080
imp 6081 89
+ 1130 1
= 6083 5
imp 6084 89
all 6085
imp 6086 89
imp 6087 1898
imp 6082 6088
spec 1912 936 1913
spec 6089 302 6090
= 112 936
imp 4982 1898
spec 110 112 1063
spec 6093 936 6094
= 1 1090
spec 56 112 1063
refl 936
law 6098
subst 6096 936 112 6097 6099
mp 6092 6095 6100
mp 6078 6091 6101
= 128 127
imp 6103 89
all 6104
imp 6105 89
= 216 283
imp 6107 89
all 6108
imp 6109 89
= 216 561
imp 6111 89
all 6112
imp 6113 89
= 6083 568
imp 6115 89
all 6116
imp 6117 89
imp 1898 6118
imp 6114 6119
= 216 563
imp 6121 89
all 6122
imp 6123 89
+ 2169 1
= 6125 3945
imp 6126 89
all 6127
imp 6128 89
imp 108 6129
imp 6124 6130
all 6131
= 6125 148
imp 6133 89
all 6134
imp 6135 89
imp 108 6136
imp 493 6137
all 6138
all 6139
spec 157 51 1063
spec 6140 168 6141
spec 6132 112 6142
spec 6120 112 6143
spec 220 17 1063
mp 6110 6144 6145
spec 92 112 1063
mp 6106 6146 6147
mp 6074 6102 6148
mp 6052 6069 6149
mp 6045 6048 6150
mp 460 1063 6151
* 1 6038
+ 6153 127
* 6154 303
+ 6155 5
= 6040 6156
spec 6010 6154 1063
s 470
* 6159 6006
+ 364 6160
* 1 6006
+ 6162 364
* 6163 428
+ 6164 17
= 6161 6165
s 5177
* 4616 512
+ 6168 5
* 6167 6169
+ 512 6170
* 1 6169
+ 6172 512
* 6173 4617
+ 6174 5
= 6171 6175
all 6176
s 5200
* 4651 17
+ 6179 5
* 6178 6180
+ 17 6181
* 1 6180
+ 6183 17
* 6184 4652
+ 6185 5
= 6182 6186
all 6187
all 6188
spec 455 302 1063
spec 6189 127 6190
spec 6177 5 6191
spec 6166 1 6192
mp 6157 6158 6193
intro 6194
mp 6012 6152 6195
intro 6196
mp 6015 1063 6197
= 5255 6020
imp 6199 89
all 6200
imp 6201 89
* 1190 1
= 6203 5
imp 6204 89
all 6205
imp 6206 89
+ 690 5
= 6208 1196
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 1194 6213
imp 6214 89
imp 6207 6215
imp 1203 6216
+ 6168 112
* 5954 6218
* 561 690
s 6220
= 169 6221
imp 6222 89
all 6223
imp 6224 89
* 1 6221
+ 6226 17
= 886 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
* 6221 1
= 6235 5
imp 6236 89
all 6237
imp 6238 89
+ 886 5
= 6240 6227
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6225 6245
imp 6246 89
imp 6239 6247
imp 6234 6248
all 6249
= 169 4364
imp 6251 89
all 6252
imp 6253 89
+ 4369 17
= 1284 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6254 6260
imp 6261 89
* 4364 1
= 6263 5
imp 6264 89
all 6265
imp 6266 89
+ 1284 5
= 6268 6255
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6254 6273
imp 6274 89
imp 6267 6275
imp 6262 6276
all 6277
all 6278
= 1297 462
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 460 6284
imp 6285 89
+ 1297 5
= 6287 462
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 460 6292
imp 6293 89
imp 474 6294
imp 6286 6295
all 6296
all 6297
all 6298
spec 488 512 1063
spec 6299 364 6300
spec 6279 5 6301
spec 6250 1 6302
spec 6217 6219 6303
mp 528 6304 1063
= 5255 6017
imp 6306 89
all 6307
imp 6308 89
* 1449 519
s 6310
* 6311 127
s 6312
= 6203 6313
imp 6314 89
all 6315
imp 6316 89
* 6313 5
= 6203 6318
imp 6319 89
all 6320
imp 6321 89
imp 6317 6322
= 6235 17
imp 6324 89
all 6325
imp 6326 89
= 6235 69
imp 6328 89
all 6329
imp 6330 89
imp 6327 6331
all 6332
spec 249 5951 1063
spec 6333 5954 6334
spec 6323 6218 6335
= 7 512
imp 6337 89
all 6338
imp 6339 89
* 6 519
s 6341
* 6342 1
= 6343 6313
imp 6344 89
all 6345
imp 6346 89
imp 6340 6347
spec 6348 5 1063
mp 511 6349 1063
mp 6309 6336 6350
mp 6202 6305 6351
intro 6352
intro 6353
gen 6354
gen 6355
mp 6032 6198 6356
intro 6357
mp 6035 6041 6358
intro 6359
mp 6003 1063 6360
intro 6361
gen 6362
mp 5962 5985 6363
intro 6364
dne 6365
intro 6366
intro 6367
intro 6368
gen 6369
gen 6370
gen 6371
gen 6372
mp 552 5945 6373
intro 6374
mp 460 1063 1063
intro 6376
intro 6377
mp 468 1063 6378
intro 6379
dne 6380
mp 460 1063 6381
mp 466 1063 1063
intro 6383
intro 6384
mp 468 1063 6385
intro 6386
dne 6387
= 3053 5986
imp 6389 89
all 6390
imp 6391 89
= 5177 17
imp 6393 89
all 6394
+ 519 112
+ 4657 127
= 6396 6397
imp 6398 89
all 6399
imp 6400 89
* 8 4617
+ 6402 112
= 3053 6403
spec 6399 8 1063
* 18 4652
+ 6406 127
= 3336 6407
* 5 4617
+ 6409 112
= 1 519
refl 512
law 6412
subst 6411 512 6410 1063 6413
* 17 4652
+ 6415 127
+ 6416 1
= 6417 6407
* 4652 5
= 1 6419
refl 5177
law 6421
subst 6420 5177 17 1063 6422
subst 1389 17 5177 6423 1709
+ 6416 6419
= 6425 1
* 1 2514
* 5 2514
+ 2695 112
+ 6428 6429
+ 5 6430
+ 2573 6431
+ 6427 6432
+ 1 6433
= 1 6407
= 6407 1
+ 6428 2695
+ 5 6437
+ 2573 6438
+ 6427 6439
+ 1 6440
+ 6441 112
* 364 512
* 5 6443
* 17 6443
+ 6445 2698
+ 17 6446
+ 2575 6447
+ 6444 6448
+ 5 6449
+ 6450 127
= 6451 1
+ 6440 112
+ 1 6453
+ 6449 127
+ 5 6455
= 6456 8
= 6455 1
+ 6439 112
+ 6427 6459
+ 6448 127
+ 6444 6461
+ 6444 1
= 6462 6463
= 6461 1
+ 6438 112
+ 2573 6466
+ 6447 127
+ 2575 6468
= 6469 2658
= 6468 1
+ 6437 112
+ 5 6472
+ 6446 127
+ 17 6474
= 6475 25
+ 6446 1
+ 6445 2736
= 6477 6478
* 512 519
* 112 6480
+ 6481 5
+ 6482 1
+ 6481 8
= 6483 6484
all 6485
spec 23 6428 1063
spec 6486 2695 6487
spec 6479 112 6488
refl 6473
law 6490
subst 6476 6472 6430 6489 6491
+ 6447 1
+ 17 6477
= 6493 6494
+ 112 8
= 159 6496
all 6497
spec 23 5 1063
spec 6498 6437 6499
spec 6495 112 6500
subst 6471 6473 6431 6492 6501
refl 6467
law 6503
subst 6470 6466 6431 6502 6504
+ 6448 1
+ 2575 6493
= 6506 6507
spec 3331 6438 3332
spec 6508 112 6509
subst 6465 6467 6432 6505 6510
refl 6460
law 6512
subst 6464 6459 6432 6511 6513
+ 6449 1
+ 6444 6506
= 6515 6516
* 17 6480
+ 6518 5
+ 6519 1
+ 6518 8
= 6520 6521
all 6522
spec 23 6427 1063
spec 6523 6439 6524
spec 6517 112 6525
subst 6458 6460 6433 6514 6526
refl 6454
law 6528
subst 6457 6453 6433 6527 6529
+ 6450 1
+ 5 6515
= 6531 6532
spec 23 1 1063
spec 22 6440 6534
spec 6533 112 6535
subst 6452 6454 6434 6530 6536
= 6407 2673
= 6406 1
+ 2514 364
+ 51 6540
* 13 6541
+ 6443 512
+ 51 6543
* 911 6544
= 6545 1
+ 6427 2573
+ 1 6547
+ 6548 6438
+ 6444 2575
+ 5 6550
+ 6551 6447
= 6552 1
+ 6547 6438
+ 1 6554
+ 6550 6447
+ 5 6556
= 6557 8
+ 6550 1
+ 6444 2658
= 6559 6560
spec 6523 2573 6524
spec 6561 6438 6562
refl 6555
law 6564
subst 6558 6554 6440 6563 6565
+ 6551 1
+ 5 6559
= 6567 6568
spec 22 6547 6534
spec 6569 6438 6570
subst 6553 6555 6441 6566 6571
* 1 6541
* 5 6541
+ 6573 6574
* 5 6544
* 17 6544
+ 6576 6577
= 6578 1
+ 6548 6574
+ 6551 6577
= 6581 6567
= 6577 1
* 5 51
* 5 6540
+ 6584 6585
* 17 51
* 17 6543
+ 6587 6588
= 6589 1
+ 5 6585
+ 17 6588
= 6592 25
+ 6443 1
* 17 6594
+ 6445 70
= 6595 6596
* 112 8
+ 148 238
= 6598 6599
all 6600
spec 74 5 1063
spec 6601 2514 6602
spec 6597 364 6603
refl 6591
law 6605
subst 6593 6585 6437 6604 6606
+ 1 6588
= 6589 6608
spec 53 5 1063
refl 6586
law 6611
subst 6609 6584 5 6610 6612
subst 6590 6591 6438 6607 6613
* 17 216
+ 6587 70
= 6615 6616
spec 6601 51 6602
spec 6617 6540 6618
subst 6583 6586 6438 6614 6619
refl 6580
law 6621
subst 6582 6574 6438 6620 6622
+ 1 6577
= 6578 6624
= 6576 1
* 1 6540
+ 52 6627
* 5 6543
+ 6584 6629
= 6630 1
+ 1 6627
+ 5 6629
= 6633 8
* 5 6594
+ 6444 59
= 6635 6636
spec 74 1 1063
spec 73 2514 6638
spec 6637 364 6639
refl 6632
law 6641
subst 6634 6627 6547 6640 6642
+ 1 6629
= 6630 6644
spec 53 1 1063
refl 6628
law 6647
subst 6645 52 1 6646 6648
subst 6631 6632 6548 6643 6649
* 5 216
+ 6584 59
= 6651 6652
spec 73 51 6638
spec 6653 6540 6654
subst 6626 6628 6548 6650 6655
refl 6575
law 6657
subst 6625 6573 6548 6656 6658
subst 6579 6580 6549 6623 6659
* 911 1
+ 59 70
= 6661 6662
spec 80 1 1063
spec 79 5 6664
spec 6663 6541 6665
subst 6546 6575 6549 6660 6666
subst 6546 6549 6441 6572 6667
* 13 4617
* 911 4652
= 6670 6661
= 4652 1
+ 6540 51
+ 6543 51
= 6674 1
+ 51 364
+ 2514 6676
+ 6443 216
+ 51 6594
= 6678 6679
+ 6480 8
+ 6480 1
+ 5 6682
= 6681 6683
all 6684
spec 34 2514 1063
spec 6685 51 6686
spec 6680 364 6687
+ 364 51
+ 2514 6689
+ 512 51
+ 6443 6691
= 6692 6594
spec 3624 51 3625
refl 6690
law 6695
subst 6693 6689 6676 6694 6696
+ 6543 1
+ 6443 1901
= 6698 6699
+ 6480 5
+ 6701 1
= 6702 6681
all 6703
spec 23 2514 1063
spec 6704 364 6705
spec 6700 51 6706
subst 6675 6690 6677 6697 6707
subst 6675 6677 6541 6688 6708
s 6540
= 1 6674
+ 6540 0
s 6712
+ 6543 0
s 6714
= 6715 193
add0 6540
law 6717
refl 6713
law 6719
subst 6716 6712 6540 6718 6720
addS 6540 0
law 6722
subst 6675 6713 6710 6721 6723
refl 6673
law 6725
subst 6711 6673 6710 6724 6726
= 4652 193
= 4651 1
+ 51 127
* 6730 364
* 6676 512
= 6732 1
+ 364 2514
spec 3624 2514 3625
+ 1130 2514
+ 1159 6443
+ 1 6443
= 6737 6738
spec 56 364 1063
refl 6736
law 6741
subst 6739 1130 364 6740 6742
* 6676 1
+ 55 730
= 6744 6745
+ 51 5
* 6747 1
+ 55 59
= 6748 6749
all 6750
spec 80 51 1063
spec 6751 127 6752
spec 6746 364 6753
subst 6733 6736 6734 6743 6754
subst 6733 6734 6540 6735 6755
= 4651 2566
= 563 1
+ 127 51
spec 2746 51 2747
= 1 6689
= 6689 1
+ 127 0
s 6763
+ 364 0
s 6765
= 6766 193
add0 127
law 6768
refl 6764
law 6770
subst 6767 6763 127 6769 6771
addS 127 0
law 6773
subst 6762 6764 561 6772 6774
refl 6759
law 6776
subst 6761 6759 561 6775 6777
subst 6758 6759 6730 6760 6778
refl 4616
law 6780
subst 6757 561 6730 6779 6781
subst 6729 6731 6540 6756 6782
refl 4617
law 6784
subst 6728 4616 6540 6783 6785
subst 6672 6710 6673 6727 6786
subst 6672 6673 6541 6709 6787
refl 6669
law 6789
subst 6671 4617 6541 6788 6790
= 6406 4657
spec 5927 1 5928
refl 6402
law 6794
subst 6792 8 13 6793 6795
subst 6539 6669 6542 6791 6796
subst 6539 6542 6441 6668 6797
refl 6403
law 6799
subst 6538 6402 6441 6798 6800
subst 6436 6442 6434 6537 6801
subst 6435 6403 6434 6802 6800
+ 6431 6548
+ 2698 127
+ 6445 6805
+ 17 6806
+ 6807 6551
= 6808 1
+ 2573 6430
+ 6427 6810
+ 1 6811
+ 5 6812
+ 2575 6806
+ 6444 6814
+ 5 6815
+ 17 6816
= 6817 1
+ 5 6811
+ 1 6819
+ 17 6815
+ 5 6821
= 6822 8
= 6821 1
+ 5 6810
+ 6427 6825
+ 17 6814
+ 6444 6827
= 6828 6463
+ 17 2658
+ 2575 25
= 6830 6831
+ 5 113
= 6496 6833
all 6834
spec 34 5 1063
spec 6835 2573 6836
spec 6832 6430 6837
refl 6826
law 6839
subst 6829 6825 6432 6838 6840
+ 17 6463
+ 6444 25
= 6842 6843
spec 6835 6427 6836
spec 6844 6810 6845
subst 6824 6826 6433 6841 6846
refl 6820
law 6848
subst 6823 6819 6433 6847 6849
spec 6835 1 6836
spec 32 6811 6851
subst 6818 6820 6434 6850 6852
+ 6430 6548
+ 5 6854
+ 6806 6551
+ 17 6856
= 6857 25
= 6856 1
+ 2573 6429
+ 6427 6860
+ 1 6861
+ 6428 6862
+ 2575 6805
+ 6444 6864
+ 5 6865
+ 6445 6866
= 6867 1
+ 6428 6861
+ 1 6869
+ 6445 6865
+ 5 6871
= 6872 8
= 6871 1
+ 6428 6860
+ 6427 6875
+ 6445 6864
+ 6444 6877
= 6878 6463
+ 6445 2658
+ 6445 1
+ 2575 6881
= 6880 6882
+ 6481 1
+ 5 6884
= 6484 6885
all 6886
spec 34 6428 1063
spec 6887 2573 6888
spec 6883 6429 6889
refl 6876
law 6891
subst 6879 6875 6810 6890 6892
+ 6445 6463
+ 6444 6881
= 6894 6895
spec 6887 6427 6888
spec 6896 6860 6897
subst 6874 6876 6811 6893 6898
refl 6870
law 6900
subst 6873 6869 6811 6899 6901
+ 6445 8
+ 5 6881
= 6903 6904
spec 6887 1 6888
spec 6905 6861 6906
subst 6868 6870 6812 6902 6907
+ 6429 6548
+ 6428 6909
+ 6805 6551
+ 6445 6911
= 6912 6881
= 6911 1
+ 6427 2618
+ 1 6915
+ 2695 6916
+ 6444 2620
+ 5 6918
+ 2698 6919
= 6920 1
+ 2695 6915
+ 1 6922
+ 2698 6918
+ 5 6924
= 6925 8
= 6924 1
+ 2695 2618
+ 6427 6928
+ 2698 2620
+ 6444 6930
= 6931 6463
+ 2698 2658
+ 2575 2736
= 6933 6934
+ 2941 1
+ 5 6936
= 3363 6937
all 6938
spec 34 2695 1063
spec 6939 2573 6940
spec 6935 112 6941
refl 6929
law 6943
subst 6932 6928 6860 6942 6944
+ 2698 6463
+ 6444 2736
= 6946 6947
spec 6939 6427 6940
spec 6948 2618 6949
subst 6927 6929 6861 6945 6950
refl 6923
law 6952
subst 6926 6922 6861 6951 6953
+ 2698 8
+ 5 2736
= 6955 6956
spec 6939 1 6940
spec 6957 6915 6958
subst 6921 6923 6862 6954 6959
+ 112 6548
+ 2695 6961
+ 127 6551
+ 2698 6963
= 6964 2736
= 6963 1
+ 112 6547
+ 1 6967
+ 127 6550
+ 5 6969
= 6970 8
= 6969 1
+ 6427 2672
+ 6444 3198
= 6974 6463
refl 6973
law 6976
subst 6975 2672 2618 2676 6977
+ 127 6463
+ 6444 128
= 6979 6980
+ 364 8
+ 5 1875
= 6982 6983
all 6984
spec 34 112 1063
spec 6985 6427 6986
spec 6981 2573 6987
subst 6972 6973 6915 6978 6988
refl 6968
law 6990
subst 6971 6967 6915 6989 6991
spec 6985 1 6986
spec 3192 6547 6993
subst 6966 6968 6916 6992 6994
refl 6962
law 6996
subst 6965 6961 6916 6995 6997
+ 6805 1
+ 2698 128
= 6999 7000
spec 3365 112 3366
spec 7001 6548 7002
subst 6914 6962 6917 6998 7003
subst 6914 6917 6862 6960 7004
refl 6910
law 7006
subst 6913 6909 6862 7005 7007
+ 6806 1
+ 6445 6999
= 7009 7010
spec 6486 6429 6487
spec 7011 6548 7012
subst 6859 6910 6863 7008 7013
subst 6859 6863 6812 6908 7014
refl 6855
law 7016
subst 6858 6854 6812 7015 7017
+ 6807 1
+ 17 7009
= 7019 7020
spec 6498 6430 6499
spec 7021 6548 7022
subst 6809 6855 6813 7018 7023
subst 6809 6813 6434 6853 7024
+ 6431 5177
+ 6807 6419
= 7027 7019
= 6419 1
* 6541 1
* 6544 5
= 7031 1
* 6540 1
+ 55 7033
* 51 5
* 6543 5
+ 7035 7036
= 7037 1
+ 1 7033
+ 5 7036
= 7040 8
= 7036 1
* 2514 1
+ 7043 730
* 6443 5
+ 7045 792
= 7046 1
+ 6427 730
+ 6444 792
= 7049 6463
refl 7048
law 7051
subst 7050 730 2573 2586 7052
= 7046 3307
= 7045 1
* 127 2573
* 364 2575
= 7057 1
* 2852 364
* 2695 1
* 5 730
= 7060 7061
spec 85 127 2579
spec 7062 364 7063
* 957 364
* 728 512
= 7066 2566
spec 2924 1 2925
refl 7065
law 7069
subst 7067 957 2852 7068 7070
= 1 7066
* 728 1
* 364 59
= 7073 7074
all 2593
spec 86 127 1063
spec 7076 1 7077
spec 7075 364 7078
subst 7072 7065 7056 7079 7070
subst 7058 7065 7059 7071 7080
subst 7058 7059 6427 7064 7081
* 127 730
* 364 792
= 7084 730
refl 7083
law 7086
subst 7085 730 2573 2586 7087
* 6443 1
* 364 794
= 7089 7090
spec 7076 364 7077
spec 7091 1 7092
subst 7055 7083 7056 7088 7093
subst 7055 7056 6427 7082 7094
refl 7044
law 7096
subst 7054 7043 6427 7095 7097
subst 7047 7048 6547 7053 7098
* 6543 1
+ 7089 794
= 7100 7101
* 6701 1
* 6480 1
+ 7104 59
= 7103 7105
all 7106
spec 80 2514 1063
spec 7107 364 7108
spec 7102 1 7109
subst 7042 7044 6547 7099 7110
refl 7039
law 7112
subst 7041 7033 6547 7111 7113
+ 1 7036
= 7037 7115
spec 56 1 1063
refl 7034
law 7118
subst 7116 55 1 7117 7119
subst 7038 7039 6548 7114 7120
* 6544 1
+ 55 7100
= 7122 7123
spec 6751 6540 6752
spec 7124 1 7125
subst 7032 7034 6548 7121 7126
= 6419 64
subst 7128 4617 6541 6788 6422
subst 7029 7030 6548 7127 7129
refl 7026
law 7131
subst 7028 5177 6548 7130 7132
+ 1 6419
= 6425 7134
= 6416 1
= 6416 2673
= 6415 1
= 6415 70
refl 6409
law 7140
subst 7139 4617 6541 6788 7141
subst 7138 6574 6438 6620 7142
refl 6410
law 7144
subst 7137 6409 6438 7143 7145
subst 7136 6466 6431 6502 7146
+ 6410 5177
refl 7148
law 7149
subst 7135 6410 6431 7147 7150
subst 6426 7026 6804 7133 7151
subst 6426 6804 6434 7025 7152
subst 6426 6434 6403 6803 7153
subst 6418 5177 17 6424 7154
subst 6408 6410 512 6414 7155
mp 6404 6405 7156
intro 7157
mp 6401 1063 7158
intro 7159
gen 7160
mp 6395 1063 7161
intro 7162
dne 7163
mp 6392 1063 7164
intro 7165
gen 7166
mp 465 6388 7167
intro 7168
dne 7169
mp 479 6382 7170
intro 7171
intro 7172
intro 7173
gen 7174
gen 7175
gen 7176
gen 7177
gen 7178
mp 489 6375 7179
intro 7180
+ 2188 17
* 666 7182
+ 112 7183
= 7184 1
* 1 2078
* 1 845
* 112 112
* 17 7188
* 1 7189
+ 17 845
+ 5 7191
+ 7190 7192
+ 7187 7193
+ 7186 7194
+ 64 7195
* 5 7182
+ 7197 112
* 7198 561
+ 7199 17
= 1 7200
= 7200 1
+ 7190 7191
+ 7187 7203
+ 7186 7204
+ 64 7205
+ 7206 5
* 5 843
* 5 2137
* 127 127
* 112 7210
* 5 7211
+ 112 2137
+ 7212 7213
+ 7209 7214
+ 7208 7215
+ 1000 7216
+ 7217 17
= 7218 1
+ 7205 5
+ 64 7220
+ 7216 17
+ 1000 7222
+ 1000 1
= 7223 7224
= 7222 1
+ 7204 5
+ 7186 7227
+ 7215 17
+ 7208 7229
+ 7208 1
= 7230 7231
= 7229 1
+ 7203 5
+ 7187 7234
+ 7214 17
+ 7209 7236
+ 7209 1
= 7237 7238
= 7236 1
+ 7191 5
+ 7190 7241
+ 7213 17
+ 7212 7243
+ 7212 1
= 7244 7245
= 7243 1
+ 5 845
+ 17 7248
+ 112 25
+ 17 113
= 7250 7251
spec 3193 5 3194
spec 7252 845 7253
+ 845 5
+ 17 7255
+ 2137 17
+ 112 7257
= 7258 113
spec 2553 5 2554
refl 7256
law 7261
subst 7259 7255 7248 7260 7262
+ 7213 1
+ 112 2551
= 7264 7265
spec 3210 845 3211
spec 7266 5 7267
subst 7247 7256 7249 7263 7268
subst 7247 7249 7192 7254 7269
refl 7242
law 7271
subst 7246 7241 7192 7270 7272
+ 7214 1
+ 7212 7264
= 7274 7275
* 364 364
* 127 7277
* 17 7278
+ 7279 5
+ 7280 1
+ 7279 8
= 7281 7282
all 7283
spec 23 7190 1063
spec 7284 7191 7285
spec 7276 5 7286
subst 7240 7242 7193 7273 7287
refl 7235
law 7289
subst 7239 7234 7193 7288 7290
+ 7215 1
+ 7209 7274
= 7292 7293
* 17 2514
+ 7295 5
+ 7296 1
+ 7295 8
= 7297 7298
all 7299
spec 23 7187 1063
spec 7300 7203 7301
spec 7294 5 7302
subst 7233 7235 7194 7291 7303
refl 7228
law 7305
subst 7232 7227 7194 7304 7306
+ 7216 1
+ 7208 7292
= 7308 7309
* 17 2502
+ 7311 5
+ 7312 1
+ 7311 8
= 7313 7314
all 7315
spec 23 7186 1063
spec 7316 7204 7317
spec 7310 5 7318
subst 7226 7228 7195 7307 7319
refl 7221
law 7321
subst 7225 7220 7195 7320 7322
+ 7217 1
+ 1000 7308
= 7324 7325
+ 7255 1
+ 845 8
= 7327 7328
all 7329
spec 23 64 1063
spec 7330 7205 7331
spec 7326 5 7332
subst 7219 7221 7196 7323 7333
= 7200 42
= 7199 1
+ 7187 17
+ 64 7337
+ 51 112
* 7338 7339
+ 7209 112
+ 1000 7341
* 7342 6730
= 7343 1
+ 64 7186
+ 7345 7204
+ 1000 7208
+ 7347 1
+ 1000 7231
= 7348 7349
spec 7330 7186 7331
spec 7350 7204 7351
* 64 7339
* 7337 7339
+ 7353 7354
* 1000 6730
* 7341 6730
+ 7356 7357
= 7358 1
+ 7345 7354
+ 7347 7357
= 7361 7348
= 7357 1
+ 7187 7190
+ 7364 7191
+ 7209 7212
+ 7366 1
+ 7209 7245
= 7367 7368
spec 7300 7190 7301
spec 7369 7191 7370
* 7187 7339
* 17 7339
+ 7372 7373
* 7209 6730
* 112 6730
+ 7375 7376
= 7377 1
+ 7364 7373
+ 7366 7376
= 7380 7367
= 7376 1
+ 6587 845
* 112 51
+ 7384 2137
= 7385 2552
spec 53 17 1063
refl 7383
law 7388
subst 7386 6587 17 7387 7389
* 112 216
+ 7384 238
= 7391 7392
spec 2665 51 2666
spec 7393 112 7394
subst 7382 7383 7191 7390 7395
refl 7379
law 7397
subst 7381 7373 7191 7396 7398
+ 1 7376
= 7377 7400
= 7375 1
* 7187 51
* 7187 112
+ 7403 7404
* 7209 51
* 7209 127
+ 7406 7407
= 7408 1
+ 7187 7404
+ 7209 7407
= 7411 7238
= 7407 1
* 845 112
* 1 7414
* 2137 127
* 5 7416
= 7417 59
* 2137 1
* 112 957
= 7419 7420
spec 2648 112 2649
spec 7421 112 7422
refl 7415
law 7424
subst 7418 7414 7189 7423 7425
* 7209 1
* 5 7419
= 7427 7428
spec 85 845 2579
spec 7429 112 7430
subst 7413 7415 7190 7426 7431
refl 7410
law 7433
subst 7412 7404 7190 7432 7434
+ 1 7407
= 7408 7436
spec 53 7187 1063
refl 7405
law 7439
subst 7437 7403 7187 7438 7440
subst 7409 7410 7364 7435 7441
* 7209 216
+ 7406 7427
= 7443 7444
* 7295 8
* 7295 5
* 7295 1
+ 7447 7448
= 7446 7449
all 7450
spec 74 7187 1063
spec 7451 51 7452
spec 7445 112 7453
subst 7402 7405 7364 7442 7454
refl 7374
law 7456
subst 7401 7372 7364 7455 7457
subst 7378 7379 7365 7399 7458
* 7341 1
+ 7427 238
= 7460 7461
* 7296 1
+ 7448 59
= 7463 7464
all 7465
spec 80 7187 1063
spec 7466 17 7467
spec 7462 7339 7468
subst 7363 7374 7365 7459 7469
subst 7363 7365 7204 7371 7470
refl 7360
law 7472
subst 7362 7354 7204 7471 7473
+ 1 7357
= 7358 7475
= 7356 1
* 64 51
* 64 112
+ 7478 7479
* 1000 51
* 1000 127
+ 7481 7482
= 7483 1
+ 64 7479
+ 1000 7482
= 7486 7224
* 1000 1
* 5 70
= 7488 7489
spec 85 5 2579
spec 7490 112 7491
refl 7485
law 7493
subst 7487 7479 7186 7492 7494
+ 1 7482
= 7483 7496
spec 53 64 1063
refl 7480
law 7499
subst 7497 7478 64 7498 7500
subst 7484 7485 7345 7495 7501
* 1000 216
+ 7481 7488
= 7503 7504
* 845 8
* 845 5
+ 7507 2710
= 7506 7508
all 7509
spec 74 64 1063
spec 7510 51 7511
spec 7505 112 7512
subst 7477 7480 7345 7502 7513
refl 7355
law 7515
subst 7476 7353 7345 7514 7516
subst 7359 7360 7346 7474 7517
* 7342 1
+ 7488 7460
= 7519 7520
* 7255 1
+ 2710 59
= 7522 7523
all 7524
spec 80 64 1063
spec 7525 7337 7526
spec 7521 7339 7527
subst 7344 7355 7346 7518 7528
subst 7344 7346 7206 7352 7529
* 7338 283
* 7342 561
= 7532 7519
= 561 1
+ 112 51
spec 2674 51 2675
= 1 6759
= 6759 1
+ 112 0
s 7539
= 6764 193
add0 112
law 7542
refl 7540
law 7544
subst 7541 7539 112 7543 7545
addS 112 0
law 7547
subst 7538 7540 283 7546 7548
refl 7535
law 7550
subst 7537 7535 283 7549 7551
subst 7534 7535 7339 7536 7552
refl 7531
law 7554
subst 7533 283 7339 7553 7555
* 1 561
= 7199 7557
= 7198 1
+ 64 7187
+ 7560 17
+ 1000 7209
+ 7562 1
+ 1000 7238
= 7563 7564
spec 7330 7187 7331
spec 7565 17 7566
= 7198 3336
= 7197 1
* 1 7248
* 5 25
+ 1000 59
= 7571 7572
spec 73 5 6638
spec 7573 845 7574
= 7197 59
= 7182 1
= 7182 42
refl 445
law 7579
subst 7578 348 845 2855 7580
subst 7577 7255 7248 7260 7581
refl 448
law 7583
subst 7576 445 7248 7582 7584
subst 7569 7570 7560 7575 7585
refl 449
law 7587
subst 7568 448 7560 7586 7588
subst 7559 7561 7338 7567 7589
refl 450
law 7591
subst 7558 449 7338 7590 7592
subst 7336 7531 7340 7556 7593
subst 7336 7340 7206 7530 7594
refl 451
law 7596
subst 7335 450 7206 7595 7597
subst 7202 7207 7196 7334 7598
subst 7201 451 7196 7599 7597
+ 7190 7248
+ 7187 7601
+ 7186 7602
+ 64 7603
+ 17 7604
+ 17 2137
+ 7212 7606
+ 7209 7607
+ 7208 7608
+ 1000 7609
+ 112 7610
= 7611 1
+ 17 7603
+ 64 7613
+ 112 7609
+ 1000 7615
= 7616 7224
= 7615 1
+ 17 7602
+ 7186 7619
+ 112 7608
+ 7208 7621
= 7622 7231
= 7621 1
+ 17 7601
+ 7187 7625
+ 112 7607
+ 7209 7627
= 7628 7238
= 7627 1
+ 7190 7249
+ 112 7606
+ 7212 7632
= 7633 7245
refl 7631
law 7635
subst 7634 7249 7192 7254 7636
+ 112 7245
+ 7212 113
= 7638 7639
spec 3193 7190 3194
spec 7640 7248 7641
subst 7630 7631 7193 7637 7642
refl 7626
law 7644
subst 7629 7625 7193 7643 7645
+ 112 7238
+ 7209 113
= 7647 7648
spec 3193 7187 3194
spec 7649 7601 7650
subst 7624 7626 7194 7646 7651
refl 7620
law 7653
subst 7623 7619 7194 7652 7654
+ 112 7231
+ 7208 113
= 7656 7657
spec 3193 7186 3194
spec 7658 7602 7659
subst 7618 7620 7195 7655 7660
refl 7614
law 7662
subst 7617 7613 7195 7661 7663
+ 112 7224
+ 1000 113
= 7665 7666
spec 3193 64 3194
spec 7667 7603 7668
subst 7612 7614 7196 7664 7669
= 7184 113
= 7183 1
+ 1 2584
+ 51 7673
* 7674 7248
* 5 127
+ 5 7676
+ 51 7677
* 7678 7606
= 7679 1
+ 7186 7364
+ 64 7681
+ 7248 7682
+ 7208 7366
+ 1000 7684
+ 7606 7685
= 7686 1
+ 7190 845
+ 7187 7688
+ 7186 7689
+ 64 7690
+ 5 7691
+ 7212 2137
+ 7209 7693
+ 7208 7694
+ 1000 7695
+ 17 7696
= 7697 1
+ 5 7690
+ 64 7699
+ 17 7695
+ 1000 7701
= 7702 7224
= 7701 1
+ 5 7689
+ 7186 7705
+ 17 7694
+ 7208 7707
= 7708 7231
= 7707 1
+ 5 7688
+ 7187 7711
+ 17 7693
+ 7209 7713
= 7714 7238
+ 17 7245
+ 7212 25
= 7716 7717
spec 6835 7190 6836
spec 7718 845 7719
refl 7712
law 7721
subst 7715 7711 7601 7720 7722
+ 17 7238
+ 7209 25
= 7724 7725
spec 6835 7187 6836
spec 7726 7688 7727
subst 7710 7712 7602 7723 7728
refl 7706
law 7730
subst 7709 7705 7602 7729 7731
+ 17 7231
+ 7208 25
= 7733 7734
spec 6835 7186 6836
spec 7735 7689 7736
subst 7704 7706 7603 7732 7737
refl 7700
law 7739
subst 7703 7699 7603 7738 7740
+ 17 7224
+ 1000 25
= 7742 7743
spec 6835 64 6836
spec 7744 7690 7745
subst 7698 7700 7604 7741 7746
+ 845 7682
+ 5 7748
+ 2137 7685
+ 17 7750
= 7751 25
= 7750 1
+ 845 7681
+ 64 7754
+ 2137 7684
+ 1000 7756
= 7757 7224
= 7756 1
+ 845 7364
+ 7186 7760
+ 2137 7366
+ 7208 7762
= 7763 7231
= 7762 1
+ 845 7190
+ 7187 7766
+ 2137 7212
+ 7209 7768
= 7769 7238
spec 2553 7190 2554
refl 7767
law 7772
subst 7770 7766 7688 7771 7773
+ 2137 7238
+ 7209 2551
= 7775 7776
+ 2514 8
+ 2514 1
+ 5 7779
= 7778 7780
all 7781
spec 34 845 1063
spec 7782 7187 7783
spec 7777 7190 7784
subst 7765 7767 7689 7774 7785
refl 7761
law 7787
subst 7764 7760 7689 7786 7788
+ 2137 7231
+ 7208 2551
= 7790 7791
spec 7782 7186 7783
spec 7792 7364 7793
subst 7759 7761 7690 7789 7794
refl 7755
law 7796
subst 7758 7754 7690 7795 7797
+ 2137 7224
+ 1000 2551
= 7799 7800
spec 7782 64 7783
spec 7801 7681 7802
subst 7753 7755 7691 7798 7803
refl 7749
law 7805
subst 7752 7748 7691 7804 7806
+ 7606 1
+ 17 2551
= 7808 7809
spec 6498 845 6499
spec 7810 7682 7811
subst 7687 7749 7692 7807 7812
subst 7687 7692 7604 7747 7813
* 51 7248
* 7673 7248
+ 7815 7816
* 51 7606
* 7677 7606
+ 7818 7819
= 7820 1
+ 7248 7816
+ 7606 7819
= 7823 7808
= 7819 1
+ 7186 7190
+ 7560 7826
+ 7208 7212
+ 7562 7828
= 7829 1
+ 7187 7826
+ 64 7831
+ 7209 7828
+ 1000 7833
= 7834 7224
+ 7209 7231
+ 7208 7238
= 7836 7837
+ 7295 1
+ 5 7839
= 7298 7840
all 7841
spec 34 7187 1063
spec 7842 7186 7843
spec 7838 7190 7844
refl 7832
law 7846
subst 7835 7831 7681 7845 7847
spec 7565 7826 7566
subst 7830 7832 7682 7848 7849
* 2584 7248
+ 7570 7851
* 5 7606
* 7676 7606
+ 7853 7854
= 7855 1
+ 7560 7851
+ 7562 7854
= 7858 7563
= 7854 1
* 2584 5
* 2584 845
+ 7861 7862
* 7676 17
* 7676 2137
+ 7864 7865
= 7866 1
+ 7186 7862
+ 7208 7865
= 7869 7231
= 7865 1
* 112 845
* 1 7872
* 127 2137
* 5 7874
= 7875 59
= 7874 1
* 348 112
* 2188 127
= 7879 2852
refl 7878
law 7881
subst 7880 348 845 2855 7882
= 1 7879
* 2188 1
* 127 238
= 7885 7886
all 7075
spec 86 112 1063
spec 7888 17 7889
spec 7887 112 7890
subst 7884 7878 7872 7891 7882
subst 7877 7878 7414 7883 7892
subst 7877 7414 7189 7423 7893
refl 7873
law 7895
subst 7876 7872 7189 7894 7896
* 7676 1
* 5 957
= 7898 7899
spec 85 112 2579
spec 7900 845 7901
subst 7871 7873 7190 7897 7902
refl 7868
law 7904
subst 7870 7862 7190 7903 7905
+ 1 7865
= 7866 7907
= 7864 1
* 1 148
* 5 146
= 7911 59
spec 2853 5 2854
refl 7910
law 7914
subst 7912 148 2078 7913 7915
spec 7900 5 7901
subst 7909 7910 7186 7916 7917
refl 7863
law 7919
subst 7908 7861 7186 7918 7920
subst 7867 7868 7826 7906 7921
* 7676 25
+ 7864 7898
= 7923 7924
* 2463 8
* 2463 5
* 2463 1
+ 7927 7928
= 7926 7929
all 7930
spec 74 2584 1063
spec 7931 5 7932
spec 7925 845 7933
subst 7860 7863 7826 7922 7934
refl 7857
law 7936
subst 7859 7851 7826 7935 7937
+ 1 7854
= 7855 7939
refl 7852
law 7941
subst 7940 7570 7560 7575 7942
subst 7856 7857 7827 7938 7943
* 7677 1
+ 59 7898
= 7945 7946
spec 79 2584 6664
spec 7947 7248 7948
subst 7825 7852 7827 7944 7949
subst 7825 7827 7682 7850 7950
refl 7822
law 7952
subst 7824 7816 7682 7951 7953
+ 1 7819
= 7820 7955
= 7818 1
* 51 845
+ 7035 7958
* 51 2137
+ 2169 7960
= 7961 1
+ 5 7958
+ 17 7960
= 7964 25
spec 56 845 1063
refl 7963
law 7967
subst 7965 7958 845 7966 7968
+ 1 7960
= 7961 7970
spec 56 5 1063
refl 7959
law 7973
subst 7971 7035 5 7972 7974
subst 7962 7963 7248 7969 7975
* 51 25
+ 2169 55
= 7977 7978
* 51 8
+ 7035 55
= 7980 7981
all 7982
spec 74 51 1063
spec 7983 5 7984
spec 7979 845 7985
subst 7957 7959 7248 7976 7986
refl 7817
law 7988
subst 7956 7815 7248 7987 7989
subst 7821 7822 7683 7954 7990
* 7678 1
+ 55 7945
= 7992 7993
spec 6751 7673 6752
spec 7994 7248 7995
subst 7680 7817 7683 7991 7996
subst 7680 7683 7604 7814 7997
* 7674 445
* 7678 7182
= 8000 7992
refl 7999
law 8002
subst 8001 445 7248 7582 8003
* 1 7182
= 7183 8005
= 666 1
+ 7673 51
+ 7677 51
= 8009 1
+ 51 2584
+ 1 8011
+ 5 216
+ 51 8
= 8013 8014
spec 34 1 1063
spec 33 51 8016
spec 8015 2584 8017
+ 2584 51
+ 1 8019
+ 7676 51
+ 5 8021
= 8022 8
+ 7676 1
+ 1 7676
= 8024 8025
spec 15 2584 1063
spec 8026 51 8027
refl 8020
law 8029
subst 8023 8019 8011 8028 8030
+ 7677 1
+ 5 8024
= 8032 8033
spec 22 2584 6534
spec 8034 51 8035
subst 8010 8020 8012 8031 8036
subst 8010 8012 7674 8018 8037
s 7673
= 1 8009
+ 7673 0
s 8041
+ 7677 0
s 8043
= 8044 193
add0 7673
law 8046
refl 8042
law 8048
subst 8045 8041 7673 8047 8049
addS 7673 0
law 8051
subst 8010 8042 8039 8050 8052
refl 8008
law 8054
subst 8040 8008 8039 8053 8055
= 666 193
= 568 1
* 7339 1
* 6730 5
= 8060 1
+ 55 238
+ 7035 955
= 8063 1
+ 1 238
+ 5 955
= 8066 8
spec 2853 1 2854
refl 8065
law 8069
subst 8067 238 2584 8068 8070
+ 1 955
= 8063 8072
refl 8062
law 8074
subst 8073 55 1 7117 8075
subst 8064 8065 7673 8071 8076
* 6730 1
+ 55 957
= 8078 8079
spec 6751 112 6752
spec 8080 1 8081
subst 8061 8062 7673 8077 8082
= 568 64
refl 288
law 8085
subst 8084 283 7339 7553 8086
subst 8058 8059 7673 8083 8087
refl 444
law 8089
subst 8057 288 7673 8088 8090
subst 8007 8039 8008 8056 8091
subst 8007 8008 7674 8038 8092
refl 446
law 8094
subst 8006 444 7674 8093 8095
subst 7672 7999 7675 8004 8096
subst 7672 7675 7604 7998 8097
refl 447
law 8099
subst 7671 446 7604 8098 8100
subst 7185 7605 7196 7670 8101
subst 7185 7196 451 7600 8102
gen 8103
gen 8104
gen 8105
gen 8106
mp 456 7181 8107
intro 8108
imp 423 5958
all 8110
imp 8111 89
all 8112
imp 8113 89
imp 204 8114
all 8115
spec 8115 1 1063
spec 92 1 1063
mp 92 8117 8118
intro 8119
imp 287 5958
all 8121
imp 8122 89
all 8123
imp 8124 89
imp 379 8125
imp 8115 8126
all 8127
= 7 0
imp 8129 89
all 8130
imp 8131 89
imp 8132 434
all 8133
imp 8134 89
all 8135
imp 8136 89
imp 97 8137
ind 8115
* 6 112
s 8140
* 8141 1
* 303 0
s 8143
= 8142 8144
imp 8145 89
all 8146
imp 8147 89
imp 8132 8148
all 8149
spec 8135 0 1063
spec 181 1 1063
imp 97 186
imp 4510 8153
= 665 17
imp 8155 89
all 8156
imp 8157 89
imp 108 4543
imp 8158 8159
all 8160
spec 125 193 1063
spec 8161 0 8162
spec 8154 1 8163
mp 8132 8164 1063
spec 97 1 1063
mp 97 8165 8166
mp 180 8152 8167
intro 8168
dne 8169
intro 8170
gen 8171
mp 8150 8151 8172
intro 8173
intro 8174
mp 8138 8139 8175
spec 5136 5 5137
mp 102 8177 5139
mp 379 8178 1063
mp 204 1063 8179
= 7 561
imp 8181 89
all 8182
imp 8183 89
* 4652 17
s 8185
= 5968 8186
imp 8187 89
all 8188
imp 8189 89
imp 8184 8190
all 8191
imp 8192 89
all 8193
imp 8194 89
* 384 5
= 8196 6167
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
= 169 112
imp 8203 89
all 8204
imp 8205 89
= 113 112
imp 8207 89
all 8208
imp 8209 89
* 514 5
= 8211 6178
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 5949 8218
imp 6106 8219
imp 4650 8220
imp 4643 8221
imp 4145 4700
imp 229 8223
all 8224
* 685 5
s 6203
= 8226 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 379 8234
imp 4777 8235
imp 8225 8236
imp 4696 8237
all 8238
= 216 519
imp 8240 89
all 8241
imp 8242 89
= 59 690
imp 8244 89
all 8245
imp 8246 89
imp 363 8247
imp 229 8248
all 8249
* 1338 5
* 881 1
s 8252
= 8251 8253
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 379 8260
imp 375 8261
imp 8250 8262
imp 8243 8263
all 8264
all 8265
spec 400 112 1063
spec 8266 17 8267
spec 8239 17 8268
spec 8222 5 8269
mp 359 8270 1063
mp 371 8271 1063
spec 92 17 1063
mp 8210 8272 8273
mp 8206 8274 1063
= 7 563
imp 8276 89
all 8277
imp 8278 89
* 6311 17
s 8280
= 6343 8281
imp 8282 89
all 8283
imp 8284 89
imp 8279 8285
all 8286
imp 8287 89
all 8288
imp 8289 89
= 7 1449
imp 8291 89
all 8292
imp 8293 89
* 4910 1
* 4929 17
s 8296
= 8295 8297
imp 8298 89
all 8299
imp 8300 89
imp 8294 8301
all 8302
imp 8303 89
all 8304
imp 8305 89
* 127 8281
+ 8307 17
* 6311 8308
s 8309
= 6343 8310
imp 8311 89
all 8312
imp 8313 89
imp 8279 8314
all 8315
* 17 6167
+ 8317 1
spec 8304 8318 1063
* 1338 1
= 8320 5
imp 8321 89
all 8322
imp 8323 89
s 6419
* 6017 8325
* 112 8325
+ 8327 5
* 4652 8328
s 8329
= 1 8310
* 6311 1
s 8332
* 127 8333
+ 8334 1
* 6311 8335
s 8336
* 6313 8333
= 8337 8338
* 4929 1
s 8340
* 5 8341
+ 8342 1
* 4929 8343
s 8344
* 4929 5
s 8346
* 8347 8341
= 8345 8348
all 8349
spec 411 4652 1063
spec 8350 112 8351
spec 8339 5 8352
refl 8330
law 8354
subst 8331 8330 8326 8353 8355
= 1 127
imp 8357 89
* 6313 8281
= 6343 8359
imp 8360 89
all 8361
imp 8362 89
* 4929 364
s 8364
= 8320 8365
imp 8366 89
all 8367
imp 8368 89
* 8365 5
= 8320 8370
imp 8371 89
all 8372
imp 8373 89
imp 8369 8374
= 6263 17
imp 8376 89
all 8377
imp 8378 89
= 6263 69
imp 8380 89
all 8381
imp 8382 89
imp 8379 8383
all 8384
* 193 512
s 8386
spec 249 8387 1063
spec 8385 6017 8388
spec 8375 8325 8389
= 7 364
imp 8391 89
all 8392
imp 8393 89
= 8295 8365
imp 8395 89
all 8396
imp 8397 89
imp 6340 8398
spec 8399 1 1063
spec 209 127 5901
spec 252 1 1063
spec 251 127 8402
mp 8279 8403 1063
mp 3986 8401 8404
mp 8358 8405 1063
mp 8394 8400 8406
mp 6347 8390 8407
mp 8363 1063 8408
intro 8409
* 4929 112
s 8411
* 8365 8412
= 8295 8413
imp 8414 89
all 8415
imp 8416 89
subst 1117 1 127 1063 1247
* 1449 690
s 8419
* 8420 1
= 8421 5
imp 8422 89
all 8423
imp 8424 89
* 8325 6017
= 1 8359
* 6313 1
* 1 6313
= 8428 8429
spec 66 6017 1063
spec 8430 8325 8431
refl 8326
law 8433
subst 8427 8326 8426 8432 8434
* 563 519
s 8436
* 8437 1
= 8438 8281
imp 8439 89
all 8440
imp 8441 89
= 8421 8412
imp 8443 89
all 8444
imp 8445 89
* 8412 5
= 8421 8447
imp 8448 89
all 8449
imp 8450 89
imp 8446 8451
* 4272 886
s 8453
* 8454 1
= 8455 17
imp 8456 89
all 8457
imp 8458 89
= 8455 69
imp 8460 89
all 8461
imp 8462 89
imp 8459 8463
all 8464
* 561 512
s 8466
spec 249 8467 1063
spec 8465 8325 8468
spec 8452 6017 8469
* 8467 17
= 8471 8325
spec 8440 17 1063
mp 8472 8473 1063
intro 8474
mp 8442 8470 8475
subst 8425 8426 8326 8435 8476
subst 8417 127 1 8418 8477
mp 8363 1063 8478
intro 8479
mp 8358 8410 8480
intro 8481
dne 8482
subst 8324 8326 8330 8356 8483
intro 8484
gen 8485
mp 8316 8319 8486
intro 8487
mp 8306 1063 8488
intro 8489
gen 8490
mp 8199 1063 8491
intro 8492
dne 8493
mp 8290 1063 8494
intro 8495
gen 8496
mp 8202 8275 8497
intro 8498
dne 8499
mp 8195 1063 8500
intro 8501
gen 8502
mp 8113 8180 8503
intro 8504
dne 8505
intro 8506
intro 8507
gen 8508
mp 8128 8176 8509
mp 8116 8120 8510
intro 8511
intro 8512
gen 8513
gen 8514
mp 443 8109 8515
intro 8516
s 148
* 17 8518
+ 8519 5
* 112 8520
s 8521
= 8522 1
* 17 17
* 5 8524
* 1 8525
+ 2558 1000
+ 8526 8527
+ 51 8528
s 348
* 8530 8518
= 1 8531
= 8531 1
+ 51 1000
+ 51 2558
* 8534 8535
+ 51 845
+ 51 2078
* 8537 8538
= 8539 1
+ 8526 1000
+ 8535 8541
* 5 7189
+ 8543 845
+ 8538 8544
= 8545 1
+ 2558 8541
+ 51 8547
+ 2078 8544
+ 51 8549
= 8550 216
+ 8543 1
+ 2078 8552
+ 2078 1
+ 8543 8554
= 8553 8555
+ 843 8
+ 843 1
+ 5 8558
= 8557 8559
all 8560
spec 34 2558 1063
spec 8561 8526 8562
spec 8556 1000 8563
refl 8548
law 8565
subst 8551 8547 8528 8564 8566
+ 8538 1
+ 51 8554
= 8568 8569
+ 6747 1
= 8571 8014
all 8572
spec 23 51 1063
spec 8573 2558 8574
spec 8570 8541 8575
subst 8546 8548 8529 8567 8576
* 51 8535
* 1000 8535
+ 8578 8579
* 51 8538
* 845 8538
+ 8581 8582
= 8583 1
+ 8535 8579
+ 8538 8582
= 8586 8568
= 8582 1
+ 1000 8526
+ 845 1
+ 1 845
= 8590 8591
spec 15 1000 1063
spec 8592 8526 8593
* 1000 2558
+ 7481 8595
* 845 51
* 845 2078
+ 8597 8598
= 8599 1
+ 1000 8595
+ 845 8598
= 8602 8590
= 8598 1
* 1 8524
* 5 8605
* 5 7188
* 17 8607
= 8608 1
* 64 8524
spec 7490 8524 7491
* 59 8524
* 69 7188
* 1 7188
= 8613 8614
= 70 2558
spec 66 5 1063
spec 8616 1 8617
refl 8612
law 8619
subst 8615 59 64 8618 8620
= 1 8613
spec 2713 1 2714
spec 84 8524 8623
subst 8622 8612 8606 8624 8620
subst 8609 8612 8610 8621 8625
subst 8609 8610 8526 8611 8626
* 17 2558
* 5 8628
* 112 2078
* 17 8630
= 8631 70
= 8630 1
* 2558 17
spec 2632 17 2633
* 70 17
* 148 112
= 8637 2584
refl 8636
law 8639
subst 8638 70 2558 2608 8640
= 1 8637
spec 2644 17 2650
subst 8642 8636 8628 8643 8640
subst 8633 8636 8634 8641 8644
subst 8633 8634 8605 8635 8645
refl 8629
law 8647
subst 8632 8628 8605 8646 8648
spec 2712 2558 2715
subst 8604 8629 8606 8649 8650
subst 8604 8606 8526 8627 8651
refl 8601
law 8653
subst 8603 8595 8526 8652 8654
+ 1 8598
= 8599 8656
spec 53 1000 1063
refl 8596
law 8659
subst 8657 7481 1000 8658 8660
subst 8600 8601 8589 8655 8661
* 845 216
+ 8597 2710
= 8663 8664
* 2137 8
* 2137 5
+ 8667 7419
= 8666 8668
all 8669
spec 74 1000 1063
spec 8670 51 8671
spec 8665 2558 8672
subst 8588 8596 8589 8662 8673
subst 8588 8589 8541 8594 8674
refl 8585
law 8676
subst 8587 8579 8541 8675 8677
+ 1 8582
= 8583 8679
= 8581 1
* 51 2558
+ 2146 8682
* 51 2078
+ 2146 8684
= 8685 1
+ 51 8682
+ 51 8684
= 8688 216
spec 56 2558 1063
refl 8687
law 8691
subst 8689 8682 2558 8690 8692
+ 1 8684
= 8685 8694
refl 8683
law 8696
subst 8695 2146 51 2147 8697
subst 8686 8687 8535 8693 8698
* 51 216
+ 2146 55
= 8700 8701
spec 7983 51 7984
spec 8702 2558 8703
subst 8681 8683 8535 8699 8704
refl 8580
law 8706
subst 8680 8578 8535 8705 8707
subst 8584 8585 8542 8678 8708
* 8537 1
+ 55 2710
= 8710 8711
spec 6751 1000 6752
spec 8712 8535 8713
subst 8540 8580 8542 8709 8714
subst 8540 8542 8529 8577 8715
* 8534 402
* 8537 8518
= 8718 8710
= 8518 1
+ 2558 51
+ 1 2078
= 8554 8722
spec 15 2558 1063
spec 8723 51 8724
s 2558
+ 2078 51
= 1 8727
= 8727 1
+ 2558 0
s 8730
+ 2078 0
s 8732
= 8733 193
add0 2558
law 8735
refl 8731
law 8737
subst 8734 8730 2558 8736 8738
addS 2558 0
law 8740
subst 8729 8731 8726 8739 8741
refl 8721
law 8743
subst 8728 8721 8726 8742 8744
= 8518 193
refl 402
law 8747
subst 8746 70 2558 2608 8748
subst 8720 8726 8721 8745 8749
subst 8720 8721 8535 8725 8750
refl 8717
law 8752
subst 8719 402 8535 8751 8753
* 1 8518
= 8531 8755
= 8530 1
+ 1000 51
spec 8592 51 8593
+ 845 51
= 1 8760
= 8760 1
+ 1000 0
s 8763
+ 845 0
s 8765
= 8766 193
add0 1000
law 8768
refl 8764
law 8770
subst 8767 8763 1000 8769 8771
addS 1000 0
law 8773
subst 8762 8764 1001 8772 8774
refl 8758
law 8776
subst 8761 8758 1001 8775 8777
= 8530 193
refl 407
law 8780
subst 8779 69 1000 2720 8781
subst 8757 1001 8758 8778 8782
subst 8757 8758 8534 8759 8783
refl 408
law 8785
subst 8756 407 8534 8784 8786
subst 8533 8717 8536 8754 8787
subst 8533 8536 8529 8716 8788
subst 8532 408 8529 8789 8786
+ 8528 51
+ 2078 845
+ 8543 8792
+ 8793 51
= 8794 1
+ 51 8527
+ 8526 8796
+ 8543 216
+ 51 8552
= 8798 8799
* 17 7211
+ 8801 8
+ 8801 1
+ 5 8803
= 8802 8804
all 8805
spec 34 8526 1063
spec 8806 51 8807
spec 8800 8527 8808
+ 8527 51
+ 8526 8810
+ 8792 51
+ 8543 8812
= 8813 8552
= 8812 1
+ 2558 8534
+ 2078 216
= 8817 8569
spec 8561 51 8562
spec 8818 1000 8819
+ 2558 8758
+ 2078 8760
= 8822 8554
refl 8821
law 8824
subst 8823 8758 8534 8759 8825
+ 8792 1
+ 2078 8590
= 8827 8828
+ 843 5
+ 8830 1
= 8831 8557
all 8832
spec 23 2558 1063
spec 8833 1000 8834
spec 8829 51 8835
subst 8815 8821 8816 8826 8836
subst 8815 8816 8796 8820 8837
refl 8811
law 8839
subst 8814 8810 8796 8838 8840
+ 8793 1
+ 8543 8827
= 8842 8843
+ 8801 5
+ 8845 1
= 8846 8802
all 8847
spec 23 8526 1063
spec 8848 8527 8849
spec 8844 51 8850
subst 8795 8811 8797 8841 8851
subst 8795 8797 8529 8809 8852
s 8528
= 1 8794
+ 8528 0
s 8856
+ 8793 0
s 8858
= 8859 193
add0 8528
law 8861
refl 8857
law 8863
subst 8860 8856 8528 8862 8864
addS 8528 0
law 8866
subst 8795 8857 8854 8865 8867
refl 8791
law 8869
subst 8855 8791 8854 8868 8870
= 8522 193
= 8521 1
* 1 1000
+ 8874 5
+ 1 8875
* 17 8876
* 5 845
+ 8878 17
+ 5 8879
* 112 8880
= 8881 1
* 17 8875
+ 70 8883
* 112 8879
+ 148 8885
= 8886 1
+ 2558 8883
+ 2078 8885
= 8889 8554
= 8885 1
* 17 8874
+ 8892 69
* 112 8878
+ 8894 348
= 8895 1
+ 8526 69
+ 8543 348
= 8898 8552
refl 8897
law 8900
subst 8899 69 1000 2720 8901
+ 1 348
= 8895 8903
= 8894 1
* 17 1000
* 1 8906
* 5 7872
= 8908 59
= 7872 1
* 1000 17
spec 2712 17 2715
* 69 17
= 7878 2584
refl 8913
law 8915
subst 8914 69 1000 2720 8916
= 1 7878
spec 2727 17 2728
subst 8918 8913 8906 8919 8916
subst 8910 8913 8911 8917 8920
subst 8910 8911 8525 8912 8921
refl 8907
law 8923
subst 8909 8906 8525 8922 8924
* 2558 1000
spec 2632 1000 2633
* 70 1000
* 148 845
= 8929 7187
refl 8928
law 8931
subst 8930 70 2558 2608 8932
= 1 8929
spec 2644 1000 2650
subst 8934 8928 8892 8935 8932
subst 8905 8928 8926 8933 8936
subst 8905 8926 8907 8927 8937
subst 8905 8907 8526 8925 8938
refl 8893
law 8940
subst 8904 8892 8526 8939 8941
subst 8896 8897 8541 8902 8942
+ 8878 1
* 112 8944
+ 8894 238
= 8945 8946
spec 2665 8874 2666
spec 8947 5 8948
subst 8891 8893 8541 8943 8949
refl 8888
law 8951
subst 8890 8883 8541 8950 8952
+ 1 8885
= 8886 8954
refl 8884
law 8956
subst 8955 70 2558 2608 8957
subst 8887 8888 8547 8953 8958
spec 2665 1 2666
spec 6600 8875 8960
subst 8882 8884 8547 8959 8961
subst 8882 8547 8528 8564 8962
= 8521 238
= 8520 1
+ 8875 1
+ 8879 5
= 8967 1
+ 8874 13
+ 8878 8
+ 5 8944
= 8970 8971
* 17 2137
+ 8973 8
+ 8973 1
+ 5 8975
= 8974 8976
all 8977
spec 34 8874 1063
spec 8978 1 8979
spec 8972 5 8980
+ 8874 8
+ 8878 18
= 8983 8944
refl 8982
law 8985
subst 8984 8 13 6793 8986
+ 8879 1
+ 8878 25
= 8988 8989
+ 8973 5
+ 8991 1
= 8992 8974
all 8993
spec 23 8874 1063
spec 8994 5 8995
spec 8990 1 8996
subst 8968 8982 8969 8987 8997
subst 8968 8969 8876 8981 8998
= 8520 13
= 8519 1
* 5 8535
* 17 8538
= 9003 1
+ 5 8874
spec 5927 8874 5928
* 5 2558
+ 6584 9007
* 17 2078
+ 6587 9009
= 9010 1
+ 5 9007
+ 17 9009
= 9013 25
= 9009 1
* 64 17
spec 7490 17 7491
* 59 17
* 69 112
= 9019 2584
refl 9018
law 9021
subst 9020 59 64 8618 9022
= 1 9019
spec 84 17 8623
subst 9024 9018 9007 9025 9022
subst 9015 9018 9016 9023 9026
subst 9015 9016 8874 9017 9027
refl 9012
law 9029
subst 9014 9007 8874 9028 9030
+ 1 9009
= 9010 9032
refl 9008
law 9034
subst 9033 6584 5 6610 9035
subst 9011 9012 9005 9031 9036
spec 6617 2558 6618
subst 9004 9008 9005 9037 9038
subst 9004 9005 8875 9006 9039
= 8519 70
refl 403
law 9042
subst 9041 402 8535 8751 9043
subst 9001 9002 8875 9040 9044
refl 404
law 9046
subst 9000 403 8875 9045 9047
subst 8965 8966 8876 8999 9048
refl 405
law 9050
subst 8964 404 8876 9049 9051
subst 8873 8877 8528 8963 9052
refl 406
law 9054
subst 8872 405 8528 9053 9055
subst 8523 8854 8791 8871 9056
subst 8523 8791 8529 8853 9057
subst 8523 8529 408 8790 9058
gen 9059
gen 9060
gen 9061
mp 412 8517 9062
intro 9063
* 897 5
* 8467 1
s 9066
= 9065 9067
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
= 58 364
imp 9075 89
all 9076
spec 4649 193 1063
spec 220 1 1063
mp 220 9078 9079
= 113 127
imp 9081 89
all 9082
imp 9083 89
imp 635 186
imp 954 9085
spec 8161 17 8162
spec 9086 112 9087
+ 193 5
= 9089 17
spec 421 5 1063
+ 6 17
= 9092 1
+ 51 13
+ 168 5
= 1 9095
= 9095 1
+ 51 17
+ 9098 5
= 9099 1
+ 51 18
= 9101 216
refl 8014
law 9103
subst 9102 8 13 6793 9104
+ 9098 1
+ 51 25
= 9106 9107
spec 8573 5 8574
spec 9108 1 9109
subst 9100 8014 9094 9105 9110
= 9095 13
= 168 1
+ 5 51
spec 5927 51 5928
+ 17 51
= 1 9116
= 9116 1
+ 5 0
s 9119
+ 17 0
s 9121
= 9122 193
add0 5
law 9124
refl 9120
law 9126
subst 9123 9119 5 9125 9127
addS 5 0
law 9129
subst 9118 9120 6 9128 9130
refl 9114
law 9132
subst 9117 9114 6 9131 9133
subst 9113 9114 6747 9115 9134
refl 7
law 9136
subst 9112 6 6747 9135 9137
subst 9097 8571 9094 9111 9138
subst 9096 7 9094 9139 9137
+ 216 5
spec 8573 1 8574
spec 8572 5 9142
= 9092 42
= 6 1
+ 1 51
spec 15 1 1063
spec 14 51 9147
= 1 9114
= 9114 1
+ 1 0
s 9151
= 9120 193
add0 1
law 9154
refl 9152
law 9156
subst 9153 9151 1 9155 9157
addS 1 0
law 9159
subst 9150 9152 193 9158 9160
refl 9146
law 9162
subst 9149 9146 193 9161 9163
subst 9145 9146 216 9148 9164
refl 9089
law 9166
subst 9144 193 216 9165 9167
subst 9093 9141 9094 9143 9168
subst 9093 9094 7 9140 9169
subst 9093 7 17 1063 9170
mp 9090 9091 9171
intro 9172
mp 423 9088 9173
mp 9084 9174 1063
mp 5949 9080 9175
* 1321 5
s 8438
= 9177 9178
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
* 897 1
* 896 896
* 896 9187
s 9188
= 9186 9189
imp 9190 89
all 9191
= 216 896
imp 9193 89
all 9194
imp 9195 89
spec 346 380 1063
= 216 568
imp 9198 89
all 9199
imp 9200 89
imp 229 9201
imp 6114 9202
spec 236 168 1063
spec 9203 364 9204
mp 6110 9205 6145
mp 4696 9206 1063
mp 9196 9197 9207
* 1578 5
s 8421
= 9209 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
* 561 17
* 561 1320
* 9218 9219
+ 9220 5
* 1321 9221
= 9222 9178
imp 9223 89
all 9224
imp 9225 89
* 283 5
* 283 896
* 9227 9228
+ 9229 1
spec 9215 9230 1063
* 897 9230
* 8467 9229
s 9233
= 9232 9234
spec 9224 9229 1063
= 9222 1
* 897 9229
+ 9238 9186
* 1321 9220
+ 9240 9177
= 9241 1
+ 9238 9189
* 1320 1320
* 1320 9244
s 9245
+ 9240 9246
= 9247 1
* 513 9229
s 9249
+ 9238 9250
* 1189 9220
s 9252
+ 9240 9253
= 9254 1
+ 897 513
* 9256 9229
s 9257
+ 1321 1189
* 9259 9220
s 9260
* 1 9220
s 9262
= 9261 9263
= 1 8437
= 8437 1
+ 283 168
* 9267 512
s 9268
+ 561 283
* 9270 519
s 9271
= 9272 1
+ 896 513
s 9274
= 1 9259
+ 1321 1
+ 1320 1
s 9278
= 9277 9279
spec 11 896 1063
spec 9280 513 9281
refl 9256
law 9283
subst 9276 9256 9275 9282 9284
= 9272 193
* 9270 1
+ 571 288
= 9287 9288
+ 563 5
* 9290 1
+ 5366 59
= 9291 9292
all 9293
spec 80 283 1063
spec 9294 168 9295
spec 9289 512 9296
refl 9269
law 9298
subst 9286 9268 9274 9297 9299
subst 9273 9275 9256 9285 9300
s 3480
= 8437 9302
+ 283 17
s 9304
= 1 9270
addS 283 17
law 9307
refl 9267
law 9309
subst 9306 9267 9305 9308 9310
= 563 193
+ 561 112
= 1 9313
refl 9304
law 9315
subst 9314 9304 127 1063 9316
refl 561
law 9318
subst 9312 127 9304 9317 9319
subst 6758 9305 9267 9311 9320
refl 8467
law 9322
subst 9303 561 9267 9321 9323
subst 9266 9269 9256 9301 9324
subst 9265 8467 9256 9325 9323
refl 9258
law 9327
subst 9264 9256 8467 9326 9328
+ 9238 9249
s 9330
+ 9240 9252
s 9332
= 9333 193
= 1 9260
* 9259 1
* 1321 1
* 1189 1
+ 9337 9338
= 9336 9339
+ 1578 5
* 9341 1
* 1578 1
+ 9343 59
= 9342 9344
all 9345
spec 80 897 1063
spec 9346 513 9347
spec 9340 9229 9348
refl 9257
law 9350
subst 9335 9257 9330 9349 9351
refl 9331
law 9353
subst 9334 9330 9257 9352 9354
addS 9238 9249
law 9356
subst 9255 9331 9258 9355 9357
subst 9255 9258 9234 9329 9358
+ 9240 193
= 9247 9360
= 1 9252
= 9252 1
* 168 9227
* 512 9228
* 9364 9365
* 519 9219
* 1 9367
= 9368 9245
* 283 9218
= 1 9370
= 9370 1
* 168 5
* 283 9373
* 283 17
* 561 9375
= 9376 571
refl 9374
law 9378
subst 9377 9373 512 1063 9379
+ 8878 2078
+ 1000 9381
+ 5 9382
= 1 9376
= 9376 1
+ 5 1000
* 7339 9386
* 6730 7191
= 9388 1
+ 9386 9381
+ 7191 1
+ 17 8590
= 9391 9392
spec 6498 1000 6499
spec 9393 9381 9394
* 51 9386
* 112 9386
+ 9396 9397
* 51 7191
* 127 7191
+ 9399 9400
= 9401 1
+ 9386 9397
+ 7191 9400
= 9404 9391
= 9400 1
+ 2078 8878
+ 1 843
= 8558 9408
spec 15 2078 1063
spec 9409 8878 9410
* 112 1000
+ 148 9412
* 127 845
+ 146 9414
= 9415 1
+ 2078 9412
+ 843 9414
= 9418 8558
= 9414 1
* 5 348
* 17 2188
= 9422 70
refl 9421
law 9424
subst 9423 348 845 2855 9425
* 2078 17
* 843 1
* 17 957
= 9428 9429
spec 2713 112 2714
spec 9430 17 9431
* 148 17
* 146 112
= 9434 2584
refl 9433
law 9436
subst 9435 148 2078 7913 9437
= 1 9434
* 146 1
* 127 70
= 9440 9441
spec 7888 5 7889
spec 9442 17 9443
subst 9439 9433 9412 9444 9437
subst 9420 9433 9427 9438 9445
subst 9420 9427 9421 9432 9446
subst 9420 9421 8878 9426 9447
refl 9417
law 9449
subst 9419 9412 8878 9448 9450
+ 1 9414
= 9415 9452
refl 9413
law 9454
subst 9453 148 2078 7913 9455
subst 9416 9417 9407 9451 9456
* 127 25
+ 146 957
= 9458 9459
* 364 8
+ 728 730
= 9461 9462
all 9463
spec 74 112 1063
spec 9464 5 9465
spec 9460 1000 9466
subst 9406 9413 9407 9457 9467
subst 9406 9407 9381 9411 9468
refl 9403
law 9470
subst 9405 9397 9381 9469 9471
+ 1 9400
= 9401 9473
= 9399 1
* 51 1000
+ 7035 9476
+ 2169 7958
= 9478 1
+ 5 9476
+ 17 7958
= 9481 25
spec 56 1000 1063
refl 9480
law 9484
subst 9482 9476 1000 9483 9485
+ 1 7958
= 9478 9487
refl 9477
law 9489
subst 9488 7035 5 7972 9490
subst 9479 9480 9386 9486 9491
spec 7979 1000 7985
subst 9475 9477 9386 9492 9493
refl 9398
law 9495
subst 9474 9396 9386 9494 9496
subst 9402 9403 9390 9472 9497
spec 8080 9386 8081
subst 9389 9398 9390 9498 9499
subst 9389 9390 9383 9395 9500
* 7339 9373
* 6730 9375
= 9503 8078
= 9375 1
* 9098 5
* 7339 17
= 9507 1
+ 7035 69
+ 2169 348
= 9510 1
+ 5 69
+ 17 348
= 9513 25
refl 9512
law 9515
subst 9514 69 1000 2720 9516
= 9510 8903
refl 9509
law 9519
subst 9518 7035 5 7972 9520
subst 9511 9512 9386 9517 9521
= 8059 8062
spec 6751 17 6752
spec 9523 5 9524
subst 9508 9509 9386 9522 9525
= 9375 2558
= 283 1
spec 3552 51 3553
= 1 7535
= 7535 1
= 7540 193
add0 17
law 9533
refl 9122
law 9535
subst 9532 9121 17 9534 9536
addS 17 0
law 9538
subst 9531 9122 168 9537 9539
refl 9116
law 9541
subst 9530 9116 168 9540 9542
subst 9528 9116 9098 9529 9543
refl 9373
law 9545
subst 9527 168 9098 9544 9546
subst 9505 9506 9386 9526 9547
refl 9502
law 9549
subst 9504 9373 9386 9548 9550
* 1 9375
= 9376 9552
subst 9553 283 7339 7553 9379
subst 9385 9502 9387 9551 9554
subst 9385 9387 9383 9501 9555
subst 9384 9374 9383 9556 9379
+ 5 2078
* 9098 9558
+ 17 843
* 7339 9560
= 9561 1
+ 1000 8878
+ 9558 9563
+ 845 8973
+ 9560 9565
= 9566 1
+ 2078 9563
+ 5 9568
+ 843 9565
+ 17 9570
= 9571 25
= 9570 1
+ 1000 9407
+ 843 8973
+ 845 9575
= 9576 8590
refl 9574
law 9578
subst 9577 9407 9381 9411 9579
+ 843 8590
+ 845 8558
= 9581 9582
+ 2502 8
+ 5 2759
= 9584 9585
all 9586
spec 34 2078 1063
spec 9587 1000 9588
spec 9583 8878 9589
subst 9573 9574 9382 9580 9590
refl 9569
law 9592
subst 9572 9568 9382 9591 9593
+ 9560 1
+ 17 8558
= 9595 9596
spec 6498 2078 6499
spec 9597 9563 9598
subst 9567 9569 9383 9594 9599
* 51 9558
* 17 9558
+ 9601 9602
* 51 9560
* 112 9560
+ 9604 9605
= 9606 1
+ 9558 9602
+ 9560 9605
= 9609 9595
= 9605 1
+ 69 9009
* 112 843
+ 348 9613
= 9614 1
+ 1000 9009
+ 845 9613
= 9617 8590
= 9613 1
* 1000 112
spec 2712 112 2715
* 348 127
= 9622 2852
refl 9019
law 9624
subst 9623 69 1000 2720 9625
= 1 9622
spec 2727 112 2728
subst 9627 9019 9009 9628 9625
subst 9619 9019 9620 9626 9629
subst 9619 9620 8878 9621 9630
refl 9616
law 9632
subst 9618 9009 8878 9631 9633
+ 1 9613
= 9614 9635
refl 9612
law 9637
subst 9636 69 1000 2720 9638
subst 9615 9616 9563 9634 9639
* 112 25
+ 348 238
= 9641 9642
spec 2665 5 2666
spec 9643 2078 9644
subst 9611 9612 9563 9640 9645
refl 9608
law 9647
subst 9610 9602 9563 9646 9648
+ 1 9605
= 9606 9650
= 9604 1
+ 7035 8684
* 51 843
+ 2169 9654
= 9655 1
+ 5 8684
+ 17 9654
= 9658 25
spec 56 2078 1063
refl 9657
law 9661
subst 9659 8684 2078 9660 9662
+ 1 9654
= 9655 9664
refl 9653
law 9666
subst 9665 7035 5 7972 9667
subst 9656 9657 9558 9663 9668
spec 7979 2078 7985
subst 9652 9653 9558 9669 9670
refl 9603
law 9672
subst 9651 9601 9558 9671 9673
subst 9607 9608 9564 9649 9674
spec 9523 9558 9524
subst 9562 9603 9564 9675 9676
subst 9562 9564 9383 9600 9677
* 9098 9227
* 7339 9218
= 9680 8059
= 9218 1
* 7339 5
* 6730 17
= 9684 1
+ 7035 148
+ 2169 146
= 9687 1
+ 5 148
+ 17 146
= 9690 25
refl 9689
law 9692
subst 9691 148 2078 7913 9693
+ 1 146
= 9687 9695
refl 9686
law 9697
subst 9696 7035 5 7972 9698
subst 9688 9689 9558 9694 9699
spec 8080 5 8081
subst 9685 9686 9558 9700 9701
= 9218 2558
refl 9227
law 9704
subst 9703 283 7339 7553 9705
subst 9682 9683 9558 9702 9706
refl 9679
law 9708
subst 9681 9227 9558 9707 9709
* 1 9218
= 9370 9711
refl 9364
law 9713
subst 9712 168 9098 9544 9714
subst 9372 9679 9559 9710 9715
subst 9372 9559 9383 9678 9716
subst 9372 9383 9374 9557 9717
subst 9372 9374 896 9380 9718
subst 9371 9364 896 9719 9714
* 1320 1
= 9721 9245
= 1 9367
= 9367 1
* 512 283
* 9725 896
* 519 561
* 9727 1320
* 1 1320
= 9728 9729
= 1380 3480
spec 66 512 1063
spec 9731 283 9732
refl 9726
law 9734
subst 9730 9725 896 9733 9735
= 1 9728
* 9727 1
* 519 571
= 9738 9739
* 1766 1
* 690 59
= 9741 9742
all 9743
spec 86 512 1063
spec 9744 283 9745
spec 9740 896 9746
subst 9737 9726 9365 9747 9735
subst 9724 9726 9187 9736 9748
refl 9365
law 9750
subst 9723 9365 9187 9749 9751
refl 9188
law 9753
subst 9722 9187 9365 9752 9754
subst 9369 896 9364 9720 9755
* 9218 1
* 1189 9757
* 9370 1380
= 9758 9759
* 6220 59
* 568 1768
= 9761 9762
all 9763
* 5362 59
* 3945 70
= 9765 9766
all 9767
all 9768
spec 354 168 1063
spec 9769 512 9770
spec 9764 9227 9771
spec 9760 9228 9772
subst 9363 9366 9188 9756 9773
refl 9249
law 9775
subst 9362 9249 9188 9774 9776
refl 9243
law 9778
subst 9361 9188 9249 9777 9779
subst 9248 9251 9234 9359 9780
+ 9240 1
= 9241 9782
refl 9239
law 9784
subst 9783 9186 9189 1063 9785
subst 9242 9243 9234 9781 9786
+ 9220 1
* 1321 9788
+ 9240 9337
= 9789 9790
* 1578 8
+ 9209 9343
= 9792 9793
all 9794
spec 74 897 1063
spec 9795 9229 9796
spec 9791 1 9797
subst 9237 9239 9234 9787 9798
mp 9235 9236 9799
intro 9800
mp 9226 9231 9801
intro 9802
mp 9217 1063 9803
intro 9804
gen 9805
mp 9192 9208 9806
intro 9807
dne 9808
mp 9185 1063 9809
intro 9810
gen 9811
mp 9077 9176 9812
intro 9813
dne 9814
mp 9074 1063 9815
intro 9816
gen 9817
mp 378 1063 9818
intro 9819
dne 9820
intro 9821
intro 9822
intro 9823
intro 9824
gen 9825
gen 9826
gen 9827
gen 9828
mp 401 9064 9829
intro 9830
* 2188 69
= 9832 1
* 112 83
* 112 69
* 127 9835
= 9836 1
* 112 7489
* 146 148
= 1 9839
spec 9442 70 9443
refl 350
law 9842
subst 9840 350 9838 9841 9843
= 9836 957
= 9835 1
* 17 148
= 1 9847
= 9847 1
= 9847 70
refl 7489
law 9851
subst 9850 70 2558 2608 9852
subst 9849 9007 8874 9028 9853
subst 9848 7489 8874 9854 9852
* 17 64
= 9412 1
* 1 69
= 9421 59
refl 9858
law 9860
subst 9859 69 1000 2720 9861
* 2558 5
spec 2632 5 2633
* 70 5
= 9433 2558
refl 9865
law 9867
subst 9866 70 2558 2608 9868
= 1 9433
spec 2644 5 2650
subst 9870 9865 9856 9871 9868
subst 9857 9865 9863 9869 9872
subst 9857 9863 9858 9864 9873
subst 9857 9858 8874 9862 9874
= 9835 238
refl 83
law 9877
subst 9876 59 64 8618 9878
subst 9846 9856 8874 9875 9879
subst 9846 8874 7489 9855 9880
refl 9834
law 9882
subst 9845 83 7489 9881 9883
subst 9837 9838 350 9844 9884
spec 7887 59 7890
subst 9833 9834 350 9885 9886
gen 9887
gen 9888
gen 9889
gen 9890
mp 355 9831 9891
intro 9892
spec 337 1 1063
mp 229 9894 1063
* 168 1
* 17 8524
s 9897
= 9896 9898
imp 9899 89
all 9900
imp 9901 89
s 59
* 6 9903
= 9904 341
spec 9900 9903 1063
s 64
* 193 9907
* 1 1
* 1 9909
s 9910
= 9908 9911
subst 4924 5 193 1063 4926
s 6
* 6 5
s 9915
* 9914 9916
= 9917 1
+ 9909 9910
+ 9909 9919
+ 9909 9920
+ 1 9921
+ 1 9922
+ 1 9923
+ 51 9924
+ 51 9925
* 193 193
* 193 9927
s 9928
* 6 6
* 6 9930
s 9931
= 1 9932
= 9932 1
+ 9925 51
+ 339 340
+ 339 9936
+ 339 9937
+ 5 9938
+ 5 9939
+ 5 9940
+ 51 9941
+ 9942 51
= 9943 1
+ 9924 51
+ 51 9945
+ 9941 51
+ 51 9947
= 9948 216
= 9947 1
+ 51 9923
+ 1 9951
spec 8015 9923 8017
+ 9923 51
+ 1 9954
+ 9940 51
+ 5 9956
= 9957 8
= 9956 1
+ 51 9922
+ 1 9960
spec 8015 9922 8017
+ 9922 51
+ 1 9963
+ 9939 51
+ 5 9965
= 9966 8
= 9965 1
+ 51 9921
+ 1 9969
spec 8015 9921 8017
+ 9921 51
+ 1 9972
+ 9938 51
+ 5 9974
= 9975 8
= 9974 1
+ 51 9920
+ 9909 9978
+ 339 216
+ 339 1
+ 51 9981
= 9980 9982
+ 8524 8
+ 8524 1
+ 5 9985
= 9984 9986
all 9987
spec 34 9909 1063
spec 9988 51 9989
spec 9983 9920 9990
+ 9920 51
+ 9909 9992
+ 9937 51
+ 339 9994
= 9995 9981
= 9994 1
+ 51 9919
+ 9909 9998
spec 9983 9919 9990
+ 9919 51
+ 9909 10001
+ 9936 51
+ 339 10003
= 10004 9981
= 10003 1
+ 51 9910
+ 9909 10007
spec 9983 9910 9990
+ 9910 51
+ 9909 10010
+ 340 51
+ 339 10012
= 10013 9981
+ 340 1
+ 1 340
= 10015 10016
spec 15 9910 1063
spec 10017 51 10018
refl 10011
law 10020
subst 10014 10010 10007 10019 10021
+ 9936 1
+ 339 10015
= 10023 10024
+ 8524 5
+ 10026 1
= 10027 9984
all 10028
spec 23 9909 1063
spec 10029 9910 10030
spec 10025 51 10031
subst 10006 10011 10008 10022 10032
subst 10006 10008 9998 10009 10033
refl 10002
law 10035
subst 10005 10001 9998 10034 10036
+ 9937 1
+ 339 10023
= 10038 10039
spec 10029 9919 10030
spec 10040 51 10041
subst 9997 10002 9999 10037 10042
subst 9997 9999 9978 10000 10043
refl 9993
law 10045
subst 9996 9992 9978 10044 10046
+ 9938 1
+ 339 10038
= 10048 10049
spec 10029 9920 10030
spec 10050 51 10051
subst 9977 9993 9979 10047 10052
subst 9977 9979 9969 9991 10053
refl 9973
law 10055
subst 9976 9972 9969 10054 10056
+ 9939 1
+ 5 10048
= 10058 10059
spec 22 9921 6534
spec 10060 51 10061
subst 9968 9973 9970 10057 10062
subst 9968 9970 9960 9971 10063
refl 9964
law 10065
subst 9967 9963 9960 10064 10066
+ 9940 1
+ 5 10058
= 10068 10069
spec 22 9922 6534
spec 10070 51 10071
subst 9959 9964 9961 10067 10072
subst 9959 9961 9951 9962 10073
refl 9955
law 10075
subst 9958 9954 9951 10074 10076
+ 9941 1
+ 5 10068
= 10078 10079
spec 22 9923 6534
spec 10080 51 10081
subst 9950 9955 9952 10077 10082
subst 9950 9952 9925 9953 10083
refl 9946
law 10085
subst 9949 9945 9925 10084 10086
+ 9942 1
+ 51 10078
= 10088 10089
spec 8573 9924 8574
spec 10090 51 10091
subst 9944 9946 9926 10087 10092
s 9925
= 1 9943
+ 9925 0
s 10096
+ 9942 0
s 10098
= 10099 193
add0 9925
law 10101
refl 10097
law 10103
subst 10100 10096 9925 10102 10104
addS 9925 0
law 10106
subst 9944 10097 10094 10105 10107
refl 9935
law 10109
subst 10095 9935 10094 10108 10110
= 9932 193
= 9931 1
+ 1 9909
+ 1 10114
+ 51 10115
* 216 10116
+ 5 339
+ 5 10118
+ 51 10119
* 6747 10120
= 10121 1
+ 1 9920
+ 10116 10123
+ 5 9937
+ 10120 10125
= 10126 1
+ 10115 10123
+ 51 10128
+ 10119 10125
+ 51 10130
= 10131 216
= 10130 1
+ 10114 10123
+ 1 10134
+ 10118 10125
+ 5 10136
= 10137 8
= 10136 1
+ 9909 10123
+ 1 10140
+ 339 10125
+ 5 10142
= 10143 8
+ 339 8
+ 5 9981
= 10145 10146
spec 9988 1 9989
spec 10147 9920 10148
refl 10141
law 10150
subst 10144 10140 9922 10149 10151
+ 10118 1
= 10153 10146
spec 22 9909 6534
spec 10154 10123 10155
subst 10139 10141 9923 10152 10156
refl 10135
law 10158
subst 10138 10134 9923 10157 10159
+ 10119 1
+ 5 10153
= 10161 10162
spec 22 10114 6534
spec 10163 10123 10164
subst 10133 10135 9924 10160 10165
refl 10129
law 10167
subst 10132 10128 9924 10166 10168
+ 10120 1
+ 51 10161
= 10170 10171
spec 8573 10115 8574
spec 10172 10123 10173
subst 10127 10129 9925 10169 10174
* 51 10116
* 1 10116
+ 10176 10177
* 51 10120
* 5 10120
+ 10179 10180
= 10181 1
+ 10116 10177
+ 10120 10180
= 10184 10170
= 10180 1
* 1 10115
+ 52 10187
* 5 10119
+ 6584 10189
= 10190 1
+ 1 10187
+ 5 10189
= 10193 8
= 10189 1
* 1 10114
+ 9909 10196
* 5 10118
+ 339 10198
= 10199 9981
* 5 8
+ 339 59
= 10201 10202
spec 73 1 6638
spec 10203 9909 10204
refl 10197
law 10206
subst 10200 10196 9919 10205 10207
spec 10203 10114 10204
subst 10195 10197 9920 10208 10209
refl 10192
law 10211
subst 10194 10187 9920 10210 10212
+ 1 10189
= 10190 10214
refl 10188
law 10216
subst 10215 52 1 6646 10217
subst 10191 10192 10123 10213 10218
spec 6653 10115 6654
subst 10186 10188 10123 10219 10220
refl 10183
law 10222
subst 10185 10177 10123 10221 10223
+ 1 10180
= 10181 10225
= 10179 1
* 51 10115
+ 2146 10228
* 51 10119
+ 2146 10230
= 10231 1
+ 51 10228
+ 51 10230
= 10234 216
= 10230 1
* 51 10114
+ 55 10237
* 51 10118
+ 7035 10239
= 10240 1
+ 1 10237
+ 5 10239
= 10243 8
= 10239 1
* 51 9909
+ 55 10246
* 51 339
+ 7035 10248
= 10249 1
+ 1 10246
+ 5 10248
= 10252 8
spec 56 9909 1063
refl 10251
law 10255
subst 10253 10246 9909 10254 10256
+ 1 10248
= 10249 10258
refl 10247
law 10260
subst 10259 55 1 7117 10261
subst 10250 10251 10114 10257 10262
spec 7983 1 7984
spec 7982 9909 10264
subst 10245 10247 10114 10263 10265
refl 10242
law 10267
subst 10244 10237 10114 10266 10268
+ 1 10239
= 10240 10270
refl 10238
law 10272
subst 10271 55 1 7117 10273
subst 10241 10242 10115 10269 10274
spec 7982 10114 10264
subst 10236 10238 10115 10275 10276
refl 10233
law 10278
subst 10235 10228 10115 10277 10279
+ 1 10230
= 10231 10281
refl 10229
law 10283
subst 10282 2146 51 2147 10284
subst 10232 10233 10116 10280 10285
spec 8702 10115 8703
subst 10227 10229 10116 10286 10287
refl 10178
law 10289
subst 10226 10176 10116 10288 10290
subst 10182 10183 10124 10224 10291
spec 6751 1 6752
spec 6750 10116 10293
subst 10122 10178 10124 10292 10294
subst 10122 10124 9925 10175 10295
* 216 9927
* 6747 9930
= 10298 6748
= 9930 1
* 216 216
* 6747 6747
= 10302 1
+ 216 10114
spec 8572 10114 9142
* 1 216
+ 8700 10306
* 51 6747
* 5 6747
+ 10308 10309
= 10310 1
+ 216 10306
+ 6747 10309
= 10313 8571
= 10309 1
+ 52 9909
+ 6584 339
+ 1 339
= 10317 10318
refl 10316
law 10320
subst 10319 52 1 6646 10321
spec 6653 1 6654
subst 10315 10316 10114 10322 10323
refl 10312
law 10325
subst 10314 10306 10114 10324 10326
+ 1 10309
= 10310 10328
= 10308 1
+ 2146 7035
= 10331 1
+ 51 55
+ 51 7035
= 10334 216
refl 10333
law 10336
subst 10335 55 1 7117 10337
+ 1 7035
= 10331 10339
refl 8701
law 10341
subst 10340 2146 51 2147 10342
subst 10332 10333 216 10338 10343
spec 8702 1 8703
subst 10330 8701 216 10344 10345
refl 10307
law 10347
subst 10329 8700 216 10346 10348
subst 10311 10312 10304 10327 10349
spec 6750 216 10293
subst 10303 10307 10304 10350 10351
subst 10303 10304 10116 10305 10352
* 216 193
* 6747 6
= 10355 6748
refl 10354
law 10357
subst 10356 193 216 9165 10358
* 1 6
= 9930 10360
refl 9927
law 10362
subst 10361 193 216 9165 10363
subst 10300 10354 10301 10359 10364
subst 10300 10301 10116 10353 10365
refl 10297
law 10367
subst 10299 9927 10116 10366 10368
* 1 9930
= 9931 10370
refl 9928
law 10372
subst 10371 193 216 9165 10373
subst 10113 10297 10117 10369 10374
subst 10113 10117 9925 10296 10375
refl 9929
law 10377
subst 10112 9928 9925 10376 10378
subst 9934 10094 9935 10111 10379
subst 9934 9935 9926 10093 10380
subst 9933 9929 9926 10381 10378
+ 51 216
+ 51 10114
* 10383 10384
+ 51 6747
+ 51 10118
* 10386 10387
= 10388 1
+ 1 10123
+ 51 10390
+ 10384 10391
+ 5 10125
+ 51 10393
+ 10387 10394
= 10395 1
+ 10114 10391
+ 51 10397
+ 10118 10394
+ 51 10399
= 10400 216
= 10399 1
+ 9909 10391
+ 1 10403
+ 339 10394
+ 5 10405
= 10406 8
= 10405 1
+ 9909 10390
+ 51 10409
+ 339 10393
+ 51 10411
= 10412 216
= 10411 1
spec 10147 10123 10148
subst 10414 10141 9923 10152 10415
refl 10410
law 10417
subst 10413 10409 9923 10416 10418
spec 9983 10390 9990
subst 10408 10410 9951 10419 10420
refl 10404
law 10422
subst 10407 10403 9951 10421 10423
spec 10154 10391 10155
subst 10402 10404 9952 10424 10425
subst 10402 9952 9925 9953 10426
refl 10398
law 10428
subst 10401 10397 9925 10427 10429
+ 10387 1
+ 51 10153
= 10431 10432
spec 8573 10114 8574
spec 10433 10391 10434
subst 10396 10398 9926 10430 10435
* 51 10384
* 216 10384
+ 10437 10438
* 51 10387
* 6747 10387
+ 10440 10441
= 10442 1
+ 10384 10438
+ 10387 10441
= 10445 10431
= 10441 1
+ 1 9919
+ 10384 10448
+ 5 9936
+ 10387 10450
= 10451 1
+ 10114 10448
+ 51 10453
+ 10118 10450
+ 51 10455
= 10456 216
= 10455 1
+ 9909 10448
+ 1 10459
+ 339 10450
+ 5 10461
= 10462 8
spec 10147 9919 10148
refl 10460
law 10465
subst 10463 10459 10123 10464 10466
spec 10154 10448 10155
subst 10458 10460 10390 10467 10468
refl 10454
law 10470
subst 10457 10453 10390 10469 10471
spec 10433 10448 10434
subst 10452 10454 10391 10472 10473
* 1 10384
+ 10437 10475
* 5 10387
+ 10440 10477
= 10478 1
+ 10384 10475
+ 10387 10477
= 10481 10431
= 10477 1
+ 52 10196
+ 6584 10198
= 10485 1
+ 1 10196
+ 5 10198
= 10488 8
refl 10487
law 10490
subst 10489 10196 9919 10205 10491
+ 1 10198
= 10485 10493
refl 10484
law 10495
subst 10494 52 1 6646 10496
subst 10486 10487 10448 10492 10497
spec 6653 10114 6654
subst 10483 10484 10448 10498 10499
refl 10480
law 10501
subst 10482 10475 10448 10500 10502
+ 1 10477
= 10478 10504
= 10440 1
+ 2146 10237
+ 2146 10239
= 10508 1
+ 51 10237
+ 51 10239
= 10511 216
refl 10510
law 10513
subst 10512 10237 10114 10266 10514
= 10508 10270
refl 10507
law 10517
subst 10516 2146 51 2147 10518
subst 10509 10510 10384 10515 10519
spec 8702 10114 8703
subst 10506 10507 10384 10520 10521
refl 10476
law 10523
subst 10505 10437 10384 10522 10524
subst 10479 10480 10449 10503 10525
spec 6750 10384 10293
subst 10447 10476 10449 10526 10527
subst 10447 10449 10391 10474 10528
refl 10444
law 10530
subst 10446 10438 10391 10529 10531
+ 1 10441
= 10442 10533
refl 10439
law 10535
subst 10534 10437 10384 10522 10536
subst 10443 10444 10392 10532 10537
* 10386 1
+ 55 6748
= 10539 10540
spec 6751 216 6752
spec 10541 10384 10542
subst 10389 10439 10392 10538 10543
subst 10389 10392 9926 10436 10544
* 193 1
s 10546
* 10383 10547
* 10386 9916
= 10549 10539
= 9916 1
+ 10114 51
+ 10118 51
= 10553 1
+ 51 9909
+ 1 10555
spec 8015 9909 8017
+ 9909 51
+ 1 10558
+ 339 51
+ 5 10560
= 10561 8
= 9981 10318
spec 15 9909 1063
spec 10563 51 10564
refl 10559
law 10566
subst 10562 10558 10555 10565 10567
spec 10154 51 10155
subst 10554 10559 10556 10568 10569
subst 10554 10556 10384 10557 10570
s 10114
= 1 10553
+ 10114 0
s 10574
+ 10118 0
s 10576
= 10577 193
add0 10114
law 10579
refl 10575
law 10581
subst 10578 10574 10114 10580 10582
addS 10114 0
law 10584
subst 10554 10575 10572 10583 10585
refl 10552
law 10587
subst 10573 10552 10572 10586 10588
= 9916 193
= 9915 1
* 216 1
* 6747 5
= 10593 1
+ 55 9909
+ 7035 339
= 10596 10318
refl 10595
law 10598
subst 10597 55 1 7117 10599
spec 6750 1 10293
subst 10594 10595 10114 10600 10601
= 9915 64
refl 10546
law 10604
subst 10603 193 216 9165 10605
subst 10591 10592 10114 10602 10606
refl 10547
law 10608
subst 10590 10546 10114 10607 10609
subst 10551 10572 10552 10589 10610
subst 10551 10552 10384 10571 10611
refl 10548
law 10613
subst 10550 10547 10384 10612 10614
* 1 9916
= 9917 10616
s 193
= 9914 1
+ 216 51
+ 6747 51
= 10621 1
+ 51 9146
+ 51 9114
= 10624 216
refl 10623
law 10626
subst 10625 9146 216 9148 10627
spec 8572 51 9142
subst 10622 10623 10383 10628 10629
s 216
= 1 10621
+ 216 0
s 10633
+ 6747 0
s 10635
= 10636 193
add0 216
law 10638
refl 10634
law 10640
subst 10637 10633 216 10639 10641
addS 216 0
law 10643
subst 10622 10634 10631 10642 10644
refl 10620
law 10646
subst 10632 10620 10631 10645 10647
= 9914 193
refl 10618
law 10650
subst 10649 193 216 9165 10651
subst 10619 10631 10620 10648 10652
subst 10619 10620 10383 10630 10653
* 10618 10547
refl 10655
law 10656
subst 10617 10618 10383 10654 10657
subst 9918 10548 10385 10615 10658
subst 9918 10385 9926 10545 10659
subst 9918 9926 9929 10382 10660
subst 9912 193 5 9913 10661
mp 9905 9906 10662
intro 10663
mp 9902 1063 10664
intro 10665
gen 10666
mp 196 9895 10667
intro 10668
dne 10669
intro 10670
gen 10671
mp 347 9893 10672
intro 10673
spec 198 1 1063
= 0 1
imp 10676 89
imp 229 10677
spec 189 0 1063
spec 10678 1 10679
mp 229 10680 1063
subst 1117 1 0 1063 1247
mp 10676 10681 10682
intro 10683
mp 192 10675 10684
intro 10685
gen 10686
mp 338 10674 10687
intro 10688
imp 316 89
all 10690
= 5157 17
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 616 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
* 193 5
spec 300 10702 1063
spec 10701 17 10703
imp 624 89
all 10705
imp 10706 89
spec 10705 1 1063
imp 5164 624
* 381 1
+ 10710 5
= 10711 512
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 977 10716
imp 10717 89
imp 10718 986
all 10719
= 309 519
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 307 10725
imp 10726 89
= 519 318
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 307 10732
imp 10733 89
imp 10727 10734
all 10735
all 10736
spec 329 112 1063
spec 10737 17 10738
spec 10720 5 10739
spec 10709 1 10740
mp 316 10741 1063
mp 325 10708 10742
intro 10743
mp 10707 1063 10744
intro 10745
gen 10746
mp 10691 10704 10747
intro 10748
dne 10749
gen 10750
gen 10751
gen 10752
mp 336 10689 10753
intro 10754
mp 315 1063 5303
intro 10756
dne 10757
mp 307 1063 10758
mp 313 1063 1063
intro 10760
intro 10761
mp 315 1063 10762
intro 10763
dne 10764
spec 464 1 1063
= 364 1
= 1 5316
subst 10768 309 127 1063 5327
subst 10767 309 318 5328 10769
mp 319 10766 10770
intro 10771
mp 466 1063 10772
intro 10773
gen 10774
mp 312 10765 10775
intro 10776
dne 10777
mp 322 10759 10778
intro 10779
intro 10780
gen 10781
gen 10782
gen 10783
gen 10784
mp 330 10755 10785
intro 10786
= 289 168
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
imp 287 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 299 10797
all 10798
= 7 168
imp 10800 89
all 10801
imp 10802 89
+ 9896 5
= 10804 0
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10803 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
ind 299
+ 58 0
= 10816 0
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 220 10821
imp 10822 89
spec 10812 0 1063
mp 220 1063 9079
* 193 0
+ 10826 0
= 10827 0
spec 10818 0 1063
* 6 0
+ 10830 0
= 10831 1
mul0 193
law 10833
add0 10826
law 10835
subst 10832 10826 0 10834 10836
mp 10828 10829 10837
intro 10838
mp 10820 10825 10839
intro 10840
mp 10823 10824 10841
intro 10842
mp 10814 10815 10843
+ 571 5
= 10845 283
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 8184 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
mp 293 1063 1063
intro 10856
intro 10857
mp 295 1063 10858
intro 10859
dne 10860
+ 5366 5
= 10862 561
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 8279 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
= 6 283
imp 10873 89
+ 1065 1
= 10875 561
imp 10876 89
all 10877
imp 10878 89
+ 571 168
= 10880 283
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 10879 10885
imp 10886 89
spec 10870 6 1063
imp 9113 89
+ 914 1
= 10890 5
imp 10891 89
all 10892
imp 10893 89
imp 10889 10894
imp 4543 10895
spec 210 6 1063
spec 10896 283 10897
mp 4493 10898 1063
mp 10874 10899 1063
mp 10879 1063 10900
+ 288 6
= 10902 168
spec 10882 1 1063
+ 568 168
= 10905 1
s 289
s 5350
= 10908 193
refl 10907
law 10910
subst 10909 289 17 1063 10911
addS 288 5
law 10913
subst 10906 10907 168 10912 10914
mp 10903 10904 10915
intro 10916
mp 10884 10901 10917
intro 10918
mp 10887 10888 10919
intro 10920
mp 10872 1063 10921
intro 10922
+ 571 0
= 10924 283
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 6114 10929
imp 10930 89
spec 10870 0 1063
spec 220 112 1063
mp 6114 1063 10933
* 283 193
+ 10935 0
= 10936 168
spec 10926 193 1063
+ 5794 0
= 10939 1
+ 288 283
= 5638 1
+ 64 1
+ 64 168
= 10943 10944
= 1 561
= 1 168
refl 6
law 10948
subst 10947 6 283 1063 10949
refl 283
law 10951
subst 10946 283 6 10950 10952
+ 58 6
refl 10954
law 10955
subst 10945 6 283 10953 10956
subst 10942 10902 168 10915 10957
mulS 283 1
law 10959
add0 10935
law 10961
subst 10940 10935 10941 10960 10962
subst 10940 10941 168 10958 10963
mp 10937 10938 10964
intro 10965
mp 10928 10934 10966
intro 10967
mp 10931 10932 10968
intro 10969
mp 10872 1063 10970
intro 10971
mp 10874 10923 10972
intro 10973
dne 10974
mp 10872 1063 10975
intro 10976
gen 10977
mp 292 10861 10978
intro 10979
dne 10980
intro 10981
mp 295 1063 5527
intro 10983
dne 10984
mp 287 10982 10985
mp 10855 1063 10986
intro 10987
gen 10988
mp 298 1063 10989
intro 10990
dne 10991
intro 10992
gen 10993
mp 10799 10844 10994
gen 10995
mp 301 10787 10996
intro 10997
= 8 283
imp 10999 89
all 11000
imp 11001 89
imp 11002 268
imp 229 11003
all 11004
imp 11005 272
imp 11006 89
imp 11007 89
imp 229 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 280 11013
all 11014
= 8 0
imp 11016 89
all 11017
imp 11018 89
imp 11019 268
imp 229 11020
all 11021
imp 11022 200
imp 11023 89
imp 11024 89
imp 229 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
ind 280
= 59 168
imp 11032 89
all 11033
imp 11034 89
imp 11019 11035
imp 229 11036
all 11037
imp 102 89
imp 11038 11039
imp 11040 89
imp 11041 89
imp 220 11042
imp 11043 89
spec 11028 193 1063
= 216 0
imp 11046 89
all 11047
imp 11048 89
spec 181 0 1063
imp 108 229
imp 225 11051
all 11052
spec 125 51 1063
spec 11053 1 11054
spec 11052 0 11055
mp 229 11056 1063
mp 11019 11057 1063
mp 11049 11050 11058
intro 11059
dne 11060
intro 11061
intro 11062
gen 11063
mp 11038 1063 11064
mp 102 11065 5139
intro 11066
mp 11041 10825 11067
intro 11068
mp 11044 11045 11069
intro 11070
mp 11030 11031 11071
= 8 561
imp 11073 89
all 11074
imp 11075 89
imp 11076 268
imp 229 11077
all 11078
imp 635 89
imp 11079 11080
imp 11081 89
imp 11082 89
imp 229 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
* 5 168
= 216 11089
imp 11090 89
all 11091
imp 11092 89
* 17 283
= 59 11094
imp 11095 89
all 11096
imp 11097 89
imp 11002 11098
imp 229 11099
all 11100
= 113 11089
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 11101 11106
imp 11107 89
imp 11108 89
imp 11093 11109
imp 11110 89
spec 11086 10360 1063
= 216 168
imp 11113 89
all 11114
imp 11115 89
spec 236 1 1063
spec 235 6 11117
mp 229 11118 1063
spec 220 5 1063
mp 11116 11119 11120
mp 11093 1063 11121
imp 10947 89
= 70 112
imp 11124 89
all 11125
imp 11126 89
= 70 148
imp 11128 89
all 11129
imp 11130 89
imp 11127 11131
spec 249 1 1063
spec 248 5 11133
spec 11132 168 11134
imp 363 416
imp 229 11136
spec 11137 1 1063
mp 229 11138 1063
spec 251 17 8402
spec 209 168 5901
mp 11002 11141 1063
mp 11123 11142 1063
mp 287 11140 11143
mp 264 11139 11144
mp 268 11135 11145
mp 11098 1063 11146
intro 11147
= 64 11089
spec 11096 5 1063
= 2558 11094
subst 1117 1 168 1063 1247
* 1 283
= 288 11153
spec 66 168 1063
spec 11154 5 11155
subst 11151 168 1 11152 11156
mp 11149 11150 11157
intro 11158
mp 11098 1063 11159
intro 11160
mp 11123 11148 11161
intro 11162
dne 11163
intro 11164
intro 11165
gen 11166
mp 11101 1063 11167
= 8 11089
imp 11169 89
all 11170
imp 11171 89
spec 4260 1 4261
spec 6064 10360 11173
mp 121 11174 1063
spec 259 1 1063
spec 258 6 11176
mp 11116 11177 11120
mp 11172 11175 11178
mp 11105 11168 11179
intro 11180
mp 11108 11122 11181
intro 11182
mp 11111 11112 11183
intro 11184
intro 11185
mp 121 1063 1063
intro 11187
intro 11188
mp 273 1063 11189
intro 11190
dne 11191
mp 121 11186 11192
intro 11193
mp 271 1063 1063
intro 11195
intro 11196
mp 273 1063 11197
intro 11198
dne 11199
mp 271 11194 11200
intro 11201
mp 274 1063 1063
intro 11203
intro 11204
mp 276 1063 11205
intro 11206
dne 11207
mp 274 11202 11208
intro 11209
mp 276 1063 4454
intro 11211
dne 11212
mp 229 11210 11213
intro 11214
mp 277 11215 1063
mp 11088 1063 11216
intro 11217
gen 11218
mp 279 1063 11219
intro 11220
dne 11221
intro 11222
gen 11223
mp 11015 11072 11224
gen 11225
mp 282 10998 11226
intro 11227
+ 6587 1
= 11229 69
imp 11230 89
all 11231
imp 11232 89
= 25 6587
imp 11234 89
all 11235
imp 11236 89
= 113 7384
imp 11238 89
all 11239
imp 11240 89
+ 7384 1
= 11242 5
imp 11243 89
all 11244
imp 11245 89
imp 11246 121
imp 11241 11247
spec 6065 6584 6066
spec 11248 59 11249
= 5 6584
spec 5908 6584 5909
= 1 6587
refl 6584
law 11254
subst 11253 6584 5 6610 11255
mp 11251 11252 11256
mp 11237 11250 11257
= 11242 148
imp 11259 89
all 11260
imp 11261 89
imp 229 11262
imp 8210 11263
= 147 955
imp 11265 89
all 11266
imp 11267 89
imp 108 11268
imp 6106 11269
all 11270
= 1875 112
imp 11272 89
all 11273
imp 11274 89
+ 2389 1
= 11276 148
imp 11277 89
all 11278
imp 11279 89
imp 108 11280
imp 11275 11281
all 11282
all 11283
spec 157 5 1063
spec 11284 5 11285
spec 11271 51 11286
spec 11264 1 11287
mp 4485 11288 4487
mp 229 11289 1063
mp 11233 11258 11290
intro 11291
gen 11292
gen 11293
mp 260 11228 11294
intro 11295
+ 9116 1
= 11297 9114
imp 11298 89
all 11299
imp 11300 89
= 3208 18
imp 11302 89
all 11303
imp 11304 89
imp 11305 6062
all 11306
spec 166 5 1063
spec 11307 1 11308
spec 164 51 11309
= 169 9114
imp 11311 89
all 11312
imp 11313 89
= 11297 168
imp 11315 89
all 11316
imp 11317 89
+ 7535 1
= 11319 283
imp 11320 89
all 11321
imp 11322 89
= 11319 5
imp 11324 89
all 11325
imp 11326 89
imp 4543 11327
imp 11323 11328
+ 6759 1
= 11330 17
imp 11331 89
all 11332
imp 11333 89
= 11330 5
imp 11335 89
all 11336
imp 11337 89
imp 108 11338
imp 11334 11339
all 11340
spec 125 9114 1063
spec 11341 6 11342
spec 11329 9146 11343
= 9114 6
imp 9118 11327
spec 110 9114 1063
spec 11346 6 11347
subst 10947 6 6747 9135 10949
subst 9118 6747 6 11349 9115
mp 11345 11348 11350
mp 11318 11344 11351
= 7 9114
imp 11353 89
all 11354
imp 11355 89
= 665 168
imp 11357 89
all 11358
imp 11359 89
imp 186 4543
imp 11360 11361
spec 4556 193 4557
spec 11362 9146 11363
mp 173 11364 1063
= 193 9146
imp 9145 186
spec 110 193 1063
spec 11367 9146 11368
subst 9149 9146 216 9148 9163
subst 9145 216 9146 11370 9165
mp 11366 11369 11371
mp 11356 11365 11372
mp 11314 11352 11373
mp 11301 11310 11374
intro 11375
gen 11376
gen 11377
mp 253 11296 11378
intro 11379
= 957 348
imp 11381 89
all 11382
imp 11383 89
* 112 64
= 11385 69
spec 11382 64 1063
* 127 1000
= 11388 1
* 238 5
* 955 17
= 11391 2558
refl 11390
law 11393
subst 11392 238 17 1063 11394
= 1 11391
spec 7888 1 7889
spec 2647 5 11397
subst 11396 11390 11385 11398 11394
subst 11389 11390 69 11395 11399
mp 11386 11387 11400
intro 11401
mp 11384 1063 11402
intro 11403
gen 11404
mp 241 1063 11405
intro 11406
dne 11407
intro 11408
gen 11409
gen 11410
gen 11411
mp 250 11380 11412
intro 11413
+ 2146 1
= 11415 69
imp 11416 89
all 11417
imp 11418 89
= 216 2146
imp 11420 89
all 11421
imp 11422 89
= 11415 5
imp 11424 89
all 11425
imp 11426 89
imp 11427 229
imp 11423 11428
spec 11053 2146 11054
spec 11429 59 11430
= 51 2146
= 51 1
imp 11433 229
spec 110 51 1063
spec 11434 2146 11435
= 1 2146
refl 2146
law 11438
subst 11437 2146 51 2147 11439
mp 11432 11436 11440
mp 11423 11431 11441
= 11415 148
imp 11443 89
all 11444
imp 11445 89
imp 229 11446
imp 493 11447
= 6125 955
imp 11449 89
all 11450
imp 11451 89
imp 108 11452
imp 359 11453
all 11454
spec 6140 5 6141
spec 11455 51 11456
spec 11448 1 11457
mp 225 11458 1063
mp 229 11459 1063
mp 11419 11442 11460
intro 11461
intro 11462
gen 11463
gen 11464
mp 237 11414 11465
intro 11466
imp 97 220
spec 175 0 1063
spec 11468 1 11469
mp 97 11470 8166
gen 11471
mp 221 11467 11472
intro 11473
spec 4556 1 4557
spec 8160 5 11475
spec 4893 1 4894
mp 108 11477 1063
mp 187 11478 1063
mp 186 11476 11479
mp 204 11480 1063
mp 4534 4535 11481
intro 11482
dne 11483
intro 11484
intro 11485
gen 11486
gen 11487
mp 215 11474 11488
intro 11489
mp 192 10675 1063
= 562 112
imp 11492 89
all 11493
imp 11494 89
spec 11493 1 1063
+ 561 5
= 11497 1
= 1 133
refl 135
law 11500
subst 11499 135 17 1063 11501
subst 1389 17 135 11502 1709
= 11497 128
+ 51 3336
+ 112 193
+ 127 6
= 1 11507
= 11507 1
+ 112 216
+ 127 6747
= 11511 1
+ 51 113
+ 51 3207
= 11514 216
spec 2674 1 2675
refl 11513
law 11517
subst 11515 113 3336 11516 11518
+ 127 216
+ 51 128
= 11520 11521
spec 6985 51 6986
spec 11522 1 11523
subst 11512 11513 11505 11519 11524
= 11507 128
refl 11506
law 11527
subst 11526 193 216 9165 11528
subst 11509 11510 11505 11525 11529
subst 11508 11506 11505 11530 11528
+ 7339 1
+ 6730 5
= 11533 1
+ 6730 1
= 11535 11521
spec 8573 112 8574
spec 11536 1 11537
subst 11534 11513 11505 11519 11538
= 11497 13
refl 665
law 11541
subst 11540 283 7339 7553 11542
subst 11498 11532 11505 11539 11543
subst 11498 11505 11506 11531 11544
subst 11504 193 5 9913 11545
subst 11498 135 17 11503 11546
mp 8155 11496 11547
intro 11548
mp 11495 1063 11549
intro 11550
gen 11551
mp 196 11491 11552
intro 11553
dne 11554
mp 8158 1063 11555
intro 11556
= 112 113
= 1 7539
refl 9121
law 11560
subst 11559 9121 17 9534 11561
subst 11558 0 1 10682 11562
subst 1446 25 5 1063 11563
mp 37 1063 11564
intro 11565
dne 11566
mp 8158 1063 11567
intro 11568
mp 192 11557 11569
intro 11570
dne 11571
mp 8158 1063 11572
intro 11573
gen 11574
mp 107 1063 11575
intro 11576
dne 11577
intro 11578
intro 11579
gen 11580
gen 11581
mp 211 11490 11582
intro 11583
imp 186 89
= 8 168
imp 11586 89
all 11587
imp 11588 89
imp 11585 11589
all 11590
imp 206 11591
all 11592
imp 97 89
imp 11594 11019
all 11595
ind 206
mp 97 1063 8166
intro 11598
dne 11599
intro 11600
gen 11601
mp 11596 11597 11602
= 25 283
imp 11604 89
all 11605
imp 11606 89
spec 175 1 1063
spec 174 17 11608
imp 11080 363
spec 11610 1 1063
= 562 6
imp 11612 89
all 11613
imp 11614 89
imp 635 11615
spec 175 17 1063
spec 11616 1 11617
mp 121 11618 1063
subst 4553 193 5 9913 11619
mp 8158 1063 11620
intro 11621
mp 272 11611 11622
mp 264 11609 11623
subst 11076 193 5 9913 11624
mp 11607 1063 11625
intro 11626
gen 11627
mp 196 11491 11628
intro 11629
dne 11630
mp 11589 1063 11631
intro 11632
spec 97 6 1063
subst 11002 0 1 10682 11634
mp 11589 1063 11635
intro 11636
mp 192 11633 11637
intro 11638
dne 11639
intro 11640
gen 11641
intro 11642
gen 11643
mp 11593 11603 11644
mp 207 11584 11645
intro 11646
= 193 0
imp 11648 89
= 6 193
imp 11650 89
all 11651
imp 11652 89
imp 11649 11653
imp 198 11654
all 11655
= 0 0
imp 11657 89
= 0 193
imp 11659 89
all 11660
imp 11661 89
imp 11658 11662
ind 198
refl 0
law 11665
mp 11657 1063 11666
intro 11667
dne 11668
intro 11669
mp 11663 11664 11670
= 193 193
spec 11651 1 1063
refl 193
law 11674
mp 11672 11673 11675
intro 11676
intro 11677
intro 11678
gen 11679
mp 11656 11671 11680
mp 199 11647 11681
intro 11682
mp 186 11476 1063
spec 110 1 1063
spec 109 5 11685
subst 4924 5 1 1063 4926
mp 1117 11686 11687
mp 204 11684 11688
mp 4534 4535 11689
intro 11690
intro 11691
gen 11692
gen 11693
mp 190 11683 11694
intro 11695
nz 1
law 11697
+ 5 193
= 11699 9119
+ 1 6
= 11701 9151
= 6 0
imp 11702 11703
+ 1 168
= 11705 13
= 168 5
imp 11706 11707
all 11708
spec 46 193 1063
spec 11709 0 11710
spec 11704 5 11711
+ 17 6
= 11713 1
= 1 9121
refl 9119
law 11716
subst 11715 9119 5 9125 11717
subst 9097 5 9119 11718 1063
+ 17 6747
= 11720 1
+ 17 216
= 11722 9107
spec 6835 51 6836
spec 11723 1 11724
subst 11721 8014 9094 9105 11725
= 11713 25
refl 11699
law 11728
subst 11727 193 216 9165 11729
subst 11714 8013 9094 11726 11730
subst 11714 9094 7 9140 11731
subst 11714 7 9119 11719 11732
mp 11700 11712 11733
mp 11648 11698 11734
mp 89 1063 11735
intro 11736
gen 11737
mp 179 1063 11738
intro 11739
dne 11740
intro 11741
gen 11742
mp 182 11696 11743
intro 11744
spec 11358 1 1063
+ 283 5
= 11747 193
= 1 135
refl 25
law 11750
subst 11749 25 5 1063 11751
subst 4924 5 25 11752 4926
= 11747 1
+ 51 42
s 25
s 135
= 1 11757
= 11757 1
+ 42 51
+ 1592 51
= 11761 1
+ 1 9098
spec 8015 17 8017
+ 1 9116
+ 5 7535
= 11766 8
refl 11765
law 11768
subst 11767 9116 9098 9529 11769
+ 1592 1
= 11771 6833
spec 22 17 6534
spec 11772 51 11773
subst 11762 11765 11763 11770 11774
subst 11762 11763 11755 11764 11775
s 42
= 1 11761
+ 42 0
s 11779
+ 1592 0
s 11781
= 11782 193
add0 42
law 11784
refl 11780
law 11786
subst 11783 11779 42 11785 11787
addS 42 0
law 11789
subst 11762 11780 11777 11788 11790
refl 11760
law 11792
subst 11778 11760 11777 11791 11793
= 11757 193
refl 11756
law 11796
subst 11795 25 42 3554 11797
subst 11759 11777 11760 11794 11798
subst 11759 11760 11755 11776 11799
subst 11758 11756 11755 11800 11797
+ 7339 5
= 11802 1
+ 51 135
= 11804 216
refl 9107
law 11806
subst 11805 25 42 3554 11807
= 11532 11513
spec 8573 17 8574
spec 11809 1 11810
subst 11803 9107 11755 11808 11811
= 11747 13
refl 169
law 11814
subst 11813 168 9098 9544 11815
subst 11754 9106 11755 11812 11816
subst 11754 11755 11756 11801 11817
subst 11748 25 5 11753 11818
mp 170 11746 11819
intro 11820
mp 11360 1063 11821
intro 11822
gen 11823
mp 107 1063 11824
intro 11825
dne 11826
intro 11827
gen 11828
gen 11829
mp 176 11745 11830
intro 11831
spec 130 1 1063
+ 113 5
= 11834 18
= 3208 113
= 3207 112
imp 11836 11837
= 3915 8
= 3055 5
imp 11839 11840
all 11841
spec 40 113 1063
spec 11842 17 11843
spec 11838 5 11844
+ 3207 17
= 11846 1
+ 1 1592
+ 133 5
= 1 11849
= 11849 1
+ 776 5
= 11852 1
+ 5 3336
spec 32 112 6851
+ 17 3207
= 11856 25
refl 6833
law 11858
subst 11857 113 3336 11516 11859
+ 776 1
+ 17 128
= 11861 11862
spec 6498 112 6499
spec 11863 1 11864
subst 11853 6833 11854 11860 11865
subst 11853 11854 11848 11855 11866
= 11849 13
refl 159
law 11869
subst 11868 135 1592 3843 11870
subst 11851 11771 11848 11867 11871
subst 11850 159 11848 11872 11870
+ 3336 5
+ 5 127
+ 11875 17
= 11876 1
+ 1 135
+ 5 133
= 11879 8
refl 11878
law 11881
subst 11880 135 1592 3843 11882
+ 11875 1
= 11884 3191
spec 22 112 6534
spec 11885 5 11886
subst 11877 11878 11848 11883 11887
= 11846 42
refl 11834
law 11890
subst 11889 113 3336 11516 11891
subst 11847 11874 11848 11888 11892
subst 11847 11848 159 11873 11893
subst 11847 159 18 1063 11894
mp 11835 11845 11895
mp 114 11833 11896
intro 11897
mp 132 1063 11898
intro 11899
gen 11900
mp 162 1063 11901
intro 11902
dne 11903
intro 11904
gen 11905
gen 11906
gen 11907
mp 167 11832 11908
intro 11909
+ 859 1
= 11911 146
imp 11912 89
all 11913
imp 11914 89
+ 2306 1
= 11916 859
imp 11917 89
all 11918
imp 11919 89
+ 2078 957
+ 859 11921
= 11922 146
spec 11918 11921 1063
+ 843 64
+ 2306 11925
= 11926 2584
= 1 3053
refl 475
law 11929
subst 11928 475 127 1063 11930
subst 5318 127 475 11931 5320
* 3053 5
+ 843 11933
+ 2306 11934
* 3053 1
= 11935 11936
= 1 3207
refl 113
law 11939
subst 11938 113 17 1063 11940
subst 1389 17 113 11941 1709
= 11935 1
+ 2078 2502
+ 2573 11944
+ 64 11945
* 475 113
* 3053 3207
= 1 11948
= 11948 1
+ 5 364
* 11951 3336
+ 17 512
* 11953 11875
= 11954 1
+ 64 2078
+ 2573 2502
+ 11956 11957
+ 1000 843
+ 2575 2512
+ 11959 11960
= 11961 1
+ 2078 11957
+ 64 11963
+ 843 11960
+ 1000 11965
= 11966 7224
+ 843 2658
+ 2575 8558
= 11968 11969
spec 9587 2573 9588
spec 11970 2502 11971
refl 11964
law 11973
subst 11967 11963 11945 11972 11974
+ 11959 1
+ 1000 8558
= 11976 11977
spec 7330 2078 7331
spec 11978 11957 11979
subst 11962 11964 11946 11975 11980
* 5 3336
* 364 3336
+ 11982 11983
* 17 11875
* 512 11875
+ 11985 11986
= 11987 1
+ 11956 11983
+ 11959 11986
= 11990 11976
= 11986 1
+ 730 859
+ 792 2306
= 11994 1
+ 2573 859
+ 2575 2306
= 11997 2658
spec 2567 112 2568
refl 11996
law 12000
subst 11998 859 2502 11999 12001
+ 1 2306
= 11994 12003
refl 11993
law 12005
subst 12004 730 2573 2586 12006
subst 11995 11996 11957 12002 12007
* 512 8
+ 792 794
= 12009 12010
* 519 8
+ 1378 1380
= 12012 12013
all 12014
spec 74 364 1063
spec 12015 1 12016
spec 12011 112 12017
subst 11992 11993 11957 12008 12018
refl 11989
law 12020
subst 11991 11983 11957 12019 12021
+ 1 11986
= 11987 12023
= 11985 1
+ 59 2078
+ 69 843
= 12027 9408
refl 12026
law 12029
subst 12028 59 64 8618 12030
spec 6601 1 6602
spec 72 112 12032
subst 12025 12026 11956 12031 12033
refl 11984
law 12035
subst 12024 11982 11956 12034 12036
subst 11988 11989 11958 12022 12037
* 11953 1
+ 70 794
= 12039 12040
* 135 1
+ 238 59
= 12042 12043
all 12044
spec 80 5 1063
spec 12045 364 12046
spec 12041 3336 12047
subst 11955 11984 11958 12038 12048
subst 11955 11958 11946 11981 12049
* 11951 113
* 11953 3207
= 12052 12039
refl 12051
law 12054
subst 12053 113 3336 11516 12055
* 1 3207
= 11948 12057
spec 3624 5 3625
refl 11947
law 12060
subst 12058 475 11951 12059 12061
subst 11950 12051 11952 12056 12062
subst 11950 11952 11946 12050 12063
subst 11949 11947 11946 12064 12061
+ 2573 2078
+ 64 12066
+ 2502 12067
+ 2575 843
+ 1000 12069
+ 2512 12070
= 12071 1
+ 2502 12066
+ 64 12073
+ 2512 12069
+ 1000 12075
= 12076 7224
= 12075 1
+ 2502 2078
+ 2573 12079
+ 2512 843
+ 2575 12081
= 12082 2658
+ 2512 1
+ 1 2512
= 12084 12085
spec 15 2502 1063
spec 12086 2078 12087
refl 12080
law 12089
subst 12083 12079 11944 12088 12090
+ 2512 2658
+ 2575 12084
= 12092 12093
* 364 519
+ 12095 8
+ 12095 1
+ 5 12097
= 12096 12098
all 12099
spec 34 2502 1063
spec 12100 2573 12101
spec 12094 2078 12102
subst 12078 12080 11945 12091 12103
refl 12074
law 12105
subst 12077 12073 11945 12104 12106
+ 2512 7224
+ 1000 12084
= 12108 12109
spec 12100 64 12101
spec 12110 12066 12111
subst 12072 12074 11946 12107 12112
* 475 1
+ 2078 12114
+ 2502 12115
+ 2512 11934
= 12117 12084
= 11934 1
+ 64 2573
+ 2078 12120
+ 1000 2575
+ 843 12122
= 12123 1
+ 2078 2573
+ 64 12125
+ 843 2575
+ 1000 12127
= 12128 7224
spec 9409 2573 9410
refl 12126
law 12131
subst 12129 12125 12066 12130 12132
+ 843 7224
= 12134 11977
spec 9587 64 9588
spec 12135 2573 12136
subst 12124 12126 12067 12133 12137
= 11934 8558
= 11933 1
* 11951 1
* 11953 5
= 12142 1
+ 59 730
+ 69 792
= 12145 1
+ 64 730
+ 1000 792
= 12148 7224
refl 12147
law 12150
subst 12149 730 2573 2586 12151
= 12145 3307
refl 12144
law 12154
subst 12153 59 64 8618 12155
subst 12146 12147 12120 12152 12156
spec 12041 1 12047
subst 12143 12144 12120 12157 12158
= 11933 64
refl 12114
law 12161
subst 12160 475 11951 12059 12162
subst 12140 12141 12120 12159 12163
refl 12115
law 12165
subst 12139 12114 12120 12164 12166
subst 12119 12121 12067 12138 12167
refl 12116
law 12169
subst 12118 12115 12067 12168 12170
+ 1 11934
= 11935 12172
+ 859 12115
refl 12174
law 12175
subst 12173 859 2502 11999 12176
subst 11943 12116 12068 12171 12177
subst 11943 12068 11946 12113 12178
subst 11943 11946 11947 12065 12179
subst 11937 113 17 11942 12180
subst 11927 475 127 11932 12181
mp 11923 11924 12182
intro 12183
mp 11920 1063 12184
intro 12185
gen 12186
mp 116 1063 12187
intro 12188
dne 12189
mp 11915 1063 12190
intro 12191
gen 12192
mp 131 1063 12193
intro 12194
dne 12195
intro 12196
intro 12197
gen 12198
gen 12199
gen 12200
gen 12201
mp 158 11910 12202
intro 12203
+ 812 1
= 12205 133
imp 12206 89
all 12207
imp 12208 89
+ 3003 1
= 12210 812
imp 12211 89
all 12212
imp 12213 89
+ 812 8
= 12215 133
spec 12212 8 1063
+ 3003 18
= 12218 3336
+ 3053 1
= 12218 12220
= 12218 1
+ 5 3144
+ 1 12223
+ 475 113
+ 3053 3207
= 1 12226
= 12226 1
+ 11951 3336
+ 11953 11875
= 12230 1
+ 1 3144
+ 5 12232
spec 32 3144 6851
+ 364 3336
+ 5 12235
+ 512 11875
+ 17 12237
= 12238 25
= 12237 1
+ 1 812
+ 5 3003
= 12242 8
spec 3624 112 3625
refl 12241
law 12245
subst 12243 812 3144 12244 12246
+ 519 8
+ 5 3753
= 12248 12249
all 12250
spec 34 364 1063
spec 12251 1 12252
spec 3509 112 12253
subst 12240 12241 12232 12247 12254
refl 12236
law 12256
subst 12239 12235 12232 12255 12257
+ 11953 1
+ 17 1901
= 12259 12260
spec 6498 364 6499
spec 12261 3336 12262
subst 12231 12236 12233 12258 12263
subst 12231 12233 12224 12234 12264
+ 11951 113
+ 11953 3207
= 12267 12259
refl 12266
law 12269
subst 12268 113 3336 11516 12270
+ 1 3207
= 12226 12272
refl 12225
law 12274
subst 12273 475 11951 12059 12275
subst 12228 12266 12229 12271 12276
subst 12228 12229 12224 12265 12277
subst 12227 12225 12224 12278 12275
+ 3144 13
+ 3154 911
= 12281 1
+ 1 11951
+ 112 12283
+ 5 11953
+ 127 12285
= 12286 1
+ 112 11951
+ 1 12288
+ 127 11953
+ 5 12290
= 12291 8
+ 127 25
= 12293 11862
spec 6985 5 6986
spec 12294 364 12295
refl 12289
law 12297
subst 12292 12288 12223 12296 12298
spec 3192 11951 6993
subst 12287 12289 12224 12299 12300
+ 364 13
+ 112 12302
+ 512 911
+ 127 12304
= 12305 128
= 12304 1
+ 1 475
+ 5 3053
= 12309 8
refl 12308
law 12311
subst 12310 475 11951 12059 12312
spec 3509 5 12253
subst 12307 12308 12283 12313 12314
refl 12303
law 12316
subst 12306 12302 12283 12315 12317
+ 3154 1
+ 127 1901
= 12319 12320
+ 475 1
= 12322 6982
all 12323
spec 23 112 1063
spec 12324 364 12325
spec 12321 13 12326
subst 12282 12303 12284 12318 12327
subst 12282 12284 12224 12301 12328
+ 3144 8
+ 3154 18
= 12331 12319
refl 12330
law 12333
subst 12332 8 13 6793 12334
+ 1 18
= 12218 12336
refl 12215
law 12338
subst 12337 812 3144 12244 12339
subst 12222 12330 12280 12335 12340
subst 12222 12280 12224 12329 12341
subst 12222 12224 12225 12279 12342
subst 12221 113 17 11942 12343
subst 12219 475 127 11932 12344
mp 12216 12217 12345
intro 12346
mp 12214 1063 12347
intro 12348
gen 12349
mp 116 1063 12350
intro 12351
dne 12352
mp 12209 1063 12353
intro 12354
gen 12355
mp 131 1063 12356
intro 12357
dne 12358
intro 12359
intro 12360
gen 12361
gen 12362
gen 12363
gen 12364
mp 145 12204 12365
intro 12366
= 3190 17
spec 11273 8 1063
+ 364 18
= 12370 1
= 12370 13
= 1 3055
subst 12373 3207 112 1063 4067
refl 112
law 12375
subst 8357 112 3207 12374 12376
+ 1 11875
+ 3055 5
= 1 12379
= 12379 1
+ 3105 5
= 12382 1
+ 5 2673
spec 32 127 6851
+ 17 475
= 12386 25
spec 2746 1 2747
refl 3191
law 12389
subst 12387 128 2673 12388 12390
+ 3105 1
+ 17 1875
= 12392 12393
spec 6498 127 6499
spec 12394 1 12395
subst 12383 3191 12384 12391 12396
subst 12383 12384 12378 12385 12397
= 12379 13
spec 2746 5 2747
refl 3208
law 12401
subst 12399 3207 11875 12400 12402
subst 12381 11884 12378 12398 12403
subst 12380 3208 12378 12404 12402
+ 127 13
+ 364 911
= 12407 1
+ 5 3055
= 12409 8
refl 12272
law 12411
subst 12410 3207 11875 12400 12412
spec 3510 1 3511
spec 6984 5 12414
subst 12408 12272 12378 12413 12415
= 12370 1875
refl 3190
law 12418
subst 12417 8 13 6793 12419
subst 12371 12406 12378 12416 12420
subst 12371 12378 3208 12405 12421
subst 12372 3207 112 12377 12422
subst 12371 113 17 11942 12423
mp 12368 12369 12424
intro 12425
mp 11275 1063 12426
intro 12427
gen 12428
mp 116 1063 12429
intro 12430
dne 12431
mp 6062 1063 12432
intro 12433
gen 12434
mp 116 1063 12435
intro 12436
dne 12437
intro 12438
intro 12439
gen 12440
gen 12441
gen 12442
mp 126 12367 12443
intro 12444
= 9119 1
spec 106 0 1063
= 9121 1
subst 12448 5 1 1063 9125
mp 12446 12447 12449
intro 12450
intro 12451
gen 12452
gen 12453
mp 111 12445 12454
intro 12455
= 9146 193
spec 100 51 1063
= 1 6
subst 12459 193 216 9165 11675
subst 9150 216 193 12460 9148
mp 12457 12458 12461
intro 12462
gen 12463
mp 103 12456 12464
intro 12465
spec 95 1 1063
spec 3 1 1063
mp 3 12467 12468
intro 12469
gen 12470
mp 98 12466 12471
intro 12472
= 9151 1
spec 90 0 1063
mp 12474 12475 9155
intro 12476
gen 12477
mp 93 12473 12478
intro 12479
* 69 193
* 5 193
* 17 12482
= 12481 12483
imp 84 12484
all 12485
* 59 0
* 1 0
* 5 12488
= 12487 12489
ind 84
* 69 0
= 12492 1
= 3890 70
= 1 3898
mul0 1
law 12496
refl 12488
law 12498
subst 12495 12488 0 12497 12499
refl 3898
law 12501
subst 12494 0 12488 12500 12502
= 1 3890
mul0 5
law 12505
subst 12504 3898 0 12506 12502
subst 10676 3898 12489 12503 12507
mul0 59
law 12509
subst 12493 0 12489 12508 12510
mp 12490 12491 12511
* 348 6
= 12513 1
+ 82 69
* 348 5
+ 12516 348
= 12517 1
+ 83 69
+ 9835 348
= 12520 1
+ 59 5
* 17 12522
+ 69 17
* 112 12524
= 12525 238
* 17 6
= 1 12527
mulS 5 1
law 12529
refl 12482
law 12531
subst 12528 12482 12522 12530 12532
refl 12523
law 12534
subst 12526 12522 12482 12533 12535
= 1 12525
+ 69 1
* 112 12538
+ 9835 238
= 12539 12540
spec 2665 59 2666
spec 12541 5 12542
subst 12537 12523 12519 12543 12535
subst 12521 12523 12483 12536 12544
= 12517 8903
refl 12515
law 12547
subst 12546 82 83 1063 12548
subst 12518 12519 12483 12545 12549
mulS 69 1
law 12551
subst 12514 12515 12483 12550 12552
intro 12553
gen 12554
mp 12486 12512 12555
gen 12556
gen 12557
mp 87 12480 12558
intro 12559
* 762 5
= 12561 1
* 1 18
* 5 762
= 12564 1
+ 2558 64
+ 2078 1000
= 12567 1
+ 70 64
+ 148 1000
+ 148 1
= 12570 12571
spec 66 1 1063
spec 65 5 12573
refl 12569
law 12575
subst 12572 64 59 12574 12576
+ 1 1000
= 12567 12578
spec 65 17 12573
refl 12566
law 12581
subst 12579 2558 70 12580 12582
subst 12568 12569 77 12577 12583
* 5 113
+ 2078 59
= 12585 12586
spec 73 17 6638
spec 12587 5 12588
subst 12565 12566 77 12584 12589
* 762 1
* 1 762
= 12591 12592
spec 66 18 1063
spec 12593 1 12594
subst 12562 12563 77 12590 12595
gen 12596
gen 12597
gen 12598
mp 81 12560 12599
intro 12600
* 17 11699
* 17 193
+ 69 12603
= 12602 12604
imp 72 12605
all 12606
* 5 9151
+ 59 3898
= 12608 12609
ind 72
* 17 9119
= 12612 1
= 69 1
+ 59 0
+ 69 0
= 12616 12538
refl 12615
law 12618
subst 12617 0 3898 12507 12619
= 1 12616
add0 59
law 12622
subst 12621 12615 59 12623 12619
subst 12614 12615 12609 12620 12624
= 12612 70
refl 12608
law 12627
subst 12626 9151 1 9155 12628
subst 12613 59 12609 12625 12629
mp 12610 12611 12630
* 112 11713
= 12632 1
* 17 9
s 18
* 112 12635
= 12636 1
+ 68 17
* 112 18
+ 12639 112
= 12640 1
+ 71 17
+ 348 148
+ 12643 112
= 12644 1
+ 70 17
+ 69 12646
+ 148 112
+ 348 12648
+ 348 1
= 12649 12650
* 112 6
= 1 12652
mulS 17 1
law 12654
refl 12603
law 12656
subst 12653 12603 12646 12655 12657
refl 12647
law 12659
subst 12651 12646 12603 12658 12660
+ 12643 1
+ 348 12571
= 12662 12663
+ 2188 5
+ 12665 1
+ 2188 8
= 12666 12667
all 12668
spec 23 69 1063
spec 12669 70 12670
spec 12664 17 12671
subst 12645 12647 12604 12661 12672
= 12640 3336
refl 12638
law 12675
subst 12674 68 71 1063 12676
subst 12641 12642 12604 12673 12677
mulS 17 8
law 12679
subst 12637 12638 12604 12678 12680
= 12632 238
addS 5 1
law 12683
refl 12602
law 12685
subst 12682 11699 9 12684 12686
subst 12633 12634 12604 12681 12687
intro 12688
gen 12689
mp 12607 12631 12690
gen 12691
gen 12692
mp 75 12601 12693
intro 12694
= 12482 10702
imp 65 12696
all 12697
= 12488 48
ind 65
= 3898 1
* 0 5
= 1 12702
spec 49 1 1063
refl 48
law 12705
subst 12703 48 0 12704 12706
subst 12701 0 48 12707 12497
mp 12699 12700 12708
= 12527 1
= 12524 1
+ 64 5
* 6 17
= 1 12713
spec 62 1 1063
spec 61 5 12715
refl 10702
law 12717
subst 12714 10702 12712 12716 12718
= 12524 42
refl 12522
law 12721
subst 12720 59 64 1063 12722
subst 12711 12712 10702 12719 12723
subst 12710 12522 10702 12724 12530
intro 12725
gen 12726
mp 12698 12709 12727
gen 12728
mp 67 12695 12729
intro 12730
* 6 193
+ 12482 193
= 12732 12733
imp 61 12734
all 12735
+ 12488 0
= 10826 12737
ind 61
= 10830 1
+ 3898 0
= 1 12741
add0 12488
law 12743
refl 12737
law 12745
subst 12742 12737 12488 12744 12746
subst 10676 12488 12737 12747 12500
subst 12740 0 12737 12748 10834
mp 12738 12739 12749
* 168 6
= 12751 1
+ 9373 168
= 12753 1
+ 60 6
+ 69 5
+ 12756 168
= 12757 1
+ 60 5
s 12759
+ 12756 17
s 12761
= 12762 1
+ 12522 1
s 12764
+ 12524 5
s 12766
= 12767 1
+ 12522 193
+ 12524 6
= 12770 11701
refl 12769
law 12772
subst 12771 12522 12482 12533 12773
= 1 12770
addS 12522 1
law 12776
subst 12775 12769 12765 12777 12773
subst 12768 12769 12733 12774 12778
= 12762 193
+ 12756 1
+ 12538 5
= 12781 12782
+ 445 1
+ 12650 5
= 12784 12785
all 12786
spec 29 59 1063
spec 12787 1 12788
spec 12783 5 12789
refl 12760
law 12791
subst 12780 12759 12764 12790 12792
subst 12763 12765 12733 12779 12793
addS 60 5
law 12795
subst 12758 12760 12733 12794 12796
= 12753 11705
subst 12798 58 60 1063 10956
subst 12754 12755 12733 12797 12799
mulS 6 1
law 12801
subst 12752 10954 12733 12800 12802
intro 12803
gen 12804
mp 12736 12750 12805
gen 12806
mp 63 12731 12807
intro 12808
* 51 193
= 12810 193
imp 56 12811
all 12812
* 51 0
= 12814 0
ind 56
mul0 51
law 12817
mp 12815 12816 12818
* 51 6
= 12820 1
+ 55 51
+ 7035 51
= 12823 1
+ 55 0
s 12825
+ 7035 0
s 12827
= 12828 1
s 55
s 7035
= 12831 193
refl 12830
law 12833
subst 12832 55 1 1063 12834
= 12828 193
add0 55
law 12837
refl 12826
law 12839
subst 12836 12825 55 12838 12840
subst 12829 12830 193 12835 12841
addS 55 0
law 12843
subst 12824 12826 193 12842 12844
mulS 51 1
law 12846
subst 12821 12822 193 12845 12847
intro 12848
gen 12849
mp 12813 12819 12850
mp 57 12809 12851
intro 12852
= 6584 1
+ 12488 1
+ 3898 5
= 12856 1
= 12856 13
refl 12855
law 12859
subst 12858 12488 0 12497 12860
subst 12857 2 1 12468 12861
mulS 1 0
law 12863
subst 12854 12855 1 12862 12864
gen 12865
mp 54 12853 12866
intro 12867
* 0 193
= 12869 0
imp 49 12870
all 12871
* 0 0
= 12873 0
ind 49
mul0 0
law 12876
mp 12874 12875 12877
* 0 6
= 12879 1
+ 48 0
+ 12702 0
= 12882 1
add0 48
law 12884
subst 12883 48 0 1063 12885
mulS 0 1
law 12887
subst 12880 12881 0 12886 12888
intro 12889
gen 12890
mp 12872 12878 12891
mp 50 12868 12892
intro 12893
= 113 25
imp 12895 5349
= 128 8
= 127 5
imp 12897 12898
all 12899
spec 40 17 1063
spec 12900 5 12901
spec 12896 1 12902
= 135 1
= 1592 1
spec 14 5 9147
subst 12905 13 8 12906 1063
subst 12904 42 8 12907 3554
mp 36 12903 12908
intro 12909
gen 12910
gen 12911
gen 12912
mp 47 12894 12913
intro 12914
+ 17 193
= 12916 11699
imp 12917 37
imp 38 12918
all 12919
= 9119 9151
imp 12921 104
ind 38
subst 12448 9151 1 9155 1063
subst 4890 9119 1 12924 11718
intro 12925
mp 12922 12923 12926
= 11756 9
inj 25 8
law 12929
+ 112 6
= 12931 1
subst 12932 11699 9 12684 1063
= 1 12931
addS 17 1
law 12935
refl 12916
law 12937
subst 12934 12916 11756 12936 12938
subst 11759 12916 9 12933 12939
mp 12928 12930 12940
mp 36 1063 12941
intro 12942
intro 12943
gen 12944
mp 12920 12927 12945
gen 12946
gen 12947
mp 41 12915 12948
intro 12949
+ 112 18
= 12951 1
+ 762 5
= 12953 1
+ 911 1
+ 778 1
= 12956 7251
spec 6498 17 6499
spec 12957 1 12958
= 12953 13
spec 3552 5 3553
refl 19
law 12962
subst 12960 18 911 12961 12963
subst 12954 12955 31 12959 12964
= 1 12953
+ 762 1
= 12967 7250
spec 3210 5 3211
spec 12968 1 12969
subst 12966 19 20 12970 12963
subst 12952 19 31 12965 12971
gen 12972
gen 12973
gen 12974
mp 35 12950 12975
intro 12976
+ 17 13
+ 135 17
= 1 12979
spec 3210 1 3211
spec 6497 5 12981
refl 26
law 12983
subst 12980 26 12978 12982 12984
= 12951 113
refl 20
law 12987
subst 12986 8 13 6793 12988
subst 12952 12978 26 12985 12989
subst 12954 20 26 12990 12970
gen 12991
gen 12992
gen 12993
mp 30 12977 12994
intro 12995
+ 18 193
+ 17 11699
= 12997 12998
imp 21 12999
all 13000
+ 8 0
+ 5 9151
= 13002 13003
ind 21
+ 18 0
= 13006 1
= 18 25
= 1 9119
refl 9151
law 13010
subst 13009 9151 1 9155 13011
refl 8
law 13013
subst 13008 1 9151 13012 13014
add0 8
law 13016
subst 13007 8 13003 13015 13017
mp 13004 13005 13018
+ 762 6
= 13020 1
s 19
s 12953
= 13023 1
s 20
s 12951
= 13026 1
+ 17 9
+ 112 12635
= 13029 113
= 1 11713
subst 13031 11699 9 12684 11729
refl 13028
law 13033
subst 13030 9 11699 13032 13034
= 1 13029
addS 17 8
law 13037
subst 13036 13028 13025 13038 13034
subst 13027 13028 12998 13035 13039
= 13023 193
refl 13022
law 13042
subst 13041 19 20 1063 13043
subst 13024 13025 12998 13040 13044
addS 18 1
law 13046
subst 13021 13022 12998 13045 13047
intro 13048
gen 13049
mp 13001 13019 13050
gen 13051
gen 13052
mp 24 12996 13053
intro 13054
= 11699 9089
imp 14 13056
all 13057
= 9151 2
ind 14
+ 0 5
= 1 13061
refl 2
law 13063
subst 13062 2 1 12468 13064
subst 12446 1 2 13065 9155
mp 13059 13060 13066
= 12635 1
s 13
= 1 9092
spec 11 1 1063
spec 10 5 13071
subst 13070 9089 13069 13072 9167
= 12635 193
refl 9
law 13075
subst 13074 8 13 1063 13076
subst 13068 13069 9089 13073 13077
subst 11714 9 9089 13078 12684
intro 13079
gen 13080
mp 13058 13067 13081
gen 13082
mp 16 13055 13083
intro 13084
+ 6 193
s 11699
= 13086 13087
imp 10 13088
all 13089
+ 193 0
= 13091 9152
ind 10
+ 6 0
= 13094 1
subst 11650 1 9151 13012 11675
add0 193
law 13097
subst 13095 193 9152 13096 13098
mp 13092 13093 13099
+ 168 6
= 13101 1
s 7
s 9095
= 13104 1
s 9
s 12635
= 13107 193
refl 13106
law 13109
subst 13108 9 11699 13032 13110
= 13104 193
refl 13103
law 13113
subst 13112 7 9 1063 13114
subst 13105 13106 13087 13111 13115
addS 6 1
law 13117
subst 13102 13103 13087 13116 13118
intro 13119
gen 13120
mp 13090 13100 13121
gen 13122
mp 12 13085 13123
intro 13124
+ 0 193
= 13126 193
imp 3 13127
all 13128
= 1721 0
ind 3
mp 13130 13131 1723
+ 0 6
= 13133 1
s 2
s 13061
= 13136 193
refl 13135
law 13138
subst 13137 2 1 1063 13139
addS 0 1
law 13141
subst 13134 13135 193 13140 13142
intro 13143
gen 13144
mp 13129 13132 13145
mp 4 13125 13146"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 + n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + (n8 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n5 * n8)) = (0 + (n5 * n9))) → False)) → False) → False)) → False))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n5 * n8)) = (0 + (n5 * n9))) → False)) → False) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n5 * n8)) = ((Nat.succ 0) + (n5 * n9))) → False)) → False) → False)) → False))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n5 * n8)) = ((Nat.succ 0) + (n5 * n9))) → False)) → False) → False)) → False)))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 + n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + (n8 + n7))))))))))) → (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n5 * n8)) = (0 + (n5 * n9))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, ((n6 + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n5 * n8)) = (0 + (n5 * n9)))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + (n8 * n7))))))))))) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n5 * n8)) = ((Nat.succ 0) + (n5 * n9))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, ((n6 + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n5 * n8)) = ((Nat.succ 0) + (n5 * n9)))))))))))))))))))) :=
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
