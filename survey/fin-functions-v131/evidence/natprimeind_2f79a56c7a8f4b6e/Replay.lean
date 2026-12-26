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
  peanis_table% "z
s 0
s 1
v n0
* 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
imp 10 7
+ 2 3
= 12 5
imp 13 7
all 14
imp 15 7
s 5
+ 17 3
s 2
= 18 19
imp 20 7
all 21
imp 22 7
* 5 3
v n2
= 24 25
imp 26 7
all 27
imp 28 7
imp 29 7
imp 23 30
imp 16 31
all 32
imp 11 33
all 34
= 12 2
imp 36 7
all 37
imp 38 7
= 18 2
imp 40 7
all 41
imp 42 7
imp 43 30
imp 16 44
all 45
imp 46 7
imp 10 47
imp 48 7
imp 49 7
imp 39 50
imp 51 7
imp 10 52
all 53
* 2 25
+ 55 1
= 18 56
imp 57 7
all 58
imp 59 7
v n3
= 24 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 60 66
imp 16 67
all 68
* 2 5
+ 70 1
* 71 3
= 72 25
imp 73 7
all 74
imp 75 7
imp 76 7
= 4 25
imp 78 7
all 79
imp 80 7
imp 81 7
s 56
s 83
= 18 84
imp 85 7
all 86
imp 87 7
imp 88 66
imp 16 89
all 90
imp 82 91
imp 77 92
imp 69 93
all 94
all 95
= 12 25
imp 97 7
all 98
imp 99 7
s 25
+ 101 3
* 5 5
= 102 103
imp 104 7
all 105
imp 106 7
= 18 25
imp 108 7
all 109
imp 110 7
imp 111 66
imp 16 112
all 113
* 25 3
= 115 25
imp 116 7
all 117
imp 118 7
= 18 61
imp 120 7
all 121
imp 122 7
imp 123 66
imp 16 124
all 125
imp 126 7
imp 119 127
imp 128 7
imp 129 7
imp 100 130
imp 131 7
imp 114 132
imp 107 133
imp 16 134
imp 100 135
all 136
all 137
imp 114 7
imp 29 139
imp 140 7
imp 141 7
imp 16 142
imp 143 7
= 3 1
imp 145 7
= 3 5
imp 146 147
imp 29 148
all 149
imp 150 7
imp 16 151
imp 152 7
imp 144 153
all 154
all 155
imp 156 7
imp 138 157
imp 158 7
imp 159 7
imp 96 160
imp 161 7
imp 162 7
imp 54 163
imp 164 7
imp 165 7
imp 35 166
imp 167 7
+ 1 3
= 169 5
imp 170 7
all 171
imp 172 7
* 25 5
= 18 174
imp 175 7
all 176
imp 177 7
imp 173 178
imp 100 179
all 180
all 181
imp 182 7
imp 168 183
imp 184 7"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
* 0 0
+ 228 1
= 229 0
imp 230 89
all 231
imp 232 89
* 51 51
= 221 234
imp 235 89
all 236
imp 237 89
imp 238 89
imp 233 239
imp 240 89
= 7 17
imp 242 89
all 243
imp 244 89
imp 205 245
all 246
all 247
imp 191 89
imp 249 209
all 250
all 251
* 5 5
s 253
+ 254 1
* 6 6
= 255 256
imp 257 89
all 258
imp 259 89
all 260
+ 253 1
= 262 253
imp 263 89
all 264
imp 265 89
imp 260 89
imp 266 267
imp 268 89
all 269
= 262 17
imp 271 89
all 272
imp 273 89
= 174 256
imp 275 89
all 276
imp 277 89
imp 278 89
imp 274 279
imp 280 89
s 117
= 262 282
imp 283 89
all 284
imp 285 89
s 282
+ 287 1
= 288 256
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 281 298
all 299
all 300
imp 281 89
all 302
imp 303 89
all 304
= 70 5
imp 306 89
all 307
imp 308 89
= 5 51
imp 310 89
s 51
+ 312 1
= 313 5
imp 314 89
all 315
imp 316 89
= 59 17
imp 318 89
all 319
imp 320 89
= 1 51
imp 322 89
= 1 5
imp 323 324
imp 321 325
all 326
imp 327 89
imp 317 328
imp 329 89
imp 330 89
imp 192 331
imp 311 332
imp 309 333
all 334
all 335
= 313 17
imp 337 89
all 338
imp 339 89
imp 191 331
imp 340 341
imp 309 342
all 343
all 344
s 132
+ 346 1
= 347 117
imp 348 89
all 349
imp 350 89
= 221 17
imp 352 89
all 353
imp 354 89
s 151
+ 356 1
= 357 153
imp 358 89
all 359
imp 360 89
imp 113 361
imp 355 362
imp 351 363
all 364
all 365
all 366
all 367
= 7 253
imp 369 89
all 370
imp 371 89
imp 317 372
all 373
imp 281 245
imp 340 375
all 376
all 377
all 375
imp 317 379
all 380
imp 324 89
imp 382 89
imp 323 383
imp 384 89
imp 385 89
imp 321 386
imp 387 89
imp 388 89
all 389
imp 390 89
imp 331 391
imp 317 392
all 393
= 48 5
imp 395 89
all 396
imp 397 89
imp 398 196
all 399
= 5 0
imp 401 89
imp 197 402
imp 309 403
all 404
all 405
= 25 69
imp 407 89
all 408
imp 409 89
imp 225 410
all 411
all 412
imp 197 113
imp 309 414
all 415
all 416
imp 245 89
imp 317 418
imp 419 89
imp 420 89
imp 321 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 331 426
imp 317 427
all 428
* 17 17
+ 430 1
= 431 117
imp 432 89
all 433
imp 434 89
= 262 117
imp 436 89
all 437
imp 438 89
+ 282 1
= 440 256
imp 441 89
all 442
imp 443 89
imp 444 89
imp 439 445
imp 446 89
imp 447 113
imp 435 448
all 449
all 450
all 451
all 448
imp 321 89
imp 453 454
imp 317 455
all 456
imp 457 89
imp 317 458
imp 459 89
imp 330 460
imp 460 330
imp 462 89
imp 461 463
imp 464 89
all 465
= 59 117
imp 467 89
all 468
imp 469 89
imp 470 89
imp 209 471
imp 317 472
all 473
= 1 17
imp 323 475
imp 470 476
all 477
imp 478 89
imp 340 479
imp 480 89
imp 474 481
imp 278 482
imp 340 483
all 484
all 485
imp 178 113
all 487
all 488
* 117 1
= 490 17
imp 491 89
all 492
imp 493 89
= 490 5
imp 495 89
all 496
imp 497 89
imp 309 498
imp 494 499
all 500
all 501
all 502
imp 245 454
imp 317 504
all 505
imp 506 89
imp 317 507
imp 508 89
imp 330 509
imp 509 330
imp 511 89
imp 510 512
imp 513 89
all 514
= 174 253
imp 516 89
all 517
imp 518 89
imp 245 471
imp 317 520
all 521
imp 522 481
imp 519 523
imp 317 524
imp 340 525
all 526
all 527
= 7 69
imp 529 89
all 530
imp 531 89
imp 225 532
imp 340 533
all 534
all 535
* 312 1
= 537 5
imp 538 89
all 539
imp 540 89
imp 541 89
s 312
= 7 543
imp 544 89
all 545
imp 546 89
imp 547 454
imp 317 548
all 549
imp 542 550
all 551
= 313 312
imp 553 89
all 554
imp 555 89
= 7 312
imp 557 89
all 558
imp 559 89
imp 560 454
imp 317 561
all 562
imp 563 89
imp 541 564
imp 565 89
imp 566 89
imp 556 567
imp 568 89
imp 541 569
all 570
* 312 17
+ 572 51
= 7 573
imp 574 89
all 575
imp 576 89
imp 577 471
imp 317 578
all 579
* 312 5
+ 581 51
* 582 1
= 583 17
imp 584 89
all 585
imp 586 89
imp 587 89
= 537 17
imp 589 89
all 590
imp 591 89
imp 592 89
s 573
s 594
= 7 595
imp 596 89
all 597
imp 598 89
imp 599 471
imp 317 600
all 601
imp 593 602
imp 588 603
imp 580 604
all 605
all 606
= 70 17
imp 608 89
all 609
imp 610 89
= 7 117
imp 612 89
all 613
imp 614 89
imp 615 471
imp 317 616
all 617
imp 618 89
imp 611 619
imp 620 89
imp 621 89
imp 340 622
imp 623 89
imp 522 624
imp 519 625
imp 317 626
imp 340 627
all 628
all 629
imp 522 89
imp 321 631
imp 632 89
imp 633 89
imp 317 634
imp 635 89
imp 636 330
all 637
all 638
imp 639 89
imp 630 640
imp 641 89
imp 642 89
imp 607 643
imp 644 89
imp 645 89
imp 571 646
imp 647 89
imp 648 89
imp 552 649
imp 650 89
hyp
= 8 312
imp 653 89
all 654
imp 655 89
spec 219 1 652
spec 218 312 657
spec 488 1 652
spec 487 312 659
mp 547 660 652
mp 656 658 661
mp 317 662 652
refl 1
law 664
subst 324 1 312 663 665
subst 471 312 1 666 652
intro 667
intro 668
gen 669
intro 670
gen 671
mp 552 652 672
spec 97 312 652
mp 556 652 674
mp 541 652 652
spec 186 1 652
= 174 312
imp 678 89
all 679
imp 680 89
imp 317 191
imp 681 682
= 440 17
imp 684 89
all 685
imp 686 89
= 440 5
imp 688 89
all 689
imp 690 89
imp 113 691
imp 687 692
all 693
spec 130 198 652
spec 694 312 695
spec 683 1 696
mp 560 697 652
mp 317 698 652
mp 185 677 699
intro 700
dne 701
intro 702
intro 703
gen 704
mp 563 676 705
intro 706
mp 566 675 707
intro 708
intro 709
gen 710
mp 571 652 711
imp 577 89
= 1 582
imp 714 89
= 537 117
imp 716 89
all 717
imp 718 89
imp 309 541
imp 592 720
all 721
spec 502 312 652
spec 722 1 723
spec 721 17 724
* 312 6
= 726 1
spec 539 6 652
* 312 173
= 729 1
s 582
+ 594 1
= 732 5
imp 733 89
all 734
imp 735 89
= 8 594
imp 737 89
all 738
imp 739 89
spec 218 731 657
spec 487 731 659
mp 599 742 652
mp 740 741 743
= 582 1
imp 745 89
+ 573 1
= 747 5
imp 748 89
all 749
imp 750 89
* 312 117
+ 752 51
+ 753 1
= 754 5
imp 755 89
all 756
imp 757 89
= 573 1
imp 759 89
s 753
+ 761 1
= 762 5
imp 763 89
all 764
imp 765 89
imp 760 766
imp 758 767
spec 215 582 652
spec 768 1 769
spec 251 1 652
spec 250 582 771
mp 713 772 652
mp 751 770 773
= 1 573
refl 582
law 776
subst 775 582 1 652 777
mp 714 652 778
intro 779
mp 746 774 780
mp 736 744 781
subst 324 1 731 782 665
+ 5 5
+ 51 784
+ 51 785
= 1 594
= 594 1
+ 785 51
+ 17 17
+ 51 790
+ 791 51
= 792 1
+ 784 51
+ 51 794
+ 790 51
+ 51 796
= 797 221
= 796 1
+ 51 5
+ 5 800
+ 17 221
+ 51 25
= 802 803
+ 117 8
+ 5 118
= 805 806
all 807
spec 34 5 652
spec 808 51 809
spec 804 5 810
+ 5 51
+ 5 812
+ 17 51
+ 17 814
= 815 25
= 25 42
spec 15 5 652
spec 817 51 818
refl 813
law 820
subst 816 812 800 819 821
+ 790 1
+ 17 25
= 823 824
= 164 805
all 826
spec 23 5 652
spec 827 5 828
spec 825 51 829
subst 799 813 801 822 830
subst 799 801 785 811 831
refl 795
law 833
subst 798 794 785 832 834
+ 791 1
+ 51 823
= 836 837
+ 800 1
+ 51 8
= 839 840
all 841
spec 23 51 652
spec 842 784 843
spec 838 51 844
subst 793 795 786 835 845
s 785
= 1 792
+ 785 0
s 849
+ 791 0
s 851
= 852 198
add0 785
law 854
refl 850
law 856
subst 853 849 785 855 857
addS 785 0
law 859
subst 793 850 847 858 860
refl 789
law 862
subst 848 789 847 861 863
= 594 198
+ 1 51
= 573 866
= 572 1
+ 51 51
* 869 5
* 869 17
= 871 1
* 51 5
+ 873 873
* 51 17
+ 875 875
= 876 1
+ 5 873
+ 17 875
= 879 25
spec 56 5 652
refl 878
law 882
subst 880 873 5 881 883
+ 1 875
= 876 885
refl 874
law 887
subst 886 873 5 881 888
subst 877 878 784 884 889
* 869 1
+ 55 55
= 891 892
* 800 1
+ 55 59
= 894 895
all 896
spec 80 51 652
spec 897 51 898
spec 893 5 899
subst 872 874 784 890 900
* 1 17
= 572 902
= 1 869
= 869 1
+ 51 0
s 906
= 907 198
add0 51
law 909
refl 907
law 911
subst 908 906 51 910 912
addS 51 0
law 914
subst 905 907 312 913 915
refl 869
law 917
subst 904 869 312 916 918
refl 581
law 920
subst 903 312 869 919 921
subst 868 870 784 901 922
subst 867 581 784 923 777
subst 759 794 785 832 924
refl 731
law 926
subst 865 582 785 925 927
subst 788 847 789 864 928
subst 788 789 786 846 929
subst 787 731 786 930 927
* 869 800
+ 51 17
* 869 933
= 934 1
+ 800 800
+ 933 933
= 937 1
+ 51 801
+ 17 933
+ 51 940
= 941 221
refl 939
law 943
subst 942 801 785 811 944
+ 933 1
= 946 803
spec 842 5 843
spec 947 800 948
subst 938 939 786 945 949
* 51 800
+ 951 951
* 51 933
+ 953 953
= 954 1
+ 800 951
+ 933 953
= 957 946
= 953 1
+ 234 873
+ 234 875
= 961 1
+ 51 873
+ 51 875
= 964 221
refl 963
law 966
subst 965 873 5 881 967
= 961 885
spec 56 51 652
refl 960
law 971
subst 969 234 51 970 972
subst 962 963 800 968 973
* 51 221
+ 234 55
= 975 976
* 51 8
+ 873 55
= 978 979
all 980
spec 74 51 652
spec 981 51 982
spec 977 5 983
subst 959 960 800 974 984
refl 956
law 986
subst 958 951 800 985 987
+ 1 953
= 954 989
refl 952
law 991
subst 990 951 800 985 992
subst 955 956 936 988 993
spec 893 800 899
subst 935 952 936 994 995
subst 935 936 786 950 996
* 869 6
* 869 173
= 999 891
= 173 1
= 1 814
= 814 1
+ 5 0
s 1004
+ 17 0
s 1006
= 1007 198
add0 5
law 1009
refl 1005
law 1011
subst 1008 1004 5 1010 1012
addS 5 0
law 1014
subst 1003 1005 6 1013 1015
refl 812
law 1017
subst 1002 812 6 1016 1018
subst 1001 812 800 819 1019
refl 998
law 1021
subst 1000 6 800 1020 1022
* 1 173
= 729 1024
refl 726
law 1026
subst 1025 312 869 919 1027
subst 730 998 932 1023 1028
subst 730 932 786 997 1029
subst 730 786 731 931 1030
subst 730 731 1 783 1031
mp 727 728 1032
intro 1033
mp 541 725 1034
mp 470 1035 652
mp 719 652 1036
intro 1037
mp 471 652 1038
intro 1039
= 59 132
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
subst 324 1 582 652 665
subst 1045 582 1 1046 652
mp 471 652 1047
intro 1048
mp 715 1040 1049
intro 1050
dne 1051
mp 471 652 1052
intro 1053
= 7 753
imp 1055 89
all 1056
imp 1057 89
imp 1058 1045
imp 317 1059
spec 1060 1 652
mp 317 1061 652
mp 577 1062 652
mp 471 652 1063
intro 1064
mp 713 1054 1065
intro 1066
dne 1067
intro 1068
intro 1069
gen 1070
intro 1071
intro 1072
intro 1073
gen 1074
gen 1075
mp 607 652 1076
mp 340 652 652
spec 92 5 652
mp 611 652 1079
= 313 117
imp 1081 89
all 1082
imp 1083 89
= 1 117
imp 323 1085
imp 1044 1086
all 1087
imp 1088 89
imp 1084 1089
imp 1090 89
spec 344 1 652
spec 343 17 1092
mp 470 1093 652
mp 317 1094 652
mp 615 1095 652
imp 615 1045
imp 317 1097
all 1098
= 440 430
imp 1100 89
all 1101
imp 1102 89
= 313 132
imp 1104 89
all 1105
imp 1106 89
= 347 253
imp 1108 89
all 1109
imp 1110 89
v n5
= 59 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 245 1117
imp 317 1118
all 1119
= 1 132
imp 323 1121
imp 1116 1122
all 1123
imp 1124 89
imp 1107 1125
imp 1126 89
imp 1120 1127
imp 1111 1128
imp 317 1129
imp 1107 1130
spec 527 17 652
spec 1131 5 1132
mp 1084 1133 652
mp 340 1134 652
mp 1103 1135 652
mp 1099 1136 652
mp 1091 1096 1137
intro 1138
intro 1139
intro 1140
gen 1141
mp 618 1080 1142
intro 1143
mp 621 1078 1144
intro 1145
intro 1146
intro 1147
intro 1148
intro 1149
gen 1150
gen 1151
mp 630 652 1152
spec 514 1 652
mp 511 652 652
intro 1155
intro 1156
mp 513 1154 1157
intro 1158
dne 1159
mp 317 652 652
spec 1098 1 652
mp 317 1162 652
mp 245 1163 652
= 70 117
imp 1165 89
all 1166
imp 1167 89
imp 498 309
imp 1168 1169
spec 502 1 652
spec 501 5 1171
spec 1170 17 1172
mp 321 1173 652
mp 1168 1174 652
mp 470 1164 1175
intro 1176
intro 1177
intro 1178
gen 1179
mp 506 1161 1180
intro 1181
mp 509 1160 1182
intro 1183
mp 522 652 652
intro 1185
intro 1186
mp 632 652 1187
intro 1188
dne 1189
mp 522 1184 1190
intro 1191
mp 321 652 652
intro 1193
intro 1194
mp 632 652 1195
intro 1196
dne 1197
mp 321 1192 1198
intro 1199
mp 633 652 652
intro 1201
intro 1202
mp 635 652 1203
intro 1204
dne 1205
mp 633 1200 1206
intro 1207
intro 1161
intro 1209
mp 635 652 1210
intro 1211
dne 1212
mp 317 1208 1213
intro 1214
mp 636 1215 652
intro 1216
gen 1217
gen 1218
mp 639 1153 1219
intro 1220
mp 642 1077 1221
intro 1222
mp 645 712 1223
intro 1224
mp 648 673 1225
intro 1226
mp 651 652 1227
* 117 17
= 7 1229
imp 1230 89
all 1231
imp 1232 89
spec 56 1 652
s 875
+ 1235 1
= 1236 153
imp 1237 89
all 1238
imp 1239 89
imp 113 1240
imp 355 1241
imp 1084 1242
* 132 5
= 1236 1244
imp 1245 89
all 1246
imp 1247 89
imp 113 1248
imp 355 1249
imp 1107 1250
all 1251
all 1243
all 1253
spec 367 51 652
spec 1254 5 1255
spec 1252 1 1256
spec 1243 1 1257
mp 340 1258 652
mp 225 1259 652
spec 97 1 652
mp 97 1260 1261
subst 1233 55 1 1234 1262
intro 1263
intro 1264
gen 1265
gen 1266
mp 536 1228 1267
intro 1268
intro 1269
spec 226 1 652
= 221 312
imp 1272 89
all 1273
imp 1274 89
imp 317 225
imp 1275 1276
imp 113 225
imp 355 1278
all 1279
spec 130 51 652
spec 1280 312 1281
spec 1277 1 1282
spec 107 51 652
mp 1275 1283 1284
mp 317 1285 652
mp 225 1271 1286
imp 209 1045
imp 317 1288
all 1289
= 347 256
imp 1291 89
all 1292
imp 1293 89
imp 209 1117
imp 317 1295
all 1296
imp 1297 1127
imp 1294 1298
imp 1107 1299
spec 485 17 652
spec 1300 1 1301
mp 1084 1302 652
subst 1111 5 198 652 652
mp 444 1303 1304
= 7 132
imp 1306 89
all 1307
imp 1308 89
imp 1309 1117
imp 317 1310
spec 1311 1 652
mp 317 1312 652
refl 17
law 1314
subst 1085 17 6 652 1315
spec 180 1 652
spec 179 5 1317
mp 209 1318 652
subst 191 6 17 1316 1319
mp 615 1313 1320
intro 1321
intro 1322
gen 1323
mp 1290 1305 1324
mp 1091 652 1325
intro 1326
gen 1327
mp 201 1287 1328
intro 1329
dne 1330
intro 1331
intro 1332
intro 1333
intro 1334
gen 1335
gen 1336
mp 528 1270 1337
intro 1338
mp 329 652 1210
intro 1340
dne 1341
mp 317 652 1342
spec 343 5 1092
mp 321 1344 652
mp 317 1345 652
mp 245 1346 652
mp 481 1347 652
intro 1348
intro 1349
intro 1350
gen 1351
mp 506 1343 1352
intro 1353
intro 1354
mp 510 652 1355
spec 428 1 652
mp 317 1357 652
mp 331 1358 652
spec 617 1 652
mp 317 1360 652
mp 245 1361 652
mp 321 1362 652
intro 1363
mp 245 652 652
intro 1365
intro 1366
mp 419 652 1367
intro 1368
dne 1369
mp 245 1364 1370
intro 1371
mp 419 652 1210
intro 1373
dne 1374
mp 317 1372 1375
intro 1376
mp 420 652 652
intro 1378
intro 1379
mp 422 652 1380
intro 1381
dne 1382
mp 420 1377 1383
intro 1384
mp 422 652 1195
intro 1386
dne 1387
mp 321 1385 1388
intro 1389
mp 423 1390 652
mp 89 652 1391
intro 1392
gen 1393
mp 425 1359 1394
intro 1395
dne 1396
intro 1397
dne 1398
intro 1399
mp 506 652 652
intro 1401
intro 1402
mp 508 652 1403
intro 1404
dne 1405
mp 506 1400 1406
intro 1407
mp 508 652 1210
intro 1409
dne 1410
mp 317 1408 1411
intro 1412
mp 509 1413 652
intro 1414
mp 511 1356 1415
intro 1416
gen 1417
mp 515 1339 1418
intro 1419
* 132 1
= 1421 17
imp 1422 89
all 1423
imp 1424 89
* 1112 1
= 1426 117
imp 1427 89
all 1428
imp 1429 89
* 132 59
= 1431 17
spec 1428 59 652
* 1112 69
= 1434 1
* 1244 1
* 1112 17
* 1437 5
= 1438 1
= 1438 64
refl 1436
law 1441
subst 1440 1244 117 652 1442
subst 1439 490 17 652 1443
= 1 1438
* 1437 1
* 1112 70
= 1446 1447
v n6
* 1449 5
* 1450 1
* 1449 59
= 1451 1452
all 1453
spec 86 132 652
spec 1454 5 1455
spec 1448 1 1456
subst 1445 1436 1431 1457 1442
subst 1435 1436 17 1444 1458
mp 1432 1433 1459
intro 1460
mp 1430 652 1461
intro 1462
gen 1463
mp 493 652 1464
intro 1465
dne 1466
mp 1425 652 1467
intro 1468
gen 1469
mp 493 652 1470
intro 1471
dne 1472
intro 1473
intro 1474
gen 1475
gen 1476
gen 1477
mp 503 1420 1478
intro 1479
+ 814 1
= 1481 812
imp 1482 89
all 1483
imp 1484 89
+ 132 5
+ 1486 1
= 1487 18
imp 1488 89
all 1489
imp 1490 89
= 133 17
imp 1492 89
all 1493
imp 1494 89
imp 1491 1495
all 1496
spec 171 5 652
spec 1497 1 1498
spec 169 51 1499
= 174 812
imp 1501 89
all 1502
imp 1503 89
= 1481 173
imp 1505 89
all 1506
imp 1507 89
+ 117 51
+ 1509 1
= 1510 282
imp 1511 89
all 1512
imp 1513 89
= 1510 5
imp 1515 89
all 1516
imp 1517 89
imp 691 1518
imp 1514 1519
+ 132 51
+ 1521 1
= 1522 17
imp 1523 89
all 1524
imp 1525 89
= 1522 5
imp 1527 89
all 1528
imp 1529 89
imp 113 1530
imp 1526 1531
all 1532
spec 130 812 652
spec 1533 6 1534
spec 1520 866 1535
= 812 6
imp 1003 1518
spec 115 812 652
spec 1538 6 1539
= 1 173
refl 6
law 1542
subst 1541 6 800 1020 1543
subst 1003 800 6 1544 819
mp 1537 1540 1545
mp 1508 1536 1546
= 7 812
imp 1548 89
all 1549
imp 1550 89
= 440 173
imp 1552 89
all 1553
imp 1554 89
imp 191 691
imp 1555 1556
= 347 17
imp 1558 89
all 1559
imp 1560 89
= 347 5
imp 1562 89
all 1563
imp 1564 89
imp 113 1565
imp 1561 1566
all 1567
spec 130 6 652
spec 1568 198 1569
spec 1557 866 1570
mp 178 1571 652
= 198 866
= 6 1
imp 1574 191
spec 115 198 652
spec 1575 866 1576
= 1 812
spec 15 1 652
spec 14 51 1579
refl 866
law 1581
subst 1578 866 221 1580 1582
= 812 1
+ 1 0
s 1585
= 1005 198
add0 1
law 1588
refl 1586
law 1590
subst 1587 1585 1 1589 1591
addS 1 0
law 1593
subst 1584 1586 198 1592 1594
subst 1578 866 198 1595 1582
subst 1574 866 221 1580 1596
subst 1574 221 866 1583 1597
mp 1573 1577 1598
mp 1551 1572 1599
mp 1504 1547 1600
mp 1485 1500 1601
intro 1602
gen 1603
gen 1604
mp 489 1480 1605
intro 1606
= 262 132
imp 1608 89
all 1609
imp 1610 89
imp 1294 89
imp 1611 1612
imp 1613 89
imp 1614 113
all 1615
imp 1616 471
imp 317 1617
all 1618
imp 1619 89
imp 340 1620
imp 1621 89
imp 481 1622
imp 1622 481
imp 1624 89
imp 1623 1625
spec 465 5 652
mp 1624 652 652
intro 1628
intro 1629
mp 1626 1627 1630
intro 1631
dne 1632
= 8 117
imp 1634 89
all 1635
imp 1636 89
imp 1637 1045
imp 317 1638
spec 1639 1 652
mp 317 1640 652
imp 691 89
imp 1642 1637
spec 251 5 652
spec 1643 1 1644
imp 1614 89
all 1646
spec 304 17 652
= 347 132
imp 1649 89
all 1650
imp 1651 89
spec 186 117 652
* 282 282
+ 1654 1
= 1655 132
imp 1656 89
all 1657
imp 1658 89
= 347 1654
imp 1660 89
all 1661
imp 1662 89
s 1112
+ 1664 1
* 346 346
= 1665 1666
imp 1667 89
all 1668
imp 1669 89
+ 1666 1
= 1671 5
imp 1672 89
all 1673
imp 1674 89
= 1665 5
imp 1676 89
all 1677
imp 1678 89
imp 1675 1679
imp 1670 1680
s 1449
+ 1682 1
= 1683 17
imp 1684 89
all 1685
imp 1686 89
= 1683 5
imp 1688 89
all 1689
imp 1690 89
imp 113 1691
imp 1687 1692
all 1693
* 173 173
spec 130 282 652
spec 1694 1695 1696
spec 1681 117 1697
mp 1663 1698 652
= 1655 253
imp 1700 89
all 1701
imp 1702 89
= 1671 430
imp 1704 89
all 1705
imp 1706 89
= 431 5
imp 1708 89
all 1709
imp 1710 89
imp 1711 1675
imp 1707 1712
* 1664 1664
+ 1714 1
= 1715 17
imp 1716 89
all 1717
imp 1718 89
= 1715 5
imp 1720 89
all 1721
imp 1722 89
imp 113 1723
imp 1719 1724
all 1725
* 1 1
spec 130 1695 652
spec 1726 1727 1728
spec 1713 117 1729
= 1671 69
imp 1731 89
all 1732
imp 1733 89
imp 1565 1734
imp 1561 1735
= 1665 117
imp 1737 89
all 1738
imp 1739 89
* 1664 17
+ 1741 1
= 1742 153
imp 1743 89
all 1744
imp 1745 89
imp 113 1746
imp 1740 1747
all 1748
= 1683 117
imp 1750 89
all 1751
imp 1752 89
* 1682 17
+ 1754 1
= 1755 153
imp 1756 89
all 1757
imp 1758 89
imp 113 1759
imp 1753 1760
all 1761
all 1762
spec 162 173 652
spec 1763 1 1764
spec 1749 173 1765
spec 1736 1 1766
imp 126 1565
imp 351 1768
= 1665 17
imp 1770 89
all 1771
imp 1772 89
imp 113 1679
imp 1773 1774
all 1775
spec 130 173 652
spec 1776 5 1777
spec 1769 1 1778
mp 687 1779 652
= 262 1112
imp 1781 89
all 1782
imp 1783 89
= 1665 256
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1784 1789
imp 1790 89
imp 1791 126
spec 1792 1 652
mp 1614 1793 652
mp 113 1780 1794
mp 691 1767 1795
mp 691 1796 1795
mp 1703 1730 1797
mp 1611 652 652
intro 1799
intro 1800
mp 1613 652 1801
intro 1802
dne 1803
mp 1611 1798 1804
mp 1659 1699 1805
mp 1652 1653 1806
mp 89 652 1807
intro 1808
gen 1809
mp 1647 1648 1810
intro 1811
dne 1812
intro 1813
mp 249 1645 1814
mp 209 1641 1815
mp 470 1816 652
intro 1817
intro 1818
intro 1819
gen 1820
mp 1619 1078 1821
intro 1822
mp 1622 1633 1823
intro 1824
intro 1825
intro 1826
gen 1827
gen 1828
mp 486 1607 1829
intro 1830
imp 447 89
all 1832
spec 304 5 652
= 174 117
imp 1835 89
all 1836
imp 1837 89
imp 691 331
imp 1084 1839
imp 498 1840
spec 344 5 652
spec 1841 17 1842
mp 1168 1843 652
mp 340 1844 652
spec 1557 17 1570
= 440 6
imp 1847 89
all 1848
imp 1849 89
imp 126 1850
spec 180 5 652
spec 1851 1 1852
imp 1614 126
spec 1854 1 652
mp 447 1855 652
mp 113 1853 1856
mp 178 1846 1857
imp 1614 1309
spec 380 17 652
mp 1084 652 652
intro 1861
intro 1862
mp 1090 652 1863
intro 1864
dne 1865
mp 1084 1860 1866
spec 1859 1 1867
mp 447 1868 652
mp 615 1858 1869
mp 1838 1845 1870
mp 1091 1871 652
mp 89 652 1872
intro 1873
gen 1874
mp 1833 1834 1875
intro 1876
dne 1877
intro 1878
intro 1879
intro 1880
gen 1881
mp 457 1343 1882
intro 1883
intro 1884
mp 461 652 1885
imp 1791 113
all 1887
imp 1888 1045
imp 317 1889
spec 1890 1 652
= 51 1
imp 1892 89
imp 1893 317
imp 225 1894
spec 215 51 652
spec 1895 1 1896
= 0 1
imp 1898 89
imp 1899 225
imp 102 1900
spec 215 0 652
spec 1901 1 1902
spec 102 1 652
mp 102 1903 1904
= 17 0
imp 1906 89
spec 405 1 652
spec 404 17 1908
= 64 17
spec 468 5 652
* 5 17
= 1912 1
= 1 69
= 70 902
spec 66 5 652
spec 1915 1 1916
refl 59
law 1918
subst 1914 59 64 1917 1919
subst 1913 59 17 652 1920
mp 1910 1911 1921
intro 1922
mp 470 1909 1923
= 0 17
= 221 117
imp 1926 89
all 1927
imp 1928 89
imp 225 1899
spec 194 0 652
spec 1930 17 1931
spec 1277 17 1282
mp 1275 1933 1284
mp 1084 1934 652
mp 1929 1932 1935
subst 1085 17 0 652 1315
mp 1925 1936 1937
intro 1938
mp 1907 1924 1939
refl 0
law 1941
subst 196 0 1 652 1942
mp 196 1940 1943
intro 1944
mp 1899 1905 1945
mp 225 1897 1946
= 5 17
= 17 1
imp 1949 89
imp 691 1950
spec 194 5 652
spec 1951 17 1952
mp 1838 1953 652
subst 324 1 51 652 665
spec 53 5 652
subst 608 51 1 1955 1956
subst 1914 59 5 1957 1919
subst 1949 59 17 652 1958
mp 1948 1954 1959
intro 1960
refl 51
law 1962
subst 322 51 1 652 1963
mp 322 1961 1964
intro 1965
mp 1893 1947 1966
mp 317 1891 1967
= 431 132
imp 1969 89
all 1970
imp 1971 89
* 117 117
+ 1973 1
= 1974 1112
imp 1975 89
all 1976
imp 1977 89
imp 1978 1792
= 431 1449
imp 1980 89
all 1981
imp 1982 89
= 262 1449
imp 1984 89
all 1985
imp 1986 89
= 1683 256
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1987 1992
imp 1993 89
imp 1994 113
imp 1983 1995
all 1996
spec 451 117 652
spec 1997 5 1998
spec 1979 1 1999
+ 1229 1
= 2001 132
imp 2002 89
all 2003
imp 2004 89
= 431 1229
imp 2006 89
all 2007
imp 2008 89
* 132 117
= 1974 2010
imp 2011 89
all 2012
imp 2013 89
+ 2010 1
= 2015 5
imp 2016 89
all 2017
imp 2018 89
= 1974 5
imp 2020 89
all 2021
imp 2022 89
imp 2019 2023
imp 2014 2024
* 132 132
+ 2026 1
= 2027 17
imp 2028 89
all 2029
imp 2030 89
= 2027 5
imp 2032 89
all 2033
imp 2034 89
imp 113 2035
imp 2031 2036
all 2037
spec 130 253 652
spec 2038 69 2039
spec 2025 117 2040
= 25 17
imp 2042 89
all 2043
imp 2044 89
= 25 117
imp 2046 89
all 2047
imp 2048 89
= 118 132
imp 2050 89
all 2051
imp 2052 89
= 1974 1244
imp 2054 89
all 2055
imp 2056 89
imp 126 2057
imp 2053 2058
= 133 1112
imp 2060 89
all 2061
imp 2062 89
* 1112 5
= 152 2064
imp 2065 89
all 2066
imp 2067 89
imp 113 2068
imp 2063 2069
all 2070
+ 1112 1
= 2072 117
imp 2073 89
all 2074
imp 2075 89
+ 1437 1
= 2077 153
imp 2078 89
all 2079
imp 2080 89
imp 113 2081
imp 2076 2082
all 2083
all 2084
spec 162 5 652
spec 2085 17 2086
spec 2071 5 2087
spec 2059 5 2088
imp 122 89
= 133 5
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
= 8 132
imp 2096 89
all 2097
imp 2098 89
imp 2095 2099
spec 211 17 652
spec 2100 5 2101
mp 2090 2102 652
mp 2049 2089 2103
spec 97 5 652
mp 2045 2104 2105
mp 2009 2041 2106
= 69 117
= 1229 1
imp 2109 2019
spec 115 69 652
spec 2110 117 2111
mp 2108 2112 652
mp 2005 2107 2113
mp 1972 2000 2114
mp 1614 2115 652
intro 2116
gen 2117
mp 1616 1968 2118
mp 470 2119 1923
mp 89 652 2120
intro 2121
all 1854
spec 1890 5 652
mp 340 2124 652
= 1974 132
imp 2126 89
all 2127
imp 2128 89
= 2027 1112
imp 2130 89
all 2131
imp 2132 89
imp 1791 2094
imp 2133 2134
spec 1997 17 1998
spec 2135 1 2136
= 1974 1229
imp 2138 89
all 2139
imp 2140 89
= 2027 2010
imp 2142 89
all 2143
imp 2144 89
imp 2019 2035
imp 2145 2146
* 1112 1112
+ 2148 1
= 2149 17
imp 2150 89
all 2151
imp 2152 89
= 2149 5
imp 2154 89
all 2155
imp 2156 89
imp 113 2157
imp 2153 2158
all 2159
spec 130 430 652
spec 2160 69 2161
spec 2147 117 2162
= 118 117
imp 2164 89
all 2165
imp 2166 89
= 133 132
imp 2168 89
all 2169
imp 2170 89
= 2027 1244
imp 2172 89
all 2173
imp 2174 89
imp 2094 2175
imp 2171 2176
= 2072 1112
imp 2178 89
all 2179
imp 2180 89
= 2077 2064
imp 2182 89
all 2183
imp 2184 89
imp 113 2185
imp 2181 2186
all 2187
+ 1449 1
= 2189 117
imp 2190 89
all 2191
imp 2192 89
* 1449 17
+ 2194 1
= 2195 153
imp 2196 89
all 2197
imp 2198 89
imp 113 2199
imp 2193 2200
all 2201
all 2202
spec 162 17 652
spec 2203 17 2204
spec 2188 17 2205
spec 2177 5 2206
spec 97 17 652
mp 2167 2207 2208
mp 122 2209 652
mp 2141 2163 2210
mp 2005 2211 2113
mp 2129 2137 2212
mp 1614 2213 652
intro 2214
gen 2215
mp 2123 2125 2216
mp 1168 2217 652
mp 89 652 2218
intro 2219
mp 205 2122 2220
intro 2221
dne 2222
mp 89 652 2223
intro 2224
gen 2225
mp 320 652 2226
intro 2227
dne 2228
intro 2229
mp 245 2230 1370
intro 2231
mp 317 2232 1375
intro 2233
mp 420 2234 1383
intro 2235
mp 321 2236 1388
intro 2237
mp 423 2238 652
mp 89 652 2239
intro 2240
gen 2241
mp 425 1359 2242
intro 2243
dne 2244
intro 2245
dne 2246
intro 2247
mp 457 652 652
intro 2249
intro 2250
mp 459 652 2251
intro 2252
dne 2253
mp 457 2248 2254
intro 2255
mp 459 652 1210
intro 2257
dne 2258
mp 317 2256 2259
intro 2260
mp 460 2261 652
intro 2262
mp 462 1886 2263
intro 2264
gen 2265
mp 466 1831 2266
intro 2267
spec 250 5 771
= 440 117
imp 2270 89
all 2271
imp 2272 89
spec 186 17 652
+ 256 1
= 2275 117
imp 2276 89
all 2277
imp 2278 89
= 347 1695
imp 2280 89
all 2281
imp 2282 89
+ 1695 1
= 2284 5
imp 2285 89
all 2286
imp 2287 89
imp 2288 1565
imp 2283 2289
* 198 198
spec 1776 2291 1777
spec 2290 17 2292
mp 444 652 652
intro 2294
intro 2295
mp 446 652 2296
intro 2297
dne 2298
mp 444 2293 2299
= 2275 430
imp 2301 89
all 2302
imp 2303 89
= 2284 1973
imp 2305 89
all 2306
imp 2307 89
imp 2023 2288
imp 2308 2309
= 1655 17
imp 2311 89
all 2312
imp 2313 89
= 1655 5
imp 2315 89
all 2316
imp 2317 89
imp 113 2318
imp 2314 2319
all 2320
spec 130 2291 652
spec 2321 253 2322
spec 2310 17 2323
= 2284 153
imp 2325 89
all 2326
imp 2327 89
imp 191 2328
imp 1838 2329
= 440 132
imp 2331 89
all 2332
imp 2333 89
* 282 17
+ 2335 1
= 2336 1244
imp 2337 89
all 2338
imp 2339 89
imp 113 2340
imp 2334 2341
all 2342
* 346 17
+ 2344 1
= 2345 153
imp 2346 89
all 2347
imp 2348 89
imp 113 2349
imp 351 2350
all 2351
all 2352
spec 162 198 652
spec 2353 5 2354
spec 2343 198 2355
spec 2330 5 2356
mp 245 2357 652
mp 245 2358 652
mp 2304 2324 2359
mp 435 2360 652
mp 2279 2300 2361
mp 2273 2274 2362
intro 2363
mp 418 2269 2364
intro 2365
intro 2366
gen 2367
gen 2368
gen 2369
mp 452 2268 2370
intro 2371
spec 393 1 652
mp 317 2373 652
mp 331 2374 652
imp 615 89
imp 317 2376
imp 2377 89
imp 2378 89
imp 470 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
spec 2382 1 652
spec 404 5 1908
mp 321 2386 652
= 0 5
spec 1930 5 1931
spec 1277 5 1282
mp 1275 2390 1284
mp 340 2391 652
mp 355 2389 2392
refl 5
law 2394
subst 475 5 0 652 2395
mp 2388 2393 2396
intro 2397
mp 402 2387 2398
mp 196 2399 1943
intro 2400
mp 1899 1905 2401
mp 225 1897 2402
mp 322 652 1964
intro 2404
mp 1893 2403 2405
mp 317 652 2406
spec 215 1 652
spec 214 5 2408
spec 416 1 652
spec 415 5 2410
mp 321 2411 652
mp 402 2412 2398
mp 209 2409 2413
mp 382 2414 652
mp 245 2407 2415
intro 2416
mp 420 1193 2417
intro 2418
mp 423 2385 2419
intro 2420
intro 2421
mp 382 652 652
intro 2423
intro 2424
mp 384 652 2425
intro 2426
dne 2427
mp 382 2422 2428
intro 2429
mp 323 652 652
intro 2431
intro 2432
mp 384 652 2433
intro 2434
dne 2435
mp 323 2430 2436
intro 2437
mp 385 652 652
intro 2439
intro 2440
mp 387 652 2441
intro 2442
dne 2443
mp 385 2438 2444
intro 2445
mp 387 652 1195
intro 2447
dne 2448
mp 321 2446 2449
intro 2450
mp 388 2451 652
mp 2384 652 2452
intro 2453
gen 2454
mp 390 2375 2455
intro 2456
dne 2457
intro 2458
intro 2459
gen 2460
mp 429 2372 2461
intro 2462
+ 153 1
= 2464 17
imp 2465 89
all 2466
imp 2467 89
= 118 153
imp 2469 89
all 2470
imp 2471 89
= 133 151
imp 2473 89
all 2474
imp 2475 89
= 152 5
imp 2477 89
all 2478
imp 2479 89
imp 2480 2094
imp 2476 2481
= 2072 17
imp 2483 89
all 2484
imp 2485 89
= 2072 5
imp 2487 89
all 2488
imp 2489 89
imp 113 2490
imp 2486 2491
all 2492
spec 130 17 652
spec 2493 70 2494
spec 2482 5 2495
= 133 1244
imp 2497 89
all 2498
imp 2499 89
imp 225 2500
spec 412 17 652
spec 2501 1 2502
mp 196 652 1943
intro 2504
mp 1899 1905 2505
mp 225 2503 2506
mp 2472 2496 2507
= 153 1
imp 2509 2480
spec 115 70 652
spec 2510 5 2511
mp 306 2512 652
mp 2468 2508 2513
intro 2514
* 17 0
mul0 17
law 2517
= 153 490
refl 70
law 2520
subst 2519 1 0 652 2521
subst 2509 2516 0 2518 2522
= 1 153
subst 2524 70 5 652 2521
subst 1949 70 0 2523 2525
mp 401 652 2526
intro 2527
mp 197 2515 2528
mp 122 652 2529
intro 2530
gen 2531
mp 308 652 2532
intro 2533
dne 2534
intro 2535
intro 2536
gen 2537
gen 2538
mp 417 2463 2539
intro 2540
* 17 51
+ 2542 1
= 2543 69
imp 2544 89
all 2545
imp 2546 89
= 25 2542
imp 2548 89
all 2549
imp 2550 89
* 117 51
= 118 2552
imp 2553 89
all 2554
imp 2555 89
+ 2552 1
= 2557 5
imp 2558 89
all 2559
imp 2560 89
imp 2561 126
imp 2556 2562
imp 113 2094
imp 1495 2564
all 2565
* 5 51
spec 130 5 652
spec 2566 2567 2568
spec 2563 59 2569
= 5 2567
imp 1949 126
spec 115 5 652
spec 2572 2567 2573
= 1 2542
refl 2567
law 2576
subst 2575 2567 5 1956 2577
mp 2571 2574 2578
mp 2551 2570 2579
= 2557 153
imp 2581 89
all 2582
imp 2583 89
imp 225 2584
imp 2167 2585
= 152 1244
imp 2587 89
all 2588
imp 2589 89
imp 113 2590
imp 2171 2591
all 2592
spec 2085 5 2086
spec 2593 51 2594
spec 2586 1 2595
mp 2045 2596 2105
mp 225 2597 652
mp 2547 2580 2598
intro 2599
gen 2600
gen 2601
mp 413 2541 2602
intro 2603
spec 399 1 652
subst 321 5 0 652 652
mp 398 2605 2606
mp 196 652 2607
intro 2608
intro 2609
intro 2610
gen 2611
gen 2612
mp 406 2604 2613
intro 2614
spec 49 1 652
* 0 5
= 1 2617
refl 48
law 2619
subst 2618 48 5 652 2620
subst 1949 48 0 2616 2621
mp 401 652 2622
intro 2623
gen 2624
mp 397 652 2625
intro 2626
dne 2627
intro 2628
gen 2629
mp 400 2615 2630
intro 2631
imp 475 89
imp 2633 89
imp 323 2634
imp 2635 89
imp 2636 89
imp 470 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
spec 2640 1 652
mp 382 2431 652
intro 2644
mp 385 1193 2645
intro 2646
mp 388 2643 2647
intro 2648
mp 2642 652 2649
intro 2650
dne 2651
intro 2652
intro 2653
gen 2654
mp 327 1161 2655
intro 2656
mp 330 652 2657
intro 2658
dne 2659
intro 2660
intro 2661
gen 2662
mp 394 2632 2663
intro 2664
imp 447 615
imp 1084 2666
spec 377 5 652
spec 2667 1 2668
mp 340 2669 652
mp 281 2670 652
intro 2671
gen 2672
intro 2673
gen 2674
mp 381 2665 2675
intro 2676
imp 126 89
imp 2678 615
spec 247 5 652
spec 2679 1 2680
= 174 17
imp 2682 89
all 2683
imp 2684 89
spec 186 5 652
= 431 17
imp 2687 89
all 2688
imp 2689 89
= 174 430
imp 2691 89
all 2692
imp 2693 89
= 440 1973
imp 2695 89
all 2696
imp 2697 89
imp 2023 691
imp 2698 2699
spec 1568 253 1569
spec 2700 5 2701
spec 373 5 652
mp 340 2703 652
mp 2694 2702 2704
= 431 253
imp 2706 89
all 2707
imp 2708 89
= 1974 430
imp 2710 89
all 2711
imp 2712 89
imp 1711 2023
imp 2713 2714
spec 2038 1727 2039
spec 2715 5 2716
= 1974 69
imp 2718 89
all 2719
imp 2720 89
imp 126 2721
imp 122 2722
spec 2085 1 2086
spec 160 5 2724
spec 2723 1 2725
mp 113 2726 652
mp 113 2727 652
mp 2709 2717 2728
mp 274 652 652
intro 2730
intro 2731
mp 280 652 2732
intro 2733
dne 2734
mp 274 2729 2735
mp 2690 2705 2736
mp 2685 2686 2737
intro 2738
mp 205 2681 2739
intro 2740
intro 2741
gen 2742
gen 2743
mp 378 2677 2744
intro 2745
s 873
+ 2747 1
= 2748 253
imp 2749 89
all 2750
imp 2751 89
= 7 2747
imp 2753 89
all 2754
imp 2755 89
= 174 1235
imp 2757 89
all 2758
imp 2759 89
= 1236 5
imp 2761 89
all 2762
imp 2763 89
imp 2764 191
imp 2760 2765
s 55
spec 694 2767 695
spec 2766 1727 2768
= 198 2767
spec 1575 2767 1576
= 1 2747
= 2747 1
= 2747 198
refl 2767
law 2775
subst 2774 55 1 1234 2776
subst 2773 198 866 1596 2777
subst 2773 866 221 1580 2778
subst 2772 2767 221 2779 2776
subst 1574 221 2767 2780 1597
mp 2770 2771 2781
mp 2756 2769 2782
= 1236 430
imp 2784 89
all 2785
imp 2786 89
imp 1711 2764
imp 2787 2788
* 51 117
s 2790
+ 2791 1
= 2792 17
imp 2793 89
all 2794
imp 2795 89
= 2792 5
imp 2797 89
all 2798
imp 2799 89
imp 113 2800
imp 2796 2801
all 2802
spec 130 2767 652
spec 2803 1727 2804
spec 2789 1727 2805
= 1236 69
imp 2807 89
all 2808
imp 2809 89
imp 113 2810
imp 355 2811
imp 340 2812
spec 1254 1 1255
spec 1253 1 2814
spec 2813 1 2815
mp 317 2816 652
mp 225 2817 1286
mp 97 2818 1261
mp 2752 2806 2819
= 1727 1727
= 253 1
imp 2822 1711
spec 115 1727 652
spec 2823 1727 2824
refl 1727
law 2826
mp 2821 2825 2827
mp 266 2820 2828
mp 2752 2783 2829
intro 2830
gen 2831
mp 374 2746 2832
intro 2833
= 357 2344
imp 2835 89
all 2836
imp 2837 89
* 1112 117
s 2839
+ 2840 1
* 1664 117
= 2841 2842
imp 2843 89
all 2844
imp 2845 89
+ 2842 1
= 2847 5
imp 2848 89
all 2849
imp 2850 89
= 2841 5
imp 2852 89
all 2853
imp 2854 89
imp 2851 2855
imp 2846 2856
* 1449 132
s 2858
+ 2859 1
= 2860 17
imp 2861 89
all 2862
imp 2863 89
= 2860 5
imp 2865 89
all 2866
imp 2867 89
imp 113 2868
imp 2864 2869
all 2870
* 282 5
s 153
spec 130 2873 652
spec 2871 2872 2874
spec 2857 70 2875
+ 151 51
+ 2877 1
= 2878 2344
imp 2879 89
all 2880
imp 2881 89
= 357 2877
imp 2883 89
all 2884
imp 2885 89
+ 2839 51
= 2841 2887
imp 2888 89
all 2889
imp 2890 89
+ 2887 1
= 2892 5
imp 2893 89
all 2894
imp 2895 89
imp 2896 2855
imp 2891 2897
+ 153 51
spec 2871 2899 2874
spec 2898 2872 2900
= 2873 2899
= 356 1
imp 2903 2855
spec 115 2873 652
spec 2904 2899 2905
* 5 117
+ 51 2907
= 1 2877
= 2877 1
+ 2907 51
* 17 132
+ 2912 1
+ 1 2912
= 2913 2914
spec 15 2907 652
spec 2915 51 2916
= 2877 866
* 1 132
= 1421 2919
spec 66 117 652
spec 2920 5 2921
refl 2899
law 2923
subst 2918 153 2907 2922 2924
subst 2910 2911 2908 2917 2925
subst 2909 2899 2908 2926 2924
s 2907
+ 2912 51
= 1 2929
= 2929 1
+ 2907 0
s 2932
+ 2912 0
s 2934
= 2935 198
add0 2907
law 2937
refl 2933
law 2939
subst 2936 2932 2907 2938 2940
addS 2907 0
law 2942
subst 2931 2933 2928 2941 2943
refl 2911
law 2945
subst 2930 2911 2928 2944 2946
= 356 198
refl 2873
law 2949
subst 2948 153 2907 2922 2950
subst 2903 2928 2911 2947 2951
subst 2903 2911 2908 2917 2952
subst 2903 2908 2899 2927 2953
mp 2902 2906 2954
mp 2886 2901 2955
+ 151 17
+ 2957 1
= 2958 2344
imp 2959 89
all 2960
imp 2961 89
= 2878 2957
imp 2963 89
all 2964
imp 2965 89
+ 2839 117
= 2892 2967
imp 2968 89
all 2969
imp 2970 89
+ 2967 1
= 2972 5
imp 2973 89
all 2974
imp 2975 89
imp 2976 2896
imp 2971 2977
+ 2858 51
+ 2979 1
= 2980 17
imp 2981 89
all 2982
imp 2983 89
= 2980 5
imp 2985 89
all 2986
imp 2987 89
imp 113 2988
imp 2984 2989
all 2990
+ 153 5
spec 130 2899 652
spec 2991 2992 2993
spec 2978 2872 2994
= 152 151
imp 2996 89
all 2997
imp 2998 89
+ 2839 1
= 3000 2839
imp 3001 89
all 3002
imp 3003 89
+ 2839 5
= 2892 3005
imp 3006 89
all 3007
imp 3008 89
imp 225 3009
imp 3004 3010
+ 2858 1
= 3012 2858
imp 3013 89
all 3014
imp 3015 89
+ 2858 17
+ 3017 1
+ 2858 5
= 3018 3019
imp 3020 89
all 3021
imp 3022 89
imp 113 3023
imp 3016 3024
all 3025
v n7
* 3027 1112
+ 3028 1
= 3029 117
imp 3030 89
all 3031
imp 3032 89
+ 3028 17
+ 3034 1
= 3035 140
imp 3036 89
all 3037
imp 3038 89
imp 113 3039
imp 3033 3040
all 3041
all 3042
spec 149 153 652
spec 3043 153 3044
spec 3026 51 3045
spec 3011 5 3046
spec 97 153 652
mp 2999 3047 3048
mp 355 3049 652
mp 2966 2995 3050
= 2992 2872
= 2957 1
imp 3053 2976
spec 115 2992 652
spec 3054 2872 3055
+ 5 2907
= 1 2344
= 2344 1
+ 51 117
* 3060 5
+ 51 132
* 3062 17
= 3063 1
+ 873 153
+ 875 151
= 3066 1
+ 5 153
+ 17 151
= 3069 25
refl 3068
law 3071
subst 3070 153 2907 2922 3072
+ 1 151
= 3066 3074
refl 3065
law 3076
subst 3075 873 5 881 3077
subst 3067 3068 3057 3073 3078
* 3062 1
+ 55 1421
= 3080 3081
spec 897 117 898
spec 3082 5 3083
subst 3064 3065 3057 3079 3084
= 2344 902
= 346 1
+ 1 132
= 133 3088
spec 15 117 652
spec 3089 51 3090
= 1 1521
= 1521 1
+ 117 0
s 3094
+ 132 0
s 3096
= 3097 198
add0 117
law 3099
refl 3095
law 3101
subst 3098 3094 117 3100 3102
addS 117 0
law 3104
subst 3093 3095 282 3103 3105
refl 1509
law 3107
subst 3092 1509 282 3106 3108
subst 3087 1509 3060 3091 3109
refl 2872
law 3111
subst 3086 282 3060 3110 3112
subst 3059 3061 3057 3085 3113
subst 3058 2872 3057 3114 3112
+ 2907 5
spec 2915 5 2916
= 2957 42
refl 2992
law 3119
subst 3118 153 2907 2922 3120
subst 3053 3116 3057 3117 3121
subst 3053 3057 2872 3115 3122
mp 3052 3056 3123
mp 2962 3051 3124
mp 2882 2956 3125
mp 2838 2876 3126
= 1665 132
imp 3128 89
all 3129
imp 3130 89
= 2847 1244
imp 3132 89
all 3133
imp 3134 89
imp 126 3135
imp 3131 3136
= 1683 1112
imp 3138 89
all 3139
imp 3140 89
= 1755 2064
imp 3142 89
all 3143
imp 3144 89
imp 113 3145
imp 3141 3146
all 3147
s 3027
+ 3149 1
= 3150 117
imp 3151 89
all 3152
imp 3153 89
* 3149 17
+ 3155 1
= 3156 153
imp 3157 89
all 3158
imp 3159 89
imp 113 3160
imp 3154 3161
all 3162
all 3163
spec 162 282 652
spec 3164 17 3165
spec 3148 5 3166
spec 3137 1 3167
mp 351 3168 652
mp 113 3169 652
mp 2349 3127 3170
intro 3171
intro 3172
intro 3173
gen 3174
gen 3175
gen 3176
gen 3177
mp 368 2834 3178
intro 3179
= 17 51
imp 3181 89
imp 1950 331
imp 3182 3183
imp 498 3184
spec 335 5 652
spec 3185 1 3186
mp 309 3187 652
= 51 5
imp 317 1893
spec 194 51 652
spec 3190 5 3191
mp 340 3192 652
subst 475 5 51 652 2395
mp 3189 3193 3194
intro 3195
mp 311 3188 3196
spec 1951 1 1952
mp 191 3198 652
mp 192 3197 3199
intro 3200
intro 3201
intro 3202
gen 3203
gen 3204
mp 345 3180 3205
intro 3206
mp 327 652 652
intro 3208
intro 3209
mp 329 652 3210
intro 3211
dne 3212
spec 326 5 3213
mp 309 3214 652
mp 311 3215 652
mp 109 652 3216
intro 3217
intro 3218
intro 3219
intro 3220
gen 3221
gen 3222
mp 336 3207 3223
intro 3224
= 262 173
imp 3226 89
all 3227
imp 3228 89
s 173
+ 3230 1
= 3231 256
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 304 3241
all 3242
= 262 0
imp 3244 89
all 3245
imp 3246 89
= 221 256
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3247 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
ind 304
spec 3255 0 652
mp 241 3259 652
intro 3260
mp 3257 3258 3261
= 262 346
imp 3263 89
all 3264
imp 3265 89
s 346
+ 3267 1
= 3268 256
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 447 3278
spec 300 5 652
spec 3279 1 3280
mp 281 3281 652
mp 298 652 3282
intro 3283
gen 3284
mp 303 652 3285
intro 3286
dne 3287
intro 3288
gen 3289
mp 3243 3262 3290
mp 305 3225 3291
intro 3292
= 2275 173
imp 3294 89
all 3295
imp 3296 89
s 6
* 3298 3298
= 3231 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3297 3304
imp 3305 89
spec 296 198 652
* 3230 3230
= 7 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 2288 3313
imp 3314 89
= 8 1695
imp 3316 89
all 3317
imp 3318 89
= 256 1
imp 3319 3320
imp 2288 3321
spec 219 2291 652
spec 3322 6 3323
= 288 5
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
= 8 282
imp 3330 89
all 3331
imp 3332 89
imp 3329 3333
spec 251 6 652
spec 3334 2291 3335
mp 3236 3336 652
mp 3297 3324 3337
mp 278 652 652
intro 3339
intro 3340
mp 280 652 3341
intro 3342
dne 3343
mp 278 3338 3344
spec 269 198 652
subst 3315 2291 6 3345 3346
mp 3306 3307 3347
intro 3348
mp 298 652 3349
intro 3350
spec 296 1 652
= 25 173
imp 3353 89
all 3354
imp 3355 89
imp 126 1711
imp 435 3357
= 1974 17
imp 3359 89
all 3360
imp 3361 89
imp 113 2023
imp 3362 3363
all 3364
spec 130 1727 652
spec 3365 5 3366
spec 3358 6 3367
mp 274 3368 2735
spec 107 5 652
mp 3356 3369 3370
mp 3229 652 3371
mp 3235 3372 652
intro 3373
mp 3238 3352 3374
intro 3375
mp 298 652 3376
intro 3377
mp 3236 3351 3378
intro 3379
dne 3380
intro 3381
gen 3382
gen 3383
mp 301 3293 3384
intro 3385
spec 97 1727 652
mp 266 652 3387
spec 260 1 652
mp 260 3388 3389
intro 3390
gen 3391
mp 270 3386 3392
intro 3393
s 1727
+ 1 1
+ 3395 3396
= 3397 2291
spec 258 3396 652
+ 254 784
= 3400 1
+ 1 1727
+ 1 3402
+ 51 3403
= 1 256
* 221 221
* 800 800
= 3407 1
+ 221 3402
spec 842 1 843
spec 841 3402 3410
* 1 221
+ 975 3412
* 5 800
+ 951 3414
= 3415 1
+ 221 3412
+ 800 3414
= 3418 839
= 3414 1
+ 52 1727
+ 2567 253
+ 1 253
= 3422 3423
spec 53 1 652
refl 3421
law 3426
subst 3424 52 1 3425 3427
* 5 221
+ 2567 59
= 3429 3430
spec 74 1 652
spec 73 51 3432
spec 3431 1 3433
subst 3420 3421 3402 3428 3434
refl 3417
law 3436
subst 3419 3412 3402 3435 3437
+ 1 3414
= 3415 3439
= 951 1
= 960 1
+ 51 55
= 963 221
refl 3443
law 3445
subst 3444 55 1 1234 3446
+ 1 873
= 960 3448
refl 976
law 3450
subst 3449 234 51 970 3451
subst 3442 3443 221 3447 3452
spec 977 1 983
subst 3441 976 221 3453 3454
refl 3413
law 3456
subst 3440 975 221 3455 3457
subst 3416 3417 3409 3438 3458
spec 897 1 898
spec 896 221 3460
subst 3408 3413 3409 3459 3461
subst 3408 3409 3404 3411 3462
* 221 198
* 800 6
= 3465 894
refl 3464
law 3467
subst 3466 198 221 1597 3468
* 1 6
= 256 3470
refl 2291
law 3472
subst 3471 198 221 1597 3473
subst 3320 3464 3406 3469 3474
subst 3320 3406 3404 3463 3475
subst 3405 2291 3404 3476 3473
+ 51 1727
+ 3478 3396
+ 51 253
+ 3480 784
= 3481 1
+ 1727 3396
+ 51 3483
+ 253 784
+ 51 3485
= 3486 221
= 3485 1
+ 1727 1
+ 1 3489
+ 253 5
+ 5 3491
= 3492 8
= 262 3423
spec 15 1727 652
spec 3494 1 3495
refl 3490
law 3497
subst 3493 3489 3402 3496 3498
+ 253 8
+ 5 262
= 3500 3501
+ 430 8
+ 5 431
= 3503 3504
all 3505
spec 34 1727 652
spec 3506 1 3507
spec 3502 1 3508
subst 3488 3490 3403 3499 3509
refl 3484
law 3511
subst 3487 3483 3403 3510 3512
+ 3480 1
+ 51 262
= 3514 3515
spec 842 1727 843
spec 3516 3396 3517
subst 3482 3484 3404 3513 3518
+ 1 784
= 3400 3520
= 254 1
+ 1727 51
spec 3494 51 3495
+ 253 51
= 1 3525
= 3525 1
+ 1727 0
s 3528
+ 253 0
s 3530
= 3531 198
add0 1727
law 3533
refl 3529
law 3535
subst 3532 3528 1727 3534 3536
addS 1727 0
law 3538
subst 3527 3529 3395 3537 3539
refl 3523
law 3541
subst 3526 3523 3395 3540 3542
subst 3522 3523 3478 3524 3543
refl 3397
law 3545
subst 3521 3395 3478 3544 3546
subst 3401 3479 3404 3519 3547
subst 3401 3404 2291 3477 3548
mp 3398 3399 3549
intro 3550
gen 3551
mp 261 3394 3552
intro 3553
imp 209 89
spec 247 1 652
spec 246 5 3556
mp 3555 3557 652
mp 191 652 3558
intro 3559
dne 3560
intro 3561
gen 3562
gen 3563
mp 252 3554 3564
intro 3565
imp 2678 1637
spec 211 5 652
spec 3567 1 3568
mp 205 3569 652
mp 209 2409 3570
spec 2572 1 2573
subst 324 1 5 652 665
mp 109 3572 3573
mp 113 652 3574
intro 3575
mp 382 3571 3576
intro 3577
gen 3578
gen 3579
mp 248 3566 3580
intro 3581
+ 228 0
= 3583 0
spec 231 0 652
= 3583 1
+ 0 0
add0 0
law 3588
= 3583 1585
mul0 0
law 3591
refl 3583
law 3593
subst 3590 228 0 3592 3594
subst 3586 3587 0 3589 3595
mp 3584 3585 3596
intro 3597
mp 233 652 3598
= 906 234
spec 236 0 652
= 906 1
= 1 234
refl 234
law 3604
subst 3603 234 51 970 3605
subst 3602 51 234 3606 910
mp 3600 3601 3607
intro 3608
mp 238 3599 3609
intro 3610
mp 241 3582 3611
intro 3612
spec 203 1 652
spec 1930 1 1931
mp 225 3615 652
subst 324 1 0 652 665
mp 1898 3616 3617
intro 3618
mp 197 3614 3619
intro 3620
gen 3621
mp 227 3613 3622
intro 3623
spec 1568 1 1569
spec 693 5 3625
imp 1950 691
imp 126 3627
spec 215 5 652
spec 3628 1 3629
mp 113 3630 652
mp 192 3631 652
mp 191 3626 3632
mp 209 3633 652
mp 2685 2686 3634
intro 3635
dne 3636
intro 3637
intro 3638
gen 3639
gen 3640
mp 220 3624 3641
intro 3642
mp 197 3614 652
spec 349 1 652
+ 346 5
= 3646 1
= 1 138
refl 140
law 3649
subst 3648 140 17 652 3650
subst 1085 17 140 3651 1315
= 3646 133
subst 475 5 198 652 2395
+ 1 117
+ 51 3655
+ 117 198
+ 132 6
= 1 3658
= 3658 1
+ 117 221
+ 132 800
= 3662 1
+ 51 118
+ 51 1486
= 3665 221
spec 3089 1 3090
refl 3664
law 3668
subst 3666 118 3655 3667 3669
+ 132 221
+ 51 133
= 3671 3672
+ 1112 8
+ 5 2072
= 3674 3675
all 3676
spec 34 117 652
spec 3677 51 3678
spec 3673 1 3679
subst 3663 3664 3656 3670 3680
= 3658 133
refl 3657
law 3683
subst 3682 198 221 1597 3684
subst 3660 3661 3656 3681 3685
subst 3659 3657 3656 3686 3684
+ 3060 1
+ 3062 5
= 3689 1
+ 3062 1
= 3691 3672
spec 842 117 843
spec 3692 1 3693
subst 3690 3664 3656 3670 3694
= 3646 13
refl 440
law 3697
subst 3696 282 3060 3110 3698
subst 3647 3688 3656 3695 3699
subst 3647 3656 3657 3687 3700
subst 3653 198 5 3654 3701
subst 3647 140 17 3652 3702
mp 684 3645 3703
intro 3704
mp 351 652 3705
intro 3706
gen 3707
mp 201 3644 3708
intro 3709
dne 3710
mp 687 652 3711
intro 3712
= 117 1
= 117 118
= 1 3094
add0 17
law 3717
refl 1006
law 3719
subst 3716 1006 17 3718 3720
subst 3715 0 1 3617 3721
subst 3714 25 5 652 3722
mp 37 652 3723
intro 3724
dne 3725
mp 687 652 3726
intro 3727
mp 197 3713 3728
intro 3729
dne 3730
mp 687 652 3731
intro 3732
gen 3733
mp 112 652 3734
intro 3735
dne 3736
intro 3737
intro 3738
gen 3739
gen 3740
mp 216 3643 3741
intro 3742
= 8 173
imp 3744 89
all 3745
imp 3746 89
imp 249 3747
all 3748
imp 211 3749
all 3750
imp 102 89
= 8 0
imp 3753 89
all 3754
imp 3755 89
imp 3752 3756
all 3757
ind 211
mp 102 652 1904
intro 3760
dne 3761
intro 3762
gen 3763
mp 3758 3759 3764
= 25 282
imp 3766 89
all 3767
imp 3768 89
= 8 346
imp 3770 89
all 3771
imp 3772 89
spec 179 17 1317
spec 2100 1 652
= 347 6
imp 3776 89
all 3777
imp 3778 89
imp 2094 3779
spec 180 17 652
spec 3780 1 3781
mp 126 3782 652
subst 1565 198 5 3654 3783
mp 687 652 3784
intro 3785
mp 2678 3775 3786
mp 1637 3774 3787
subst 3773 198 5 3654 3788
mp 3769 652 3789
intro 3790
gen 3791
mp 201 3644 3792
intro 3793
dne 3794
mp 3747 652 3795
intro 3796
spec 102 6 652
subst 3333 0 1 3617 3798
mp 3747 652 3799
intro 3800
mp 197 3797 3801
intro 3802
dne 3803
intro 3804
gen 3805
intro 3806
gen 3807
mp 3751 3765 3808
mp 212 3743 3809
intro 3810
= 198 0
imp 3812 89
= 6 198
imp 3814 89
all 3815
imp 3816 89
imp 3813 3817
imp 203 3818
all 3819
= 0 0
imp 3821 89
= 0 198
imp 3823 89
all 3824
imp 3825 89
imp 3822 3826
ind 203
mp 3821 652 1942
intro 3829
dne 3830
intro 3831
mp 3827 3828 3832
= 198 198
spec 3815 1 652
refl 198
law 3836
mp 3834 3835 3837
intro 3838
intro 3839
intro 3840
gen 3841
mp 3820 3833 3842
mp 204 3811 3843
intro 3844
mp 191 3626 652
spec 115 1 652
spec 114 5 3847
subst 475 5 1 652 2395
mp 324 3848 3849
mp 209 3846 3850
mp 2685 2686 3851
intro 3852
intro 3853
gen 3854
gen 3855
mp 195 3845 3856
intro 3857
nz 1
law 3859
+ 5 198
= 3861 1004
+ 1 6
= 3863 1585
= 6 0
imp 3864 3865
+ 1 173
= 3867 13
= 173 5
imp 3868 3869
all 3870
spec 46 198 652
spec 3871 0 3872
spec 3866 5 3873
+ 17 6
= 3875 1
+ 173 5
= 3877 1
= 1 1006
refl 1004
law 3880
subst 3879 1004 5 1010 3881
subst 3878 5 1004 3882 652
+ 51 13
= 1 3877
+ 933 5
= 3886 1
+ 51 18
= 3888 221
spec 817 1 818
refl 840
law 3891
subst 3889 8 13 3890 3892
spec 947 1 948
subst 3887 840 3884 3893 3894
= 3877 13
refl 7
law 3897
subst 3896 6 800 1020 3898
subst 3878 839 3884 3895 3899
subst 3885 7 3884 3900 3898
+ 5 221
+ 17 800
= 3903 1
spec 804 1 810
subst 3904 840 3884 3893 3905
= 3875 25
refl 3861
law 3908
subst 3907 198 221 1597 3909
subst 3876 3902 3884 3906 3910
subst 3876 3884 7 3901 3911
subst 3876 7 1004 3883 3912
mp 3862 3874 3913
mp 3812 3860 3914
mp 89 652 3915
intro 3916
gen 3917
mp 184 652 3918
intro 3919
dne 3920
intro 3921
gen 3922
mp 187 3858 3923
intro 3924
spec 1553 1 652
+ 282 5
= 3927 198
= 1 140
refl 25
law 3930
subst 3929 25 5 652 3931
subst 475 5 25 3932 2395
= 3927 1
+ 51 42
s 25
s 140
= 1 3937
= 3937 1
+ 42 51
+ 5 117
+ 3941 51
= 3942 1
+ 1 933
= 3902 840
spec 34 1 652
spec 33 51 3946
spec 3945 17 3947
+ 1 814
+ 5 1509
= 3950 8
= 118 3655
spec 15 17 652
spec 3952 51 3953
refl 3949
law 3955
subst 3951 814 933 3954 3956
+ 3941 1
= 3958 806
spec 23 1 652
spec 22 17 3960
spec 3959 51 3961
subst 3943 3949 3944 3957 3962
subst 3943 3944 3935 3948 3963
s 42
= 1 3942
+ 42 0
s 3967
+ 3941 0
s 3969
= 3970 198
add0 42
law 3972
refl 3968
law 3974
subst 3971 3967 42 3973 3975
addS 42 0
law 3977
subst 3943 3968 3965 3976 3978
refl 3940
law 3980
subst 3966 3940 3965 3979 3981
= 3937 198
spec 3952 1 3953
refl 3936
law 3985
subst 3983 25 42 3984 3986
subst 3939 3965 3940 3982 3987
subst 3939 3940 3935 3964 3988
subst 3938 3936 3935 3989 3986
+ 3060 5
= 3991 1
+ 51 140
= 3993 221
refl 803
law 3995
subst 3994 25 42 3984 3996
= 3688 3664
spec 842 17 843
spec 3998 1 3999
subst 3992 803 3935 3997 4000
= 3927 13
= 282 1
= 1 1509
= 1509 1
= 3095 198
refl 1007
law 4007
subst 4006 1006 17 3718 4008
addS 17 0
law 4010
subst 4005 1007 173 4009 4011
refl 814
law 4013
subst 4004 814 173 4012 4014
subst 4003 814 933 3954 4015
refl 174
law 4017
subst 4002 173 933 4016 4018
subst 3934 946 3935 4001 4019
subst 3934 3935 3936 3990 4020
subst 3928 25 5 3933 4021
mp 175 3926 4022
intro 4023
mp 1555 652 4024
intro 4025
gen 4026
mp 112 652 4027
intro 4028
dne 4029
intro 4030
gen 4031
gen 4032
mp 181 3925 4033
intro 4034
spec 135 1 652
+ 118 5
= 4037 18
= 1487 118
= 1486 117
imp 4039 4040
+ 1112 17
+ 4042 1
= 4043 8
= 4042 5
imp 4044 4045
all 4046
spec 40 118 652
spec 4047 17 4048
spec 4041 5 4049
+ 1486 17
= 4051 1
+ 1 3941
+ 138 5
= 1 4054
= 4054 1
+ 17 132
+ 4057 5
= 4058 1
+ 5 3655
spec 808 1 809
spec 32 117 4061
+ 17 1486
= 4063 25
refl 806
law 4065
subst 4064 118 3655 3667 4066
+ 4057 1
+ 17 133
= 4068 4069
spec 827 117 828
spec 4070 1 4071
subst 4059 806 4060 4067 4072
subst 4059 4060 4053 4062 4073
= 4054 13
spec 3089 5 3090
refl 164
law 4077
subst 4075 140 3941 4076 4078
subst 4056 3958 4053 4074 4079
subst 4055 164 4053 4080 4078
+ 3655 5
+ 5 132
+ 4083 17
= 4084 1
+ 1 140
+ 5 138
= 4087 8
refl 4086
law 4089
subst 4088 140 3941 4076 4090
+ 4083 1
+ 5 133
= 4092 4093
spec 22 117 3960
spec 4094 5 4095
subst 4085 4086 4053 4091 4096
= 4051 42
refl 4037
law 4099
subst 4098 118 3655 3667 4100
subst 4052 4082 4053 4097 4101
subst 4052 4053 164 4081 4102
subst 4052 164 18 652 4103
mp 4038 4050 4104
mp 119 4036 4105
intro 4106
mp 137 652 4107
intro 4108
gen 4109
mp 167 652 4110
intro 4111
dne 4112
intro 4113
gen 4114
gen 4115
gen 4116
mp 172 4035 4117
intro 4118
= 3000 151
imp 4120 89
all 4121
imp 4122 89
= 3012 2839
imp 4124 89
all 4125
imp 4126 89
+ 2907 1421
+ 2839 4128
= 4129 151
spec 4125 4128 652
+ 2912 64
+ 2858 4132
* 1 117
= 4133 4134
+ 1112 5
= 1 1112
+ 1449 17
= 1 4138
refl 4136
law 4140
subst 4139 4136 132 652 4141
refl 132
law 4143
subst 4137 132 4136 4142 4144
* 4138 5
+ 2912 4146
+ 2858 4147
* 4138 1
= 4148 4149
= 1 1486
refl 118
law 4152
subst 4151 118 17 652 4153
subst 1085 17 118 4154 1315
= 4148 1
* 1 1112
* 117 1112
+ 2907 4158
+ 4157 4159
+ 64 4160
* 4136 118
* 4138 1486
= 1 4163
= 4163 1
+ 5 1112
* 4166 3655
+ 17 1449
* 4168 4083
= 4169 1
+ 64 2907
+ 4157 4158
+ 4171 4172
+ 1912 2912
* 5 1449
* 132 1449
+ 4175 4176
+ 4174 4177
= 4178 1
+ 2907 4172
+ 64 4180
+ 2912 4177
+ 1912 4182
+ 1912 1
= 4183 4184
+ 4175 1
+ 2912 4186
+ 4175 2913
= 4187 4188
+ 4158 8
+ 4158 1
+ 5 4191
= 4190 4192
all 4193
spec 34 2907 652
spec 4194 4157 4195
spec 4189 4158 4196
refl 4181
law 4198
subst 4185 4180 4160 4197 4199
+ 4174 1
+ 1912 2913
= 4201 4202
* 17 117
+ 4204 5
+ 4205 1
+ 4204 8
= 4206 4207
all 4208
spec 23 64 652
spec 4209 2907 4210
spec 4203 4172 4211
subst 4179 4181 4161 4200 4212
* 5 3655
* 1112 3655
+ 4214 4215
* 17 4083
* 1449 4083
+ 4217 4218
= 4219 1
+ 4171 4215
+ 4174 4218
= 4222 4201
= 4218 1
+ 1426 2839
+ 1450 2858
= 4226 1
+ 4157 2839
+ 4175 2858
= 4229 4186
* 1449 1
* 1 1449
= 4231 4232
spec 66 1112 652
spec 4233 117 4234
refl 4228
law 4236
subst 4230 2839 4158 4235 4237
+ 1 2858
= 4226 4239
spec 4233 1 4234
refl 4225
law 4242
subst 4240 1426 4157 4241 4243
subst 4227 4228 4172 4238 4244
* 1449 8
+ 1450 4231
= 4246 4247
* 3027 8
* 3027 5
* 3027 1
+ 4250 4251
= 4249 4252
all 4253
spec 74 1112 652
spec 4254 1 4255
spec 4248 117 4256
subst 4224 4225 4172 4245 4257
refl 4221
law 4259
subst 4223 4215 4172 4258 4260
+ 1 4218
= 4219 4262
= 4217 1
+ 59 2907
+ 69 2912
= 4266 2914
refl 4265
law 4268
subst 4267 59 64 1917 4269
* 117 8
+ 153 490
= 4271 4272
all 4273
spec 74 5 652
spec 4274 1 4275
spec 72 117 4276
subst 4264 4265 4171 4270 4277
refl 4216
law 4279
subst 4263 4214 4171 4278 4280
subst 4220 4221 4173 4261 4281
* 4168 1
+ 70 4231
= 4283 4284
* 140 1
+ 490 59
= 4286 4287
all 4288
spec 80 5 652
spec 4289 1112 4290
spec 4285 3655 4291
subst 4170 4216 4173 4282 4292
subst 4170 4173 4161 4213 4293
* 4166 118
* 4168 1486
= 4296 4283
refl 4295
law 4298
subst 4297 118 3655 3667 4299
* 1 1486
= 4163 4301
+ 1 1449
= 2189 4303
spec 15 1112 652
spec 4304 5 4305
refl 4162
law 4307
subst 4302 4136 4166 4306 4308
subst 4165 4295 4167 4300 4309
subst 4165 4167 4161 4294 4310
subst 4164 4162 4161 4311 4308
+ 4157 2907
+ 64 4313
+ 4158 4314
+ 4175 2912
+ 1912 4316
+ 4176 4317
= 4318 1
+ 4158 4313
+ 64 4320
+ 4176 4316
+ 1912 4322
= 4323 4184
= 4322 1
+ 4158 2907
+ 4157 4326
+ 4176 2912
+ 4175 4328
= 4329 4186
+ 4176 1
+ 1 4176
= 4331 4332
spec 15 4158 652
spec 4333 2907 4334
refl 4327
law 4336
subst 4330 4326 4159 4335 4337
+ 4176 4186
+ 4175 4331
= 4339 4340
* 1112 3027
+ 4342 8
+ 4342 1
+ 5 4344
= 4343 4345
all 4346
spec 34 4158 652
spec 4347 4157 4348
spec 4341 2907 4349
subst 4325 4327 4160 4338 4350
refl 4321
law 4352
subst 4324 4320 4160 4351 4353
+ 4176 4184
+ 1912 4331
= 4355 4356
spec 4347 64 4348
spec 4357 4313 4358
subst 4319 4321 4161 4354 4359
* 4136 1
+ 2907 4361
+ 4158 4362
+ 4176 4147
= 4364 4331
= 4147 1
+ 64 4157
+ 2907 4367
+ 1912 4175
+ 2912 4369
= 4370 1
+ 2907 4157
+ 64 4372
+ 2912 4175
+ 1912 4374
= 4375 4184
spec 2915 4157 2916
refl 4373
law 4378
subst 4376 4372 4313 4377 4379
+ 2912 4184
= 4381 4202
spec 4194 64 4195
spec 4382 4157 4383
subst 4371 4373 4314 4380 4384
= 4147 2913
= 4146 1
* 4166 1
* 4168 5
= 4389 1
+ 59 1426
+ 69 1450
= 4392 1
+ 64 1426
+ 1912 1450
= 4395 4184
refl 4394
law 4397
subst 4396 1426 4157 4241 4398
+ 1 1450
= 4392 4400
refl 4391
law 4402
subst 4401 59 64 1917 4403
subst 4393 4394 4367 4399 4404
spec 4285 1 4291
subst 4390 4391 4367 4405 4406
= 4146 64
refl 4361
law 4409
subst 4408 4136 4166 4306 4410
subst 4387 4388 4367 4407 4411
refl 4362
law 4413
subst 4386 4361 4367 4412 4414
subst 4366 4368 4314 4385 4415
refl 4363
law 4417
subst 4365 4362 4314 4416 4418
+ 1 4147
= 4148 4420
+ 2839 4362
refl 4422
law 4423
subst 4421 2839 4158 4235 4424
subst 4156 4363 4315 4419 4425
subst 4156 4315 4161 4360 4426
subst 4156 4161 4162 4312 4427
subst 4150 118 17 4155 4428
subst 4135 4136 132 4145 4429
mp 4130 4131 4430
intro 4431
mp 4127 652 4432
intro 4433
gen 4434
mp 121 652 4435
intro 4436
dne 4437
mp 4123 652 4438
intro 4439
gen 4440
mp 136 652 4441
intro 4442
dne 4443
intro 4444
intro 4445
gen 4446
gen 4447
gen 4448
gen 4449
mp 163 4119 4450
intro 4451
+ 1112 117
+ 4453 1
= 4454 138
imp 4455 89
all 4456
imp 4457 89
+ 1449 132
+ 4459 1
= 4460 4453
imp 4461 89
all 4462
imp 4463 89
+ 4453 8
= 4465 138
spec 4462 8 652
+ 4459 18
= 4468 3655
+ 4138 1
= 4468 4470
= 4468 1
+ 117 1112
+ 5 4473
+ 1 4474
+ 4136 118
+ 4138 1486
= 1 4477
= 4477 1
+ 4166 3655
+ 4168 4083
= 4481 1
+ 1 4473
+ 5 4483
spec 32 4473 4061
+ 1112 3655
+ 5 4486
+ 1449 4083
+ 17 4488
= 4489 25
= 4488 1
+ 1 4453
+ 5 4459
= 4493 8
spec 4304 117 4305
refl 4492
law 4496
subst 4494 4453 4473 4495 4497
+ 1449 8
+ 5 2189
= 4499 4500
+ 3027 8
+ 3027 1
+ 5 4503
= 4502 4504
all 4505
spec 34 1112 652
spec 4506 1 4507
spec 4501 117 4508
subst 4491 4492 4483 4498 4509
refl 4487
law 4511
subst 4490 4486 4483 4510 4512
+ 4168 1
+ 17 2189
= 4514 4515
spec 827 1112 828
spec 4516 3655 4517
subst 4482 4487 4484 4513 4518
subst 4482 4484 4475 4485 4519
+ 4166 118
+ 4168 1486
= 4522 4514
refl 4521
law 4524
subst 4523 118 3655 3667 4525
+ 1 1486
= 4477 4527
refl 4476
law 4529
subst 4528 4136 4166 4306 4530
subst 4479 4521 4480 4526 4531
subst 4479 4480 4475 4520 4532
subst 4478 4476 4475 4533 4530
+ 4473 13
+ 132 1449
+ 5 17
+ 4536 4537
= 4538 1
+ 1 4166
+ 117 4540
+ 5 4168
+ 132 4542
= 4543 1
+ 117 4166
+ 1 4545
+ 132 4168
+ 5 4547
= 4548 8
+ 132 25
= 4550 4069
spec 3677 5 3678
spec 4551 1112 4552
refl 4546
law 4554
subst 4549 4545 4474 4553 4555
+ 132 8
= 4557 4093
spec 3677 1 3678
spec 4558 4166 4559
subst 4544 4546 4475 4556 4560
+ 1112 13
+ 117 4562
+ 1449 4537
+ 132 4564
= 4565 133
= 4564 1
+ 1 4136
+ 5 4138
= 4569 8
refl 4568
law 4571
subst 4570 4136 4166 4306 4572
spec 4501 5 4508
subst 4567 4568 4540 4573 4574
refl 4563
law 4576
subst 4566 4562 4540 4575 4577
+ 4536 1
+ 132 2189
= 4579 4580
+ 4136 1
= 4582 3674
all 4583
spec 23 117 652
spec 4584 1112 4585
spec 4581 13 4586
subst 4539 4563 4541 4578 4587
subst 4539 4541 4475 4561 4588
+ 4473 8
+ 4536 18
= 4591 4579
refl 4590
law 4593
subst 4592 8 13 3890 4594
+ 1 18
= 4468 4596
refl 4465
law 4598
subst 4597 4453 4473 4495 4599
subst 4472 4590 4535 4595 4600
subst 4472 4535 4475 4589 4601
subst 4472 4475 4476 4534 4602
subst 4471 118 17 4155 4603
subst 4469 4136 132 4145 4604
mp 4466 4467 4605
intro 4606
mp 4464 652 4607
intro 4608
gen 4609
mp 121 652 4610
intro 4611
dne 4612
mp 4458 652 4613
intro 4614
gen 4615
mp 136 652 4616
intro 4617
dne 4618
intro 4619
intro 4620
gen 4621
gen 4622
gen 4623
gen 4624
mp 150 4452 4625
intro 4626
= 4557 17
spec 2074 8 652
+ 1112 18
= 4630 1
= 4630 13
= 1 4042
refl 1486
law 4634
subst 4633 1486 117 652 4635
refl 117
law 4637
subst 1121 117 1486 4636 4638
+ 1 4083
+ 4042 5
= 1 4641
= 4641 1
+ 17 1112
+ 4644 5
= 4645 1
+ 5 3088
spec 32 132 4061
+ 17 4136
= 4649 25
+ 1 1112
= 2072 4651
spec 15 132 652
spec 4652 1 4653
refl 4093
law 4655
subst 4650 133 3088 4654 4656
+ 4644 1
+ 17 2072
= 4658 4659
spec 827 132 828
spec 4660 1 4661
subst 4646 4093 4647 4657 4662
subst 4646 4647 4640 4648 4663
= 4641 13
spec 4652 5 4653
refl 1487
law 4667
subst 4665 1486 4083 4666 4668
subst 4643 4092 4640 4664 4669
subst 4642 1487 4640 4670 4668
+ 132 13
+ 1112 4537
= 4673 1
+ 5 4042
= 4675 8
refl 4527
law 4677
subst 4676 1486 4083 4666 4678
all 4501
spec 34 132 652
spec 4680 1 4681
spec 3676 5 4682
subst 4674 4527 4640 4679 4683
= 4630 2072
refl 4557
law 4686
subst 4685 8 13 3890 4687
subst 4631 4672 4640 4684 4688
subst 4631 4640 1487 4671 4689
subst 4632 1486 117 4639 4690
subst 4631 118 17 4155 4691
mp 4628 4629 4692
intro 4693
mp 2076 652 4694
intro 4695
gen 4696
mp 121 652 4697
intro 4698
dne 4699
mp 1495 652 4700
intro 4701
gen 4702
mp 121 652 4703
intro 4704
dne 4705
intro 4706
intro 4707
gen 4708
gen 4709
gen 4710
mp 131 4627 4711
intro 4712
= 1004 1
spec 111 0 652
= 1006 1
subst 4716 5 1 652 1010
mp 4714 4715 4717
intro 4718
intro 4719
gen 4720
gen 4721
mp 116 4713 4722
intro 4723
= 866 198
spec 105 51 652
= 1 6
subst 4727 198 221 1597 3837
subst 1584 221 198 4728 1580
mp 4725 4726 4729
intro 4730
gen 4731
mp 108 4724 4732
intro 4733
spec 100 1 652
spec 3 1 652
mp 3 4735 4736
intro 4737
gen 4738
mp 103 4734 4739
intro 4740
= 1585 1
spec 95 0 652
mp 4742 4743 1589
intro 4744
gen 4745
mp 98 4741 4746
intro 4747
spec 90 51 652
mp 53 4749 3425
intro 4750
gen 4751
mp 93 4748 4752
intro 4753
* 69 198
* 5 198
* 17 4756
= 4755 4757
imp 84 4758
all 4759
* 59 0
* 1 0
* 5 4762
= 4761 4763
ind 84
* 69 0
= 4766 1
* 5 0
= 2516 70
= 1 4768
mul0 1
law 4771
refl 4762
law 4773
subst 4770 4762 0 4772 4774
refl 4768
law 4776
subst 4769 0 4762 4775 4777
= 1 2516
mul0 5
law 4780
subst 4779 4768 0 4781 4777
subst 1898 4768 4763 4778 4782
mul0 59
law 4784
subst 4767 0 4763 4783 4785
mp 4764 4765 4786
* 1229 6
= 4788 1
+ 82 69
* 1229 5
+ 4791 1229
= 4792 1
+ 83 69
* 117 69
+ 4795 1229
= 4796 1
+ 59 5
* 17 4798
+ 69 17
* 117 4800
= 4801 490
* 17 6
= 1 4803
mulS 5 1
law 4805
refl 4756
law 4807
subst 4804 4756 4798 4806 4808
refl 4799
law 4810
subst 4802 4798 4756 4809 4811
= 1 4801
+ 69 1
* 117 4814
+ 4795 490
= 4815 4816
* 132 8
+ 1244 1421
= 4818 4819
all 4820
spec 74 17 652
spec 4821 59 4822
spec 4817 5 4823
subst 4813 4799 4794 4824 4811
subst 4797 4799 4757 4812 4825
+ 1 1229
= 4792 4827
refl 4790
law 4829
subst 4828 82 83 652 4830
subst 4793 4794 4757 4826 4831
mulS 69 1
law 4833
subst 4789 4790 4757 4832 4834
intro 4835
gen 4836
mp 4760 4787 4837
gen 4838
gen 4839
mp 87 4754 4840
intro 4841
+ 117 17
* 4843 5
= 4844 1
* 1 18
* 5 4843
= 4847 1
+ 902 64
+ 2907 1912
= 4850 1
+ 70 64
+ 153 1912
= 4853 2464
spec 66 1 652
spec 65 5 4855
refl 4852
law 4857
subst 4854 64 59 4856 4858
+ 1 1912
= 4850 4860
spec 65 17 4855
refl 4849
law 4863
subst 4861 902 70 4862 4864
subst 4851 4852 77 4859 4865
* 5 118
+ 2907 59
= 4867 4868
spec 73 17 3432
spec 4869 5 4870
subst 4848 4849 77 4866 4871
* 4843 1
* 1 4843
= 4873 4874
spec 66 18 652
spec 4875 1 4876
subst 4845 4846 77 4872 4877
gen 4878
gen 4879
gen 4880
mp 81 4842 4881
intro 4882
* 17 3861
* 17 198
+ 69 4885
= 4884 4886
imp 72 4887
all 4888
* 5 1585
+ 59 4768
= 4890 4891
ind 72
* 17 1004
= 4894 1
= 69 1
+ 59 0
+ 69 0
= 4898 4814
refl 4897
law 4900
subst 4899 0 4768 4782 4901
= 1 4898
add0 59
law 4904
subst 4903 4897 59 4905 4901
subst 4896 4897 4891 4902 4906
= 4894 70
refl 4890
law 4909
subst 4908 1585 1 1589 4910
subst 4895 59 4891 4907 4911
mp 4892 4893 4912
* 117 3875
= 4914 1
* 17 9
s 18
* 117 4917
= 4918 1
+ 68 17
* 117 18
+ 4921 117
= 4922 1
+ 71 17
+ 1229 153
+ 4925 117
= 4926 1
+ 70 17
+ 69 4928
+ 153 117
+ 1229 4930
= 4931 2001
* 117 6
= 1 4933
mulS 17 1
law 4935
refl 4885
law 4937
subst 4934 4885 4928 4936 4938
refl 4929
law 4940
subst 4932 4928 4885 4939 4941
+ 4925 1
+ 1229 2464
= 4943 4944
+ 2010 5
+ 4946 1
+ 2010 8
= 4947 4948
all 4949
spec 23 69 652
spec 4950 70 4951
spec 4945 17 4952
subst 4927 4929 4886 4942 4953
= 4922 3655
refl 4920
law 4956
subst 4955 68 71 652 4957
subst 4923 4924 4886 4954 4958
mulS 17 8
law 4960
subst 4919 4920 4886 4959 4961
= 4914 490
addS 5 1
law 4964
refl 4884
law 4966
subst 4963 3861 9 4965 4967
subst 4915 4916 4886 4962 4968
intro 4969
gen 4970
mp 4889 4913 4971
gen 4972
gen 4973
mp 75 4883 4974
intro 4975
* 198 5
= 4756 4977
imp 65 4978
all 4979
= 4762 48
ind 65
= 4768 1
subst 2618 48 0 2616 2620
subst 4983 0 48 4984 4772
mp 4981 4982 4985
= 4803 1
= 4800 1
+ 64 5
* 6 17
= 1 4990
spec 62 1 652
spec 61 5 4992
refl 4977
law 4994
subst 4991 4977 4989 4993 4995
= 4800 42
refl 4798
law 4998
subst 4997 59 64 652 4999
subst 4988 4989 4977 4996 5000
subst 4987 4798 4977 5001 4806
intro 5002
gen 5003
mp 4980 4986 5004
gen 5005
mp 67 4976 5006
intro 5007
* 6 198
+ 4756 198
= 5009 5010
imp 61 5011
all 5012
* 198 0
+ 4762 0
= 5014 5015
ind 61
* 6 0
= 5018 1
+ 4768 0
= 1 5020
add0 4762
law 5022
refl 5015
law 5024
subst 5021 5015 4762 5023 5025
subst 1898 4762 5015 5026 4775
mul0 198
law 5028
subst 5019 0 5015 5027 5029
mp 5016 5017 5030
* 173 6
= 5032 1
+ 58 6
* 173 5
+ 5035 173
= 5036 1
+ 60 6
+ 69 5
+ 5039 173
= 5040 1
+ 60 5
s 5042
+ 5039 17
s 5044
= 5045 1
+ 4798 1
s 5047
+ 4800 5
s 5049
= 5050 1
+ 4798 198
+ 4800 6
= 5053 3863
refl 5052
law 5055
subst 5054 4798 4756 4809 5056
= 1 5053
addS 4798 1
law 5059
subst 5058 5052 5048 5060 5056
subst 5051 5052 5010 5057 5061
= 5045 198
+ 5039 1
+ 4814 5
= 5064 5065
+ 1229 5
+ 5067 1
+ 2001 5
= 5068 5069
all 5070
spec 29 59 652
spec 5071 1 5072
spec 5066 5 5073
refl 5043
law 5075
subst 5063 5042 5047 5074 5076
subst 5046 5048 5010 5062 5077
addS 60 5
law 5079
subst 5041 5043 5010 5078 5080
= 5036 3867
refl 5034
law 5083
subst 5082 58 60 652 5084
subst 5037 5038 5010 5081 5085
mulS 6 1
law 5087
subst 5033 5034 5010 5086 5088
intro 5089
gen 5090
mp 5013 5031 5091
gen 5092
mp 63 5008 5093
intro 5094
* 51 198
= 5096 198
imp 56 5097
all 5098
* 51 0
= 5100 0
ind 56
mul0 51
law 5103
mp 5101 5102 5104
* 51 6
= 5106 1
+ 55 51
+ 873 51
= 5109 1
+ 55 0
s 5111
+ 873 0
s 5113
= 5114 1
subst 2774 55 1 652 2776
= 5114 198
add0 55
law 5118
refl 5112
law 5120
subst 5117 5111 55 5119 5121
subst 5115 2767 198 5116 5122
addS 55 0
law 5124
subst 5110 5112 198 5123 5125
mulS 51 1
law 5127
subst 5107 5108 198 5126 5128
intro 5129
gen 5130
mp 5099 5105 5131
mp 57 5095 5132
intro 5133
= 2567 1
+ 4762 1
+ 4768 5
= 5137 1
= 5137 13
refl 5136
law 5140
subst 5139 4762 0 4772 5141
subst 5138 2 1 4736 5142
mulS 1 0
law 5144
subst 5135 5136 1 5143 5145
gen 5146
mp 54 5134 5147
intro 5148
* 0 198
= 5150 0
imp 49 5151
all 5152
= 228 0
ind 49
mp 5154 5155 3592
* 0 6
= 5157 1
+ 48 0
+ 2617 0
= 5160 1
add0 48
law 5162
subst 5161 48 0 652 5163
mulS 0 1
law 5165
subst 5158 5159 0 5164 5166
intro 5167
gen 5168
mp 5153 5156 5169
mp 50 5149 5170
intro 5171
= 118 25
= 117 17
imp 5173 5174
= 133 8
= 132 5
imp 5176 5177
all 5178
spec 40 17 652
spec 5179 5 5180
spec 5175 1 5181
= 140 1
= 3941 1
spec 14 5 1579
subst 5184 13 8 5185 652
subst 5183 42 8 5186 3984
mp 36 5182 5187
intro 5188
gen 5189
gen 5190
gen 5191
mp 47 5172 5192
intro 5193
+ 17 198
= 5195 3861
imp 5196 37
imp 38 5197
all 5198
= 1004 1585
imp 5200 109
ind 38
subst 4716 1585 1 1589 652
subst 1949 1004 1 5203 3882
intro 5204
mp 5201 5202 5205
= 3936 9
inj 25 8
law 5208
+ 117 6
= 5210 1
subst 5211 3861 9 4965 652
= 1 5210
addS 17 1
law 5214
refl 5195
law 5216
subst 5213 5195 3936 5215 5217
subst 3939 5195 9 5212 5218
mp 5207 5209 5219
mp 36 652 5220
intro 5221
intro 5222
gen 5223
mp 5199 5206 5224
gen 5225
gen 5226
mp 41 5194 5227
intro 5228
+ 117 18
= 5230 1
+ 4843 5
= 5232 1
+ 4537 1
+ 17 117
+ 5235 1
+ 17 118
= 5236 5237
spec 827 17 828
spec 5238 1 5239
= 5232 13
spec 3952 5 3953
refl 19
law 5243
subst 5241 18 4537 5242 5244
subst 5233 5234 31 5240 5245
= 1 5232
+ 4843 1
+ 117 25
= 5248 5249
= 1487 4557
all 5251
spec 23 17 652
spec 5252 5 5253
spec 5250 1 5254
subst 5247 19 20 5255 5244
subst 5231 19 31 5246 5256
gen 5257
gen 5258
gen 5259
mp 35 5229 5260
intro 5261
+ 17 13
+ 140 17
= 1 5264
spec 5252 1 5253
spec 826 5 5266
refl 26
law 5268
subst 5265 26 5263 5267 5269
= 5230 118
refl 20
law 5272
subst 5271 8 13 3890 5273
subst 5231 5263 26 5270 5274
subst 5233 20 26 5275 5255
gen 5276
gen 5277
gen 5278
mp 30 5262 5279
intro 5280
+ 18 198
+ 17 3861
= 5282 5283
imp 21 5284
all 5285
+ 8 0
+ 5 1585
= 5287 5288
ind 21
+ 18 0
= 5291 1
= 18 25
= 1 1004
refl 1585
law 5295
subst 5294 1585 1 1589 5296
refl 8
law 5298
subst 5293 1 1585 5297 5299
add0 8
law 5301
subst 5292 8 5288 5300 5302
mp 5289 5290 5303
+ 4843 6
= 5305 1
s 19
s 5232
= 5308 1
s 20
s 5230
= 5311 1
+ 17 9
+ 117 4917
= 5314 118
= 1 3875
subst 5316 3861 9 4965 3909
refl 5313
law 5318
subst 5315 9 3861 5317 5319
= 1 5314
addS 17 8
law 5322
subst 5321 5313 5310 5323 5319
subst 5312 5313 5283 5320 5324
= 5308 198
refl 5307
law 5327
subst 5326 19 20 652 5328
subst 5309 5310 5283 5325 5329
addS 18 1
law 5331
subst 5306 5307 5283 5330 5332
intro 5333
gen 5334
mp 5286 5304 5335
gen 5336
gen 5337
mp 24 5281 5338
intro 5339
+ 198 5
= 3861 5341
imp 14 5342
all 5343
= 1585 2
ind 14
+ 0 5
= 1 5347
refl 2
law 5349
subst 5348 2 1 4736 5350
subst 4714 1 2 5351 1589
mp 5345 5346 5352
= 4917 1
s 13
+ 6 17
= 1 5356
spec 11 1 652
spec 10 5 5358
refl 5341
law 5360
subst 5357 5341 5355 5359 5361
= 4917 198
refl 9
law 5364
subst 5363 8 13 652 5365
subst 5354 5355 5341 5362 5366
subst 3876 9 5341 5367 4965
intro 5368
gen 5369
mp 5344 5353 5370
gen 5371
mp 16 5340 5372
intro 5373
+ 6 198
s 3861
= 5375 5376
imp 10 5377
all 5378
+ 198 0
= 5380 1586
ind 10
+ 6 0
= 5383 1
subst 3814 1 1585 5297 3837
add0 198
law 5386
subst 5384 198 1586 5385 5387
mp 5381 5382 5388
+ 173 6
= 5390 1
s 7
s 3877
= 5393 1
s 9
s 4917
= 5396 198
refl 5395
law 5398
subst 5397 9 3861 5317 5399
= 5393 198
refl 5392
law 5402
subst 5401 7 9 652 5403
subst 5394 5395 5376 5400 5404
addS 6 1
law 5406
subst 5391 5392 5376 5405 5407
intro 5408
gen 5409
mp 5379 5389 5410
gen 5411
mp 12 5374 5412
intro 5413
+ 0 198
= 5415 198
imp 3 5416
all 5417
= 3587 0
ind 3
mp 5419 5420 3589
+ 0 6
= 5422 1
s 2
s 5347
= 5425 198
refl 5424
law 5427
subst 5426 2 1 652 5428
addS 0 1
law 5430
subst 5423 5424 198 5429 5431
intro 5432
gen 5433
mp 5418 5421 5434
mp 4 5414 5435"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 18
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 18 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 6 result3 bodyOk))))
theorem exportedNegative :
    (((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 * n1)) → False)) → False))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 * n1)))))))) :=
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
