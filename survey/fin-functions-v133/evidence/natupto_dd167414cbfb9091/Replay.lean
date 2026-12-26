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
v n1
+ 0 1
v n4
= 2 3
v n2
v n0
+ 5 6
= 7 3
s 3
+ 9 6
= 10 0
bot
imp 11 12
all 13
imp 14 12
s 1
+ 16 6
= 17 5
imp 18 12
all 19
imp 20 12
imp 15 21
imp 8 22
imp 4 23
all 24
all 25
all 26
all 27
all 28"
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
imp 105 83
= 10 96
imp 221 83
all 222
imp 223 83
imp 220 224
hyp
spec 176 8 226
spec 225 0 227
+ 117 199
+ 229 96
+ 230 8
s 231
+ 232 0
= 233 231
imp 234 83
all 235
imp 236 83
+ 119 111
+ 238 20
+ 239 0
spec 143 240 226
+ 199 119
s 111
+ 242 243
+ 244 20
+ 245 0
= 246 231
imp 247 83
all 248
imp 249 83
= 233 245
imp 251 83
all 252
imp 253 83
+ 199 96
+ 255 198
+ 256 111
+ 257 20
s 258
+ 259 0
+ 198 117
s 199
+ 261 262
+ 263 96
= 260 264
imp 265 83
all 266
imp 267 83
+ 264 0
= 269 8
imp 270 83
all 271
imp 272 83
= 260 8
imp 274 83
all 275
imp 276 83
imp 273 277
imp 268 278
+ 198 111
v n7
+ 280 281
+ 282 199
+ 283 96
s 284
+ 285 0
= 286 20
imp 287 83
all 288
imp 289 83
= 286 8
imp 291 83
all 292
imp 293 83
imp 92 294
imp 290 295
all 296
+ 111 28
s 96
+ 298 299
+ 300 8
s 240
spec 109 302 226
spec 297 301 303
spec 279 240 304
+ 302 1
= 306 301
spec 252 1 226
+ 232 1
= 309 0
* 54 8
* 54 20
* 54 96
* 54 111
+ 314 54
+ 313 315
+ 312 316
+ 311 317
+ 55 318
= 0 245
= 245 0
* 1 8
+ 322 317
+ 55 323
* 1 96
* 1 111
+ 326 1
+ 325 327
+ 191 328
+ 311 329
+ 51 330
+ 324 331
+ 323 330
= 333 318
+ 54 1
= 335 54
* 54 199
+ 337 54
+ 314 338
+ 313 339
+ 191 340
* 1 199
+ 342 1
+ 326 343
+ 325 344
+ 312 345
+ 341 346
+ 312 340
= 347 348
+ 55 341
+ 51 346
+ 350 351
+ 55 348
= 352 353
imp 349 354
imp 336 355
* 54 198
+ 357 54
+ 337 358
+ 314 359
+ 325 360
* 1 198
+ 362 1
+ 342 363
+ 326 364
+ 313 365
+ 361 366
= 367 8
+ 55 361
+ 51 366
+ 369 370
+ 55 8
= 371 372
imp 368 373
imp 336 374
all 375
= 335 20
* 54 281
+ 378 54
+ 357 379
+ 337 380
+ 326 381
* 1 281
+ 383 1
+ 362 384
+ 342 385
+ 314 386
+ 382 387
= 388 8
+ 55 382
+ 51 387
+ 390 391
= 392 209
imp 389 393
imp 377 394
all 395
all 396
v n8
* 54 398
+ 399 54
+ 378 400
+ 357 401
+ 342 402
+ 403 96
= 404 8
+ 55 403
+ 51 96
+ 406 407
= 408 209
imp 405 409
imp 377 410
all 411
all 412
all 413
+ 55 111
+ 415 407
= 416 209
imp 203 417
imp 377 418
all 419
all 420
all 421
all 422
+ 54 199
= 424 20
+ 415 207
= 426 209
imp 203 427
imp 425 428
all 429
all 430
all 431
all 432
all 433
spec 218 54 226
spec 434 1 435
spec 423 323 436
spec 414 330 437
spec 397 54 438
spec 376 318 439
spec 356 0 440
spec 3 54 226
mp 336 441 442
+ 317 329
= 444 317
+ 1 54
= 446 54
+ 340 345
= 448 340
+ 51 340
+ 55 345
+ 450 451
+ 55 340
= 452 453
imp 449 454
imp 447 455
+ 360 365
= 457 8
+ 51 360
+ 55 365
+ 459 460
= 461 372
imp 458 462
imp 447 463
all 464
= 446 20
+ 381 386
= 467 8
+ 51 381
+ 55 386
+ 469 470
= 471 209
imp 468 472
imp 466 473
all 474
all 475
+ 402 96
= 477 8
+ 51 402
+ 55 96
+ 479 480
= 481 209
imp 478 482
imp 466 483
all 484
all 485
all 486
+ 51 111
+ 488 480
= 489 209
imp 203 490
imp 466 491
all 492
all 493
all 494
all 495
+ 1 199
= 497 20
+ 488 207
= 499 209
imp 203 500
imp 498 501
all 502
all 503
all 504
all 505
all 506
spec 218 1 226
spec 507 54 508
spec 496 317 509
spec 487 329 510
spec 476 54 511
spec 465 317 512
spec 456 8 513
spec 6 54 226
mp 447 514 515
+ 316 328
= 517 316
+ 339 344
= 519 339
+ 55 339
+ 51 344
+ 521 522
= 523 521
imp 520 524
imp 336 525
+ 359 364
= 527 8
+ 55 359
+ 51 364
+ 529 530
= 531 372
imp 528 532
imp 336 533
all 534
+ 380 385
= 536 8
+ 55 380
+ 51 385
+ 538 539
= 540 209
imp 537 541
imp 377 542
all 543
all 544
+ 401 96
= 546 8
+ 55 401
+ 548 407
= 549 209
imp 547 550
imp 377 551
all 552
all 553
all 554
spec 423 316 436
spec 555 328 556
spec 545 54 557
spec 535 316 558
spec 526 20 559
mp 336 560 442
+ 315 327
= 562 315
+ 338 343
= 564 338
+ 55 338
+ 51 343
+ 566 567
= 568 566
imp 565 569
imp 336 570
+ 358 363
= 572 8
+ 55 358
+ 51 363
+ 574 575
= 576 372
imp 573 577
imp 336 578
all 579
+ 379 384
= 581 8
+ 55 379
+ 51 384
+ 583 584
= 585 209
imp 582 586
imp 377 587
all 588
all 589
+ 400 96
= 591 8
+ 55 400
+ 593 407
= 594 209
imp 592 595
imp 377 596
all 597
all 598
all 599
spec 423 315 436
spec 600 327 601
spec 590 54 602
spec 580 315 603
spec 571 96 604
mp 336 605 442
+ 55 54
+ 51 1
+ 607 608
= 609 607
imp 336 610
imp 336 611
= 335 8
= 609 372
imp 613 614
imp 336 615
all 616
= 609 209
imp 613 618
imp 377 619
all 620
all 621
+ 54 96
= 623 8
+ 607 407
= 625 209
imp 624 626
imp 377 627
all 628
all 629
all 630
spec 423 54 436
spec 631 1 632
spec 622 54 633
spec 617 54 634
spec 612 111 635
mp 336 636 442
mp 336 637 442
mp 563 606 638
mp 518 561 639
mp 445 516 640
mp 334 443 641
= 8 331
= 300 324
+ 311 341
= 244 645
+ 645 0
= 245 647
imp 179 648
imp 646 649
= 263 8
= 96 0
= 264 11
imp 652 653
imp 651 654
all 655
+ 281 255
s 198
+ 657 658
= 659 8
+ 659 20
= 661 11
imp 179 662
imp 660 663
all 664
all 665
spec 186 300 226
spec 666 8 667
spec 656 324 668
spec 650 331 669
= 244 0
+ 314 1
+ 325 672
+ 312 673
+ 322 674
+ 55 675
+ 326 54
+ 313 677
+ 191 678
+ 322 679
+ 51 680
+ 676 681
+ 675 680
= 683 323
+ 337 1
+ 326 685
+ 313 686
+ 191 687
+ 342 54
+ 314 689
+ 325 690
+ 191 691
+ 688 692
= 693 341
+ 55 688
+ 51 692
+ 695 696
= 697 350
imp 694 698
imp 336 699
+ 357 1
+ 342 701
+ 314 702
+ 325 703
+ 362 54
+ 337 705
+ 326 706
+ 325 707
+ 704 708
= 709 8
+ 55 704
+ 51 708
+ 711 712
= 713 372
imp 710 714
imp 336 715
all 716
+ 378 1
+ 362 718
+ 337 719
+ 326 720
+ 383 54
+ 357 722
+ 342 723
+ 326 724
+ 721 725
= 726 8
+ 55 721
+ 51 725
+ 728 729
= 730 209
imp 727 731
imp 377 732
all 733
all 734
+ 399 1
+ 383 736
+ 357 737
+ 342 738
+ 739 96
= 740 8
+ 55 739
+ 742 407
= 743 209
imp 741 744
imp 377 745
all 746
all 747
all 748
spec 423 675 436
spec 749 680 750
spec 735 54 751
spec 717 323 752
spec 700 0 753
mp 336 754 442
+ 674 679
= 756 317
+ 1 1
= 758 1
+ 687 691
= 760 340
+ 51 687
+ 51 691
+ 762 763
= 764 450
imp 761 765
imp 759 766
+ 703 707
= 768 8
+ 51 703
+ 51 707
+ 770 771
+ 51 8
= 772 773
imp 769 774
imp 759 775
all 776
= 758 20
+ 720 724
= 779 8
+ 51 720
+ 51 724
+ 781 782
= 783 209
imp 780 784
imp 778 785
all 786
all 787
+ 738 96
= 789 8
+ 51 738
+ 791 407
= 792 209
imp 790 793
imp 778 794
all 795
all 796
all 797
+ 488 407
= 799 209
imp 203 800
imp 778 801
all 802
all 803
all 804
all 805
spec 507 1 508
spec 806 674 807
spec 798 679 808
spec 788 1 809
spec 777 317 810
spec 767 8 811
spec 3 1 226
mp 759 812 813
+ 673 678
= 815 316
+ 686 690
= 817 339
+ 55 686
+ 51 690
+ 819 820
= 821 521
imp 818 822
imp 336 823
+ 702 706
= 825 8
+ 55 702
+ 51 706
+ 827 828
= 829 372
imp 826 830
imp 336 831
all 832
+ 719 723
= 834 8
+ 55 719
+ 51 723
+ 836 837
= 838 209
imp 835 839
imp 377 840
all 841
all 842
+ 737 96
= 844 8
+ 55 737
+ 846 407
= 847 209
imp 845 848
imp 377 849
all 850
all 851
all 852
spec 423 673 436
spec 853 678 854
spec 843 54 855
spec 833 316 856
spec 824 20 857
mp 336 858 442
+ 672 677
= 860 315
+ 685 689
= 862 338
+ 51 685
+ 55 689
+ 864 865
= 866 566
imp 863 867
imp 447 868
+ 701 705
= 870 8
+ 51 701
+ 55 705
+ 872 873
= 874 372
imp 871 875
imp 447 876
all 877
+ 718 722
= 879 8
+ 51 718
+ 55 722
+ 881 882
= 883 209
imp 880 884
imp 466 885
all 886
all 887
+ 736 96
= 889 8
+ 51 736
+ 891 480
= 892 209
imp 890 893
imp 466 894
all 895
all 896
all 897
spec 496 672 509
spec 898 677 899
spec 888 54 900
spec 878 315 901
spec 869 96 902
mp 447 903 515
+ 55 1
+ 51 54
+ 905 906
= 907 607
imp 447 908
imp 336 909
= 446 8
= 907 372
imp 911 912
imp 336 913
all 914
= 907 209
imp 911 916
imp 377 917
all 918
all 919
+ 1 96
= 921 8
+ 905 407
= 923 209
imp 922 924
imp 377 925
all 926
all 927
all 928
spec 423 1 436
spec 929 54 930
spec 920 54 931
spec 915 54 932
spec 910 111 933
mp 336 934 442
mp 447 935 515
mp 861 904 936
mp 816 859 937
mp 757 814 938
mp 684 755 939
= 299 681
= 298 676
+ 311 688
= 242 943
= 243 0
+ 943 0
= 244 946
imp 945 947
imp 944 948
= 261 8
= 262 0
= 263 11
imp 951 952
imp 950 953
all 954
= 657 8
+ 657 20
= 957 11
imp 179 958
imp 956 959
all 960
all 961
spec 186 298 226
spec 962 299 963
spec 955 676 964
spec 949 681 965
= 242 0
+ 191 673
+ 322 968
+ 51 969
+ 312 328
+ 322 971
+ 55 972
+ 970 973
+ 969 972
= 975 675
+ 325 686
+ 191 977
+ 313 344
+ 191 979
+ 978 980
= 981 688
+ 51 978
+ 55 980
+ 983 984
= 985 695
imp 982 986
imp 447 987
+ 326 702
+ 325 989
+ 314 364
+ 325 991
+ 990 992
= 993 8
+ 51 990
+ 55 992
+ 995 996
= 997 372
imp 994 998
imp 447 999
all 1000
+ 342 719
+ 326 1002
+ 337 385
+ 326 1004
+ 1003 1005
= 1006 8
+ 51 1003
+ 55 1005
+ 1008 1009
= 1010 209
imp 1007 1011
imp 466 1012
all 1013
all 1014
+ 362 737
+ 342 1016
+ 1017 96
= 1018 8
+ 51 1017
+ 1020 480
= 1021 209
imp 1019 1022
imp 466 1023
all 1024
all 1025
all 1026
spec 496 969 509
spec 1027 972 1028
spec 1015 54 1029
spec 1001 675 1030
spec 988 0 1031
mp 447 1032 515
+ 968 971
= 1034 674
+ 977 979
= 1036 687
+ 51 977
+ 51 979
+ 1038 1039
= 1040 762
imp 1037 1041
imp 759 1042
+ 989 991
= 1044 8
+ 51 989
+ 51 991
+ 1046 1047
= 1048 773
imp 1045 1049
imp 759 1050
all 1051
+ 1002 1004
= 1053 8
+ 51 1002
+ 51 1004
+ 1055 1056
= 1057 209
imp 1054 1058
imp 778 1059
all 1060
all 1061
+ 1016 96
= 1063 8
+ 51 1016
+ 1065 407
= 1066 209
imp 1064 1067
imp 778 1068
all 1069
all 1070
all 1071
spec 806 968 807
spec 1072 971 1073
spec 1062 1 1074
spec 1052 674 1075
spec 1043 8 1076
mp 759 1077 813
+ 673 328
= 1079 673
+ 686 344
= 1081 686
+ 51 686
+ 55 344
+ 1083 1084
= 1085 819
imp 1082 1086
imp 447 1087
+ 702 364
= 1089 8
+ 51 702
+ 55 364
+ 1091 1092
= 1093 372
imp 1090 1094
imp 447 1095
all 1096
+ 719 385
= 1098 8
+ 51 719
+ 55 385
+ 1100 1101
= 1102 209
imp 1099 1103
imp 466 1104
all 1105
all 1106
+ 51 737
+ 1108 480
= 1109 209
imp 845 1110
imp 466 1111
all 1112
all 1113
all 1114
spec 496 673 509
spec 1115 328 1116
spec 1107 54 1117
spec 1097 673 1118
spec 1088 20 1119
mp 447 1120 515
+ 672 327
= 1122 672
+ 685 343
= 1124 685
+ 864 567
= 1126 864
imp 1125 1127
imp 759 1128
+ 701 363
= 1130 8
+ 872 575
= 1132 773
imp 1131 1133
imp 759 1134
all 1135
+ 718 384
= 1137 8
+ 881 584
= 1139 209
imp 1138 1140
imp 778 1141
all 1142
all 1143
+ 891 407
= 1145 209
imp 890 1146
imp 778 1147
all 1148
all 1149
all 1150
spec 806 672 807
spec 1151 327 1152
spec 1144 1 1153
spec 1136 672 1154
spec 1129 96 1155
mp 759 1156 813
+ 905 608
= 1158 905
imp 759 1159
imp 336 1160
= 758 8
= 1158 372
imp 1162 1163
imp 336 1164
all 1165
= 1158 209
imp 1162 1167
imp 377 1168
all 1169
all 1170
spec 929 1 930
spec 1171 54 1172
spec 1166 1 1173
spec 1161 111 1174
mp 336 1175 442
mp 759 1176 813
mp 1123 1157 1177
mp 1080 1121 1178
mp 1035 1078 1179
mp 976 1033 1180
= 28 973
= 111 970
+ 322 978
= 199 1184
= 119 0
+ 1184 0
= 242 1187
imp 1186 1188
imp 1185 1189
= 198 8
= 117 0
= 261 11
imp 1192 1193
imp 1191 1194
all 1195
= 281 8
+ 281 20
= 1198 11
imp 179 1199
imp 1197 1200
all 1201
all 1202
spec 186 111 226
spec 1203 28 1204
spec 1196 970 1205
spec 1190 973 1206
= 0 1184
= 1184 0
+ 1 111
spec 6 111 226
+ 1 969
+ 1 978
= 1213 5
= 978 0
+ 1 968
+ 1 977
= 1217 5
= 977 0
+ 1 673
+ 1 686
= 1221 5
= 686 0
+ 1 672
+ 1 685
= 1225 5
= 685 0
+ 111 1
add0 111
law 1229
= 685 2
spec 56 111 226
refl 672
law 1233
subst 1231 314 111 1232 1234
subst 1227 1228 111 1230 1235
refl 1224
law 1237
subst 1226 672 111 1236 1238
+ 0 685
= 686 1240
spec 52 96 226
refl 673
law 1243
subst 1241 325 1 1242 1244
subst 1223 1224 1210 1239 1245
subst 1223 1210 111 1211 1246
refl 1220
law 1248
subst 1222 673 111 1247 1249
+ 0 686
= 977 1251
spec 52 20 226
refl 968
law 1254
subst 1252 191 1 1253 1255
subst 1219 1220 1210 1250 1256
subst 1219 1210 111 1211 1257
refl 1216
law 1259
subst 1218 968 111 1258 1260
+ 0 977
= 978 1262
spec 52 8 226
refl 969
law 1265
subst 1263 322 1 1264 1266
subst 1215 1216 1210 1261 1267
subst 1215 1210 111 1211 1268
refl 1212
law 1270
subst 1214 969 111 1269 1271
+ 0 978
= 1184 1273
spec 52 0 226
refl 970
law 1276
subst 1274 51 1 1275 1277
subst 1209 1212 1210 1272 1278
subst 1209 1210 111 1211 1279
subst 1208 970 111 1280 1277
mp 1183 1207 1281
+ 51 972
+ 322 329
+ 55 1284
+ 1283 1285
+ 972 1284
= 1287 972
+ 191 345
+ 980 1289
= 1290 980
+ 51 980
+ 55 1289
+ 1292 1293
= 1294 984
imp 1291 1295
imp 447 1296
+ 325 365
+ 992 1298
= 1299 8
+ 51 992
+ 55 1298
+ 1301 1302
= 1303 372
imp 1300 1304
imp 447 1305
all 1306
+ 326 386
+ 1005 1308
= 1309 8
+ 51 1005
+ 55 1308
+ 1311 1312
= 1313 209
imp 1310 1314
imp 466 1315
all 1316
all 1317
* 1 398
+ 1319 1
+ 383 1320
+ 357 1321
+ 342 1322
+ 1323 96
= 1324 8
+ 51 1323
+ 1326 480
= 1327 209
imp 1325 1328
imp 466 1329
all 1330
all 1331
all 1332
spec 496 972 509
spec 1333 1284 1334
spec 1318 54 1335
spec 1307 972 1336
spec 1297 0 1337
mp 447 1338 515
+ 971 329
= 1340 971
+ 979 345
= 1342 979
+ 51 345
+ 1039 1344
= 1345 1039
imp 1343 1346
imp 759 1347
+ 991 365
= 1349 8
+ 51 365
+ 1047 1351
= 1352 773
imp 1350 1353
imp 759 1354
all 1355
+ 1004 386
= 1357 8
+ 51 386
+ 1056 1359
= 1360 209
imp 1358 1361
imp 778 1362
all 1363
all 1364
+ 1322 96
= 1366 8
+ 51 1322
+ 1368 407
= 1369 209
imp 1367 1370
imp 778 1371
all 1372
all 1373
all 1374
spec 806 971 807
spec 1375 329 1376
spec 1365 1 1377
spec 1356 971 1378
spec 1348 8 1379
mp 759 1380 813
+ 328 328
= 1382 328
+ 344 344
= 1384 344
+ 1084 522
= 1386 1084
imp 1385 1387
imp 336 1388
+ 364 364
= 1390 8
+ 1092 530
= 1392 372
imp 1391 1393
imp 336 1394
all 1395
+ 385 385
= 1397 8
+ 1101 539
= 1399 209
imp 1398 1400
imp 377 1401
all 1402
all 1403
+ 1321 96
= 1405 8
+ 55 1321
+ 1407 407
= 1408 209
imp 1406 1409
imp 377 1410
all 1411
all 1412
all 1413
spec 423 328 436
spec 1414 328 1415
spec 1404 54 1416
spec 1396 328 1417
spec 1389 20 1418
mp 336 1419 442
+ 327 327
= 1421 327
+ 343 343
= 1423 343
+ 567 567
= 1425 567
imp 1424 1426
imp 759 1427
+ 363 363
= 1429 8
+ 575 575
= 1431 773
imp 1430 1432
imp 759 1433
all 1434
+ 384 384
= 1436 8
+ 584 584
= 1438 209
imp 1437 1439
imp 778 1440
all 1441
all 1442
+ 1320 96
= 1444 8
+ 51 1320
+ 1446 407
= 1447 209
imp 1445 1448
imp 778 1449
all 1450
all 1451
all 1452
spec 806 327 807
spec 1453 327 1454
spec 1443 1 1455
spec 1435 327 1456
spec 1428 96 1457
mp 759 1458 813
+ 608 608
= 1460 608
imp 759 1461
imp 759 1462
= 1460 773
imp 1162 1464
imp 759 1465
all 1466
= 1460 209
imp 1162 1468
imp 778 1469
all 1470
all 1471
+ 608 407
= 1473 209
imp 922 1474
imp 778 1475
all 1476
all 1477
all 1478
spec 806 1 807
spec 1479 1 1480
spec 1472 1 1481
spec 1467 1 1482
spec 1463 111 1483
mp 759 1484 813
mp 759 1485 813
mp 1422 1459 1486
mp 1383 1420 1487
mp 1341 1381 1488
mp 1288 1339 1489
= 0 1285
= 20 1283
+ 322 980
= 96 1493
+ 1493 0
= 119 1495
imp 88 1496
imp 1494 1497
= 111 8
= 117 11
imp 179 1500
imp 1499 1501
all 1502
= 199 8
+ 199 20
= 1505 11
imp 179 1506
imp 1504 1507
all 1508
all 1509
spec 186 20 226
spec 1510 0 1511
spec 1503 1283 1512
spec 1498 1285 1513
= 0 1493
= 1493 0
+ 1 20
spec 6 20 226
+ 1 972
+ 1 980
= 1520 5
= 980 0
+ 1 971
+ 1 979
= 1524 5
= 979 0
+ 20 1
add0 20
law 1528
+ 20 328
+ 96 344
= 1531 97
= 344 0
add0 1
law 1534
+ 1 327
+ 1 343
= 1537 5
= 343 0
= 343 2
spec 52 111 226
refl 327
law 1542
subst 1540 326 1 1541 1543
subst 1539 758 1 1535 1544
refl 1536
law 1546
subst 1538 327 1 1545 1547
+ 0 343
= 344 1549
refl 328
law 1551
subst 1550 325 1 1242 1552
subst 1533 1536 758 1548 1553
subst 1533 758 1 1535 1554
refl 1530
law 1556
subst 1532 328 1 1555 1557
+ 0 344
= 979 1559
spec 56 20 226
refl 971
law 1562
subst 1560 312 20 1561 1563
subst 1526 1530 1527 1558 1564
subst 1526 1527 20 1529 1565
refl 1523
law 1567
subst 1525 971 20 1566 1568
+ 0 979
= 980 1570
refl 972
law 1572
subst 1571 322 1 1264 1573
subst 1522 1523 1517 1569 1574
subst 1522 1517 20 1518 1575
refl 1519
law 1577
subst 1521 972 20 1576 1578
+ 0 980
= 1493 1580
refl 1283
law 1582
subst 1581 51 1 1275 1583
subst 1516 1519 1517 1579 1584
subst 1516 1517 20 1518 1585
subst 1515 1283 20 1586 1583
mp 1492 1514 1587
+ 311 1289
= 0 1589
= 1589 0
add0 0
law 1592
+ 0 1284
+ 8 1289
= 1595 11
= 1289 0
+ 1 329
+ 1 345
= 1599 5
= 345 0
+ 1 328
+ 1 344
= 1603 5
refl 1602
law 1605
subst 1604 328 1 1555 1606
= 345 1559
refl 329
law 1609
subst 1608 191 1 1253 1610
subst 1601 1602 758 1607 1611
subst 1601 758 1 1535 1612
refl 1598
law 1614
subst 1600 329 1 1613 1615
+ 0 345
= 1289 1617
refl 1284
law 1619
subst 1618 322 1 1264 1620
subst 1597 1598 758 1616 1621
subst 1597 758 1 1535 1622
refl 1594
law 1624
subst 1596 1284 1 1623 1625
+ 0 1289
= 1589 1627
spec 56 0 226
refl 1285
law 1630
subst 1628 55 0 1629 1631
subst 1591 1594 2 1626 1632
subst 1591 2 0 1593 1633
subst 1590 1285 0 1634 1631
mp 1491 1588 1635
subst 1186 1286 973 1490 1636
mp 1182 1282 1637
subst 967 974 676 1181 1638
mp 942 966 1639
+ 54 111
= 1641 0
+ 325 677
+ 191 1643
+ 322 1644
+ 51 1645
+ 313 327
+ 191 1647
+ 322 1648
+ 51 1649
+ 1646 1650
+ 1645 1649
= 1652 680
+ 326 689
+ 325 1654
+ 191 1655
+ 314 343
+ 325 1657
+ 191 1658
+ 1656 1659
= 1660 692
+ 51 1656
+ 51 1659
+ 1662 1663
= 1664 696
imp 1661 1665
imp 759 1666
+ 342 705
+ 326 1668
+ 325 1669
+ 337 363
+ 326 1671
+ 325 1672
+ 1670 1673
= 1674 8
+ 51 1670
+ 51 1673
+ 1676 1677
= 1678 773
imp 1675 1679
imp 759 1680
all 1681
+ 362 722
+ 342 1683
+ 326 1684
+ 357 384
+ 342 1686
+ 326 1687
+ 1685 1688
= 1689 8
+ 51 1685
+ 51 1688
+ 1691 1692
= 1693 209
imp 1690 1694
imp 778 1695
all 1696
all 1697
+ 1319 54
+ 383 1699
+ 362 1700
+ 342 1701
+ 1702 96
= 1703 8
+ 51 1702
+ 1705 407
= 1706 209
imp 1704 1707
imp 778 1708
all 1709
all 1710
all 1711
spec 806 1645 807
spec 1712 1649 1713
spec 1698 1 1714
spec 1682 680 1715
spec 1667 0 1716
mp 759 1717 813
+ 1644 1648
= 1719 679
+ 1655 1658
= 1721 691
+ 51 1655
+ 51 1658
+ 1723 1724
= 1725 763
imp 1722 1726
imp 759 1727
+ 1669 1672
= 1729 8
+ 51 1669
+ 51 1672
+ 1731 1732
= 1733 773
imp 1730 1734
imp 759 1735
all 1736
+ 1684 1687
= 1738 8
+ 51 1684
+ 51 1687
+ 1740 1741
= 1742 209
imp 1739 1743
imp 778 1744
all 1745
all 1746
+ 1701 96
= 1748 8
+ 51 1701
+ 1750 407
= 1751 209
imp 1749 1752
imp 778 1753
all 1754
all 1755
all 1756
spec 806 1644 807
spec 1757 1648 1758
spec 1747 1 1759
spec 1737 679 1760
spec 1728 8 1761
mp 759 1762 813
+ 1643 1647
= 1764 678
+ 1654 1657
= 1766 690
+ 51 1654
+ 51 1657
+ 1768 1769
= 1770 820
imp 1767 1771
imp 759 1772
+ 1668 1671
= 1774 8
+ 51 1668
+ 51 1671
+ 1776 1777
= 1778 773
imp 1775 1779
imp 759 1780
all 1781
+ 1683 1686
= 1783 8
+ 51 1683
+ 51 1686
+ 1785 1786
= 1787 209
imp 1784 1788
imp 778 1789
all 1790
all 1791
+ 1700 96
= 1793 8
+ 51 1700
+ 1795 407
= 1796 209
imp 1794 1797
imp 778 1798
all 1799
all 1800
all 1801
spec 806 1643 807
spec 1802 1647 1803
spec 1792 1 1804
spec 1782 678 1805
spec 1773 20 1806
mp 759 1807 813
+ 677 327
= 1809 677
+ 689 343
= 1811 689
+ 51 689
+ 55 343
+ 1813 1814
= 1815 865
imp 1812 1816
imp 447 1817
+ 705 363
= 1819 8
+ 51 705
+ 55 363
+ 1821 1822
= 1823 372
imp 1820 1824
imp 447 1825
all 1826
+ 722 384
= 1828 8
+ 51 722
+ 55 384
+ 1830 1831
= 1832 209
imp 1829 1833
imp 466 1834
all 1835
all 1836
+ 1699 96
= 1838 8
+ 51 1699
+ 1840 480
= 1841 209
imp 1839 1842
imp 466 1843
all 1844
all 1845
all 1846
spec 496 677 509
spec 1847 327 1848
spec 1837 54 1849
spec 1827 677 1850
spec 1818 96 1851
mp 447 1852 515
+ 906 608
= 1854 906
imp 336 1855
imp 759 1856
= 1854 773
imp 613 1858
imp 759 1859
all 1860
= 1854 209
imp 613 1862
imp 778 1863
all 1864
all 1865
+ 906 407
= 1867 209
imp 624 1868
imp 778 1869
all 1870
all 1871
all 1872
spec 806 54 807
spec 1873 1 1874
spec 1866 1 1875
spec 1861 54 1876
spec 1857 111 1877
mp 759 1878 813
mp 336 1879 442
mp 1810 1853 1880
mp 1765 1808 1881
mp 1720 1763 1882
mp 1653 1718 1883
= 96 1650
= 54 1646
+ 322 1656
= 54 1887
= 111 0
+ 1887 0
= 1641 1890
imp 1889 1891
imp 1888 1892
= 54 8
= 199 0
= 424 11
imp 1895 1896
imp 1894 1897
all 1898
+ 54 20
= 1900 11
imp 179 1901
imp 1894 1902
all 1903
all 1904
spec 186 54 226
spec 1905 96 1906
spec 1899 1646 1907
spec 1893 1650 1908
= 54 1645
= 54 0
+ 322 0
= 54 1912
imp 1911 1913
spec 196 0 226
spec 195 54 1915
spec 1914 1645 1916
= 54 1644
= 54 192
imp 1911 1919
+ 325 0
= 8 1921
imp 88 1922
all 1923
spec 196 8 226
spec 1924 54 1925
spec 1920 1644 1926
= 54 1643
= 54 1921
imp 1911 1929
+ 326 0
= 8 1931
imp 88 1932
all 1933
spec 196 20 226
spec 1934 54 1935
spec 1930 1643 1936
= 54 677
= 54 1931
imp 1911 1939
+ 342 0
= 8 1941
imp 88 1942
all 1943
spec 196 96 226
spec 1944 54 1945
spec 1940 677 1946
= 54 54
= 54 1941
imp 1911 1949
+ 362 0
= 8 1951
imp 88 1952
all 1953
spec 196 111 226
spec 1954 54 1955
spec 1950 54 1956
refl 54
law 1958
mp 1948 1957 1959
mp 1938 1947 1960
mp 1928 1937 1961
mp 1918 1927 1962
mp 1910 1917 1963
mp 1886 1909 1964
+ 322 1659
= 0 1966
= 1966 0
spec 6 96 226
+ 1 1649
+ 1 1659
= 1971 5
= 1659 0
+ 1 1648
+ 1 1658
= 1975 5
= 1658 0
+ 1 1647
+ 1 1657
= 1979 5
= 1657 0
+ 96 1
add0 96
law 1983
+ 96 327
+ 111 343
= 1986 112
refl 1985
law 1988
subst 1987 327 1 1545 1989
= 1657 1549
spec 56 96 226
refl 1647
law 1993
subst 1991 313 96 1992 1994
subst 1981 1985 1982 1990 1995
subst 1981 1982 96 1984 1996
refl 1978
law 1998
subst 1980 1647 96 1997 1999
+ 0 1657
= 1658 2001
refl 1648
law 2003
subst 2002 191 1 1253 2004
subst 1977 1978 921 2000 2005
subst 1977 921 96 1969 2006
refl 1974
law 2008
subst 1976 1648 96 2007 2009
+ 0 1658
= 1659 2011
refl 1649
law 2013
subst 2012 322 1 1264 2014
subst 1973 1974 921 2010 2015
subst 1973 921 96 1969 2016
refl 1970
law 2018
subst 1972 1649 96 2017 2019
+ 0 1659
= 1966 2021
refl 1650
law 2023
subst 2022 51 1 1275 2024
subst 1968 1970 921 2020 2025
subst 1968 921 96 1969 2026
subst 1967 1650 96 2027 2024
mp 1885 1965 2028
subst 1642 1651 681 1884 2029
spec 189 96 226
subst 945 623 681 2030 2031
mp 941 1640 2032
subst 671 682 324 940 2033
mp 644 670 2034
+ 322 346
= 0 2036
= 2036 0
+ 1 8
spec 6 8 226
+ 1 330
+ 1 346
= 2042 5
= 346 0
+ 8 1
add0 8
law 2046
+ 8 329
+ 20 345
= 2049 28
refl 2048
law 2051
subst 2050 329 1 1613 2052
= 346 1617
spec 56 8 226
refl 330
law 2056
subst 2054 311 8 2055 2057
subst 2044 2048 2045 2053 2058
subst 2044 2045 8 2047 2059
refl 2041
law 2061
subst 2043 330 8 2060 2062
+ 0 346
= 2036 2064
refl 331
law 2066
subst 2065 51 1 1275 2067
subst 2038 2041 2039 2063 2068
subst 2038 2039 8 2040 2069
subst 2037 331 8 2070 2067
mp 643 2035 2071
subst 321 332 319 642 2072
refl 301
law 2074
subst 320 301 319 2073 2075
+ 51 1284
+ 319 2077
+ 318 1284
= 2079 318
+ 348 1289
= 2081 348
+ 51 1289
+ 353 2083
= 2084 353
imp 2082 2085
imp 336 2086
+ 313 360
+ 2088 1298
= 2089 8
+ 55 2088
+ 51 1298
+ 2091 2092
= 2093 372
imp 2090 2094
imp 336 2095
all 2096
+ 314 381
+ 2098 1308
= 2099 8
+ 55 2098
+ 51 1308
+ 2101 2102
= 2103 209
imp 2100 2104
imp 377 2105
all 2106
all 2107
+ 337 402
+ 2109 96
= 2110 8
+ 55 2109
+ 2112 407
= 2113 209
imp 2111 2114
imp 377 2115
all 2116
all 2117
all 2118
spec 423 318 436
spec 2119 1284 2120
spec 2108 54 2121
spec 2097 318 2122
spec 2087 0 2123
mp 336 2124 442
+ 453 1344
= 2126 453
imp 449 2127
imp 336 2128
+ 55 360
+ 2130 1351
= 2131 372
imp 458 2132
imp 336 2133
all 2134
+ 55 381
+ 2136 1359
= 2137 209
imp 468 2138
imp 377 2139
all 2140
all 2141
+ 55 402
+ 2143 407
= 2144 209
imp 478 2145
imp 377 2146
all 2147
all 2148
all 2149
spec 423 317 436
spec 2150 329 2151
spec 2142 54 2152
spec 2135 317 2153
spec 2129 8 2154
mp 336 2155 442
mp 445 2156 640
mp 2080 2125 2157
= 1 2077
= 302 319
+ 311 348
= 232 2161
= 1 0
+ 2161 0
= 309 2164
imp 2163 2165
imp 2162 2166
= 259 8
+ 259 1
= 2169 11
imp 2163 2170
imp 2168 2171
all 2172
= 285 8
+ 285 20
= 2175 11
imp 179 2176
imp 2174 2177
all 2178
all 2179
spec 186 302 226
spec 2180 1 2181
spec 2173 319 2182
spec 2167 2077 2183
= 232 0
+ 54 240
+ 54 231
= 2187 0
+ 313 672
+ 312 2189
+ 311 2190
+ 55 2191
+ 1646 2192
+ 1645 2191
= 2194 318
+ 314 685
+ 313 2196
+ 312 2197
+ 1656 2198
= 2199 348
+ 55 2198
+ 1662 2201
= 2202 353
imp 2200 2203
imp 447 2204
+ 337 701
+ 314 2206
+ 313 2207
+ 1670 2208
= 2209 8
+ 55 2208
+ 1676 2211
= 2212 372
imp 2210 2213
imp 447 2214
all 2215
+ 357 718
+ 337 2217
+ 314 2218
+ 1685 2219
= 2220 8
+ 55 2219
+ 1691 2222
= 2223 209
imp 2221 2224
imp 466 2225
all 2226
all 2227
+ 1705 480
= 2229 209
imp 1704 2230
imp 466 2231
all 2232
all 2233
all 2234
spec 496 1645 509
spec 2235 2191 2236
spec 2228 54 2237
spec 2216 318 2238
spec 2205 0 2239
mp 447 2240 515
+ 1644 2190
= 2242 317
+ 1655 2197
= 2244 340
+ 55 2197
+ 1723 2246
= 2247 453
imp 2245 2248
imp 447 2249
+ 1669 2207
= 2251 8
+ 55 2207
+ 1731 2253
= 2254 372
imp 2252 2255
imp 447 2256
all 2257
+ 1684 2218
= 2259 8
+ 55 2218
+ 1740 2261
= 2262 209
imp 2260 2263
imp 466 2264
all 2265
all 2266
+ 1750 480
= 2268 209
imp 1749 2269
imp 466 2270
all 2271
all 2272
all 2273
spec 496 1644 509
spec 2274 2190 2275
spec 2267 54 2276
spec 2258 317 2277
spec 2250 8 2278
mp 447 2279 515
+ 1643 2189
= 2281 316
+ 1654 2196
= 2283 339
+ 55 2196
+ 1768 2285
= 2286 521
imp 2284 2287
imp 447 2288
+ 1668 2206
= 2290 8
+ 55 2206
+ 1776 2292
= 2293 372
imp 2291 2294
imp 447 2295
all 2296
+ 1683 2217
= 2298 8
+ 55 2217
+ 1785 2300
= 2301 209
imp 2299 2302
imp 466 2303
all 2304
all 2305
+ 1795 480
= 2307 209
imp 1794 2308
imp 466 2309
all 2310
all 2311
all 2312
spec 496 1643 509
spec 2313 2189 2314
spec 2306 54 2315
spec 2297 316 2316
spec 2289 20 2317
mp 447 2318 515
+ 677 672
= 2320 315
+ 689 685
= 2322 338
+ 55 685
+ 1813 2324
= 2325 566
imp 2323 2326
imp 447 2327
+ 705 701
= 2329 8
+ 55 701
+ 1821 2331
= 2332 372
imp 2330 2333
imp 447 2334
all 2335
+ 722 718
= 2337 8
+ 55 718
+ 1830 2339
= 2340 209
imp 2338 2341
imp 466 2342
all 2343
all 2344
spec 1847 672 1848
spec 2345 54 2346
spec 2336 315 2347
spec 2328 96 2348
mp 447 2349 515
+ 906 905
= 2351 607
imp 336 2352
imp 447 2353
= 2351 372
imp 613 2355
imp 447 2356
all 2357
= 2351 209
imp 613 2359
imp 466 2360
all 2361
all 2362
+ 906 480
= 2364 209
imp 624 2365
imp 466 2366
all 2367
all 2368
all 2369
spec 496 54 509
spec 2370 1 2371
spec 2363 54 2372
spec 2358 54 2373
spec 2354 111 2374
mp 447 2375 515
mp 336 2376 442
mp 2321 2350 2377
mp 2282 2319 2378
mp 2243 2280 2379
mp 2195 2241 2380
= 240 2192
= 231 0
= 2187 1890
imp 2383 2384
imp 1888 2385
= 258 0
+ 54 258
= 2388 11
imp 2387 2389
imp 1894 2390
all 2391
spec 1905 240 1906
spec 2392 1646 2393
spec 2386 2192 2394
mp 1886 2395 1964
+ 51 2191
+ 2397 1285
+ 2191 1284
= 2399 2191
+ 2198 1289
= 2401 2198
+ 51 2198
+ 2403 1293
= 2404 2201
imp 2402 2405
imp 447 2406
+ 2208 1298
= 2408 8
+ 51 2208
+ 2410 1302
= 2411 372
imp 2409 2412
imp 447 2413
all 2414
+ 2219 1308
= 2416 8
+ 51 2219
+ 2418 1312
= 2419 209
imp 2417 2420
imp 466 2421
all 2422
all 2423
+ 378 736
+ 357 2425
+ 337 2426
+ 2427 96
= 2428 8
+ 51 2427
+ 2430 480
= 2431 209
imp 2429 2432
imp 466 2433
all 2434
all 2435
all 2436
spec 496 2191 509
spec 2437 1284 2438
spec 2424 54 2439
spec 2415 2191 2440
spec 2407 0 2441
mp 447 2442 515
+ 2190 329
= 2444 2190
+ 2197 345
= 2446 2197
+ 2246 1344
= 2448 2246
imp 2447 2449
imp 336 2450
+ 2207 365
= 2452 8
+ 2253 1351
= 2454 372
imp 2453 2455
imp 336 2456
all 2457
+ 2218 386
= 2459 8
+ 2261 1359
= 2461 209
imp 2460 2462
imp 377 2463
all 2464
all 2465
+ 2426 96
= 2467 8
+ 55 2426
+ 2469 407
= 2470 209
imp 2468 2471
imp 377 2472
all 2473
all 2474
all 2475
spec 423 2190 436
spec 2476 329 2477
spec 2466 54 2478
spec 2458 2190 2479
spec 2451 8 2480
mp 336 2481 442
+ 2189 328
= 2483 2189
+ 2196 344
= 2485 2196
+ 2285 522
= 2487 2285
imp 2486 2488
imp 336 2489
+ 2206 364
= 2491 8
+ 2292 530
= 2493 372
imp 2492 2494
imp 336 2495
all 2496
+ 2217 385
= 2498 8
+ 2300 539
= 2500 209
imp 2499 2501
imp 377 2502
all 2503
all 2504
+ 2425 96
= 2506 8
+ 55 2425
+ 2508 407
= 2509 209
imp 2507 2510
imp 377 2511
all 2512
all 2513
all 2514
spec 423 2189 436
spec 2515 328 2516
spec 2505 54 2517
spec 2497 2189 2518
spec 2490 20 2519
mp 336 2520 442
+ 2324 567
= 2522 2324
imp 1125 2523
imp 336 2524
+ 2331 575
= 2526 372
imp 1131 2527
imp 336 2528
all 2529
+ 2339 584
= 2531 209
imp 1138 2532
imp 377 2533
all 2534
all 2535
+ 55 736
+ 2537 407
= 2538 209
imp 890 2539
imp 377 2540
all 2541
all 2542
all 2543
spec 423 672 436
spec 2544 327 2545
spec 2536 54 2546
spec 2530 672 2547
spec 2525 96 2548
mp 336 2549 442
mp 1123 2550 1177
mp 2484 2521 2551
mp 2445 2482 2552
mp 2400 2443 2553
= 239 2397
+ 322 2198
= 230 2556
+ 2556 0
= 231 2558
imp 88 2559
imp 2557 2560
= 257 8
= 258 11
imp 179 2563
imp 2562 2564
all 2565
= 283 8
+ 283 20
= 2568 11
imp 179 2569
imp 2567 2570
all 2571
all 2572
spec 186 239 226
spec 2573 0 2574
spec 2566 2397 2575
spec 2561 1285 2576
= 230 0
+ 191 2189
+ 311 2579
+ 51 2580
+ 2581 1283
+ 2580 972
= 2583 2191
+ 325 2196
+ 312 2585
+ 2586 980
= 2587 2198
+ 51 2586
+ 2589 1292
= 2590 2403
imp 2588 2591
imp 759 2592
+ 326 2206
+ 313 2594
+ 2595 992
= 2596 8
+ 51 2595
+ 2598 1301
= 2599 773
imp 2597 2600
imp 759 2601
all 2602
+ 342 2217
+ 314 2604
+ 2605 1005
= 2606 8
+ 51 2605
+ 2608 1311
= 2609 209
imp 2607 2610
imp 778 2611
all 2612
all 2613
+ 362 2425
+ 337 2615
+ 2616 96
= 2617 8
+ 51 2616
+ 2619 407
= 2620 209
imp 2618 2621
imp 778 2622
all 2623
all 2624
all 2625
spec 806 2580 807
spec 2626 972 2627
spec 2614 1 2628
spec 2603 2191 2629
spec 2593 0 2630
mp 759 2631 813
+ 2579 971
= 2633 2190
+ 2585 979
= 2635 2197
+ 55 2585
+ 2637 1039
= 2638 2246
imp 2636 2639
imp 336 2640
+ 2594 991
= 2642 8
+ 55 2594
+ 2644 1047
= 2645 372
imp 2643 2646
imp 336 2647
all 2648
+ 2604 1004
= 2650 8
+ 55 2604
+ 2652 1056
= 2653 209
imp 2651 2654
imp 377 2655
all 2656
all 2657
+ 2615 96
= 2659 8
+ 55 2615
+ 2661 407
= 2662 209
imp 2660 2663
imp 377 2664
all 2665
all 2666
all 2667
spec 423 2579 436
spec 2668 971 2669
spec 2658 54 2670
spec 2649 2190 2671
spec 2641 8 2672
mp 336 2673 442
+ 51 2196
+ 2675 1084
= 2676 2285
imp 2486 2677
imp 447 2678
+ 51 2206
+ 2680 1092
= 2681 372
imp 2492 2682
imp 447 2683
all 2684
+ 51 2217
+ 2686 1101
= 2687 209
imp 2499 2688
imp 466 2689
all 2690
all 2691
+ 51 2425
+ 2693 480
= 2694 209
imp 2507 2695
imp 466 2696
all 2697
all 2698
all 2699
spec 496 2189 509
spec 2700 328 2701
spec 2692 54 2702
spec 2685 2189 2703
spec 2679 20 2704
mp 447 2705 515
mp 2484 2706 2551
mp 2634 2674 2707
mp 2584 2632 2708
= 238 2581
+ 322 2586
= 229 2711
+ 2711 0
= 230 2713
imp 652 2714
imp 2712 2715
= 256 8
= 257 11
imp 1889 2718
imp 2717 2719
all 2720
= 282 8
+ 282 20
= 2723 11
imp 179 2724
imp 2722 2725
all 2726
all 2727
spec 186 238 226
spec 2728 20 2729
spec 2721 2581 2730
spec 2716 1283 2731
= 229 0
+ 311 1648
+ 51 2734
+ 2735 970
+ 2734 969
= 2737 2580
+ 312 1658
+ 2739 978
= 2740 2586
+ 51 2739
+ 2742 983
= 2743 2589
imp 2741 2744
imp 759 2745
+ 313 1672
+ 2747 990
= 2748 8
+ 51 2747
+ 2750 995
= 2751 773
imp 2749 2752
imp 759 2753
all 2754
+ 314 1687
+ 2756 1003
= 2757 8
+ 51 2756
+ 2759 1008
= 2760 209
imp 2758 2761
imp 778 2762
all 2763
all 2764
+ 378 1320
+ 362 2766
+ 337 2767
+ 2768 96
= 2769 8
+ 51 2768
+ 2771 407
= 2772 209
imp 2770 2773
imp 778 2774
all 2775
all 2776
all 2777
spec 806 2734 807
spec 2778 969 2779
spec 2765 1 2780
spec 2755 2580 2781
spec 2746 0 2782
mp 759 2783 813
+ 1648 968
= 2785 2579
+ 1658 977
= 2787 2585
+ 55 1658
+ 2789 1038
= 2790 2637
imp 2788 2791
imp 336 2792
+ 1672 989
= 2794 8
+ 55 1672
+ 2796 1046
= 2797 372
imp 2795 2798
imp 336 2799
all 2800
+ 1687 1002
= 2802 8
+ 55 1687
+ 2804 1055
= 2805 209
imp 2803 2806
imp 377 2807
all 2808
all 2809
+ 2767 96
= 2811 8
+ 55 2767
+ 2813 407
= 2814 209
imp 2812 2815
imp 377 2816
all 2817
all 2818
all 2819
spec 423 1648 436
spec 2820 968 2821
spec 2810 54 2822
spec 2801 2579 2823
spec 2793 8 2824
mp 336 2825 442
+ 1647 673
= 2827 2189
+ 1657 686
= 2829 2196
+ 1769 1083
= 2831 2675
imp 2830 2832
imp 759 2833
+ 1671 702
= 2835 8
+ 1777 1091
= 2837 773
imp 2836 2838
imp 759 2839
all 2840
+ 1686 719
= 2842 8
+ 1786 1100
= 2844 209
imp 2843 2845
imp 778 2846
all 2847
all 2848
+ 2766 96
= 2850 8
+ 51 2766
+ 2852 407
= 2853 209
imp 2851 2854
imp 778 2855
all 2856
all 2857
all 2858
spec 806 1647 807
spec 2859 673 2860
spec 2849 1 2861
spec 2841 2189 2862
spec 2834 20 2863
mp 759 2864 813
+ 327 672
= 2866 672
+ 343 685
= 2868 685
+ 1814 864
= 2870 2324
imp 2869 2871
imp 336 2872
+ 363 701
= 2874 8
+ 1822 872
= 2876 372
imp 2875 2877
imp 336 2878
all 2879
+ 384 718
= 2881 8
+ 1831 881
= 2883 209
imp 2882 2884
imp 377 2885
all 2886
all 2887
+ 55 1320
+ 2889 407
= 2890 209
imp 1445 2891
imp 377 2892
all 2893
all 2894
all 2895
spec 423 327 436
spec 2896 672 2897
spec 2888 54 2898
spec 2880 672 2899
spec 2873 96 2900
mp 336 2901 442
+ 608 905
= 2903 905
imp 759 2904
imp 447 2905
= 2903 372
imp 1162 2907
imp 447 2908
all 2909
= 2903 209
imp 1162 2911
imp 466 2912
all 2913
all 2914
+ 608 480
= 2916 209
imp 922 2917
imp 466 2918
all 2919
all 2920
all 2921
spec 496 1 509
spec 2922 1 2923
spec 2915 54 2924
spec 2910 1 2925
spec 2906 111 2926
mp 447 2927 515
mp 759 2928 813
mp 2867 2902 2929
mp 2828 2865 2930
mp 2786 2826 2931
mp 2738 2784 2932
= 119 2735
+ 322 2739
= 117 2935
+ 2935 0
= 229 2937
imp 1895 2938
imp 2936 2939
= 255 8
= 198 0
= 256 11
imp 2942 2943
imp 2941 2944
all 2945
= 280 8
+ 280 20
= 2948 11
imp 179 2949
imp 2947 2950
all 2951
all 2952
spec 186 119 226
spec 2953 111 2954
spec 2946 2735 2955
spec 2940 970 2956
+ 1650 331
+ 1649 330
= 2959 2734
+ 1659 346
= 2961 2739
+ 1663 351
= 2963 2742
imp 2962 2964
imp 759 2965
+ 1673 366
= 2967 8
+ 1677 370
= 2969 773
imp 2968 2970
imp 759 2971
all 2972
+ 1688 387
= 2974 8
+ 1692 391
= 2976 209
imp 2975 2977
imp 778 2978
all 2979
all 2980
+ 342 2767
+ 2982 96
= 2983 8
+ 51 2982
+ 2985 407
= 2986 209
imp 2984 2987
imp 778 2988
all 2989
all 2990
all 2991
spec 806 1649 807
spec 2992 330 2993
spec 2981 1 2994
spec 2973 2734 2995
spec 2966 0 2996
mp 759 2997 813
+ 1648 329
= 2999 1648
+ 1658 345
= 3001 1658
+ 1724 451
= 3003 2789
imp 3002 3004
imp 447 3005
+ 1672 365
= 3007 8
+ 1732 460
= 3009 372
imp 3008 3010
imp 447 3011
all 3012
+ 1687 386
= 3014 8
+ 1741 470
= 3016 209
imp 3015 3017
imp 466 3018
all 3019
all 3020
+ 51 2767
+ 3022 480
= 3023 209
imp 2812 3024
imp 466 3025
all 3026
all 3027
all 3028
spec 496 1648 509
spec 3029 329 3030
spec 3021 54 3031
spec 3013 1648 3032
spec 3006 8 3033
mp 447 3034 515
+ 1647 328
= 3036 1647
+ 1657 344
= 3038 1657
+ 1769 522
= 3040 1769
imp 3039 3041
imp 759 3042
+ 1671 364
= 3044 8
+ 1777 530
= 3046 773
imp 3045 3047
imp 759 3048
all 3049
+ 1686 385
= 3051 8
+ 1786 539
= 3053 209
imp 3052 3054
imp 778 3055
all 3056
all 3057
spec 2859 328 2860
spec 3058 1 3059
spec 3050 1647 3060
spec 3043 20 3061
mp 759 3062 813
+ 1814 567
= 3064 1814
imp 1424 3065
imp 336 3066
+ 1822 575
= 3068 372
imp 1430 3069
imp 336 3070
all 3071
+ 1831 584
= 3073 209
imp 1437 3074
imp 377 3075
all 3076
all 3077
spec 2896 327 2897
spec 3078 54 3079
spec 3072 327 3080
spec 3067 96 3081
mp 336 3082 442
mp 1422 3083 1486
mp 3037 3063 3084
mp 3000 3035 3085
mp 2960 2998 3086
= 111 1966
+ 1966 0
= 117 3089
imp 179 3090
imp 3088 3091
= 255 11
imp 652 3093
imp 1504 3094
all 3095
+ 198 20
= 3097 11
imp 179 3098
imp 1191 3099
all 3100
all 3101
spec 186 96 226
spec 3102 8 3103
spec 3096 1650 3104
spec 3092 331 3105
mp 1885 3106 2028
mp 643 3107 2071
subst 1192 2958 2735 3087 3108
mp 2934 2957 3109
mp 1183 3110 1281
subst 2733 2736 2581 2933 3111
mp 2710 2732 3112
mp 1492 3113 1587
subst 2578 2582 2397 2709 3114
mp 2555 2577 3115
mp 1491 3116 1635
subst 2383 2398 2192 2554 3117
mp 2382 2396 3118
subst 2188 2193 319 2381 3119
spec 189 240 226
subst 2185 2186 319 3120 3121
mp 2160 2184 3122
= 1 1284
= 1 1912
imp 2163 3125
spec 195 1 1915
spec 3126 1284 3127
= 1 329
= 1 192
imp 2163 3130
spec 1924 1 1925
spec 3131 329 3132
= 1 328
= 1 1921
imp 2163 3135
spec 1934 1 1935
spec 3136 328 3137
= 1 327
= 1 1931
imp 2163 3140
spec 1944 1 1945
spec 3141 327 3142
= 1 1
= 1 1941
imp 2163 3145
spec 1954 1 1955
spec 3146 1 3147
refl 1
law 3149
mp 3144 3148 3150
mp 3139 3143 3151
mp 3134 3138 3152
mp 3129 3133 3153
mp 3124 3128 3154
mp 2159 3123 3155
subst 310 2078 319 2158 3156
subst 310 319 301 2076 3157
mp 307 308 3158
intro 3159
mp 254 305 3160
+ 244 0
= 3162 230
imp 3163 83
all 3164
imp 3165 83
+ 263 0
= 3167 257
imp 3168 83
all 3169
imp 3170 83
+ 257 8
= 269 3172
imp 3173 83
all 3174
imp 3175 83
imp 105 3176
imp 3171 3177
+ 659 0
= 3179 283
imp 3180 83
all 3181
imp 3182 83
+ 661 0
+ 283 8
= 3184 3185
imp 3186 83
all 3187
imp 3188 83
imp 92 3189
imp 3183 3190
all 3191
+ 398 280
s 281
+ 3193 3194
+ 3195 0
= 3196 96
imp 3197 83
all 3198
imp 3199 83
+ 3195 20
+ 3201 0
= 3202 119
imp 3203 83
all 3204
imp 3205 83
imp 92 3206
imp 3200 3207
all 3208
all 3209
spec 128 300 226
spec 3210 239 3211
spec 3192 8 3212
spec 3178 0 3213
+ 243 0
= 3215 96
imp 3216 83
all 3217
imp 3218 83
+ 242 0
= 3220 229
imp 3221 83
all 3222
imp 3223 83
+ 261 0
= 3225 256
imp 3226 83
all 3227
imp 3228 83
+ 262 0
= 3230 8
imp 3231 83
all 3232
imp 3233 83
+ 256 8
= 3167 3235
imp 3236 83
all 3237
imp 3238 83
imp 3234 3239
imp 3229 3240
+ 657 0
= 3242 282
imp 3243 83
all 3244
imp 3245 83
+ 957 0
+ 282 8
= 3247 3248
imp 3249 83
all 3250
imp 3251 83
imp 92 3252
imp 3246 3253
all 3254
+ 3193 0
= 3256 96
imp 3257 83
all 3258
imp 3259 83
+ 3193 20
+ 3261 0
= 3262 119
imp 3263 83
all 3264
imp 3265 83
imp 92 3266
imp 3260 3267
all 3268
all 3269
spec 128 298 226
spec 3270 238 3271
spec 3255 299 3272
spec 3241 20 3273
+ 119 0
= 3275 199
imp 3276 83
all 3277
imp 3278 83
+ 199 0
= 3280 117
imp 3281 83
all 3282
imp 3283 83
+ 198 0
= 3285 255
imp 3286 83
all 3287
imp 3288 83
= 118 8
imp 3290 83
all 3291
imp 3292 83
+ 255 8
= 3225 3294
imp 3295 83
all 3296
imp 3297 83
imp 3293 3298
imp 3289 3299
+ 281 0
= 3301 280
imp 3302 83
all 3303
imp 3304 83
+ 1198 0
+ 280 8
= 3306 3307
imp 3308 83
all 3309
imp 3310 83
imp 92 3311
imp 3305 3312
all 3313
+ 398 0
= 3315 96
imp 3316 83
all 3317
imp 3318 83
+ 398 20
+ 3320 0
= 3321 119
imp 3322 83
all 3323
imp 3324 83
imp 92 3325
imp 3319 3326
all 3327
all 3328
spec 128 111 226
spec 3329 119 3330
spec 3314 28 3331
spec 3300 111 3332
= 111 119
= 3285 8
imp 3335 83
all 3336
imp 3337 83
imp 1895 3338
spec 94 111 226
spec 3339 119 3340
= 0 117
refl 119
law 3343
subst 3342 119 111 226 3344
mp 3334 3341 3345
mp 3284 3333 3346
= 28 111
imp 1186 3293
spec 94 28 226
spec 3349 111 3350
mp 3348 3351 226
mp 3279 3347 3352
mp 3224 3274 3353
mp 3219 3354 226
mp 3166 3214 3355
mp 92 3356 226
mp 250 3161 3357
mp 237 241 3358
intro 3359
mp 154 228 3360
intro 3361
intro 3362
intro 3363
gen 3364
gen 3365
gen 3366
gen 3367
gen 3368
intro 3369
* 281 8
+ 3371 199
* 198 8
+ 3373 111
+ 3372 3374
= 3375 0
* 200 0
+ 3377 202
+ 281 198
* 3379 8
+ 199 111
+ 3380 3381
= 3382 0
+ 70 202
* 96 8
+ 3385 3381
+ 3385 0
= 3386 3387
refl 3384
law 3389
subst 3388 202 8 226 3390
+ 64 3381
= 3382 3392
refl 3378
law 3394
subst 3393 200 20 226 3395
subst 3383 3384 209 3391 3396
* 0 199
* 0 198
+ 96 111
+ 3399 3400
+ 3398 3401
= 0 3382
+ 3398 3399
+ 3404 3400
* 8 198
* 8 281
+ 3406 3407
+ 3408 0
+ 3407 0
+ 3406 3410
= 3409 3411
* 20 281
+ 3413 8
+ 3414 0
+ 3413 11
= 3415 3416
all 3417
spec 26 3398 226
spec 3418 3399 3419
spec 3412 3400 3420
+ 3404 202
+ 3408 3381
= 3423 3409
+ 0 199
= 3280 3425
spec 18 111 226
spec 3426 96 3427
refl 3422
law 3429
subst 3424 202 3400 3428 3430
+ 0 3381
= 3382 3432
= 3380 0
+ 199 198
* 3435 0
+ 198 281
* 3437 8
= 3438 0
+ 206 204
+ 3373 3371
= 3441 0
+ 3398 204
+ 3406 3371
+ 3406 0
= 3444 3445
* 281 0
* 0 281
= 3447 3448
spec 66 198 226
spec 3449 0 3450
refl 3443
law 3452
subst 3446 204 3399 3451 3453
+ 0 3371
= 3441 3455
= 204 3399
spec 66 199 226
spec 3457 0 3458
refl 3440
law 3460
subst 3456 206 3398 3459 3461
subst 3442 3443 3404 3454 3462
* 3437 0
+ 204 3447
= 3464 3465
+ 281 8
* 3467 0
+ 3447 59
= 3468 3469
all 3470
spec 80 199 226
spec 3471 198 3472
spec 3466 0 3473
subst 3439 3440 3404 3463 3474
= 3380 64
+ 0 281
= 3301 3477
spec 18 198 226
spec 3478 199 3479
refl 3377
law 3481
subst 3476 200 3435 3480 3482
subst 3434 3436 3404 3475 3483
subst 3433 3377 3404 3484 3395
subst 3383 3422 3405 3431 3485
subst 3383 3405 3402 3421 3486
subst 3403 3378 3402 3487 3395
+ 3399 111
+ 3398 96
+ 3489 3490
+ 3407 199
+ 3406 111
+ 3492 3493
= 3494 0
+ 3398 3400
+ 3399 3496
+ 3407 3445
= 3498 3411
* 20 398
+ 3500 11
+ 3500 0
+ 8 3502
= 3501 3503
all 3504
spec 37 3399 226
spec 3505 3398 3506
spec 3499 3400 3507
+ 111 3490
+ 3399 3509
+ 199 3493
+ 3407 3511
= 3512 3410
= 3511 0
+ 3398 202
+ 3406 3381
= 3516 3445
refl 3515
law 3518
subst 3517 202 3400 3428 3519
+ 199 3445
+ 3406 3280
= 3521 3522
+ 198 11
+ 8 3285
= 3524 3525
all 3526
spec 37 111 226
spec 3527 3398 3528
spec 3523 96 3529
subst 3514 3515 3496 3520 3530
refl 3510
law 3532
subst 3513 3509 3496 3531 3533
+ 3492 0
+ 3407 3280
= 3535 3536
+ 3500 8
+ 3538 0
= 3539 3501
all 3540
spec 26 3399 226
spec 3541 111 3542
spec 3537 3490 3543
subst 3495 3510 3497 3534 3544
subst 3495 3497 3402 3508 3545
+ 3489 207
+ 3492 3374
= 3548 3535
+ 0 111
= 3374 3550
refl 207
law 3552
subst 3551 206 3398 3459 3553
refl 3547
law 3555
subst 3549 207 3490 3554 3556
+ 0 3374
= 3375 3558
= 3372 3425
refl 205
law 3561
subst 3560 204 3399 3451 3562
refl 208
law 3564
subst 3559 205 3489 3563 3565
subst 3376 3547 3491 3557 3566
subst 3376 3491 3402 3546 3567
subst 3376 3402 3378 3488 3568
subst 3376 3378 209 3397 3569
intro 3570
intro 3571
gen 3572
gen 3573
gen 3574
gen 3575
gen 3576
gen 3577
gen 3578
mp 219 3370 3579
intro 3580
+ 325 8
= 0 3582
= 3582 0
spec 6 0 226
= 3582 16
refl 192
law 3587
subst 3586 191 1 1253 3588
subst 3584 5 0 3585 3589
subst 3583 192 0 3590 3588
subst 179 0 192 3591 226
intro 3592
gen 3593
gen 3594
gen 3595
mp 197 3581 3596
intro 3597
= 9 0
+ 0 54
spec 18 0 226
spec 17 54 3601
+ 8 54
= 0 3603
= 3603 0
s 2
s 2045
= 3607 147
refl 3606
law 3609
subst 3608 2 0 1593 3610
addS 0 1
law 3612
subst 3605 3606 147 3611 3613
refl 3600
law 3615
subst 3604 3600 147 3614 3616
subst 3599 3600 188 3602 3617
gen 3618
mp 190 3598 3619
intro 3620
= 202 0
+ 8 20
+ 20 96
= 3624 28
refl 3623
law 3626
subst 3625 20 0 226 3627
+ 0 96
= 202 3629
refl 180
law 3631
subst 3630 96 8 226 3632
subst 3622 3623 11 3628 3633
intro 3634
intro 3635
gen 3636
gen 3637
gen 3638
gen 3639
mp 187 3621 3640
intro 3641
= 0 8
imp 3643 83
spec 169 0 226
spec 168 8 3645
= 11 96
imp 3647 83
all 3648
imp 3649 83
imp 220 3650
spec 160 8 226
spec 3651 0 3652
mp 154 3653 226
mp 158 3646 3654
imp 179 105
spec 94 8 226
spec 3656 0 3657
refl 0
law 3659
subst 3643 0 8 226 3660
mp 88 3658 3661
mp 92 226 3662
intro 3663
mp 3644 3655 3664
intro 3665
gen 3666
gen 3667
mp 177 3642 3668
intro 3669
+ 299 0
= 3671 20
imp 3672 83
all 3673
imp 3674 83
spec 152 0 226
mp 146 3676 226
spec 3217 0 226
+ 243 8
= 3679 0
= 0 96
subst 3342 119 20 226 3344
refl 20
law 3683
subst 3681 20 119 3682 3684
= 3679 112
= 0 20
refl 8
law 3688
subst 3687 8 147 226 3689
+ 54 3629
+ 96 147
+ 111 9
= 0 3693
= 3693 0
+ 96 188
+ 54 8
+ 111 3697
= 3698 0
+ 54 97
+ 111 8
+ 54 3701
= 3702 188
= 112 3550
spec 18 96 226
spec 3704 0 3705
refl 3700
law 3707
subst 3703 97 3629 3706 3708
+ 111 188
+ 54 112
= 3710 3711
+ 199 11
+ 8 3280
= 3713 3714
all 3715
spec 37 96 226
spec 3716 54 3717
spec 3712 0 3718
subst 3699 3700 3691 3709 3719
= 3693 112
refl 3692
law 3722
subst 3721 147 188 3618 3723
subst 3695 3696 3691 3720 3724
subst 3694 3692 3691 3725 3723
+ 623 0
+ 1641 8
= 3728 0
+ 1641 0
= 3730 3711
+ 3697 0
+ 54 11
= 3732 3733
all 3734
spec 26 54 226
spec 3735 96 3736
spec 3731 0 3737
subst 3729 3700 3691 3709 3738
= 3679 16
+ 96 54
spec 3704 54 3705
+ 111 54
= 0 3743
= 3743 0
s 1982
s 1228
= 3747 147
refl 3746
law 3749
subst 3748 1982 96 1984 3750
addS 96 1
law 3752
subst 3745 3746 299 3751 3753
refl 3741
law 3755
subst 3744 3741 299 3754 3756
subst 945 3741 623 3742 3757
refl 3671
law 3759
subst 3740 299 623 3758 3760
subst 3680 3727 3691 3739 3761
subst 3680 3691 3692 3726 3762
subst 3686 147 8 3690 3763
subst 3680 119 20 3685 3764
mp 3672 3678 3765
intro 3766
mp 3219 226 3767
intro 3768
gen 3769
mp 150 3677 3770
intro 3771
dne 3772
mp 3675 226 3773
intro 3774
= 96 97
subst 3643 0 1 226 3660
= 0 1982
refl 1527
law 3779
subst 3778 1527 20 1529 3780
subst 3776 1 0 3777 3781
subst 652 28 8 226 3782
mp 40 226 3783
intro 3784
dne 3785
mp 3675 226 3786
intro 3787
mp 146 3775 3788
intro 3789
dne 3790
mp 3675 226 3791
intro 3792
gen 3793
mp 91 226 3794
intro 3795
dne 3796
intro 3797
intro 3798
gen 3799
gen 3800
mp 170 3670 3801
intro 3802
imp 166 83
= 11 130
imp 3805 83
all 3806
imp 3807 83
imp 3804 3808
all 3809
imp 160 3810
all 3811
imp 86 83
= 11 1
imp 3814 83
all 3815
imp 3816 83
imp 3813 3817
all 3818
ind 160
spec 86 0 226
mp 86 226 3821
intro 3822
dne 3823
intro 3824
gen 3825
mp 3819 3820 3826
= 28 299
imp 3828 83
all 3829
imp 3830 83
= 11 243
imp 3832 83
all 3833
imp 3834 83
spec 137 0 226
spec 136 20 3836
= 112 8
imp 3838 83
all 3839
imp 3840 83
imp 3841 83
= 11 111
imp 3843 83
all 3844
imp 3845 83
imp 3842 3846
spec 3847 0 226
= 3215 8
imp 3849 83
all 3850
imp 3851 83
= 3215 9
imp 3853 83
all 3854
imp 3855 83
imp 3841 3856
spec 137 20 226
spec 3857 0 3858
mp 105 3859 226
subst 3852 147 8 3690 3860
mp 3675 226 3861
intro 3862
mp 220 3848 3863
mp 3650 3837 3864
subst 3835 147 8 3690 3865
mp 3831 226 3866
intro 3867
gen 3868
mp 150 3677 3869
intro 3870
dne 3871
mp 3808 226 3872
intro 3873
= 11 299
imp 3875 83
all 3876
imp 3877 83
spec 86 9 226
subst 3878 1 0 3777 3879
mp 3808 226 3880
intro 3881
mp 146 3874 3882
intro 3883
dne 3884
intro 3885
gen 3886
intro 3887
gen 3888
mp 3812 3827 3889
mp 161 3803 3890
intro 3891
= 147 1
imp 3893 83
= 9 147
imp 3895 83
all 3896
imp 3897 83
imp 3894 3898
imp 152 3899
all 3900
imp 3144 83
= 1 147
imp 3903 83
all 3904
imp 3905 83
imp 3902 3906
ind 152
mp 3144 226 3150
intro 3909
dne 3910
intro 3911
mp 3907 3908 3912
= 147 147
spec 3896 0 226
refl 147
law 3916
mp 3914 3915 3917
intro 3918
intro 3919
intro 3920
gen 3921
mp 3901 3913 3922
mp 153 3892 3923
intro 3924
nz 0
law 3926
+ 8 147
= 3928 2045
+ 0 9
= 3930 2
= 9 1
imp 3931 3932
+ 0 130
= 3934 16
= 130 8
imp 3935 3936
all 3937
spec 49 147 226
spec 3938 1 3939
spec 3933 8 3940
+ 20 9
= 3942 0
+ 130 8
= 3944 0
= 0 1527
refl 2045
law 3947
subst 3946 2045 8 2047 3948
subst 3945 8 2045 3949 226
+ 54 16
= 0 3944
+ 1900 8
= 3953 0
+ 54 21
= 3955 188
= 28 45
spec 18 8 226
spec 3957 0 3958
refl 3733
law 3960
subst 3956 11 16 3959 3961
+ 1900 0
+ 54 28
= 3963 3964
spec 3735 8 3736
spec 3965 0 3966
subst 3954 3733 3951 3962 3967
= 3944 16
= 130 0
spec 3957 54 3958
+ 20 54
= 0 3972
= 3972 0
s 1527
= 3975 147
refl 3607
law 3977
subst 3976 2045 8 2047 3978
addS 8 1
law 3980
subst 3974 3607 9 3979 3981
refl 3603
law 3983
subst 3973 3603 9 3982 3984
subst 3970 3603 3697 3971 3985
refl 10
law 3987
subst 3969 9 3697 3986 3988
subst 3945 3732 3951 3968 3989
subst 3952 10 3951 3990 3988
+ 8 188
+ 20 3697
= 3993 0
+ 20 188
= 3995 3964
+ 96 11
+ 8 97
= 3997 3998
all 3999
spec 37 8 226
spec 4000 54 4001
spec 3996 0 4002
subst 3994 3733 3951 3962 4003
= 3942 28
refl 3928
law 4006
subst 4005 147 188 3618 4007
subst 3943 3992 3951 4004 4008
subst 3943 3951 10 3991 4009
subst 3943 10 2045 3950 4010
mp 3929 3941 4011
mp 3893 3927 4012
mp 83 226 4013
intro 4014
gen 4015
mp 141 226 4016
intro 4017
dne 4018
intro 4019
gen 4020
mp 144 3925 4021
intro 4022
= 3671 130
imp 4024 83
all 4025
imp 4026 83
spec 4025 0 226
+ 299 8
= 4029 147
= 0 119
refl 28
law 4032
subst 4031 28 8 226 4033
subst 3687 8 28 4034 3689
= 4029 0
+ 54 45
s 28
s 119
= 0 4039
= 4039 0
+ 45 54
+ 8 96
+ 4043 54
= 4044 0
+ 0 1900
= 3992 3733
spec 37 0 226
spec 36 54 4048
spec 4047 20 4049
+ 0 3972
+ 8 3741
= 4052 11
= 97 3629
spec 18 20 226
spec 4054 54 4055
refl 4051
law 4057
subst 4053 3972 1900 4056 4058
+ 4043 0
= 4060 3998
spec 26 0 226
spec 25 20 4062
spec 4061 54 4063
subst 4045 4051 4046 4059 4064
subst 4045 4046 4037 4050 4065
s 45
= 0 4044
+ 45 1
s 4069
+ 4043 1
s 4071
= 4072 147
add0 45
law 4074
refl 4070
law 4076
subst 4073 4069 45 4075 4077
addS 45 1
law 4079
subst 4045 4070 4067 4078 4080
refl 4042
law 4082
subst 4068 4042 4067 4081 4083
= 4039 147
spec 4054 0 4055
refl 4038
law 4087
subst 4085 28 45 4086 4088
subst 4041 4067 4042 4084 4089
subst 4041 4042 4037 4066 4090
subst 4040 4038 4037 4091 4088
+ 623 8
= 4093 0
+ 54 119
= 4095 188
refl 3964
law 4097
subst 4096 28 45 4086 4098
= 3727 3700
spec 3735 20 3736
spec 4100 0 4101
subst 4094 3964 4037 4099 4102
= 4029 16
= 299 0
= 0 3741
= 3741 0
= 3746 147
refl 3975
law 4109
subst 4108 1527 20 1529 4110
addS 20 1
law 4112
subst 4107 3975 130 4111 4113
refl 3972
law 4115
subst 4106 3972 130 4114 4116
subst 4105 3972 1900 4056 4117
refl 131
law 4119
subst 4104 130 1900 4118 4120
subst 4036 3963 4037 4103 4121
subst 4036 4037 4038 4092 4122
subst 4030 28 8 4035 4123
mp 132 4028 4124
intro 4125
mp 4027 226 4126
intro 4127
gen 4128
mp 91 226 4129
intro 4130
dne 4131
intro 4132
gen 4133
gen 4134
mp 138 4023 4135
intro 4136
+ 255 0
= 4138 117
imp 4139 83
all 4140
imp 4141 83
+ 280 0
= 4143 255
imp 4144 83
all 4145
imp 4146 83
+ 255 11
= 4148 117
spec 4145 11 226
+ 280 21
= 4151 3629
+ 199 8
= 0 199
= 0 3097
refl 4153
law 4156
subst 4155 4153 111 226 4157
refl 111
law 4159
subst 4154 111 4153 4158 4160
+ 3097 0
= 4151 4162
= 0 3701
refl 97
law 4165
subst 4164 97 20 226 4166
subst 3681 20 97 4167 3684
= 4151 0
+ 96 199
+ 8 4170
+ 0 4171
+ 4153 97
+ 3097 3701
= 0 4174
= 4174 0
+ 8 199
+ 4177 3629
+ 20 198
+ 8 111
+ 4179 4180
= 4181 0
+ 0 4170
+ 8 4183
spec 4000 0 4001
spec 35 4170 4185
+ 199 3629
+ 8 4187
+ 198 4180
+ 20 4189
= 4190 28
= 4189 0
+ 0 255
+ 8 280
= 4194 11
+ 0 198
= 3285 4196
spec 18 199 226
spec 4197 96 4198
refl 4193
law 4200
subst 4195 255 4170 4199 4201
+ 281 11
+ 8 3301
= 4203 4204
all 4205
spec 37 199 226
spec 4206 0 4207
spec 3526 96 4208
subst 4192 4193 4183 4202 4209
refl 4188
law 4211
subst 4191 4187 4183 4210 4212
+ 4179 0
+ 20 3285
= 4214 4215
= 3275 3997
all 4217
spec 26 8 226
spec 4218 199 4219
spec 4216 3629 4220
subst 4182 4188 4184 4213 4221
subst 4182 4184 4172 4186 4222
+ 4177 97
+ 4179 3701
= 4225 4214
refl 4224
law 4227
subst 4226 97 3629 3706 4228
+ 0 3701
= 4174 4230
spec 4197 8 4198
refl 4173
law 4233
subst 4231 4153 4177 4232 4234
subst 4176 4224 4178 4229 4235
subst 4176 4178 4172 4223 4236
subst 4175 4173 4172 4237 4234
+ 4170 16
+ 111 198
+ 4240 3623
= 4241 0
+ 0 4177
+ 96 4243
+ 8 4179
+ 111 4245
= 4246 0
+ 96 4177
+ 0 4248
+ 111 4179
+ 8 4250
= 4251 11
+ 20 112
= 298 4253
spec 3716 8 3717
spec 4254 199 4255
refl 4249
law 4257
subst 4252 4248 4171 4256 4258
+ 111 11
+ 8 112
= 4260 4261
spec 3716 0 3717
spec 4262 4177 4263
subst 4247 4249 4172 4259 4264
+ 199 16
+ 96 4266
+ 198 3623
+ 111 4268
= 4269 112
= 4268 0
+ 0 4153
+ 8 3097
= 4273 11
refl 4272
law 4275
subst 4274 4153 4177 4232 4276
spec 3526 8 4208
subst 4271 4272 4243 4277 4278
refl 4267
law 4280
subst 4270 4266 4243 4279 4281
+ 4240 0
+ 111 3285
= 4283 4284
+ 4153 0
= 4286 3713
all 4287
spec 26 96 226
spec 4288 199 4289
spec 4285 16 4290
subst 4242 4267 4244 4282 4291
subst 4242 4244 4172 4265 4292
+ 4170 11
+ 4240 21
= 4295 4283
refl 4294
law 4297
subst 4296 11 16 3959 4298
+ 0 21
= 4151 4300
refl 4148
law 4302
subst 4301 255 4170 4199 4303
subst 4169 4294 4239 4299 4304
subst 4169 4239 4172 4293 4305
subst 4169 4172 4173 4238 4306
subst 4163 97 20 4168 4307
subst 4152 4153 111 4161 4308
mp 4149 4150 4309
intro 4310
mp 4147 226 4311
intro 4312
gen 4313
mp 100 226 4314
intro 4315
dne 4316
mp 4142 226 4317
intro 4318
gen 4319
mp 115 226 4320
intro 4321
dne 4322
intro 4323
intro 4324
gen 4325
gen 4326
gen 4327
gen 4328
mp 129 4137 4329
intro 4330
= 112 20
imp 4332 83
all 4333
imp 4334 83
= 3280 96
imp 4336 83
all 4337
imp 4338 83
= 4260 20
spec 4337 11 226
+ 199 21
= 4342 0
= 4342 16
= 0 111
= 0 1505
refl 3701
law 4347
subst 4346 3701 96 226 4348
refl 96
law 4350
subst 4345 96 3701 4349 4351
+ 0 4180
+ 3701 0
+ 1505 8
= 0 4355
= 4355 0
+ 4180 0
+ 20 199
+ 4359 8
= 4360 0
+ 8 3550
spec 35 111 4185
+ 20 4153
= 4364 28
spec 3426 0 3427
refl 4261
law 4367
subst 4365 112 3550 4366 4368
+ 4359 0
+ 20 3280
= 4370 4371
spec 4218 111 4219
spec 4372 0 4373
subst 4361 4261 4362 4369 4374
subst 4361 4362 4353 4363 4375
= 4355 16
spec 3426 8 3427
refl 4354
law 4379
subst 4377 3701 4180 4378 4380
subst 4357 4358 4353 4376 4381
subst 4356 4354 4353 4382 4380
+ 111 16
+ 199 3623
= 4385 0
+ 8 1505
= 4387 11
refl 4230
law 4389
subst 4388 3701 4180 4378 4390
spec 3527 0 3528
spec 3715 8 4392
subst 4386 4230 4353 4391 4393
= 4342 3280
refl 4260
law 4396
subst 4395 11 16 3959 4397
subst 4343 4384 4353 4394 4398
subst 4343 4353 4354 4383 4399
subst 4344 3701 96 4352 4400
subst 4343 97 20 4168 4401
mp 4340 4341 4402
intro 4403
mp 4339 226 4404
intro 4405
gen 4406
mp 100 226 4407
intro 4408
dne 4409
mp 4335 226 4410
intro 4411
gen 4412
mp 100 226 4413
intro 4414
dne 4415
intro 4416
intro 4417
gen 4418
gen 4419
gen 4420
mp 110 4331 4421
intro 4422
= 2045 0
spec 90 1 226
= 1527 0
subst 4426 8 0 226 2047
mp 4424 4425 4427
intro 4428
intro 4429
gen 4430
gen 4431
mp 95 4423 4432
intro 4433
spec 84 0 226
mp 6 4435 3585
intro 4436
gen 4437
mp 87 4434 4438
intro 4439
* 180 8
= 4441 0
* 0 21
* 8 180
= 4444 0
* 0 20
+ 4446 64
* 8 96
* 8 20
+ 4448 4449
= 4450 0
+ 70 64
+ 3385 4449
= 4453 3387
spec 66 0 226
spec 65 8 4455
refl 4452
law 4457
subst 4454 64 59 4456 4458
+ 0 4449
= 4450 4460
spec 65 20 4455
refl 4447
law 4463
subst 4461 4446 70 4462 4464
subst 4451 4452 77 4459 4465
* 8 97
+ 4448 59
= 4467 4468
spec 74 0 226
spec 73 20 4470
spec 4469 8 4471
subst 4445 4447 77 4466 4472
* 180 0
* 0 180
= 4474 4475
spec 66 21 226
spec 4476 0 4477
subst 4442 4443 77 4473 4478
gen 4479
gen 4480
gen 4481
mp 81 4440 4482
intro 4483
* 20 3928
* 20 147
+ 69 4486
= 4485 4487
imp 72 4488
all 4489
* 8 2
* 8 1
+ 59 4492
= 4491 4493
ind 72
* 20 2045
= 4496 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4500 4501
* 20 1
= 0 4503
mul0 8
law 4505
refl 4492
law 4507
subst 4504 4492 1 4506 4508
refl 4499
law 4510
subst 4502 1 4492 4509 4511
= 0 4500
add0 59
law 4514
subst 4513 4499 59 4515 4511
subst 4498 4499 4493 4512 4516
= 4496 70
refl 4491
law 4519
subst 4518 2 0 1593 4520
subst 4497 59 4493 4517 4521
mp 4494 4495 4522
* 96 3942
= 4524 0
* 20 12
s 21
* 96 4527
= 4528 0
+ 68 20
* 96 21
+ 4531 96
= 4532 0
+ 71 20
* 96 20
+ 4535 3385
+ 4536 96
= 4537 0
+ 70 20
+ 69 4539
+ 3385 96
+ 4535 4541
+ 4535 0
= 4542 4543
* 96 9
= 0 4545
mulS 20 0
law 4547
refl 4486
law 4549
subst 4546 4486 4539 4548 4550
refl 4540
law 4552
subst 4544 4539 4486 4551 4553
+ 4536 0
+ 4535 3387
= 4555 4556
* 111 96
+ 4558 8
+ 4559 0
+ 4558 11
= 4560 4561
all 4562
spec 26 69 226
spec 4563 70 4564
spec 4557 20 4565
subst 4538 4540 4487 4554 4566
= 4532 3629
refl 4530
law 4569
subst 4568 68 71 226 4570
subst 4533 4534 4487 4567 4571
mulS 20 11
law 4573
subst 4529 4530 4487 4572 4574
* 96 0
= 4524 4576
addS 8 0
law 4578
refl 4485
law 4580
subst 4577 3928 12 4579 4581
subst 4525 4526 4487 4575 4582
intro 4583
gen 4584
mp 4490 4523 4585
gen 4586
gen 4587
mp 75 4484 4588
intro 4589
* 8 147
* 147 8
= 4591 4592
imp 65 4593
all 4594
* 0 1
= 4596 51
ind 65
= 4492 0
= 0 322
refl 51
law 4601
subst 4600 51 1 1275 4602
mul0 0
law 4604
subst 4599 1 51 4603 4605
mp 4597 4598 4606
* 20 9
= 4608 0
+ 59 8
+ 69 20
= 4611 0
+ 64 8
* 9 20
= 0 4614
spec 62 0 226
spec 61 8 4616
refl 4592
law 4618
subst 4615 4592 4613 4617 4619
= 4611 45
refl 4610
law 4622
subst 4621 59 64 226 4623
subst 4612 4613 4592 4620 4624
mulS 8 0
law 4626
subst 4609 4610 4592 4625 4627
intro 4628
gen 4629
mp 4595 4607 4630
gen 4631
mp 67 4590 4632
intro 4633
* 9 147
+ 4591 147
= 4635 4636
imp 61 4637
all 4638
* 147 1
+ 4596 1
= 4640 4641
ind 61
* 9 1
= 4644 0
+ 4492 1
= 0 4646
add0 4596
law 4648
refl 4641
law 4650
subst 4647 4641 4596 4649 4651
= 0 4492
refl 4596
law 4654
subst 4653 4596 1 4605 4655
subst 2163 4596 4641 4652 4656
mul0 147
law 4658
subst 4645 1 4641 4657 4659
mp 4642 4643 4660
* 130 9
= 4662 0
+ 58 9
* 130 8
+ 4665 130
= 4666 0
+ 60 9
+ 69 8
+ 4669 130
= 4670 0
+ 60 8
s 4672
+ 4669 20
s 4674
= 4675 0
+ 4610 0
s 4677
+ 4611 8
s 4679
= 4680 0
+ 4610 147
+ 4611 9
= 4683 3930
= 0 4608
refl 4591
law 4686
subst 4685 4591 4610 4627 4687
refl 4682
law 4689
subst 4684 4610 4591 4688 4690
= 0 4683
addS 4610 0
law 4693
subst 4692 4682 4678 4694 4690
subst 4681 4682 4636 4691 4695
= 4675 147
+ 4669 0
+ 4501 8
= 4698 4699
+ 4535 8
+ 4701 0
+ 4543 8
= 4702 4703
all 4704
spec 32 59 226
spec 4705 0 4706
spec 4700 8 4707
refl 4673
law 4709
subst 4697 4672 4677 4708 4710
subst 4676 4678 4636 4696 4711
addS 60 8
law 4713
subst 4671 4673 4636 4712 4714
= 4666 3934
refl 4664
law 4717
subst 4716 58 60 226 4718
subst 4667 4668 4636 4715 4719
mulS 9 0
law 4721
subst 4663 4664 4636 4720 4722
intro 4723
gen 4724
mp 4639 4661 4725
gen 4726
mp 63 4634 4727
intro 4728
* 54 147
= 4730 147
imp 56 4731
all 4732
* 54 1
= 4734 1
ind 56
mul0 54
law 4737
mp 4735 4736 4738
* 54 9
= 4740 0
+ 311 54
= 4742 0
s 905
+ 311 1
s 4745
= 4746 0
s 55
s 311
= 4749 147
refl 4748
law 4751
subst 4750 55 0 226 4752
= 4746 147
add0 55
law 4755
refl 4744
law 4757
subst 4754 905 55 4756 4758
subst 4747 4748 147 4753 4759
addS 55 1
law 4761
subst 4743 4744 147 4760 4762
mulS 54 0
law 4764
subst 4741 607 147 4763 4765
intro 4766
gen 4767
mp 4733 4739 4768
mp 57 4729 4769
intro 4770
* 1 147
= 4772 1
imp 52 4773
all 4774
* 1 1
= 4776 1
ind 52
mul0 1
law 4779
mp 4777 4778 4780
* 1 9
= 4782 0
+ 322 1
= 4784 0
add0 51
law 4786
subst 4785 51 1 226 4787
mulS 1 0
law 4789
subst 4783 608 1 4788 4790
intro 4791
gen 4792
mp 4775 4781 4793
mp 53 4771 4794
intro 4795
= 97 28
= 96 20
imp 4797 4798
= 112 11
imp 4800 1499
all 4801
spec 43 20 226
spec 4802 8 4803
spec 4799 0 4804
= 4043 0
spec 17 8 3601
subst 4806 16 11 4807 226
subst 1186 45 11 4808 4086
mp 39 4805 4809
intro 4810
gen 4811
gen 4812
gen 4813
mp 50 4796 4814
intro 4815
+ 20 147
= 4817 3928
imp 4818 40
imp 41 4819
all 4820
= 2045 2
imp 4822 88
ind 41
subst 4426 2 0 1593 226
subst 179 2045 0 4825 3949
intro 4826
mp 4823 4824 4827
= 4038 12
inj 28 11
law 4830
+ 96 9
= 4832 0
subst 4833 3928 12 4579 226
= 0 4832
addS 20 0
law 4836
refl 4817
law 4838
subst 4835 4817 4038 4837 4839
subst 4041 4817 12 4834 4840
mp 4829 4831 4841
mp 39 226 4842
intro 4843
intro 4844
gen 4845
mp 4821 4828 4846
gen 4847
gen 4848
mp 44 4816 4849
intro 4850
+ 96 21
= 4852 0
+ 180 8
= 4854 0
+ 3623 0
+ 3624 0
+ 20 97
= 4857 4858
spec 4218 20 4219
spec 4859 0 4860
= 4854 16
spec 4054 8 4055
refl 22
law 4864
subst 4862 21 3623 4863 4865
subst 4855 4856 34 4861 4866
= 0 4854
+ 180 0
+ 96 28
= 4869 4870
= 4354 4260
all 4872
spec 26 20 226
spec 4873 8 4874
spec 4871 0 4875
subst 4868 22 23 4876 4865
subst 4853 22 34 4867 4877
gen 4878
gen 4879
gen 4880
mp 38 4851 4881
intro 4882
+ 20 16
+ 119 20
= 0 4885
spec 4873 0 4874
spec 4217 8 4887
refl 29
law 4889
subst 4886 29 4884 4888 4890
= 4852 97
refl 23
law 4893
subst 4892 11 16 3959 4894
subst 4853 4884 29 4891 4895
subst 4855 23 29 4896 4876
gen 4897
gen 4898
gen 4899
mp 33 4883 4900
intro 4901
+ 21 147
+ 20 3928
= 4903 4904
imp 24 4905
all 4906
+ 11 1
+ 8 2
= 4908 4909
ind 24
+ 21 1
= 4912 0
= 21 28
= 0 2045
refl 2
law 4916
subst 4915 2 0 1593 4917
refl 11
law 4919
subst 4914 0 2 4918 4920
add0 11
law 4922
subst 4913 11 4909 4921 4923
mp 4910 4911 4924
+ 180 9
= 4926 0
s 22
s 4854
= 4929 0
s 23
s 4852
= 4932 0
+ 20 12
+ 96 4527
= 4935 97
= 0 3942
subst 4937 3928 12 4579 4007
refl 4934
law 4939
subst 4936 12 3928 4938 4940
= 0 4935
addS 20 11
law 4943
subst 4942 4934 4931 4944 4940
subst 4933 4934 4904 4941 4945
= 4929 147
refl 4928
law 4948
subst 4947 22 23 226 4949
subst 4930 4931 4904 4946 4950
addS 21 0
law 4952
subst 4927 4928 4904 4951 4953
intro 4954
gen 4955
mp 4907 4925 4956
gen 4957
gen 4958
mp 27 4902 4959
intro 4960
+ 147 8
= 3928 4962
imp 17 4963
all 4964
= 2 5
ind 17
= 0 2039
refl 5
law 4969
subst 4968 5 0 3585 4970
subst 4424 0 5 4971 1593
mp 4966 4967 4972
= 4527 0
s 16
+ 9 20
= 0 4976
spec 14 0 226
spec 13 8 4978
refl 4962
law 4980
subst 4977 4962 4975 4979 4981
= 4527 147
refl 12
law 4984
subst 4983 11 16 226 4985
subst 4974 4975 4962 4982 4986
subst 3943 12 4962 4987 4579
intro 4988
gen 4989
mp 4965 4973 4990
gen 4991
mp 19 4961 4992
intro 4993
+ 9 147
s 3928
= 4995 4996
imp 13 4997
all 4998
+ 147 1
= 5000 3606
ind 13
+ 9 1
= 5003 0
subst 3895 0 2 4918 3917
add0 147
law 5006
subst 5004 147 3606 5005 5007
mp 5001 5002 5008
+ 130 9
= 5010 0
s 10
s 3944
= 5013 0
s 12
s 4527
= 5016 147
refl 5015
law 5018
subst 5017 12 3928 4938 5019
= 5013 147
refl 5012
law 5022
subst 5021 10 12 226 5023
subst 5014 5015 4996 5020 5024
addS 9 0
law 5026
subst 5011 5012 4996 5025 5027
intro 5028
gen 5029
mp 4999 5009 5030
gen 5031
mp 15 4994 5032
intro 5033
+ 1 147
= 5035 147
imp 6 5036
all 5037
ind 6
mp 759 5039 1535
+ 1 9
= 5041 0
s 5
s 2039
= 5044 147
refl 5043
law 5046
subst 5045 5 0 226 5047
addS 1 0
law 5049
subst 5042 5043 147 5048 5050
intro 5051
gen 5052
mp 5038 5040 5053
mp 7 5034 5054
intro 5055
gen 1593
mp 4 5056 5057"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 + n3) = n0) → (((n2 + n4) = n0) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n1 + n3) = n0) → (((n2 + n4) = n0) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)))))))))) :=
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
