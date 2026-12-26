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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n1
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
= 4 2
imp 11 7
= 3 4
imp 13 7
all 14
imp 15 7
imp 12 16
imp 10 17
all 18
all 19
+ 0 2
= 21 4
imp 22 7
all 23
imp 24 7
imp 25 10
all 26
all 27
imp 28 7
imp 20 29
imp 30 7"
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
= 5 1
= 25 5
bot
imp 38 39
all 40
imp 41 39
imp 37 42
all 43
all 44
v n3
+ 46 1
= 47 17
imp 48 39
all 49
imp 50 39
= 47 5
imp 52 39
all 53
imp 54 39
imp 42 55
imp 51 56
all 57
all 58
all 59
+ 46 5
+ 61 1
= 62 18
imp 63 39
all 64
imp 65 39
imp 66 51
all 67
all 68
all 69
s 17
+ 71 1
= 72 6
imp 73 39
all 74
imp 75 39
imp 42 76
all 77
all 78
= 1 0
imp 80 39
s 1
= 5 82
imp 83 39
all 84
imp 85 39
imp 81 86
all 87
imp 37 39
= 72 5
imp 90 39
all 91
imp 92 39
imp 89 93
imp 42 94
all 95
all 96
imp 76 42
all 98
all 99
imp 76 94
all 101
all 102
hyp
= 17 1
imp 105 39
s 46
+ 107 1
= 108 5
imp 109 39
all 110
imp 111 39
imp 106 112
imp 55 113
spec 96 5 104
spec 114 1 115
= 108 6
imp 117 39
all 118
imp 119 39
imp 120 55
spec 99 5 104
spec 121 1 122
mp 76 123 104
mp 42 116 124
mp 89 125 104
intro 126
intro 127
gen 128
gen 129
mp 103 104 130
imp 55 120
spec 78 5 104
spec 132 1 133
mp 42 134 104
intro 135
gen 136
gen 137
mp 79 131 138
intro 139
intro 140
s 0
+ 17 142
+ 143 1
+ 5 142
= 144 145
imp 146 39
all 147
imp 148 39
v n4
+ 150 5
+ 151 1
= 152 18
imp 153 39
all 154
imp 155 39
+ 150 1
= 157 17
imp 158 39
all 159
imp 160 39
imp 156 161
all 162
spec 69 5 104
spec 163 1 164
spec 67 142 165
= 72 145
imp 167 39
all 168
imp 169 39
= 144 71
imp 171 39
all 172
imp 173 39
+ 46 142
+ 175 1
= 176 107
imp 177 39
all 178
imp 179 39
= 176 5
imp 181 39
all 182
imp 183 39
imp 112 184
imp 180 185
+ 1 142
+ 150 142
+ 188 1
= 189 17
imp 190 39
all 191
imp 192 39
= 189 5
imp 194 39
all 195
imp 196 39
imp 42 197
imp 193 198
all 199
spec 59 145 104
spec 200 6 201
spec 186 187 202
= 145 6
= 143 1
imp 205 184
spec 44 145 104
spec 206 6 207
+ 142 5
= 1 71
= 71 1
+ 1 17
= 25 212
spec 15 5 104
spec 213 142 214
= 1 143
+ 5 0
s 217
+ 17 0
s 219
= 220 82
add0 5
law 222
refl 218
law 224
subst 221 217 5 223 225
addS 5 0
law 227
subst 205 218 6 226 228
refl 145
law 230
subst 216 145 6 229 231
subst 211 145 209 215 232
refl 6
law 234
subst 210 6 209 233 235
subst 205 209 6 236 215
mp 204 208 237
mp 174 203 238
= 7 145
imp 240 39
all 241
imp 242 39
= 108 71
imp 244 39
all 245
imp 246 39
imp 93 112
imp 247 248
s 150
+ 250 1
= 251 17
imp 252 39
all 253
imp 254 39
= 251 5
imp 256 39
all 257
imp 258 39
imp 42 259
imp 255 260
all 261
spec 59 6 104
spec 262 82 263
spec 249 187 264
mp 76 265 104
= 82 187
= 6 1
imp 268 93
spec 44 82 104
spec 269 187 270
+ 142 1
= 1 145
spec 15 1 104
spec 14 142 274
refl 187
law 276
subst 273 187 272 275 277
= 145 1
+ 1 0
s 280
= 218 82
add0 1
law 283
refl 281
law 285
subst 282 280 1 284 286
addS 1 0
law 288
subst 279 281 82 287 289
subst 273 187 82 290 277
subst 268 187 272 275 291
subst 268 272 187 278 292
mp 267 271 293
mp 243 266 294
mp 170 239 295
mp 149 166 296
intro 297
gen 298
gen 299
mp 100 141 300
intro 301
= 108 17
imp 303 39
all 304
imp 305 39
spec 87 1 104
mp 81 307 104
= 251 46
imp 309 39
all 310
imp 311 39
spec 310 1 104
+ 250 5
= 314 1
= 1 46
+ 150 17
= 1 317
refl 61
law 319
subst 318 61 17 104 320
refl 17
law 322
subst 316 17 61 321 323
= 314 157
= 1 17
refl 5
law 327
subst 326 5 82 104 328
+ 1 46
+ 142 330
+ 46 82
+ 150 6
= 1 333
= 333 1
+ 46 272
+ 150 209
= 337 1
+ 142 47
+ 142 151
= 340 272
+ 1 150
= 157 342
spec 15 46 104
spec 343 1 344
refl 339
law 346
subst 341 47 330 345 347
+ 150 272
+ 142 157
= 349 350
v n5
+ 352 8
+ 352 1
+ 5 354
= 353 355
all 356
spec 29 46 104
spec 357 142 358
spec 351 1 359
subst 338 339 331 348 360
= 333 157
refl 332
law 363
subst 362 82 272 292 364
subst 335 336 331 361 365
subst 334 332 331 366 364
+ 142 46
+ 368 1
+ 142 150
+ 370 5
= 371 1
+ 370 1
= 373 350
+ 209 1
+ 142 8
= 375 376
all 377
spec 23 142 104
spec 378 46 379
spec 374 1 380
subst 372 339 331 348 381
= 314 13
= 250 1
spec 343 142 344
= 1 188
= 188 1
+ 46 0
s 388
+ 150 0
s 390
= 391 82
add0 46
law 393
refl 389
law 395
subst 392 388 46 394 396
addS 46 0
law 398
subst 387 389 107 397 399
refl 175
law 401
subst 386 175 107 400 402
subst 384 175 368 385 403
refl 108
law 405
subst 383 107 368 404 406
subst 315 369 331 382 407
subst 315 331 332 367 408
subst 325 82 5 329 409
subst 315 61 17 324 410
mp 303 313 411
intro 412
mp 312 104 413
intro 414
gen 415
mp 85 308 416
intro 417
dne 418
mp 306 104 419
intro 420
= 46 1
= 46 47
= 1 5
refl 1
law 425
subst 424 1 0 104 426
= 1 388
add0 17
law 429
refl 219
law 431
subst 428 219 17 430 432
subst 423 0 1 427 433
subst 422 25 5 104 434
mp 32 104 435
intro 436
dne 437
mp 306 104 438
intro 439
mp 81 421 440
intro 441
dne 442
mp 306 104 443
intro 444
gen 445
mp 41 104 446
intro 447
dne 448
intro 449
intro 450
gen 451
gen 452
mp 97 302 453
intro 454
= 82 0
imp 456 39
= 6 82
imp 458 39
all 459
imp 460 39
imp 457 461
imp 87 462
all 463
= 0 0
imp 465 39
= 0 82
imp 467 39
all 468
imp 469 39
imp 466 470
ind 87
refl 0
law 473
mp 465 104 474
intro 475
dne 476
intro 477
mp 471 472 478
= 82 82
spec 459 1 104
refl 82
law 482
mp 480 481 483
intro 484
intro 485
intro 486
gen 487
mp 464 479 488
mp 88 455 489
intro 490
spec 245 1 104
+ 107 5
= 493 82
= 1 61
refl 25
law 496
subst 495 25 5 104 497
subst 326 5 25 498 328
= 493 1
+ 142 212
s 25
s 61
= 1 503
= 503 1
+ 212 142
+ 5 46
+ 507 142
= 508 1
+ 142 17
+ 1 510
+ 5 272
= 512 376
spec 29 1 104
spec 28 142 514
spec 513 17 515
+ 1 143
+ 5 175
= 518 8
= 47 330
spec 15 17 104
spec 520 142 521
refl 517
law 523
subst 519 143 510 522 524
+ 507 1
+ 5 47
= 526 527
spec 23 1 104
spec 22 17 529
spec 528 142 530
subst 509 517 511 525 531
subst 509 511 501 516 532
s 212
= 1 508
+ 212 0
s 536
+ 507 0
s 538
= 539 82
add0 212
law 541
refl 537
law 543
subst 540 536 212 542 544
addS 212 0
law 546
subst 509 537 534 545 547
refl 506
law 549
subst 535 506 534 548 550
= 503 82
spec 520 1 521
refl 502
law 554
subst 552 25 212 553 555
subst 505 534 506 551 556
subst 505 506 501 533 557
subst 504 502 501 558 555
+ 510 1
+ 368 5
= 561 1
+ 142 25
+ 142 61
= 564 272
refl 563
law 566
subst 565 25 212 553 567
= 369 339
spec 378 17 379
spec 569 1 570
subst 562 563 501 568 571
= 493 13
= 107 1
= 1 175
= 175 1
= 389 82
refl 220
law 578
subst 577 219 17 430 579
addS 17 0
law 581
subst 576 220 71 580 582
refl 143
law 584
subst 575 143 71 583 585
subst 574 143 510 522 586
refl 72
law 588
subst 573 71 510 587 589
subst 500 560 501 572 590
subst 500 501 502 559 591
subst 494 25 5 499 592
mp 73 492 593
intro 594
mp 247 104 595
intro 596
gen 597
mp 41 104 598
intro 599
dne 600
intro 601
gen 602
gen 603
mp 79 491 604
intro 605
= 157 46
imp 607 39
all 608
imp 609 39
spec 608 1 104
+ 47 5
= 612 18
= 152 47
= 151 46
imp 614 615
+ 352 17
+ 617 1
= 618 8
= 617 5
imp 619 620
all 621
spec 35 47 104
spec 622 17 623
spec 616 5 624
+ 151 17
= 626 1
+ 1 507
+ 317 5
= 1 629
= 629 1
+ 17 150
+ 632 5
= 633 1
+ 5 330
+ 46 8
= 636 527
all 637
spec 29 5 104
spec 638 1 639
spec 27 46 640
+ 17 151
= 642 25
refl 527
law 644
subst 643 47 330 345 645
+ 632 1
+ 17 157
= 647 648
= 62 636
all 650
spec 23 5 104
spec 651 46 652
spec 649 1 653
subst 634 527 635 646 654
subst 634 635 628 641 655
= 629 13
spec 343 5 344
refl 62
law 659
subst 657 61 507 658 660
subst 631 526 628 656 661
subst 630 62 628 662 660
+ 330 5
+ 5 150
+ 665 17
= 666 1
+ 1 61
+ 5 317
= 669 8
refl 668
law 671
subst 670 61 507 658 672
+ 665 1
+ 5 157
= 674 675
spec 22 46 529
spec 676 5 677
subst 667 668 628 673 678
= 626 212
refl 612
law 681
subst 680 47 330 345 682
subst 627 664 628 679 683
subst 627 628 62 663 684
subst 627 62 18 104 685
mp 613 625 686
mp 48 611 687
intro 688
mp 610 104 689
intro 690
gen 691
mp 65 104 692
intro 693
dne 694
intro 695
gen 696
gen 697
gen 698
mp 70 606 699
intro 700
= 354 46
imp 702 39
all 703
imp 704 39
+ 150 8
= 706 17
spec 703 8 104
+ 352 18
= 709 1
= 1 151
refl 47
law 712
subst 711 47 17 104 713
subst 316 17 47 714 323
= 709 13
= 1 150
= 1 617
refl 151
law 719
subst 718 151 46 104 720
refl 46
law 722
subst 717 46 151 721 723
+ 1 665
+ 617 5
= 1 726
= 726 1
+ 17 352
+ 729 5
= 730 1
+ 5 342
spec 27 150 640
+ 352 5
+ 17 734
= 735 25
+ 1 352
= 354 737
spec 15 150 104
spec 738 1 739
refl 675
law 741
subst 736 157 342 740 742
+ 729 1
+ 17 354
= 744 745
spec 651 150 652
spec 746 1 747
subst 731 675 732 743 748
subst 731 732 725 733 749
= 726 13
spec 738 5 739
refl 152
law 753
subst 751 151 665 752 754
subst 728 674 725 750 755
subst 727 152 725 756 754
+ 150 13
+ 5 17
+ 352 759
= 760 1
+ 1 151
+ 5 617
= 763 8
refl 762
law 765
subst 764 151 665 752 766
v n6
+ 768 8
+ 768 1
+ 5 770
= 769 771
all 772
spec 29 150 104
spec 773 1 774
spec 356 5 775
subst 761 762 725 767 776
= 709 354
spec 213 1 214
refl 706
law 780
subst 778 8 13 779 781
subst 710 758 725 777 782
subst 710 725 152 757 783
subst 716 151 46 724 784
subst 710 47 17 715 785
mp 707 708 786
intro 787
mp 705 104 788
intro 789
gen 790
mp 50 104 791
intro 792
dne 793
mp 161 104 794
intro 795
gen 796
mp 50 104 797
intro 798
dne 799
intro 800
intro 801
gen 802
gen 803
gen 804
mp 60 701 805
intro 806
= 217 1
spec 40 0 104
= 219 1
subst 810 5 1 104 223
mp 808 809 811
intro 812
intro 813
gen 814
gen 815
mp 45 807 816
intro 817
+ 17 82
+ 5 82
= 819 820
imp 821 32
imp 33 822
all 823
= 217 280
imp 825 37
ind 33
subst 810 280 1 284 104
= 1 219
refl 217
law 830
subst 829 217 5 223 831
subst 105 217 1 828 832
intro 833
mp 826 827 834
= 502 9
inj 25 8
law 837
+ 46 6
= 839 1
addS 5 1
law 841
subst 840 820 9 842 104
= 1 839
addS 17 1
law 845
refl 819
law 847
subst 844 819 502 846 848
subst 505 819 9 843 849
mp 836 838 850
mp 31 104 851
intro 852
intro 853
gen 854
mp 824 835 855
gen 856
gen 857
mp 36 818 858
intro 859
+ 46 18
= 861 1
+ 46 17
+ 863 5
= 864 1
+ 759 1
+ 17 46
+ 867 1
+ 17 47
= 868 869
spec 651 17 652
spec 870 1 871
= 864 13
spec 520 5 521
refl 19
law 875
subst 873 18 759 874 876
subst 865 866 26 872 877
= 1 864
+ 863 1
+ 46 25
= 880 881
= 152 706
all 883
spec 23 17 104
spec 884 5 885
spec 882 1 886
subst 879 19 20 887 876
subst 862 19 26 878 888
gen 889
gen 890
gen 891
mp 30 860 892
intro 893
+ 18 82
+ 17 820
= 895 896
imp 21 897
all 898
+ 8 0
+ 5 280
= 900 901
ind 21
+ 18 0
= 904 1
= 18 25
= 1 217
refl 280
law 908
subst 907 280 1 284 909
refl 8
law 911
subst 906 1 280 910 912
add0 8
law 914
subst 905 8 901 913 915
mp 902 903 916
+ 863 6
= 918 1
s 19
s 864
= 921 1
s 20
s 861
= 924 1
+ 17 9
s 18
+ 46 927
= 928 47
+ 17 6
= 1 930
refl 820
law 932
subst 931 820 9 842 933
refl 926
law 935
subst 929 9 820 934 936
= 1 928
addS 17 8
law 939
subst 938 926 923 940 936
subst 925 926 896 937 941
= 921 82
refl 920
law 944
subst 943 19 20 104 945
subst 922 923 896 942 946
addS 18 1
law 948
subst 919 920 896 947 949
intro 950
gen 951
mp 899 917 952
gen 953
gen 954
mp 24 894 955
intro 956
+ 82 5
= 820 958
imp 14 959
all 960
= 280 2
ind 14
+ 0 5
= 1 964
spec 3 1 104
refl 2
law 967
subst 965 2 1 966 968
subst 808 1 2 969 284
mp 962 963 970
= 930 1
= 927 1
s 13
+ 6 17
= 1 975
spec 11 1 104
spec 10 5 977
refl 958
law 979
subst 976 958 974 978 980
= 927 82
refl 9
law 983
subst 982 8 13 104 984
subst 973 974 958 981 985
subst 972 9 958 986 842
intro 987
gen 988
mp 961 971 989
gen 990
mp 16 957 991
intro 992
+ 6 82
s 820
= 994 995
imp 10 996
all 997
+ 82 0
= 999 281
ind 10
+ 6 0
= 1002 1
subst 458 1 280 910 483
add0 82
law 1005
subst 1003 82 281 1004 1006
mp 1000 1001 1007
+ 71 6
= 1009 1
s 7
+ 71 5
s 1012
= 1013 1
s 9
s 927
= 1016 82
refl 1015
law 1018
subst 1017 9 820 934 1019
= 1013 82
refl 1011
law 1022
subst 1021 7 9 104 1023
subst 1014 1015 995 1020 1024
addS 6 1
law 1026
subst 1010 1011 995 1025 1027
intro 1028
gen 1029
mp 998 1008 1030
gen 1031
mp 12 993 1032
intro 1033
+ 0 82
= 1035 82
imp 3 1036
all 1037
+ 0 0
= 1039 0
ind 3
add0 0
law 1042
mp 1040 1041 1043
+ 0 6
= 1045 1
s 2
s 964
= 1048 82
refl 1047
law 1050
subst 1049 2 1 104 1051
addS 0 1
law 1053
subst 1046 1047 82 1052 1054
intro 1055
gen 1056
mp 1038 1044 1057
mp 4 1034 1058"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False)))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (((n0 = n1) → False) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))))))) :=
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
