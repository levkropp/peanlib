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
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
v n2
s 7
+ 8 2
v n10
s 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 1
+ 17 2
* 8 0
s 19
= 18 20
imp 21 13
all 22
imp 23 13
v n4
* 2 20
+ 26 1
= 25 27
imp 28 13
all 29
imp 30 13
imp 31 13
imp 24 32
imp 33 13
z
s 35
s 36
+ 37 2
* 36 1
s 39
= 38 40
imp 41 13
all 42
imp 43 13
* 2 40
+ 45 36
= 7 46
imp 47 13
all 48
imp 49 13
imp 50 13
imp 44 51
imp 52 13
v n8
= 9 54
imp 55 13
all 56
imp 57 13
v n17
* 1 59
s 60
+ 61 2
s 8
* 63 0
s 64
= 62 65
imp 66 13
all 67
imp 68 13
* 2 65
+ 70 60
= 25 71
imp 72 13
all 73
imp 74 13
imp 75 13
imp 69 76
imp 77 13
imp 34 78
imp 58 79
all 80
all 81
s 25
+ 83 2
v n6
s 85
* 86 1
s 87
= 84 88
imp 89 13
all 90
imp 91 13
* 2 88
+ 93 25
= 7 94
imp 95 13
all 96
imp 97 13
imp 98 13
imp 92 99
imp 100 13
imp 101 13
imp 82 102
imp 103 13
imp 104 13
imp 53 105
imp 106 13
imp 107 13
all 108
imp 109 13
imp 110 13
all 111
imp 112 13
+ 36 2
= 114 7
imp 115 13
all 116
imp 117 13
= 114 1
imp 118 119
+ 7 2
= 121 36
imp 122 13
all 123
imp 124 13
= 2 35
imp 125 126
imp 127 13
imp 120 128
imp 129 13
+ 36 35
* 131 131
+ 132 36
+ 35 133
* 134 134
+ 135 35
+ 0 136
* 137 137
+ 138 0
+ 36 139
* 140 140
+ 141 36
+ 2 142
* 143 143
+ 144 2
= 7 145
imp 146 13
imp 130 147
imp 148 13
imp 149 13
imp 113 150
imp 151 13
imp 152 13
all 153
imp 154 13
imp 155 13
all 156
imp 157 13
imp 34 158
imp 16 159
all 160
all 161
imp 162 13
imp 6 163
imp 164 13
imp 165 13
all 166
imp 167 13
imp 168 13
all 169
imp 170 13
* 36 0
s 172
= 9 173
imp 174 13
all 175
imp 176 13
* 2 173
+ 178 7
= 25 179
imp 180 13
all 181
imp 182 13
imp 183 13
imp 177 184
imp 185 13
s 0
+ 187 2
= 188 54
imp 189 13
all 190
imp 191 13
* 187 85
s 193
= 9 194
imp 195 13
all 196
imp 197 13
v n7
* 2 194
+ 200 7
= 199 201
imp 202 13
all 203
imp 204 13
imp 205 13
imp 198 206
imp 207 13
s 187
* 209 85
s 210
= 18 211
imp 212 13
all 213
imp 214 13
* 2 211
+ 216 1
= 199 217
imp 218 13
all 219
imp 220 13
imp 221 13
imp 215 222
imp 223 13
v n5
+ 0 7
* 226 226
+ 227 0
= 225 228
= 25 5
v n15
s 231
= 9 232
imp 233 13
all 234
imp 235 13
v n9
s 237
= 38 238
imp 239 13
all 240
imp 241 13
* 1 2
= 243 11
imp 244 13
all 245
imp 246 13
= 2 36
imp 248 13
= 2 238
imp 249 250
imp 247 251
all 252
imp 253 13
imp 242 254
imp 255 13
* 238 2
= 257 231
imp 258 13
all 259
imp 260 13
= 257 7
imp 262 13
all 263
imp 264 13
imp 265 13
imp 261 266
imp 267 13
imp 268 13
imp 256 269
imp 270 13
v n21
s 272
v n12
* 273 274
v n14
= 275 276
v n11
+ 54 199
* 279 279
+ 280 54
+ 237 281
* 282 282
+ 283 237
+ 10 284
* 285 285
+ 286 10
+ 278 287
* 288 288
+ 289 278
+ 274 290
* 291 291
+ 292 274
s 293
+ 294 2
v n18
* 232 296
s 297
= 295 298
imp 299 13
all 300
imp 301 13
v n19
* 2 298
+ 304 293
= 303 305
imp 306 13
all 307
imp 308 13
imp 309 13
imp 302 310
imp 311 13
+ 7 1
* 313 313
+ 314 7
+ 0 315
* 316 316
+ 317 0
+ 25 318
* 319 319
+ 320 25
+ 225 321
* 322 322
+ 323 225
+ 85 324
* 325 325
+ 326 85
s 327
+ 328 2
v n13
s 330
* 331 296
s 332
= 329 333
imp 334 13
all 335
imp 336 13
* 2 333
+ 338 327
= 303 339
imp 340 13
all 341
imp 342 13
imp 343 13
imp 337 344
imp 345 13
* 278 25
* 10 225
+ 237 7
+ 54 0
+ 199 2
+ 85 1
+ 351 352
* 353 353
+ 354 351
+ 350 355
* 356 356
+ 357 350
+ 349 358
* 359 359
+ 360 349
+ 348 361
* 362 362
+ 363 348
+ 347 364
* 365 365
+ 366 347
= 330 367
imp 368 13
imp 346 369
imp 370 13
imp 371 13
imp 312 372
imp 373 13
imp 374 13
imp 277 375
imp 376 13
imp 377 13
all 378
imp 379 13
imp 380 13
all 381
imp 382 13
imp 383 13
all 384
imp 385 13
imp 386 13
all 387
imp 388 13
imp 389 13
all 390
imp 391 13
imp 392 13
all 393
imp 394 13
imp 395 13
all 396
imp 397 13
imp 398 13
all 399
imp 400 13
imp 401 13
all 402
imp 403 13
imp 404 13
all 405
imp 406 13
imp 407 13
all 408
imp 409 13
imp 410 13
all 411
imp 412 13
imp 413 13
all 414
imp 415 13
imp 271 416
imp 271 13
* 8 225
s 419
= 18 420
imp 421 13
all 422
imp 423 13
* 2 420
+ 425 1
= 85 426
imp 427 13
all 428
imp 429 13
imp 430 13
imp 424 431
imp 432 13
+ 7 5
* 434 434
+ 435 7
+ 0 436
* 437 437
+ 438 0
+ 25 439
* 440 440
+ 441 25
+ 225 442
* 443 443
+ 444 225
= 85 445
imp 446 13
all 447
imp 448 13
imp 449 13
all 450
imp 451 13
imp 452 13
all 453
imp 454 13
imp 455 13
all 456
imp 457 13
imp 458 13
all 459
imp 460 13
imp 461 13
all 462
imp 463 13
imp 464 13
imp 433 465
imp 466 13
imp 418 467
imp 468 13
imp 417 469
imp 470 13
imp 34 471
imp 236 472
all 473
all 474
imp 475 13
imp 230 476
imp 477 13
imp 478 13
imp 229 479
imp 480 13
imp 481 13
all 482
imp 483 13
imp 484 13
all 485
imp 486 13
imp 487 13
all 488
imp 489 13
imp 490 13
all 491
imp 492 13
imp 224 493
imp 208 494
imp 192 495
all 496
all 497
all 498
s 225
* 500 0
s 501
= 18 502
imp 503 13
all 504
imp 505 13
* 2 502
+ 507 1
= 25 508
imp 509 13
all 510
imp 511 13
imp 512 13
imp 506 513
imp 514 13
= 7 5
imp 34 464
imp 16 517
all 518
all 519
imp 520 13
imp 516 521
imp 522 13
imp 523 13
all 524
imp 525 13
imp 526 13
all 527
imp 528 13
imp 529 13
imp 515 530
imp 531 13
imp 532 13
imp 499 533
imp 534 13
imp 535 13
imp 186 536
imp 537 13
imp 538 13
imp 171 539
imp 540 13
= 38 199
imp 542 13
all 543
imp 544 13
s 54
+ 546 2
= 547 331
imp 548 13
all 549
imp 550 13
= 114 199
imp 552 13
all 553
imp 554 13
s 199
+ 556 2
s 276
= 557 558
imp 559 13
all 560
imp 561 13
s 315
+ 563 2
* 11 330
s 565
= 564 566
imp 567 13
all 568
imp 569 13
* 2 566
+ 571 315
= 276 572
imp 573 13
all 574
imp 575 13
imp 576 13
imp 570 577
imp 578 13
+ 25 0
* 580 580
+ 581 25
+ 225 582
* 583 583
+ 584 225
+ 85 585
* 586 586
+ 587 85
+ 199 588
* 589 589
+ 590 199
+ 54 591
* 592 592
+ 593 54
s 594
+ 595 2
* 238 1
s 597
= 596 598
imp 599 13
all 600
imp 601 13
* 2 598
+ 603 594
= 7 604
imp 605 13
all 606
imp 607 13
imp 608 13
imp 602 609
imp 610 13
imp 611 13
imp 579 612
imp 613 13
imp 614 13
all 615
imp 616 13
imp 617 13
all 618
imp 619 13
= 114 85
imp 621 13
all 622
imp 623 13
= 114 225
imp 625 13
all 626
imp 627 13
= 9 274
imp 629 13
all 630
imp 631 13
v n23
* 1 633
s 634
+ 635 2
= 636 65
imp 637 13
all 638
imp 639 13
+ 70 634
= 25 641
imp 642 13
all 643
imp 644 13
imp 645 13
imp 640 646
imp 647 13
imp 34 648
imp 632 649
all 650
all 651
+ 86 2
* 11 1
s 654
= 653 655
imp 656 13
all 657
imp 658 13
* 2 655
+ 660 85
= 7 661
imp 662 13
all 663
imp 664 13
imp 665 13
imp 659 666
imp 667 13
imp 668 13
imp 652 669
imp 670 13
imp 671 13
imp 53 672
imp 673 13
imp 674 13
all 675
imp 676 13
imp 677 13
all 678
imp 679 13
= 9 278
imp 681 13
all 682
imp 683 13
imp 684 649
all 685
all 686
+ 500 2
= 688 598
imp 689 13
all 690
imp 691 13
+ 603 225
= 7 693
imp 694 13
all 695
imp 696 13
imp 697 13
imp 692 698
imp 699 13
imp 700 13
imp 687 701
imp 702 13
imp 703 13
imp 53 704
imp 705 13
imp 706 13
all 707
imp 708 13
imp 709 13
all 710
imp 711 13
= 9 10
imp 713 13
all 714
imp 715 13
* 1 37
s 717
+ 718 2
= 719 65
imp 720 13
all 721
imp 722 13
+ 70 717
= 25 724
imp 725 13
all 726
imp 727 13
imp 728 13
imp 723 729
imp 730 13
imp 34 731
imp 716 732
all 733
all 734
* 546 1
s 736
= 84 737
imp 738 13
all 739
imp 740 13
* 2 737
+ 742 25
= 7 743
imp 744 13
all 745
imp 746 13
imp 747 13
imp 741 748
imp 749 13
imp 750 13
imp 735 751
imp 752 13
imp 753 13
imp 53 754
imp 755 13
imp 756 13
all 757
imp 758 13
imp 759 13
all 760
imp 761 13
= 9 237
imp 763 13
all 764
imp 765 13
imp 766 732
all 767
all 768
* 556 1
s 770
= 188 771
imp 772 13
all 773
imp 774 13
* 2 771
+ 776 0
= 7 777
imp 778 13
all 779
imp 780 13
imp 781 13
imp 775 782
imp 783 13
imp 784 13
imp 769 785
imp 786 13
imp 787 13
imp 53 788
imp 789 13
imp 790 13
all 791
imp 792 13
imp 793 13
all 794
imp 795 13
+ 10 2
= 797 25
imp 798 13
all 799
imp 800 13
+ 25 2
* 10 7
= 802 803
imp 804 13
all 805
imp 806 13
+ 237 2
= 808 0
imp 809 13
all 810
imp 811 13
+ 0 2
* 237 1
= 813 814
imp 815 13
all 816
imp 817 13
imp 818 13
imp 812 819
imp 820 13
imp 821 13
imp 807 822
imp 823 13
imp 824 13
imp 801 825
imp 826 13
imp 796 827
imp 762 828
imp 712 829
imp 680 830
all 831
all 832
all 833
all 834
imp 835 13
imp 628 836
imp 837 13
imp 838 13
imp 624 839
imp 840 13
imp 620 841
imp 562 842
imp 555 843
imp 551 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
imp 545 853
imp 541 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
= 38 225
imp 863 13
all 864
imp 865 13
= 243 85
imp 867 13
all 868
imp 869 13
= 2 225
imp 249 871
imp 870 872
all 873
imp 874 13
imp 866 875
imp 876 13
= 114 25
imp 878 13
all 879
imp 880 13
= 114 0
imp 882 13
all 883
imp 884 13
imp 119 13
all 886
imp 887 13
+ 54 2
= 889 36
imp 890 13
all 891
imp 892 13
= 7 35
imp 893 894
= 85 35
imp 896 894
* 1 330
s 898
+ 899 2
= 900 65
imp 901 13
all 902
imp 903 13
+ 70 898
= 25 905
imp 906 13
all 907
imp 908 13
imp 909 13
imp 904 910
imp 911 13
imp 34 912
imp 58 913
all 914
all 915
= 188 88
imp 917 13
all 918
imp 919 13
+ 93 0
= 7 921
imp 922 13
all 923
imp 924 13
imp 925 13
imp 920 926
imp 927 13
imp 928 13
imp 916 929
imp 930 13
imp 931 13
imp 53 932
imp 933 13
imp 934 13
all 935
imp 936 13
imp 937 13
all 938
imp 939 13
* 2 1
= 941 199
imp 942 13
imp 940 943
imp 944 13
imp 945 13
all 946
imp 947 13
= 38 54
imp 949 13
all 950
imp 951 13
imp 896 13
* 54 2
= 954 1
imp 955 13
all 956
imp 957 13
imp 958 13
imp 953 959
imp 952 960
imp 961 13
imp 948 962
imp 963 13
imp 964 13
imp 897 965
imp 966 13
imp 967 13
imp 895 968
imp 969 13
imp 970 13
all 971
imp 972 13
= 1 35
imp 893 974
= 25 35
imp 976 974
= 9 199
imp 978 13
all 979
imp 980 13
imp 981 913
all 982
all 983
* 500 1
s 985
= 188 986
imp 987 13
all 988
imp 989 13
* 2 986
+ 991 0
= 7 992
imp 993 13
all 994
imp 995 13
imp 996 13
imp 990 997
imp 998 13
imp 999 13
imp 984 1000
imp 1001 13
imp 1002 13
imp 53 1003
imp 1004 13
imp 1005 13
all 1006
imp 1007 13
imp 1008 13
all 1009
imp 1010 13
= 941 225
imp 1012 13
imp 1011 1013
imp 1014 13
imp 1015 13
all 1016
imp 1017 13
imp 976 13
imp 1019 959
imp 952 1020
imp 1021 13
imp 1018 1022
imp 1023 13
imp 1024 13
imp 977 1025
imp 1026 13
imp 1027 13
imp 975 1028
imp 1029 13
imp 1030 13
all 1031
imp 1032 13
= 1 2
imp 1033 1034
imp 973 1035
all 1036
all 1037
= 225 35
imp 1039 894
= 941 85
imp 1041 13
imp 940 1042
imp 1043 13
imp 1044 13
all 1045
imp 1046 13
imp 1039 13
imp 1048 959
imp 952 1049
imp 1050 13
imp 1047 1051
imp 1052 13
imp 1053 13
imp 1040 1054
imp 1055 13
imp 1056 13
imp 895 1057
imp 1058 13
imp 1059 13
all 1060
imp 1061 13
= 0 35
imp 1063 974
= 941 25
imp 1065 13
imp 1011 1066
imp 1067 13
imp 1068 13
all 1069
imp 1070 13
imp 1063 13
imp 1072 959
imp 952 1073
imp 1074 13
imp 1071 1075
imp 1076 13
imp 1077 13
imp 1064 1078
imp 1079 13
imp 1080 13
imp 975 1081
imp 1082 13
imp 1083 13
all 1084
imp 1085 13
imp 1086 1034
imp 1062 1087
all 1088
all 1089
* 85 225
= 1091 35
imp 1092 894
* 199 85
= 941 1094
imp 1095 13
imp 940 1096
imp 1097 13
imp 1098 13
all 1099
imp 1100 13
imp 1092 13
imp 1102 959
imp 952 1103
imp 1104 13
imp 1101 1105
imp 1106 13
imp 1107 13
imp 1093 1108
imp 1109 13
imp 1110 13
imp 895 1111
imp 1112 13
imp 1113 13
all 1114
imp 1115 13
* 25 0
= 1117 35
imp 1118 974
* 225 25
= 941 1120
imp 1121 13
imp 1011 1122
imp 1123 13
imp 1124 13
all 1125
imp 1126 13
imp 1118 13
imp 1128 959
imp 952 1129
imp 1130 13
imp 1127 1131
imp 1132 13
imp 1133 13
imp 1119 1134
imp 1135 13
imp 1136 13
imp 975 1137
imp 1138 13
imp 1139 13
all 1140
imp 1141 13
imp 1142 1034
imp 1116 1143
all 1144
all 1145
imp 1090 1146
imp 1038 1147
imp 888 1148
imp 118 1149
imp 885 1150
imp 881 1151
imp 877 1152
all 1153
all 1154
all 1155
all 1156
all 1157
= 276 5
= 9 273
imp 1160 13
all 1161
imp 1162 13
v n28
* 1 1164
s 1165
+ 1166 2
= 1167 65
imp 1168 13
all 1169
imp 1170 13
+ 70 1165
= 25 1172
imp 1173 13
all 1174
imp 1175 13
imp 1176 13
imp 1171 1177
imp 1178 13
imp 34 1179
imp 58 1180
all 1181
all 1182
imp 1183 102
imp 1184 13
imp 1185 13
imp 53 1186
imp 1187 13
imp 1188 13
all 1189
imp 1190 13
imp 1191 13
all 1192
imp 1193 13
imp 1194 150
imp 1195 13
imp 1196 13
all 1197
imp 1198 13
imp 1199 13
all 1200
imp 1201 13
imp 34 1202
imp 1163 1203
all 1204
all 1205
imp 1206 13
imp 1159 1207
imp 1208 13
imp 1209 13
all 1210
imp 1211 13
imp 1212 13
all 1213
imp 1214 13
+ 331 2
* 36 276
s 1217
= 1216 1218
imp 1219 13
all 1220
imp 1221 13
* 2 1218
+ 1223 330
= 231 1224
imp 1225 13
all 1226
imp 1227 13
imp 1228 13
imp 1222 1229
imp 1230 13
= 188 303
imp 1232 13
all 1233
imp 1234 13
* 187 59
s 1236
= 9 1237
imp 1238 13
all 1239
imp 1240 13
* 2 1237
+ 1242 7
= 296 1243
imp 1244 13
all 1245
imp 1246 13
imp 1247 13
imp 1241 1248
imp 1249 13
* 209 59
s 1251
= 18 1252
imp 1253 13
all 1254
imp 1255 13
* 2 1252
+ 1257 1
= 296 1258
imp 1259 13
all 1260
imp 1261 13
imp 1262 13
imp 1256 1263
imp 1264 13
v n26
s 1266
= 9 1267
imp 1268 13
all 1269
imp 1270 13
= 257 1266
imp 1272 13
all 1273
imp 1274 13
imp 1275 266
imp 1276 13
imp 1277 13
imp 256 1278
imp 1279 13
imp 1280 416
imp 1280 13
imp 1282 467
imp 1283 13
imp 1281 1284
imp 1285 13
imp 34 1286
imp 1271 1287
all 1288
all 1289
imp 1290 13
imp 230 1291
imp 1292 13
imp 1293 13
imp 229 1294
imp 1295 13
imp 1296 13
all 1297
imp 1298 13
imp 1299 13
all 1300
imp 1301 13
imp 1302 13
all 1303
imp 1304 13
imp 1305 13
all 1306
imp 1307 13
imp 1265 1308
imp 1250 1309
imp 1235 1310
all 1311
all 1312
all 1313
s 274
+ 1315 2
v n16
s 1317
* 1318 276
s 1319
= 1316 1320
imp 1321 13
all 1322
imp 1323 13
* 2 1320
+ 1325 274
= 231 1326
imp 1327 13
all 1328
imp 1329 13
imp 1330 13
imp 1324 1331
imp 1332 13
= 330 5
imp 1163 517
all 1335
all 1336
imp 1337 13
imp 1334 1338
imp 1339 13
imp 1340 13
all 1341
imp 1342 13
imp 1343 13
all 1344
imp 1345 13
imp 1346 13
imp 1333 1347
imp 1348 13
imp 1349 13
imp 1314 1350
imp 1351 13
imp 1352 13
imp 1231 1353
imp 1354 13
imp 1355 13
imp 1215 1356
imp 1357 13
= 38 296
imp 1359 13
all 1360
imp 1361 13
= 38 278
imp 1363 13
all 1364
imp 1365 13
= 243 274
imp 1367 13
all 1368
imp 1369 13
= 2 278
imp 249 1371
imp 1370 1372
all 1373
imp 1374 13
imp 1366 1375
imp 1376 13
= 114 10
imp 1378 13
all 1379
imp 1380 13
= 9 231
imp 1382 13
all 1383
imp 1384 13
imp 1385 649
all 1386
all 1387
* 331 1
s 1389
= 188 1390
imp 1391 13
all 1392
imp 1393 13
* 2 1390
+ 1395 0
= 7 1396
imp 1397 13
all 1398
imp 1399 13
imp 1400 13
imp 1394 1401
imp 1402 13
imp 1403 13
imp 1388 1404
imp 1405 13
imp 1406 13
imp 53 1407
imp 1408 13
imp 1409 13
all 1410
imp 1411 13
imp 1412 13
all 1413
imp 1414 13
* 330 1
+ 7 1416
* 330 2
+ 36 1418
= 1417 1419
imp 1420 13
all 1421
imp 1422 13
imp 1423 13
all 1424
imp 1425 13
imp 1426 13
imp 1415 1427
imp 1428 13
imp 1429 13
all 1430
imp 1431 13
= 18 278
imp 1433 13
all 1434
imp 1435 13
= 9 85
imp 1437 13
all 1438
imp 1439 13
v n24
* 1 1441
s 1442
+ 1443 2
= 1444 65
imp 1445 13
all 1446
imp 1447 13
+ 70 1442
= 25 1449
imp 1450 13
all 1451
imp 1452 13
imp 1453 13
imp 1448 1454
imp 1455 13
imp 34 1456
imp 1440 1457
all 1458
all 1459
* 83 1
s 1461
= 188 1462
imp 1463 13
all 1464
imp 1465 13
* 2 1462
+ 1467 0
= 7 1468
imp 1469 13
all 1470
imp 1471 13
imp 1472 13
imp 1466 1473
imp 1474 13
imp 1475 13
imp 1460 1476
imp 1477 13
imp 1478 13
imp 53 1479
imp 1480 13
imp 1481 13
all 1482
imp 1483 13
imp 1484 13
all 1485
imp 1486 13
* 276 1
+ 7 1488
* 276 2
+ 36 1490
= 1489 1491
imp 1492 13
all 1493
imp 1494 13
imp 1495 13
all 1496
imp 1497 13
imp 1498 13
imp 1487 1499
imp 1500 13
imp 1501 13
all 1502
imp 1503 13
imp 1504 13
imp 1436 1505
imp 888 1506
all 1507
= 38 237
imp 1509 13
all 1510
imp 1511 13
= 243 10
imp 1513 13
all 1514
imp 1515 13
= 2 237
imp 249 1517
imp 1516 1518
all 1519
imp 1520 13
imp 1512 1521
imp 1522 13
* 237 2
= 1524 59
imp 1525 13
all 1526
imp 1527 13
* 278 2
= 1529 237
imp 1530 13
all 1531
imp 1532 13
imp 1533 13
s 546
+ 1535 2
= 1536 1318
imp 1537 13
all 1538
imp 1539 13
= 808 546
imp 1541 13
all 1542
imp 1543 13
s 59
= 557 1545
imp 1546 13
all 1547
imp 1548 13
= 3 238
imp 1550 13
all 1551
imp 1552 13
= 38 1
imp 1554 13
all 1555
imp 1556 13
= 243 7
imp 1558 13
all 1559
imp 1560 13
= 2 1
imp 249 1562
imp 1561 1563
all 1564
imp 1565 13
imp 1557 1566
imp 1567 13
= 243 296
imp 1569 13
all 1570
imp 1571 13
= 243 54
imp 1573 13
all 1574
imp 1575 13
imp 1572 1576
imp 1568 1577
imp 1553 1578
all 1579
= 1524 199
imp 1581 13
all 1582
imp 1583 13
* 10 2
= 1585 199
imp 1586 13
all 1587
imp 1588 13
* 10 237
* 1590 2
= 1591 199
imp 1592 13
all 1593
imp 1594 13
imp 1589 1595
s 11
* 1597 1317
s 1598
= 564 1599
imp 1600 13
all 1601
imp 1602 13
* 2 1599
+ 1604 315
= 59 1605
imp 1606 13
all 1607
imp 1608 13
imp 1609 13
imp 1603 1610
imp 1611 13
imp 1612 612
imp 1613 13
imp 1614 13
all 1615
imp 1616 13
imp 1617 13
all 1618
imp 1619 13
= 38 546
imp 1621 13
all 1622
imp 1623 13
= 243 238
imp 1625 13
all 1626
imp 1627 13
= 2 546
imp 249 1629
imp 1628 1630
all 1631
imp 1632 13
imp 1624 1633
imp 1634 13
* 546 2
= 1636 59
imp 1637 13
all 1638
imp 1639 13
= 1636 199
imp 1641 13
all 1642
imp 1643 13
imp 1644 13
imp 1640 1645
imp 1646 13
imp 1647 13
imp 1635 1648
imp 1649 13
v n20
s 1651
* 1652 274
= 1653 303
s 633
v n29
* 1655 1656
s 1657
= 564 1658
imp 1659 13
all 1660
imp 1661 13
v n30
* 2 1658
+ 1664 315
= 1663 1665
imp 1666 13
all 1667
imp 1668 13
imp 1669 13
imp 1662 1670
imp 1671 13
+ 10 237
* 1673 1673
+ 1674 10
+ 278 1675
* 1676 1676
+ 1677 278
+ 274 1678
* 1679 1679
+ 1680 274
+ 330 1681
* 1682 1682
+ 1683 330
+ 276 1684
* 1685 1685
+ 1686 276
s 1687
+ 1688 2
v n22
s 1690
* 1691 1
s 1692
= 1689 1693
imp 1694 13
all 1695
imp 1696 13
* 2 1693
+ 1698 1687
= 7 1699
imp 1700 13
all 1701
imp 1702 13
imp 1703 13
imp 1697 1704
imp 1705 13
imp 1706 13
imp 1672 1707
imp 1708 13
imp 1709 13
all 1710
imp 1711 13
imp 1712 13
all 1713
imp 1714 13
* 232 1
s 1716
= 596 1717
imp 1718 13
all 1719
imp 1720 13
* 2 1717
+ 1722 594
= 7 1723
imp 1724 13
all 1725
imp 1726 13
imp 1727 13
imp 1721 1728
imp 1729 13
imp 1730 13
imp 1672 1731
imp 1732 13
imp 1733 13
all 1734
imp 1735 13
imp 1736 13
all 1737
imp 1738 13
+ 276 330
* 1740 1740
+ 1741 276
+ 231 1742
* 1743 1743
+ 1744 231
+ 1317 1745
* 1746 1746
+ 1747 1317
+ 59 1748
* 1749 1749
+ 1750 59
+ 296 1751
* 1752 1752
+ 1753 296
= 1754 367
imp 1755 13
imp 1739 1756
imp 1757 13
imp 1758 13
imp 1715 1759
imp 1760 13
imp 1761 13
imp 1654 1762
imp 1763 13
imp 1764 13
all 1765
imp 1766 13
imp 1767 13
all 1768
imp 1769 13
imp 1770 13
all 1771
imp 1772 13
imp 1773 13
all 1774
imp 1775 13
imp 1776 13
all 1777
imp 1778 13
imp 1779 13
all 1780
imp 1781 13
imp 1782 13
all 1783
imp 1784 13
imp 1785 13
all 1786
imp 1787 13
imp 1788 13
all 1789
imp 1790 13
imp 1791 13
all 1792
imp 1793 13
imp 1794 13
all 1795
imp 1796 13
imp 1797 13
all 1798
imp 1799 13
imp 1800 13
all 1801
imp 1802 13
imp 1650 1803
imp 1650 13
* 11 1317
s 1806
= 564 1807
imp 1808 13
all 1809
imp 1810 13
* 2 1807
+ 1812 315
= 59 1813
imp 1814 13
all 1815
imp 1816 13
imp 1817 13
imp 1811 1818
imp 1819 13
imp 1820 612
imp 1821 13
imp 1822 13
all 1823
imp 1824 13
imp 1825 13
all 1826
imp 1827 13
+ 199 85
* 1829 1829
+ 1830 199
+ 54 1831
* 1832 1832
+ 1833 54
+ 237 1834
* 1835 1835
+ 1836 237
+ 10 1837
* 1838 1838
+ 1839 10
+ 278 1840
* 1841 1841
+ 1842 278
= 1843 445
imp 1844 13
all 1845
imp 1846 13
imp 1847 13
all 1848
imp 1849 13
imp 1850 13
all 1851
imp 1852 13
imp 1853 13
all 1854
imp 1855 13
imp 1856 13
all 1857
imp 1858 13
imp 1859 13
all 1860
imp 1861 13
imp 1862 13
imp 1828 1863
imp 1864 13
imp 1805 1865
imp 1866 13
imp 1804 1867
imp 1868 13
+ 232 2
= 1870 1655
imp 1871 13
all 1872
imp 1873 13
+ 1317 2
= 1875 231
imp 1876 13
all 1877
imp 1878 13
s 1441
= 557 1880
imp 1881 13
all 1882
imp 1883 13
= 3 1317
imp 1885 13
all 1886
imp 1887 13
v n25
= 243 1889
imp 1890 13
all 1891
imp 1892 13
imp 1893 1576
imp 1568 1894
imp 1888 1895
all 1896
* 1317 2
= 1898 199
imp 1899 13
all 1900
imp 1901 13
* 59 2
= 1903 199
imp 1904 13
all 1905
imp 1906 13
* 59 1317
* 1908 2
= 1909 199
imp 1910 13
all 1911
imp 1912 13
imp 1907 1913
* 1545 633
s 1915
= 564 1916
imp 1917 13
all 1918
imp 1919 13
* 2 1916
+ 1921 315
= 1441 1922
imp 1923 13
all 1924
imp 1925 13
imp 1926 13
imp 1920 1927
imp 1928 13
imp 1929 612
imp 1930 13
imp 1931 13
all 1932
imp 1933 13
imp 1934 13
all 1935
imp 1936 13
+ 272 2
= 1938 36
imp 1939 13
all 1940
imp 1941 13
imp 1942 894
= 54 35
imp 1944 894
* 1 1266
s 1946
+ 1947 2
= 1948 65
imp 1949 13
all 1950
imp 1951 13
+ 70 1946
= 25 1953
imp 1954 13
all 1955
imp 1956 13
imp 1957 13
imp 1952 1958
imp 1959 13
imp 34 1960
imp 58 1961
all 1962
all 1963
imp 1964 929
imp 1965 13
imp 1966 13
imp 53 1967
imp 1968 13
imp 1969 13
all 1970
imp 1971 13
imp 1972 13
all 1973
imp 1974 13
= 941 237
imp 1976 13
imp 1975 1977
imp 1978 13
imp 1979 13
all 1980
imp 1981 13
= 38 272
imp 1983 13
all 1984
imp 1985 13
imp 1944 13
* 272 2
= 1988 1
imp 1989 13
all 1990
imp 1991 13
imp 1992 13
imp 1987 1993
imp 1986 1994
imp 1995 13
imp 1982 1996
imp 1997 13
imp 1998 13
imp 1945 1999
imp 2000 13
imp 2001 13
imp 1943 2002
imp 2003 13
imp 2004 13
all 2005
imp 2006 13
imp 1942 974
= 199 35
imp 2009 974
imp 981 1961
all 2011
all 2012
imp 2013 1000
imp 2014 13
imp 2015 13
imp 53 2016
imp 2017 13
imp 2018 13
all 2019
imp 2020 13
imp 2021 13
all 2022
imp 2023 13
= 941 54
imp 2025 13
imp 2024 2026
imp 2027 13
imp 2028 13
all 2029
imp 2030 13
imp 2009 13
imp 2032 1993
imp 1986 2033
imp 2034 13
imp 2031 2035
imp 2036 13
imp 2037 13
imp 2010 2038
imp 2039 13
imp 2040 13
imp 2008 2041
imp 2042 13
imp 2043 13
all 2044
imp 2045 13
imp 2046 1034
imp 2007 2047
all 2048
all 2049
imp 1937 2050
imp 1914 2051
imp 1902 2052
imp 1897 2053
imp 1884 2054
imp 555 2055
imp 1879 2056
imp 1874 2057
all 2058
all 2059
all 2060
all 2061
all 2062
all 2063
all 2064
= 556 54
imp 2066 13
+ 276 2
= 2068 36
imp 2069 13
all 2070
imp 2071 13
imp 2072 894
* 1 303
s 2074
+ 2075 2
= 2076 65
imp 2077 13
all 2078
imp 2079 13
+ 70 2074
= 25 2081
imp 2082 13
all 2083
imp 2084 13
imp 2085 13
imp 2080 2086
imp 2087 13
imp 34 2088
imp 58 2089
all 2090
all 2091
imp 2092 929
imp 2093 13
imp 2094 13
imp 53 2095
imp 2096 13
imp 2097 13
all 2098
imp 2099 13
imp 2100 13
all 2101
imp 2102 13
imp 2103 1977
imp 2104 13
imp 2105 13
all 2106
imp 2107 13
= 38 276
imp 2109 13
all 2110
imp 2111 13
= 1490 1
imp 2113 13
all 2114
imp 2115 13
imp 2116 13
imp 1987 2117
imp 2112 2118
imp 2119 13
imp 2108 2120
imp 2121 13
imp 2122 13
imp 1945 2123
imp 2124 13
imp 2125 13
imp 2073 2126
imp 2127 13
imp 2128 13
all 2129
imp 2130 13
imp 2072 974
imp 981 2089
all 2133
all 2134
imp 2135 1000
imp 2136 13
imp 2137 13
imp 53 2138
imp 2139 13
imp 2140 13
all 2141
imp 2142 13
imp 2143 13
all 2144
imp 2145 13
imp 2146 2026
imp 2147 13
imp 2148 13
all 2149
imp 2150 13
imp 2032 2117
imp 2112 2152
imp 2153 13
imp 2151 2154
imp 2155 13
imp 2156 13
imp 2010 2157
imp 2158 13
imp 2159 13
imp 2132 2160
imp 2161 13
imp 2162 13
all 2163
imp 2164 13
imp 2165 1034
imp 2131 2166
all 2167
all 2168
imp 2067 2169
imp 2065 2170
imp 1869 2171
imp 1620 2172
imp 1596 2173
imp 1584 2174
imp 1580 2175
imp 1549 2176
imp 555 2177
imp 1544 2178
imp 1540 2179
imp 1534 2180
imp 1528 2181
imp 1523 2182
imp 1508 2183
imp 1432 2184
imp 1381 2185
imp 1377 2186
imp 1362 2187
imp 1358 2188
all 2189
all 2190
all 2191
all 2192
all 2193
all 2194
all 2195
all 2196
all 2197
all 2198
all 2199
all 2200
all 2201
all 2202
all 2203
all 2204
all 2205
all 2206
imp 1158 2207
imp 862 2208"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 25 18
imp 114 89
all 115
imp 116 89
all 117
all 118
= 8 6
imp 120 89
all 121
imp 122 89
all 123
= 5 1
= 25 5
imp 126 89
all 127
imp 128 89
imp 125 129
all 130
all 131
v n3
+ 133 1
= 134 17
imp 135 89
all 136
imp 137 89
= 134 5
imp 139 89
all 140
imp 141 89
imp 129 142
imp 138 143
all 144
all 145
all 146
v n4
+ 148 1
= 149 133
imp 150 89
all 151
imp 152 89
+ 148 17
+ 154 1
+ 133 5
= 155 156
imp 157 89
all 158
imp 159 89
imp 129 160
imp 153 161
all 162
all 163
all 164
all 165
* 148 17
+ 167 1
* 133 5
= 168 169
imp 170 89
all 171
imp 172 89
imp 129 173
imp 153 174
all 175
all 176
all 177
all 178
+ 156 1
= 180 18
imp 181 89
all 182
imp 183 89
imp 184 138
all 185
all 186
all 187
s 17
+ 189 1
= 190 6
imp 191 89
all 192
imp 193 89
imp 129 194
all 195
all 196
= 7 5
imp 198 89
all 199
imp 200 89
imp 201 89
all 202
= 190 5
imp 204 89
all 205
imp 206 89
imp 125 89
imp 207 208
all 209
all 210
= 1 0
imp 212 89
s 1
= 5 214
imp 215 89
all 216
imp 217 89
imp 213 218
all 219
imp 129 89
= 8 17
imp 222 89
all 223
imp 224 89
imp 221 225
all 226
all 227
imp 208 207
imp 129 229
all 230
all 231
imp 225 125
imp 129 233
all 234
all 235
= 8 0
imp 237 212
all 238
all 239
* 17 214
* 5 214
= 241 242
imp 243 37
imp 138 244
all 245
all 246
all 247
all 244
all 249
all 250
+ 148 133
s 252
+ 253 1
= 254 18
imp 255 89
all 256
imp 257 89
* 252 252
+ 259 148
s 260
+ 261 1
* 18 18
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 258 268
all 269
all 270
all 271
all 272
+ 133 17
* 274 274
+ 275 133
* 8 8
+ 277 5
= 276 278
= 274 8
imp 279 280
all 281
all 282
all 283
all 284
= 133 5
= 17 1
imp 287 89
imp 286 288
imp 289 89
imp 279 290
all 291
all 292
all 293
all 294
s 51
+ 296 1
= 297 17
imp 298 89
all 299
imp 300 89
= 59 133
imp 302 89
all 303
imp 304 89
= 1 51
imp 306 89
= 1 17
imp 307 308
imp 305 309
all 310
imp 311 89
imp 301 312
imp 313 89
= 297 5
imp 315 89
all 316
imp 317 89
= 59 17
imp 319 89
all 320
imp 321 89
= 1 5
imp 307 323
imp 322 324
all 325
imp 326 89
imp 318 327
imp 328 89
= 70 5
imp 330 89
all 331
imp 332 89
imp 333 125
imp 125 333
imp 335 89
imp 334 336
imp 337 89
imp 329 338
imp 314 339
all 340
all 341
imp 237 89
all 343
imp 344 89
imp 345 212
all 346
imp 322 322
imp 102 348
all 349
imp 350 89
imp 92 351
imp 352 89
imp 353 89
imp 102 354
imp 355 89
all 356
+ 51 1
= 358 5
imp 359 89
all 360
imp 361 89
imp 362 218
all 363
= 358 6
imp 365 89
all 366
imp 367 89
all 368
s 133
= 7 370
imp 371 89
all 372
imp 373 89
* 370 1
+ 375 5
= 376 17
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
imp 383 89
all 384
imp 385 89
all 386
all 387
= 7 133
imp 389 89
all 390
imp 391 89
+ 69 1
= 393 133
imp 394 89
imp 392 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
imp 362 403
all 404
all 405
= 17 0
= 1 133
imp 407 408
= 358 133
imp 410 89
all 411
imp 412 89
* 133 1
+ 414 5
= 415 148
imp 416 89
all 417
imp 418 89
imp 419 89
imp 392 420
imp 421 89
imp 413 422
imp 423 89
imp 409 424
imp 425 89
imp 397 426
all 427
all 428
all 429
all 430
= 5 0
imp 432 308
= 358 17
imp 434 89
all 435
imp 436 89
= 7 17
imp 438 89
all 439
imp 440 89
+ 70 5
= 442 133
imp 443 89
all 444
imp 445 89
imp 446 89
imp 441 447
imp 448 89
imp 437 449
imp 450 89
imp 433 451
imp 452 89
imp 453 89
all 454
imp 455 89
all 456
all 457
imp 194 129
all 459
all 460
= 59 148
imp 462 89
all 463
imp 464 89
imp 305 322
imp 465 466
all 467
imp 468 89
imp 322 469
imp 470 89
imp 471 89
imp 305 472
imp 473 89
imp 465 322
imp 305 475
all 476
imp 477 89
imp 305 478
imp 479 89
imp 480 89
imp 322 481
imp 482 89
imp 474 483
all 484
all 485
all 486
= 414 17
imp 488 89
all 489
imp 490 89
= 414 18
imp 492 89
all 493
imp 494 89
= 414 5
imp 496 89
all 497
imp 498 89
imp 495 499
imp 491 500
all 501
all 502
all 503
imp 495 491
imp 499 505
all 506
all 507
all 508
+ 17 169
+ 0 414
= 510 511
imp 512 89
all 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 333
all 519
all 520
v n5
* 522 5
+ 148 523
* 522 1
+ 133 525
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
all 531
imp 532 89
+ 133 523
+ 17 525
= 534 535
imp 536 89
all 537
imp 538 89
imp 539 89
all 540
imp 541 89
= 524 535
imp 543 89
all 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 542 549
imp 533 550
all 551
all 552
all 553
all 554
* 148 5
+ 133 556
* 148 1
+ 17 558
= 557 559
imp 560 89
all 561
imp 562 89
imp 563 89
all 564
imp 565 89
+ 17 556
+ 133 558
= 567 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 566 575
all 576
all 577
all 578
= 558 133
imp 580 89
all 581
imp 582 89
imp 566 542
imp 583 584
all 585
all 586
all 587
all 588
imp 333 518
all 590
all 591
= 59 522
imp 593 89
all 594
imp 595 89
imp 596 322
imp 465 597
all 598
imp 599 89
imp 465 600
imp 601 89
imp 602 89
imp 305 603
imp 604 89
imp 305 597
all 606
imp 607 89
imp 465 608
imp 609 89
imp 610 89
imp 322 611
imp 612 89
imp 605 613
imp 533 614
all 615
all 616
all 617
all 618
imp 407 432
= 7 148
imp 621 89
all 622
imp 623 89
* 133 17
+ 625 1
= 626 148
imp 627 89
imp 624 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 413 633
imp 634 89
imp 620 635
imp 636 89
imp 397 637
all 638
all 639
all 640
all 641
imp 432 212
imp 437 400
imp 644 89
imp 643 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
all 651
imp 221 441
all 653
all 654
s 148
+ 656 1
s 522
= 657 658
imp 659 89
all 660
imp 661 89
* 656 5
+ 663 133
= 664 522
* 656 1
+ 666 17
= 667 522
imp 668 225
imp 665 669
imp 662 670
all 671
all 672
all 673
all 674
all 675
all 676
+ 370 1
= 678 522
imp 679 89
all 680
imp 681 89
* 148 133
+ 683 17
= 684 522
imp 685 89
imp 682 686
imp 687 89
= 7 522
imp 689 89
all 690
imp 691 89
+ 556 1
= 693 522
imp 694 89
imp 692 695
imp 696 89
imp 697 290
imp 688 698
all 699
all 700
all 701
all 702
all 703
all 704
imp 426 397
imp 637 706
imp 413 707
all 708
all 709
all 710
all 711
imp 426 394
imp 637 713
all 714
all 715
all 716
all 717
+ 148 414
= 510 719
imp 720 89
all 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 453 726
all 727
all 728
all 729
= 133 0
= 5 17
imp 731 732
= 358 148
imp 734 89
all 735
imp 736 89
= 190 148
imp 738 89
all 739
imp 740 89
+ 558 17
= 742 133
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
imp 737 749
imp 750 89
imp 733 751
imp 752 89
imp 596 475
all 754
imp 755 89
imp 305 756
imp 757 89
imp 758 89
imp 465 759
imp 760 89
imp 613 761
imp 753 762
all 763
all 764
all 765
all 766
= 25 133
imp 768 89
all 769
imp 770 89
imp 474 89
all 772
imp 773 89
imp 771 774
all 775
all 776
all 777
all 774
all 779
imp 333 499
imp 491 781
all 782
all 783
all 784
* 625 1
= 786 169
imp 787 89
all 788
imp 789 89
imp 333 790
all 791
all 792
all 793
imp 407 89
imp 790 333
imp 795 796
all 797
all 798
all 799
= 414 522
imp 801 89
all 802
imp 803 89
= 414 148
imp 805 89
all 806
imp 807 89
v n6
= 59 809
imp 810 89
all 811
imp 812 89
imp 596 465
imp 813 814
all 815
imp 816 89
imp 808 817
imp 818 89
imp 819 89
imp 804 820
imp 821 89
* 17 522
= 59 823
imp 824 89
all 825
imp 826 89
* 17 148
= 59 828
imp 829 89
all 830
imp 831 89
* 17 133
= 59 833
imp 834 89
all 835
imp 836 89
imp 832 837
imp 827 838
imp 822 839
all 840
all 841
all 842
all 843
all 844
all 335
all 846
imp 322 306
imp 305 848
all 849
= 55 17
imp 851 89
all 852
imp 853 89
= 59 51
imp 855 89
all 856
imp 857 89
imp 322 858
imp 305 859
all 860
imp 861 89
imp 97 862
imp 863 89
imp 864 89
imp 854 865
imp 866 89
imp 850 867
all 868
all 869
= 414 69
imp 871 89
all 872
imp 873 89
imp 491 874
all 875
all 876
all 877
imp 305 306
imp 322 879
all 880
= 59 625
imp 882 89
all 883
imp 884 89
imp 885 305
imp 305 885
imp 887 89
imp 886 888
imp 889 89
imp 881 890
all 891
all 892
all 893
imp 465 306
imp 322 895
all 896
imp 885 322
imp 322 885
imp 899 89
imp 898 900
imp 901 89
imp 897 902
all 903
all 904
all 905
= 8 133
imp 907 89
all 908
imp 909 89
imp 329 597
imp 910 911
all 912
= 8 148
imp 914 89
all 915
imp 916 89
imp 917 911
all 918
imp 913 919
imp 138 920
all 921
all 922
all 923
all 924
= 5 70
imp 926 362
imp 437 927
all 928
all 929
all 930
imp 926 225
imp 413 932
all 933
all 934
all 935
= 8 656
imp 937 89
all 938
imp 939 89
imp 596 305
imp 329 941
imp 940 942
all 943
= 297 370
imp 945 89
all 946
imp 947 89
= 59 656
imp 949 89
all 950
imp 951 89
= 1 370
imp 307 953
imp 952 954
all 955
imp 956 89
imp 948 957
imp 958 89
* 189 1
= 5 960
imp 961 919
imp 959 962
imp 944 963
all 964
all 965
all 966
all 967
= 297 522
imp 969 89
all 970
imp 971 89
= 1 522
imp 307 973
imp 813 974
all 975
imp 976 89
imp 972 977
imp 978 89
= 297 148
imp 980 89
all 981
imp 982 89
= 1 148
imp 307 984
imp 596 985
all 986
imp 987 89
imp 983 988
imp 989 89
= 148 133
imp 991 89
= 5 414
* 133 522
* 994 1
= 995 17
imp 996 89
all 997
imp 998 89
imp 491 999
= 995 5
imp 1001 89
all 1002
imp 1003 89
imp 499 1004
imp 1000 1005
imp 993 1006
imp 413 1007
imp 992 1008
imp 990 1009
imp 979 1010
all 1011
all 1012
all 1013
all 1014
all 1015
= 133 278
v n10
s 1018
= 190 1019
imp 1020 89
all 1021
imp 1022 89
* 189 133
s 1024
= 7 1025
imp 1026 89
all 1027
imp 1028 89
* 1 1025
+ 1030 5
= 148 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1029 1036
imp 1037 89
* 51 5
s 1039
= 297 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 51
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
v n8
= 190 1054
imp 1055 89
all 1056
imp 1057 89
v n17
* 5 1059
s 1060
+ 1061 1
s 189
* 1063 133
s 1064
= 1062 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 1060
= 148 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
imp 1038 1078
imp 1058 1079
all 1080
all 1081
s 809
* 1083 5
s 1084
= 657 1085
imp 1086 89
all 1087
imp 1088 89
* 1 1085
+ 1090 148
= 17 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1089 1096
imp 1097 89
imp 1098 89
imp 1082 1099
imp 1100 89
imp 1101 89
imp 1053 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 437 359
= 25 51
imp 1112 89
all 1113
imp 1114 89
imp 1115 212
imp 1116 89
imp 1111 1117
imp 1118 89
+ 51 0
* 1120 1120
+ 1121 51
+ 0 1122
* 1123 1123
+ 1124 0
+ 133 1125
* 1126 1126
+ 1127 133
+ 51 1128
* 1129 1129
+ 1130 51
+ 1 1131
* 1132 1132
+ 1133 1
= 17 1134
imp 1135 89
imp 1119 1136
imp 1137 89
imp 1138 89
imp 1110 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1038 1147
imp 1023 1148
all 1149
all 1150
imp 1151 89
imp 1017 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
* 51 133
s 1161
= 190 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 17
= 148 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
= 678 1054
imp 1176 89
all 1177
imp 1178 89
* 370 809
s 1180
= 190 1181
imp 1182 89
all 1183
imp 1184 89
v n7
* 1 1181
+ 1187 17
= 1186 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1185 1193
imp 1194 89
s 370
* 1196 809
s 1197
= 7 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 5
= 1186 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
= 522 276
= 148 278
v n15
s 1214
= 190 1215
imp 1216 89
all 1217
imp 1218 89
v n9
s 1220
= 297 1221
imp 1222 89
all 1223
imp 1224 89
= 59 1019
imp 1226 89
all 1227
imp 1228 89
= 1 1221
imp 307 1230
imp 1229 1231
all 1232
imp 1233 89
imp 1225 1234
imp 1235 89
* 1221 1
= 1237 1214
imp 1238 89
all 1239
imp 1240 89
= 1237 17
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1241 1246
imp 1247 89
imp 1248 89
imp 1236 1249
imp 1250 89
v n21
s 1252
v n12
* 1253 1254
v n14
= 1255 1256
v n11
+ 1054 1186
* 1259 1259
+ 1260 1054
+ 1220 1261
* 1262 1262
+ 1263 1220
+ 1018 1264
* 1265 1265
+ 1266 1018
+ 1258 1267
* 1268 1268
+ 1269 1258
+ 1254 1270
* 1271 1271
+ 1272 1254
s 1273
+ 1274 1
v n18
* 1215 1276
s 1277
= 1275 1278
imp 1279 89
all 1280
imp 1281 89
v n19
* 1 1278
+ 1284 1273
= 1283 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1282 1290
imp 1291 89
+ 133 264
* 1293 1293
+ 1294 133
+ 148 1295
* 1296 1296
+ 1297 148
+ 522 1298
* 1299 1299
+ 1300 522
+ 809 1301
* 1302 1302
+ 1303 809
s 1304
+ 1305 1
v n13
s 1307
* 1308 1276
s 1309
= 1306 1310
imp 1311 89
all 1312
imp 1313 89
* 1 1310
+ 1315 1304
= 1283 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1314 1321
imp 1322 89
* 1258 148
* 1018 522
+ 1220 17
+ 1054 133
+ 1186 1
+ 809 5
+ 1328 1329
* 1330 1330
+ 1331 1328
+ 1327 1332
* 1333 1333
+ 1334 1327
+ 1326 1335
* 1336 1336
+ 1337 1326
+ 1325 1338
* 1339 1339
+ 1340 1325
+ 1324 1341
* 1342 1342
+ 1343 1324
= 1307 1344
imp 1345 89
imp 1323 1346
imp 1347 89
imp 1348 89
imp 1292 1349
imp 1350 89
imp 1351 89
imp 1257 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1251 1393
imp 1251 89
* 189 522
s 1396
= 7 1397
imp 1398 89
all 1399
imp 1400 89
* 1 1397
+ 1402 5
= 809 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1401 1408
imp 1409 89
+ 17 278
* 1411 1411
+ 1412 17
+ 133 1413
* 1414 1414
+ 1415 133
+ 148 1416
* 1417 1417
+ 1418 148
+ 522 1419
* 1420 1420
+ 1421 522
= 809 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1410 1442
imp 1443 89
imp 1395 1444
imp 1445 89
imp 1394 1446
imp 1447 89
imp 1038 1448
imp 1219 1449
all 1450
all 1451
imp 1452 89
imp 1213 1453
imp 1454 89
imp 1455 89
imp 1212 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1211 1470
imp 1195 1471
imp 1179 1472
all 1473
all 1474
all 1475
* 658 133
s 1477
= 7 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 5
= 148 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
= 17 278
imp 1038 1441
imp 1023 1493
all 1494
all 1495
imp 1496 89
imp 1492 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1491 1506
imp 1507 89
imp 1508 89
imp 1476 1509
imp 1510 89
imp 1511 89
imp 1175 1512
imp 1513 89
imp 1514 89
imp 1160 1515
imp 1516 89
= 297 1186
imp 1518 89
all 1519
imp 1520 89
s 1054
+ 1522 1
= 1523 1308
imp 1524 89
all 1525
imp 1526 89
= 358 1186
imp 1528 89
all 1529
imp 1530 89
s 1186
+ 1532 1
s 1256
= 1533 1534
imp 1535 89
all 1536
imp 1537 89
s 264
+ 1539 1
* 1019 1307
s 1541
= 1540 1542
imp 1543 89
all 1544
imp 1545 89
* 1 1542
+ 1547 264
= 1256 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1546 1553
imp 1554 89
+ 522 260
* 1556 1556
+ 1557 522
+ 809 1558
* 1559 1559
+ 1560 809
+ 1186 1561
* 1562 1562
+ 1563 1186
+ 1054 1564
* 1565 1565
+ 1566 1054
s 1567
+ 1568 1
* 1221 5
s 1570
= 1569 1571
imp 1572 89
all 1573
imp 1574 89
* 1 1571
+ 1576 1567
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1575 1582
imp 1583 89
imp 1584 89
imp 1555 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 358 809
imp 1594 89
all 1595
imp 1596 89
= 358 522
imp 1598 89
all 1599
imp 1600 89
= 190 1254
imp 1602 89
all 1603
imp 1604 89
v n23
* 5 1606
s 1607
+ 1608 1
= 1609 1065
imp 1610 89
all 1611
imp 1612 89
+ 1070 1607
= 148 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1613 1619
imp 1620 89
imp 1038 1621
imp 1605 1622
all 1623
all 1624
+ 1083 1
* 1019 5
s 1627
= 1626 1628
imp 1629 89
all 1630
imp 1631 89
* 1 1628
+ 1633 809
= 17 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1632 1639
imp 1640 89
imp 1641 89
imp 1625 1642
imp 1643 89
imp 1644 89
imp 1053 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
= 190 1258
imp 1654 89
all 1655
imp 1656 89
imp 1657 1622
all 1658
all 1659
+ 658 1
= 1661 1571
imp 1662 89
all 1663
imp 1664 89
+ 1576 522
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 1673 89
imp 1660 1674
imp 1675 89
imp 1676 89
imp 1053 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
= 190 1018
imp 1686 89
all 1687
imp 1688 89
* 5 296
s 1690
+ 1691 1
= 1692 1065
imp 1693 89
all 1694
imp 1695 89
+ 1070 1690
= 148 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1696 1702
imp 1703 89
imp 1038 1704
imp 1689 1705
all 1706
all 1707
* 1522 5
s 1709
= 657 1710
imp 1711 89
all 1712
imp 1713 89
* 1 1710
+ 1715 148
= 17 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1714 1721
imp 1722 89
imp 1723 89
imp 1708 1724
imp 1725 89
imp 1726 89
imp 1053 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
= 190 1220
imp 1736 89
all 1737
imp 1738 89
imp 1739 1705
all 1740
all 1741
* 1532 5
s 1743
= 678 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 133
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1757 89
imp 1742 1758
imp 1759 89
imp 1760 89
imp 1053 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
+ 1018 1
= 1770 148
imp 1771 89
all 1772
imp 1773 89
* 1018 17
= 149 1775
imp 1776 89
all 1777
imp 1778 89
+ 1220 1
= 1780 133
imp 1781 89
all 1782
imp 1783 89
* 1220 5
= 134 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1784 1790
imp 1791 89
imp 1792 89
imp 1779 1793
imp 1794 89
imp 1795 89
imp 1774 1796
imp 1797 89
imp 1769 1798
imp 1735 1799
imp 1685 1800
imp 1653 1801
all 1802
all 1803
all 1804
all 1805
imp 1806 89
imp 1601 1807
imp 1808 89
imp 1809 89
imp 1597 1810
imp 1811 89
imp 1593 1812
imp 1538 1813
imp 1531 1814
imp 1527 1815
all 1816
all 1817
all 1818
all 1819
all 1820
all 1821
all 1822
all 1823
imp 1521 1824
imp 1517 1825
all 1826
all 1827
all 1828
all 1829
all 1830
all 1831
all 1832
imp 1833 1826
all 1834
all 1835
all 1836
all 1837
all 1838
all 1839
all 1840
+ 1054 1
= 1842 51
imp 1843 89
all 1844
imp 1845 89
imp 1846 407
= 809 0
imp 1848 407
* 5 1307
s 1850
+ 1851 1
= 1852 1065
imp 1853 89
all 1854
imp 1855 89
+ 1070 1850
= 148 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 1038 1864
imp 1058 1865
all 1866
all 1867
= 678 1085
imp 1869 89
all 1870
imp 1871 89
+ 1090 133
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
imp 1880 89
imp 1868 1881
imp 1882 89
imp 1883 89
imp 1053 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
= 64 1186
imp 1893 89
imp 1892 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
= 297 1054
imp 1900 89
all 1901
imp 1902 89
imp 1848 89
* 1054 1
= 1905 5
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1903 1911
imp 1912 89
imp 1899 1913
imp 1914 89
imp 1915 89
imp 1849 1916
imp 1917 89
imp 1918 89
imp 1847 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1846 432
= 148 0
imp 1926 432
= 190 1186
imp 1928 89
all 1929
imp 1930 89
imp 1931 1865
all 1932
all 1933
* 658 5
s 1935
= 678 1936
imp 1937 89
all 1938
imp 1939 89
* 1 1936
+ 1941 133
= 17 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1940 1947
imp 1948 89
imp 1949 89
imp 1934 1950
imp 1951 89
imp 1952 89
imp 1053 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
= 64 522
imp 1962 89
imp 1961 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1926 89
imp 1969 1910
imp 1903 1970
imp 1971 89
imp 1968 1972
imp 1973 89
imp 1974 89
imp 1927 1975
imp 1976 89
imp 1977 89
imp 1925 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 125
imp 1924 1984
all 1985
all 1986
= 522 0
imp 1988 407
= 64 809
imp 1990 89
imp 1892 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1988 89
imp 1997 1910
imp 1903 1998
imp 1999 89
imp 1996 2000
imp 2001 89
imp 2002 89
imp 1989 2003
imp 2004 89
imp 2005 89
imp 1847 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 731 432
= 64 148
imp 2013 89
imp 1961 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 731 89
imp 2020 1910
imp 1903 2021
imp 2022 89
imp 2019 2023
imp 2024 89
imp 2025 89
imp 2012 2026
imp 2027 89
imp 2028 89
imp 1925 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 125
imp 2011 2035
all 2036
all 2037
* 809 522
= 2039 0
imp 2040 407
* 1186 809
= 64 2042
imp 2043 89
imp 1892 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2040 89
imp 2050 1910
imp 1903 2051
imp 2052 89
imp 2049 2053
imp 2054 89
imp 2055 89
imp 2041 2056
imp 2057 89
imp 2058 89
imp 1847 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
= 683 0
imp 2065 432
* 522 148
= 64 2067
imp 2068 89
imp 1961 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2065 89
imp 2075 1910
imp 1903 2076
imp 2077 89
imp 2074 2078
imp 2079 89
imp 2080 89
imp 2066 2081
imp 2082 89
imp 2083 89
imp 1925 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 125
imp 2064 2090
all 2091
all 2092
imp 2038 2093
imp 1987 2094
imp 362 2095
imp 437 2096
imp 413 2097
imp 737 2098
imp 979 2099
all 2100
all 2101
all 2102
all 2103
all 2104
imp 2105 2100
all 2106
all 2107
all 2108
all 2109
all 2110
+ 809 1
= 2112 51
imp 2113 89
all 2114
imp 2115 89
imp 2116 407
imp 1926 407
* 5 1258
s 2119
+ 2120 1
= 2121 1065
imp 2122 89
all 2123
imp 2124 89
+ 1070 2119
= 148 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2125 2131
imp 2132 89
imp 1038 2133
imp 1058 2134
all 2135
all 2136
imp 2137 1881
imp 2138 89
imp 2139 89
imp 1053 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 1963
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
= 297 809
imp 2154 89
all 2155
imp 2156 89
* 809 1
= 2158 5
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 1969 2163
imp 2157 2164
imp 2165 89
imp 2153 2166
imp 2167 89
imp 2168 89
imp 2118 2169
imp 2170 89
imp 2171 89
imp 2117 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2116 432
imp 1931 2134
all 2179
all 2180
imp 2181 1950
imp 2182 89
imp 2183 89
imp 1053 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 2014
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2020 2163
imp 2157 2198
imp 2199 89
imp 2197 2200
imp 2201 89
imp 2202 89
imp 2012 2203
imp 2204 89
imp 2205 89
imp 2178 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 125
imp 2177 2212
all 2213
all 2214
imp 731 407
imp 2148 2014
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 2200
imp 2222 89
imp 2223 89
imp 2216 2224
imp 2225 89
imp 2226 89
imp 2117 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2192 1963
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 2166
imp 2238 89
imp 2239 89
imp 1927 2240
imp 2241 89
imp 2242 89
imp 2178 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 125
imp 2232 2249
all 2250
all 2251
imp 2215 2252
all 2253
all 2254
all 2255
= 1256 278
= 190 1253
imp 2258 89
all 2259
imp 2260 89
v n28
* 5 2262
s 2263
+ 2264 1
= 2265 1065
imp 2266 89
all 2267
imp 2268 89
+ 1070 2263
= 148 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
imp 1038 2277
imp 1058 2278
all 2279
all 2280
imp 2281 1099
imp 2282 89
imp 2283 89
imp 1053 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 1139
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 1038 2300
imp 2261 2301
all 2302
all 2303
imp 2304 89
imp 2257 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
+ 1308 1
* 51 1256
s 2315
= 2314 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 1307
= 1214 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
= 678 1283
imp 2330 89
all 2331
imp 2332 89
* 370 1059
s 2334
= 190 2335
imp 2336 89
all 2337
imp 2338 89
* 1 2335
+ 2340 17
= 1276 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2339 2346
imp 2347 89
* 1196 1059
s 2349
= 7 2350
imp 2351 89
all 2352
imp 2353 89
* 1 2350
+ 2355 5
= 1276 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2354 2361
imp 2362 89
v n26
s 2364
= 190 2365
imp 2366 89
all 2367
imp 2368 89
= 1237 2364
imp 2370 89
all 2371
imp 2372 89
imp 2373 1246
imp 2374 89
imp 2375 89
imp 1236 2376
imp 2377 89
imp 2378 1393
imp 2378 89
imp 2380 1444
imp 2381 89
imp 2379 2382
imp 2383 89
imp 1038 2384
imp 2369 2385
all 2386
all 2387
imp 2388 89
imp 1213 2389
imp 2390 89
imp 2391 89
imp 1212 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2363 2406
imp 2348 2407
imp 2333 2408
all 2409
all 2410
all 2411
s 1254
+ 2413 1
v n16
s 2415
* 2416 1256
s 2417
= 2414 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 1254
= 1214 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
= 1307 278
imp 2261 1493
all 2433
all 2434
imp 2435 89
imp 2432 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2431 2445
imp 2446 89
imp 2447 89
imp 2412 2448
imp 2449 89
imp 2450 89
imp 2329 2451
imp 2452 89
imp 2453 89
imp 2313 2454
imp 2455 89
= 297 1276
imp 2457 89
all 2458
imp 2459 89
= 297 1258
imp 2461 89
all 2462
imp 2463 89
= 59 1254
imp 2465 89
all 2466
imp 2467 89
= 1 1258
imp 307 2469
imp 2468 2470
all 2471
imp 2472 89
imp 2464 2473
imp 2474 89
= 358 1018
imp 2476 89
all 2477
imp 2478 89
= 190 1214
imp 2480 89
all 2481
imp 2482 89
imp 2483 1622
all 2484
all 2485
* 1308 5
s 2487
= 678 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 133
= 17 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
imp 2501 89
imp 2486 2502
imp 2503 89
imp 2504 89
imp 1053 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
* 1307 5
+ 17 2514
* 1307 1
+ 51 2516
= 2515 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2513 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
= 7 1258
imp 2531 89
all 2532
imp 2533 89
= 190 809
imp 2535 89
all 2536
imp 2537 89
v n24
* 5 2539
s 2540
+ 2541 1
= 2542 1065
imp 2543 89
all 2544
imp 2545 89
+ 1070 2540
= 148 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2546 2552
imp 2553 89
imp 1038 2554
imp 2538 2555
all 2556
all 2557
s 663
= 678 2559
imp 2560 89
all 2561
imp 2562 89
* 1 2559
+ 2564 133
= 17 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2563 2570
imp 2571 89
imp 2572 89
imp 2558 2573
imp 2574 89
imp 2575 89
imp 1053 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
* 1256 5
+ 17 2585
* 1256 1
+ 51 2587
= 2586 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2584 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2534 2602
imp 362 2603
all 2604
= 297 1220
imp 2606 89
all 2607
imp 2608 89
= 59 1018
imp 2610 89
all 2611
imp 2612 89
= 1 1220
imp 307 2614
imp 2613 2615
all 2616
imp 2617 89
imp 2609 2618
imp 2619 89
* 1220 1
= 2621 1059
imp 2622 89
all 2623
imp 2624 89
* 1258 1
= 2626 1220
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
s 1522
+ 2632 1
= 2633 2416
imp 2634 89
all 2635
imp 2636 89
= 1780 1522
imp 2638 89
all 2639
imp 2640 89
s 1059
= 1533 2642
imp 2643 89
all 2644
imp 2645 89
= 8 1221
imp 2647 89
all 2648
imp 2649 89
= 59 1276
imp 2651 89
all 2652
imp 2653 89
= 59 1054
imp 2655 89
all 2656
imp 2657 89
imp 2654 2658
imp 329 2659
imp 2650 2660
all 2661
= 2621 1186
imp 2663 89
all 2664
imp 2665 89
* 1018 1
= 2667 1186
imp 2668 89
all 2669
imp 2670 89
* 1018 1220
* 2672 1
= 2673 1186
imp 2674 89
all 2675
imp 2676 89
imp 2671 2677
s 1019
* 2679 2415
s 2680
= 1540 2681
imp 2682 89
all 2683
imp 2684 89
* 1 2681
+ 2686 264
= 1059 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2685 2692
imp 2693 89
imp 2694 1585
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
= 297 1522
imp 2703 89
all 2704
imp 2705 89
= 59 1221
imp 2707 89
all 2708
imp 2709 89
= 1 1522
imp 307 2711
imp 2710 2712
all 2713
imp 2714 89
imp 2706 2715
imp 2716 89
* 1522 1
= 2718 1059
imp 2719 89
all 2720
imp 2721 89
= 2718 1186
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2722 2727
imp 2728 89
imp 2729 89
imp 2717 2730
imp 2731 89
v n20
s 2733
* 2734 1254
= 2735 1283
s 1606
v n29
* 2737 2738
s 2739
= 1540 2740
imp 2741 89
all 2742
imp 2743 89
v n30
* 1 2740
+ 2746 264
= 2745 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2744 2752
imp 2753 89
+ 1018 1220
* 2755 2755
+ 2756 1018
+ 1258 2757
* 2758 2758
+ 2759 1258
+ 1254 2760
* 2761 2761
+ 2762 1254
+ 1307 2763
* 2764 2764
+ 2765 1307
+ 1256 2766
* 2767 2767
+ 2768 1256
s 2769
+ 2770 1
v n22
s 2772
* 2773 5
s 2774
= 2771 2775
imp 2776 89
all 2777
imp 2778 89
* 1 2775
+ 2780 2769
= 17 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2779 2786
imp 2787 89
imp 2788 89
imp 2754 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
* 1215 5
s 2798
= 1569 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 1567
= 17 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 89
imp 2754 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
+ 1256 1307
* 2822 2822
+ 2823 1256
+ 1214 2824
* 2825 2825
+ 2826 1214
+ 2415 2827
* 2828 2828
+ 2829 2415
+ 1059 2830
* 2831 2831
+ 2832 1059
+ 1276 2833
* 2834 2834
+ 2835 1276
= 2836 1344
imp 2837 89
imp 2821 2838
imp 2839 89
imp 2840 89
imp 2797 2841
imp 2842 89
imp 2843 89
imp 2736 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2732 2885
imp 2732 89
* 1019 2415
s 2888
= 1540 2889
imp 2890 89
all 2891
imp 2892 89
* 1 2889
+ 2894 264
= 1059 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
imp 2902 1585
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
+ 1186 809
* 2911 2911
+ 2912 1186
+ 1054 2913
* 2914 2914
+ 2915 1054
+ 1220 2916
* 2917 2917
+ 2918 1220
+ 1018 2919
* 2920 2920
+ 2921 1018
+ 1258 2922
* 2923 2923
+ 2924 1258
= 2925 1422
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2910 2945
imp 2946 89
imp 2887 2947
imp 2948 89
imp 2886 2949
imp 2950 89
+ 1215 1
= 2952 2737
imp 2953 89
all 2954
imp 2955 89
+ 2415 1
= 2957 1214
imp 2958 89
all 2959
imp 2960 89
s 2539
= 1533 2962
imp 2963 89
all 2964
imp 2965 89
= 8 2415
imp 2967 89
all 2968
imp 2969 89
v n25
= 59 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 2658
imp 329 2976
imp 2970 2977
all 2978
* 2415 1
= 2980 1186
imp 2981 89
all 2982
imp 2983 89
* 1059 1
= 2985 1186
imp 2986 89
all 2987
imp 2988 89
* 1059 2415
* 2990 1
= 2991 1186
imp 2992 89
all 2993
imp 2994 89
imp 2989 2995
* 2642 1606
s 2997
= 1540 2998
imp 2999 89
all 3000
imp 3001 89
* 1 2998
+ 3003 264
= 2539 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3002 3009
imp 3010 89
imp 3011 1585
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
+ 1252 1
= 3020 51
imp 3021 89
all 3022
imp 3023 89
imp 3024 407
= 1054 0
imp 3026 407
* 5 2364
s 3028
+ 3029 1
= 3030 1065
imp 3031 89
all 3032
imp 3033 89
+ 1070 3028
= 148 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 1038 3042
imp 1058 3043
all 3044
all 3045
imp 3046 1881
imp 3047 89
imp 3048 89
imp 1053 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
= 64 1220
imp 3058 89
imp 3057 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
= 297 1252
imp 3065 89
all 3066
imp 3067 89
imp 3026 89
* 1252 1
= 3070 5
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3069 3075
imp 3068 3076
imp 3077 89
imp 3064 3078
imp 3079 89
imp 3080 89
imp 3027 3081
imp 3082 89
imp 3083 89
imp 3025 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3024 432
= 1186 0
imp 3091 432
imp 1931 3043
all 3093
all 3094
imp 3095 1950
imp 3096 89
imp 3097 89
imp 1053 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
= 64 1054
imp 3107 89
imp 3106 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3091 89
imp 3114 3075
imp 3068 3115
imp 3116 89
imp 3113 3117
imp 3118 89
imp 3119 89
imp 3092 3120
imp 3121 89
imp 3122 89
imp 3090 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 125
imp 3089 3129
all 3130
all 3131
imp 3019 3132
imp 2996 3133
imp 2984 3134
imp 2979 3135
imp 2966 3136
imp 1531 3137
imp 2961 3138
imp 2956 3139
all 3140
all 3141
all 3142
all 3143
all 3144
all 3145
all 3146
= 1532 1054
imp 3148 89
+ 1256 1
= 3150 51
imp 3151 89
all 3152
imp 3153 89
imp 3154 407
* 5 1283
s 3156
+ 3157 1
= 3158 1065
imp 3159 89
all 3160
imp 3161 89
+ 1070 3156
= 148 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 1038 3170
imp 1058 3171
all 3172
all 3173
imp 3174 1881
imp 3175 89
imp 3176 89
imp 1053 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 3059
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
= 297 1256
imp 3191 89
all 3192
imp 3193 89
= 2587 5
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3069 3199
imp 3194 3200
imp 3201 89
imp 3190 3202
imp 3203 89
imp 3204 89
imp 3027 3205
imp 3206 89
imp 3207 89
imp 3155 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3154 432
imp 1931 3171
all 3215
all 3216
imp 3217 1950
imp 3218 89
imp 3219 89
imp 1053 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 3108
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3114 3199
imp 3194 3234
imp 3235 89
imp 3233 3236
imp 3237 89
imp 3238 89
imp 3092 3239
imp 3240 89
imp 3241 89
imp 3214 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 125
imp 3213 3248
all 3249
all 3250
imp 3149 3251
imp 3147 3252
imp 2951 3253
imp 2702 3254
imp 2678 3255
imp 2666 3256
imp 2662 3257
imp 2646 3258
imp 1531 3259
imp 2641 3260
imp 2637 3261
imp 2631 3262
imp 2625 3263
imp 2620 3264
imp 2605 3265
imp 2530 3266
imp 2479 3267
imp 2475 3268
imp 2460 3269
imp 2456 3270
imp 2105 3271
imp 1833 3272
all 3273
all 3274
all 3275
all 3276
all 3277
all 3278
all 3279
all 3280
all 3281
all 3282
all 3283
all 3284
all 3285
all 3286
all 3287
all 3288
all 3289
all 3290
= 1214 278
= 190 2773
imp 3293 89
all 3294
imp 3295 89
* 5 2738
s 3297
+ 3298 1
= 3299 1065
imp 3300 89
all 3301
imp 3302 89
+ 1070 3297
= 148 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3303 3309
imp 3310 89
imp 1038 3311
imp 1058 3312
all 3313
all 3314
imp 3315 1099
imp 3316 89
imp 3317 89
imp 1053 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 1139
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 1038 3334
imp 3296 3335
all 3336
all 3337
imp 3338 89
imp 3292 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
+ 1534 1
* 51 1214
s 3349
= 3348 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 1256
= 2415 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
= 678 2733
imp 3364 89
all 3365
imp 3366 89
* 370 1276
s 3368
= 190 3369
imp 3370 89
all 3371
imp 3372 89
* 1 3369
+ 3374 17
= 1283 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3373 3380
imp 3381 89
* 1196 1276
s 3383
= 7 3384
imp 3385 89
all 3386
imp 3387 89
* 1 3384
+ 3389 5
= 1283 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3388 3395
imp 3396 89
v n27
s 3398
= 190 3399
imp 3400 89
all 3401
imp 3402 89
= 1237 3398
imp 3404 89
all 3405
imp 3406 89
imp 3407 1246
imp 3408 89
imp 3409 89
imp 1236 3410
imp 3411 89
imp 3412 1393
imp 3412 89
imp 3414 1444
imp 3415 89
imp 3413 3416
imp 3417 89
imp 1038 3418
imp 3403 3419
all 3420
all 3421
imp 3422 89
imp 1213 3423
imp 3424 89
imp 3425 89
imp 1212 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3397 3440
imp 3382 3441
imp 3367 3442
all 3443
all 3444
all 3445
* 2642 1214
s 3447
= 2314 3448
imp 3449 89
all 3450
imp 3451 89
* 1 3448
+ 3453 1307
= 2415 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3452 3459
imp 3460 89
imp 3296 1493
all 3462
all 3463
imp 3464 89
imp 2257 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3461 3474
imp 3475 89
imp 3476 89
imp 3446 3477
imp 3478 89
imp 3479 89
imp 3363 3480
imp 3481 89
imp 3482 89
imp 3347 3483
imp 3484 89
= 297 1283
imp 3486 89
all 3487
imp 3488 89
= 297 1254
imp 3490 89
all 3491
imp 3492 89
= 59 1307
imp 3494 89
all 3495
imp 3496 89
= 1 1254
imp 307 3498
imp 3497 3499
all 3500
imp 3501 89
imp 3493 3502
imp 3503 89
= 358 1258
imp 3505 89
all 3506
imp 3507 89
= 190 2415
imp 3509 89
all 3510
imp 3511 89
imp 3512 2555
all 3513
all 3514
* 1534 5
s 3516
= 678 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 133
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
imp 3530 89
imp 3515 3531
imp 3532 89
imp 3533 89
imp 1053 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 2596
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
= 7 1254
imp 3548 89
all 3549
imp 3550 89
* 5 2971
s 3552
+ 3553 1
= 3554 1065
imp 3555 89
all 3556
imp 3557 89
+ 1070 3552
= 148 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3558 3564
imp 3565 89
imp 1038 3566
imp 2538 3567
all 3568
all 3569
imp 3570 2573
imp 3571 89
imp 3572 89
imp 1053 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
* 1214 5
+ 17 3582
* 1214 1
+ 51 3584
= 3583 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3581 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3551 3599
imp 362 3600
all 3601
= 297 1018
imp 3603 89
all 3604
imp 3605 89
= 59 1258
imp 3607 89
all 3608
imp 3609 89
= 1 1018
imp 307 3611
imp 3610 3612
all 3613
imp 3614 89
imp 3606 3615
imp 3616 89
= 2667 1276
imp 3618 89
all 3619
imp 3620 89
* 1254 1
= 3622 1018
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
s 1221
+ 3628 1
= 3629 2642
imp 3630 89
all 3631
imp 3632 89
= 1770 1221
imp 3634 89
all 3635
imp 3636 89
= 358 1054
imp 3638 89
all 3639
imp 3640 89
s 1276
= 1523 3642
imp 3643 89
all 3644
imp 3645 89
= 8 1019
imp 3647 89
all 3648
imp 3649 89
= 59 1283
imp 3651 89
all 3652
imp 3653 89
= 59 1220
imp 3655 89
all 3656
imp 3657 89
imp 3654 3658
imp 329 3659
imp 3650 3660
all 3661
= 2667 1054
imp 3663 89
all 3664
imp 3665 89
= 2626 1054
imp 3667 89
all 3668
imp 3669 89
* 1258 1018
* 3671 1
= 3672 1054
imp 3673 89
all 3674
imp 3675 89
imp 3670 3676
s 1258
s 3678
* 3679 1059
s 3680
= 1540 3681
imp 3682 89
all 3683
imp 3684 89
* 1 3681
+ 3686 264
= 1276 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3685 3692
imp 3693 89
+ 522 133
* 3695 3695
+ 3696 522
+ 809 3697
* 3698 3698
+ 3699 809
+ 1186 3700
* 3701 3701
+ 3702 1186
+ 1054 3703
* 3704 3704
+ 3705 1054
+ 1220 3706
* 3707 3707
+ 3708 1220
s 3709
+ 3710 1
= 3711 1628
imp 3712 89
all 3713
imp 3714 89
+ 1633 3709
= 17 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3715 3721
imp 3722 89
imp 3723 89
imp 3694 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
= 1237 1276
imp 3733 89
all 3734
imp 3735 89
= 1237 1054
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3736 3741
imp 3742 89
imp 3743 89
imp 1236 3744
imp 3745 89
= 1255 2733
* 2962 2745
s 3748
= 1540 3749
imp 3750 89
all 3751
imp 3752 89
v n31
* 1 3749
+ 3755 264
= 3754 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3753 3761
imp 3762 89
* 2737 5
s 3764
= 2771 3765
imp 3766 89
all 3767
imp 3768 89
* 1 3765
+ 3770 2769
= 17 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3769 3776
imp 3777 89
imp 3778 89
imp 3763 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3763 2813
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
+ 1214 1307
* 3796 3796
+ 3797 1214
+ 2415 3798
* 3799 3799
+ 3800 2415
+ 1059 3801
* 3802 3802
+ 3803 1059
+ 1276 3804
* 3805 3805
+ 3806 1276
+ 1283 3807
* 3808 3808
+ 3809 1283
= 3810 1344
imp 3811 89
imp 3795 3812
imp 3813 89
imp 3814 89
imp 3787 3815
imp 3816 89
imp 3817 89
imp 3747 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3746 3859
imp 3746 89
* 3678 1059
s 3862
= 1540 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 264
= 1276 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
imp 3876 3724
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
+ 1054 809
* 3885 3885
+ 3886 1054
+ 1220 3887
* 3888 3888
+ 3889 1220
+ 1018 3890
* 3891 3891
+ 3892 1018
+ 1258 3893
* 3894 3894
+ 3895 1258
+ 1254 3896
* 3897 3897
+ 3898 1254
= 3899 1422
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3884 3919
imp 3920 89
imp 3861 3921
imp 3922 89
imp 3860 3923
imp 3924 89
+ 2416 1
= 3926 2962
imp 3927 89
all 3928
imp 3929 89
+ 1059 1
= 3931 2415
imp 3932 89
all 3933
imp 3934 89
s 2971
= 1533 3936
imp 3937 89
all 3938
imp 3939 89
= 8 1059
imp 3941 89
all 3942
imp 3943 89
= 59 2364
imp 3945 89
all 3946
imp 3947 89
imp 3948 2658
imp 329 3949
imp 3944 3950
all 3951
* 1276 1
= 3953 1186
imp 3954 89
all 3955
imp 3956 89
* 1276 1059
* 3958 1
= 3959 1186
imp 3960 89
all 3961
imp 3962 89
imp 3957 3963
* 3642 2539
s 3965
= 1540 3966
imp 3967 89
all 3968
imp 3969 89
* 1 3966
+ 3971 264
= 2971 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3970 3977
imp 3978 89
imp 3979 1585
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
+ 2772 1
= 3988 51
imp 3989 89
all 3990
imp 3991 89
imp 3992 407
* 5 3398
s 3994
+ 3995 1
= 3996 1065
imp 3997 89
all 3998
imp 3999 89
+ 1070 3994
= 148 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 4000 4006
imp 4007 89
imp 1038 4008
imp 1058 4009
all 4010
all 4011
imp 4012 1881
imp 4013 89
imp 4014 89
imp 1053 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 3059
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
= 297 2772
imp 4029 89
all 4030
imp 4031 89
* 2772 1
= 4033 5
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 3069 4038
imp 4032 4039
imp 4040 89
imp 4028 4041
imp 4042 89
imp 4043 89
imp 3027 4044
imp 4045 89
imp 4046 89
imp 3993 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 3992 432
imp 1931 4009
all 4054
all 4055
imp 4056 1950
imp 4057 89
imp 4058 89
imp 1053 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 3108
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 3114 4038
imp 4032 4073
imp 4074 89
imp 4072 4075
imp 4076 89
imp 4077 89
imp 3092 4078
imp 4079 89
imp 4080 89
imp 4053 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 125
imp 4052 4087
all 4088
all 4089
imp 3987 4090
imp 3964 4091
imp 2989 4092
imp 3952 4093
imp 3940 4094
imp 1531 4095
imp 3935 4096
imp 3930 4097
all 4098
all 4099
all 4100
all 4101
all 4102
all 4103
all 4104
= 1522 1220
imp 4106 89
+ 1214 1
= 4108 51
imp 4109 89
all 4110
imp 4111 89
imp 4112 407
= 1220 0
imp 4114 407
* 5 2733
s 4116
+ 4117 1
= 4118 1065
imp 4119 89
all 4120
imp 4121 89
+ 1070 4116
= 148 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4122 4128
imp 4129 89
imp 1038 4130
imp 1058 4131
all 4132
all 4133
imp 4134 1881
imp 4135 89
imp 4136 89
imp 1053 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
= 64 1018
imp 4146 89
imp 4145 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
= 297 1214
imp 4153 89
all 4154
imp 4155 89
imp 4114 89
= 3584 5
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4157 4162
imp 4156 4163
imp 4164 89
imp 4152 4165
imp 4166 89
imp 4167 89
imp 4115 4168
imp 4169 89
imp 4170 89
imp 4113 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4112 432
imp 3026 432
imp 1931 4131
all 4179
all 4180
imp 4181 1950
imp 4182 89
imp 4183 89
imp 1053 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 3059
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 3069 4162
imp 4156 4198
imp 4199 89
imp 4197 4200
imp 4201 89
imp 4202 89
imp 4178 4203
imp 4204 89
imp 4205 89
imp 4177 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 125
imp 4176 4212
all 4213
all 4214
imp 4107 4215
imp 4105 4216
imp 3925 4217
imp 3732 4218
imp 3677 4219
imp 3666 4220
imp 3662 4221
imp 3646 4222
imp 3641 4223
imp 3637 4224
imp 3633 4225
imp 3627 4226
imp 3621 4227
imp 3617 4228
imp 3602 4229
imp 3547 4230
imp 3508 4231
imp 3504 4232
imp 3489 4233
imp 3485 4234
imp 2105 4235
imp 1833 4236
= 2415 278
= 190 2737
imp 4239 89
all 4240
imp 4241 89
* 5 2745
s 4243
+ 4244 1
= 4245 1065
imp 4246 89
all 4247
imp 4248 89
+ 1070 4243
= 148 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4249 4255
imp 4256 89
imp 1038 4257
imp 1058 4258
all 4259
all 4260
imp 4261 1099
imp 4262 89
imp 4263 89
imp 1053 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 1139
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 1038 4280
imp 4242 4281
all 4282
all 4283
imp 4284 89
imp 4238 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
* 51 2415
s 4294
= 2952 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 1214
= 1059 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
= 678 1252
imp 4309 89
all 4310
imp 4311 89
* 370 1283
s 4313
= 190 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 17
= 2733 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
* 1196 1283
s 4328
= 7 4329
imp 4330 89
all 4331
imp 4332 89
* 1 4329
+ 4334 5
= 2733 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4333 4340
imp 4341 89
s 2262
= 190 4343
imp 4344 89
all 4345
imp 4346 89
= 1237 2262
imp 4348 89
all 4349
imp 4350 89
imp 4351 1246
imp 4352 89
imp 4353 89
imp 1236 4354
imp 4355 89
imp 4356 1393
imp 4356 89
imp 4358 1444
imp 4359 89
imp 4357 4360
imp 4361 89
imp 1038 4362
imp 4347 4363
all 4364
all 4365
imp 4366 89
imp 1213 4367
imp 4368 89
imp 4369 89
imp 1212 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4342 4384
imp 4327 4385
imp 4312 4386
all 4387
all 4388
all 4389
* 3642 2415
s 4391
= 3348 4392
imp 4393 89
all 4394
imp 4395 89
* 1 4392
+ 4397 1256
= 1059 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4396 4403
imp 4404 89
imp 4242 1493
all 4406
all 4407
imp 4408 89
imp 3292 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4405 4418
imp 4419 89
imp 4420 89
imp 4390 4421
imp 4422 89
imp 4423 89
imp 4308 4424
imp 4425 89
imp 4426 89
imp 4293 4427
imp 4428 89
= 297 2733
imp 4430 89
all 4431
imp 4432 89
= 297 1307
imp 4434 89
all 4435
imp 4436 89
= 59 1256
imp 4438 89
all 4439
imp 4440 89
= 1 1307
imp 307 4442
imp 4441 4443
all 4444
imp 4445 89
imp 4437 4446
imp 4447 89
= 358 1254
imp 4449 89
all 4450
imp 4451 89
= 190 1059
imp 4453 89
all 4454
imp 4455 89
imp 4456 3567
all 4457
all 4458
= 678 2799
imp 4460 89
all 4461
imp 4462 89
+ 2804 133
= 17 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
imp 4471 89
imp 4459 4472
imp 4473 89
imp 4474 89
imp 1053 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 3593
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
= 7 1307
imp 4489 89
all 4490
imp 4491 89
imp 2538 3043
all 4493
all 4494
imp 4495 2573
imp 4496 89
imp 4497 89
imp 1053 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
* 2415 5
+ 17 4507
+ 51 2980
= 4508 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4506 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4492 4523
imp 362 4524
all 4525
= 2626 1283
imp 4527 89
all 4528
imp 4529 89
= 2516 1258
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
+ 2679 1
= 4536 3642
imp 4537 89
all 4538
imp 4539 89
+ 1258 1
= 4541 1019
imp 4542 89
all 4543
imp 4544 89
= 358 1220
imp 4546 89
all 4547
imp 4548 89
+ 1221 1
s 1283
= 4550 4551
imp 4552 89
all 4553
imp 4554 89
= 8 3678
imp 4556 89
all 4557
imp 4558 89
= 59 2733
imp 4560 89
all 4561
imp 4562 89
imp 4563 2613
imp 329 4564
imp 4559 4565
all 4566
= 3622 1220
imp 4568 89
all 4569
imp 4570 89
* 1254 1258
* 4572 1
= 4573 1220
imp 4574 89
all 4575
imp 4576 89
imp 4571 4577
s 2413
* 4579 1276
s 4580
= 1540 4581
imp 4582 89
all 4583
imp 4584 89
* 1 4581
+ 4586 264
= 1283 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4585 4592
imp 4593 89
+ 1186 260
* 4595 4595
+ 4596 1186
+ 1054 4597
* 4598 4598
+ 4599 1054
+ 1220 4600
* 4601 4601
+ 4602 1220
+ 1018 4603
* 4604 4604
+ 4605 1018
s 4606
+ 4607 1
* 3678 5
s 4609
= 4608 4610
imp 4611 89
all 4612
imp 4613 89
* 1 4610
+ 4615 4606
= 17 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
imp 4623 89
imp 4594 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
= 297 1019
imp 4633 89
all 4634
imp 4635 89
= 59 3678
imp 4637 89
all 4638
imp 4639 89
= 1 1019
imp 307 4641
imp 4640 4642
all 4643
imp 4644 89
imp 4636 4645
imp 4646 89
* 1019 1
= 4648 1283
imp 4649 89
all 4650
imp 4651 89
= 4648 1220
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4652 4657
imp 4658 89
imp 4659 89
imp 4647 4660
imp 4661 89
* 2773 1254
= 4663 1252
* 3936 3754
s 4665
= 1540 4666
imp 4667 89
all 4668
imp 4669 89
v n32
* 1 4666
+ 4672 264
= 4671 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4670 4678
imp 4679 89
* 2962 5
s 4681
= 2771 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 2769
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
imp 4695 89
imp 4680 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4680 2813
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
+ 1059 2824
* 4713 4713
+ 4714 1059
+ 1276 4715
* 4716 4716
+ 4717 1276
+ 1283 4718
* 4719 4719
+ 4720 1283
+ 2733 4721
* 4722 4722
+ 4723 2733
= 4724 1344
imp 4725 89
imp 4712 4726
imp 4727 89
imp 4728 89
imp 4704 4729
imp 4730 89
imp 4731 89
imp 4664 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4662 4773
imp 4662 89
* 2413 1276
s 4776
= 1540 4777
imp 4778 89
all 4779
imp 4780 89
* 1 4777
+ 4782 264
= 1283 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4781 4788
imp 4789 89
imp 4790 4624
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
+ 1018 2913
* 4799 4799
+ 4800 1018
+ 1258 4801
* 4802 4802
+ 4803 1258
+ 1254 4804
* 4805 4805
+ 4806 1254
+ 1307 4807
* 4808 4808
+ 4809 1307
= 4810 1422
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 4798 4830
imp 4831 89
imp 4775 4832
imp 4833 89
imp 4774 4834
imp 4835 89
+ 2642 1
= 4837 3936
imp 4838 89
all 4839
imp 4840 89
+ 1276 1
= 4842 1059
imp 4843 89
all 4844
imp 4845 89
= 1533 2365
imp 4847 89
all 4848
imp 4849 89
= 8 1276
imp 4851 89
all 4852
imp 4853 89
= 59 3398
imp 4855 89
all 4856
imp 4857 89
imp 4858 2658
imp 329 4859
imp 4854 4860
all 4861
* 1283 1
= 4863 1186
imp 4864 89
all 4865
imp 4866 89
* 1283 1276
* 4868 1
= 4869 1186
imp 4870 89
all 4871
imp 4872 89
imp 4867 4873
* 4551 2971
s 4875
= 1540 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 264
= 2364 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
imp 4889 1585
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
+ 1606 1
= 4898 51
imp 4899 89
all 4900
imp 4901 89
imp 4902 407
imp 2281 1881
imp 4904 89
imp 4905 89
imp 1053 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 3059
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
= 297 1606
imp 4920 89
all 4921
imp 4922 89
* 1606 1
= 4924 5
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 3069 4929
imp 4923 4930
imp 4931 89
imp 4919 4932
imp 4933 89
imp 4934 89
imp 3027 4935
imp 4936 89
imp 4937 89
imp 4903 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4902 432
imp 1931 2278
all 4945
all 4946
imp 4947 1950
imp 4948 89
imp 4949 89
imp 1053 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 3108
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 3114 4929
imp 4923 4964
imp 4965 89
imp 4963 4966
imp 4967 89
imp 4968 89
imp 3092 4969
imp 4970 89
imp 4971 89
imp 4944 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 125
imp 4943 4978
all 4979
all 4980
imp 4897 4981
imp 4874 4982
imp 3957 4983
imp 4862 4984
imp 4850 4985
imp 1531 4986
imp 4846 4987
imp 4841 4988
all 4989
all 4990
all 4991
all 4992
all 4993
all 4994
all 4995
= 1221 1018
imp 4997 89
= 2957 51
imp 4999 89
all 5000
imp 5001 89
imp 5002 407
= 1018 0
imp 5004 407
* 5 1252
s 5006
+ 5007 1
= 5008 1065
imp 5009 89
all 5010
imp 5011 89
+ 1070 5006
= 148 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
imp 1038 5020
imp 1058 5021
all 5022
all 5023
imp 5024 1881
imp 5025 89
imp 5026 89
imp 1053 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
= 64 1258
imp 5036 89
imp 5035 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
= 297 2415
imp 5043 89
all 5044
imp 5045 89
imp 5004 89
= 2980 5
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5047 5052
imp 5046 5053
imp 5054 89
imp 5042 5055
imp 5056 89
imp 5057 89
imp 5005 5058
imp 5059 89
imp 5060 89
imp 5003 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5002 432
imp 4114 432
imp 1931 5021
all 5069
all 5070
imp 5071 1950
imp 5072 89
imp 5073 89
imp 1053 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 4147
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 4157 5052
imp 5046 5088
imp 5089 89
imp 5087 5090
imp 5091 89
imp 5092 89
imp 5068 5093
imp 5094 89
imp 5095 89
imp 5067 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 125
imp 5066 5102
all 5103
all 5104
imp 4998 5105
imp 4996 5106
imp 4836 5107
imp 4632 5108
imp 4578 5109
imp 2630 5110
imp 4567 5111
imp 4555 5112
imp 4549 5113
imp 4545 5114
imp 4540 5115
imp 4535 5116
imp 4530 5117
imp 2475 5118
imp 4526 5119
imp 4488 5120
imp 4452 5121
imp 4448 5122
imp 4433 5123
imp 4429 5124
imp 2105 5125
imp 1833 5126
all 5127
= 1059 278
= 190 2962
imp 5130 89
all 5131
imp 5132 89
* 5 3754
s 5134
+ 5135 1
= 5136 1065
imp 5137 89
all 5138
imp 5139 89
+ 1070 5134
= 148 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5140 5146
imp 5147 89
imp 1038 5148
imp 1058 5149
all 5150
all 5151
imp 5152 1099
imp 5153 89
imp 5154 89
imp 1053 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 1139
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 1038 5171
imp 5133 5172
all 5173
all 5174
imp 5175 89
imp 5129 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
* 51 1059
s 5185
= 3926 5186
imp 5187 89
all 5188
imp 5189 89
* 1 5186
+ 5191 2415
= 1276 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5190 5197
imp 5198 89
= 678 2772
imp 5200 89
all 5201
imp 5202 89
* 370 2733
s 5204
= 190 5205
imp 5206 89
all 5207
imp 5208 89
* 1 5205
+ 5210 17
= 1252 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5209 5216
imp 5217 89
* 1196 2733
s 5219
= 7 5220
imp 5221 89
all 5222
imp 5223 89
* 1 5220
+ 5225 5
= 1252 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5224 5231
imp 5232 89
s 2738
= 190 5234
imp 5235 89
all 5236
imp 5237 89
= 1237 2738
imp 5239 89
all 5240
imp 5241 89
imp 5242 1246
imp 5243 89
imp 5244 89
imp 1236 5245
imp 5246 89
imp 5247 1393
imp 5247 89
imp 5249 1444
imp 5250 89
imp 5248 5251
imp 5252 89
imp 1038 5253
imp 5238 5254
all 5255
all 5256
imp 5257 89
imp 1213 5258
imp 5259 89
imp 5260 89
imp 1212 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5233 5275
imp 5218 5276
imp 5203 5277
all 5278
all 5279
all 5280
* 4551 1059
s 5282
= 2952 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 1214
= 1276 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
imp 5133 1493
all 5297
all 5298
imp 5299 89
imp 4238 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5296 5309
imp 5310 89
imp 5311 89
imp 5281 5312
imp 5313 89
imp 5314 89
imp 5199 5315
imp 5316 89
imp 5317 89
imp 5184 5318
imp 5319 89
= 59 1214
imp 5321 89
all 5322
imp 5323 89
= 1 1256
imp 307 5325
imp 5324 5326
all 5327
imp 5328 89
imp 3194 5329
imp 5330 89
= 358 1307
imp 5332 89
all 5333
imp 5334 89
= 190 1276
imp 5336 89
all 5337
imp 5338 89
imp 5339 3043
all 5340
all 5341
* 2416 5
s 5343
= 678 5344
imp 5345 89
all 5346
imp 5347 89
* 1 5344
+ 5349 133
= 17 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5348 5355
imp 5356 89
imp 5357 89
imp 5342 5358
imp 5359 89
imp 5360 89
imp 1053 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 4517
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
= 7 1256
imp 5375 89
all 5376
imp 5377 89
imp 2538 4009
all 5379
all 5380
imp 5381 2573
imp 5382 89
imp 5383 89
imp 1053 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
* 1059 5
+ 17 5393
+ 51 2985
= 5394 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5392 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5378 5409
imp 362 5410
all 5411
= 3622 2733
imp 5413 89
all 5414
imp 5415 89
= 2587 1254
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
+ 3679 1
= 5422 4551
imp 5423 89
all 5424
imp 5425 89
+ 1254 1
= 5427 3678
imp 5428 89
all 5429
imp 5430 89
+ 1019 1
= 5432 2734
imp 5433 89
all 5434
imp 5435 89
= 8 2413
imp 5437 89
all 5438
imp 5439 89
= 59 1252
imp 5441 89
all 5442
imp 5443 89
imp 5444 3610
imp 329 5445
imp 5440 5446
all 5447
= 2516 1018
imp 5449 89
all 5450
imp 5451 89
* 1307 1254
* 5453 1
= 5454 1018
imp 5455 89
all 5456
imp 5457 89
imp 5452 5458
s 1308
* 5460 1283
s 5461
= 1540 5462
imp 5463 89
all 5464
imp 5465 89
* 1 5462
+ 5467 264
= 2733 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5466 5473
imp 5474 89
+ 1220 1558
* 5476 5476
+ 5477 1220
+ 1018 5478
* 5479 5479
+ 5480 1018
+ 1258 5481
* 5482 5482
+ 5483 1258
s 5484
+ 5485 1
* 2413 5
s 5487
= 5486 5488
imp 5489 89
all 5490
imp 5491 89
* 1 5488
+ 5493 5484
= 17 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5492 5499
imp 5500 89
imp 5501 89
imp 5475 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
= 297 3678
imp 5511 89
all 5512
imp 5513 89
= 59 2413
imp 5515 89
all 5516
imp 5517 89
= 1 3678
imp 307 5519
imp 5518 5520
all 5521
imp 5522 89
imp 5514 5523
imp 5524 89
* 3678 1
= 5526 2733
imp 5527 89
all 5528
imp 5529 89
= 5526 1018
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5530 5535
imp 5536 89
imp 5537 89
imp 5525 5538
imp 5539 89
* 2737 1254
= 5541 2772
* 2365 4671
s 5543
= 1540 5544
imp 5545 89
all 5546
imp 5547 89
v n33
* 1 5544
+ 5550 264
= 5549 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5548 5556
imp 5557 89
* 3936 5
s 5559
= 2771 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 2769
= 17 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
imp 5573 89
imp 5558 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5558 2813
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
+ 1283 2827
* 5591 5591
+ 5592 1283
+ 2733 5593
* 5594 5594
+ 5595 2733
+ 1252 5596
* 5597 5597
+ 5598 1252
= 5599 1344
imp 5600 89
imp 5590 5601
imp 5602 89
imp 5603 89
imp 5582 5604
imp 5605 89
imp 5606 89
imp 5542 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5540 5648
imp 5540 89
* 1308 1283
s 5651
= 1540 5652
imp 5653 89
all 5654
imp 5655 89
* 1 5652
+ 5657 264
= 2733 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5656 5663
imp 5664 89
imp 5665 5502
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
+ 1254 2916
* 5674 5674
+ 5675 1254
+ 1307 5676
* 5677 5677
+ 5678 1307
+ 1256 5679
* 5680 5680
+ 5681 1256
= 5682 1422
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5673 5702
imp 5703 89
imp 5650 5704
imp 5705 89
imp 5649 5706
imp 5707 89
+ 3642 1
= 5709 2365
imp 5710 89
all 5711
imp 5712 89
+ 1283 1
= 5714 1276
imp 5715 89
all 5716
imp 5717 89
= 1533 3399
imp 5719 89
all 5720
imp 5721 89
= 8 1283
imp 5723 89
all 5724
imp 5725 89
= 59 2262
imp 5727 89
all 5728
imp 5729 89
imp 5730 2658
imp 329 5731
imp 5726 5732
all 5733
* 2733 1
= 5735 1186
imp 5736 89
all 5737
imp 5738 89
* 2733 1283
* 5740 1
= 5741 1186
imp 5742 89
all 5743
imp 5744 89
imp 5739 5745
* 2734 2364
s 5747
= 1540 5748
imp 5749 89
all 5750
imp 5751 89
* 1 5748
+ 5753 264
= 3398 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
imp 5761 1585
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
+ 2539 1
= 5770 51
imp 5771 89
all 5772
imp 5773 89
imp 5774 407
imp 3315 1881
imp 5776 89
imp 5777 89
imp 1053 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 3059
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
= 297 2539
imp 5792 89
all 5793
imp 5794 89
* 2539 1
= 5796 5
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 3069 5801
imp 5795 5802
imp 5803 89
imp 5791 5804
imp 5805 89
imp 5806 89
imp 3027 5807
imp 5808 89
imp 5809 89
imp 5775 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5774 432
imp 1931 3312
all 5817
all 5818
imp 5819 1950
imp 5820 89
imp 5821 89
imp 1053 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 3108
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 3114 5801
imp 5795 5836
imp 5837 89
imp 5835 5838
imp 5839 89
imp 5840 89
imp 3092 5841
imp 5842 89
imp 5843 89
imp 5816 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 125
imp 5815 5850
all 5851
all 5852
imp 5769 5853
imp 5746 5854
imp 4867 5855
imp 5734 5856
imp 5722 5857
imp 1531 5858
imp 5718 5859
imp 5713 5860
all 5861
all 5862
all 5863
all 5864
all 5865
all 5866
all 5867
= 1019 1258
imp 5869 89
= 3931 51
imp 5871 89
all 5872
imp 5873 89
imp 5874 407
= 1258 0
imp 5876 407
* 5 2772
s 5878
+ 5879 1
= 5880 1065
imp 5881 89
all 5882
imp 5883 89
+ 1070 5878
= 148 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5884 5890
imp 5891 89
imp 1038 5892
imp 1058 5893
all 5894
all 5895
imp 5896 1881
imp 5897 89
imp 5898 89
imp 1053 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
= 64 1254
imp 5908 89
imp 5907 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
= 297 1059
imp 5915 89
all 5916
imp 5917 89
imp 5876 89
= 2985 5
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5919 5924
imp 5918 5925
imp 5926 89
imp 5914 5927
imp 5928 89
imp 5929 89
imp 5877 5930
imp 5931 89
imp 5932 89
imp 5875 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5874 432
imp 5004 432
imp 1931 5893
all 5941
all 5942
imp 5943 1950
imp 5944 89
imp 5945 89
imp 1053 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 5037
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5047 5924
imp 5918 5960
imp 5961 89
imp 5959 5962
imp 5963 89
imp 5964 89
imp 5940 5965
imp 5966 89
imp 5967 89
imp 5939 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 125
imp 5938 5974
all 5975
all 5976
imp 5870 5977
imp 5868 5978
imp 5708 5979
imp 5510 5980
imp 5459 5981
imp 3626 5982
imp 5448 5983
imp 5436 5984
imp 2479 5985
imp 5431 5986
imp 5426 5987
imp 5421 5988
imp 5416 5989
imp 3504 5990
imp 5412 5991
imp 5374 5992
imp 5335 5993
imp 5331 5994
imp 3068 5995
imp 5320 5996
imp 2105 5997
imp 1833 5998
all 5999
all 6000
= 1276 278
= 190 3936
imp 6003 89
all 6004
imp 6005 89
* 5 4671
s 6007
+ 6008 1
= 6009 1065
imp 6010 89
all 6011
imp 6012 89
+ 1070 6007
= 148 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
imp 1038 6021
imp 1058 6022
all 6023
all 6024
imp 6025 1099
imp 6026 89
imp 6027 89
imp 1053 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 1139
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 1038 6044
imp 6006 6045
all 6046
all 6047
imp 6048 89
imp 6002 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
* 51 1276
s 6058
= 4837 6059
imp 6060 89
all 6061
imp 6062 89
* 1 6059
+ 6064 1059
= 1283 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6063 6070
imp 6071 89
= 678 1606
imp 6073 89
all 6074
imp 6075 89
* 370 1252
s 6077
= 190 6078
imp 6079 89
all 6080
imp 6081 89
* 1 6078
+ 6083 17
= 2772 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6082 6089
imp 6090 89
* 1196 1252
s 6092
= 7 6093
imp 6094 89
all 6095
imp 6096 89
* 1 6093
+ 6098 5
= 2772 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6097 6104
imp 6105 89
s 2745
= 190 6107
imp 6108 89
all 6109
imp 6110 89
= 1237 2745
imp 6112 89
all 6113
imp 6114 89
imp 6115 1246
imp 6116 89
imp 6117 89
imp 1236 6118
imp 6119 89
imp 6120 1393
imp 6120 89
imp 6122 1444
imp 6123 89
imp 6121 6124
imp 6125 89
imp 1038 6126
imp 6111 6127
all 6128
all 6129
imp 6130 89
imp 1213 6131
imp 6132 89
imp 6133 89
imp 1212 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6106 6148
imp 6091 6149
imp 6076 6150
all 6151
all 6152
all 6153
* 2734 1276
s 6155
= 3926 6156
imp 6157 89
all 6158
imp 6159 89
* 1 6156
+ 6161 2415
= 1283 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6160 6167
imp 6168 89
imp 6006 1493
all 6170
all 6171
imp 6172 89
imp 5129 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 6169 6182
imp 6183 89
imp 6184 89
imp 6154 6185
imp 6186 89
imp 6187 89
imp 6072 6188
imp 6189 89
imp 6190 89
imp 6057 6191
imp 6192 89
= 59 2415
imp 6194 89
all 6195
imp 6196 89
= 1 1214
imp 307 6198
imp 6197 6199
all 6200
imp 6201 89
imp 4156 6202
imp 6203 89
= 358 1256
imp 6205 89
all 6206
imp 6207 89
= 190 1283
imp 6209 89
all 6210
imp 6211 89
imp 6212 4009
all 6213
all 6214
* 2642 5
s 6216
= 678 6217
imp 6218 89
all 6219
imp 6220 89
* 1 6217
+ 6222 133
= 17 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6221 6228
imp 6229 89
imp 6230 89
imp 6215 6231
imp 6232 89
imp 6233 89
imp 1053 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 5403
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
= 7 1214
imp 6248 89
all 6249
imp 6250 89
imp 2538 2278
all 6252
all 6253
imp 6254 2573
imp 6255 89
imp 6256 89
imp 1053 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
* 1276 5
+ 17 6266
+ 51 3953
= 6267 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6265 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6251 6282
imp 362 6283
all 6284
= 2516 1252
imp 6286 89
all 6287
imp 6288 89
= 3584 1307
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
+ 4579 1
= 6295 2734
imp 6296 89
all 6297
imp 6298 89
+ 1307 1
= 6300 2413
imp 6301 89
all 6302
imp 6303 89
+ 3678 1
= 6305 1253
imp 6306 89
all 6307
imp 6308 89
= 8 1308
imp 6310 89
all 6311
imp 6312 89
= 59 2772
imp 6314 89
all 6315
imp 6316 89
imp 6317 2468
imp 329 6318
imp 6313 6319
all 6320
= 2587 1258
imp 6322 89
all 6323
imp 6324 89
* 1256 1307
* 6326 1
= 6327 1258
imp 6328 89
all 6329
imp 6330 89
imp 6325 6331
s 1534
* 6333 2733
s 6334
= 1540 6335
imp 6336 89
all 6337
imp 6338 89
* 1 6335
+ 6340 264
= 1252 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6339 6346
imp 6347 89
+ 1258 1561
* 6349 6349
+ 6350 1258
+ 1254 6351
* 6352 6352
+ 6353 1254
s 6354
+ 6355 1
= 6356 2488
imp 6357 89
all 6358
imp 6359 89
+ 2493 6354
= 17 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6360 6366
imp 6367 89
imp 6368 89
imp 6348 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
= 297 2413
imp 6378 89
all 6379
imp 6380 89
= 59 1308
imp 6382 89
all 6383
imp 6384 89
= 1 2413
imp 307 6386
imp 6385 6387
all 6388
imp 6389 89
imp 6381 6390
imp 6391 89
* 2413 1
= 6393 1252
imp 6394 89
all 6395
imp 6396 89
= 6393 1258
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6397 6402
imp 6403 89
imp 6404 89
imp 6392 6405
imp 6406 89
* 2962 1254
= 6408 1606
* 3399 5549
s 6410
= 1540 6411
imp 6412 89
all 6413
imp 6414 89
v n34
* 1 6411
+ 6417 264
= 6416 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 6415 6423
imp 6424 89
* 2365 5
s 6426
= 2771 6427
imp 6428 89
all 6429
imp 6430 89
* 1 6427
+ 6432 2769
= 17 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6431 6438
imp 6439 89
imp 6440 89
imp 6425 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6425 2813
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
+ 1252 2830
* 6458 6458
+ 6459 1252
+ 2772 6460
* 6461 6461
+ 6462 2772
= 6463 1344
imp 6464 89
imp 6457 6465
imp 6466 89
imp 6467 89
imp 6449 6468
imp 6469 89
imp 6470 89
imp 6409 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6407 6512
imp 6407 89
* 1534 2733
s 6515
= 1540 6516
imp 6517 89
all 6518
imp 6519 89
* 1 6516
+ 6521 264
= 1252 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 6520 6527
imp 6528 89
imp 6529 6369
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
+ 1256 2919
* 6538 6538
+ 6539 1256
+ 1214 6540
* 6541 6541
+ 6542 1214
= 6543 1422
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6537 6563
imp 6564 89
imp 6514 6565
imp 6566 89
imp 6513 6567
imp 6568 89
+ 4551 1
= 6570 3399
imp 6571 89
all 6572
imp 6573 89
+ 2733 1
= 6575 1283
imp 6576 89
all 6577
imp 6578 89
= 1533 4343
imp 6580 89
all 6581
imp 6582 89
= 8 2733
imp 6584 89
all 6585
imp 6586 89
= 59 2738
imp 6588 89
all 6589
imp 6590 89
imp 6591 2658
imp 329 6592
imp 6587 6593
all 6594
= 3070 1186
imp 6596 89
all 6597
imp 6598 89
* 1252 2733
* 6600 1
= 6601 1186
imp 6602 89
all 6603
imp 6604 89
imp 6599 6605
* 1253 3398
s 6607
= 1540 6608
imp 6609 89
all 6610
imp 6611 89
* 1 6608
+ 6613 264
= 2262 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6612 6619
imp 6620 89
imp 6621 1585
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
+ 2971 1
= 6630 51
imp 6631 89
all 6632
imp 6633 89
imp 6634 407
imp 4261 1881
imp 6636 89
imp 6637 89
imp 1053 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 3059
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
= 297 2971
imp 6652 89
all 6653
imp 6654 89
* 2971 1
= 6656 5
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 3069 6661
imp 6655 6662
imp 6663 89
imp 6651 6664
imp 6665 89
imp 6666 89
imp 3027 6667
imp 6668 89
imp 6669 89
imp 6635 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6634 432
imp 1931 4258
all 6677
all 6678
imp 6679 1950
imp 6680 89
imp 6681 89
imp 1053 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 3108
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 3114 6661
imp 6655 6696
imp 6697 89
imp 6695 6698
imp 6699 89
imp 6700 89
imp 3092 6701
imp 6702 89
imp 6703 89
imp 6676 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 125
imp 6675 6710
all 6711
all 6712
imp 6629 6713
imp 6606 6714
imp 5739 6715
imp 6595 6716
imp 6583 6717
imp 1531 6718
imp 6579 6719
imp 6574 6720
all 6721
all 6722
all 6723
all 6724
all 6725
all 6726
all 6727
= 3678 1254
imp 6729 89
= 4842 51
imp 6731 89
all 6732
imp 6733 89
imp 6734 407
= 1254 0
imp 6736 407
imp 1058 1622
all 6738
all 6739
imp 6740 1881
imp 6741 89
imp 6742 89
imp 1053 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
= 64 1307
imp 6752 89
imp 6751 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6736 89
= 3953 5
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6759 6764
imp 2460 6765
imp 6766 89
imp 6758 6767
imp 6768 89
imp 6769 89
imp 6737 6770
imp 6771 89
imp 6772 89
imp 6735 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6734 432
imp 5876 432
imp 1931 1622
all 6781
all 6782
imp 6783 1950
imp 6784 89
imp 6785 89
imp 1053 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 5909
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 5919 6764
imp 2460 6800
imp 6801 89
imp 6799 6802
imp 6803 89
imp 6804 89
imp 6780 6805
imp 6806 89
imp 6807 89
imp 6779 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 125
imp 6778 6814
all 6815
all 6816
imp 6730 6817
imp 6728 6818
imp 6569 6819
imp 6377 6820
imp 6332 6821
imp 4534 6822
imp 6321 6823
imp 6309 6824
imp 3508 6825
imp 6304 6826
imp 6299 6827
imp 6294 6828
imp 6289 6829
imp 4448 6830
imp 6285 6831
imp 6247 6832
imp 6208 6833
imp 6204 6834
imp 4032 6835
imp 6193 6836
imp 2105 6837
imp 1833 6838
all 6839
all 6840
all 6841
= 1283 278
* 5 5549
s 6844
+ 6845 1
= 6846 1065
imp 6847 89
all 6848
imp 6849 89
+ 1070 6844
= 148 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6850 6856
imp 6857 89
imp 1038 6858
imp 1058 6859
all 6860
all 6861
imp 6862 1099
imp 6863 89
imp 6864 89
imp 1053 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 1139
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 1038 6881
imp 2369 6882
all 6883
all 6884
imp 6885 89
imp 6843 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
* 51 1283
s 6895
= 5709 6896
imp 6897 89
all 6898
imp 6899 89
* 1 6896
+ 6901 1276
= 2733 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
= 678 2539
imp 6910 89
all 6911
imp 6912 89
* 370 2772
s 6914
= 190 6915
imp 6916 89
all 6917
imp 6918 89
* 1 6915
+ 6920 17
= 1606 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6919 6926
imp 6927 89
* 1196 2772
s 6929
= 7 6930
imp 6931 89
all 6932
imp 6933 89
* 1 6930
+ 6935 5
= 1606 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6934 6941
imp 6942 89
s 3754
= 190 6944
imp 6945 89
all 6946
imp 6947 89
= 1237 3754
imp 6949 89
all 6950
imp 6951 89
imp 6952 1246
imp 6953 89
imp 6954 89
imp 1236 6955
imp 6956 89
imp 6957 1393
imp 6957 89
imp 6959 1444
imp 6960 89
imp 6958 6961
imp 6962 89
imp 1038 6963
imp 6948 6964
all 6965
all 6966
imp 6967 89
imp 1213 6968
imp 6969 89
imp 6970 89
imp 1212 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6943 6985
imp 6928 6986
imp 6913 6987
all 6988
all 6989
all 6990
* 1253 1283
s 6992
= 4837 6993
imp 6994 89
all 6995
imp 6996 89
* 1 6993
+ 6998 1059
= 2733 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6997 7004
imp 7005 89
imp 2369 1493
all 7007
all 7008
imp 7009 89
imp 6002 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 7006 7019
imp 7020 89
imp 7021 89
imp 6991 7022
imp 7023 89
imp 7024 89
imp 6909 7025
imp 7026 89
imp 7027 89
imp 6894 7028
imp 7029 89
= 59 1059
imp 7031 89
all 7032
imp 7033 89
= 1 2415
imp 307 7035
imp 7034 7036
all 7037
imp 7038 89
imp 5046 7039
imp 7040 89
= 358 1214
imp 7042 89
all 7043
imp 7044 89
= 190 2733
imp 7046 89
all 7047
imp 7048 89
imp 7049 2278
all 7050
all 7051
* 3642 5
s 7053
= 678 7054
imp 7055 89
all 7056
imp 7057 89
* 1 7054
+ 7059 133
= 17 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7058 7065
imp 7066 89
imp 7067 89
imp 7052 7068
imp 7069 89
imp 7070 89
imp 1053 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 6276
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
= 7 2415
imp 7085 89
all 7086
imp 7087 89
imp 2538 3312
all 7089
all 7090
imp 7091 2573
imp 7092 89
imp 7093 89
imp 1053 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
* 1283 5
+ 17 7103
+ 51 4863
= 7104 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7102 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7088 7119
imp 362 7120
all 7121
= 2587 2772
imp 7123 89
all 7124
imp 7125 89
= 2980 1256
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
+ 5460 1
= 7132 1253
imp 7133 89
all 7134
imp 7135 89
= 3150 1308
imp 7137 89
all 7138
imp 7139 89
= 2414 2773
imp 7141 89
all 7142
imp 7143 89
= 8 1534
imp 7145 89
all 7146
imp 7147 89
= 59 1606
imp 7149 89
all 7150
imp 7151 89
imp 7152 3497
imp 329 7153
imp 7148 7154
all 7155
= 3584 1254
imp 7157 89
all 7158
imp 7159 89
* 1214 1256
* 7161 1
= 7162 1254
imp 7163 89
all 7164
imp 7165 89
imp 7160 7166
s 1215
* 7168 1252
s 7169
= 1540 7170
imp 7171 89
all 7172
imp 7173 89
* 1 7170
+ 7175 264
= 2772 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7174 7181
imp 7182 89
+ 1307 1564
* 7184 7184
+ 7185 1307
s 7186
+ 7187 1
= 7188 3517
imp 7189 89
all 7190
imp 7191 89
+ 3522 7186
= 17 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7192 7198
imp 7199 89
imp 7200 89
imp 7183 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
= 297 1308
imp 7210 89
all 7211
imp 7212 89
= 59 1534
imp 7214 89
all 7215
imp 7216 89
= 1 1308
imp 307 7218
imp 7217 7219
all 7220
imp 7221 89
imp 7213 7222
imp 7223 89
* 1308 1
= 7225 2772
imp 7226 89
all 7227
imp 7228 89
= 7225 1254
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7229 7234
imp 7235 89
imp 7236 89
imp 7224 7237
imp 7238 89
* 3936 1254
= 7240 2539
* 4343 6416
s 7242
= 1540 7243
imp 7244 89
all 7245
imp 7246 89
v n35
* 1 7243
+ 7249 264
= 7248 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7247 7255
imp 7256 89
* 3399 5
s 7258
= 2771 7259
imp 7260 89
all 7261
imp 7262 89
* 1 7259
+ 7264 2769
= 17 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7263 7270
imp 7271 89
imp 7272 89
imp 7257 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7257 2813
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
+ 1606 2833
* 7290 7290
+ 7291 1606
= 7292 1344
imp 7293 89
imp 7289 7294
imp 7295 89
imp 7296 89
imp 7281 7297
imp 7298 89
imp 7299 89
imp 7241 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7239 7341
imp 7239 89
* 1215 1252
s 7344
= 1540 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 264
= 2772 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
imp 7358 7201
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
+ 2415 2922
* 7367 7367
+ 7368 2415
= 7369 1422
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7366 7389
imp 7390 89
imp 7343 7391
imp 7392 89
imp 7342 7393
imp 7394 89
+ 2734 1
= 7396 4343
imp 7397 89
all 7398
imp 7399 89
= 3020 2733
imp 7401 89
all 7402
imp 7403 89
= 1533 5234
imp 7405 89
all 7406
imp 7407 89
= 8 1252
imp 7409 89
all 7410
imp 7411 89
= 59 2745
imp 7413 89
all 7414
imp 7415 89
imp 7416 2658
imp 329 7417
imp 7412 7418
all 7419
= 4033 1186
imp 7421 89
all 7422
imp 7423 89
* 2772 1252
* 7425 1
= 7426 1186
imp 7427 89
all 7428
imp 7429 89
imp 7424 7430
* 2773 2262
s 7432
= 1540 7433
imp 7434 89
all 7435
imp 7436 89
* 1 7433
+ 7438 264
= 2738 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 7437 7444
imp 7445 89
imp 7446 1585
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
+ 2364 1
= 7455 51
imp 7456 89
all 7457
imp 7458 89
imp 7459 407
imp 5152 1881
imp 7461 89
imp 7462 89
imp 1053 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 3059
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
= 297 2364
imp 7477 89
all 7478
imp 7479 89
* 2364 1
= 7481 5
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 3069 7486
imp 7480 7487
imp 7488 89
imp 7476 7489
imp 7490 89
imp 7491 89
imp 3027 7492
imp 7493 89
imp 7494 89
imp 7460 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7459 432
imp 1931 5149
all 7502
all 7503
imp 7504 1950
imp 7505 89
imp 7506 89
imp 1053 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 3108
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 3114 7486
imp 7480 7521
imp 7522 89
imp 7520 7523
imp 7524 89
imp 7525 89
imp 3092 7526
imp 7527 89
imp 7528 89
imp 7501 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 125
imp 7500 7535
all 7536
all 7537
imp 7454 7538
imp 7431 7539
imp 6599 7540
imp 7420 7541
imp 7408 7542
imp 1531 7543
imp 7404 7544
imp 7400 7545
all 7546
all 7547
all 7548
all 7549
all 7550
all 7551
all 7552
= 2413 1307
imp 7554 89
= 5714 51
imp 7556 89
all 7557
imp 7558 89
imp 7559 407
= 1307 0
imp 7561 407
imp 1058 2555
all 7563
all 7564
imp 7565 1881
imp 7566 89
imp 7567 89
imp 1053 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
= 64 1256
imp 7577 89
imp 7576 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 7561 89
= 4863 5
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7584 7589
imp 3489 7590
imp 7591 89
imp 7583 7592
imp 7593 89
imp 7594 89
imp 7562 7595
imp 7596 89
imp 7597 89
imp 7560 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7559 432
imp 1931 2555
all 7605
all 7606
imp 7607 1950
imp 7608 89
imp 7609 89
imp 1053 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7618 3108
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 3114 7589
imp 3489 7624
imp 7625 89
imp 7623 7626
imp 7627 89
imp 7628 89
imp 3092 7629
imp 7630 89
imp 7631 89
imp 7604 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 125
imp 7603 7638
all 7639
all 7640
imp 7555 7641
imp 7553 7642
imp 7395 7643
imp 7209 7644
imp 7167 7645
imp 5420 7646
imp 7156 7647
imp 7144 7648
imp 4452 7649
imp 7140 7650
imp 7136 7651
imp 7131 7652
imp 7126 7653
imp 5331 7654
imp 7122 7655
imp 7084 7656
imp 7045 7657
imp 7041 7658
imp 4923 7659
imp 7030 7660
imp 2105 7661
imp 1833 7662
all 7663
all 7664
all 7665
all 7666
= 2733 278
* 5 6416
s 7669
+ 7670 1
= 7671 1065
imp 7672 89
all 7673
imp 7674 89
+ 1070 7669
= 148 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 7675 7681
imp 7682 89
imp 1038 7683
imp 1058 7684
all 7685
all 7686
imp 7687 1099
imp 7688 89
imp 7689 89
imp 1053 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 1139
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 1038 7706
imp 3403 7707
all 7708
all 7709
imp 7710 89
imp 7668 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
* 51 2733
s 7720
= 6570 7721
imp 7722 89
all 7723
imp 7724 89
* 1 7721
+ 7726 1283
= 1252 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7725 7732
imp 7733 89
= 678 2971
imp 7735 89
all 7736
imp 7737 89
* 370 1606
s 7739
= 190 7740
imp 7741 89
all 7742
imp 7743 89
* 1 7740
+ 7745 17
= 2539 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7744 7751
imp 7752 89
* 1196 1606
s 7754
= 7 7755
imp 7756 89
all 7757
imp 7758 89
* 1 7755
+ 7760 5
= 2539 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7759 7766
imp 7767 89
s 4671
= 190 7769
imp 7770 89
all 7771
imp 7772 89
= 1237 4671
imp 7774 89
all 7775
imp 7776 89
imp 7777 1246
imp 7778 89
imp 7779 89
imp 1236 7780
imp 7781 89
imp 7782 1393
imp 7782 89
imp 7784 1444
imp 7785 89
imp 7783 7786
imp 7787 89
imp 1038 7788
imp 7773 7789
all 7790
all 7791
imp 7792 89
imp 1213 7793
imp 7794 89
imp 7795 89
imp 1212 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7768 7810
imp 7753 7811
imp 7738 7812
all 7813
all 7814
all 7815
* 2773 2733
s 7817
= 5709 7818
imp 7819 89
all 7820
imp 7821 89
* 1 7818
+ 7823 1276
= 1252 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7822 7829
imp 7830 89
imp 3403 1493
all 7832
all 7833
imp 7834 89
imp 6843 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7831 7844
imp 7845 89
imp 7846 89
imp 7816 7847
imp 7848 89
imp 7849 89
imp 7734 7850
imp 7851 89
imp 7852 89
imp 7719 7853
imp 7854 89
= 1 1059
imp 307 7856
imp 2654 7857
all 7858
imp 7859 89
imp 5918 7860
imp 7861 89
= 358 2415
imp 7863 89
all 7864
imp 7865 89
= 190 1252
imp 7867 89
all 7868
imp 7869 89
imp 7870 3312
all 7871
all 7872
* 4551 5
s 7874
= 678 7875
imp 7876 89
all 7877
imp 7878 89
* 1 7875
+ 7880 133
= 17 7881
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7879 7886
imp 7887 89
imp 7888 89
imp 7873 7889
imp 7890 89
imp 7891 89
imp 1053 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 7113
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
= 7 1059
imp 7906 89
all 7907
imp 7908 89
imp 2538 4258
all 7910
all 7911
imp 7912 2573
imp 7913 89
imp 7914 89
imp 1053 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
* 2733 5
+ 17 7924
+ 51 5735
= 7925 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7923 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 7909 7940
imp 362 7941
all 7942
= 3584 1606
imp 7944 89
all 7945
imp 7946 89
= 2985 1214
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
+ 6333 1
= 7953 2773
imp 7954 89
all 7955
imp 7956 89
= 4108 1534
imp 7958 89
all 7959
imp 7960 89
= 2314 2737
imp 7962 89
all 7963
imp 7964 89
= 8 1215
imp 7966 89
all 7967
imp 7968 89
= 59 2539
imp 7970 89
all 7971
imp 7972 89
imp 7973 4441
imp 329 7974
imp 7969 7975
all 7976
= 2980 1307
imp 7978 89
all 7979
imp 7980 89
* 2415 1214
* 7982 1
= 7983 1307
imp 7984 89
all 7985
imp 7986 89
imp 7981 7987
s 2416
* 7989 2772
s 7990
= 1540 7991
imp 7992 89
all 7993
imp 7994 89
* 1 7991
+ 7996 264
= 1606 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7995 8002
imp 8003 89
imp 8004 2813
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
= 297 1534
imp 8013 89
all 8014
imp 8015 89
= 59 1215
imp 8017 89
all 8018
imp 8019 89
= 1 1534
imp 307 8021
imp 8020 8022
all 8023
imp 8024 89
imp 8016 8025
imp 8026 89
* 1534 1
= 8028 1606
imp 8029 89
all 8030
imp 8031 89
= 8028 1307
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8032 8037
imp 8038 89
imp 8039 89
imp 8027 8040
imp 8041 89
* 2365 1254
= 8043 2971
* 5234 7248
s 8045
= 1540 8046
imp 8047 89
all 8048
imp 8049 89
v n36
* 1 8046
+ 8052 264
= 8051 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8050 8058
imp 8059 89
* 4343 5
s 8061
= 2771 8062
imp 8063 89
all 8064
imp 8065 89
* 1 8062
+ 8067 2769
= 17 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8066 8073
imp 8074 89
imp 8075 89
imp 8060 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8060 2813
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 2838
imp 8093 89
imp 8094 89
imp 8084 8095
imp 8096 89
imp 8097 89
imp 8044 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8042 8139
imp 8042 89
* 2416 2772
s 8142
= 1540 8143
imp 8144 89
all 8145
imp 8146 89
* 1 8143
+ 8148 264
= 1606 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 8147 8154
imp 8155 89
imp 8156 2813
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 2945
imp 8165 89
imp 8141 8166
imp 8167 89
imp 8140 8168
imp 8169 89
+ 1253 1
= 8171 5234
imp 8172 89
all 8173
imp 8174 89
= 3988 1252
imp 8176 89
all 8177
imp 8178 89
= 1533 6107
imp 8180 89
all 8181
imp 8182 89
= 8 2772
imp 8184 89
all 8185
imp 8186 89
= 59 3754
imp 8188 89
all 8189
imp 8190 89
imp 8191 2658
imp 329 8192
imp 8187 8193
all 8194
= 4924 1186
imp 8196 89
all 8197
imp 8198 89
* 1606 2772
* 8200 1
= 8201 1186
imp 8202 89
all 8203
imp 8204 89
imp 8199 8205
imp 2754 1585
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
+ 3398 1
= 8215 51
imp 8216 89
all 8217
imp 8218 89
imp 8219 407
imp 6025 1881
imp 8221 89
imp 8222 89
imp 1053 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 3059
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
= 297 3398
imp 8237 89
all 8238
imp 8239 89
* 3398 1
= 8241 5
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 3069 8246
imp 8240 8247
imp 8248 89
imp 8236 8249
imp 8250 89
imp 8251 89
imp 3027 8252
imp 8253 89
imp 8254 89
imp 8220 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8219 432
imp 1931 6022
all 8262
all 8263
imp 8264 1950
imp 8265 89
imp 8266 89
imp 1053 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 3108
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 3114 8246
imp 8240 8281
imp 8282 89
imp 8280 8283
imp 8284 89
imp 8285 89
imp 3092 8286
imp 8287 89
imp 8288 89
imp 8261 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 125
imp 8260 8295
all 8296
all 8297
imp 8214 8298
imp 8206 8299
imp 7424 8300
imp 8195 8301
imp 8183 8302
imp 1531 8303
imp 8179 8304
imp 8175 8305
all 8306
all 8307
all 8308
all 8309
all 8310
all 8311
all 8312
= 1308 1256
imp 8314 89
= 6575 51
imp 8316 89
all 8317
imp 8318 89
imp 8319 407
imp 1058 3567
all 8321
all 8322
imp 8323 1881
imp 8324 89
imp 8325 89
imp 1053 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 3059
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
= 5735 5
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 3069 8344
imp 4433 8345
imp 8346 89
imp 8339 8347
imp 8348 89
imp 8349 89
imp 3027 8350
imp 8351 89
imp 8352 89
imp 8320 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8319 432
imp 1931 3567
all 8360
all 8361
imp 8362 1950
imp 8363 89
imp 8364 89
imp 1053 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 3108
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 3114 8344
imp 4433 8379
imp 8380 89
imp 8378 8381
imp 8382 89
imp 8383 89
imp 3092 8384
imp 8385 89
imp 8386 89
imp 8359 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 125
imp 8358 8393
all 8394
all 8395
imp 8315 8396
imp 8313 8397
imp 8170 8398
imp 8012 8399
imp 7988 8400
imp 6293 8401
imp 7977 8402
imp 7965 8403
imp 5335 8404
imp 7961 8405
imp 7957 8406
imp 7952 8407
imp 7947 8408
imp 6204 8409
imp 7943 8410
imp 7905 8411
imp 7866 8412
imp 7862 8413
imp 5795 8414
imp 7855 8415
imp 2105 8416
imp 1833 8417
all 8418
all 8419
all 8420
all 8421
all 8422
= 1252 278
* 5 7248
s 8425
+ 8426 1
= 8427 1065
imp 8428 89
all 8429
imp 8430 89
+ 1070 8425
= 148 8432
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 8431 8437
imp 8438 89
imp 1038 8439
imp 1058 8440
all 8441
all 8442
imp 8443 1099
imp 8444 89
imp 8445 89
imp 1053 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 1139
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 1038 8462
imp 4347 8463
all 8464
all 8465
imp 8466 89
imp 8424 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
* 51 1252
s 8476
= 7396 8477
imp 8478 89
all 8479
imp 8480 89
* 1 8477
+ 8482 2733
= 2772 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8481 8488
imp 8489 89
= 678 2364
imp 8491 89
all 8492
imp 8493 89
* 370 2539
s 8495
= 190 8496
imp 8497 89
all 8498
imp 8499 89
* 1 8496
+ 8501 17
= 2971 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8500 8507
imp 8508 89
* 1196 2539
s 8510
= 7 8511
imp 8512 89
all 8513
imp 8514 89
* 1 8511
+ 8516 5
= 2971 8517
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8515 8522
imp 8523 89
s 5549
= 190 8525
imp 8526 89
all 8527
imp 8528 89
= 1237 5549
imp 8530 89
all 8531
imp 8532 89
imp 8533 1246
imp 8534 89
imp 8535 89
imp 1236 8536
imp 8537 89
imp 8538 1393
imp 8538 89
imp 8540 1444
imp 8541 89
imp 8539 8542
imp 8543 89
imp 1038 8544
imp 8529 8545
all 8546
all 8547
imp 8548 89
imp 1213 8549
imp 8550 89
imp 8551 89
imp 1212 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8524 8566
imp 8509 8567
imp 8494 8568
all 8569
all 8570
all 8571
* 2737 1252
s 8573
= 6570 8574
imp 8575 89
all 8576
imp 8577 89
* 1 8574
+ 8579 1283
= 2772 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8578 8585
imp 8586 89
imp 4347 1493
all 8588
all 8589
imp 8590 89
imp 7668 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8587 8600
imp 8601 89
imp 8602 89
imp 8572 8603
imp 8604 89
imp 8605 89
imp 8490 8606
imp 8607 89
imp 8608 89
imp 8475 8609
imp 8610 89
= 1 1276
imp 307 8612
imp 3654 8613
all 8614
imp 8615 89
imp 2460 8616
imp 8617 89
= 358 1059
imp 8619 89
all 8620
imp 8621 89
= 190 2772
imp 8623 89
all 8624
imp 8625 89
imp 8626 4258
all 8627
all 8628
* 2734 5
s 8630
= 678 8631
imp 8632 89
all 8633
imp 8634 89
* 1 8631
+ 8636 133
= 17 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8635 8642
imp 8643 89
imp 8644 89
imp 8629 8645
imp 8646 89
imp 8647 89
imp 1053 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 7934
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
= 7 1276
imp 8662 89
all 8663
imp 8664 89
imp 2538 5149
all 8666
all 8667
imp 8668 2573
imp 8669 89
imp 8670 89
imp 1053 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
* 1252 5
+ 17 8680
+ 51 3070
= 8681 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8679 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8665 8696
imp 362 8697
all 8698
= 2980 2539
imp 8700 89
all 8701
imp 8702 89
= 3953 2415
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
+ 7168 1
= 8709 2737
imp 8710 89
all 8711
imp 8712 89
= 2957 1215
imp 8714 89
all 8715
imp 8716 89
= 8 2416
imp 8718 89
all 8719
imp 8720 89
imp 8721 2977
all 8722
s 2642
* 8724 1606
s 8725
= 1540 8726
imp 8727 89
all 8728
imp 8729 89
* 1 8726
+ 8731 264
= 2539 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8730 8737
imp 8738 89
imp 8739 1585
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
= 297 1215
imp 8748 89
all 8749
imp 8750 89
= 59 2416
imp 8752 89
all 8753
imp 8754 89
= 1 1215
imp 307 8756
imp 8755 8757
all 8758
imp 8759 89
imp 8751 8760
imp 8761 89
* 1215 1
= 8763 2539
imp 8764 89
all 8765
imp 8766 89
= 8763 1186
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8767 8772
imp 8773 89
imp 8774 89
imp 8762 8775
imp 8776 89
* 3399 1254
= 8778 1283
* 6107 8051
s 8780
= 1540 8781
imp 8782 89
all 8783
imp 8784 89
v n37
* 1 8781
+ 8787 264
= 8786 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8785 8793
imp 8794 89
imp 8795 2789
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8795 2813
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 2838
imp 8812 89
imp 8813 89
imp 8803 8814
imp 8815 89
imp 8816 89
imp 8779 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8777 8858
imp 8777 89
imp 3019 2945
imp 8861 89
imp 8860 8862
imp 8863 89
imp 8859 8864
imp 8865 89
+ 2773 1
= 8867 6107
imp 8868 89
all 8869
imp 8870 89
= 4898 2772
imp 8872 89
all 8873
imp 8874 89
= 1533 6944
imp 8876 89
all 8877
imp 8878 89
= 8 1606
imp 8880 89
all 8881
imp 8882 89
= 59 4671
imp 8884 89
all 8885
imp 8886 89
imp 8887 2658
imp 329 8888
imp 8883 8889
all 8890
= 5796 1186
imp 8892 89
all 8893
imp 8894 89
* 2539 1606
* 8896 1
= 8897 1186
imp 8898 89
all 8899
imp 8900 89
imp 8895 8901
imp 3763 1585
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
+ 2262 1
= 8911 51
imp 8912 89
all 8913
imp 8914 89
imp 8915 407
imp 6862 1881
imp 8917 89
imp 8918 89
imp 1053 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 3059
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
= 297 2262
imp 8933 89
all 8934
imp 8935 89
* 2262 1
= 8937 5
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 3069 8942
imp 8936 8943
imp 8944 89
imp 8932 8945
imp 8946 89
imp 8947 89
imp 3027 8948
imp 8949 89
imp 8950 89
imp 8916 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8915 432
imp 1931 6859
all 8958
all 8959
imp 8960 1950
imp 8961 89
imp 8962 89
imp 1053 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 3108
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 3114 8942
imp 8936 8977
imp 8978 89
imp 8976 8979
imp 8980 89
imp 8981 89
imp 3092 8982
imp 8983 89
imp 8984 89
imp 8957 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 125
imp 8956 8991
all 8992
all 8993
imp 8910 8994
imp 8902 8995
imp 8199 8996
imp 8891 8997
imp 8879 8998
imp 1531 8999
imp 8875 9000
imp 8871 9001
all 9002
all 9003
all 9004
all 9005
all 9006
all 9007
all 9008
= 1534 1214
imp 9010 89
imp 9011 3132
imp 9009 9012
imp 8866 9013
imp 8747 9014
imp 2996 9015
imp 2984 9016
imp 8723 9017
imp 2966 9018
imp 1531 9019
imp 8717 9020
imp 8713 9021
imp 8708 9022
imp 8703 9023
imp 7041 9024
imp 8699 9025
imp 8661 9026
imp 8622 9027
imp 8618 9028
imp 6655 9029
imp 8611 9030
imp 2105 9031
imp 1833 9032
all 9033
all 9034
all 9035
all 9036
all 9037
all 9038
= 2772 278
* 5 8051
s 9041
+ 9042 1
= 9043 1065
imp 9044 89
all 9045
imp 9046 89
+ 1070 9041
= 148 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9047 9053
imp 9054 89
imp 1038 9055
imp 1058 9056
all 9057
all 9058
imp 9059 1099
imp 9060 89
imp 9061 89
imp 1053 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 1139
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 1038 9078
imp 5238 9079
all 9080
all 9081
imp 9082 89
imp 9040 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
* 51 2772
s 9092
= 8171 9093
imp 9094 89
all 9095
imp 9096 89
* 1 9093
+ 9098 1252
= 1606 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9097 9104
imp 9105 89
= 678 3398
imp 9107 89
all 9108
imp 9109 89
* 370 2971
s 9111
= 190 9112
imp 9113 89
all 9114
imp 9115 89
* 1 9112
+ 9117 17
= 2364 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9116 9123
imp 9124 89
* 1196 2971
s 9126
= 7 9127
imp 9128 89
all 9129
imp 9130 89
* 1 9127
+ 9132 5
= 2364 9133
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 9131 9138
imp 9139 89
s 6416
= 190 9141
imp 9142 89
all 9143
imp 9144 89
= 1237 6416
imp 9146 89
all 9147
imp 9148 89
imp 9149 1246
imp 9150 89
imp 9151 89
imp 1236 9152
imp 9153 89
imp 9154 1393
imp 9154 89
imp 9156 1444
imp 9157 89
imp 9155 9158
imp 9159 89
imp 1038 9160
imp 9145 9161
all 9162
all 9163
imp 9164 89
imp 1213 9165
imp 9166 89
imp 9167 89
imp 1212 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9140 9182
imp 9125 9183
imp 9110 9184
all 9185
all 9186
all 9187
* 2962 2772
s 9189
= 7396 9190
imp 9191 89
all 9192
imp 9193 89
* 1 9190
+ 9195 2733
= 1606 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9194 9201
imp 9202 89
imp 5238 1493
all 9204
all 9205
imp 9206 89
imp 8424 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9203 9216
imp 9217 89
imp 9218 89
imp 9188 9219
imp 9220 89
imp 9221 89
imp 9106 9222
imp 9223 89
imp 9224 89
imp 9091 9225
imp 9226 89
= 1 1283
imp 307 9228
imp 4563 9229
all 9230
imp 9231 89
imp 3489 9232
imp 9233 89
= 358 1276
imp 9235 89
all 9236
imp 9237 89
= 190 1606
imp 9239 89
all 9240
imp 9241 89
imp 9242 5149
all 9243
all 9244
* 1253 5
s 9246
= 678 9247
imp 9248 89
all 9249
imp 9250 89
* 1 9247
+ 9252 133
= 17 9253
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
imp 9251 9258
imp 9259 89
imp 9260 89
imp 9245 9261
imp 9262 89
imp 9263 89
imp 1053 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 8690
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
= 7 1283
imp 9278 89
all 9279
imp 9280 89
imp 2538 6022
all 9282
all 9283
imp 9284 2573
imp 9285 89
imp 9286 89
imp 1053 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
* 2772 5
+ 17 9296
+ 51 4033
= 9297 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9295 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 9281 9312
imp 362 9313
all 9314
= 2985 2971
imp 9316 89
all 9317
imp 9318 89
= 4863 1059
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
= 2633 2962
imp 9325 89
all 9326
imp 9327 89
= 3931 1522
imp 9329 89
all 9330
imp 9331 89
imp 2650 3950
all 9333
* 2679 2539
s 9335
= 1540 9336
imp 9337 89
all 9338
imp 9339 89
* 1 9336
+ 9341 264
= 2971 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9340 9347
imp 9348 89
imp 9349 1585
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
= 2718 2971
imp 9358 89
all 9359
imp 9360 89
imp 9361 2727
imp 9362 89
imp 9363 89
imp 2717 9364
imp 9365 89
* 2737 8786
s 9367
= 1540 9368
imp 9369 89
all 9370
imp 9371 89
v n38
* 1 9368
+ 9374 264
= 9373 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9372 9380
imp 9381 89
imp 9382 2789
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9382 2813
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 2838
imp 9399 89
imp 9400 89
imp 9390 9401
imp 9402 89
imp 9403 89
imp 2736 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9366 9445
imp 9366 89
* 1019 2539
s 9448
= 1540 9449
imp 9450 89
all 9451
imp 9452 89
* 1 9449
+ 9454 264
= 2971 9455
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 9453 9460
imp 9461 89
imp 9462 1585
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 2945
imp 9471 89
imp 9447 9472
imp 9473 89
imp 9446 9474
imp 9475 89
= 2952 6944
imp 9477 89
all 9478
imp 9479 89
= 5770 1214
imp 9481 89
all 9482
imp 9483 89
= 1533 7769
imp 9485 89
all 9486
imp 9487 89
= 59 5549
imp 9489 89
all 9490
imp 9491 89
imp 9492 2658
imp 329 9493
imp 2970 9494
all 9495
= 6656 1186
imp 9497 89
all 9498
imp 9499 89
* 2971 2539
* 9501 1
= 9502 1186
imp 9503 89
all 9504
imp 9505 89
imp 9500 9506
* 2642 3754
s 9508
= 1540 9509
imp 9510 89
all 9511
imp 9512 89
* 1 9509
+ 9514 264
= 4671 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9513 9520
imp 9521 89
imp 9522 1585
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
+ 2738 1
= 9531 51
imp 9532 89
all 9533
imp 9534 89
imp 9535 407
imp 7687 1881
imp 9537 89
imp 9538 89
imp 1053 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 3059
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
= 297 2738
imp 9553 89
all 9554
imp 9555 89
* 2738 1
= 9557 5
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 3069 9562
imp 9556 9563
imp 9564 89
imp 9552 9565
imp 9566 89
imp 9567 89
imp 3027 9568
imp 9569 89
imp 9570 89
imp 9536 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9535 432
imp 1931 7684
all 9578
all 9579
imp 9580 1950
imp 9581 89
imp 9582 89
imp 1053 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 3108
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 3114 9562
imp 9556 9597
imp 9598 89
imp 9596 9599
imp 9600 89
imp 9601 89
imp 3092 9602
imp 9603 89
imp 9604 89
imp 9577 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 125
imp 9576 9611
all 9612
all 9613
imp 9530 9614
imp 9507 9615
imp 8895 9616
imp 9496 9617
imp 9488 9618
imp 1531 9619
imp 9484 9620
imp 9480 9621
all 9622
all 9623
all 9624
all 9625
all 9626
all 9627
all 9628
= 1532 2415
imp 9630 89
imp 9631 4090
imp 9629 9632
imp 9476 9633
imp 9357 9634
imp 3964 9635
imp 2989 9636
imp 9334 9637
imp 3940 9638
imp 1531 9639
imp 9332 9640
imp 9328 9641
imp 9324 9642
imp 9319 9643
imp 7862 9644
imp 9315 9645
imp 9277 9646
imp 9238 9647
imp 9234 9648
imp 7480 9649
imp 9227 9650
imp 2105 9651
imp 1833 9652
all 9653
all 9654
all 9655
all 9656
all 9657
all 9658
all 9659
= 1606 278
* 5 8786
s 9662
+ 9663 1
= 9664 1065
imp 9665 89
all 9666
imp 9667 89
+ 1070 9662
= 148 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9668 9674
imp 9675 89
imp 1038 9676
imp 1058 9677
all 9678
all 9679
imp 9680 1099
imp 9681 89
imp 9682 89
imp 1053 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 1139
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 1038 9699
imp 6111 9700
all 9701
all 9702
imp 9703 89
imp 9661 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
* 51 1606
s 9713
= 8867 9714
imp 9715 89
all 9716
imp 9717 89
* 1 9714
+ 9719 2772
= 2539 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9718 9725
imp 9726 89
= 678 2262
imp 9728 89
all 9729
imp 9730 89
* 370 2364
s 9732
= 190 9733
imp 9734 89
all 9735
imp 9736 89
* 1 9733
+ 9738 17
= 3398 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9737 9744
imp 9745 89
* 1196 2364
s 9747
= 7 9748
imp 9749 89
all 9750
imp 9751 89
* 1 9748
+ 9753 5
= 3398 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9752 9759
imp 9760 89
s 7248
= 190 9762
imp 9763 89
all 9764
imp 9765 89
= 1237 7248
imp 9767 89
all 9768
imp 9769 89
imp 9770 1246
imp 9771 89
imp 9772 89
imp 1236 9773
imp 9774 89
imp 9775 1393
imp 9775 89
imp 9777 1444
imp 9778 89
imp 9776 9779
imp 9780 89
imp 1038 9781
imp 9766 9782
all 9783
all 9784
imp 9785 89
imp 1213 9786
imp 9787 89
imp 9788 89
imp 1212 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9761 9803
imp 9746 9804
imp 9731 9805
all 9806
all 9807
all 9808
* 3936 1606
s 9810
= 8171 9811
imp 9812 89
all 9813
imp 9814 89
* 1 9811
+ 9816 1252
= 2539 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 9815 9822
imp 9823 89
imp 6111 1493
all 9825
all 9826
imp 9827 89
imp 9040 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
imp 9824 9837
imp 9838 89
imp 9839 89
imp 9809 9840
imp 9841 89
imp 9842 89
imp 9727 9843
imp 9844 89
imp 9845 89
imp 9712 9846
imp 9847 89
= 1 2733
imp 307 9849
imp 5444 9850
all 9851
imp 9852 89
imp 4433 9853
imp 9854 89
= 358 1283
imp 9856 89
all 9857
imp 9858 89
= 190 2539
imp 9860 89
all 9861
imp 9862 89
imp 9863 6022
all 9864
all 9865
= 678 2775
imp 9867 89
all 9868
imp 9869 89
+ 2780 133
= 17 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9870 9876
imp 9877 89
imp 9878 89
imp 9866 9879
imp 9880 89
imp 9881 89
imp 1053 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 9306
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
= 7 2733
imp 9896 89
all 9897
imp 9898 89
imp 2538 6859
all 9900
all 9901
imp 9902 2573
imp 9903 89
imp 9904 89
imp 1053 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
* 1606 5
+ 17 9914
+ 51 4924
= 9915 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9913 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 9899 9930
imp 362 9931
all 9932
= 2621 2364
imp 9934 89
all 9935
imp 9936 89
= 5735 1220
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
= 2633 3936
imp 9943 89
all 9944
imp 9945 89
imp 2650 4860
all 9947
* 1283 1220
* 9949 1
= 9950 1186
imp 9951 89
all 9952
imp 9953 89
imp 4867 9954
* 2679 2971
s 9956
= 1540 9957
imp 9958 89
all 9959
imp 9960 89
* 1 9957
+ 9962 264
= 2364 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9961 9968
imp 9969 89
imp 9970 1585
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
= 2718 2364
imp 9979 89
all 9980
imp 9981 89
imp 9982 2727
imp 9983 89
imp 9984 89
imp 2717 9985
imp 9986 89
* 2737 9373
s 9988
= 1540 9989
imp 9990 89
all 9991
imp 9992 89
v n39
* 1 9989
+ 9995 264
= 9994 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9993 10001
imp 10002 89
imp 10003 2789
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10003 2813
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 2838
imp 10020 89
imp 10021 89
imp 10011 10022
imp 10023 89
imp 10024 89
imp 2736 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 9987 10066
imp 9987 89
* 1019 2971
s 10069
= 1540 10070
imp 10071 89
all 10072
imp 10073 89
* 1 10070
+ 10075 264
= 2364 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10074 10081
imp 10082 89
imp 10083 1585
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 2945
imp 10092 89
imp 10068 10093
imp 10094 89
imp 10067 10095
imp 10096 89
= 2952 7769
imp 10098 89
all 10099
imp 10100 89
= 1533 8525
imp 10102 89
all 10103
imp 10104 89
= 59 6416
imp 10106 89
all 10107
imp 10108 89
imp 10109 2658
imp 329 10110
imp 2970 10111
all 10112
= 7481 1186
imp 10114 89
all 10115
imp 10116 89
* 2364 2415
* 10118 1
= 10119 1186
imp 10120 89
all 10121
imp 10122 89
imp 10117 10123
* 2642 4671
s 10125
= 1540 10126
imp 10127 89
all 10128
imp 10129 89
* 1 10126
+ 10131 264
= 5549 10132
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 10130 10137
imp 10138 89
imp 10139 1585
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
+ 2745 1
= 10148 51
imp 10149 89
all 10150
imp 10151 89
imp 10152 407
imp 8443 1881
imp 10154 89
imp 10155 89
imp 1053 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 3059
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
= 297 2745
imp 10170 89
all 10171
imp 10172 89
* 2745 1
= 10174 5
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 3069 10179
imp 10173 10180
imp 10181 89
imp 10169 10182
imp 10183 89
imp 10184 89
imp 3027 10185
imp 10186 89
imp 10187 89
imp 10153 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10152 432
imp 1931 8440
all 10195
all 10196
imp 10197 1950
imp 10198 89
imp 10199 89
imp 1053 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 3108
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 3114 10179
imp 10173 10214
imp 10215 89
imp 10213 10216
imp 10217 89
imp 10218 89
imp 3092 10219
imp 10220 89
imp 10221 89
imp 10194 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 125
imp 10193 10228
all 10229
all 10230
imp 10147 10231
imp 10124 10232
imp 2984 10233
imp 10113 10234
imp 10105 10235
imp 1531 10236
imp 2961 10237
imp 10101 10238
all 10239
all 10240
all 10241
all 10242
all 10243
all 10244
all 10245
imp 3149 4981
imp 10246 10247
imp 10097 10248
imp 9978 10249
imp 9955 10250
imp 2666 10251
imp 9948 10252
imp 4850 10253
imp 1531 10254
imp 2641 10255
imp 9946 10256
imp 9942 10257
imp 9937 10258
imp 2620 10259
imp 9933 10260
imp 9895 10261
imp 9859 10262
imp 9855 10263
imp 8240 10264
imp 9848 10265
imp 2105 10266
imp 1833 10267
all 10268
all 10269
all 10270
all 10271
all 10272
all 10273
all 10274
all 10275
= 2539 278
* 5 9373
s 10278
+ 10279 1
= 10280 1065
imp 10281 89
all 10282
imp 10283 89
+ 1070 10278
= 148 10285
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 10284 10290
imp 10291 89
imp 1038 10292
imp 1058 10293
all 10294
all 10295
imp 10296 1099
imp 10297 89
imp 10298 89
imp 1053 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 1139
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 1038 10315
imp 6948 10316
all 10317
all 10318
imp 10319 89
imp 10277 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
+ 2737 1
* 51 2539
s 10330
= 10329 10331
imp 10332 89
all 10333
imp 10334 89
* 1 10331
+ 10336 1606
= 2971 10337
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
imp 10335 10342
imp 10343 89
= 678 2738
imp 10345 89
all 10346
imp 10347 89
* 370 3398
s 10349
= 190 10350
imp 10351 89
all 10352
imp 10353 89
* 1 10350
+ 10355 17
= 2262 10356
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 10354 10361
imp 10362 89
* 1196 3398
s 10364
= 7 10365
imp 10366 89
all 10367
imp 10368 89
* 1 10365
+ 10370 5
= 2262 10371
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
imp 10369 10376
imp 10377 89
s 8051
= 190 10379
imp 10380 89
all 10381
imp 10382 89
= 1237 8051
imp 10384 89
all 10385
imp 10386 89
imp 10387 1246
imp 10388 89
imp 10389 89
imp 1236 10390
imp 10391 89
imp 10392 1393
imp 10392 89
imp 10394 1444
imp 10395 89
imp 10393 10396
imp 10397 89
imp 1038 10398
imp 10383 10399
all 10400
all 10401
imp 10402 89
imp 1213 10403
imp 10404 89
imp 10405 89
imp 1212 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10378 10420
imp 10363 10421
imp 10348 10422
all 10423
all 10424
all 10425
* 2365 2539
s 10427
= 8867 10428
imp 10429 89
all 10430
imp 10431 89
* 1 10428
+ 10433 2772
= 2971 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 10432 10439
imp 10440 89
imp 6948 1493
all 10442
all 10443
imp 10444 89
imp 9661 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
imp 10441 10454
imp 10455 89
imp 10456 89
imp 10426 10457
imp 10458 89
imp 10459 89
imp 10344 10460
imp 10461 89
imp 10462 89
imp 10328 10463
imp 10464 89
= 1 1252
imp 307 10466
imp 6317 10467
all 10468
imp 10469 89
imp 3068 10470
imp 10471 89
imp 2483 6859
all 10473
all 10474
imp 10475 2502
imp 10476 89
imp 10477 89
imp 1053 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 9924
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 2538 7684
all 10492
all 10493
imp 10494 2573
imp 10495 89
imp 10496 89
imp 1053 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
* 2539 5
+ 17 10506
+ 51 5796
= 10507 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10505 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
imp 2534 10522
imp 362 10523
all 10524
= 2621 3398
imp 10526 89
all 10527
imp 10528 89
= 3070 1220
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
= 2633 2365
imp 10535 89
all 10536
imp 10537 89
imp 2650 5732
all 10539
* 2679 2364
s 10541
= 1540 10542
imp 10543 89
all 10544
imp 10545 89
* 1 10542
+ 10547 264
= 3398 10548
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 10546 10553
imp 10554 89
imp 10555 1585
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
= 2718 3398
imp 10564 89
all 10565
imp 10566 89
imp 10567 2727
imp 10568 89
imp 10569 89
imp 2717 10570
imp 10571 89
* 2737 9994
s 10573
= 1540 10574
imp 10575 89
all 10576
imp 10577 89
v n40
* 1 10574
+ 10580 264
= 10579 10581
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
imp 10578 10586
imp 10587 89
imp 10588 2789
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10588 2813
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 2838
imp 10605 89
imp 10606 89
imp 10596 10607
imp 10608 89
imp 10609 89
imp 2736 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10572 10651
imp 10572 89
* 1019 2364
s 10654
= 1540 10655
imp 10656 89
all 10657
imp 10658 89
* 1 10655
+ 10660 264
= 3398 10661
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 10659 10666
imp 10667 89
imp 10668 1585
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 2945
imp 10677 89
imp 10653 10678
imp 10679 89
imp 10652 10680
imp 10681 89
= 2952 8525
imp 10683 89
all 10684
imp 10685 89
= 1533 9141
imp 10687 89
all 10688
imp 10689 89
= 59 7248
imp 10691 89
all 10692
imp 10693 89
imp 10694 2658
imp 329 10695
imp 2970 10696
all 10697
* 2642 5549
s 10699
= 1540 10700
imp 10701 89
all 10702
imp 10703 89
* 1 10700
+ 10705 264
= 6416 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10704 10711
imp 10712 89
imp 10713 1585
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
+ 3754 1
= 10722 51
imp 10723 89
all 10724
imp 10725 89
imp 10726 407
imp 9059 1881
imp 10728 89
imp 10729 89
imp 1053 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 3059
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
= 297 3754
imp 10744 89
all 10745
imp 10746 89
* 3754 1
= 10748 5
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
imp 3069 10753
imp 10747 10754
imp 10755 89
imp 10743 10756
imp 10757 89
imp 10758 89
imp 3027 10759
imp 10760 89
imp 10761 89
imp 10727 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10726 432
imp 1931 9056
all 10769
all 10770
imp 10771 1950
imp 10772 89
imp 10773 89
imp 1053 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 3108
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 3114 10753
imp 10747 10788
imp 10789 89
imp 10787 10790
imp 10791 89
imp 10792 89
imp 3092 10793
imp 10794 89
imp 10795 89
imp 10768 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 125
imp 10767 10802
all 10803
all 10804
imp 10721 10805
imp 2996 10806
imp 2984 10807
imp 10698 10808
imp 10690 10809
imp 1531 10810
imp 2961 10811
imp 10686 10812
all 10813
all 10814
all 10815
all 10816
all 10817
all 10818
all 10819
imp 3149 5853
imp 10820 10821
imp 10682 10822
imp 10563 10823
imp 2678 10824
imp 2666 10825
imp 10540 10826
imp 5722 10827
imp 1531 10828
imp 2641 10829
imp 10538 10830
imp 10534 10831
imp 10529 10832
imp 2620 10833
imp 10525 10834
imp 10491 10835
imp 2479 10836
imp 10472 10837
imp 8936 10838
imp 10465 10839
imp 2105 10840
imp 1833 10841
all 10842
all 10843
all 10844
all 10845
all 10846
all 10847
all 10848
all 10849
all 10850
= 2971 278
* 5 9994
s 10853
+ 10854 1
= 10855 1065
imp 10856 89
all 10857
imp 10858 89
+ 1070 10853
= 148 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 10859 10865
imp 10866 89
imp 1038 10867
imp 1058 10868
all 10869
all 10870
imp 10871 1099
imp 10872 89
imp 10873 89
imp 1053 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 1139
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 1038 10890
imp 7773 10891
all 10892
all 10893
imp 10894 89
imp 10852 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
+ 2962 1
* 51 2971
s 10905
= 10904 10906
imp 10907 89
all 10908
imp 10909 89
* 1 10906
+ 10911 2539
= 2364 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10910 10917
imp 10918 89
= 678 2745
imp 10920 89
all 10921
imp 10922 89
* 370 2262
s 10924
= 190 10925
imp 10926 89
all 10927
imp 10928 89
* 1 10925
+ 10930 17
= 2738 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10929 10936
imp 10937 89
* 1196 2262
s 10939
= 7 10940
imp 10941 89
all 10942
imp 10943 89
* 1 10940
+ 10945 5
= 2738 10946
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 10944 10951
imp 10952 89
s 8786
= 190 10954
imp 10955 89
all 10956
imp 10957 89
= 1237 8786
imp 10959 89
all 10960
imp 10961 89
imp 10962 1246
imp 10963 89
imp 10964 89
imp 1236 10965
imp 10966 89
imp 10967 1393
imp 10967 89
imp 10969 1444
imp 10970 89
imp 10968 10971
imp 10972 89
imp 1038 10973
imp 10958 10974
all 10975
all 10976
imp 10977 89
imp 1213 10978
imp 10979 89
imp 10980 89
imp 1212 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10953 10995
imp 10938 10996
imp 10923 10997
all 10998
all 10999
all 11000
* 3399 2971
s 11002
= 10329 11003
imp 11004 89
all 11005
imp 11006 89
* 1 11003
+ 11008 1606
= 2364 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 11007 11014
imp 11015 89
imp 7773 1493
all 11017
all 11018
imp 11019 89
imp 10277 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
imp 11016 11029
imp 11030 89
imp 11031 89
imp 11001 11032
imp 11033 89
imp 11034 89
imp 10919 11035
imp 11036 89
imp 11037 89
imp 10903 11038
imp 11039 89
imp 2483 7684
all 11041
all 11042
imp 11043 2502
imp 11044 89
imp 11045 89
imp 1053 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
imp 11054 2525
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 2538 8440
all 11060
all 11061
imp 11062 2573
imp 11063 89
imp 11064 89
imp 1053 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 2596
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 2534 11079
imp 362 11080
all 11081
= 2621 2262
imp 11083 89
all 11084
imp 11085 89
= 2633 3399
imp 11087 89
all 11088
imp 11089 89
imp 2650 6593
all 11091
* 2679 3398
s 11093
= 1540 11094
imp 11095 89
all 11096
imp 11097 89
* 1 11094
+ 11099 264
= 2262 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 11098 11105
imp 11106 89
imp 11107 1585
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
= 2718 2262
imp 11116 89
all 11117
imp 11118 89
imp 11119 2727
imp 11120 89
imp 11121 89
imp 2717 11122
imp 11123 89
* 2737 10579
s 11125
= 1540 11126
imp 11127 89
all 11128
imp 11129 89
v n41
* 1 11126
+ 11132 264
= 11131 11133
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 11130 11138
imp 11139 89
imp 11140 2789
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11140 2813
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 2838
imp 11157 89
imp 11158 89
imp 11148 11159
imp 11160 89
imp 11161 89
imp 2736 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11124 11203
imp 11124 89
* 1019 3398
s 11206
= 1540 11207
imp 11208 89
all 11209
imp 11210 89
* 1 11207
+ 11212 264
= 2262 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11211 11218
imp 11219 89
imp 11220 1585
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 2945
imp 11229 89
imp 11205 11230
imp 11231 89
imp 11204 11232
imp 11233 89
= 2952 9141
imp 11235 89
all 11236
imp 11237 89
= 1533 9762
imp 11239 89
all 11240
imp 11241 89
= 59 8051
imp 11243 89
all 11244
imp 11245 89
imp 11246 2658
imp 329 11247
imp 2970 11248
all 11249
* 2642 6416
s 11251
= 1540 11252
imp 11253 89
all 11254
imp 11255 89
* 1 11252
+ 11257 264
= 7248 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11256 11263
imp 11264 89
imp 11265 1585
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 3132
imp 2996 11274
imp 2984 11275
imp 11250 11276
imp 11242 11277
imp 1531 11278
imp 2961 11279
imp 11238 11280
all 11281
all 11282
all 11283
all 11284
all 11285
all 11286
all 11287
imp 11288 3252
imp 11234 11289
imp 11115 11290
imp 2678 11291
imp 2666 11292
imp 11092 11293
imp 6583 11294
imp 1531 11295
imp 2641 11296
imp 11090 11297
imp 2631 11298
imp 11086 11299
imp 2620 11300
imp 11082 11301
imp 11059 11302
imp 2479 11303
imp 2475 11304
imp 9556 11305
imp 11040 11306
imp 2105 11307
imp 1833 11308
all 11309
all 11310
all 11311
all 11312
all 11313
all 11314
all 11315
all 11316
all 11317
all 11318
= 2364 278
* 5 10579
s 11321
+ 11322 1
= 11323 1065
imp 11324 89
all 11325
imp 11326 89
+ 1070 11321
= 148 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 11327 11333
imp 11334 89
imp 1038 11335
imp 1058 11336
all 11337
all 11338
imp 11339 1099
imp 11340 89
imp 11341 89
imp 1053 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 1139
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 1038 11358
imp 8529 11359
all 11360
all 11361
imp 11362 89
imp 11320 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
+ 3936 1
* 51 2364
s 11373
= 11372 11374
imp 11375 89
all 11376
imp 11377 89
* 1 11374
+ 11379 2971
= 3398 11380
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 11378 11385
imp 11386 89
= 678 3754
imp 11388 89
all 11389
imp 11390 89
* 370 2738
s 11392
= 190 11393
imp 11394 89
all 11395
imp 11396 89
* 1 11393
+ 11398 17
= 2745 11399
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
imp 11397 11404
imp 11405 89
* 1196 2738
s 11407
= 7 11408
imp 11409 89
all 11410
imp 11411 89
* 1 11408
+ 11413 5
= 2745 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11412 11419
imp 11420 89
s 9373
= 190 11422
imp 11423 89
all 11424
imp 11425 89
= 1237 9373
imp 11427 89
all 11428
imp 11429 89
imp 11430 1246
imp 11431 89
imp 11432 89
imp 1236 11433
imp 11434 89
imp 11435 1393
imp 11435 89
imp 11437 1444
imp 11438 89
imp 11436 11439
imp 11440 89
imp 1038 11441
imp 11426 11442
all 11443
all 11444
imp 11445 89
imp 1213 11446
imp 11447 89
imp 11448 89
imp 1212 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 11421 11463
imp 11406 11464
imp 11391 11465
all 11466
all 11467
all 11468
* 4343 2364
s 11470
= 2414 11471
imp 11472 89
all 11473
imp 11474 89
* 1 11471
+ 11476 1254
= 3398 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 11475 11482
imp 11483 89
imp 8529 1493
all 11485
all 11486
imp 11487 89
imp 2432 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11484 11497
imp 11498 89
imp 11499 89
imp 11469 11500
imp 11501 89
imp 11502 89
imp 11387 11503
imp 11504 89
imp 11505 89
imp 11371 11506
imp 11507 89
imp 2483 8440
all 11509
all 11510
imp 11511 2502
imp 11512 89
imp 11513 89
imp 1053 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 2525
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 2538 9056
all 11528
all 11529
imp 11530 2573
imp 11531 89
imp 11532 89
imp 1053 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 2596
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 2534 11547
imp 362 11548
all 11549
= 2621 2738
imp 11551 89
all 11552
imp 11553 89
= 2633 4343
imp 11555 89
all 11556
imp 11557 89
imp 2650 7418
all 11559
* 2679 2262
s 11561
= 1540 11562
imp 11563 89
all 11564
imp 11565 89
* 1 11562
+ 11567 264
= 2738 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 11566 11573
imp 11574 89
imp 11575 1585
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
= 2718 2738
imp 11584 89
all 11585
imp 11586 89
imp 11587 2727
imp 11588 89
imp 11589 89
imp 2717 11590
imp 11591 89
* 2737 11131
s 11593
= 1540 11594
imp 11595 89
all 11596
imp 11597 89
v n42
* 1 11594
+ 11600 264
= 11599 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 11598 11606
imp 11607 89
imp 11608 2789
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11608 2813
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 11624 2838
imp 11625 89
imp 11626 89
imp 11616 11627
imp 11628 89
imp 11629 89
imp 2736 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11592 11671
imp 11592 89
* 1019 2262
s 11674
= 1540 11675
imp 11676 89
all 11677
imp 11678 89
* 1 11675
+ 11680 264
= 2738 11681
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
imp 11679 11686
imp 11687 89
imp 11688 1585
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 2945
imp 11697 89
imp 11673 11698
imp 11699 89
imp 11672 11700
imp 11701 89
= 2952 9762
imp 11703 89
all 11704
imp 11705 89
= 1533 10379
imp 11707 89
all 11708
imp 11709 89
= 59 8786
imp 11711 89
all 11712
imp 11713 89
imp 11714 2658
imp 329 11715
imp 2970 11716
all 11717
* 2642 7248
s 11719
= 1540 11720
imp 11721 89
all 11722
imp 11723 89
* 1 11720
+ 11725 264
= 8051 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11724 11731
imp 11732 89
imp 11733 1585
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11741 3132
imp 2996 11742
imp 2984 11743
imp 11718 11744
imp 11710 11745
imp 1531 11746
imp 2961 11747
imp 11706 11748
all 11749
all 11750
all 11751
all 11752
all 11753
all 11754
all 11755
imp 11756 3252
imp 11702 11757
imp 11583 11758
imp 2678 11759
imp 2666 11760
imp 11560 11761
imp 7408 11762
imp 1531 11763
imp 2641 11764
imp 11558 11765
imp 2631 11766
imp 11554 11767
imp 2620 11768
imp 11550 11769
imp 11527 11770
imp 2479 11771
imp 2475 11772
imp 10173 11773
imp 11508 11774
imp 2105 11775
imp 1833 11776
all 11777
all 11778
all 11779
all 11780
all 11781
all 11782
all 11783
all 11784
all 11785
all 11786
all 11787
* 5 11131
s 11789
+ 11790 1
= 11791 1065
imp 11792 89
all 11793
imp 11794 89
+ 1070 11789
= 148 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 11795 11801
imp 11802 89
imp 1038 11803
imp 1058 11804
all 11805
all 11806
imp 11807 1099
imp 11808 89
imp 11809 89
imp 1053 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 1139
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 1038 11826
imp 9145 11827
all 11828
all 11829
imp 11830 89
imp 2257 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
* 51 3398
s 11840
= 2314 11841
imp 11842 89
all 11843
imp 11844 89
* 1 11841
+ 11846 1307
= 2262 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11845 11852
imp 11853 89
= 678 4671
imp 11855 89
all 11856
imp 11857 89
* 370 2745
s 11859
= 190 11860
imp 11861 89
all 11862
imp 11863 89
* 1 11860
+ 11865 17
= 3754 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 11864 11871
imp 11872 89
* 1196 2745
s 11874
= 7 11875
imp 11876 89
all 11877
imp 11878 89
* 1 11875
+ 11880 5
= 3754 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11879 11886
imp 11887 89
s 9994
= 190 11889
imp 11890 89
all 11891
imp 11892 89
= 1237 9994
imp 11894 89
all 11895
imp 11896 89
imp 11897 1246
imp 11898 89
imp 11899 89
imp 1236 11900
imp 11901 89
imp 11902 1393
imp 11902 89
imp 11904 1444
imp 11905 89
imp 11903 11906
imp 11907 89
imp 1038 11908
imp 11893 11909
all 11910
all 11911
imp 11912 89
imp 1213 11913
imp 11914 89
imp 11915 89
imp 1212 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11888 11930
imp 11873 11931
imp 11858 11932
all 11933
all 11934
all 11935
* 5234 3398
s 11937
= 2414 11938
imp 11939 89
all 11940
imp 11941 89
* 1 11938
+ 11943 1254
= 2262 11944
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
imp 11942 11949
imp 11950 89
imp 9145 1493
all 11952
all 11953
imp 11954 89
imp 2432 11955
imp 11956 89
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11951 11964
imp 11965 89
imp 11966 89
imp 11936 11967
imp 11968 89
imp 11969 89
imp 11854 11970
imp 11971 89
imp 11972 89
imp 11839 11973
imp 11974 89
imp 2483 9056
all 11976
all 11977
imp 11978 2502
imp 11979 89
imp 11980 89
imp 1053 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 11989 2525
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 2538 9677
all 11995
all 11996
imp 11997 2573
imp 11998 89
imp 11999 89
imp 1053 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 2596
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 2534 12014
imp 362 12015
all 12016
= 2621 2745
imp 12018 89
all 12019
imp 12020 89
= 2633 5234
imp 12022 89
all 12023
imp 12024 89
imp 2650 8193
all 12026
* 2679 2738
s 12028
= 1540 12029
imp 12030 89
all 12031
imp 12032 89
* 1 12029
+ 12034 264
= 2745 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 12033 12040
imp 12041 89
imp 12042 1585
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
= 2718 2745
imp 12051 89
all 12052
imp 12053 89
imp 12054 2727
imp 12055 89
imp 12056 89
imp 2717 12057
imp 12058 89
* 2737 11599
s 12060
= 1540 12061
imp 12062 89
all 12063
imp 12064 89
v n43
* 1 12061
+ 12067 264
= 12066 12068
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
imp 12065 12073
imp 12074 89
imp 12075 2789
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12075 2813
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12091 2838
imp 12092 89
imp 12093 89
imp 12083 12094
imp 12095 89
imp 12096 89
imp 2736 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12059 12138
imp 12059 89
* 1019 2738
s 12141
= 1540 12142
imp 12143 89
all 12144
imp 12145 89
* 1 12142
+ 12147 264
= 2745 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 12146 12153
imp 12154 89
imp 12155 1585
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 2945
imp 12164 89
imp 12140 12165
imp 12166 89
imp 12139 12167
imp 12168 89
= 2952 10379
imp 12170 89
all 12171
imp 12172 89
= 1533 10954
imp 12174 89
all 12175
imp 12176 89
= 59 9373
imp 12178 89
all 12179
imp 12180 89
imp 12181 2658
imp 329 12182
imp 2970 12183
all 12184
* 2642 8051
s 12186
= 1540 12187
imp 12188 89
all 12189
imp 12190 89
* 1 12187
+ 12192 264
= 8786 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 12191 12198
imp 12199 89
imp 12200 1585
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 3132
imp 2996 12209
imp 2984 12210
imp 12185 12211
imp 12177 12212
imp 1531 12213
imp 2961 12214
imp 12173 12215
all 12216
all 12217
all 12218
all 12219
all 12220
all 12221
all 12222
imp 12223 3252
imp 12169 12224
imp 12050 12225
imp 2678 12226
imp 2666 12227
imp 12027 12228
imp 8183 12229
imp 1531 12230
imp 2641 12231
imp 12025 12232
imp 2631 12233
imp 12021 12234
imp 2620 12235
imp 12017 12236
imp 11994 12237
imp 2479 12238
imp 2475 12239
imp 10747 12240
imp 11975 12241
imp 2105 12242
imp 1833 12243
all 12244
all 12245
all 12246
all 12247
all 12248
all 12249
all 12250
all 12251
all 12252
all 12253
all 12254
all 12255
* 5 11599
s 12257
+ 12258 1
= 12259 1065
imp 12260 89
all 12261
imp 12262 89
+ 1070 12257
= 148 12264
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 12263 12269
imp 12270 89
imp 1038 12271
imp 1058 12272
all 12273
all 12274
imp 12275 1099
imp 12276 89
imp 12277 89
imp 1053 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 1139
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 1038 12294
imp 9766 12295
all 12296
all 12297
imp 12298 89
imp 2257 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
= 2738 2322
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
imp 2320 12312
imp 12313 89
= 678 5549
imp 12315 89
all 12316
imp 12317 89
= 4671 2341
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 2339 12323
imp 12324 89
= 4671 2356
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 2354 12330
imp 12331 89
s 10579
= 190 12333
imp 12334 89
all 12335
imp 12336 89
= 1237 10579
imp 12338 89
all 12339
imp 12340 89
imp 12341 1246
imp 12342 89
imp 12343 89
imp 1236 12344
imp 12345 89
imp 12346 1393
imp 12346 89
imp 12348 1444
imp 12349 89
imp 12347 12350
imp 12351 89
imp 1038 12352
imp 12337 12353
all 12354
all 12355
imp 12356 89
imp 1213 12357
imp 12358 89
imp 12359 89
imp 1212 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 12332 12374
imp 12325 12375
imp 12318 12376
all 12377
all 12378
all 12379
* 6107 1256
s 12381
= 2414 12382
imp 12383 89
all 12384
imp 12385 89
* 1 12382
+ 12387 1254
= 2738 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12386 12393
imp 12394 89
imp 9766 1493
all 12396
all 12397
imp 12398 89
imp 2432 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
imp 12395 12408
imp 12409 89
imp 12410 89
imp 12380 12411
imp 12412 89
imp 12413 89
imp 12314 12414
imp 12415 89
imp 12416 89
imp 12307 12417
imp 12418 89
= 297 4671
imp 12420 89
all 12421
imp 12422 89
imp 2483 9677
all 12424
all 12425
imp 12426 2502
imp 12427 89
imp 12428 89
imp 1053 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 12437 2525
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 2538 10293
all 12443
all 12444
imp 12445 2573
imp 12446 89
imp 12447 89
imp 1053 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 2596
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 2534 12462
imp 362 12463
all 12464
= 2621 3754
imp 12466 89
all 12467
imp 12468 89
= 2633 6107
imp 12470 89
all 12471
imp 12472 89
imp 2650 8889
all 12474
= 3754 2687
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 2685 12480
imp 12481 89
imp 12482 1585
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
= 2718 3754
imp 12491 89
all 12492
imp 12493 89
imp 12494 2727
imp 12495 89
imp 12496 89
imp 2717 12497
imp 12498 89
v n44
= 12500 2747
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 2744 12505
imp 12506 89
imp 12507 2789
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12507 2813
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 2838
imp 12524 89
imp 12525 89
imp 12515 12526
imp 12527 89
imp 12528 89
imp 2736 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12499 12570
imp 12499 89
= 3754 2895
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 2893 12577
imp 12578 89
imp 12579 1585
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 12587 2945
imp 12588 89
imp 12572 12589
imp 12590 89
imp 12571 12591
imp 12592 89
= 2952 10954
imp 12594 89
all 12595
imp 12596 89
= 1533 11422
imp 12598 89
all 12599
imp 12600 89
= 59 9994
imp 12602 89
all 12603
imp 12604 89
imp 12605 2658
imp 329 12606
imp 2970 12607
all 12608
= 9373 3004
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
imp 3002 12614
imp 12615 89
imp 12616 1585
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 3132
imp 2996 12625
imp 2984 12626
imp 12609 12627
imp 12601 12628
imp 1531 12629
imp 2961 12630
imp 12597 12631
all 12632
all 12633
all 12634
all 12635
all 12636
all 12637
all 12638
imp 12639 3252
imp 12593 12640
imp 12490 12641
imp 2678 12642
imp 2666 12643
imp 12475 12644
imp 8879 12645
imp 1531 12646
imp 2641 12647
imp 12473 12648
imp 2631 12649
imp 12469 12650
imp 2620 12651
imp 12465 12652
imp 12442 12653
imp 2479 12654
imp 2475 12655
imp 12423 12656
imp 12419 12657
imp 2105 12658
imp 1833 12659
all 12660
all 12661
all 12662
all 12663
all 12664
all 12665
all 12666
all 12667
all 12668
all 12669
all 12670
all 12671
all 12672
* 5 12066
s 12674
+ 12675 1
= 12676 1065
imp 12677 89
all 12678
imp 12679 89
+ 1070 12674
= 148 12681
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 12680 12686
imp 12687 89
imp 1038 12688
imp 1058 12689
all 12690
all 12691
imp 12692 1099
imp 12693 89
imp 12694 89
imp 1053 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 1139
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 1038 12711
imp 10383 12712
all 12713
all 12714
imp 12715 89
imp 2257 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
= 678 6416
imp 12725 89
all 12726
imp 12727 89
s 11131
= 190 12729
imp 12730 89
all 12731
imp 12732 89
= 1237 11131
imp 12734 89
all 12735
imp 12736 89
imp 12737 1246
imp 12738 89
imp 12739 89
imp 1236 12740
imp 12741 89
imp 12742 1393
imp 12742 89
imp 12744 1444
imp 12745 89
imp 12743 12746
imp 12747 89
imp 1038 12748
imp 12733 12749
all 12750
all 12751
imp 12752 89
imp 1213 12753
imp 12754 89
imp 12755 89
imp 1212 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 2363 12770
imp 2348 12771
imp 12728 12772
all 12773
all 12774
all 12775
* 6944 1256
s 12777
= 2414 12778
imp 12779 89
all 12780
imp 12781 89
* 1 12778
+ 12783 1254
= 1214 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12782 12789
imp 12790 89
imp 10383 1493
all 12792
all 12793
imp 12794 89
imp 2432 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12791 12804
imp 12805 89
imp 12806 89
imp 12776 12807
imp 12808 89
imp 12809 89
imp 2329 12810
imp 12811 89
imp 12812 89
imp 12724 12813
imp 12814 89
= 297 5549
imp 12816 89
all 12817
imp 12818 89
imp 2483 10293
all 12820
all 12821
imp 12822 2502
imp 12823 89
imp 12824 89
imp 1053 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
imp 12833 2525
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 2538 10868
all 12839
all 12840
imp 12841 2573
imp 12842 89
imp 12843 89
imp 1053 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12852 2596
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 2534 12858
imp 362 12859
all 12860
= 2621 4671
imp 12862 89
all 12863
imp 12864 89
= 2633 6944
imp 12866 89
all 12867
imp 12868 89
imp 2650 9494
all 12870
= 2718 4671
imp 12872 89
all 12873
imp 12874 89
imp 12875 2727
imp 12876 89
imp 12877 89
imp 2717 12878
imp 12879 89
imp 12880 2885
imp 12880 89
imp 12882 2947
imp 12883 89
imp 12881 12884
imp 12885 89
= 2952 11422
imp 12887 89
all 12888
imp 12889 89
= 1533 11889
imp 12891 89
all 12892
imp 12893 89
= 59 10579
imp 12895 89
all 12896
imp 12897 89
imp 12898 2658
imp 329 12899
imp 2970 12900
all 12901
imp 12902 3135
imp 12894 12903
imp 1531 12904
imp 2961 12905
imp 12890 12906
all 12907
all 12908
all 12909
all 12910
all 12911
all 12912
all 12913
imp 12914 3252
imp 12886 12915
imp 2702 12916
imp 2678 12917
imp 2666 12918
imp 12871 12919
imp 9488 12920
imp 1531 12921
imp 2641 12922
imp 12869 12923
imp 2631 12924
imp 12865 12925
imp 2620 12926
imp 12861 12927
imp 12838 12928
imp 2479 12929
imp 2475 12930
imp 12819 12931
imp 12815 12932
imp 2105 12933
imp 1833 12934
all 12935
all 12936
all 12937
all 12938
all 12939
all 12940
all 12941
all 12942
all 12943
all 12944
all 12945
all 12946
all 12947
all 12948
* 5 12500
s 12950
+ 12951 1
= 12952 1065
imp 12953 89
all 12954
imp 12955 89
+ 1070 12950
= 148 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 12956 12962
imp 12963 89
imp 1038 12964
imp 1058 12965
all 12966
all 12967
imp 12968 1099
imp 12969 89
imp 12970 89
imp 1053 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 1139
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 1038 12987
imp 10958 12988
all 12989
all 12990
imp 12991 89
imp 2257 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
s 11599
= 190 13001
imp 13002 89
all 13003
imp 13004 89
= 1237 11599
imp 13006 89
all 13007
imp 13008 89
imp 13009 1246
imp 13010 89
imp 13011 89
imp 1236 13012
imp 13013 89
imp 13014 1393
imp 13014 89
imp 13016 1444
imp 13017 89
imp 13015 13018
imp 13019 89
imp 1038 13020
imp 13005 13021
all 13022
all 13023
imp 13024 89
imp 1213 13025
imp 13026 89
imp 13027 89
imp 1212 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 2363 13042
imp 2348 13043
imp 2333 13044
all 13045
all 13046
all 13047
imp 10958 1493
all 13049
all 13050
imp 13051 89
imp 2432 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
imp 2431 13061
imp 13062 89
imp 13063 89
imp 13048 13064
imp 13065 89
imp 13066 89
imp 2329 13067
imp 13068 89
imp 13069 89
imp 13000 13070
imp 13071 89
= 297 6416
imp 13073 89
all 13074
imp 13075 89
imp 2483 10868
all 13077
all 13078
imp 13079 2502
imp 13080 89
imp 13081 89
imp 1053 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 2525
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 2538 11336
all 13096
all 13097
imp 13098 2573
imp 13099 89
imp 13100 89
imp 1053 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 13109 2596
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
imp 2534 13115
imp 362 13116
all 13117
= 2621 5549
imp 13119 89
all 13120
imp 13121 89
imp 2650 10111
all 13123
= 2718 5549
imp 13125 89
all 13126
imp 13127 89
imp 13128 2727
imp 13129 89
imp 13130 89
imp 2717 13131
imp 13132 89
imp 13133 2885
imp 13133 89
imp 13135 2947
imp 13136 89
imp 13134 13137
imp 13138 89
= 1533 12333
imp 13140 89
all 13141
imp 13142 89
= 59 11131
imp 13144 89
all 13145
imp 13146 89
imp 13147 2658
imp 329 13148
imp 2970 13149
all 13150
imp 13151 3135
imp 13143 13152
imp 1531 13153
imp 2961 13154
imp 2956 13155
all 13156
all 13157
all 13158
all 13159
all 13160
all 13161
all 13162
imp 13163 3252
imp 13139 13164
imp 2702 13165
imp 2678 13166
imp 2666 13167
imp 13124 13168
imp 10105 13169
imp 1531 13170
imp 2641 13171
imp 2637 13172
imp 2631 13173
imp 13122 13174
imp 2620 13175
imp 13118 13176
imp 13095 13177
imp 2479 13178
imp 2475 13179
imp 13076 13180
imp 13072 13181
imp 2105 13182
imp 1833 13183
all 13184
all 13185
all 13186
all 13187
all 13188
all 13189
all 13190
all 13191
all 13192
all 13193
all 13194
all 13195
all 13196
all 13197
all 13198
v n45
* 5 13200
s 13201
+ 13202 1
= 13203 1065
imp 13204 89
all 13205
imp 13206 89
+ 1070 13201
= 148 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13207 13213
imp 13214 89
imp 1038 13215
imp 1058 13216
all 13217
all 13218
imp 13219 1099
imp 13220 89
imp 13221 89
imp 1053 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 1139
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 1038 13238
imp 2261 13239
all 13240
all 13241
imp 13242 89
imp 2257 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 13251 2454
imp 13252 89
= 297 7248
imp 13254 89
all 13255
imp 13256 89
imp 2483 11336
all 13258
all 13259
imp 13260 2502
imp 13261 89
imp 13262 89
imp 1053 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 2525
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 2538 11804
all 13277
all 13278
imp 13279 2573
imp 13280 89
imp 13281 89
imp 1053 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 2596
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 2534 13296
imp 362 13297
all 13298
imp 13299 3265
imp 13276 13300
imp 2479 13301
imp 2475 13302
imp 13257 13303
imp 13253 13304
imp 2105 13305
imp 1833 13306
all 13307
all 13308
all 13309
all 13310
all 13311
all 13312
all 13313
all 13314
all 13315
all 13316
all 13317
all 13318
all 13319
all 13320
all 13321
all 13322
hyp
spec 3290 1059 13324
spec 13323 2415 13325
spec 13199 1214 13326
spec 12949 1256 13327
spec 12673 1307 13328
spec 12256 1254 13329
spec 11788 1258 13330
spec 11319 1018 13331
spec 10851 1220 13332
spec 10276 1054 13333
spec 9660 1186 13334
spec 9039 809 13335
spec 8423 522 13336
spec 7667 148 13337
spec 6842 133 13338
spec 6001 17 13339
spec 5128 5 13340
spec 4237 1 13341
mp 1833 13342 13324
mp 2105 13343 13324
gen 13344
gen 13345
gen 13346
gen 13347
gen 13348
gen 13349
gen 13350
gen 13351
gen 13352
gen 13353
gen 13354
gen 13355
gen 13356
gen 13357
gen 13358
gen 13359
gen 13360
gen 13361
intro 13362
intro 13363
intro 13364
= 8 1220
imp 13366 89
all 13367
imp 13368 89
imp 13369 2660
all 13370
= 1780 1054
imp 13372 89
all 13373
imp 13374 89
= 1523 2416
imp 13376 89
all 13377
imp 13378 89
= 4550 2642
imp 13380 89
all 13381
imp 13382 89
= 1770 1220
imp 13384 89
all 13385
imp 13386 89
= 8 1018
imp 13388 89
all 13389
imp 13390 89
imp 13391 3660
all 13392
imp 3884 4215
imp 3677 13394
imp 3666 13395
imp 13393 13396
imp 3646 13397
imp 3641 13398
imp 13387 13399
imp 13383 13400
= 5432 3642
imp 13402 89
all 13403
imp 13404 89
= 4541 1018
imp 13406 89
all 13407
imp 13408 89
= 8 1258
imp 13410 89
all 13411
imp 13412 89
imp 13413 4565
all 13414
imp 4798 5105
imp 4578 13416
imp 2630 13417
imp 13415 13418
imp 4555 13419
imp 4549 13420
imp 13409 13421
imp 13405 13422
all 13423
= 6305 4551
imp 13425 89
all 13426
imp 13427 89
= 5427 1258
imp 13429 89
all 13430
imp 13431 89
= 8 1254
imp 13433 89
all 13434
imp 13435 89
imp 13436 5446
all 13437
imp 5673 5977
imp 5459 13439
imp 3626 13440
imp 13438 13441
imp 5436 13442
imp 2479 13443
imp 13432 13444
imp 13428 13445
all 13446
all 13447
= 2414 2734
imp 13449 89
all 13450
imp 13451 89
= 6300 1254
imp 13453 89
all 13454
imp 13455 89
= 8 1307
imp 13457 89
all 13458
imp 13459 89
imp 13460 6319
all 13461
imp 6537 6817
imp 6332 13463
imp 4534 13464
imp 13462 13465
imp 6309 13466
imp 3508 13467
imp 13456 13468
imp 13452 13469
all 13470
all 13471
all 13472
= 2314 1253
imp 13474 89
all 13475
imp 13476 89
= 3150 1307
imp 13478 89
all 13479
imp 13480 89
= 8 1256
imp 13482 89
all 13483
imp 13484 89
imp 13485 7154
all 13486
imp 7366 7641
imp 7167 13488
imp 5420 13489
imp 13487 13490
imp 7144 13491
imp 4452 13492
imp 13481 13493
imp 13477 13494
all 13495
all 13496
all 13497
all 13498
= 3348 2773
imp 13500 89
all 13501
imp 13502 89
= 4108 1256
imp 13504 89
all 13505
imp 13506 89
= 8 1214
imp 13508 89
all 13509
imp 13510 89
imp 13511 7975
all 13512
imp 8164 8396
imp 7988 13514
imp 6293 13515
imp 13513 13516
imp 7965 13517
imp 5335 13518
imp 13507 13519
imp 13503 13520
all 13521
all 13522
all 13523
all 13524
all 13525
spec 3146 809 13324
spec 13526 522 13527
spec 13499 148 13528
spec 13473 133 13529
spec 13448 17 13530
spec 13424 5 13531
spec 13401 1 13532
= 2957 2416
imp 13534 89
all 13535
imp 13536 89
= 1523 2415
imp 13538 89
all 13539
imp 13540 89
= 4550 1059
imp 13542 89
all 13543
imp 13544 89
= 3931 5
imp 13546 89
all 13547
imp 13548 89
= 4550 5
imp 13550 89
all 13551
imp 13552 89
imp 13549 13553
imp 13545 13554
= 5432 17
imp 13556 89
all 13557
imp 13558 89
= 5432 5
imp 13560 89
all 13561
imp 13562 89
imp 129 13563
imp 13559 13564
all 13565
spec 146 1532 13324
spec 13566 1214 13567
spec 13555 1215 13568
= 3629 6
imp 13570 89
all 13571
imp 13572 89
imp 13573 13553
spec 460 1532 13324
spec 13574 1214 13575
mp 2637 13576 13324
mp 13541 13569 13577
spec 123 1214 13324
mp 13537 13578 13579
mp 13379 13533 13580
= 4550 1522
imp 13582 89
all 13583
imp 13584 89
= 5432 6
imp 13586 89
all 13587
imp 13588 89
= 1770 5
imp 13590 89
all 13591
imp 13592 89
imp 13589 13593
spec 460 1054 13324
spec 13594 1186 13595
= 1054 1532
imp 13597 89
= 1220 1
imp 13599 89
imp 13600 13563
imp 13593 13601
spec 231 1054 13324
spec 13602 1532 13603
mp 2641 13604 13324
refl 1054
law 13606
subst 2614 1054 1532 13324 13607
mp 3148 13324 13608
intro 13609
mp 13598 13605 13610
mp 13585 13596 13611
mp 13375 13581 13612
mp 1531 13613 13324
mp 2646 13614 13324
= 1842 1522
imp 13616 89
all 13617
imp 13618 89
= 1780 1221
imp 13620 89
all 13621
imp 13622 89
imp 3654 322
imp 329 13624
imp 3650 13625
all 13626
imp 13391 13625
all 13628
imp 13627 13629
imp 13623 13630
= 1770 17
imp 13632 89
all 13633
imp 13634 89
imp 4563 322
imp 329 13636
imp 910 13637
all 13638
imp 13413 13637
all 13640
imp 13639 13641
imp 13635 13642
all 13643
imp 5444 322
imp 329 13645
imp 910 13646
all 13647
imp 917 13646
all 13649
imp 13648 13650
imp 138 13651
all 13652
all 13653
spec 924 2415 13324
spec 13654 1186 13655
spec 13644 1532 13656
spec 13631 809 13657
spec 123 1186 13324
mp 13619 13658 13659
mp 2662 13660 13324
mp 13371 13615 13661
mp 2666 13662 13324
mp 2678 13663 13324
mp 2910 13664 13324
intro 13665
mp 2944 13324 13324
intro 13667
intro 13668
mp 2946 13324 13669
intro 13670
dne 13671
mp 2944 13666 13672
intro 13673
mp 2910 13324 13324
intro 13675
intro 13676
mp 2946 13324 13677
intro 13678
dne 13679
mp 2910 13674 13680
intro 13681
mp 2948 13324 13324
intro 13683
intro 13684
mp 2950 13324 13685
intro 13686
dne 13687
mp 2887 13688 13324
mp 2947 13682 13689
mp 3251 13324 13690
intro 13691
mp 2886 13324 13324
intro 13693
intro 13694
mp 2950 13324 13695
intro 13696
dne 13697
mp 2732 13698 13324
imp 6736 432
imp 7618 6753
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 6759 7589
imp 3489 13706
imp 13707 89
imp 13705 13708
imp 13709 89
imp 13710 89
imp 13700 13711
imp 13712 89
imp 13713 89
imp 7604 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 125
imp 7603 13720
all 13721
all 13722
= 1256 0
imp 13724 407
= 64 1214
imp 13726 89
imp 8334 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13724 89
imp 13733 8344
imp 4433 13734
imp 13735 89
imp 13732 13736
imp 13737 89
imp 13738 89
imp 13725 13739
imp 13740 89
imp 13741 89
imp 8320 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 7561 432
imp 8373 7578
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 7584 8344
imp 4433 13754
imp 13755 89
imp 13753 13756
imp 13757 89
imp 13758 89
imp 13748 13759
imp 13760 89
imp 13761 89
imp 8359 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 125
imp 13747 13768
all 13769
all 13770
= 1214 0
imp 13772 407
= 64 2415
imp 13774 89
imp 3057 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13772 89
imp 13781 3075
imp 3068 13782
imp 13783 89
imp 13780 13784
imp 13785 89
imp 13786 89
imp 13773 13787
imp 13788 89
imp 13789 89
imp 3025 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 13724 432
imp 3106 13727
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 13733 3075
imp 3068 13802
imp 13803 89
imp 13801 13804
imp 13805 89
imp 13806 89
imp 13796 13807
imp 13808 89
imp 13809 89
imp 3090 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 125
imp 13795 13816
all 13817
all 13818
= 2415 0
imp 13820 407
= 64 1059
imp 13822 89
imp 4023 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13820 89
imp 13829 4038
imp 4032 13830
imp 13831 89
imp 13828 13832
imp 13833 89
imp 13834 89
imp 13821 13835
imp 13836 89
imp 13837 89
imp 3993 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 13772 432
imp 4067 13775
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 13781 4038
imp 4032 13850
imp 13851 89
imp 13849 13852
imp 13853 89
imp 13854 89
imp 13844 13855
imp 13856 89
imp 13857 89
imp 4053 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 13863 125
imp 13843 13864
all 13865
all 13866
= 1059 0
imp 13868 407
= 64 1276
imp 13870 89
imp 4914 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
imp 13868 89
imp 13877 4929
imp 4923 13878
imp 13879 89
imp 13876 13880
imp 13881 89
imp 13882 89
imp 13869 13883
imp 13884 89
imp 13885 89
imp 4903 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13820 432
imp 4958 13823
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13829 4929
imp 4923 13898
imp 13899 89
imp 13897 13900
imp 13901 89
imp 13902 89
imp 13892 13903
imp 13904 89
imp 13905 89
imp 4944 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13911 125
imp 13891 13912
all 13913
all 13914
= 1276 0
imp 13916 407
= 64 1283
imp 13918 89
imp 5786 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13916 89
imp 13925 5801
imp 5795 13926
imp 13927 89
imp 13924 13928
imp 13929 89
imp 13930 89
imp 13917 13931
imp 13932 89
imp 13933 89
imp 5775 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13868 432
imp 5830 13871
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13877 5801
imp 5795 13946
imp 13947 89
imp 13945 13948
imp 13949 89
imp 13950 89
imp 13940 13951
imp 13952 89
imp 13953 89
imp 5816 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 125
imp 13939 13960
all 13961
all 13962
= 1283 0
imp 13964 407
= 64 2733
imp 13966 89
imp 6646 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13964 89
imp 13973 6661
imp 6655 13974
imp 13975 89
imp 13972 13976
imp 13977 89
imp 13978 89
imp 13965 13979
imp 13980 89
imp 13981 89
imp 6635 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13916 432
imp 6690 13919
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
imp 13925 6661
imp 6655 13994
imp 13995 89
imp 13993 13996
imp 13997 89
imp 13998 89
imp 13988 13999
imp 14000 89
imp 14001 89
imp 6676 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 125
imp 13987 14008
all 14009
all 14010
= 2733 0
imp 14012 407
= 64 1252
imp 14014 89
imp 7471 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14012 89
imp 14021 7486
imp 7480 14022
imp 14023 89
imp 14020 14024
imp 14025 89
imp 14026 89
imp 14013 14027
imp 14028 89
imp 14029 89
imp 7460 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 13964 432
imp 7515 13967
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 13973 7486
imp 7480 14042
imp 14043 89
imp 14041 14044
imp 14045 89
imp 14046 89
imp 14036 14047
imp 14048 89
imp 14049 89
imp 7501 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 125
imp 14035 14056
all 14057
all 14058
= 1252 0
imp 14060 407
= 64 2772
imp 14062 89
imp 8231 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 14060 89
imp 14069 8246
imp 8240 14070
imp 14071 89
imp 14068 14072
imp 14073 89
imp 14074 89
imp 14061 14075
imp 14076 89
imp 14077 89
imp 8220 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 14012 432
imp 8275 14015
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14021 8246
imp 8240 14090
imp 14091 89
imp 14089 14092
imp 14093 89
imp 14094 89
imp 14084 14095
imp 14096 89
imp 14097 89
imp 8261 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 14103 125
imp 14083 14104
all 14105
all 14106
imp 8231 13727
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
imp 13733 8246
imp 8240 14113
imp 14114 89
imp 14112 14115
imp 14116 89
imp 14117 89
imp 13725 14118
imp 14119 89
imp 14120 89
imp 8220 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 8275 7578
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 7584 8246
imp 8240 14132
imp 14133 89
imp 14131 14134
imp 14135 89
imp 14136 89
imp 13748 14137
imp 14138 89
imp 14139 89
imp 8261 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 125
imp 14126 14146
all 14147
all 14148
imp 5339 10868
all 14150
all 14151
= 1626 5344
imp 14153 89
all 14154
imp 14155 89
+ 5349 809
= 17 14157
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 14156 14162
imp 14163 89
imp 14164 89
imp 14152 14165
imp 14166 89
imp 14167 89
imp 1053 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
imp 4456 10868
all 14177
all 14178
= 1661 2799
imp 14180 89
all 14181
imp 14182 89
+ 2804 522
= 17 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14183 14189
imp 14190 89
imp 14191 89
imp 14179 14192
imp 14193 89
imp 14194 89
imp 1053 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 3512 1705
all 14204
all 14205
= 657 3517
imp 14207 89
all 14208
imp 14209 89
+ 3522 148
= 17 14211
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
imp 14210 14216
imp 14217 89
imp 14218 89
imp 14206 14219
imp 14220 89
imp 14221 89
imp 1053 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 2483 1705
all 14231
all 14232
imp 14233 2502
imp 14234 89
imp 14235 89
imp 1053 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
= 2957 148
imp 14245 89
all 14246
imp 14247 89
* 2415 17
= 149 14249
imp 14250 89
all 14251
imp 14252 89
= 4108 133
imp 14254 89
all 14255
imp 14256 89
= 134 3582
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 14257 14262
imp 14263 89
imp 14264 89
imp 14253 14265
imp 14266 89
imp 14267 89
imp 14248 14268
imp 14269 89
imp 14244 14270
imp 14230 14271
imp 14203 14272
imp 14176 14273
all 14274
all 14275
all 14276
all 14277
imp 14278 89
imp 3508 14279
imp 14280 89
imp 14281 89
imp 4452 14282
imp 14283 89
imp 1605 10868
all 14285
all 14286
imp 14287 1642
imp 14288 89
imp 14289 89
imp 1053 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 1657 10868
all 14299
all 14300
imp 14301 1674
imp 14302 89
imp 14303 89
imp 1053 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14312 1800
imp 14298 14313
all 14314
all 14315
all 14316
all 14317
imp 14318 89
imp 1601 14319
imp 14320 89
imp 14321 89
imp 1597 14322
imp 14323 89
= 1276 1324
= 1059 1325
= 2415 1326
= 1214 1327
= 1256 1328
= 1307 1329
imp 14330 89
imp 14329 14331
imp 14332 89
imp 14333 89
imp 14328 14334
imp 14335 89
imp 14336 89
imp 14327 14337
imp 14338 89
imp 14339 89
imp 14326 14340
imp 14341 89
imp 14342 89
imp 14325 14343
imp 14344 89
imp 8927 2014
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 2020 8942
imp 8936 14351
imp 14352 89
imp 14350 14353
imp 14354 89
imp 14355 89
imp 2216 14356
imp 14357 89
imp 14358 89
imp 8916 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14060 432
imp 8971 14063
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
imp 14069 8942
imp 8936 14371
imp 14372 89
imp 14370 14373
imp 14374 89
imp 14375 89
imp 14365 14376
imp 14377 89
imp 14378 89
imp 8957 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 14384 125
imp 14364 14385
all 14386
all 14387
refl 1276
law 14389
subst 9228 1276 1324 13324 14390
* 1214 1054
= 14392 0
imp 14393 407
* 2415 1220
= 64 14395
imp 14396 89
imp 8927 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 14393 89
imp 14403 8942
imp 8936 14404
imp 14405 89
imp 14402 14406
imp 14407 89
imp 14408 89
imp 14394 14409
imp 14410 89
imp 14411 89
imp 8916 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 8971 2014
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
imp 14422 14353
imp 14423 89
imp 14424 89
imp 2012 14425
imp 14426 89
imp 14427 89
imp 8957 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 125
imp 14417 14434
all 14435
all 14436
refl 1059
law 14438
subst 8612 1059 1325 13324 14439
imp 3091 407
imp 8231 3108
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 8283
imp 14447 89
imp 14448 89
imp 14441 14449
imp 14450 89
imp 14451 89
imp 8220 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 8275 3059
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
imp 14462 8249
imp 14463 89
imp 14464 89
imp 4178 14465
imp 14466 89
imp 14467 89
imp 8261 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 125
imp 14457 14474
all 14475
all 14476
= 1 2539
imp 307 14478
imp 2975 14479
all 14480
imp 14481 89
imp 5795 14482
imp 14483 89
= 1 2971
imp 307 14485
imp 3948 14486
all 14487
imp 14488 89
imp 6655 14489
imp 14490 89
imp 8927 13775
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
imp 13781 8942
imp 8936 14497
imp 14498 89
imp 14496 14499
imp 14500 89
imp 14501 89
imp 13773 14502
imp 14503 89
imp 14504 89
imp 8916 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 8971 13727
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 13733 8942
imp 8936 14516
imp 14517 89
imp 14515 14518
imp 14519 89
imp 14520 89
imp 13796 14521
imp 14522 89
imp 14523 89
imp 8957 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 14529 125
imp 14510 14530
all 14531
all 14532
imp 8956 14434
all 14534
all 14535
* 1256 133
= 14537 0
imp 14538 432
* 1214 148
= 64 14540
imp 14541 89
imp 8971 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14538 89
imp 14548 8942
imp 8936 14549
imp 14550 89
imp 14547 14551
imp 14552 89
imp 14553 89
imp 14539 14554
imp 14555 89
imp 14556 89
imp 8957 14557
imp 14558 89
imp 14559 89
all 14560
imp 14561 89
imp 14562 125
imp 14417 14563
all 14564
all 14565
imp 14536 14566
imp 14533 14567
imp 362 14568
imp 4452 14569
imp 1597 14570
imp 5335 14571
imp 14491 14572
imp 2105 14573
= 1 2364
imp 307 14575
imp 4858 14576
all 14577
imp 14578 89
imp 7480 14579
imp 14580 89
imp 9547 13823
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 13829 9562
imp 9556 14587
imp 14588 89
imp 14586 14589
imp 14590 89
imp 14591 89
imp 13821 14592
imp 14593 89
imp 14594 89
imp 9536 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 9591 1963
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
imp 1969 9562
imp 9556 14606
imp 14607 89
imp 14605 14608
imp 14609 89
imp 14610 89
imp 1927 14611
imp 14612 89
imp 14613 89
imp 9577 14614
imp 14615 89
imp 14616 89
all 14617
imp 14618 89
imp 14619 125
imp 14600 14620
all 14621
all 14622
imp 9547 4147
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
imp 4157 9562
imp 9556 14629
imp 14630 89
imp 14628 14631
imp 14632 89
imp 14633 89
imp 4115 14634
imp 14635 89
imp 14636 89
imp 9536 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 9591 2014
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 2020 9562
imp 9556 14648
imp 14649 89
imp 14647 14650
imp 14651 89
imp 14652 89
imp 2012 14653
imp 14654 89
imp 14655 89
imp 9577 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
imp 14661 125
imp 14642 14662
all 14663
all 14664
= 14395 0
imp 14666 407
* 1059 1018
= 64 14668
imp 14669 89
imp 9547 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14666 89
imp 14676 9562
imp 9556 14677
imp 14678 89
imp 14675 14679
imp 14680 89
imp 14681 89
imp 14667 14682
imp 14683 89
imp 14684 89
imp 9536 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
imp 9591 2069
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
imp 2075 9562
imp 9556 14696
imp 14697 89
imp 14695 14698
imp 14699 89
imp 14700 89
imp 2066 14701
imp 14702 89
imp 14703 89
imp 9577 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 14709 125
imp 14690 14710
all 14711
all 14712
imp 14665 14713
imp 14623 14714
imp 362 14715
imp 437 14716
imp 1531 14717
imp 6208 14718
imp 14581 14719
imp 2105 14720
all 14721
= 1 3398
imp 307 14723
imp 5730 14724
all 14725
imp 14726 89
imp 8240 14727
imp 14728 89
imp 10164 13871
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 13877 10179
imp 10173 14735
imp 14736 89
imp 14734 14737
imp 14738 89
imp 14739 89
imp 13869 14740
imp 14741 89
imp 14742 89
imp 10153 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 10208 1963
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 1969 10179
imp 10173 14754
imp 14755 89
imp 14753 14756
imp 14757 89
imp 14758 89
imp 1927 14759
imp 14760 89
imp 14761 89
imp 10194 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 125
imp 14748 14768
all 14769
all 14770
imp 10164 1991
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 1997 10179
imp 10173 14777
imp 14778 89
imp 14776 14779
imp 14780 89
imp 14781 89
imp 1989 14782
imp 14783 89
imp 14784 89
imp 10153 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 10208 2014
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
imp 2020 10179
imp 10173 14796
imp 14797 89
imp 14795 14798
imp 14799 89
imp 14800 89
imp 2012 14801
imp 14802 89
imp 14803 89
imp 10194 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14809 125
imp 14790 14810
all 14811
all 14812
* 1059 522
= 14814 0
imp 14815 407
* 1276 809
= 64 14817
imp 14818 89
imp 10164 14819
imp 14820 89
imp 14821 89
all 14822
imp 14823 89
imp 14815 89
imp 14825 10179
imp 10173 14826
imp 14827 89
imp 14824 14828
imp 14829 89
imp 14830 89
imp 14816 14831
imp 14832 89
imp 14833 89
imp 10153 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 10208 2069
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 2075 10179
imp 10173 14845
imp 14846 89
imp 14844 14847
imp 14848 89
imp 14849 89
imp 2066 14850
imp 14851 89
imp 14852 89
imp 10194 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 125
imp 14839 14859
all 14860
all 14861
imp 14813 14862
imp 14771 14863
imp 362 14864
imp 437 14865
imp 413 14866
imp 7045 14867
imp 14729 14868
imp 2105 14869
all 14870
all 14871
= 1 2262
imp 307 14873
imp 6591 14874
all 14875
imp 14876 89
imp 8936 14877
imp 14878 89
imp 10738 1894
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 1904 10753
imp 10747 14885
imp 14886 89
imp 14884 14887
imp 14888 89
imp 14889 89
imp 1849 14890
imp 14891 89
imp 14892 89
imp 10727 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 10782 1963
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 1969 10753
imp 10747 14904
imp 14905 89
imp 14903 14906
imp 14907 89
imp 14908 89
imp 1927 14909
imp 14910 89
imp 14911 89
imp 10768 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 125
imp 14898 14918
all 14919
all 14920
imp 10738 1991
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 1997 10753
imp 10747 14927
imp 14928 89
imp 14926 14929
imp 14930 89
imp 14931 89
imp 1989 14932
imp 14933 89
imp 14934 89
imp 10727 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 10782 2014
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 2020 10753
imp 10747 14946
imp 14947 89
imp 14945 14948
imp 14949 89
imp 14950 89
imp 2012 14951
imp 14952 89
imp 14953 89
imp 10768 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 14959 125
imp 14940 14960
all 14961
all 14962
imp 10738 2044
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 2050 10753
imp 10747 14969
imp 14970 89
imp 14968 14971
imp 14972 89
imp 14973 89
imp 2041 14974
imp 14975 89
imp 14976 89
imp 10727 14977
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 10782 2069
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 2075 10753
imp 10747 14988
imp 14989 89
imp 14987 14990
imp 14991 89
imp 14992 89
imp 2066 14993
imp 14994 89
imp 14995 89
imp 10768 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 15001 125
imp 14982 15002
all 15003
all 15004
imp 14963 15005
imp 14921 15006
imp 362 15007
imp 437 15008
imp 413 15009
imp 737 15010
imp 14879 15011
imp 2105 15012
all 15013
all 15014
all 15015
spec 2110 1606 13324
spec 15016 1258 15017
spec 14872 148 15018
spec 14722 1018 15019
spec 14574 522 15020
mp 2105 15021 13324
mp 14484 15022 13324
mp 4452 15023 13324
mp 1601 15024 13324
mp 3508 15025 13324
mp 1597 15026 13324
mp 14149 15027 13324
imp 8927 4147
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 4157 8942
imp 8936 15034
imp 15035 89
imp 15033 15036
imp 15037 89
imp 15038 89
imp 4115 15039
imp 15040 89
imp 15041 89
imp 8916 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
imp 15047 14434
all 15048
all 15049
imp 8971 4147
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 15036
imp 15056 89
imp 15057 89
imp 5068 15058
imp 15059 89
imp 15060 89
imp 8957 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15066 125
imp 14364 15067
all 15068
all 15069
imp 15050 15070
imp 9547 1963
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 14608
imp 15077 89
imp 15078 89
imp 2118 15079
imp 15080 89
imp 15081 89
imp 9536 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 14662
all 15088
all 15089
imp 9547 2014
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15095 14650
imp 15096 89
imp 15097 89
imp 2216 15098
imp 15099 89
imp 15100 89
imp 9536 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 15106 14620
all 15107
all 15108
imp 15090 15109
all 15110
spec 2255 1606 13324
spec 15111 522 15112
spec 15071 148 15113
mp 8298 15114 13324
mp 14477 15028 15115
subst 14437 1325 1059 14440 15116
subst 14388 1324 1276 14391 15117
intro 15118
mp 14330 13324 13324
intro 15120
intro 15121
mp 14332 13324 15122
intro 15123
dne 15124
mp 14330 15119 15125
intro 15126
mp 14329 13324 13324
intro 15128
intro 15129
mp 14332 13324 15130
intro 15131
dne 15132
mp 14329 15127 15133
intro 15134
mp 14333 13324 13324
intro 15136
intro 15137
mp 14335 13324 15138
intro 15139
dne 15140
mp 14333 15135 15141
intro 15142
mp 14328 13324 13324
intro 15144
intro 15145
mp 14335 13324 15146
intro 15147
dne 15148
mp 14328 15143 15149
intro 15150
mp 14336 13324 13324
intro 15152
intro 15153
mp 14338 13324 15154
intro 15155
dne 15156
mp 14336 15151 15157
intro 15158
mp 14327 13324 13324
intro 15160
intro 15161
mp 14338 13324 15162
intro 15163
dne 15164
mp 14327 15159 15165
intro 15166
mp 14339 13324 13324
intro 15168
intro 15169
mp 14341 13324 15170
intro 15171
dne 15172
mp 14339 15167 15173
intro 15174
mp 14326 13324 13324
intro 15176
intro 15177
mp 14341 13324 15178
intro 15179
dne 15180
mp 14326 15175 15181
intro 15182
mp 14342 13324 13324
intro 15184
intro 15185
mp 14344 13324 15186
intro 15187
dne 15188
mp 14342 15183 15189
intro 15190
mp 14325 13324 13324
intro 15192
intro 15193
mp 14344 13324 15194
intro 15195
dne 15196
mp 14325 15191 15197
intro 15198
= 2833 1341
imp 15200 89
imp 14325 15201
imp 15202 89
= 2830 1338
imp 15204 89
imp 14326 15205
imp 15206 89
= 2827 1335
imp 15208 89
imp 14327 15209
imp 15210 89
= 2824 1332
imp 15212 89
imp 14328 15213
imp 15214 89
mp 14330 15128 13324
intro 15216
intro 15217
mp 14330 15218 15125
intro 15219
mp 14329 15220 15133
intro 15221
+ 1214 1256
* 15223 15223
+ 15224 1214
+ 1054 5
+ 15226 1
* 15227 15227
+ 15228 15226
= 15225 15229
= 1214 15226
= 1256 1
imp 15232 89
imp 15231 15233
imp 15234 89
imp 15230 15235
+ 2415 1214
* 15237 15237
+ 15238 2415
= 15239 278
= 2415 5
= 1214 1
imp 15242 89
imp 15241 15243
imp 15244 89
imp 15240 15245
all 15246
+ 1059 17
* 15248 15248
+ 15249 1059
= 15250 278
= 1059 5
imp 15252 288
imp 15253 89
imp 15251 15254
all 15255
all 15256
spec 294 1256 13324
spec 15257 1307 15258
spec 15247 1328 15259
spec 15236 1329 15260
mp 15212 15261 13324
mp 14333 15222 15262
mp 14333 15144 15263
intro 15264
intro 15265
mp 15212 13324 13324
intro 15267
intro 15268
mp 15214 13324 15269
intro 15270
dne 15271
mp 15212 15266 15272
intro 15273
mp 15214 13324 15146
intro 15275
dne 15276
mp 14328 15274 15277
intro 15278
+ 2415 15225
* 15280 15280
+ 15281 2415
+ 1220 148
+ 15283 1
* 15284 15284
+ 15285 15283
= 15282 15286
= 2415 15283
= 15225 1
imp 15289 89
imp 15288 15290
imp 15291 89
imp 15287 15292
+ 1059 15239
* 15294 15294
+ 15295 1059
= 15296 278
= 15239 1
imp 15298 89
imp 15252 15299
imp 15300 89
imp 15297 15301
all 15302
+ 1276 17
* 15304 15304
+ 15305 1276
= 15306 278
= 1276 5
imp 15308 288
imp 15309 89
imp 15307 15310
all 15311
all 15312
spec 294 1214 13324
spec 15313 2824 15314
spec 15303 1327 15315
spec 15293 1332 15316
mp 15208 15317 13324
mp 15215 15279 15318
mp 14336 15160 15319
intro 15320
intro 15321
mp 15208 13324 13324
intro 15323
intro 15324
mp 15210 13324 15325
intro 15326
dne 15327
mp 15208 15322 15328
intro 15329
mp 15210 13324 15162
intro 15331
dne 15332
mp 14327 15330 15333
intro 15334
+ 1059 15282
* 15336 15336
+ 15337 1059
+ 1018 133
+ 15339 1
* 15340 15340
+ 15341 15339
= 15338 15342
= 1059 15339
= 15282 1
imp 15345 89
imp 15344 15346
imp 15347 89
imp 15343 15348
+ 1276 15296
* 15350 15350
+ 15351 1276
= 15352 278
= 15296 1
imp 15354 89
imp 15308 15355
imp 15356 89
imp 15353 15357
all 15358
+ 1283 17
* 15360 15360
+ 15361 1283
= 15362 278
= 1283 5
imp 15364 288
imp 15365 89
imp 15363 15366
all 15367
all 15368
spec 294 2415 13324
spec 15369 2827 15370
spec 15359 1326 15371
spec 15349 1335 15372
mp 15204 15373 13324
mp 15211 15335 15374
mp 14339 15176 15375
intro 15376
intro 15377
mp 15204 13324 13324
intro 15379
intro 15380
mp 15206 13324 15381
intro 15382
dne 15383
mp 15204 15378 15384
intro 15385
mp 15206 13324 15178
intro 15387
dne 15388
mp 14326 15386 15389
intro 15390
+ 1276 15338
* 15392 15392
+ 15393 1276
* 1258 809
+ 15395 1
* 15396 15396
+ 15397 15395
= 15394 15398
= 1276 15395
= 15338 1
imp 15401 89
imp 15400 15402
imp 15403 89
imp 15399 15404
+ 1283 15352
* 15406 15406
+ 15407 1283
= 15408 278
= 15352 1
imp 15410 89
imp 15364 15411
imp 15412 89
imp 15409 15413
all 15414
+ 2733 17
* 15416 15416
+ 15417 2733
= 15418 278
= 2733 5
imp 15420 288
imp 15421 89
imp 15419 15422
all 15423
all 15424
spec 294 1059 13324
spec 15425 2830 15426
spec 15415 1325 15427
spec 15405 1338 15428
mp 15200 15429 13324
mp 15207 15391 15430
mp 14342 15192 15431
intro 15432
intro 15433
mp 15200 13324 13324
intro 15435
intro 15436
mp 15202 13324 15437
intro 15438
dne 15439
mp 15200 15434 15440
intro 15441
mp 15202 13324 15194
intro 15443
dne 15444
mp 14325 15442 15445
intro 15446
+ 1283 15394
* 15448 15448
+ 15449 1283
* 1254 522
+ 15451 1
* 15452 15452
+ 15453 15451
= 15450 15454
= 1283 15451
= 15394 1
imp 15457 89
imp 15456 15458
imp 15459 89
imp 15455 15460
+ 2733 15408
* 15462 15462
+ 15463 2733
= 15464 278
= 15408 1
imp 15466 89
imp 15420 15467
imp 15468 89
imp 15465 15469
all 15470
+ 1252 17
* 15472 15472
+ 15473 1252
= 15474 278
= 1252 5
imp 15476 288
imp 15477 89
imp 15475 15478
all 15479
all 15480
spec 294 1276 13324
spec 15481 2833 15482
spec 15471 1324 15483
spec 15461 1341 15484
mp 2837 15485 13324
mp 15203 15447 15486
mp 14345 15199 15487
intro 15488
mp 14318 13324 13324
intro 15490
intro 15491
mp 14320 13324 15492
intro 15493
dne 15494
mp 14318 15489 15495
intro 15496
mp 1601 13324 13324
intro 15498
intro 15499
mp 14320 13324 15500
intro 15501
dne 15502
mp 1601 15497 15503
intro 15504
mp 14321 13324 13324
intro 15506
intro 15507
mp 14323 13324 15508
intro 15509
dne 15510
mp 14321 15505 15511
intro 15512
mp 1597 13324 13324
intro 15514
intro 15515
mp 14323 13324 15516
intro 15517
dne 15518
mp 1597 15513 15519
intro 15520
= 2314 6107
imp 15522 89
all 15523
imp 15524 89
= 3348 6944
imp 15526 89
all 15527
imp 15528 89
= 3711 5344
imp 15530 89
all 15531
imp 15532 89
+ 5349 3709
= 17 15534
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
imp 15533 15539
imp 15540 89
imp 15541 89
imp 3763 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
= 190 1307
imp 15551 89
all 15552
imp 15553 89
imp 15554 11336
all 15555
all 15556
= 1626 4610
imp 15558 89
all 15559
imp 15560 89
+ 4615 809
= 17 15562
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15561 15567
imp 15568 89
imp 15569 89
imp 15557 15570
imp 15571 89
imp 15572 89
imp 1053 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 1605 11336
all 15582
all 15583
= 1661 1628
imp 15585 89
all 15586
imp 15587 89
+ 1633 522
= 17 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15588 15594
imp 15595 89
imp 15596 89
imp 15584 15597
imp 15598 89
imp 15599 89
imp 1053 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 1657 1705
all 15609
all 15610
= 657 1571
imp 15612 89
all 15613
imp 15614 89
+ 1576 148
= 17 15616
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 15615 15621
imp 15622 89
imp 15623 89
imp 15611 15624
imp 15625 89
imp 15626 89
imp 1053 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
= 4541 148
imp 15636 89
all 15637
imp 15638 89
* 1258 17
= 149 15640
imp 15641 89
all 15642
imp 15643 89
= 1770 133
imp 15645 89
all 15646
imp 15647 89
* 1018 5
= 134 15649
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 15648 15654
imp 15655 89
imp 15656 89
imp 15644 15657
imp 15658 89
imp 15659 89
imp 15639 15660
imp 15661 89
imp 1769 15662
imp 15635 15663
imp 15608 15664
imp 15581 15665
all 15666
all 15667
all 15668
all 15669
imp 15670 89
imp 1597 15671
imp 15672 89
imp 15673 89
imp 1531 15674
imp 15675 89
imp 15550 15676
imp 15529 15677
imp 6208 15678
imp 8871 15679
= 10329 6944
imp 15681 89
all 15682
imp 15683 89
= 4608 6217
imp 15685 89
all 15686
imp 15687 89
+ 6222 4606
= 17 15689
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
imp 15688 15694
imp 15695 89
imp 15696 89
imp 4680 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
= 190 1256
imp 15706 89
all 15707
imp 15708 89
imp 15709 11804
all 15710
all 15711
= 1626 5488
imp 15713 89
all 15714
imp 15715 89
+ 5493 809
= 17 15717
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 15716 15722
imp 15723 89
imp 15724 89
imp 15712 15725
imp 15726 89
imp 15727 89
imp 1053 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 15554 11804
all 15737
all 15738
= 1661 4610
imp 15740 89
all 15741
imp 15742 89
+ 4615 522
= 17 15744
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
imp 15743 15749
imp 15750 89
imp 15751 89
imp 15739 15752
imp 15753 89
imp 15754 89
imp 1053 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
= 5427 148
imp 15764 89
all 15765
imp 15766 89
* 1254 17
= 149 15768
imp 15769 89
all 15770
imp 15771 89
= 4541 133
imp 15773 89
all 15774
imp 15775 89
* 1258 5
= 134 15777
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 15776 15782
imp 15783 89
imp 15784 89
imp 15772 15785
imp 15786 89
imp 15787 89
imp 15767 15788
imp 15789 89
imp 1769 15790
imp 1735 15791
imp 15763 15792
imp 15736 15793
all 15794
all 15795
all 15796
all 15797
imp 15798 89
imp 1531 15799
imp 15800 89
imp 15801 89
imp 3641 15802
imp 15803 89
imp 15705 15804
imp 10101 15805
imp 7045 15806
imp 15684 15807
all 15808
= 10904 7769
imp 15810 89
all 15811
imp 15812 89
= 3926 8525
imp 15814 89
all 15815
imp 15816 89
= 5486 7054
imp 15818 89
all 15819
imp 15820 89
+ 7059 5484
= 17 15822
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
imp 15821 15827
imp 15828 89
imp 15829 89
imp 5558 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
imp 2483 12272
all 15839
all 15840
= 1626 2488
imp 15842 89
all 15843
imp 15844 89
+ 2493 809
= 17 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 15845 15851
imp 15852 89
imp 15853 89
imp 15841 15854
imp 15855 89
imp 15856 89
imp 1053 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 1657 12272
all 15866
all 15867
imp 15868 1674
imp 15869 89
imp 15870 89
imp 1053 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
= 6300 148
imp 15880 89
all 15881
imp 15882 89
* 1307 17
= 149 15884
imp 15885 89
all 15886
imp 15887 89
= 5427 133
imp 15889 89
all 15890
imp 15891 89
* 1254 5
= 134 15893
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
imp 15892 15898
imp 15899 89
imp 15900 89
imp 15888 15901
imp 15902 89
imp 15903 89
imp 15883 15904
imp 15905 89
imp 1769 15906
imp 1735 15907
imp 15879 15908
imp 15865 15909
all 15910
all 15911
all 15912
all 15913
imp 15914 89
imp 3641 15915
imp 15916 89
imp 15917 89
imp 4549 15918
imp 15919 89
imp 15838 15920
imp 15817 15921
imp 7866 15922
imp 15813 15923
all 15924
all 15925
= 11372 8525
imp 15927 89
all 15928
imp 15929 89
= 4837 9141
imp 15931 89
all 15932
imp 15933 89
= 6356 7875
imp 15935 89
all 15936
imp 15937 89
+ 7880 6354
= 17 15939
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 15938 15944
imp 15945 89
imp 15946 89
imp 6425 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 1605 12689
all 15956
all 15957
imp 15958 1642
imp 15959 89
imp 15960 89
imp 1053 15961
imp 15962 89
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
imp 1657 12689
all 15970
all 15971
imp 15972 1674
imp 15973 89
imp 15974 89
imp 1053 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
= 3150 148
imp 15984 89
all 15985
imp 15986 89
* 1256 17
= 149 15988
imp 15989 89
all 15990
imp 15991 89
= 6300 133
imp 15993 89
all 15994
imp 15995 89
= 134 2514
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
imp 15996 16001
imp 16002 89
imp 16003 89
imp 15992 16004
imp 16005 89
imp 16006 89
imp 15987 16007
imp 16008 89
imp 1769 16009
imp 1735 16010
imp 15983 16011
imp 15969 16012
all 16013
all 16014
all 16015
all 16016
imp 16017 89
imp 4549 16018
imp 16019 89
imp 16020 89
imp 2479 16021
imp 16022 89
imp 15955 16023
imp 15934 16024
imp 8622 16025
imp 15930 16026
all 16027
all 16028
all 16029
+ 2365 1
= 16031 9141
imp 16032 89
all 16033
imp 16034 89
= 5709 9762
imp 16036 89
all 16037
imp 16038 89
= 7188 8631
imp 16040 89
all 16041
imp 16042 89
+ 8636 7186
= 17 16044
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
imp 16043 16049
imp 16050 89
imp 16051 89
imp 7257 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 1605 12965
all 16061
all 16062
imp 16063 1642
imp 16064 89
imp 16065 89
imp 1053 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 1657 12965
all 16075
all 16076
imp 16077 1674
imp 16078 89
imp 16079 89
imp 1053 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
= 4108 148
imp 16089 89
all 16090
imp 16091 89
* 1214 17
= 149 16093
imp 16094 89
all 16095
imp 16096 89
imp 16097 1793
imp 16098 89
imp 16099 89
imp 16092 16100
imp 16101 89
imp 1769 16102
imp 1735 16103
imp 16088 16104
imp 16074 16105
all 16106
all 16107
all 16108
all 16109
imp 16110 89
imp 1601 16111
imp 16112 89
imp 16113 89
imp 3508 16114
imp 16115 89
imp 16060 16116
imp 16039 16117
imp 9238 16118
imp 16035 16119
all 16120
all 16121
all 16122
all 16123
+ 3399 1
= 16125 9762
imp 16126 89
all 16127
imp 16128 89
= 6570 10379
imp 16130 89
all 16131
imp 16132 89
= 1569 9247
imp 16134 89
all 16135
imp 16136 89
+ 9252 1567
= 17 16138
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
imp 16137 16143
imp 16144 89
imp 16145 89
imp 8060 16146
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 1605 13216
all 16155
all 16156
imp 16157 1642
imp 16158 89
imp 16159 89
imp 1053 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
imp 1657 13216
all 16169
all 16170
imp 16171 1674
imp 16172 89
imp 16173 89
imp 1053 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 16182 1800
imp 16168 16183
all 16184
all 16185
all 16186
all 16187
imp 16188 89
imp 1601 16189
imp 16190 89
imp 16191 89
imp 1597 16192
imp 16193 89
imp 16154 16194
imp 16133 16195
imp 9859 16196
imp 16129 16197
all 16198
all 16199
all 16200
all 16201
all 16202
+ 4343 1
= 16204 10379
imp 16205 89
all 16206
imp 16207 89
imp 8795 1585
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
v n46
* 5 16217
s 16218
+ 16219 1
= 16220 1065
imp 16221 89
all 16222
imp 16223 89
+ 1070 16218
= 148 16225
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 16224 16230
imp 16231 89
imp 1038 16232
imp 1605 16233
all 16234
all 16235
imp 16236 1642
imp 16237 89
imp 16238 89
imp 1053 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 1657 16233
all 16248
all 16249
imp 16250 1674
imp 16251 89
imp 16252 89
imp 1053 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 16261 1800
imp 16247 16262
all 16263
all 16264
all 16265
all 16266
imp 16267 89
imp 1601 16268
imp 16269 89
imp 16270 89
imp 1597 16271
imp 16272 89
imp 16216 16273
imp 12177 16274
imp 1531 16275
imp 16208 16276
all 16277
all 16278
all 16279
all 16280
all 16281
all 16282
= 1523 10954
imp 16284 89
all 16285
imp 16286 89
* 1019 8786
s 16288
= 1540 16289
imp 16290 89
all 16291
imp 16292 89
* 1 16289
+ 16294 264
= 9373 16295
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 16293 16300
imp 16301 89
imp 16302 1585
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
v n47
* 5 16311
s 16312
+ 16313 1
= 16314 1065
imp 16315 89
all 16316
imp 16317 89
+ 1070 16312
= 148 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 16318 16324
imp 16325 89
imp 1038 16326
imp 1605 16327
all 16328
all 16329
imp 16330 1642
imp 16331 89
imp 16332 89
imp 1053 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 1657 16327
all 16342
all 16343
imp 16344 1674
imp 16345 89
imp 16346 89
imp 1053 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16355 1800
imp 16341 16356
all 16357
all 16358
all 16359
all 16360
imp 16361 89
imp 1601 16362
imp 16363 89
imp 16364 89
imp 1597 16365
imp 16366 89
imp 16310 16367
imp 12601 16368
imp 1531 16369
imp 16287 16370
all 16371
all 16372
all 16373
all 16374
all 16375
all 16376
all 16377
= 3398 278
imp 16379 11831
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
= 16031 11841
imp 16388 89
all 16389
imp 16390 89
+ 11846 2364
= 2262 16392
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 16391 16397
imp 16398 89
= 11372 11938
imp 16400 89
all 16401
imp 16402 89
+ 11943 2971
= 2262 16404
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
imp 16403 16409
imp 16410 89
imp 11320 11955
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16411 16420
imp 16421 89
imp 16422 89
imp 11936 16423
imp 16424 89
imp 16425 89
imp 16399 16426
imp 16427 89
imp 16428 89
imp 16387 16429
imp 16430 89
= 2262 278
imp 16432 12299
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
* 51 2262
s 16441
= 16125 16442
imp 16443 89
all 16444
imp 16445 89
* 1 16442
+ 16447 3398
= 2738 16448
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 16446 16453
imp 16454 89
* 370 3754
s 16456
= 190 16457
imp 16458 89
all 16459
imp 16460 89
* 1 16457
+ 16462 17
= 4671 16463
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
imp 16461 16468
imp 16469 89
* 1196 3754
s 16471
= 7 16472
imp 16473 89
all 16474
imp 16475 89
* 1 16472
+ 16477 5
= 4671 16478
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 16476 16483
imp 16484 89
imp 16485 12374
imp 16470 16486
imp 12318 16487
all 16488
all 16489
all 16490
* 6107 2262
s 16492
= 7 16493
imp 16494 89
all 16495
imp 16496 89
* 1 16493
+ 16498 5
= 2738 16499
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
imp 16497 16504
imp 16505 89
imp 1492 12399
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
imp 16506 16515
imp 16516 89
imp 16517 89
imp 16491 16518
imp 16519 89
imp 16520 89
imp 16455 16521
imp 16522 89
imp 16523 89
imp 16440 16524
imp 16525 89
= 1523 11422
imp 16527 89
all 16528
imp 16529 89
* 1019 9373
s 16531
= 1540 16532
imp 16533 89
all 16534
imp 16535 89
* 1 16532
+ 16537 264
= 9994 16538
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
imp 16536 16543
imp 16544 89
imp 16545 1585
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
v n48
* 5 16554
s 16555
+ 16556 1
= 16557 1065
imp 16558 89
all 16559
imp 16560 89
+ 1070 16555
= 148 16562
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
imp 16561 16567
imp 16568 89
imp 1038 16569
imp 1605 16570
all 16571
all 16572
imp 16573 1642
imp 16574 89
imp 16575 89
imp 1053 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 1657 16570
all 16585
all 16586
imp 16587 1674
imp 16588 89
imp 16589 89
imp 1053 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 16598 1800
imp 16584 16599
all 16600
all 16601
all 16602
all 16603
imp 16604 89
imp 1601 16605
imp 16606 89
imp 16607 89
imp 1597 16608
imp 16609 89
imp 16553 16610
imp 12894 16611
imp 1531 16612
imp 16530 16613
all 16614
all 16615
all 16616
all 16617
all 16618
all 16619
all 16620
all 16621
imp 12423 16622
imp 16526 16623
imp 1833 16624
imp 1017 12716
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
* 51 2738
s 16634
= 190 16635
imp 16636 89
all 16637
imp 16638 89
* 1 16635
+ 16640 17
= 2745 16641
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
imp 16639 16646
imp 16647 89
* 370 4671
s 16649
= 190 16650
imp 16651 89
all 16652
imp 16653 89
* 1 16650
+ 16655 17
= 5549 16656
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
imp 16654 16661
imp 16662 89
* 1196 4671
s 16664
= 7 16665
imp 16666 89
all 16667
imp 16668 89
* 1 16665
+ 16670 5
= 5549 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16669 16676
imp 16677 89
imp 16678 12770
imp 16663 16679
imp 12728 16680
all 16681
all 16682
all 16683
* 6944 2738
s 16685
= 7 16686
imp 16687 89
all 16688
imp 16689 89
* 1 16686
+ 16691 5
= 2745 16692
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 16690 16697
imp 16698 89
imp 1492 12795
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 16699 16708
imp 16709 89
imp 16710 89
imp 16684 16711
imp 16712 89
imp 16713 89
imp 16648 16714
imp 16715 89
imp 16716 89
imp 16633 16717
imp 16718 89
= 1523 11889
imp 16720 89
all 16721
imp 16722 89
* 1019 9994
s 16724
= 1540 16725
imp 16726 89
all 16727
imp 16728 89
* 1 16725
+ 16730 264
= 10579 16731
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 16729 16736
imp 16737 89
imp 16738 1585
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
v n49
* 5 16747
s 16748
+ 16749 1
= 16750 1065
imp 16751 89
all 16752
imp 16753 89
+ 1070 16748
= 148 16755
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 16754 16760
imp 16761 89
imp 1038 16762
imp 1605 16763
all 16764
all 16765
imp 16766 1642
imp 16767 89
imp 16768 89
imp 1053 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 1657 16763
all 16778
all 16779
imp 16780 1674
imp 16781 89
imp 16782 89
imp 1053 16783
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
all 16789
imp 16790 89
imp 16791 1800
imp 16777 16792
all 16793
all 16794
all 16795
all 16796
imp 16797 89
imp 1601 16798
imp 16799 89
imp 16800 89
imp 1597 16801
imp 16802 89
imp 16746 16803
imp 13143 16804
imp 1531 16805
imp 16723 16806
all 16807
all 16808
all 16809
all 16810
all 16811
all 16812
all 16813
all 16814
imp 12819 16815
imp 16719 16816
imp 1833 16817
all 16818
imp 1017 12992
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
= 3754 1168
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 1166 16832
imp 16833 89
= 678 7248
imp 16835 89
all 16836
imp 16837 89
= 6416 1188
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 1185 16843
imp 16844 89
= 6416 1204
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
imp 1202 16850
imp 16851 89
imp 16852 13042
imp 16845 16853
imp 16838 16854
all 16855
all 16856
all 16857
* 7769 133
s 16859
= 7 16860
imp 16861 89
all 16862
imp 16863 89
* 1 16860
+ 16865 5
= 3754 16866
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
imp 16864 16871
imp 16872 89
imp 1492 13052
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
imp 16873 16882
imp 16883 89
imp 16884 89
imp 16858 16885
imp 16886 89
imp 16887 89
imp 16834 16888
imp 16889 89
imp 16890 89
imp 16827 16891
imp 16892 89
= 1523 12333
imp 16894 89
all 16895
imp 16896 89
= 1533 12729
imp 16898 89
all 16899
imp 16900 89
= 11131 1548
imp 16902 89
all 16903
imp 16904 89
imp 16905 89
imp 1546 16906
imp 16907 89
imp 16908 1585
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
v n50
* 5 16917
s 16918
+ 16919 1
= 16920 1065
imp 16921 89
all 16922
imp 16923 89
+ 1070 16918
= 148 16925
imp 16926 89
all 16927
imp 16928 89
imp 16929 89
imp 16924 16930
imp 16931 89
imp 1038 16932
imp 1605 16933
all 16934
all 16935
imp 16936 1642
imp 16937 89
imp 16938 89
imp 1053 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
all 16945
imp 16946 89
imp 1657 16933
all 16948
all 16949
imp 16950 1674
imp 16951 89
imp 16952 89
imp 1053 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 16961 1800
imp 16947 16962
all 16963
all 16964
all 16965
all 16966
imp 16967 89
imp 1601 16968
imp 16969 89
imp 16970 89
imp 1597 16971
imp 16972 89
imp 16916 16973
imp 16901 16974
imp 1531 16975
imp 16897 16976
all 16977
all 16978
all 16979
all 16980
all 16981
all 16982
all 16983
all 16984
imp 13076 16985
imp 16893 16986
imp 1833 16987
all 16988
all 16989
imp 11426 13239
all 16991
all 16992
imp 16993 89
imp 1017 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
= 678 8051
imp 17003 89
all 17004
imp 17005 89
s 12066
= 190 17007
imp 17008 89
all 17009
imp 17010 89
= 1237 12066
imp 17012 89
all 17013
imp 17014 89
imp 17015 1246
imp 17016 89
imp 17017 89
imp 1236 17018
imp 17019 89
imp 17020 1393
imp 17020 89
imp 17022 1444
imp 17023 89
imp 17021 17024
imp 17025 89
imp 1038 17026
imp 17011 17027
all 17028
all 17029
imp 17030 89
imp 1213 17031
imp 17032 89
imp 17033 89
imp 1212 17034
imp 17035 89
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 1211 17048
imp 1195 17049
imp 17006 17050
all 17051
all 17052
all 17053
* 8525 133
s 17055
= 7 17056
imp 17057 89
all 17058
imp 17059 89
* 1 17056
+ 17061 5
= 148 17062
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
imp 17060 17067
imp 17068 89
imp 11426 1493
all 17070
all 17071
imp 17072 89
imp 1492 17073
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
imp 17069 17082
imp 17083 89
imp 17084 89
imp 17054 17085
imp 17086 89
imp 17087 89
imp 1175 17088
imp 17089 89
imp 17090 89
imp 17002 17091
imp 17092 89
= 1523 12729
imp 17094 89
all 17095
imp 17096 89
= 1533 13001
imp 17098 89
all 17099
imp 17100 89
v n51
* 5 17102
s 17103
+ 17104 1
= 17105 1065
imp 17106 89
all 17107
imp 17108 89
+ 1070 17103
= 148 17110
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
imp 17109 17115
imp 17116 89
imp 1038 17117
imp 1605 17118
all 17119
all 17120
imp 17121 1642
imp 17122 89
imp 17123 89
imp 1053 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
imp 1657 17118
all 17133
all 17134
imp 17135 1674
imp 17136 89
imp 17137 89
imp 1053 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 17143 89
all 17144
imp 17145 89
imp 17146 1800
imp 17132 17147
all 17148
all 17149
all 17150
all 17151
imp 17152 89
imp 1601 17153
imp 17154 89
imp 17155 89
imp 1597 17156
imp 17157 89
imp 1593 17158
imp 17101 17159
imp 1531 17160
imp 17097 17161
all 17162
all 17163
all 17164
all 17165
all 17166
all 17167
all 17168
all 17169
imp 13257 17170
imp 17093 17171
imp 1833 17172
all 17173
all 17174
all 17175
imp 1058 16233
all 17177
all 17178
imp 17179 1099
imp 17180 89
imp 17181 89
imp 1053 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
imp 17190 1139
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 1038 17198
imp 11893 17199
all 17200
all 17201
imp 17202 89
imp 1017 17203
imp 17204 89
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
s 12500
= 190 17212
imp 17213 89
all 17214
imp 17215 89
= 1237 12500
imp 17217 89
all 17218
imp 17219 89
imp 17220 1246
imp 17221 89
imp 17222 89
imp 1236 17223
imp 17224 89
imp 17225 1393
imp 17225 89
imp 17227 1444
imp 17228 89
imp 17226 17229
imp 17230 89
imp 1038 17231
imp 17216 17232
all 17233
all 17234
imp 17235 89
imp 1213 17236
imp 17237 89
imp 17238 89
imp 1212 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 1211 17253
imp 1195 17254
imp 1179 17255
all 17256
all 17257
all 17258
imp 11893 1493
all 17260
all 17261
imp 17262 89
imp 1492 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
imp 1491 17272
imp 17273 89
imp 17274 89
imp 17259 17275
imp 17276 89
imp 17277 89
imp 1175 17278
imp 17279 89
imp 17280 89
imp 17211 17281
imp 17282 89
= 297 8051
imp 17284 89
all 17285
imp 17286 89
= 1533 17007
imp 17288 89
all 17289
imp 17290 89
v n52
* 5 17292
s 17293
+ 17294 1
= 17295 1065
imp 17296 89
all 17297
imp 17298 89
+ 1070 17293
= 148 17300
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
imp 17299 17305
imp 17306 89
imp 1038 17307
imp 1605 17308
all 17309
all 17310
imp 17311 1642
imp 17312 89
imp 17313 89
imp 1053 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 1657 17308
all 17323
all 17324
imp 17325 1674
imp 17326 89
imp 17327 89
imp 1053 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
imp 17336 1800
imp 17322 17337
all 17338
all 17339
all 17340
all 17341
imp 17342 89
imp 1601 17343
imp 17344 89
imp 17345 89
imp 1597 17346
imp 17347 89
imp 1593 17348
imp 17291 17349
imp 1531 17350
imp 1527 17351
all 17352
all 17353
all 17354
all 17355
all 17356
all 17357
all 17358
all 17359
imp 17287 17360
imp 17283 17361
imp 1833 17362
all 17363
all 17364
all 17365
all 17366
imp 1058 16327
all 17368
all 17369
imp 17370 1099
imp 17371 89
imp 17372 89
imp 1053 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
imp 17381 1139
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 1038 17389
imp 1023 17390
all 17391
all 17392
imp 17393 89
imp 1017 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 17402 1515
imp 17403 89
= 297 8786
imp 17405 89
all 17406
imp 17407 89
v n53
* 5 17409
s 17410
+ 17411 1
= 17412 1065
imp 17413 89
all 17414
imp 17415 89
+ 1070 17410
= 148 17417
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
imp 17416 17422
imp 17423 89
imp 1038 17424
imp 1605 17425
all 17426
all 17427
imp 17428 1642
imp 17429 89
imp 17430 89
imp 1053 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 1657 17425
all 17440
all 17441
imp 17442 1674
imp 17443 89
imp 17444 89
imp 1053 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 17453 1800
imp 17439 17454
all 17455
all 17456
all 17457
all 17458
imp 17459 89
imp 1601 17460
imp 17461 89
imp 17462 89
imp 1597 17463
imp 17464 89
imp 1593 17465
imp 1538 17466
imp 1531 17467
imp 1527 17468
all 17469
all 17470
all 17471
all 17472
all 17473
all 17474
all 17475
all 17476
imp 17408 17477
imp 17404 17478
imp 1833 17479
all 17480
all 17481
all 17482
all 17483
all 17484
spec 1840 2745 13324
spec 17485 2738 17486
spec 17367 2262 17487
spec 17176 3398 17488
spec 16990 2364 17489
spec 16819 2971 17490
spec 16625 2539 17491
mp 1833 17492 13324
mp 16431 17493 13324
mp 10747 17494 13324
spec 16378 2733 17495
spec 16283 1254 17496
spec 16203 522 17497
spec 16124 148 17498
spec 16030 133 17499
spec 15926 17 17500
spec 15809 5 17501
spec 15680 1 17502
= 9531 5234
imp 17504 89
all 17505
imp 17506 89
= 8171 2738
imp 17508 89
all 17509
imp 17510 89
= 8867 2745
imp 17512 89
all 17513
imp 17514 89
= 10148 5
imp 17516 89
all 17517
imp 17518 89
= 8867 5
imp 17520 89
all 17521
imp 17522 89
imp 17519 17523
imp 17515 17524
= 10329 17
imp 17526 89
all 17527
imp 17528 89
= 10329 5
imp 17530 89
all 17531
imp 17532 89
imp 129 17533
imp 17529 17534
all 17535
spec 146 2734 13324
spec 17536 2262 17537
spec 17525 4343 17538
s 1253
+ 17540 1
= 17541 5234
imp 17542 89
all 17543
imp 17544 89
s 2773
+ 17546 1
= 17547 6
imp 17548 89
all 17549
imp 17550 89
imp 17551 17523
spec 460 2734 13324
spec 17552 2262 17553
mp 17545 17554 13324
mp 17511 17539 17555
spec 123 2262 13324
mp 17507 17556 17557
mp 8175 17503 17558
= 1283 2735
= 358 2733
imp 17561 89
all 17562
imp 17563 89
= 358 1252
imp 17565 89
all 17566
imp 17567 89
* 1253 1
= 2733 17569
imp 17570 362
imp 17568 17571
* 2773 1
= 5 17573
imp 17574 362
imp 437 17575
all 17576
spec 930 2734 13324
spec 17577 1283 17578
spec 17572 1254 17579
mp 17564 17580 13324
* 1253 1307
= 1 17582
refl 2735
law 17584
subst 17583 2735 1283 13324 17585
mp 17560 17581 17586
mp 5335 17559 17587
= 7396 6107
imp 17589 89
all 17590
imp 17591 89
= 2314 2734
imp 17593 89
all 17594
imp 17595 89
= 3348 1253
imp 17597 89
all 17598
imp 17599 89
= 8171 5
imp 17601 89
all 17602
imp 17603 89
= 3348 5
imp 17605 89
all 17606
imp 17607 89
imp 17604 17608
imp 17600 17609
= 2952 17
imp 17611 89
all 17612
imp 17613 89
= 2952 5
imp 17615 89
all 17616
imp 17617 89
imp 129 17618
imp 17614 17619
all 17620
spec 146 2413 13324
spec 17621 4551 17622
spec 17610 5234 17623
= 6300 2733
imp 17625 89
all 17626
imp 17627 89
= 3150 5
imp 17629 89
all 17630
imp 17631 89
= 3348 6
imp 17633 89
all 17634
imp 17635 89
imp 17632 17636
spec 196 1254 13324
spec 17637 1283 17638
= 358 1253
imp 17640 89
all 17641
imp 17642 89
= 358 2773
imp 17644 89
all 17645
imp 17646 89
imp 17570 7412
imp 17647 17648
= 358 2737
imp 17650 89
all 17651
imp 17652 89
imp 17574 225
imp 17653 17654
all 17655
spec 935 2734 13324
spec 17656 1283 17657
spec 17649 1254 17658
spec 368 2733 13324
mp 17643 17659 17660
mp 17560 17661 17586
mp 17628 17639 17662
mp 17596 17624 17663
mp 17592 17664 13324
mp 15525 17588 17665
mp 2821 17666 13324
mp 14324 15521 17667
intro 17668
mp 14278 13324 13324
intro 17670
intro 17671
mp 14280 13324 17672
intro 17673
dne 17674
mp 14278 17669 17675
intro 17676
mp 3508 13324 13324
intro 17678
intro 17679
mp 14280 13324 17680
intro 17681
dne 17682
mp 3508 17677 17683
intro 17684
mp 14281 13324 13324
intro 17686
intro 17687
mp 14283 13324 17688
intro 17689
dne 17690
mp 14281 17685 17691
intro 17692
mp 4452 13324 13324
intro 17694
intro 17695
mp 14283 13324 17696
intro 17697
dne 17698
mp 4452 17693 17699
intro 17700
= 8171 6944
imp 17702 89
all 17703
imp 17704 89
+ 1258 133
* 17706 17706
+ 17707 1258
+ 1254 17708
* 17709 17709
+ 17710 1254
+ 1307 17711
* 17712 17712
+ 17713 1307
+ 1256 17714
* 17715 17715
+ 17716 1256
+ 1214 17717
* 17718 17718
+ 17719 1214
s 17720
+ 17721 1
= 17722 3765
imp 17723 89
all 17724
imp 17725 89
+ 3770 17720
= 17 17727
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
imp 17726 17732
imp 17733 89
imp 17734 89
imp 3763 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 6212 11336
all 17744
all 17745
= 1626 6217
imp 17747 89
all 17748
imp 17749 89
+ 6222 809
= 17 17751
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 17750 17756
imp 17757 89
imp 17758 89
imp 17746 17759
imp 17760 89
imp 17761 89
imp 1053 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 5339 11336
all 17771
all 17772
= 1661 5344
imp 17774 89
all 17775
imp 17776 89
+ 5349 522
= 17 17778
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
imp 17777 17783
imp 17784 89
imp 17785 89
imp 17773 17786
imp 17787 89
imp 17788 89
imp 1053 17789
imp 17790 89
imp 17791 89
all 17792
imp 17793 89
imp 17794 89
all 17795
imp 17796 89
imp 4456 1705
all 17798
all 17799
= 657 2799
imp 17801 89
all 17802
imp 17803 89
+ 2804 148
= 17 17805
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 17804 17810
imp 17811 89
imp 17812 89
imp 17800 17813
imp 17814 89
imp 17815 89
imp 1053 17816
imp 17817 89
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
all 17822
imp 17823 89
= 3931 148
imp 17825 89
all 17826
imp 17827 89
* 1059 17
= 149 17829
imp 17830 89
all 17831
imp 17832 89
= 2957 133
imp 17834 89
all 17835
imp 17836 89
= 134 4507
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
imp 17837 17842
imp 17843 89
imp 17844 89
imp 17833 17845
imp 17846 89
imp 17847 89
imp 17828 17848
imp 17849 89
imp 1769 17850
imp 17824 17851
imp 17797 17852
imp 17770 17853
all 17854
all 17855
all 17856
all 17857
imp 17858 89
imp 4452 17859
imp 17860 89
imp 17861 89
imp 5335 17862
imp 17863 89
imp 17743 17864
imp 17705 17865
imp 17568 17866
imp 8871 17867
= 358 2772
imp 17869 89
all 17870
imp 17871 89
= 8867 7769
imp 17873 89
all 17874
imp 17875 89
+ 1307 260
* 17877 17877
+ 17878 1307
+ 1256 17879
* 17880 17880
+ 17881 1256
+ 1214 17882
* 17883 17883
+ 17884 1214
+ 2415 17885
* 17886 17886
+ 17887 2415
s 17888
+ 17889 1
= 17890 4682
imp 17891 89
all 17892
imp 17893 89
+ 4687 17888
= 17 17895
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
imp 17894 17900
imp 17901 89
imp 17902 89
imp 4680 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 7049 11804
all 17912
all 17913
= 1626 7054
imp 17915 89
all 17916
imp 17917 89
+ 7059 809
= 17 17919
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 17918 17924
imp 17925 89
imp 17926 89
imp 17914 17927
imp 17928 89
imp 17929 89
imp 1053 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 6212 11804
all 17939
all 17940
= 1661 6217
imp 17942 89
all 17943
imp 17944 89
+ 6222 522
= 17 17946
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 17945 17951
imp 17952 89
imp 17953 89
imp 17941 17954
imp 17955 89
imp 17956 89
imp 1053 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
= 4842 148
imp 17966 89
all 17967
imp 17968 89
* 1276 17
= 149 17970
imp 17971 89
all 17972
imp 17973 89
= 3931 133
imp 17975 89
all 17976
imp 17977 89
= 134 5393
imp 17979 89
all 17980
imp 17981 89
imp 17982 89
imp 17978 17983
imp 17984 89
imp 17985 89
imp 17974 17986
imp 17987 89
imp 17988 89
imp 17969 17989
imp 17990 89
imp 1769 17991
imp 1735 17992
imp 17965 17993
imp 17938 17994
all 17995
all 17996
all 17997
all 17998
imp 17999 89
imp 5335 18000
imp 18001 89
imp 18002 89
imp 6208 18003
imp 18004 89
imp 17911 18005
imp 17876 18006
imp 17872 18007
imp 15684 18008
all 18009
= 358 1606
imp 18011 89
all 18012
imp 18013 89
= 10329 8525
imp 18015 89
all 18016
imp 18017 89
+ 1214 1558
* 18019 18019
+ 18020 1214
+ 2415 18021
* 18022 18022
+ 18023 2415
+ 1059 18024
* 18025 18025
+ 18026 1059
s 18027
+ 18028 1
= 18029 5560
imp 18030 89
all 18031
imp 18032 89
+ 5565 18027
= 17 18034
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 18033 18039
imp 18040 89
imp 18041 89
imp 5558 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 7870 12272
all 18051
all 18052
= 1626 7875
imp 18054 89
all 18055
imp 18056 89
+ 7880 809
= 17 18058
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
imp 18057 18063
imp 18064 89
imp 18065 89
imp 18053 18066
imp 18067 89
imp 18068 89
imp 1053 18069
imp 18070 89
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
= 5714 148
imp 18078 89
all 18079
imp 18080 89
* 1283 17
= 149 18082
imp 18083 89
all 18084
imp 18085 89
= 4842 133
imp 18087 89
all 18088
imp 18089 89
= 134 6266
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
imp 18090 18095
imp 18096 89
imp 18097 89
imp 18086 18098
imp 18099 89
imp 18100 89
imp 18081 18101
imp 18102 89
imp 1769 18103
imp 1735 18104
imp 15879 18105
imp 18077 18106
all 18107
all 18108
all 18109
all 18110
imp 18111 89
imp 6208 18112
imp 18113 89
imp 18114 89
imp 7045 18115
imp 18116 89
imp 18050 18117
imp 18018 18118
imp 18014 18119
imp 15813 18120
all 18121
all 18122
= 358 2539
imp 18124 89
all 18125
imp 18126 89
= 10904 9141
imp 18128 89
all 18129
imp 18130 89
+ 1059 1561
* 18132 18132
+ 18133 1059
+ 1276 18134
* 18135 18135
+ 18136 1276
s 18137
+ 18138 1
= 18139 6427
imp 18140 89
all 18141
imp 18142 89
+ 6432 18137
= 17 18144
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
imp 18143 18149
imp 18150 89
imp 18151 89
imp 6425 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
= 6575 148
imp 18161 89
all 18162
imp 18163 89
* 2733 17
= 149 18165
imp 18166 89
all 18167
imp 18168 89
= 5714 133
imp 18170 89
all 18171
imp 18172 89
= 134 7103
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
imp 18173 18178
imp 18179 89
imp 18180 89
imp 18169 18181
imp 18182 89
imp 18183 89
imp 18164 18184
imp 18185 89
imp 1769 18186
imp 1735 18187
imp 15983 18188
imp 15969 18189
all 18190
all 18191
all 18192
all 18193
imp 18194 89
imp 7045 18195
imp 18196 89
imp 18197 89
imp 7866 18198
imp 18199 89
imp 18160 18200
imp 18131 18201
imp 18127 18202
imp 15930 18203
all 18204
all 18205
all 18206
= 358 2971
imp 18208 89
all 18209
imp 18210 89
= 11372 9762
imp 18212 89
all 18213
imp 18214 89
+ 1283 1564
* 18216 18216
+ 18217 1283
s 18218
+ 18219 1
= 18220 7259
imp 18221 89
all 18222
imp 18223 89
+ 7264 18218
= 17 18225
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
imp 18224 18230
imp 18231 89
imp 18232 89
imp 7257 18233
imp 18234 89
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
all 18239
imp 18240 89
= 3020 148
imp 18242 89
all 18243
imp 18244 89
* 1252 17
= 149 18246
imp 18247 89
all 18248
imp 18249 89
imp 18250 1793
imp 18251 89
imp 18252 89
imp 18245 18253
imp 18254 89
imp 1769 18255
imp 1735 18256
imp 16088 18257
imp 16074 18258
all 18259
all 18260
all 18261
all 18262
imp 18263 89
imp 1601 18264
imp 18265 89
imp 18266 89
imp 8622 18267
imp 18268 89
imp 18241 18269
imp 18215 18270
imp 18211 18271
imp 16035 18272
all 18273
all 18274
all 18275
all 18276
= 358 2364
imp 18278 89
all 18279
imp 18280 89
= 16031 10379
imp 18282 89
all 18283
imp 18284 89
= 1569 8062
imp 18286 89
all 18287
imp 18288 89
+ 8067 1567
= 17 18290
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
imp 18289 18295
imp 18296 89
imp 18297 89
imp 8060 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 18306 16194
imp 18285 18307
imp 18281 18308
imp 16129 18309
all 18310
all 18311
all 18312
all 18313
all 18314
spec 16283 1283 17496
spec 18315 1258 18316
spec 18277 1018 18317
spec 18207 1220 18318
spec 18123 1054 18319
spec 18010 1186 18320
spec 17868 809 18321
mp 8175 18322 17558
mp 17564 18323 13324
mp 17592 18324 13324
mp 2797 18325 13324
mp 14284 17701 18326
intro 18327
= 4924 1307
imp 18329 89
all 18330
imp 18331 89
= 8201 1307
imp 18333 89
all 18334
imp 18335 89
imp 18332 18336
= 4033 1307
imp 18338 89
all 18339
imp 18340 89
imp 8191 4441
imp 329 18342
imp 8187 18343
all 18344
imp 8887 5324
imp 329 18346
imp 8883 18347
all 18348
= 4924 1256
imp 18350 89
all 18351
imp 18352 89
= 5796 1256
imp 18354 89
all 18355
imp 18356 89
= 8897 1256
imp 18358 89
all 18359
imp 18360 89
imp 18357 18361
imp 8971 3059
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
imp 18367 8945
imp 18368 89
imp 18369 89
imp 4178 18370
imp 18371 89
imp 18372 89
imp 8957 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 125
imp 15047 18379
all 18380
all 18381
imp 15550 18382
imp 18362 18383
imp 18353 18384
imp 18349 18385
imp 15529 18386
imp 6208 18387
imp 8875 18388
imp 8871 18389
= 5770 1606
imp 18391 89
all 18392
imp 18393 89
= 8 2539
imp 18395 89
all 18396
imp 18397 89
imp 9492 6197
imp 329 18399
imp 18398 18400
all 18401
= 5796 1214
imp 18403 89
all 18404
imp 18405 89
= 6656 1214
imp 18407 89
all 18408
imp 18409 89
= 9502 1214
imp 18411 89
all 18412
imp 18413 89
imp 18410 18414
imp 9547 5037
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
imp 5047 9562
imp 9556 18421
imp 18422 89
imp 18420 18423
imp 18424 89
imp 18425 89
imp 5005 18426
imp 18427 89
imp 18428 89
imp 9536 18429
imp 18430 89
imp 18431 89
all 18432
imp 18433 89
imp 9591 4147
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 18439 14631
imp 18440 89
imp 18441 89
imp 5068 18442
imp 18443 89
imp 18444 89
imp 9577 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 18450 125
imp 18434 18451
all 18452
all 18453
imp 15705 18454
imp 18415 18455
imp 18406 18456
imp 18402 18457
imp 10101 18458
imp 7045 18459
imp 18394 18460
imp 15684 18461
all 18462
= 6630 2539
imp 18464 89
all 18465
imp 18466 89
= 8 2971
imp 18468 89
all 18469
imp 18470 89
imp 10109 7034
imp 329 18472
imp 18471 18473
all 18474
= 6656 2415
imp 18476 89
all 18477
imp 18478 89
= 7481 2415
imp 18480 89
all 18481
imp 18482 89
* 2364 2971
* 18484 1
= 18485 2415
imp 18486 89
all 18487
imp 18488 89
imp 18483 18489
imp 10164 5909
imp 18491 89
imp 18492 89
all 18493
imp 18494 89
imp 5919 10179
imp 10173 18496
imp 18497 89
imp 18495 18498
imp 18499 89
imp 18500 89
imp 5877 18501
imp 18502 89
imp 18503 89
imp 10153 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 10208 5037
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 5047 10179
imp 10173 18515
imp 18516 89
imp 18514 18517
imp 18518 89
imp 18519 89
imp 5940 18520
imp 18521 89
imp 18522 89
imp 10194 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 18528 125
imp 18509 18529
all 18530
all 18531
imp 15838 18532
imp 18490 18533
imp 18479 18534
imp 18475 18535
imp 15817 18536
imp 7866 18537
imp 18467 18538
imp 15813 18539
all 18540
all 18541
= 7455 2971
imp 18543 89
all 18544
imp 18545 89
= 8 2364
imp 18547 89
all 18548
imp 18549 89
imp 10694 2654
imp 329 18551
imp 18550 18552
all 18553
= 7481 1059
imp 18555 89
all 18556
imp 18557 89
= 8241 1059
imp 18559 89
all 18560
imp 18561 89
* 3398 2364
* 18563 1
= 18564 1059
imp 18565 89
all 18566
imp 18567 89
imp 18562 18568
imp 10738 6753
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 6759 10753
imp 10747 18575
imp 18576 89
imp 18574 18577
imp 18578 89
imp 18579 89
imp 6737 18580
imp 18581 89
imp 18582 89
imp 10727 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 10782 5909
imp 18589 89
imp 18590 89
all 18591
imp 18592 89
imp 5919 10753
imp 10747 18594
imp 18595 89
imp 18593 18596
imp 18597 89
imp 18598 89
imp 6780 18599
imp 18600 89
imp 18601 89
imp 10768 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 18607 125
imp 18588 18608
all 18609
all 18610
imp 15955 18611
imp 18569 18612
imp 18558 18613
imp 18554 18614
imp 15934 18615
imp 8622 18616
imp 18546 18617
imp 15930 18618
all 18619
all 18620
all 18621
= 8215 2364
imp 18623 89
all 18624
imp 18625 89
= 8 3398
imp 18627 89
all 18628
imp 18629 89
imp 11246 3654
imp 329 18631
imp 18630 18632
all 18633
= 8241 1276
imp 18635 89
all 18636
imp 18637 89
= 8937 1276
imp 18639 89
all 18640
imp 18641 89
* 2262 3398
* 18643 1
= 18644 1276
imp 18645 89
all 18646
imp 18647 89
imp 18642 18648
+ 4671 1
= 18650 51
imp 18651 89
all 18652
imp 18653 89
imp 18654 407
imp 9680 1881
imp 18656 89
imp 18657 89
imp 1053 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
imp 18666 7578
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
* 4671 1
= 18672 5
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
imp 7584 18677
imp 12423 18678
imp 18679 89
imp 18671 18680
imp 18681 89
imp 18682 89
imp 7562 18683
imp 18684 89
imp 18685 89
imp 18655 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 18654 432
imp 1931 9677
all 18693
all 18694
imp 18695 1950
imp 18696 89
imp 18697 89
imp 1053 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
imp 18706 3108
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
imp 3114 18677
imp 12423 18712
imp 18713 89
imp 18711 18714
imp 18715 89
imp 18716 89
imp 3092 18717
imp 18718 89
imp 18719 89
imp 18692 18720
imp 18721 89
imp 18722 89
all 18723
imp 18724 89
imp 18725 125
imp 18691 18726
all 18727
all 18728
imp 16060 18729
imp 18649 18730
imp 18638 18731
imp 18634 18732
imp 16039 18733
imp 9238 18734
imp 18626 18735
imp 16035 18736
all 18737
all 18738
all 18739
all 18740
= 8911 3398
imp 18742 89
all 18743
imp 18744 89
= 8 2262
imp 18746 89
all 18747
imp 18748 89
imp 11714 4563
imp 329 18750
imp 18749 18751
all 18752
= 8937 1283
imp 18754 89
all 18755
imp 18756 89
= 9557 1283
imp 18758 89
all 18759
imp 18760 89
* 2738 2262
* 18762 1
= 18763 1283
imp 18764 89
all 18765
imp 18766 89
imp 18761 18767
+ 5549 1
= 18769 51
imp 18770 89
all 18771
imp 18772 89
imp 18773 407
imp 10296 1881
imp 18775 89
imp 18776 89
imp 1053 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18785 3059
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
* 5549 1
= 18791 5
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
imp 3069 18796
imp 12819 18797
imp 18798 89
imp 18790 18799
imp 18800 89
imp 18801 89
imp 3027 18802
imp 18803 89
imp 18804 89
imp 18774 18805
imp 18806 89
imp 18807 89
all 18808
imp 18809 89
imp 18773 432
imp 1931 10293
all 18812
all 18813
imp 18814 1950
imp 18815 89
imp 18816 89
imp 1053 18817
imp 18818 89
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
imp 18825 3108
imp 18826 89
imp 18827 89
all 18828
imp 18829 89
imp 3114 18796
imp 12819 18831
imp 18832 89
imp 18830 18833
imp 18834 89
imp 18835 89
imp 3092 18836
imp 18837 89
imp 18838 89
imp 18811 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18844 125
imp 18810 18845
all 18846
all 18847
imp 16154 18848
imp 18768 18849
imp 18757 18850
imp 18753 18851
imp 16133 18852
imp 9859 18853
imp 18745 18854
imp 16129 18855
all 18856
all 18857
all 18858
all 18859
all 18860
= 9531 2262
imp 18862 89
all 18863
imp 18864 89
= 8 2738
imp 18866 89
all 18867
imp 18868 89
imp 18869 12183
all 18870
= 9557 1186
imp 18872 89
all 18873
imp 18874 89
= 10174 1186
imp 18876 89
all 18877
imp 18878 89
* 2745 2738
* 18880 1
= 18881 1186
imp 18882 89
all 18883
imp 18884 89
imp 18879 18885
+ 6416 1
= 18887 51
imp 18888 89
all 18889
imp 18890 89
imp 18891 407
imp 10871 1881
imp 18893 89
imp 18894 89
imp 1053 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
imp 18903 3059
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
* 6416 1
= 18909 5
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
imp 3069 18914
imp 13076 18915
imp 18916 89
imp 18908 18917
imp 18918 89
imp 18919 89
imp 3027 18920
imp 18921 89
imp 18922 89
imp 18892 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 18891 432
imp 1931 10868
all 18930
all 18931
imp 18932 1950
imp 18933 89
imp 18934 89
imp 1053 18935
imp 18936 89
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 3108
imp 18944 89
imp 18945 89
all 18946
imp 18947 89
imp 3114 18914
imp 13076 18949
imp 18950 89
imp 18948 18951
imp 18952 89
imp 18953 89
imp 3092 18954
imp 18955 89
imp 18956 89
imp 18929 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18962 125
imp 18928 18963
all 18964
all 18965
imp 16216 18966
imp 18886 18967
imp 18875 18968
imp 18871 18969
imp 12177 18970
imp 1531 18971
imp 18865 18972
imp 16208 18973
all 18974
all 18975
all 18976
all 18977
all 18978
all 18979
spec 18980 1254 13324
spec 18861 522 18981
spec 18741 148 18982
spec 18622 133 18983
spec 18542 17 18984
spec 18463 5 18985
spec 18390 1 18986
mp 8175 18987 17558
= 8867 1253
imp 18989 89
all 18990
imp 18991 89
= 10329 6
imp 18993 89
all 18994
imp 18995 89
= 4898 5
imp 18997 89
all 18998
imp 18999 89
imp 18996 19000
spec 460 1252 13324
spec 19001 2733 19002
= 1252 2734
imp 19004 89
= 3988 1253
imp 19006 89
all 19007
imp 19008 89
= 2772 1
imp 19010 89
imp 19011 17533
imp 19000 19012
spec 231 1252 13324
spec 19013 2734 19014
mp 19009 19015 13324
= 2734 1252
= 1 2772
refl 1252
law 19019
subst 19018 1252 2734 13324 19020
mp 19017 13324 19021
intro 19022
mp 19005 19016 19023
mp 18992 19003 19024
mp 8179 18988 19025
mp 5335 19026 17587
mp 15525 19027 17665
= 297 1253
imp 19029 89
all 19030
imp 19031 89
= 59 2773
imp 19033 89
all 19034
imp 19035 89
= 1 1253
imp 307 19037
imp 19036 19038
all 19039
imp 19040 89
imp 19032 19041
imp 19042 89
= 8 2773
imp 19044 89
all 19045
imp 19046 89
imp 8191 5444
imp 329 19048
imp 19047 19049
all 19050
= 8 2737
imp 19052 89
all 19053
imp 19054 89
imp 8887 6317
imp 329 19056
imp 19055 19057
all 19058
= 297 2773
imp 19060 89
all 19061
imp 19062 89
= 59 2737
imp 19064 89
all 19065
imp 19066 89
= 1 2773
imp 307 19068
imp 19067 19069
all 19070
imp 19071 89
imp 19063 19072
imp 19073 89
imp 8887 322
imp 329 19075
imp 8883 19076
all 19077
imp 17570 19078
imp 19074 19079
imp 19059 19080
= 8 2962
imp 19082 89
all 19083
imp 19084 89
imp 9492 305
imp 329 19086
imp 19085 19087
all 19088
= 297 2737
imp 19090 89
all 19091
imp 19092 89
= 59 2962
imp 19094 89
all 19095
imp 19096 89
= 1 2737
imp 307 19098
imp 19097 19099
all 19100
imp 19101 89
imp 19093 19102
imp 19103 89
imp 9492 322
imp 329 19105
imp 18398 19106
all 19107
imp 17574 19108
imp 19104 19109
imp 19089 19110
all 19111
imp 10109 305
imp 329 19113
imp 940 19114
all 19115
imp 10109 322
imp 329 19117
imp 917 19118
all 19119
imp 961 19120
imp 959 19121
imp 19116 19122
all 19123
all 19124
spec 967 2738 13324
spec 19125 2733 19126
spec 19112 1283 19127
spec 19081 1254 19128
mp 19051 19129 13324
mp 19043 19130 13324
mp 17560 19131 17586
mp 18345 19028 19132
= 4033 1253
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
= 4033 17582
imp 19139 89
all 19140
imp 19141 89
imp 19142 18341
imp 18341 19142
imp 19144 89
imp 19143 19145
imp 19036 306
imp 7152 19147
all 19148
imp 19067 306
imp 322 19150
all 19151
* 2773 1256
= 59 19153
imp 19154 89
all 19155
imp 19156 89
imp 19157 4441
imp 4441 19157
imp 19159 89
imp 19158 19160
imp 19161 89
imp 19152 19162
imp 19097 306
imp 322 19164
all 19165
* 2737 17
= 59 19167
imp 19168 89
all 19169
imp 19170 89
imp 19171 322
imp 322 19171
imp 19173 89
imp 19172 19174
imp 19175 89
imp 19166 19176
all 19177
spec 905 2734 13324
spec 19178 1254 19179
spec 19163 1252 19180
= 4924 2773
imp 19182 89
all 19183
imp 19184 89
= 1 1606
imp 307 19186
imp 7973 19187
all 19188
imp 19189 89
imp 4923 19190
mp 19189 13324 13324
intro 19192
intro 19193
mp 19191 13324 19194
intro 19195
dne 19196
spec 19188 1 19197
mp 7152 19198 13324
mp 307 19199 13324
subst 19067 1 2772 19200 13324
mp 19185 13324 19201
intro 19202
dne 19203
intro 19204
intro 19205
gen 19206
mp 19149 19181 19207
mp 19143 13324 13324
intro 19209
intro 19210
mp 19146 19208 19211
intro 19212
dne 19213
subst 4928 1283 2735 17586 13324
mp 19142 19214 19215
intro 19216
imp 19137 19004
imp 19004 19137
imp 19219 89
imp 19218 19220
imp 307 19018
imp 7152 19222
all 19223
imp 19224 89
imp 4032 19225
imp 19226 89
imp 19191 89
imp 4928 19010
imp 19010 4928
imp 19230 89
imp 19229 19231
imp 19232 89
imp 329 19233
imp 19228 19234
spec 341 1252 13324
spec 19235 2734 19236
mp 19227 19237 13324
mp 19043 19238 13324
mp 19218 13324 13324
intro 19240
intro 19241
mp 19221 19239 19242
intro 19243
dne 19244
mp 19137 19245 13324
mp 19004 19023 19246
intro 19247
mp 19138 19217 19248
mp 18341 19133 19249
= 4924 2733
imp 19251 89
all 19252
imp 19253 89
= 8201 2733
imp 19255 89
all 19256
imp 19257 89
imp 19254 19258
= 2772 1253
imp 19260 89
= 5796 1252
imp 19262 89
all 19263
imp 19264 89
= 8897 1252
imp 19266 89
all 19267
imp 19268 89
imp 19265 19269
= 8897 5
imp 19271 89
all 19272
imp 19273 89
imp 5800 19274
imp 19270 19275
imp 17570 19276
imp 18127 19277
imp 19261 19278
imp 19074 19279
imp 19228 19280
= 1606 2773
imp 19282 89
= 6656 17
imp 19284 89
all 19285
imp 19286 89
= 9502 17
imp 19288 89
all 19289
imp 19290 89
imp 19287 19291
= 9502 5
imp 19293 89
all 19294
imp 19295 89
imp 6660 19296
imp 19292 19297
imp 17574 19298
imp 18211 19299
imp 19283 19300
imp 19104 19301
imp 14484 19302
all 19303
= 297 2962
imp 19305 89
all 19306
imp 19307 89
= 59 3936
imp 19309 89
all 19310
imp 19311 89
= 1 2962
imp 307 19313
imp 19312 19314
all 19315
imp 19316 89
imp 19308 19317
imp 19318 89
= 2539 2737
imp 19320 89
* 2737 1
= 5 19322
* 133 2971
* 19324 1
= 19325 17
imp 19326 89
all 19327
imp 19328 89
imp 491 19329
= 19325 5
imp 19331 89
all 19332
imp 19333 89
imp 499 19334
imp 19330 19335
imp 19323 19336
imp 413 19337
imp 19321 19338
imp 19319 19339
imp 14491 19340
all 19341
all 19342
= 2971 133
imp 19344 89
* 133 2364
* 19346 1
= 19347 17
imp 19348 89
all 19349
imp 19350 89
imp 491 19351
= 19347 5
imp 19353 89
all 19354
imp 19355 89
imp 499 19356
imp 19352 19357
imp 993 19358
imp 413 19359
imp 19345 19360
imp 990 19361
imp 14581 19362
all 19363
all 19364
all 19365
spec 1015 1252 13324
spec 19366 2734 19367
spec 19343 2772 19368
spec 19304 1283 19369
spec 19281 1254 19370
mp 19227 19371 13324
mp 19043 19372 13324
mp 19005 19373 19023
mp 18014 19374 13324
mp 17560 19375 17586
mp 19259 19376 13324
mp 18337 19250 19377
mp 2821 19378 13324
mp 8298 18328 19379
intro 19380
= 4033 2733
imp 19382 89
all 19383
imp 19384 89
imp 8187 19049
all 19386
imp 8883 19057
all 19388
= 4924 1252
imp 19390 89
all 19391
imp 19392 89
imp 17743 14533
imp 19270 19394
imp 19393 19395
imp 19389 19396
imp 17705 19397
imp 17568 19398
imp 8875 19399
imp 8871 19400
imp 9492 7152
imp 329 19402
imp 18398 19403
all 19404
= 5796 2772
imp 19406 89
all 19407
imp 19408 89
= 6656 2772
imp 19410 89
all 19411
imp 19412 89
= 9502 2772
imp 19414 89
all 19415
imp 19416 89
imp 19413 19417
imp 9591 13775
imp 19419 89
imp 19420 89
all 19421
imp 19422 89
imp 13781 9562
imp 9556 19424
imp 19425 89
imp 19423 19426
imp 19427 89
imp 19428 89
imp 13844 19429
imp 19430 89
imp 19431 89
imp 9577 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
imp 19437 125
imp 14600 19438
all 19439
all 19440
imp 17911 19441
imp 19418 19442
imp 19409 19443
imp 19405 19444
imp 17876 19445
imp 17872 19446
imp 18394 19447
imp 15684 19448
all 19449
imp 10109 7973
imp 329 19451
imp 18471 19452
all 19453
= 6656 1606
imp 19455 89
all 19456
imp 19457 89
= 7481 1606
imp 19459 89
all 19460
imp 19461 89
= 18485 1606
imp 19463 89
all 19464
imp 19465 89
imp 19462 19466
imp 10208 13823
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 13829 10179
imp 10173 19473
imp 19474 89
imp 19472 19475
imp 19476 89
imp 19477 89
imp 13892 19478
imp 19479 89
imp 19480 89
imp 10194 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
imp 19486 125
imp 14748 19487
all 19488
all 19489
imp 18050 19490
imp 19467 19491
imp 19458 19492
imp 19454 19493
imp 18018 19494
imp 18014 19495
imp 18467 19496
imp 15813 19497
all 19498
all 19499
imp 10694 2975
imp 329 19501
imp 18550 19502
all 19503
= 7481 2539
imp 19505 89
all 19506
imp 19507 89
= 8241 2539
imp 19509 89
all 19510
imp 19511 89
= 18564 2539
imp 19513 89
all 19514
imp 19515 89
imp 19512 19516
imp 10738 13919
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 13925 10753
imp 10747 19523
imp 19524 89
imp 19522 19525
imp 19526 89
imp 19527 89
imp 13917 19528
imp 19529 89
imp 19530 89
imp 10727 19531
imp 19532 89
imp 19533 89
all 19534
imp 19535 89
imp 10782 13871
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 13877 10753
imp 10747 19542
imp 19543 89
imp 19541 19544
imp 19545 89
imp 19546 89
imp 13940 19547
imp 19548 89
imp 19549 89
imp 10768 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 125
imp 19536 19556
all 19557
all 19558
imp 18160 19559
imp 19517 19560
imp 19508 19561
imp 19504 19562
imp 18131 19563
imp 18127 19564
imp 18546 19565
imp 15930 19566
all 19567
all 19568
all 19569
imp 11246 3948
imp 329 19571
imp 18630 19572
all 19573
= 8241 2971
imp 19575 89
all 19576
imp 19577 89
= 8937 2971
imp 19579 89
all 19580
imp 19581 89
= 18644 2971
imp 19583 89
all 19584
imp 19585 89
imp 19582 19586
imp 18666 13967
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 13973 18677
imp 12423 19593
imp 19594 89
imp 19592 19595
imp 19596 89
imp 19597 89
imp 13965 19598
imp 19599 89
imp 19600 89
imp 18655 19601
imp 19602 89
imp 19603 89
all 19604
imp 19605 89
imp 19606 18726
all 19607
all 19608
imp 18241 19609
imp 19587 19610
imp 19578 19611
imp 19574 19612
imp 18215 19613
imp 18211 19614
imp 18626 19615
imp 16035 19616
all 19617
all 19618
all 19619
all 19620
imp 11714 4858
imp 329 19622
imp 18749 19623
all 19624
= 8937 2364
imp 19626 89
all 19627
imp 19628 89
= 9557 2364
imp 19630 89
all 19631
imp 19632 89
= 18763 2364
imp 19634 89
all 19635
imp 19636 89
imp 19633 19637
imp 18306 18848
imp 19638 19639
imp 19629 19640
imp 19625 19641
imp 18285 19642
imp 18281 19643
imp 18745 19644
imp 16129 19645
all 19646
all 19647
all 19648
all 19649
all 19650
spec 18980 1283 13324
spec 19651 1258 19652
spec 19621 1018 19653
spec 19570 1220 19654
spec 19500 1054 19655
spec 19450 1186 19656
spec 19401 809 19657
mp 8175 19658 17558
mp 8179 19659 19025
mp 17564 19660 13324
mp 17592 19661 13324
= 3020 1253
imp 19663 89
all 19664
imp 19665 89
= 3988 2773
imp 19667 89
all 19668
imp 19669 89
imp 19055 19076
all 19671
imp 19672 19078
imp 19670 19673
= 4898 17
imp 19675 89
all 19676
imp 19677 89
imp 910 19106
all 19679
imp 19680 19108
imp 19678 19681
all 19682
imp 910 19118
all 19684
imp 19685 19120
imp 138 19686
all 19687
all 19688
spec 924 2738 13324
spec 19689 2733 19690
spec 19683 2734 19691
spec 19674 1283 19692
spec 123 2733 13324
mp 19666 19693 19694
mp 19051 19695 13324
mp 19387 19662 19696
mp 19385 19697 13324
mp 19259 19698 13324
mp 2797 19699 13324
mp 14149 19381 19700
intro 19701
mp 2837 13324 13324
intro 19703
intro 19704
mp 2839 13324 19705
intro 19706
dne 19707
mp 2837 19702 19708
intro 19709
mp 2821 13324 13324
intro 19711
intro 19712
mp 2839 13324 19713
intro 19714
dne 19715
mp 2821 19710 19716
intro 19717
mp 2840 13324 13324
intro 19719
intro 19720
mp 2842 13324 19721
intro 19722
dne 19723
mp 2840 19718 19724
intro 19725
mp 2797 13324 13324
intro 19727
intro 19728
mp 2842 13324 19729
intro 19730
dne 19731
mp 2797 19726 19732
intro 19733
mp 2843 13324 13324
intro 19735
intro 19736
mp 2845 13324 19737
intro 19738
dne 19739
mp 2843 19734 19740
intro 19741
mp 2736 13324 13324
intro 19743
intro 19744
mp 2845 13324 19745
intro 19746
dne 19747
mp 2736 19742 19748
intro 19749
mp 2846 19750 13324
mp 14107 13324 19751
intro 19752
gen 19753
mp 2848 13324 19754
intro 19755
dne 19756
mp 14059 13324 19757
intro 19758
gen 19759
mp 2851 13324 19760
intro 19761
dne 19762
mp 14011 13324 19763
intro 19764
gen 19765
mp 2854 13324 19766
intro 19767
dne 19768
mp 13963 13324 19769
intro 19770
gen 19771
mp 2857 13324 19772
intro 19773
dne 19774
mp 13915 13324 19775
intro 19776
gen 19777
mp 2860 13324 19778
intro 19779
dne 19780
mp 13867 13324 19781
intro 19782
gen 19783
mp 2863 13324 19784
intro 19785
dne 19786
mp 13819 13324 19787
intro 19788
gen 19789
mp 2866 13324 19790
intro 19791
dne 19792
mp 13771 13324 19793
intro 19794
gen 19795
mp 2869 13324 19796
intro 19797
dne 19798
mp 13723 13324 19799
intro 19800
gen 19801
mp 2872 13324 19802
intro 19803
dne 19804
mp 6817 13324 19805
intro 19806
gen 19807
mp 2875 13324 19808
intro 19809
dne 19810
mp 5977 13324 19811
intro 19812
gen 19813
mp 2878 13324 19814
intro 19815
dne 19816
mp 5105 13324 19817
intro 19818
gen 19819
mp 2881 13324 19820
intro 19821
dne 19822
mp 4215 13324 19823
intro 19824
gen 19825
mp 2884 13699 19826
intro 19827
dne 19828
intro 19829
mp 2726 13324 13324
intro 19831
intro 19832
mp 2728 13324 19833
intro 19834
dne 19835
mp 2726 19830 19836
intro 19837
mp 2722 13324 13324
intro 19839
intro 19840
mp 2728 13324 19841
intro 19842
dne 19843
mp 2722 19838 19844
intro 19845
mp 2729 13324 13324
intro 19847
intro 19848
mp 2731 13324 19849
intro 19850
dne 19851
mp 2729 19846 19852
intro 19853
mp 2717 13324 13324
intro 19855
intro 19856
mp 2731 13324 19857
intro 19858
dne 19859
mp 2717 19854 19860
intro 19861
mp 2732 19862 13324
mp 3251 13324 19863
intro 19864
mp 2887 13692 19865
intro 19866
dne 19867
intro 19868
intro 19869
intro 19870
intro 19871
intro 19872
intro 19873
intro 19874
intro 19875
intro 19876
intro 19877
intro 19878
intro 19879
intro 19880
intro 19881
intro 19882
intro 19883
intro 19884
intro 19885
intro 19886
intro 19887
intro 19888
intro 19889
gen 19890
gen 19891
gen 19892
gen 19893
gen 19894
gen 19895
gen 19896
gen 19897
gen 19898
gen 19899
gen 19900
gen 19901
gen 19902
gen 19903
gen 19904
gen 19905
gen 19906
gen 19907
mp 3291 13365 19908
intro 19909
= 1328 51
imp 19911 89
all 19912
imp 19913 89
imp 19914 407
* 5 1254
s 19916
+ 19917 1
= 19918 1065
imp 19919 89
all 19920
imp 19921 89
+ 1070 19916
= 148 19923
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
imp 19922 19928
imp 19929 89
imp 1038 19930
imp 1058 19931
all 19932
all 19933
imp 19934 1881
imp 19935 89
imp 19936 89
imp 1053 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
all 19943
imp 19944 89
imp 19945 1991
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
* 1186 1
= 19951 5
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
imp 1997 19956
imp 1521 19957
imp 19958 89
imp 19950 19959
imp 19960 89
imp 19961 89
imp 1989 19962
imp 19963 89
imp 19964 89
imp 19915 19965
imp 19966 89
imp 19967 89
all 19968
imp 19969 89
imp 19914 432
imp 1931 19931
all 19972
all 19973
imp 19974 1950
imp 19975 89
imp 19976 89
imp 1053 19977
imp 19978 89
imp 19979 89
all 19980
imp 19981 89
imp 19982 89
all 19983
imp 19984 89
imp 19985 1963
imp 19986 89
imp 19987 89
all 19988
imp 19989 89
imp 1969 19956
imp 1521 19991
imp 19992 89
imp 19990 19993
imp 19994 89
imp 19995 89
imp 1927 19996
imp 19997 89
imp 19998 89
imp 19971 19999
imp 20000 89
imp 20001 89
all 20002
imp 20003 89
imp 20004 125
imp 19970 20005
imp 1988 432
imp 1961 1991
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 2000
imp 20013 89
imp 20014 89
imp 20007 20015
imp 20016 89
imp 20017 89
imp 1925 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
imp 20023 125
imp 1924 20024
all 20025
spec 20026 1 13324
spec 20006 5 20027
mp 2248 20028 13324
mp 2232 20029 13324
refl 1
law 20031
subst 323 1 5 20030 20032
intro 20033
intro 20034
gen 20035
gen 20036
intro 20037
gen 20038
gen 20039
gen 20040
mp 2256 19910 20041
intro 20042
= 59 1186
imp 20044 89
all 20045
imp 20046 89
= 1 809
imp 307 20048
imp 20047 20049
all 20050
imp 20051 89
imp 2157 20052
imp 20053 89
= 1780 51
imp 20055 89
all 20056
imp 20057 89
imp 20058 407
* 5 1256
s 20060
+ 20061 1
= 20062 1065
imp 20063 89
all 20064
imp 20065 89
+ 1070 20060
= 148 20067
imp 20068 89
all 20069
imp 20070 89
imp 20071 89
imp 20066 20072
imp 20073 89
imp 1038 20074
imp 1058 20075
all 20076
all 20077
imp 20078 1881
imp 20079 89
imp 20080 89
imp 1053 20081
imp 20082 89
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
all 20087
imp 20088 89
imp 20089 3108
imp 20090 89
imp 20091 89
all 20092
imp 20093 89
= 2621 5
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 3114 20099
imp 2609 20100
imp 20101 89
imp 20094 20102
imp 20103 89
imp 20104 89
imp 14441 20105
imp 20106 89
imp 20107 89
imp 20059 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
imp 20058 432
imp 1931 20075
all 20115
all 20116
imp 20117 1950
imp 20118 89
imp 20119 89
imp 1053 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
all 20126
imp 20127 89
imp 20128 1991
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 1997 20099
imp 2609 20134
imp 20135 89
imp 20133 20136
imp 20137 89
imp 20138 89
imp 20007 20139
imp 20140 89
imp 20141 89
imp 20114 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 125
imp 20113 20148
all 20149
all 20150
imp 20089 1894
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 1904 20099
imp 2609 20157
imp 20158 89
imp 20156 20159
imp 20160 89
imp 20161 89
imp 1849 20162
imp 20163 89
imp 20164 89
imp 20059 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
imp 20128 2014
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 2020 20099
imp 2609 20176
imp 20177 89
imp 20175 20178
imp 20179 89
imp 20180 89
imp 2012 20181
imp 20182 89
imp 20183 89
imp 20114 20184
imp 20185 89
imp 20186 89
all 20187
imp 20188 89
imp 20189 125
imp 20170 20190
all 20191
all 20192
= 2042 0
imp 20194 407
* 1054 1186
= 64 20196
imp 20197 89
imp 20089 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 20194 89
imp 20204 20099
imp 2609 20205
imp 20206 89
imp 20203 20207
imp 20208 89
imp 20209 89
imp 20195 20210
imp 20211 89
imp 20212 89
imp 20059 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
* 522 133
= 20219 0
imp 20220 432
* 809 148
= 64 20222
imp 20223 89
imp 20128 20224
imp 20225 89
imp 20226 89
all 20227
imp 20228 89
imp 20220 89
imp 20230 20099
imp 2609 20231
imp 20232 89
imp 20229 20233
imp 20234 89
imp 20235 89
imp 20221 20236
imp 20237 89
imp 20238 89
imp 20114 20239
imp 20240 89
imp 20241 89
all 20242
imp 20243 89
imp 20244 125
imp 20218 20245
all 20246
all 20247
imp 20193 20248
imp 20151 20249
imp 362 20250
imp 413 20251
imp 737 20252
imp 1601 20253
imp 20054 20254
= 1 1186
imp 307 20256
imp 2658 20257
all 20258
imp 20259 89
imp 1521 20260
imp 20261 89
= 1770 51
imp 20263 89
all 20264
imp 20265 89
imp 20266 407
* 5 1214
s 20268
+ 20269 1
= 20270 1065
imp 20271 89
all 20272
imp 20273 89
+ 1070 20268
= 148 20275
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
imp 20274 20280
imp 20281 89
imp 1038 20282
imp 1058 20283
all 20284
all 20285
imp 20286 1881
imp 20287 89
imp 20288 89
imp 1053 20289
imp 20290 89
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
imp 20297 3059
imp 20298 89
imp 20299 89
all 20300
imp 20301 89
= 2667 5
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
imp 3069 20307
imp 3606 20308
imp 20309 89
imp 20302 20310
imp 20311 89
imp 20312 89
imp 3027 20313
imp 20314 89
imp 20315 89
imp 20267 20316
imp 20317 89
imp 20318 89
all 20319
imp 20320 89
imp 20266 432
imp 1931 20283
all 20323
all 20324
imp 20325 1950
imp 20326 89
imp 20327 89
imp 1053 20328
imp 20329 89
imp 20330 89
all 20331
imp 20332 89
imp 20333 89
all 20334
imp 20335 89
imp 20336 1963
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
imp 1969 20307
imp 3606 20342
imp 20343 89
imp 20341 20344
imp 20345 89
imp 20346 89
imp 1927 20347
imp 20348 89
imp 20349 89
imp 20322 20350
imp 20351 89
imp 20352 89
all 20353
imp 20354 89
imp 20355 125
imp 20321 20356
all 20357
all 20358
imp 20297 3108
imp 20360 89
imp 20361 89
all 20362
imp 20363 89
imp 3114 20307
imp 3606 20365
imp 20366 89
imp 20364 20367
imp 20368 89
imp 20369 89
imp 14441 20370
imp 20371 89
imp 20372 89
imp 20267 20373
imp 20374 89
imp 20375 89
all 20376
imp 20377 89
imp 20336 2014
imp 20379 89
imp 20380 89
all 20381
imp 20382 89
imp 2020 20307
imp 3606 20384
imp 20385 89
imp 20383 20386
imp 20387 89
imp 20388 89
imp 2012 20389
imp 20390 89
imp 20391 89
imp 20322 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 125
imp 20378 20398
all 20399
all 20400
= 20196 0
imp 20402 407
* 1220 1054
= 64 20404
imp 20405 89
imp 20297 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20402 89
imp 20412 20307
imp 3606 20413
imp 20414 89
imp 20411 20415
imp 20416 89
imp 20417 89
imp 20403 20418
imp 20419 89
imp 20420 89
imp 20267 20421
imp 20422 89
imp 20423 89
all 20424
imp 20425 89
imp 20336 2069
imp 20427 89
imp 20428 89
all 20429
imp 20430 89
imp 2075 20307
imp 3606 20432
imp 20433 89
imp 20431 20434
imp 20435 89
imp 20436 89
imp 2066 20437
imp 20438 89
imp 20439 89
imp 20322 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 20445 125
imp 20426 20446
all 20447
all 20448
imp 20401 20449
imp 20359 20450
imp 362 20451
imp 437 20452
imp 1601 20453
imp 1597 20454
imp 20262 20455
all 20456
= 1 1054
imp 307 20458
imp 3658 20459
all 20460
imp 20461 89
imp 1903 20462
imp 20463 89
= 4541 51
imp 20465 89
all 20466
imp 20467 89
imp 20468 407
* 5 2415
s 20470
+ 20471 1
= 20472 1065
imp 20473 89
all 20474
imp 20475 89
+ 1070 20470
= 148 20477
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
imp 20476 20482
imp 20483 89
imp 1038 20484
imp 1058 20485
all 20486
all 20487
imp 20488 1881
imp 20489 89
imp 20490 89
imp 1053 20491
imp 20492 89
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
all 20497
imp 20498 89
imp 20499 4147
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
= 2626 5
imp 20505 89
all 20506
imp 20507 89
imp 20508 89
imp 4157 20509
imp 2464 20510
imp 20511 89
imp 20504 20512
imp 20513 89
imp 20514 89
imp 4115 20515
imp 20516 89
imp 20517 89
imp 20469 20518
imp 20519 89
imp 20520 89
all 20521
imp 20522 89
imp 20468 432
imp 1931 20485
all 20525
all 20526
imp 20527 1950
imp 20528 89
imp 20529 89
imp 1053 20530
imp 20531 89
imp 20532 89
all 20533
imp 20534 89
imp 20535 89
all 20536
imp 20537 89
imp 20538 1963
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
imp 1969 20509
imp 2464 20544
imp 20545 89
imp 20543 20546
imp 20547 89
imp 20548 89
imp 1927 20549
imp 20550 89
imp 20551 89
imp 20524 20552
imp 20553 89
imp 20554 89
all 20555
imp 20556 89
imp 20557 125
imp 20523 20558
all 20559
all 20560
imp 20499 1991
imp 20562 89
imp 20563 89
all 20564
imp 20565 89
imp 1997 20509
imp 2464 20567
imp 20568 89
imp 20566 20569
imp 20570 89
imp 20571 89
imp 1989 20572
imp 20573 89
imp 20574 89
imp 20469 20575
imp 20576 89
imp 20577 89
all 20578
imp 20579 89
imp 20538 2014
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
imp 2020 20509
imp 2464 20586
imp 20587 89
imp 20585 20588
imp 20589 89
imp 20590 89
imp 2012 20591
imp 20592 89
imp 20593 89
imp 20524 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
imp 20599 125
imp 20580 20600
all 20601
all 20602
* 1220 522
= 20604 0
imp 20605 407
* 1018 809
= 64 20607
imp 20608 89
imp 20499 20609
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
imp 20605 89
imp 20615 20509
imp 2464 20616
imp 20617 89
imp 20614 20618
imp 20619 89
imp 20620 89
imp 20606 20621
imp 20622 89
imp 20623 89
imp 20469 20624
imp 20625 89
imp 20626 89
all 20627
imp 20628 89
imp 20538 2069
imp 20630 89
imp 20631 89
all 20632
imp 20633 89
imp 2075 20509
imp 2464 20635
imp 20636 89
imp 20634 20637
imp 20638 89
imp 20639 89
imp 2066 20640
imp 20641 89
imp 20642 89
imp 20524 20643
imp 20644 89
imp 20645 89
all 20646
imp 20647 89
imp 20648 125
imp 20629 20649
all 20650
all 20651
imp 20603 20652
imp 20561 20653
imp 362 20654
imp 437 20655
imp 413 20656
imp 1531 20657
imp 20464 20658
all 20659
all 20660
= 5427 51
imp 20662 89
all 20663
imp 20664 89
imp 20665 407
imp 1082 1881
imp 20667 89
imp 20668 89
imp 1053 20669
imp 20670 89
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
imp 20677 1894
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
= 3622 5
imp 20683 89
all 20684
imp 20685 89
imp 20686 89
imp 1904 20687
imp 3493 20688
imp 20689 89
imp 20682 20690
imp 20691 89
imp 20692 89
imp 1849 20693
imp 20694 89
imp 20695 89
imp 20666 20696
imp 20697 89
imp 20698 89
all 20699
imp 20700 89
imp 20665 432
imp 1931 1079
all 20703
all 20704
imp 20705 1950
imp 20706 89
imp 20707 89
imp 1053 20708
imp 20709 89
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
imp 20716 1963
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 1969 20687
imp 3493 20722
imp 20723 89
imp 20721 20724
imp 20725 89
imp 20726 89
imp 1927 20727
imp 20728 89
imp 20729 89
imp 20702 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 20735 125
imp 20701 20736
all 20737
all 20738
imp 20677 1991
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
imp 1997 20687
imp 3493 20745
imp 20746 89
imp 20744 20747
imp 20748 89
imp 20749 89
imp 1989 20750
imp 20751 89
imp 20752 89
imp 20666 20753
imp 20754 89
imp 20755 89
all 20756
imp 20757 89
imp 20716 2014
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 2020 20687
imp 3493 20764
imp 20765 89
imp 20763 20766
imp 20767 89
imp 20768 89
imp 2012 20769
imp 20770 89
imp 20771 89
imp 20702 20772
imp 20773 89
imp 20774 89
all 20775
imp 20776 89
imp 20777 125
imp 20758 20778
all 20779
all 20780
imp 20677 2044
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 2050 20687
imp 3493 20787
imp 20788 89
imp 20786 20789
imp 20790 89
imp 20791 89
imp 2041 20792
imp 20793 89
imp 20794 89
imp 20666 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20716 2069
imp 20801 89
imp 20802 89
all 20803
imp 20804 89
imp 2075 20687
imp 3493 20806
imp 20807 89
imp 20805 20808
imp 20809 89
imp 20810 89
imp 2066 20811
imp 20812 89
imp 20813 89
imp 20702 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 20819 125
imp 20800 20820
all 20821
all 20822
imp 20781 20823
imp 20739 20824
imp 362 20825
imp 437 20826
imp 413 20827
imp 737 20828
imp 2620 20829
all 20830
all 20831
all 20832
spec 2104 148 13324
spec 20833 133 20834
spec 20661 17 20835
spec 20457 5 20836
spec 20255 1 20837
intro 20838
gen 20839
gen 20840
gen 20841
gen 20842
gen 20843
mp 2111 20043 20844
intro 20845
= 190 3678
imp 20847 89
all 20848
imp 20849 89
* 5 1276
s 20851
+ 20852 1
= 20853 1065
imp 20854 89
all 20855
imp 20856 89
+ 1070 20851
= 148 20858
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
imp 20857 20863
imp 20864 89
imp 1038 20865
imp 1058 20866
all 20867
all 20868
imp 20869 1099
imp 20870 89
imp 20871 89
imp 1053 20872
imp 20873 89
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
imp 20880 1139
imp 20881 89
imp 20882 89
all 20883
imp 20884 89
imp 20885 89
all 20886
imp 20887 89
imp 1038 20888
imp 20850 20889
all 20890
all 20891
imp 20892 89
imp 1213 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
all 20899
imp 20900 89
* 51 148
s 20902
= 678 20903
imp 20904 89
all 20905
imp 20906 89
* 1 20903
+ 20908 133
= 522 20909
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
imp 20907 20914
imp 20915 89
= 678 1220
imp 20917 89
all 20918
imp 20919 89
* 370 1186
s 20921
= 190 20922
imp 20923 89
all 20924
imp 20925 89
* 1 20922
+ 20927 17
= 1054 20928
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
imp 20926 20933
imp 20934 89
* 1196 1186
s 20936
= 7 20937
imp 20938 89
all 20939
imp 20940 89
* 1 20937
+ 20942 5
= 1054 20943
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
imp 20941 20948
imp 20949 89
= 190 2416
imp 20951 89
all 20952
imp 20953 89
= 1237 2415
imp 20955 89
all 20956
imp 20957 89
imp 20958 1246
imp 20959 89
imp 20960 89
imp 1236 20961
imp 20962 89
imp 20963 1393
imp 20963 89
imp 20965 1444
imp 20966 89
imp 20964 20967
imp 20968 89
imp 1038 20969
imp 20954 20970
all 20971
all 20972
imp 20973 89
imp 1213 20974
imp 20975 89
imp 20976 89
imp 1212 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
all 20986
imp 20987 89
imp 20988 89
all 20989
imp 20990 89
imp 20950 20991
imp 20935 20992
imp 20920 20993
all 20994
all 20995
all 20996
* 1083 148
s 20998
= 7 20999
imp 21000 89
all 21001
imp 21002 89
* 1 20999
+ 21004 5
= 522 21005
imp 21006 89
all 21007
imp 21008 89
imp 21009 89
imp 21003 21010
imp 21011 89
imp 20850 1493
all 21013
all 21014
imp 21015 89
imp 1492 21016
imp 21017 89
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
imp 21012 21025
imp 21026 89
imp 21027 89
imp 20997 21028
imp 21029 89
imp 21030 89
imp 20916 21031
imp 21032 89
imp 21033 89
imp 20901 21034
imp 21035 89
= 1523 1534
imp 21037 89
all 21038
imp 21039 89
= 1533 1215
imp 21041 89
all 21042
imp 21043 89
* 1019 1256
s 21045
= 1540 21046
imp 21047 89
all 21048
imp 21049 89
* 1 21046
+ 21051 264
= 1214 21052
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 21050 21057
imp 21058 89
imp 21059 1585
imp 21060 89
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
all 21065
imp 21066 89
imp 1605 2555
all 21068
all 21069
imp 21070 1642
imp 21071 89
imp 21072 89
imp 1053 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
imp 1657 2555
all 21082
all 21083
imp 21084 1674
imp 21085 89
imp 21086 89
imp 1053 21087
imp 21088 89
imp 21089 89
all 21090
imp 21091 89
imp 21092 89
all 21093
imp 21094 89
imp 21095 1800
imp 21081 21096
all 21097
all 21098
all 21099
all 21100
imp 21101 89
imp 1601 21102
imp 21103 89
imp 21104 89
imp 1597 21105
imp 21106 89
imp 21067 21107
imp 21044 21108
imp 1531 21109
imp 21040 21110
all 21111
all 21112
all 21113
all 21114
all 21115
all 21116
all 21117
all 21118
imp 1903 21119
imp 21036 21120
= 190 2413
imp 21122 89
all 21123
imp 21124 89
imp 3174 1099
imp 21126 89
imp 21127 89
imp 1053 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21136 1139
imp 21137 89
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
imp 1038 21144
imp 21125 21145
all 21146
all 21147
imp 21148 89
imp 1017 21149
imp 21150 89
imp 21151 89
all 21152
imp 21153 89
imp 21154 89
all 21155
imp 21156 89
* 51 522
s 21158
= 190 21159
imp 21160 89
all 21161
imp 21162 89
* 1 21159
+ 21164 17
= 809 21165
imp 21166 89
all 21167
imp 21168 89
imp 21169 89
imp 21163 21170
imp 21171 89
= 678 1018
imp 21173 89
all 21174
imp 21175 89
* 370 1054
s 21177
= 190 21178
imp 21179 89
all 21180
imp 21181 89
* 1 21178
+ 21183 17
= 1220 21184
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
imp 21182 21189
imp 21190 89
* 1196 1054
s 21192
= 7 21193
imp 21194 89
all 21195
imp 21196 89
* 1 21193
+ 21198 5
= 1220 21199
imp 21200 89
all 21201
imp 21202 89
imp 21203 89
imp 21197 21204
imp 21205 89
= 190 2642
imp 21207 89
all 21208
imp 21209 89
= 1237 1059
imp 21211 89
all 21212
imp 21213 89
imp 21214 1246
imp 21215 89
imp 21216 89
imp 1236 21217
imp 21218 89
imp 21219 1393
imp 21219 89
imp 21221 1444
imp 21222 89
imp 21220 21223
imp 21224 89
imp 1038 21225
imp 21210 21226
all 21227
all 21228
imp 21229 89
imp 1213 21230
imp 21231 89
imp 21232 89
imp 1212 21233
imp 21234 89
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
all 21239
imp 21240 89
imp 21241 89
all 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
imp 21206 21247
imp 21191 21248
imp 21176 21249
all 21250
all 21251
all 21252
* 1532 522
s 21254
= 7 21255
imp 21256 89
all 21257
imp 21258 89
* 1 21255
+ 21260 5
= 809 21261
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
imp 21259 21266
imp 21267 89
imp 21125 1493
all 21269
all 21270
imp 21271 89
imp 1492 21272
imp 21273 89
imp 21274 89
all 21275
imp 21276 89
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
imp 21268 21281
imp 21282 89
imp 21283 89
imp 21253 21284
imp 21285 89
imp 21286 89
imp 21172 21287
imp 21288 89
imp 21289 89
imp 21157 21290
imp 21291 89
= 1523 1215
imp 21293 89
all 21294
imp 21295 89
= 1533 2416
imp 21297 89
all 21298
imp 21299 89
* 1019 1214
s 21301
= 1540 21302
imp 21303 89
all 21304
imp 21305 89
* 1 21302
+ 21307 264
= 2415 21308
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
imp 21306 21313
imp 21314 89
imp 21315 1585
imp 21316 89
imp 21317 89
all 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
imp 1605 3567
all 21324
all 21325
imp 21326 1642
imp 21327 89
imp 21328 89
imp 1053 21329
imp 21330 89
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 1657 3567
all 21338
all 21339
imp 21340 1674
imp 21341 89
imp 21342 89
imp 1053 21343
imp 21344 89
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
all 21349
imp 21350 89
imp 21351 1800
imp 21337 21352
all 21353
all 21354
all 21355
all 21356
imp 21357 89
imp 1601 21358
imp 21359 89
imp 21360 89
imp 1597 21361
imp 21362 89
imp 21323 21363
imp 21300 21364
imp 1531 21365
imp 21296 21366
all 21367
all 21368
all 21369
all 21370
all 21371
all 21372
all 21373
all 21374
imp 2609 21375
imp 21292 21376
all 21377
= 190 1308
imp 21379 89
all 21380
imp 21381 89
imp 4134 1099
imp 21383 89
imp 21384 89
imp 1053 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
imp 21393 1139
imp 21394 89
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
imp 1038 21401
imp 21382 21402
all 21403
all 21404
imp 21405 89
imp 1017 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 21411 89
all 21412
imp 21413 89
= 1186 1168
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
imp 1166 21419
imp 21420 89
= 678 1258
imp 21422 89
all 21423
imp 21424 89
= 1018 1188
imp 21426 89
all 21427
imp 21428 89
imp 21429 89
imp 1185 21430
imp 21431 89
= 1018 1204
imp 21433 89
all 21434
imp 21435 89
imp 21436 89
imp 1202 21437
imp 21438 89
= 190 3642
imp 21440 89
all 21441
imp 21442 89
imp 3736 1246
imp 21444 89
imp 21445 89
imp 1236 21446
imp 21447 89
imp 21448 1393
imp 21448 89
imp 21450 1444
imp 21451 89
imp 21449 21452
imp 21453 89
imp 1038 21454
imp 21443 21455
all 21456
all 21457
imp 21458 89
imp 1213 21459
imp 21460 89
imp 21461 89
imp 1212 21462
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
all 21471
imp 21472 89
imp 21473 89
all 21474
imp 21475 89
imp 21439 21476
imp 21432 21477
imp 21425 21478
all 21479
all 21480
all 21481
* 1522 133
s 21483
= 7 21484
imp 21485 89
all 21486
imp 21487 89
* 1 21484
+ 21489 5
= 1186 21490
imp 21491 89
all 21492
imp 21493 89
imp 21494 89
imp 21488 21495
imp 21496 89
imp 21382 1493
all 21498
all 21499
imp 21500 89
imp 1492 21501
imp 21502 89
imp 21503 89
all 21504
imp 21505 89
imp 21506 89
all 21507
imp 21508 89
imp 21509 89
imp 21497 21510
imp 21511 89
imp 21512 89
imp 21482 21513
imp 21514 89
imp 21515 89
imp 21421 21516
imp 21517 89
imp 21518 89
imp 21414 21519
imp 21520 89
= 1059 1548
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
imp 1546 21526
imp 21527 89
imp 21528 1585
imp 21529 89
imp 21530 89
all 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 1605 3043
all 21537
all 21538
imp 21539 1642
imp 21540 89
imp 21541 89
imp 1053 21542
imp 21543 89
imp 21544 89
all 21545
imp 21546 89
imp 21547 89
all 21548
imp 21549 89
imp 1657 3043
all 21551
all 21552
imp 21553 1674
imp 21554 89
imp 21555 89
imp 1053 21556
imp 21557 89
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
all 21562
imp 21563 89
imp 21564 1800
imp 21550 21565
all 21566
all 21567
all 21568
all 21569
imp 21570 89
imp 1601 21571
imp 21572 89
imp 21573 89
imp 1597 21574
imp 21575 89
imp 21536 21576
imp 2646 21577
imp 1531 21578
imp 13379 21579
all 21580
all 21581
all 21582
all 21583
all 21584
all 21585
all 21586
all 21587
imp 3606 21588
imp 21521 21589
all 21590
all 21591
= 190 1534
imp 21593 89
all 21594
imp 21595 89
imp 5024 1099
imp 21597 89
imp 21598 89
imp 1053 21599
imp 21600 89
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
all 21605
imp 21606 89
imp 21607 1139
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
imp 1038 21615
imp 21596 21616
all 21617
all 21618
imp 21619 89
imp 1017 21620
imp 21621 89
imp 21622 89
all 21623
imp 21624 89
imp 21625 89
all 21626
imp 21627 89
= 678 1254
imp 21629 89
all 21630
imp 21631 89
= 190 4551
imp 21633 89
all 21634
imp 21635 89
= 1237 1283
imp 21637 89
all 21638
imp 21639 89
imp 21640 1246
imp 21641 89
imp 21642 89
imp 1236 21643
imp 21644 89
imp 21645 1393
imp 21645 89
imp 21647 1444
imp 21648 89
imp 21646 21649
imp 21650 89
imp 1038 21651
imp 21636 21652
all 21653
all 21654
imp 21655 89
imp 1213 21656
imp 21657 89
imp 21658 89
imp 1212 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
imp 21664 89
all 21665
imp 21666 89
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 1211 21673
imp 1195 21674
imp 21632 21675
all 21676
all 21677
all 21678
* 1221 133
s 21680
= 7 21681
imp 21682 89
all 21683
imp 21684 89
* 1 21681
+ 21686 5
= 148 21687
imp 21688 89
all 21689
imp 21690 89
imp 21691 89
imp 21685 21692
imp 21693 89
imp 21596 1493
all 21695
all 21696
imp 21697 89
imp 1492 21698
imp 21699 89
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
imp 21694 21707
imp 21708 89
imp 21709 89
imp 21679 21710
imp 21711 89
imp 21712 89
imp 1175 21713
imp 21714 89
imp 21715 89
imp 21628 21716
imp 21717 89
= 1523 2642
imp 21719 89
all 21720
imp 21721 89
= 1533 3642
imp 21723 89
all 21724
imp 21725 89
imp 1605 4009
all 21727
all 21728
imp 21729 1642
imp 21730 89
imp 21731 89
imp 1053 21732
imp 21733 89
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
all 21738
imp 21739 89
imp 1657 4009
all 21741
all 21742
imp 21743 1674
imp 21744 89
imp 21745 89
imp 1053 21746
imp 21747 89
imp 21748 89
all 21749
imp 21750 89
imp 21751 89
all 21752
imp 21753 89
imp 21754 1800
imp 21740 21755
all 21756
all 21757
all 21758
all 21759
imp 21760 89
imp 1601 21761
imp 21762 89
imp 21763 89
imp 1597 21764
imp 21765 89
imp 1593 21766
imp 21726 21767
imp 1531 21768
imp 21722 21769
all 21770
all 21771
all 21772
all 21773
all 21774
all 21775
all 21776
all 21777
imp 2464 21778
imp 21718 21779
all 21780
all 21781
all 21782
imp 5896 1099
imp 21784 89
imp 21785 89
imp 1053 21786
imp 21787 89
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
all 21792
imp 21793 89
imp 21794 1139
imp 21795 89
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
all 21800
imp 21801 89
imp 1038 21802
imp 1219 21803
all 21804
all 21805
imp 21806 89
imp 1017 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
= 190 2734
imp 21816 89
all 21817
imp 21818 89
= 1237 2733
imp 21820 89
all 21821
imp 21822 89
imp 21823 1246
imp 21824 89
imp 21825 89
imp 1236 21826
imp 21827 89
imp 21828 1393
imp 21828 89
imp 21830 1444
imp 21831 89
imp 21829 21832
imp 21833 89
imp 1038 21834
imp 21819 21835
all 21836
all 21837
imp 21838 89
imp 1213 21839
imp 21840 89
imp 21841 89
imp 1212 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
all 21854
imp 21855 89
imp 1211 21856
imp 1195 21857
imp 1179 21858
all 21859
all 21860
all 21861
imp 1219 1493
all 21863
all 21864
imp 21865 89
imp 1492 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
imp 1491 21875
imp 21876 89
imp 21877 89
imp 21862 21878
imp 21879 89
imp 21880 89
imp 1175 21881
imp 21882 89
imp 21883 89
imp 21815 21884
imp 21885 89
= 1533 4551
imp 21887 89
all 21888
imp 21889 89
imp 1605 2278
all 21891
all 21892
imp 21893 1642
imp 21894 89
imp 21895 89
imp 1053 21896
imp 21897 89
imp 21898 89
all 21899
imp 21900 89
imp 21901 89
all 21902
imp 21903 89
imp 1657 2278
all 21905
all 21906
imp 21907 1674
imp 21908 89
imp 21909 89
imp 1053 21910
imp 21911 89
imp 21912 89
all 21913
imp 21914 89
imp 21915 89
all 21916
imp 21917 89
imp 21918 1800
imp 21904 21919
all 21920
all 21921
all 21922
all 21923
imp 21924 89
imp 1601 21925
imp 21926 89
imp 21927 89
imp 1597 21928
imp 21929 89
imp 1593 21930
imp 21890 21931
imp 1531 21932
imp 1527 21933
all 21934
all 21935
all 21936
all 21937
all 21938
all 21939
all 21940
all 21941
imp 3493 21942
imp 21886 21943
all 21944
all 21945
all 21946
all 21947
imp 6740 1099
imp 21949 89
imp 21950 89
imp 1053 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
imp 21959 1139
imp 21960 89
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
all 21965
imp 21966 89
imp 1038 21967
imp 1023 21968
all 21969
all 21970
imp 21971 89
imp 1017 21972
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 21977 89
all 21978
imp 21979 89
imp 21980 1515
imp 21981 89
imp 1605 3312
all 21983
all 21984
imp 21985 1642
imp 21986 89
imp 21987 89
imp 1053 21988
imp 21989 89
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 1657 3312
all 21997
all 21998
imp 21999 1674
imp 22000 89
imp 22001 89
imp 1053 22002
imp 22003 89
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
all 22008
imp 22009 89
imp 22010 1800
imp 21996 22011
all 22012
all 22013
all 22014
all 22015
imp 22016 89
imp 1601 22017
imp 22018 89
imp 22019 89
imp 1597 22020
imp 22021 89
imp 1593 22022
imp 1538 22023
imp 1531 22024
imp 1527 22025
all 22026
all 22027
all 22028
all 22029
all 22030
all 22031
all 22032
all 22033
imp 4437 22034
imp 21982 22035
all 22036
all 22037
all 22038
all 22039
all 22040
spec 1832 809 13324
spec 22041 522 22042
spec 21948 148 22043
spec 21783 133 22044
spec 21592 17 22045
spec 21378 5 22046
spec 21121 1 22047
intro 22048
gen 22049
gen 22050
gen 22051
gen 22052
gen 22053
gen 22054
gen 22055
mp 1841 20846 22056
intro 22057
= 525 148
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
* 148 809
* 22064 1
= 22065 17
imp 22066 89
all 22067
imp 22068 89
= 22065 133
imp 22070 89
all 22071
= 525 5
imp 22073 89
all 22074
imp 22075 89
refl 17
law 22077
subst 408 17 556 13324 22078
* 5 148
* 522 17
= 1 22081
* 1 522
= 525 22083
spec 66 148 13324
spec 22084 5 22085
refl 556
law 22087
subst 22082 556 22080 22086 22088
= 558 17
imp 22090 89
all 22091
imp 22092 89
= 525 133
imp 22094 89
all 22095
imp 22096 89
= 525 169
imp 22098 89
all 22099
imp 22100 89
imp 22097 22101
= 2158 17
imp 22103 89
all 22104
imp 22105 89
= 2158 69
imp 22107 89
all 22108
imp 22109 89
imp 22106 22110
all 22111
spec 877 133 13324
spec 22112 5 22113
spec 22102 148 22114
mp 22093 22115 13324
subst 22076 22080 556 22089 22116
subst 22076 556 17 22079 22117
mp 583 13324 22118
* 522 1186
* 22120 1
= 22121 133
imp 22122 89
all 22123
imp 22124 89
= 19951 17
imp 22126 89
all 22127
* 809 17
= 19951 22129
imp 22130 89
all 22131
imp 22132 89
imp 22128 89
imp 22133 22134
imp 22134 22133
imp 22136 89
imp 22135 22137
imp 20047 306
imp 2658 22139
all 22140
imp 2658 306
imp 322 22142
all 22143
* 1186 133
= 59 22145
imp 22146 89
all 22147
imp 22148 89
imp 22149 305
imp 305 22149
imp 22151 89
imp 22150 22152
imp 22153 89
imp 22144 22154
imp 3658 306
imp 322 22156
all 22157
* 1054 17
= 59 22159
imp 22160 89
all 22161
imp 22162 89
imp 22163 322
imp 322 22163
imp 22165 89
imp 22164 22166
imp 22167 89
imp 22158 22168
all 22169
spec 905 522 13324
spec 22170 5 22171
spec 22155 809 22172
= 1905 1186
imp 22174 89
all 22175
imp 22176 89
mp 20461 13324 13324
intro 22178
intro 22179
mp 20463 13324 22180
intro 22181
dne 22182
spec 20460 1 22183
mp 2658 22184 13324
mp 307 22185 13324
subst 2658 1 1186 22186 13324
mp 22177 13324 22187
intro 22188
dne 22189
intro 22190
intro 22191
gen 22192
mp 22141 22173 22193
mp 22135 13324 13324
intro 22195
intro 22196
mp 22138 22194 22197
intro 22198
dne 22199
= 2158 523
spec 22131 1 13324
= 522 214
imp 22203 89
all 22204
spec 219 148 13324
= 0 148
= 0 1
imp 22208 89
imp 362 22209
spec 210 0 13324
spec 22210 148 22211
mp 1601 22212 13324
refl 148
law 22214
subst 973 148 0 13324 22215
mp 22207 22213 22216
intro 22217
mp 1969 22206 22218
* 1186 5
= 22220 22129
* 22220 214
* 22129 214
= 22222 22223
* 22159 214
* 22145 214
= 22225 22226
= 22159 22145
imp 22227 22228
* 1220 133
* 22230 214
= 22231 242
= 22230 5
imp 22232 22233
all 22234
spec 250 22220 13324
spec 22235 22129 22236
spec 22229 1 22237
* 22159 1
* 22145 1
= 22239 22240
* 22159 809
= 22242 1
* 22120 5
* 22129 522
* 809 1054
* 22246 17
= 22247 1
= 522 1
* 809 133
* 1186 148
= 22251 1
* 809 22081
* 1186 22250
= 22254 1
* 522 809
* 17 22256
* 22145 809
= 1 22258
= 22258 1
* 17 809
* 22261 522
* 133 1186
* 22263 809
= 22264 1
* 17 2039
* 133 2042
= 22267 414
* 1 1186
= 19951 22269
spec 66 809 13324
spec 22270 522 22271
refl 22266
law 22273
subst 22268 2039 22256 22272 22274
* 22263 1
* 133 19951
= 22276 22277
* 556 1
* 148 59
= 22279 22280
all 22281
spec 86 17 13324
spec 22282 809 22283
spec 22278 522 22284
subst 22265 22266 22257 22275 22285
* 1 809
= 22258 22287
spec 22270 17 22271
refl 22245
law 22290
subst 22288 22129 22261 22289 22291
subst 22260 22262 22257 22286 22292
subst 22259 22245 22257 22293 22291
* 809 823
* 133 809
* 1186 22296
= 22297 1
* 1186 414
= 22240 22299
* 1054 5
* 22301 1
* 1054 59
= 22302 22303
all 22304
spec 86 809 13324
spec 22305 17 22306
spec 22300 522 22307
subst 22259 22245 22295 22308 22291
subst 22298 22245 22262 22292 22309
subst 22298 22262 22266 22285 22310
subst 22298 22266 22257 22275 22311
= 22254 19951
= 2158 22287
spec 66 522 13324
spec 22314 17 22315
refl 22253
law 22317
subst 22313 22081 823 22316 22318
subst 22255 22295 22257 22312 22319
subst 22255 22257 22245 22294 22320
= 19951 22254
= 1 22250
refl 22081
law 22324
subst 22323 22081 133 13324 22325
refl 133
law 22327
subst 984 133 22081 22326 22328
subst 22322 22081 133 22329 22318
subst 22252 22253 22245 22321 22330
subst 22249 22250 22245 22331 13324
subst 22248 148 22245 22332 13324
* 5 22120
= 1 22247
* 5 1186
* 522 22336
* 17 1054
* 809 22338
= 22339 1
* 5 522
* 22341 1186
* 22261 1
* 17 2158
= 22343 22344
* 169 1
* 133 59
= 22346 22347
all 22348
spec 86 5 13324
spec 22349 522 22350
spec 22345 1186 22351
* 523 1186
* 22129 1054
* 1 1054
= 22354 22355
spec 22314 5 22315
refl 22353
law 22358
subst 22356 523 22341 22357 22359
= 1 22354
* 22129 1
* 809 70
= 22362 22363
* 22220 1
* 1186 59
= 22365 22366
all 22367
spec 86 522 13324
spec 22368 5 22369
spec 22364 1186 22370
subst 22361 22353 22337 22371 22359
subst 22340 22353 22342 22360 22372
subst 22340 22342 22334 22352 22373
* 522 22220
* 809 22159
= 22376 2158
= 1905 22355
spec 66 1186 13324
spec 22378 5 22379
refl 22375
law 22381
subst 22377 22220 22336 22380 22382
* 22246 1
* 809 1905
= 22384 22385
spec 22368 1186 22369
spec 22386 5 22387
subst 22248 22375 22337 22383 22388
subst 22248 22337 22334 22374 22389
refl 22244
law 22391
subst 22335 22244 22334 22390 22392
* 22336 522
* 22338 809
= 22395 1
* 1186 522
* 5 22397
* 1054 809
* 17 22399
= 22400 70
spec 22378 522 22379
refl 22398
law 22403
subst 22401 22397 22120 22402 22404
* 22338 1
* 17 1905
= 22406 22407
spec 22349 1186 22350
spec 22408 522 22409
subst 22396 22398 22334 22405 22410
= 22242 22287
* 22220 522
refl 22413
law 22414
subst 22412 22220 22336 22380 22415
subst 22243 22394 22334 22411 22416
subst 22243 22334 22244 22393 22417
subst 22243 22244 22245 22333 22418
subst 22241 522 214 13324 22419
mp 22224 22238 22420
mp 22221 13324 22421
intro 22422
gen 22423
mp 22205 22219 22424
intro 22425
dne 22426
mp 22201 22202 22427
intro 22428
mp 22133 22200 22429
= 22384 148
imp 22431 89
all 22432
imp 22433 89
spec 22432 1 13324
* 22246 5
= 22436 1
* 522 19951
* 809 22301
= 22439 1
= 22439 2158
= 1 22301
refl 19951
law 22443
subst 22442 19951 17 13324 22444
subst 408 17 19951 22445 22078
refl 22438
law 22447
subst 22441 19951 17 22446 22448
subst 22440 22081 133 13324 22449
* 1 22120
= 1 22439
* 522 22269
* 5 1054
* 809 22454
= 22455 1
* 22083 1186
* 5 809
* 22458 1
* 5 2158
= 22459 22460
spec 86 1 13324
spec 85 522 22462
spec 22461 1186 22463
* 525 1186
* 809 5
* 22466 1054
= 22467 22355
spec 22314 1 22315
refl 22465
law 22470
subst 22468 525 22083 22469 22471
= 1 22467
* 22466 1
* 809 59
= 22474 22475
spec 22368 1 22369
spec 22476 1186 22477
subst 22473 22465 22453 22478 22471
subst 22456 22465 22457 22472 22479
subst 22456 22457 22451 22464 22480
spec 22378 1 22379
subst 22441 19951 22269 22482 22448
subst 22440 22453 22451 22481 22483
subst 22452 22438 22451 22484 22448
spec 22386 1 22387
subst 22437 22438 22453 22483 22486
subst 22437 22453 22451 22481 22487
subst 22437 22451 22438 22485 22488
subst 22437 22438 133 22450 22489
mp 22122 22435 22490
intro 22491
mp 22434 13324 22492
intro 22493
gen 22494
mp 22128 22430 22495
intro 22496
dne 22497
mp 22125 13324 22498
intro 22499
gen 22500
mp 22072 22119 22501
intro 22502
dne 22503
mp 22069 13324 22504
intro 22505
gen 22506
mp 498 13324 22507
intro 22508
dne 22509
intro 22510
imp 22062 991
imp 991 22062
imp 22513 89
imp 22512 22514
imp 2162 22249
imp 22249 2162
imp 22517 89
imp 22516 22518
imp 22519 89
imp 329 22520
imp 20054 22521
spec 341 148 13324
spec 22522 133 22523
mp 979 22524 13324
mp 990 22525 13324
mp 22512 13324 13324
intro 22527
intro 22528
mp 22515 22526 22529
intro 22530
dne 22531
mp 22062 22532 13324
mp 991 13324 22533
intro 22534
mp 22063 22511 22535
intro 22536
intro 22537
intro 22538
intro 22539
intro 22540
intro 22541
intro 22542
gen 22543
gen 22544
gen 22545
gen 22546
gen 22547
mp 1016 22058 22548
intro 22549
imp 952 89
* 656 17
= 59 22552
imp 22553 89
all 22554
imp 22555 89
imp 22556 322
imp 322 22556
imp 22558 89
imp 22557 22559
= 59 658
imp 22561 89
all 22562
imp 22563 89
imp 22564 306
imp 322 22565
all 22566
= 59 1083
imp 22568 89
all 22569
imp 22570 89
imp 22571 306
imp 322 22572
all 22573
= 59 1477
imp 22575 89
all 22576
imp 22577 89
imp 22578 305
imp 305 22578
imp 22580 89
imp 22579 22581
imp 22582 89
imp 22574 22583
= 59 1532
imp 22585 89
all 22586
imp 22587 89
imp 22588 306
imp 322 22589
all 22590
* 1083 17
= 59 22592
imp 22593 89
all 22594
imp 22595 89
imp 22596 322
imp 322 22596
imp 22598 89
imp 22597 22599
imp 22600 89
imp 22591 22601
all 22602
spec 905 370 13324
spec 22603 5 22604
spec 22584 1 22605
= 70 658
imp 22607 89
all 22608
imp 22609 89
mp 311 13324 13324
intro 22611
intro 22612
mp 313 13324 22613
intro 22614
dne 22615
spec 310 1 22616
mp 322 22617 13324
mp 307 22618 13324
subst 22571 1 5 22619 13324
mp 22610 13324 22620
intro 22621
dne 22622
intro 22623
intro 22624
gen 22625
mp 22567 22606 22626
mp 22557 13324 13324
intro 22628
intro 22629
mp 22560 22627 22630
intro 22631
dne 22632
* 370 5
= 8 658
imp 22635 89
all 22636
imp 22637 89
imp 813 465
imp 329 22639
imp 22638 22640
spec 22641 1 13324
= 149 656
imp 22643 89
all 22644
imp 22645 89
= 25 522
imp 22647 89
all 22648
imp 22649 89
+ 522 1
= 22651 5
imp 22652 89
all 22653
imp 22654 89
imp 22655 129
imp 22650 22656
spec 146 1 13324
spec 145 133 22658
spec 22657 370 22659
mp 917 22660 13324
spec 123 133 13324
mp 22646 22661 22662
mp 940 22642 22663
mp 329 22664 13324
mp 596 22665 13324
subst 333 17 22634 13324 22666
mp 22556 22633 22667
intro 22668
= 7 656
imp 22670 89
all 22671
imp 22672 89
spec 210 1 13324
spec 209 370 22674
spec 196 1 13324
spec 195 133 22676
mp 917 22677 13324
mp 22673 22675 22678
imp 952 953
imp 953 952
imp 22681 89
imp 22680 22682
= 297 656
imp 22684 89
all 22685
imp 22686 89
= 1 656
imp 307 22688
imp 22564 22689
all 22690
imp 22691 89
imp 22687 22692
imp 22693 89
spec 341 1 13324
spec 340 370 22695
mp 329 22696 13324
mp 22694 22697 13324
mp 22680 13324 13324
intro 22699
intro 22700
mp 22683 22698 22701
intro 22702
dne 22703
mp 952 22704 13324
mp 953 22679 22705
intro 22706
mp 22551 22669 22707
intro 22708
intro 22709
intro 22710
gen 22711
intro 22712
intro 22713
intro 22714
gen 22715
gen 22716
gen 22717
gen 22718
mp 968 22550 22719
intro 22720
+ 1039 1
= 22722 17
imp 22723 89
all 22724
imp 22725 89
= 8 1039
imp 22727 89
all 22728
imp 22729 89
* 51 17
= 25 22731
imp 22732 89
all 22733
imp 22734 89
+ 22731 1
= 22736 5
imp 22737 89
all 22738
imp 22739 89
imp 22740 129
imp 22735 22741
spec 145 55 22658
spec 22742 5 22743
= 1 55
spec 131 1 13324
spec 130 55 22746
= 1 1039
spec 56 1 13324
refl 55
law 22750
subst 22748 55 1 22749 22751
mp 22745 22747 22752
mp 22730 22744 22753
+ 169 1
= 22755 17
imp 22756 89
all 22757
imp 22758 89
= 22722 169
imp 22760 89
all 22761
imp 22762 89
= 22736 167
imp 22764 89
all 22765
imp 22766 89
= 168 5
imp 22768 89
all 22769
imp 22770 89
imp 22771 22740
imp 22767 22772
+ 1161 1
= 22774 17
imp 22775 89
all 22776
imp 22777 89
= 22774 5
imp 22779 89
all 22780
imp 22781 89
imp 129 22782
imp 22778 22783
all 22784
spec 146 55 13324
spec 22785 70 22786
spec 22773 5 22787
= 22736 556
imp 22789 89
all 22790
imp 22791 89
imp 129 22792
imp 737 22793
= 22736 523
imp 22795 89
all 22796
imp 22797 89
imp 129 22798
imp 1601 22799
all 22800
= 22736 169
imp 22802 89
all 22803
imp 22804 89
imp 129 22805
imp 413 22806
all 22807
all 22808
spec 178 51 13324
spec 22809 17 22810
spec 22801 1 22811
spec 22794 1 22812
mp 413 22813 13324
spec 107 1 13324
mp 107 22814 22815
mp 22763 22788 22816
= 169 1
imp 22818 22771
spec 131 70 13324
spec 22819 5 22820
refl 5
law 22822
subst 308 5 70 13324 22823
mp 330 22821 22824
mp 22759 22817 22825
mp 22726 22754 22826
intro 22827
intro 22828
gen 22829
gen 22830
gen 22831
mp 936 22721 22832
intro 22833
imp 22209 362
imp 112 22835
spec 231 0 13324
spec 22836 1 22837
spec 112 1 13324
mp 112 22838 22839
= 0 5
spec 22210 5 22211
mp 437 22842 13324
= 414 0
subst 323 1 0 13324 20032
mul0 17
law 22846
subst 22844 0 1 22845 22847
subst 287 70 0 22848 13324
subst 308 5 0 22849 22823
mp 22841 22843 22850
intro 22851
refl 0
law 22853
subst 212 0 1 13324 22854
mp 212 22852 22855
intro 22856
mp 22209 22840 22857
intro 22858
intro 22859
gen 22860
gen 22861
gen 22862
mp 931 22834 22863
intro 22864
imp 813 305
imp 329 22866
imp 917 22867
spec 22868 1 13324
spec 22657 17 22659
mp 917 22870 13324
mp 153 22871 13324
mp 910 22869 22872
mp 329 22873 13324
mp 596 22874 13324
intro 22875
intro 22876
intro 22877
gen 22878
intro 22879
intro 22880
gen 22881
gen 22882
gen 22883
gen 22884
mp 925 22865 22885
intro 22886
imp 837 322
imp 322 837
imp 22889 89
imp 22888 22890
imp 596 306
imp 322 22892
all 22893
* 133 148
= 59 22895
imp 22896 89
all 22897
imp 22898 89
imp 22899 305
imp 305 22899
imp 22901 89
imp 22900 22902
imp 22903 89
imp 22894 22904
= 59 167
imp 22906 89
all 22907
imp 22908 89
imp 22909 465
imp 465 22909
imp 22911 89
imp 22910 22912
imp 22913 89
imp 881 22914
all 22915
spec 893 5 13324
spec 22916 17 22917
spec 22905 1 22918
mp 897 22919 13324
mp 22888 13324 13324
intro 22921
intro 22922
mp 22891 22920 22923
intro 22924
dne 22925
* 5 17
* 1 133
= 414 22928
spec 66 17 13324
spec 22929 5 22930
subst 333 69 22927 22931 13324
mp 837 22926 22932
intro 22933
mp 898 13324 22934
= 1 625
refl 69
law 22937
subst 22936 69 22927 22931 22938
= 70 133
imp 22940 89
all 22941
imp 22942 89
= 70 169
imp 22944 89
all 22945
imp 22946 89
imp 22943 22947
spec 877 1 13324
spec 876 5 22949
spec 22948 17 22950
mp 322 22951 13324
subst 333 22927 69 22939 22952
intro 22953
mp 899 22935 22954
intro 22955
intro 22956
gen 22957
gen 22958
gen 22959
mp 906 22887 22960
intro 22961
* 17 51
spec 53 17 13324
= 59 169
imp 22965 89
all 22966
imp 22967 89
imp 305 858
imp 322 22969
all 22970
imp 22971 89
imp 854 22972
imp 22973 89
imp 22974 89
imp 97 22975
imp 22976 89
= 55 133
imp 22978 89
all 22979
imp 22980 89
imp 465 858
imp 305 22982
all 22983
imp 22984 89
imp 22981 22985
imp 22986 89
imp 22987 89
imp 854 22988
imp 22989 89
= 59 683
imp 22991 89
all 22992
imp 22993 89
* 148 51
= 59 22995
imp 22996 89
all 22997
imp 22998 89
imp 22994 22999
imp 22909 23000
imp 22990 23001
= 55 148
imp 23003 89
all 23004
imp 23005 89
imp 596 858
imp 465 23007
all 23008
imp 23009 89
imp 23006 23010
imp 23011 89
imp 23012 89
imp 22981 23013
imp 23014 89
= 59 22963
imp 23016 89
all 23017
imp 23018 89
imp 832 23019
imp 837 23020
imp 23015 23021
all 23022
imp 596 22639
all 23024
imp 23025 89
imp 804 23026
imp 23027 89
imp 23028 89
imp 808 23029
imp 23030 89
imp 827 837
imp 832 23032
imp 23031 23033
all 23034
all 23035
spec 844 1 13324
spec 843 5 23037
spec 23036 51 23038
spec 23023 17 23039
spec 23002 1 23040
spec 869 1 13324
spec 868 5 23042
mp 881 23043 13324
mp 22977 23041 23044
* 1 17
= 23046 70
spec 22966 17 13324
= 1 169
spec 22929 1 22930
refl 70
law 23051
subst 23049 70 23046 23050 23052
mp 23047 23048 23053
intro 23054
mp 22968 23045 23055
mp 885 23056 13324
subst 333 22963 17 22964 23057
intro 23058
mp 886 13324 23059
= 70 148
imp 23061 89
all 23062
imp 23063 89
= 70 556
imp 23065 89
all 23066
imp 23067 89
imp 23064 23068
spec 876 17 22949
spec 23069 5 23070
mp 305 23071 13324
intro 23072
mp 887 23060 23073
intro 23074
intro 23075
gen 23076
gen 23077
gen 23078
mp 894 22962 23079
intro 23080
= 558 625
imp 23082 89
all 23083
imp 23084 89
* 133 64
= 23086 69
spec 23083 64 13324
* 148 22927
= 23089 1
* 414 5
* 556 17
= 23092 23046
refl 23091
law 23094
subst 23093 414 17 13324 23095
= 1 23092
* 523 1
* 522 59
= 23098 23099
all 23100
spec 86 133 13324
spec 23101 1 23102
spec 22281 5 23103
subst 23097 23091 23086 23104 23095
subst 23090 23091 69 23096 23105
mp 23087 23088 23106
intro 23107
mp 23085 13324 23108
intro 23109
gen 23110
mp 490 13324 23111
intro 23112
dne 23113
intro 23114
gen 23115
gen 23116
gen 23117
mp 878 23081 23118
intro 23119
spec 97 5 13324
mp 854 13324 23121
spec 97 1 13324
mp 97 13324 23123
spec 846 1 13324
spec 335 51 23125
imp 465 879
spec 23127 1 13324
mp 305 23128 13324
mp 322 23129 13324
mp 306 23126 23130
intro 23131
intro 23132
gen 23133
mp 861 23124 23134
intro 23135
mp 864 23122 23136
intro 23137
intro 23138
gen 23139
gen 23140
mp 870 23120 23141
intro 23142
spec 92 5 13324
subst 499 5 1 13324 23144
intro 23145
gen 23146
gen 23147
mp 847 23143 23148
intro 23149
imp 432 89
= 59 22296
imp 23152 89
all 23153
imp 23154 89
= 59 994
imp 23156 89
all 23157
imp 23158 89
* 148 1186
= 59 23160
imp 23161 89
all 23162
imp 23163 89
= 59 22064
imp 23165 89
all 23166
imp 23167 89
imp 23168 322
imp 23164 23169
all 23170
imp 23171 89
imp 23159 23172
imp 23173 89
imp 23174 89
imp 23155 23175
imp 23176 89
imp 23177 89
all 23178
* 522 1054
= 59 23180
imp 23181 89
all 23182
imp 23183 89
imp 23184 466
all 23185
imp 23186 89
imp 322 23187
imp 23188 89
imp 23189 89
imp 23164 23190
imp 23191 89
imp 23192 89
all 23193
imp 23194 89
* 5 133
spec 779 22080 13324
spec 23195 23196 23197
= 70 22895
imp 23199 89
all 23200
imp 23201 89
= 414 994
imp 23203 89
all 23204
imp 23205 89
= 414 22296
imp 23207 89
all 23208
imp 23209 89
mp 23174 13324 13324
intro 23211
intro 23212
mp 23176 13324 23213
intro 23214
dne 23215
mp 23171 13324 13324
intro 23217
intro 23218
mp 23173 23216 23219
intro 23220
dne 23221
spec 23170 17 23222
= 823 823
spec 23208 522 13324
refl 823
law 23226
mp 23224 23225 23227
intro 23228
mp 23210 23223 23229
= 828 828
spec 23204 148 13324
refl 828
law 23233
mp 23231 23232 23234
intro 23235
mp 23206 23230 23236
* 148 522
= 414 23238
imp 23239 89
all 23240
imp 23241 89
= 70 23238
imp 23243 89
all 23244
imp 23245 89
= 558 5
imp 23247 89
all 23248
imp 23249 89
imp 499 23250
imp 583 23251
= 525 17
imp 23253 89
all 23254
imp 23255 89
imp 333 22076
imp 23256 23257
all 23258
spec 784 17 13324
spec 23259 5 23260
spec 23252 22895 23261
= 414 22064
imp 23263 89
all 23264
imp 23265 89
= 414 23160
imp 23267 89
all 23268
imp 23269 89
= 59 22120
imp 23271 89
all 23272
imp 23273 89
imp 23274 305
imp 23184 23275
= 70 22064
imp 23277 89
all 23278
imp 23279 89
all 23276
imp 23281 89
imp 23280 23282
= 70 23160
imp 23284 89
all 23285
imp 23286 89
imp 23283 89
imp 23288 89
imp 23287 23289
mp 23288 13324 13324
intro 23291
intro 23292
mp 23290 13324 23293
intro 23294
dne 23295
mp 23281 13324 13324
intro 23297
intro 23298
mp 23283 23296 23299
intro 23300
dne 23301
spec 23276 17 23302
mp 23270 23303 13324
mp 23266 23304 13324
mp 491 23262 23305
= 59 22256
imp 23307 89
all 23308
imp 23309 89
* 22081 1
= 23311 523
imp 23312 89
all 23313
imp 23314 89
imp 333 23315
= 22362 22466
imp 23317 89
all 23318
imp 23319 89
imp 333 23320
all 23321
spec 793 133 13324
spec 23322 1 23323
spec 23316 148 23324
imp 20047 813
imp 2658 23326
= 525 809
imp 23328 89
all 23329
imp 23330 89
all 23327
imp 23332 89
imp 23331 23333
= 525 1186
imp 23335 89
all 23336
imp 23337 89
imp 23334 89
imp 23339 89
imp 23338 23340
mp 23339 13324 13324
intro 23342
intro 23343
mp 23341 13324 23344
intro 23345
dne 23346
mp 23332 13324 13324
intro 23348
intro 23349
mp 23334 23347 23350
intro 23351
dne 23352
spec 23327 1 23353
= 22279 23160
imp 23355 89
all 23356
imp 23357 89
imp 23315 333
imp 1969 23359
imp 23320 333
imp 1997 23361
all 23362
spec 799 133 13324
spec 23363 1 23364
spec 23360 809 23365
mp 2020 23366 13324
= 1 556
refl 414
law 23369
subst 23368 414 5 13324 23370
mp 23287 13324 13324
intro 23372
intro 23373
mp 23290 13324 23374
intro 23375
dne 23376
subst 23184 5 414 23371 23377
mp 23358 23367 23378
mp 20047 23354 23379
= 22279 22064
imp 23381 89
all 23382
imp 23383 89
spec 23360 522 23365
mp 2020 23385 13324
mp 23280 13324 13324
intro 23387
intro 23388
mp 23283 23296 23389
intro 23390
dne 23391
subst 23274 5 414 23371 23392
mp 23384 23386 23393
mp 813 23380 23394
mp 596 23325 23395
subst 23310 414 5 13324 23396
mp 23246 23306 23397
mp 23242 13324 23398
intro 23399
gen 23400
mp 498 23237 23401
intro 23402
dne 23403
mp 23202 13324 23404
intro 23405
gen 23406
mp 23179 23198 23407
intro 23408
dne 23409
mp 837 13324 23410
intro 23411
= 1 833
= 22928 0
subst 308 5 0 13324 22823
spec 49 17 13324
subst 23414 0 5 23415 23416
refl 22927
law 23418
subst 23413 22927 0 23417 23419
spec 102 1 13324
subst 333 0 22927 23420 23421
mp 837 13324 23422
intro 23423
mp 23151 23412 23424
intro 23425
dne 23426
intro 23427
intro 23428
intro 23429
gen 23430
gen 23431
gen 23432
gen 23433
gen 23434
mp 845 23150 23435
intro 23436
spec 489 1 13324
= 148 214
imp 23439 89
all 23440
spec 219 133 13324
mp 2020 23442 13324
= 169 17
* 169 214
= 23445 241
* 167 214
* 133 214
= 23447 23448
= 167 133
imp 23449 23450
* 20219 214
= 23452 242
= 20219 5
imp 23453 23454
all 23455
spec 250 169 13324
spec 23456 17 23457
spec 23451 1 23458
* 167 1
= 23460 414
* 167 522
= 23462 1
* 683 5
* 2067 17
= 23465 1
spec 22084 17 22085
subst 23466 167 828 23467 13324
* 5 22895
= 1 23465
* 22895 5
* 23238 17
= 23472 1
* 133 22080
* 148 823
= 23475 1
* 23196 148
* 828 1
* 17 558
= 23478 23479
spec 22349 133 22350
spec 23480 148 23481
* 169 148
= 23462 22083
* 1 148
= 558 23485
spec 66 133 13324
spec 23486 5 23487
refl 23483
law 23489
subst 23484 169 23196 23488 23490
= 1 23462
* 148 70
= 23460 23493
spec 23101 5 23102
spec 23494 148 23495
subst 23492 23483 23474 23496 23490
subst 23476 23483 23477 23491 23497
subst 23476 23477 23469 23482 23498
* 133 556
* 148 22081
= 23501 558
refl 23500
law 23503
subst 23502 556 22080 22086 23504
* 23238 1
* 148 525
= 23506 23507
spec 23101 148 23102
spec 23508 5 23509
subst 23473 23500 23474 23505 23510
subst 23473 23474 23469 23499 23511
= 23465 23046
spec 22084 133 22085
refl 23464
law 23515
subst 23513 683 22895 23514 23516
subst 23466 23471 23469 23512 23517
subst 23470 23464 23469 23518 23516
subst 23463 23477 23469 23482 23491
subst 23463 23469 23464 23519 23520
subst 23463 23464 828 23468 23521
subst 23461 148 214 13324 23522
mp 23446 23459 23523
mp 23444 13324 23524
intro 23525
gen 23526
mp 23441 23443 23527
intro 23528
dne 23529
mp 330 23438 23530
intro 23531
mp 491 13324 23532
intro 23533
gen 23534
mp 789 13324 23535
intro 23536
dne 23537
intro 23538
intro 23539
gen 23540
gen 23541
gen 23542
mp 800 23437 23543
intro 23544
* 683 1
= 23546 167
imp 23547 89
all 23548
imp 23549 89
spec 23548 1 13324
= 23464 1
* 133 70
* 148 169
= 23554 558
refl 23553
law 23556
subst 23555 70 5 13324 23557
* 1 833
= 1 23554
= 23554 1
* 133 23046
* 148 23196
= 23563 1
* 1 625
* 5 683
= 23566 59
spec 23486 17 23487
refl 23565
law 23569
subst 23567 625 833 23568 23570
* 22928 17
* 22080 1
* 5 558
= 23573 23574
spec 85 133 22462
spec 23575 17 23576
* 414 17
* 556 133
= 23579 22928
spec 23486 1 23487
refl 23578
law 23582
subst 23580 414 22928 23581 23583
= 1 23579
spec 22281 17 23103
subst 23585 23578 23562 23586 23583
subst 23564 23578 23572 23584 23587
subst 23564 23572 23565 23577 23588
subst 23564 23565 23559 23571 23589
subst 23555 70 23046 23050 23557
subst 23561 23562 23559 23590 23591
subst 23560 23553 23559 23592 23557
* 833 1
= 23471 1
* 17 22928
= 23474 1
* 23046 133
* 23196 1
* 5 414
= 23599 23600
spec 85 17 22462
spec 23601 133 23602
* 70 133
= 23483 23485
refl 23604
law 23606
subst 23605 70 23046 23050 23607
= 1 23483
spec 22282 1 22283
spec 22348 133 23610
subst 23609 23604 23596 23611 23607
subst 23597 23604 23598 23608 23612
subst 23597 23598 23559 23603 23613
* 17 414
= 23500 414
refl 23615
law 23617
subst 23616 414 22928 23581 23618
* 22895 1
* 133 558
= 23620 23621
spec 22282 133 22283
spec 23622 1 23623
subst 23595 23615 23596 23619 23624
subst 23595 23596 23559 23614 23625
= 23464 64
refl 786
law 23628
subst 23627 625 833 23568 23629
subst 23552 23594 23559 23626 23630
subst 23552 23559 23553 23593 23631
subst 23552 23553 169 23558 23632
mp 787 23551 23633
intro 23634
mp 23550 13324 23635
intro 23636
gen 23637
mp 332 13324 23638
intro 23639
dne 23640
intro 23641
gen 23642
gen 23643
gen 23644
mp 794 23545 23645
intro 23646
= 22280 17
spec 22095 59 13324
* 522 69
= 23650 1
* 22081 5
= 23652 1
= 23652 64
refl 22279
law 23655
subst 23654 556 133 13324 23656
subst 23653 414 17 13324 23657
= 1 23652
* 522 70
= 23311 23660
all 22476
spec 86 148 13324
spec 23662 5 23663
spec 23661 1 23664
subst 23659 22279 22280 23665 23656
subst 23651 22279 17 23658 23666
mp 23648 23649 23667
intro 23668
mp 22097 13324 23669
intro 23670
gen 23671
mp 490 13324 23672
intro 23673
dne 23674
mp 22093 13324 23675
intro 23676
gen 23677
mp 490 13324 23678
intro 23679
dne 23680
intro 23681
intro 23682
gen 23683
gen 23684
gen 23685
mp 785 23647 23686
intro 23687
= 25 17
imp 23689 89
all 23690
imp 23691 89
= 134 133
imp 23693 89
all 23694
imp 23695 89
imp 596 466
all 23697
imp 23698 89
imp 322 23699
imp 23700 89
imp 23701 89
imp 465 23702
imp 23703 89
imp 23704 89
all 23705
imp 23706 89
imp 23696 23707
= 25 148
imp 23709 89
all 23710
imp 23711 89
imp 23712 774
all 23713
spec 777 5 13324
spec 23714 5 23715
spec 23708 1 23716
spec 107 5 13324
mp 23692 23717 23718
gen 23719
gen 23720
mp 780 23688 23721
intro 23722
= 25 370
imp 23724 89
all 23725
imp 23726 89
imp 23727 774
all 23728
all 23729
imp 777 23730
all 23731
= 25 0
imp 23733 89
all 23734
imp 23735 89
imp 23736 774
all 23737
all 23738
ind 777
imp 305 348
all 23741
imp 23742 89
imp 92 23743
imp 23744 89
imp 23745 89
imp 322 23746
imp 23747 89
spec 772 1 13324
= 70 17
imp 23750 89
all 23751
imp 23752 89
imp 305 305
imp 322 23754
all 23755
imp 23756 89
imp 23753 23757
imp 23758 89
imp 23759 89
imp 333 23760
imp 23761 89
spec 346 5 13324
mp 23736 23763 13324
subst 308 5 0 23764 22823
spec 356 1 13324
subst 23762 0 5 23765 23766
mp 23748 23749 23767
intro 23768
intro 23769
gen 23770
gen 23771
mp 23739 23740 23772
imp 407 323
= 415 17
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
imp 392 23779
imp 23780 89
imp 413 23781
imp 23782 89
imp 23774 23783
imp 23784 89
imp 23785 89
all 23786
spec 457 1 13324
spec 456 5 23788
imp 761 89
all 23790
imp 23791 89
imp 613 89
all 23793
imp 22650 774
= 25 809
imp 23796 89
all 23797
imp 23798 89
imp 23799 774
all 23800
spec 23801 1 13324
spec 23795 17 23802
spec 460 1 13324
spec 459 133 23804
= 134 656
imp 23806 89
all 23807
imp 23808 89
= 149 5
imp 23810 89
all 23811
imp 23812 89
imp 23813 207
imp 741 23814
= 678 17
imp 23816 89
all 23817
imp 23818 89
= 678 5
imp 23820 89
all 23821
imp 23822 89
imp 129 23823
imp 23819 23824
all 23825
spec 146 214 13324
spec 23826 17 23827
spec 23815 370 23828
mp 23782 13324 13324
intro 23830
intro 23831
mp 23784 13324 23832
intro 23833
dne 23834
= 0 17
imp 23836 89
= 2 133
imp 23838 89
all 23839
imp 23840 89
spec 22836 17 22837
spec 112 17 13324
mp 23841 23842 23843
subst 212 0 17 13324 22854
mp 407 13324 23845
intro 23846
mp 23837 23844 23847
mp 413 23835 23848
mp 392 13324 13324
intro 23850
intro 23851
mp 23780 23849 23852
intro 23853
dne 23854
mp 392 23829 23855
mp 23809 23856 13324
mp 22673 23805 23857
mp 917 23803 23858
imp 813 597
all 23860
imp 23861 89
imp 465 23862
imp 23863 89
imp 23864 89
imp 596 23865
imp 23866 89
imp 23867 89
all 23868
imp 23869 89
spec 23868 1 13324
= 17 133
imp 1926 23872
+ 525 133
= 23874 148
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
imp 682 23879
imp 23880 89
imp 1601 23881
imp 23882 89
imp 23873 23883
imp 23884 89
imp 813 322
imp 465 23886
all 23887
imp 23888 89
imp 596 23889
imp 23890 89
imp 23891 89
imp 305 23892
imp 23893 89
imp 23894 23867
imp 23885 23895
= 5 148
imp 1988 23897
+ 2158 17
= 23899 522
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
imp 2538 23904
imp 23905 89
imp 1597 23906
imp 23907 89
imp 23898 23908
imp 23909 89
imp 20047 322
imp 305 23911
all 23912
imp 23913 89
imp 813 23914
imp 23915 89
imp 23916 89
imp 322 23917
imp 23918 89
imp 20047 23886
all 23920
imp 23921 89
imp 596 23922
imp 23923 89
imp 23924 89
imp 813 23925
imp 23926 89
imp 23919 23927
imp 23910 23928
all 23929
imp 1848 732
+ 19951 17
= 23932 133
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
imp 1931 23937
imp 23938 89
imp 1531 23939
imp 23940 89
imp 23931 23941
imp 23942 89
imp 2658 322
imp 305 23944
all 23945
imp 23946 89
imp 20047 23947
imp 23948 89
imp 23949 89
imp 322 23950
imp 23951 89
imp 2658 475
all 23953
imp 23954 89
imp 305 23955
imp 23956 89
imp 23957 89
imp 20047 23958
imp 23959 89
imp 23952 23960
imp 23943 23961
all 23962
all 23963
spec 766 133 13324
spec 23964 17 23965
spec 23930 5 23966
spec 23896 1 23967
mp 753 23968 13324
mp 613 23969 13324
mp 761 23871 23970
intro 23971
mp 23870 13324 23972
intro 23973
gen 23974
mp 23794 23859 23975
intro 23976
dne 23977
mp 23792 13324 23978
intro 23979
gen 23980
mp 23787 23789 23981
intro 23982
dne 23983
mp 774 13324 23984
intro 23985
subst 23762 0 5 23415 23766
mp 23748 23749 23987
intro 23988
mp 774 13324 23989
intro 23990
mp 23151 23986 23991
intro 23992
dne 23993
intro 23994
gen 23995
gen 23996
intro 23997
gen 23998
mp 23732 23773 23999
mp 778 23723 24000
intro 24001
imp 596 23886
all 24003
imp 24004 89
imp 596 24005
imp 24006 89
imp 24007 89
imp 465 24008
imp 24009 89
imp 24010 23867
imp 813 466
all 24012
imp 24013 89
imp 322 24014
imp 24015 89
imp 24016 89
imp 596 24017
imp 24018 89
imp 305 23886
all 24020
imp 24021 89
imp 596 24022
imp 24023 89
imp 24024 89
imp 322 24025
imp 24026 89
imp 24019 24027
all 24028
spec 486 17 13324
spec 24029 133 24030
spec 24011 1 24031
+ 148 525
= 534 24033
imp 24034 89
all 24035
imp 24036 89
imp 24037 89
all 24038
imp 24039 89
+ 148 22466
+ 522 2158
= 24041 24042
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
imp 23894 24010
imp 24049 24050
+ 522 22220
+ 133 19951
= 24052 24053
imp 24054 89
all 24055
imp 24056 89
imp 24057 89
all 24058
imp 24059 89
imp 596 23911
all 24061
imp 24062 89
imp 813 24063
imp 24064 89
imp 24065 89
imp 465 24066
imp 24067 89
imp 24068 23919
imp 24060 24069
all 24070
+ 148 22301
+ 133 1905
= 24072 24073
imp 24074 89
all 24075
imp 24076 89
imp 24077 89
all 24078
imp 24079 89
imp 465 23944
all 24081
imp 24082 89
imp 20047 24083
imp 24084 89
imp 24085 89
imp 305 24086
imp 24087 89
imp 24088 23952
imp 24080 24089
all 24090
all 24091
spec 618 133 13324
spec 24092 5 24093
spec 24071 17 24094
spec 24051 1 24095
imp 1926 408
+ 525 5
= 24098 148
imp 24099 89
all 24100
imp 24101 89
imp 24102 89
imp 692 24103
imp 24104 89
imp 1601 24105
imp 24106 89
imp 24097 24107
imp 24108 89
+ 17 22466
= 24110 24042
imp 24111 89
all 24112
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
imp 24109 24117
imp 432 984
= 442 522
imp 24120 89
all 24121
imp 24122 89
imp 24123 89
imp 441 24124
imp 24125 89
imp 437 24126
imp 24127 89
imp 24119 24128
imp 24129 89
+ 809 414
= 510 24131
imp 24132 89
all 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
imp 24130 24138
all 24139
spec 729 17 13324
spec 24140 133 24141
spec 24118 5 24142
mp 753 24143 13324
mp 24040 24096 24144
mp 613 24145 13324
mp 605 24032 24146
intro 24147
intro 24148
gen 24149
gen 24150
gen 24151
gen 24152
mp 767 24002 24153
intro 24154
imp 407 212
= 22755 148
imp 24157 89
imp 624 24158
imp 24159 89
imp 24160 89
all 24161
imp 24162 89
imp 413 24163
imp 24164 89
imp 24156 24165
imp 24166 89
imp 24167 89
all 24168
= 393 522
imp 24170 89
imp 392 24171
imp 24172 89
imp 24173 89
all 24174
imp 24175 89
imp 437 24176
imp 24177 89
imp 643 24178
imp 24179 89
imp 24180 89
all 24181
imp 24182 89
spec 651 17 13324
spec 24183 5 24184
+ 522 558
= 557 24186
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
spec 24191 1 13324
+ 5 70
* 17 0
+ 133 24196
= 24195 24197
spec 721 0 13324
= 510 1
+ 169 17
= 24201 1
* 133 0
+ 148 24203
= 1 24204
= 24204 1
+ 133 0
add0 133
law 24208
= 24204 149
refl 24197
law 24211
subst 24210 24196 0 22847 24212
subst 24206 24207 133 24209 24213
subst 24205 24197 133 24214 24212
= 5 133
imp 407 24216
= 190 133
imp 24218 89
all 24219
imp 24220 89
+ 414 17
= 24222 148
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
imp 24221 24227
imp 24228 89
imp 413 24229
imp 24230 89
imp 24217 24231
imp 24232 89
= 168 522
imp 24234 89
imp 692 24235
imp 24236 89
imp 24237 89
all 24238
imp 24239 89
imp 737 24240
imp 24241 89
imp 2012 24242
imp 24243 89
imp 731 984
+ 558 5
= 24246 522
imp 24247 89
all 24248
imp 24249 89
imp 24250 89
imp 624 24251
imp 24252 89
imp 737 24253
imp 24254 89
imp 24245 24255
imp 24256 89
imp 24257 24157
imp 24244 24258
= 7 809
imp 24260 89
all 24261
imp 24262 89
+ 22081 1
= 24264 809
imp 24265 89
imp 24263 24266
imp 24267 89
imp 24268 89
all 24269
imp 24270 89
imp 1601 24271
imp 24272 89
imp 1927 24273
imp 24274 89
imp 1926 973
= 24098 809
imp 24277 89
all 24278
imp 24279 89
imp 24280 89
imp 692 24281
imp 24282 89
imp 1601 24283
imp 24284 89
imp 24276 24285
imp 24286 89
imp 24287 694
imp 24275 24288
all 24289
= 626 1186
imp 24291 89
imp 624 24292
imp 24293 89
imp 24294 89
all 24295
imp 24296 89
imp 413 24297
imp 24298 89
imp 620 24299
imp 24300 89
imp 407 20048
= 415 1186
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
imp 392 24307
imp 24308 89
imp 413 24309
imp 24310 89
imp 24302 24311
imp 24312 89
= 393 809
imp 24313 24314
imp 24301 24315
all 24316
all 24317
spec 717 133 13324
spec 24318 17 24319
spec 24290 1 24320
spec 24259 5 24321
mp 24167 24322 13324
mp 24233 24323 13324
subst 24202 133 24197 24215 24324
+ 23046 5
= 1 24201
= 24201 42
refl 442
law 24329
subst 24328 70 23046 23050 24330
subst 24327 442 24326 24331 24330
+ 5 23046
= 25 42
spec 15 5 13324
spec 24334 23046 24335
= 510 25
refl 24195
law 24338
subst 24337 70 23046 23050 24339
subst 24200 24333 24326 24336 24340
subst 24200 24326 442 24332 24341
subst 24200 442 24197 24325 24342
mp 24198 24199 24343
intro 24344
mp 723 24194 24345
intro 24346
mp 24193 13324 24347
intro 24348
gen 24349
mp 24169 24185 24350
intro 24351
dne 24352
intro 24353
gen 24354
gen 24355
gen 24356
mp 730 24155 24357
intro 24358
+ 683 1
= 24360 522
imp 24361 89
imp 692 24362
imp 24363 89
imp 24364 89
all 24365
imp 24366 89
imp 737 24367
imp 24368 89
imp 2216 24369
imp 24370 89
imp 24257 630
imp 24371 24372
imp 737 24373
imp 24287 697
imp 24275 24375
imp 1601 24376
all 24377
imp 24314 89
imp 392 24379
imp 24380 89
imp 24313 24381
imp 24301 24382
imp 413 24383
all 24384
all 24385
spec 711 133 13324
spec 24386 17 24387
spec 24378 5 24388
spec 24374 1 24389
mp 413 24390 23848
mp 637 24391 13324
mp 426 24392 13324
mp 394 13324 13324
intro 24394
intro 24395
mp 396 24393 24396
intro 24397
dne 24398
mp 394 13324 24399
intro 24400
+ 625 5
= 24402 1
mp 409 13324 13324
intro 24404
intro 24405
mp 425 13324 24406
intro 24407
dne 24408
mp 407 24409 13324
spec 3 1 13324
= 24402 13
= 625 1
* 0 5
spec 49 5 13324
= 625 23046
subst 24416 17 0 13324 22938
subst 24413 24414 0 24415 24417
refl 393
law 24419
subst 24412 69 0 24418 24420
subst 24403 2 1 24411 24421
subst 24403 1 133 24410 24422
mp 394 13324 24423
intro 24424
mp 795 24401 24425
intro 24426
dne 24427
intro 24428
intro 24429
gen 24430
gen 24431
gen 24432
gen 24433
mp 718 24359 24434
intro 24435
mp 634 13324 13324
intro 24437
intro 24438
mp 636 13324 24439
intro 24440
dne 24441
mp 413 24442 13324
= 24402 148
imp 24444 89
imp 741 24445
imp 24446 89
= 742 522
imp 24448 89
all 24449
imp 24450 89
imp 24451 89
imp 741 24452
imp 24453 89
imp 682 24449
imp 24455 89
+ 2067 1
= 24457 809
imp 24458 89
imp 24263 24459
imp 24460 89
= 133 1
imp 732 89
imp 24462 24463
= 190 522
imp 24465 89
all 24466
imp 24467 89
+ 683 5
= 24469 522
imp 24470 89
imp 24468 24471
imp 24472 89
= 678 809
imp 24474 89
all 24475
imp 24476 89
+ 2067 17
= 24478 809
imp 24479 89
imp 24477 24480
imp 24481 89
+ 523 1
= 24483 809
imp 24484 89
imp 24263 24485
imp 24486 89
= 148 5
imp 24488 288
imp 24489 89
imp 24487 24490
imp 24482 24491
= 657 1186
imp 24493 89
all 24494
imp 24495 89
+ 2039 133
= 24497 1186
imp 24498 89
imp 24496 24499
imp 24500 89
= 7 1186
imp 24502 89
all 24503
imp 24504 89
+ 22466 1
= 24506 1186
imp 24507 89
imp 24505 24508
imp 24509 89
= 522 5
imp 24462 89
imp 24511 24512
imp 24513 89
imp 24510 24514
imp 24501 24515
all 24516
+ 2042 17
= 24518 1054
imp 24519 89
imp 1179 24520
imp 24521 89
= 7 1054
imp 24523 89
all 24524
imp 24525 89
+ 22220 1
= 24527 1054
imp 24528 89
imp 24526 24529
imp 24530 89
= 809 5
imp 24532 288
imp 24533 89
imp 24531 24534
imp 24522 24535
all 24536
all 24537
* 1054 133
+ 24539 17
= 24540 1220
imp 24541 89
imp 20920 24542
imp 24543 89
= 7 1220
imp 24545 89
all 24546
imp 24547 89
+ 22301 1
= 24549 1220
imp 24550 89
imp 24548 24551
imp 24552 89
imp 24553 290
imp 24544 24554
all 24555
all 24556
all 24557
= 684 1018
imp 24559 89
imp 682 24560
imp 24561 89
= 693 1018
imp 24563 89
imp 692 24564
imp 24565 89
imp 24566 290
imp 24562 24567
all 24568
all 24569
all 24570
all 24571
spec 704 522 13324
spec 24572 148 24573
spec 24558 133 24574
spec 24538 5 24575
spec 24517 1 24576
spec 24492 17 24577
mp 24473 24578 13324
mp 24456 24579 13324
mp 732 13324 13324
intro 24581
intro 24582
mp 24464 24580 24583
intro 24584
dne 24585
subst 24461 5 17 24586 13324
intro 24587
mp 682 13324 13324
mp 24448 24589 13324
intro 24590
mp 24456 24588 24591
mp 688 13324 24592
intro 24593
gen 24594
mp 24450 13324 24595
intro 24596
dne 24597
intro 24598
mp 24451 13324 13324
intro 24600
intro 24601
mp 24453 13324 24602
intro 24603
dne 24604
mp 24451 24599 24605
intro 24606
mp 741 13324 13324
intro 24608
intro 24609
mp 24453 13324 24610
intro 24611
dne 24612
mp 741 24607 24613
intro 24614
imp 731 23897
imp 737 24454
imp 24617 89
imp 24616 24618
mp 24617 13324 13324
intro 24620
intro 24621
mp 24619 13324 24622
intro 24623
dne 24624
mp 737 24625 13324
mp 24454 24615 24626
intro 24627
mp 627 13324 13324
intro 24629
intro 24630
mp 629 13324 24631
intro 24632
dne 24633
mp 627 24628 24634
intro 24635
mp 624 13324 13324
intro 24637
intro 24638
mp 629 13324 24639
intro 24640
dne 24641
mp 624 24636 24642
intro 24643
mp 630 24644 13324
mp 24447 13324 24645
intro 24646
gen 24647
mp 632 24443 24648
intro 24649
dne 24650
intro 24651
intro 24652
intro 24653
gen 24654
gen 24655
gen 24656
gen 24657
mp 712 24436 24658
intro 24659
spec 363 148 13324
= 358 370
imp 24662 89
all 24663
imp 24664 89
= 358 656
imp 24666 89
all 24667
imp 24668 89
= 657 5
imp 24670 89
all 24671
imp 24672 89
imp 24673 362
imp 24669 24674
imp 129 362
imp 437 24676
all 24677
spec 146 51 13324
spec 24678 189 24679
spec 24675 148 24680
imp 112 368
spec 196 0 13324
spec 24682 17 24683
mp 23841 24684 23843
mp 24665 24681 24685
intro 24589
intro 24687
mp 687 13324 24688
intro 24689
dne 24690
mp 682 24686 24691
mp 1601 24661 24692
= 148 17
imp 286 89
imp 24694 24695
imp 24696 89
= 657 6
imp 24698 89
all 24699
imp 24700 89
* 214 148
+ 24702 133
= 24703 809
imp 24704 89
imp 24701 24705
imp 24706 89
* 214 17
+ 24708 5
= 24709 809
imp 24710 89
imp 194 24711
imp 24712 89
= 134 522
imp 24714 89
all 24715
imp 24716 89
= 22651 133
imp 24718 89
all 24719
imp 24720 89
= 2112 5
imp 24722 89
all 24723
imp 24724 89
= 8 809
imp 24726 89
all 24727
imp 24728 89
imp 24729 22249
imp 24725 24730
spec 235 148 13324
spec 24731 17 24732
= 678 189
imp 24734 89
all 24735
imp 24736 89
* 6 133
+ 24738 17
= 24739 1186
+ 58 148
= 24741 1186
imp 24742 917
imp 24740 24743
imp 24737 24744
= 657 370
imp 24746 89
all 24747
imp 24748 89
* 189 5
+ 24750 133
= 24751 1054
+ 960 522
= 24753 1054
imp 24754 225
imp 24752 24755
imp 24749 24756
all 24757
= 1661 656
imp 24759 89
all 24760
imp 24761 89
+ 22634 148
= 24763 1220
+ 375 17
= 24765 1220
imp 24766 225
imp 24764 24767
imp 24762 24768
all 24769
all 24770
= 664 1018
= 667 1018
imp 24773 225
imp 24772 24774
imp 662 24775
all 24776
all 24777
all 24778
= 664 1258
= 667 1258
imp 24781 225
imp 24780 24782
imp 662 24783
all 24784
all 24785
all 24786
all 24787
spec 676 809 13324
spec 24788 1 24789
spec 24779 5 24790
spec 24771 133 24791
spec 24758 17 24792
spec 24745 148 24793
mp 194 24794 13324
mp 24710 24795 13324
mp 24704 24796 13324
mp 24721 24733 24797
= 1661 189
imp 24799 89
all 24800
imp 24801 89
* 6 522
+ 24803 148
= 24804 1186
+ 58 17
= 24806 1186
imp 24807 24729
imp 24805 24808
imp 24802 24809
= 1626 370
imp 24811 89
all 24812
imp 24813 89
+ 24750 522
= 24815 1054
+ 960 133
= 24817 1054
imp 24818 225
imp 24816 24819
imp 24814 24820
all 24821
= 1533 656
imp 24823 89
all 24824
imp 24825 89
+ 22634 809
= 24827 1220
imp 24828 24767
imp 24826 24829
all 24830
all 24831
spec 24779 133 24790
spec 24832 5 24833
spec 24822 148 24834
spec 24810 17 24835
mp 24701 24836 13324
mp 24704 24837 13324
mp 24710 24838 13324
mp 24717 24798 24839
mp 24694 13324 24840
+ 24702 5
= 24703 24842
+ 1 148
= 24844 42
imp 24845 24694
+ 1 522
= 24847 13
imp 24848 24511
all 24849
spec 46 133 13324
spec 24850 5 24851
spec 24846 24702 24852
= 24804 1
= 1186 1
= 24739 24806
subst 973 148 17 24840 22215
refl 24709
law 24858
subst 24856 17 148 24857 24859
= 1 24739
subst 24861 24709 809 13324 24859
subst 24855 24709 24842 24860 24862
subst 24854 809 24842 24863 13324
mp 24843 24853 24864
mp 286 24841 24865
intro 24866
intro 24867
mp 24710 13324 13324
intro 24869
intro 24870
mp 24712 13324 24871
intro 24872
dne 24873
mp 24710 24868 24874
intro 24875
mp 194 13324 13324
intro 24877
intro 24878
mp 24712 13324 24879
intro 24880
dne 24881
mp 194 24876 24882
intro 24883
+ 22928 17
= 24885 1186
imp 24886 89
imp 23823 24887
imp 24888 89
subst 24889 522 214 13324 13324
mp 24713 24884 24890
intro 24891
mp 24704 13324 13324
intro 24893
intro 24894
mp 24706 13324 24895
intro 24896
dne 24897
mp 24704 24892 24898
intro 24899
mp 24701 13324 13324
intro 24901
intro 24902
mp 24706 13324 24903
intro 24904
dne 24905
mp 24701 24900 24906
intro 24907
= 1661 5
imp 24909 89
all 24910
imp 24911 89
+ 22083 148
= 24913 1186
imp 24914 89
imp 24912 24915
imp 24916 89
subst 24917 522 214 13324 13324
mp 24707 24908 24918
mp 24697 13324 24919
intro 24920
gen 24921
mp 22205 24693 24922
intro 24923
dne 24924
intro 24925
intro 24926
gen 24927
gen 24928
gen 24929
gen 24930
gen 24931
gen 24932
mp 705 24660 24933
intro 24934
* 658 17
+ 24936 148
s 24937
+ 24938 1
= 24939 24937
imp 24940 89
all 24941
imp 24942 89
spec 202 664 13324
+ 1935 133
+ 24945 1
= 24946 24937
imp 24947 89
all 24948
imp 24949 89
= 24939 24945
imp 24951 89
all 24952
imp 24953 89
* 1083 133
+ 24955 522
s 24956
+ 24957 1
+ 22592 148
= 24958 24959
imp 24960 89
all 24961
imp 24962 89
+ 24959 1
= 24964 5
imp 24965 89
all 24966
imp 24967 89
= 24958 5
imp 24969 89
all 24970
imp 24971 89
imp 24968 24972
imp 24963 24973
* 1532 148
+ 24975 809
s 24976
+ 24977 1
= 24978 17
imp 24979 89
all 24980
imp 24981 89
= 24978 5
imp 24983 89
all 24984
imp 24985 89
imp 129 24986
imp 24982 24987
all 24988
s 664
spec 146 24990 13324
spec 24989 667 24991
spec 24974 664 24992
+ 24936 658
+ 24994 1
= 24995 24945
imp 24996 89
all 24997
imp 24998 89
= 24939 24994
imp 25000 89
all 25001
imp 25002 89
+ 24955 1083
= 24958 25004
imp 25005 89
all 25006
imp 25007 89
+ 25004 1
= 25009 5
imp 25010 89
all 25011
imp 25012 89
imp 25013 24972
imp 25008 25014
+ 663 656
spec 24989 25016 24991
spec 25015 667 25017
+ 24936 656
+ 25019 1
= 25020 24994
imp 25021 89
all 25022
imp 25023 89
= 24939 25019
imp 25025 89
all 25026
imp 25027 89
+ 24955 658
= 24958 25029
imp 25030 89
all 25031
imp 25032 89
+ 25029 1
= 25034 5
imp 25035 89
all 25036
imp 25037 89
imp 25038 24972
imp 25033 25039
+ 663 370
spec 24989 25041 24991
spec 25040 25016 25042
= 24990 25041
= 24938 1
imp 25045 24972
spec 131 24990 13324
spec 25046 25041 25047
= 1 25019
addS 663 133
law 25050
refl 25041
law 25052
subst 25049 25041 24990 25051 25053
mp 25044 25048 25054
mp 25028 25043 25055
+ 24936 1
= 25057 24936
imp 25058 89
all 25059
imp 25060 89
+ 24955 1
= 25062 24955
imp 25063 89
all 25064
imp 25065 89
+ 24955 5
= 25034 25067
imp 25068 89
all 25069
imp 25070 89
imp 24912 25071
imp 25066 25072
+ 24975 1
= 25074 24975
imp 25075 89
all 25076
imp 25077 89
+ 24975 17
+ 25079 1
+ 24975 5
= 25080 25081
imp 25082 89
all 25083
imp 25084 89
imp 129 25085
imp 25078 25086
all 25087
* 1522 522
+ 25089 1
= 25090 133
imp 25091 89
all 25092
imp 25093 89
+ 25089 17
+ 25095 1
= 25096 156
imp 25097 89
all 25098
imp 25099 89
imp 129 25100
imp 25094 25101
all 25102
all 25103
spec 165 663 13324
spec 25104 663 25105
spec 25088 370 25106
spec 25073 656 25107
spec 107 663 13324
mp 25061 25108 25109
mp 662 25110 13324
mp 25024 25056 25111
mp 25003 25018 25112
+ 1935 1
= 25114 24945
imp 25115 89
all 25116
imp 25117 89
= 24995 1935
imp 25119 89
all 25120
imp 25121 89
= 25009 22592
imp 25123 89
all 25124
imp 25125 89
+ 22592 1
= 25127 5
imp 25128 89
all 25129
imp 25130 89
imp 25131 25013
imp 25126 25132
+ 24975 1532
+ 25134 1
= 25135 17
imp 25136 89
all 25137
imp 25138 89
= 25135 5
imp 25140 89
all 25141
imp 25142 89
imp 129 25143
imp 25139 25144
all 25145
spec 146 25016 13324
spec 25146 666 25147
spec 25133 667 25148
* 658 189
+ 25150 1
= 25151 1935
imp 25152 89
all 25153
imp 25154 89
= 24995 25150
imp 25156 89
all 25157
imp 25158 89
* 1083 370
= 25009 25160
imp 25161 89
all 25162
imp 25163 89
+ 25160 1
= 25165 5
imp 25166 89
all 25167
imp 25168 89
imp 25169 25013
imp 25164 25170
* 656 6
spec 25146 25172 25147
spec 25171 666 25173
= 25016 25172
= 24994 1
imp 25176 25013
spec 131 25016 13324
spec 25177 25172 25178
= 1 25150
mulS 656 5
law 25181
refl 25172
law 25183
subst 25180 25172 25016 25182 25184
mp 25175 25179 25185
mp 25159 25174 25186
= 1661 658
imp 25188 89
all 25189
imp 25190 89
= 1626 1083
imp 25192 89
all 25193
imp 25194 89
= 25165 1084
imp 25196 89
all 25197
imp 25198 89
imp 23823 25199
imp 25195 25200
= 1533 1532
imp 25202 89
all 25203
imp 25204 89
* 1532 17
+ 25206 1
= 25207 1743
imp 25208 89
all 25209
imp 25210 89
imp 129 25211
imp 25205 25212
all 25213
= 1523 133
imp 25215 89
all 25216
imp 25217 89
* 1522 17
+ 25219 1
= 25220 169
imp 25221 89
all 25222
imp 25223 89
imp 129 25224
imp 25218 25225
all 25226
all 25227
spec 178 656 13324
spec 25228 656 25229
spec 25214 6 25230
spec 25201 1 25231
spec 107 656 13324
mp 25191 25232 25233
mp 207 25234 13324
mp 25155 25187 25235
mp 25122 25149 25236
= 667 667
spec 25116 17 13324
refl 667
law 25240
mp 25238 25239 25241
intro 25242
mp 25118 25237 25243
mp 24999 25113 25244
mp 24954 24993 25245
= 667 664
= 24945 1
imp 25248 24968
spec 131 667 13324
spec 25249 664 25250
= 1 24937
refl 664
law 25253
subst 25252 664 522 13324 25254
subst 25248 522 664 25255 13324
mp 25247 25251 25256
mp 24950 25246 25257
mp 24943 24944 25258
intro 25259
imp 225 89
spec 654 1 13324
spec 653 5 25262
mp 25261 25263 13324
mp 207 25260 25264
intro 25265
dne 25266
intro 25267
intro 25268
intro 25269
gen 25270
gen 25271
gen 25272
gen 25273
gen 25274
gen 25275
mp 677 24935 25276
intro 25277
imp 323 89
spec 231 1 13324
spec 230 5 25280
imp 142 89
imp 25282 910
spec 227 5 13324
spec 25283 1 25284
mp 221 25285 13324
mp 225 25281 25286
imp 287 142
spec 131 5 13324
spec 25288 1 25289
subst 323 1 5 13324 20032
mp 125 25290 25291
mp 129 13324 25292
intro 25293
mp 25279 25287 25294
intro 25295
gen 25296
gen 25297
mp 655 25278 25298
intro 25299
= 393 148
imp 25301 89
imp 392 25302
imp 25303 89
imp 25304 89
all 25305
imp 25306 89
imp 25307 89
all 25308
imp 25309 89
imp 362 25310
spec 405 5 13324
spec 25311 1 25312
mp 212 13324 22855
intro 25314
mp 22209 22840 25315
mp 362 25313 25316
imp 24169 89
imp 731 212
imp 697 89
all 25320
imp 25321 89
imp 737 25322
imp 25323 89
imp 25319 25324
imp 25325 89
imp 25326 89
all 25327
imp 25328 89
spec 25327 5 13324
imp 630 24371
imp 697 24275
all 25332
imp 24381 24301
all 25334
all 25335
spec 641 133 13324
spec 25336 17 25337
spec 25333 5 25338
spec 25331 1 25339
mp 397 25340 13324
mp 637 25330 25341
intro 25342
mp 25329 13324 25343
intro 25344
gen 25345
mp 399 13324 25346
intro 25347
dne 25348
mp 25318 13324 25349
intro 25350
gen 25351
mp 402 25317 25352
intro 25353
dne 25354
mp 650 13324 25355
intro 25356
= 0 0
imp 212 25358
* 5 0
+ 25360 1
= 25361 17
imp 25362 89
imp 441 25363
imp 25364 89
imp 25365 89
all 25366
imp 25367 89
imp 362 25368
imp 25369 89
imp 25359 25370
imp 25371 89
spec 648 0 13324
intro 22854
mp 25359 13324 25374
spec 22210 1 22211
mp 362 25376 13324
mp 22208 25377 22845
intro 25378
dne 25379
intro 25380
mp 25369 25375 25381
intro 25382
mp 25372 25373 25383
intro 25384
mp 650 13324 25385
intro 25386
mp 213 25357 25387
intro 25388
dne 25389
gen 25390
gen 25391
mp 652 25300 25392
intro 25393
spec 22210 17 22211
= 358 189
imp 25396 89
all 25397
imp 25398 89
imp 207 362
imp 25399 25400
spec 24678 214 24679
spec 25401 17 25402
spec 24682 1 24683
mp 112 25404 22839
mp 368 25403 25405
mp 396 13324 23852
intro 25407
dne 25408
mp 392 25406 25409
mp 413 25395 25410
subst 408 17 0 13324 22078
mp 23836 25411 25412
intro 25413
dne 25414
intro 25415
mp 620 13324 25416
spec 631 1 13324
mp 397 25418 13324
intro 25419
intro 25420
mp 634 25417 25421
intro 25422
intro 25423
gen 25424
gen 25425
gen 25426
gen 25427
mp 642 25394 25428
intro 25429
+ 133 69
+ 0 70
= 25431 25432
imp 25433 89
all 25434
imp 25435 89
imp 25436 89
all 25437
imp 25438 89
spec 520 1 13324
spec 519 5 25440
+ 148 69
= 25442 25432
imp 25443 89
all 25444
imp 25445 89
imp 25446 89
all 25447
imp 25448 89
+ 148 70
= 25431 25450
imp 25451 89
all 25452
imp 25453 89
imp 25454 89
all 25455
imp 25456 89
+ 148 169
+ 522 414
= 25458 25459
imp 25460 89
all 25461
imp 25462 89
imp 25463 89
all 25464
imp 25465 89
+ 522 169
+ 17 414
= 25467 25468
imp 25469 89
all 25470
imp 25471 89
imp 25472 89
all 25473
imp 25474 89
= 25458 25468
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
all 25480
imp 25481 89
imp 25475 25482
imp 25466 25483
+ 522 556
= 25485 568
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
all 25490
imp 25491 89
= 25485 559
imp 25493 89
all 25494
imp 25495 89
imp 25496 89
all 25497
imp 25498 89
imp 566 25499
imp 25492 25500
all 25501
spec 554 1 13324
spec 553 5 25503
spec 25502 17 25504
spec 25484 0 25505
+ 133 70
= 25442 25507
imp 25508 89
all 25509
imp 25510 89
imp 25511 89
all 25512
imp 25513 89
= 510 25459
imp 25515 89
all 25516
imp 25517 89
imp 25518 89
all 25519
imp 25520 89
imp 25475 25521
spec 578 1 13324
spec 577 17 25523
spec 25522 5 25524
= 70 522
imp 25526 89
all 25527
imp 25528 89
+ 522 22466
+ 17 2158
= 25530 25531
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
all 25536
imp 25537 89
imp 25538 25475
imp 25529 25539
= 414 809
imp 25541 89
all 25542
imp 25543 89
+ 133 22220
+ 17 19951
= 25545 25546
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
all 25551
imp 25552 89
imp 25553 566
imp 25544 25554
all 25555
spec 588 1 13324
spec 587 133 25557
spec 25556 17 25558
spec 25540 5 25559
mp 602 13324 13324
intro 25561
intro 25562
mp 604 13324 25563
intro 25564
dne 25565
mp 465 13324 13324
intro 25567
intro 25568
mp 601 25566 25569
intro 25570
dne 25571
mp 465 25560 25572
mp 533 25573 13324
mp 25514 25525 25574
mp 25457 25506 25575
spec 591 1 13324
spec 590 17 25577
mp 305 13324 13324
intro 25579
intro 25580
mp 604 13324 25581
intro 25582
dne 25583
mp 305 25578 25584
mp 25449 25576 25585
mp 25439 25441 25586
mp 322 13324 25587
mp 465 13324 25572
imp 596 22866
all 25590
imp 25591 89
imp 25529 25592
imp 25593 89
imp 25594 89
imp 23064 25595
mp 25594 13324 13324
intro 25597
intro 25598
mp 25596 13324 25599
intro 25600
dne 25601
mp 25591 13324 13324
intro 25603
intro 25604
mp 25593 25602 25605
intro 25606
dne 25607
spec 25590 1 25608
+ 522 69
= 25610 25432
imp 25611 89
all 25612
imp 25613 89
imp 25614 89
all 25615
imp 25616 89
spec 519 133 25440
= 25610 25450
imp 25619 89
all 25620
imp 25621 89
imp 25622 89
all 25623
imp 25624 89
+ 809 169
= 25626 25459
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
all 25631
imp 25632 89
= 25626 25468
imp 25634 89
all 25635
imp 25636 89
imp 25637 89
all 25638
imp 25639 89
imp 25475 25640
imp 25633 25641
+ 1186 556
= 25643 568
imp 25644 89
all 25645
imp 25646 89
imp 25647 89
all 25648
imp 25649 89
= 25643 559
imp 25651 89
all 25652
imp 25653 89
imp 25654 89
all 25655
imp 25656 89
imp 566 25657
imp 25650 25658
all 25659
spec 553 133 25503
spec 25660 17 25661
spec 25642 0 25662
+ 522 70
= 25442 25664
imp 25665 89
all 25666
imp 25667 89
imp 25668 89
all 25669
imp 25670 89
spec 25522 133 25524
= 70 809
imp 25673 89
all 25674
imp 25675 89
= 24052 25546
imp 25677 89
all 25678
imp 25679 89
imp 25680 89
all 25681
imp 25682 89
imp 25683 25475
imp 25676 25684
= 414 1186
imp 25686 89
all 25687
imp 25688 89
+ 133 22301
+ 17 1905
= 25690 25691
imp 25692 89
all 25693
imp 25694 89
imp 25695 89
all 25696
imp 25697 89
imp 25698 566
imp 25689 25699
all 25700
spec 587 148 25557
spec 25701 17 25702
spec 25685 133 25703
mp 596 25704 13324
+ 148 2158
= 25530 25706
imp 25707 89
all 25708
imp 25709 89
imp 25710 89
all 25711
imp 25712 89
+ 809 22220
= 25714 25546
imp 25715 89
all 25716
imp 25717 89
imp 25718 89
all 25719
imp 25720 89
+ 17 22220
+ 809 19951
= 25722 25723
imp 25724 89
all 25725
imp 25726 89
imp 25727 89
all 25728
imp 25729 89
imp 25721 25730
+ 17 22301
= 25732 24073
imp 25733 89
all 25734
imp 25735 89
imp 25736 89
all 25737
imp 25738 89
imp 25698 25739
all 25740
spec 578 148 13324
spec 25741 133 25742
spec 25731 17 25743
mp 25713 25744 13324
mp 24049 25705 25745
mp 25671 25672 25746
mp 25625 25663 25747
mp 305 25578 13324
mp 25449 25748 25749
mp 25617 25618 25750
mp 465 25609 25751
mp 596 25752 13324
intro 25753
intro 25754
gen 25755
mp 607 25589 25756
intro 25757
mp 610 25588 25758
intro 25759
intro 25760
intro 25761
gen 25762
gen 25763
gen 25764
gen 25765
mp 619 25430 25766
intro 25767
+ 0 558
= 557 25769
imp 25770 89
all 25771
imp 25772 89
imp 25773 89
all 25774
imp 25775 89
+ 17 24203
= 25777 511
imp 25778 89
all 25779
imp 25780 89
spec 25774 0 13324
+ 5 24196
= 25783 25432
spec 25779 1 13324
= 25777 1
+ 0 169
= 1 25787
= 25787 1
+ 0 23046
spec 3 23046 13324
= 25787 2
refl 25432
law 25793
subst 25792 70 23046 23050 25794
subst 25789 25790 23046 25791 25795
subst 25788 25432 23046 25796 25794
subst 22818 23046 25432 25797 23050
subst 23049 70 5 13324 23052
subst 287 70 25432 25798 25799
+ 5 0
add0 5
law 25802
= 25777 25
refl 25783
law 25805
subst 25804 24196 0 22847 25806
subst 25786 25801 5 25803 25807
subst 25786 5 25432 25800 25808
mp 25784 25785 25809
intro 25810
mp 25781 25782 25811
intro 25812
mp 25776 13324 25813
intro 25814
gen 25815
mp 332 13324 25816
intro 25817
dne 25818
intro 25819
gen 25820
gen 25821
mp 592 25768 25822
intro 25823
+ 133 2158
= 24041 25825
imp 25826 89
all 25827
imp 25828 89
imp 25829 89
all 25830
imp 25831 89
+ 148 19951
= 24052 25833
imp 25834 89
all 25835
imp 25836 89
imp 25837 89
all 25838
imp 25839 89
+ 809 22301
+ 522 1905
= 25841 25842
imp 25843 89
all 25844
imp 25845 89
imp 25846 89
all 25847
imp 25848 89
* 1186 625
+ 522 25850
= 25851 25833
imp 25852 89
all 25853
imp 25854 89
spec 25847 69 13324
* 809 69
+ 148 25857
+ 133 22363
= 25858 25859
spec 25853 70 13324
= 25851 1
* 22129 5
+ 148 25863
* 22145 17
+ 522 25865
= 25866 1
+ 522 22129
= 25868 1
= 24041 1
+ 133 22362
* 22145 5
+ 148 25872
= 25873 1
* 1 22261
+ 25875 133
* 1186 169
+ 148 25877
= 1 25878
= 25878 1
+ 133 25875
= 149 24844
spec 15 133 13324
spec 25882 25875 25883
= 25878 149
= 25877 1
* 809 23046
* 1186 23196
= 25888 1
* 1 22129
* 5 22145
= 25891 59
refl 25890
law 25893
subst 25892 22129 22261 22289 25894
* 22287 17
* 22336 1
* 5 19951
= 25897 25898
spec 85 809 22462
spec 25899 17 25900
* 2158 17
* 22220 133
= 25903 22928
spec 22270 1 22271
refl 25902
law 25906
subst 25904 2158 22287 25905 25907
= 1 25903
spec 22305 1 22306
spec 22367 17 25910
subst 25909 25902 25887 25911 25907
subst 25889 25902 25896 25908 25912
subst 25889 25896 25890 25901 25913
subst 25889 25890 25875 25895 25914
= 25877 19951
refl 22363
law 25917
subst 25916 70 23046 23050 25918
subst 25886 25887 25875 25915 25919
refl 25859
law 25921
subst 25885 22363 25875 25920 25922
subst 25880 25881 25876 25884 25923
subst 25879 25859 25876 25924 25922
= 25873 149
= 25872 1
* 22263 5
= 25928 1
* 17 22287
* 133 22336
= 25931 1
* 23046 809
spec 23601 809 23602
* 70 809
* 169 1186
= 25936 22269
refl 25935
law 25938
subst 25937 70 23046 23050 25939
= 1 25936
spec 22348 809 23610
subst 25941 25935 25930 25942 25939
subst 25932 25935 25933 25940 25943
subst 25932 25933 25875 25934 25944
* 133 22220
= 25946 414
refl 22344
law 25948
subst 25947 2158 22287 25905 25949
spec 22278 1 22284
subst 25929 22344 25930 25950 25951
subst 25929 25930 25875 25945 25952
= 25872 64
refl 22362
law 25955
subst 25954 22129 22261 22289 25956
subst 25927 22343 25875 25953 25957
refl 25871
law 25959
subst 25926 22362 25875 25958 25960
subst 25874 25881 25876 25884 25961
subst 25874 25876 25859 25925 25962
+ 148 64
= 24041 25964
= 1 22145
refl 22129
law 25967
subst 25966 22129 522 13324 25968
refl 526
law 25970
subst 25965 522 22129 25969 25971
subst 25870 25871 25859 25963 25972
subst 25869 526 25859 25973 13324
+ 522 23046
= 25866 25975
refl 25864
law 25977
subst 25976 22129 522 13324 25978
subst 25867 524 25859 25974 25979
* 5 22261
+ 25981 148
= 1 25866
+ 148 25981
= 22651 24847
spec 15 148 13324
spec 25985 25981 25986
= 25866 22651
= 25865 1
* 22261 5
* 22263 17
= 25991 1
* 17 22458
* 17 1186
* 133 25994
= 25995 1
* 22927 809
= 23594 23615
spec 22349 17 22350
spec 25998 809 25999
* 69 809
* 625 1186
= 26002 22269
refl 26001
law 26004
subst 26003 69 22927 22931 26005
= 1 26002
= 786 23553
spec 22282 5 22283
spec 26008 809 26009
subst 26007 26001 25993 26010 26005
subst 25996 26001 25997 26006 26011
subst 25996 25997 25981 26000 26012
* 17 22466
* 1186 17
* 133 26015
= 26016 414
spec 22270 5 22271
refl 26014
law 26019
subst 26017 22466 22458 26018 26020
spec 22278 5 22284
subst 25992 26014 25993 26021 26022
subst 25992 25993 25981 26013 26023
= 25865 23046
refl 25863
law 26026
subst 26025 22129 22261 22289 26027
subst 25989 25990 25981 26024 26028
subst 25988 25863 25981 26029 25978
subst 25867 25984 25982 25987 26030
subst 25983 25864 25982 26031 25978
= 25851 22651
= 25850 1
* 809 22927
* 1186 833
= 26036 1
* 5 22129
* 17 22145
= 26039 70
refl 26038
law 26041
subst 26040 22129 22261 22289 26042
* 22458 17
* 25994 1
* 17 19951
= 26045 26046
spec 22349 809 22350
spec 26047 17 26048
* 22466 17
* 26015 133
= 26051 22928
refl 26050
law 26053
subst 26052 22466 22458 26018 26054
= 1 26051
* 26015 1
* 1186 70
= 26057 26058
spec 22305 5 22306
spec 26059 17 26060
subst 26056 26050 26035 26061 26054
subst 26037 26050 26044 26055 26062
subst 26037 26044 26038 26049 26063
subst 26037 26038 25981 26043 26064
= 25850 19951
refl 25857
law 26067
subst 26066 69 22927 22931 26068
subst 26034 26035 25981 26065 26069
refl 25858
law 26071
subst 26033 25857 25981 26070 26072
subst 25862 25984 25982 25987 26073
subst 25862 25982 25864 26032 26074
subst 25862 25864 25859 25980 26075
mp 25860 25861 26076
intro 26077
mp 25855 25856 26078
intro 26079
mp 25849 13324 26080
intro 26081
gen 26082
mp 529 13324 26083
intro 26084
dne 26085
mp 25840 13324 26086
intro 26087
gen 26088
mp 532 13324 26089
intro 26090
dne 26091
mp 25832 13324 26092
intro 26093
gen 26094
mp 582 13324 26095
intro 26096
dne 26097
intro 26098
intro 26099
gen 26100
gen 26101
gen 26102
gen 26103
mp 589 25824 26104
intro 26105
spec 24047 1 13324
= 559 557
spec 24035 5 13324
+ 148 22081
= 1 26110
refl 557
law 26112
subst 26111 557 559 13324 26113
mp 26108 26109 26114
intro 26115
mp 24037 26107 26116
intro 26117
mp 24049 13324 26118
intro 26119
gen 26120
mp 562 13324 26121
intro 26122
dne 26123
mp 24040 13324 26124
intro 26125
gen 26126
mp 565 13324 26127
intro 26128
dne 26129
intro 26130
gen 26131
gen 26132
gen 26133
mp 579 26106 26134
intro 26135
= 25530 25825
imp 26137 89
all 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
= 25714 25833
imp 26144 89
all 26145
imp 26146 89
imp 26147 89
all 26148
imp 26149 89
+ 1186 22301
= 26151 25842
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
all 26156
imp 26157 89
+ 1054 1785
+ 809 2621
= 26159 26160
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
all 26165
imp 26166 89
* 1054 154
+ 1186 26168
= 26169 25842
imp 26170 89
all 26171
imp 26172 89
spec 26165 156 13324
* 1186 156
+ 809 26175
* 1186 25
+ 148 26177
= 26176 26178
spec 26171 25 13324
= 26169 1
+ 809 22145
+ 26182 22220
* 1054 148
+ 1186 26184
+ 26185 22159
= 26186 1
+ 522 26015
+ 26188 22220
+ 809 24539
+ 26190 22159
= 26191 1
+ 24052 26015
+ 809 22159
+ 26194 24539
= 26195 1
+ 25833 26015
+ 522 22301
+ 26198 24539
= 26199 1
+ 25994 148
+ 22269 26201
* 1054 156
+ 522 26203
= 1 26204
= 26204 1
+ 22269 25994
+ 148 26207
* 133 1054
+ 22454 26209
+ 522 26210
= 26211 1
+ 148 25994
+ 22269 26213
+ 522 26209
+ 22454 26215
+ 22454 1
= 26216 26217
spec 25985 25994 25986
refl 26214
law 26220
subst 26218 26213 26201 26219 26221
+ 522 26217
+ 22454 22651
= 26223 26224
+ 809 8
+ 5 2112
= 26226 26227
all 26228
spec 34 148 13324
spec 26229 22269 26230
spec 26225 25994 26231
subst 26212 26214 26202 26222 26232
= 26204 22651
= 26203 1
* 1186 42
+ 5 133
* 1054 26237
= 26238 1
+ 19951 26015
+ 22301 24539
= 26241 1
+ 22269 26015
+ 22454 24539
= 26244 26217
spec 22378 17 22379
refl 26243
law 26247
subst 26245 26015 25994 26246 26248
+ 1 24539
= 26241 26250
refl 26240
law 26252
subst 26251 19951 22269 22482 26253
subst 26242 26243 26207 26249 26254
* 1054 8
+ 22301 1905
= 26256 26257
* 1220 8
+ 1785 2621
= 26259 26260
all 26261
spec 74 1186 13324
spec 26262 1 26263
spec 26258 17 26264
subst 26239 26240 26207 26255 26265
= 26203 1905
+ 1 133
= 134 26268
spec 15 17 13324
spec 26269 1 26270
refl 26177
law 26272
subst 26267 25 42 26271 26273
subst 26235 26236 26207 26266 26274
refl 26178
law 26276
subst 26234 26177 26207 26275 26277
subst 26206 26208 26202 26233 26278
subst 26205 26178 26202 26279 26277
+ 22269 148
+ 26281 25994
+ 22454 522
+ 26283 26209
= 26284 1
+ 26283 1
= 26286 26224
* 17 1220
+ 26288 5
+ 26289 1
+ 26288 8
= 26290 26291
all 26292
spec 23 22269 13324
spec 26293 148 26294
spec 26287 25994 26295
subst 26285 26214 26202 26222 26296
+ 26281 26015
+ 26283 24539
= 26299 26286
refl 26298
law 26301
subst 26300 26015 25994 26246 26302
= 26199 26250
= 26198 1
+ 148 22269
spec 25985 22269 25986
= 26198 22651
refl 25833
law 26309
subst 26308 19951 22269 22482 26310
subst 26305 26306 26281 26307 26311
refl 26197
law 26313
subst 26304 25833 26281 26312 26314
subst 26200 26298 26282 26303 26315
subst 26200 26282 26202 26297 26316
subst 26200 26202 26178 26280 26317
= 26195 26250
refl 26193
law 26320
subst 26319 24052 25833 13324 26321
subst 26196 26197 26178 26318 26322
+ 25994 522
+ 22336 26324
= 1 26195
+ 22336 522
+ 26327 25994
+ 22338 809
+ 26329 26209
= 26330 1
+ 522 25994
+ 22336 26332
+ 809 26209
+ 22338 26334
+ 22338 1
= 26335 26336
+ 1 809
= 2112 26338
spec 15 522 13324
spec 26339 25994 26340
refl 26333
law 26342
subst 26337 26332 26324 26341 26343
+ 26329 1
+ 22338 2112
= 26345 26346
* 133 1220
+ 26348 5
+ 26349 1
+ 26348 8
= 26350 26351
all 26352
spec 23 22336 13324
spec 26353 522 26354
spec 26347 25994 26355
subst 26331 26333 26325 26344 26356
+ 26327 26015
+ 26329 24539
= 26359 26345
refl 26358
law 26361
subst 26360 26015 25994 26246 26362
= 26194 1
+ 522 22336
spec 26339 22336 26340
= 26194 2112
refl 24052
law 26368
subst 26367 22220 22336 22380 26369
subst 26364 26365 26327 26366 26370
subst 26319 24052 26327 26371 26321
subst 26196 26358 26328 26363 26372
subst 26196 26328 26325 26357 26373
subst 26326 26193 26325 26374 26321
+ 26324 22336
+ 26209 809
+ 26377 22338
= 26378 1
+ 25994 26327
+ 26209 26336
+ 26209 1
+ 22338 26382
= 26381 26383
* 148 1220
+ 26385 8
+ 26385 1
+ 5 26387
= 26386 26388
all 26389
spec 34 25994 13324
spec 26390 22336 26391
spec 26384 522 26392
+ 25994 26365
+ 809 22338
+ 26209 26395
= 26396 26382
refl 26394
law 26398
subst 26397 26365 26327 26366 26399
+ 26377 1
+ 26209 2112
= 26401 26402
+ 26385 5
+ 26404 1
= 26405 26386
all 26406
spec 23 25994 13324
spec 26407 522 26408
spec 26403 22336 26409
subst 26379 26394 26380 26400 26410
subst 26379 26380 26325 26393 26411
+ 26324 22220
+ 26377 22159
= 26414 26401
refl 26413
law 26416
subst 26415 22220 22336 22380 26417
+ 1 22159
= 26191 26419
= 26190 1
= 26190 2112
refl 26188
law 26423
subst 26422 26015 25994 26246 26424
subst 26421 26332 26324 26341 26425
refl 26189
law 26427
subst 26420 26188 26324 26426 26428
subst 26192 26413 26376 26418 26429
subst 26192 26376 26325 26412 26430
subst 26192 26325 26193 26375 26431
subst 26192 26193 26178 26323 26432
= 26186 26419
refl 26183
law 26435
subst 26434 26182 26188 13324 26436
subst 26187 26189 26178 26433 26437
+ 22263 809
+ 22336 26439
= 1 26186
+ 26439 22336
* 148 1054
+ 26443 1186
+ 26444 22338
= 26445 1
+ 22336 809
+ 22263 26447
+ 26443 26336
+ 26443 1
+ 22338 26450
= 26449 26451
* 522 1220
+ 26453 8
+ 26453 1
+ 5 26455
= 26454 26456
all 26457
spec 34 22263 13324
spec 26458 22336 26459
spec 26452 809 26460
+ 809 22336
+ 22263 26462
+ 1186 22338
+ 26443 26464
= 26465 26450
+ 1 1186
= 1328 26467
spec 15 809 13324
spec 26468 22336 26469
refl 26463
law 26471
subst 26466 26462 26447 26470 26472
+ 26444 1
+ 26443 1328
= 26474 26475
+ 26453 5
+ 26477 1
= 26478 26454
all 26479
spec 23 22263 13324
spec 26480 809 26481
spec 26476 22336 26482
subst 26446 26463 26448 26473 26483
subst 26446 26448 26440 26461 26484
+ 26439 22220
+ 26444 22159
= 26487 26474
refl 26486
law 26489
subst 26488 22220 22336 22380 26490
= 26185 1
+ 809 22263
spec 26468 22263 26469
= 26185 1328
spec 22378 133 22379
refl 26182
law 26497
subst 26495 22145 22263 26496 26498
subst 26492 26493 26439 26494 26499
subst 26434 26182 26439 26500 26436
subst 26187 26486 26442 26491 26501
subst 26187 26442 26440 26485 26502
subst 26441 26183 26440 26503 26436
+ 22336 22263
+ 809 26505
+ 22338 26443
+ 1186 26507
= 26508 1
+ 22336 26493
+ 1186 26443
+ 22338 26511
= 26512 26336
refl 26510
law 26514
subst 26513 26493 26439 26494 26515
+ 1186 26336
+ 22338 1328
= 26517 26518
+ 1054 8
+ 5 1842
= 26520 26521
all 26522
spec 34 809 13324
spec 26523 22336 26524
spec 26519 22263 26525
subst 26509 26510 26440 26516 26526
= 26169 1328
= 26168 1
* 1186 26237
+ 17 148
* 1054 26531
= 26532 1
+ 22220 22145
+ 22159 26184
= 26535 1
+ 22336 22145
+ 22338 26184
= 26538 26336
refl 26537
law 26540
subst 26539 22145 22263 26496 26541
+ 1 26184
= 26535 26543
refl 26534
law 26545
subst 26544 22220 22336 22380 26546
subst 26536 26537 26505 26542 26547
* 1054 25
+ 22159 1905
= 26549 26550
spec 26262 5 26263
spec 26551 133 26552
subst 26533 26534 26505 26548 26553
= 26168 1905
spec 25882 5 25883
refl 26175
law 26557
subst 26555 156 26237 26556 26558
subst 26529 26530 26505 26554 26559
refl 26176
law 26561
subst 26528 26175 26505 26560 26562
subst 26181 26506 26440 26527 26563
subst 26181 26440 26183 26504 26564
subst 26181 26183 26178 26438 26565
mp 26179 26180 26566
intro 26567
mp 26173 26174 26568
intro 26569
mp 26167 13324 26570
intro 26571
gen 26572
mp 25836 13324 26573
intro 26574
dne 26575
mp 26158 13324 26576
intro 26577
gen 26578
mp 25839 13324 26579
intro 26580
dne 26581
mp 26150 13324 26582
intro 26583
gen 26584
mp 529 13324 26585
intro 26586
dne 26587
mp 26143 13324 26588
intro 26589
gen 26590
mp 532 13324 26591
intro 26592
dne 26593
intro 26594
intro 26595
gen 26596
gen 26597
gen 26598
gen 26599
mp 555 26136 26600
intro 26601
+ 133 167
= 558 26603
imp 26604 89
all 26605
imp 26606 89
= 558 167
imp 26608 89
all 26609
imp 26610 89
+ 148 5
= 525 26612
imp 26613 89
all 26614
imp 26615 89
imp 26616 22062
imp 22076 26617
= 2158 18
imp 26619 89
all 26620
imp 26621 89
imp 26622 22106
imp 2162 26623
all 26624
spec 508 133 13324
spec 26625 17 26626
spec 26618 169 26627
= 169 169
spec 26609 5 13324
refl 169
law 26631
mp 26629 26630 26632
intro 26633
mp 26611 26628 26634
= 414 510
spec 26605 1 13324
= 556 1
= 1 26603
refl 510
law 26640
subst 26639 510 511 13324 26641
+ 0 556
= 1 26643
= 26643 1
+ 0 22928
spec 3 22928 13324
= 26643 2
refl 511
law 26649
subst 26648 414 22928 23581 26650
subst 26645 26646 22928 26647 26651
subst 26644 511 22928 26652 26650
subst 26638 22928 511 26653 23581
subst 26638 511 510 26642 26654
mp 26636 26637 26655
intro 26656
mp 26607 26635 26657
mp 583 13324 26658
intro 26659
gen 26660
mp 514 13324 26661
intro 26662
dne 26663
mp 491 13324 26664
intro 26665
gen 26666
mp 517 13324 26667
intro 26668
dne 26669
intro 26670
gen 26671
gen 26672
mp 521 26602 26673
intro 26674
+ 5 17
= 414 26676
imp 26677 89
all 26678
imp 26679 89
= 558 18
imp 26681 89
all 26682
imp 26683 89
imp 26684 23250
imp 22093 26685
= 525 18
imp 26687 89
all 26688
imp 26689 89
imp 26690 22076
imp 23256 26691
all 26692
spec 503 17 13324
spec 26693 1 26694
spec 26686 5 26695
mp 499 26696 13324
spec 24334 1 24335
subst 23250 8 13 26698 13324
mp 26680 26697 26699
intro 26700
intro 26701
gen 26702
gen 26703
gen 26704
mp 509 26675 26705
intro 26706
= 558 274
imp 26708 89
all 26709
+ 252 1
= 26711 148
imp 26712 89
all 26713
imp 26714 89
spec 102 148 13324
subst 2162 0 17 25412 26716
intro 26717
= 134 0
imp 26719 89
all 26720
imp 26721 89
spec 346 17 13324
+ 133 148
+ 26724 1
+ 0 148
= 26725 26726
imp 26727 89
all 26728
imp 26729 89
+ 26612 1
+ 0 5
= 26731 26732
imp 26733 89
all 26734
imp 26735 89
= 149 0
imp 26737 89
all 26738
imp 26739 89
imp 26736 26740
+ 522 5
+ 26742 1
= 26743 18
imp 26744 89
all 26745
imp 26746 89
= 22651 17
imp 26748 89
all 26749
imp 26750 89
imp 26747 26751
all 26752
spec 187 17 13324
spec 26753 0 26754
spec 26741 133 26755
= 26711 26726
imp 26757 89
all 26758
imp 26759 89
= 26725 252
imp 26761 89
all 26762
imp 26763 89
+ 148 522
+ 26765 1
+ 522 148
= 26766 26767
imp 26768 89
all 26769
imp 26770 89
+ 26767 1
= 26772 5
imp 26773 89
all 26774
imp 26775 89
= 26766 5
imp 26777 89
all 26778
imp 26779 89
imp 26776 26780
imp 26771 26781
+ 0 133
+ 522 809
+ 26784 1
= 26785 17
imp 26786 89
all 26787
imp 26788 89
= 26785 5
imp 26790 89
all 26791
imp 26792 89
imp 129 26793
imp 26789 26794
all 26795
+ 17 133
spec 146 26797 13324
spec 26796 274 26798
spec 26782 26783 26799
= 26797 274
= 26724 1
imp 26802 26780
spec 131 26797 13324
spec 26803 274 26804
= 1 252
spec 25882 17 25883
refl 274
law 26808
subst 26806 274 26797 26807 26809
mp 26801 26805 26810
mp 26764 26800 26811
= 149 26726
imp 26813 89
all 26814
imp 26815 89
= 26772 522
imp 26817 89
all 26818
imp 26819 89
imp 22655 26776
imp 26820 26821
+ 809 522
+ 26823 1
= 26824 17
imp 26825 89
all 26826
imp 26827 89
= 26824 5
imp 26829 89
all 26830
imp 26831 89
imp 129 26832
imp 26828 26833
all 26834
spec 146 274 13324
spec 26835 133 26836
spec 26822 26783 26837
mp 26715 26838 13324
= 133 26783
= 148 1
imp 26841 22655
spec 131 133 13324
spec 26842 26783 26843
= 1 26726
spec 3 133 13324
refl 26783
law 26847
subst 26845 26783 133 26846 26848
mp 26840 26844 26849
mp 26816 26839 26850
mp 26760 26812 26851
mp 26730 26756 26852
mp 26722 26723 26853
mp 407 26718 26854
intro 26855
= 24483 148
imp 26857 89
all 26858
imp 26859 89
= 26711 523
imp 26861 89
all 26862
imp 26863 89
= 26772 22129
imp 26865 89
all 26866
imp 26867 89
+ 22129 1
= 26869 5
imp 26870 89
all 26871
imp 26872 89
imp 26873 26776
imp 26868 26874
spec 26835 558 26836
spec 26875 133 26876
= 274 558
= 252 1
imp 26879 26776
spec 131 274 13324
spec 26880 558 26881
= 1 523
refl 558
law 26884
subst 26883 558 274 13324 26885
mp 26878 26882 26886
mp 26864 26877 26887
= 24264 148
imp 26889 89
all 26890
imp 26891 89
= 24483 22081
imp 26893 89
all 26894
imp 26895 89
= 26869 22250
imp 26897 89
all 26898
imp 26899 89
+ 22250 1
= 26901 5
imp 26902 89
all 26903
imp 26904 89
imp 26905 26873
imp 26900 26906
+ 22145 1
= 26908 17
imp 26909 89
all 26910
imp 26911 89
= 26908 5
imp 26913 89
all 26914
imp 26915 89
imp 129 26916
imp 26912 26917
all 26918
spec 146 558 13324
spec 26919 556 26920
spec 26907 133 26921
= 22651 522
imp 26923 89
all 26924
imp 26925 89
= 2112 809
imp 26927 89
all 26928
imp 26929 89
= 26869 22466
imp 26931 89
all 26932
imp 26933 89
imp 129 26934
imp 26930 26935
= 1328 1186
imp 26937 89
all 26938
imp 26939 89
+ 26015 1
= 26941 22220
imp 26942 89
all 26943
imp 26944 89
imp 129 26945
imp 26940 26946
all 26947
= 1842 133
imp 26949 89
all 26950
imp 26951 89
+ 22159 1
= 26953 169
imp 26954 89
all 26955
imp 26956 89
imp 129 26957
imp 26952 26958
all 26959
all 26960
spec 178 148 13324
spec 26961 148 26962
spec 26948 1 26963
spec 26936 5 26964
spec 107 148 13324
mp 26926 26965 26966
mp 225 26967 25286
mp 26896 26922 26968
= 556 133
= 22081 1
imp 26971 26905
spec 131 556 13324
spec 26972 133 26973
mp 26970 26974 13324
mp 26892 26969 26975
mp 26860 26888 26976
mp 26715 26856 26977
mp 22097 13324 26978
intro 26979
= 2158 148
imp 26981 89
all 26982
imp 26983 89
spec 26982 1 13324
= 24033 252
+ 1 22466
= 26987 24844
= 22466 148
imp 26988 26989
+ 1 26015
= 26991 13
= 26015 5
imp 26992 26993
all 26994
spec 46 525 13324
spec 26995 133 26996
spec 26990 148 26997
= 25530 1
+ 22081 525
+ 22250 22466
= 27001 1
* 522 25
* 809 156
= 27004 1
= 27004 2158
refl 27003
law 27007
subst 27006 25 5 13324 27008
subst 27005 523 252 13324 27009
= 1 27004
* 809 134
+ 22250 2158
= 27012 27013
* 1186 8
+ 22220 19951
= 27015 27016
all 27017
spec 74 522 13324
spec 27018 17 27019
spec 27014 1 27020
subst 27011 27003 27000 27021 27008
subst 27002 27003 252 27010 27022
= 25530 26987
subst 22323 22081 148 13324 22325
refl 24033
law 27026
subst 27024 148 22081 27025 27027
subst 26999 27000 252 27023 27028
mp 26986 26998 27029
mp 22094 26985 27030
intro 27031
mp 26984 13324 27032
intro 27033
gen 27034
mp 128 13324 27035
intro 27036
dne 27037
mp 22097 13324 27038
intro 27039
mp 221 26980 27040
intro 27041
dne 27042
mp 22097 13324 27043
intro 27044
gen 27045
mp 26710 13324 27046
intro 27047
dne 27048
mp 22093 13324 27049
intro 27050
gen 27051
mp 490 13324 27052
intro 27053
dne 27054
intro 27055
intro 27056
gen 27057
gen 27058
gen 27059
mp 504 26707 27060
intro 27061
mp 471 13324 13324
intro 27063
intro 27064
mp 473 13324 27065
intro 27066
dne 27067
mp 322 13324 13324
intro 27069
intro 27070
mp 470 27068 27071
intro 27072
dne 27073
mp 322 13324 27074
mp 473 13324 25581
intro 27076
dne 27077
mp 305 13324 27078
imp 465 305
imp 596 27080
all 27081
imp 27082 89
imp 22943 27083
imp 27084 89
imp 27085 89
imp 23064 27086
mp 27085 13324 13324
intro 27088
intro 27089
mp 27087 13324 27090
intro 27091
dne 27092
mp 27082 13324 13324
intro 27094
intro 27095
mp 27084 27093 27096
intro 27097
dne 27098
spec 27081 1 27099
mp 465 27100 13324
mp 305 27101 13324
intro 27102
intro 27103
gen 27104
mp 477 27079 27105
intro 27106
mp 480 27075 27107
intro 27108
intro 27109
gen 27110
gen 27111
gen 27112
mp 487 27062 27113
intro 27114
+ 17 51
+ 27116 1
+ 5 51
= 27117 27118
imp 27119 89
all 27120
imp 27121 89
= 26731 18
imp 27123 89
all 27124
imp 27125 89
= 149 17
imp 27127 89
all 27128
imp 27129 89
imp 27126 27130
all 27131
spec 187 5 13324
spec 27132 1 27133
spec 185 51 27134
= 190 27118
imp 27136 89
all 27137
imp 27138 89
= 27117 189
imp 27140 89
all 27141
imp 27142 89
+ 133 51
+ 27144 1
= 27145 370
imp 27146 89
all 27147
imp 27148 89
= 27145 5
imp 27150 89
all 27151
imp 27152 89
imp 23823 27153
imp 27149 27154
+ 1 51
+ 148 51
+ 27157 1
= 27158 17
imp 27159 89
all 27160
imp 27161 89
= 27158 5
imp 27163 89
all 27164
imp 27165 89
imp 129 27166
imp 27162 27167
all 27168
spec 146 27118 13324
spec 27169 6 27170
spec 27155 27156 27171
= 27118 6
= 27116 1
imp 27174 27153
spec 131 27118 13324
spec 27175 6 27176
+ 51 5
= 1 189
= 189 1
spec 24334 51 24335
= 1 27116
s 25801
+ 17 0
s 27184
= 27185 214
refl 27183
law 27187
subst 27186 25801 5 25803 27188
addS 5 0
law 27190
subst 27174 27183 6 27189 27191
refl 27118
law 27193
subst 27182 27118 6 27192 27194
subst 27180 27118 27178 27181 27195
refl 6
law 27197
subst 27179 6 27178 27196 27198
subst 27174 27178 6 27199 27181
mp 27173 27177 27200
mp 27143 27172 27201
= 7 27118
imp 27203 89
all 27204
imp 27205 89
imp 207 23823
imp 24737 27207
= 657 17
imp 27209 89
all 27210
imp 27211 89
imp 129 24673
imp 27212 27213
all 27214
spec 146 6 13324
spec 27215 214 27216
spec 27208 27156 27217
mp 194 27218 13324
= 214 27156
= 6 1
imp 27221 207
spec 131 214 13324
spec 27222 27156 27223
= 1 27118
spec 15 1 13324
spec 14 51 27226
refl 27156
law 27228
subst 27225 27156 358 27227 27229
= 27118 1
+ 1 0
s 27232
= 27183 214
add0 1
law 27235
refl 27233
law 27237
subst 27234 27232 1 27236 27238
addS 1 0
law 27240
subst 27231 27233 214 27239 27241
subst 27225 27156 214 27242 27229
subst 27221 27156 358 27227 27243
subst 27221 358 27156 27230 27244
mp 27220 27224 27245
mp 27206 27219 27246
mp 27139 27202 27247
mp 27122 27135 27248
intro 27249
gen 27250
gen 27251
mp 461 27115 27252
intro 27253
imp 426 89
all 27255
imp 27256 89
imp 24257 89
all 27258
imp 27259 89
spec 27258 1 13324
imp 630 24257
imp 697 24287
all 27263
imp 24381 24313
all 27265
all 27266
spec 430 133 13324
spec 27267 17 27268
spec 27264 5 27269
spec 27262 1 27270
mp 397 27271 13324
mp 426 27261 27272
intro 27273
mp 27260 13324 27274
intro 27275
gen 27276
mp 399 13324 27277
intro 27278
dne 27279
mp 27257 13324 27280
intro 27281
gen 27282
mp 402 25317 27283
intro 27284
dne 27285
mp 456 13324 27286
intro 27287
= 5 5
imp 212 27289
+ 59 17
= 27291 17
imp 27292 89
all 27293
imp 27294 89
imp 27295 89
imp 207 27296
imp 27297 89
imp 362 27298
imp 27299 89
imp 27290 27300
imp 27301 89
spec 454 5 13324
intro 22823
mp 27290 13324 27304
mp 27299 27305 25381
intro 27306
mp 27302 27303 27307
intro 27308
mp 456 13324 27309
intro 27310
mp 213 27288 27311
intro 27312
dne 27313
gen 27314
gen 27315
mp 458 27254 27316
intro 27317
mp 409 13324 25416
mp 392 13324 25409
spec 417 5 13324
mp 396 13324 24396
intro 27322
dne 27323
mp 394 27321 27324
intro 27325
mp 419 27320 27326
intro 27327
intro 27328
mp 423 27319 27329
intro 27330
intro 27331
gen 27332
gen 27333
gen 27334
gen 27335
mp 431 27318 27336
intro 27337
spec 363 1 13324
mp 362 27339 13324
imp 24163 89
all 27341
imp 27342 89
imp 24176 89
all 27344
imp 27345 89
subst 308 5 214 13324 22823
= 7 189
imp 27348 89
all 27349
imp 27350 89
+ 960 5
= 27352 148
imp 27353 89
all 27354
imp 27355 89
imp 27356 89
imp 27351 27357
imp 27358 89
imp 27359 89
all 27360
spec 387 1 13324
spec 386 17 27362
+ 22634 1
= 27364 522
imp 27365 89
imp 22673 27366
imp 27367 89
imp 27368 89
all 27369
imp 27370 89
imp 27371 89
all 27372
imp 27373 89
= 7 658
imp 27375 89
all 27376
imp 27377 89
+ 663 1
= 27379 809
imp 27380 89
imp 27378 27381
imp 27382 89
imp 27383 89
all 27384
imp 27385 89
imp 27386 89
all 27387
imp 27388 89
spec 27387 1 13324
= 190 370
imp 27391 89
all 27392
imp 27393 89
imp 27394 27354
imp 27395 89
spec 27369 5 13324
mp 27394 13324 13324
mp 27353 27398 13324
intro 27399
mp 27396 27397 27400
intro 27401
mp 27371 27390 27402
intro 27403
mp 27389 13324 27404
intro 27405
gen 27406
mp 27355 13324 27407
intro 27408
dne 27409
intro 27410
mp 27356 13324 13324
intro 27412
intro 27413
mp 27358 13324 27414
intro 27415
dne 27416
mp 27356 27411 27417
intro 27418
mp 27351 13324 13324
intro 27420
intro 27421
mp 27358 13324 27422
intro 27423
dne 27424
mp 27351 27419 27425
intro 27426
mp 27359 27427 13324
mp 27374 13324 27428
intro 27429
gen 27430
mp 27361 27363 27431
intro 27432
dne 27433
subst 27346 214 5 27347 27434
mp 27343 13324 27435
intro 27436
gen 27437
mp 217 27340 27438
intro 27439
dne 27440
intro 27441
gen 27442
gen 27443
mp 406 27338 27444
intro 27445
= 376 189
imp 27447 89
all 27448
imp 27449 89
imp 27450 89
imp 374 27451
imp 27452 89
imp 27453 89
all 27454
imp 27455 89
imp 386 27456
all 27457
= 27352 0
imp 27459 89
all 27460
imp 27461 89
imp 27462 89
imp 27351 27463
imp 27464 89
imp 27465 89
all 27466
imp 27467 89
ind 386
+ 58 0
= 27470 0
imp 27471 89
all 27472
imp 27473 89
imp 27474 89
imp 368 27475
imp 27476 89
spec 27466 0 13324
spec 368 1 13324
mp 368 13324 27479
* 214 0
+ 27481 0
= 27482 0
spec 27472 0 13324
* 6 0
+ 27485 0
= 27486 1
mul0 214
law 27488
add0 27481
law 27490
subst 27487 27481 0 27489 27491
mp 27483 27484 27492
intro 27493
mp 27474 27480 27494
intro 27495
mp 27477 27478 27496
intro 27497
mp 27468 27469 27498
+ 666 5
= 27500 370
imp 27501 89
all 27502
imp 27503 89
imp 27504 89
imp 22673 27505
imp 27506 89
imp 27507 89
all 27508
imp 27509 89
mp 380 13324 13324
intro 27511
intro 27512
mp 382 13324 27513
intro 27514
dne 27515
* 658 1
+ 27517 5
= 27518 656
imp 27519 89
all 27520
imp 27521 89
imp 27522 89
imp 27378 27523
imp 27524 89
imp 27525 89
all 27526
imp 27527 89
= 6 370
imp 27529 89
+ 1063 1
= 27531 656
imp 27532 89
all 27533
imp 27534 89
+ 666 189
= 27536 370
imp 27537 89
all 27538
imp 27539 89
imp 27540 89
imp 27535 27541
imp 27542 89
spec 27526 6 13324
= 190 656
imp 27545 89
all 27546
imp 27547 89
imp 27180 89
+ 1196 1
= 27550 5
imp 27551 89
all 27552
imp 27553 89
imp 27549 27554
imp 23823 27555
spec 231 6 13324
spec 27556 370 27557
mp 27548 27558 13324
mp 27530 27559 13324
mp 27535 13324 27560
+ 375 6
= 27562 189
spec 27538 1 13324
+ 663 189
= 27565 1
s 376
+ 663 17
s 27568
= 27569 214
refl 27567
law 27571
subst 27570 376 17 13324 27572
addS 375 5
law 27574
subst 27566 27567 189 27573 27575
mp 27563 27564 27576
intro 27577
mp 27540 27561 27578
intro 27579
mp 27543 27544 27580
intro 27581
mp 27528 13324 27582
intro 27583
+ 666 0
= 27585 370
imp 27586 89
all 27587
imp 27588 89
imp 27589 89
imp 24669 27590
imp 27591 89
spec 27526 0 13324
spec 368 133 13324
mp 24669 13324 27594
* 370 214
+ 27596 0
= 27597 189
spec 27587 214 13324
+ 25172 0
= 27600 1
+ 375 370
= 25016 1
+ 64 1
+ 64 189
= 27604 27605
subst 27179 6 370 13324 27198
refl 370
law 27608
subst 22688 370 6 27607 27609
+ 58 6
refl 27611
law 27612
subst 27606 6 370 27610 27613
subst 27603 27562 189 27576 27614
mulS 370 1
law 27616
add0 27596
law 27618
subst 27601 27596 27602 27617 27619
subst 27601 27602 189 27615 27620
mp 27598 27599 27621
intro 27622
mp 27589 27595 27623
intro 27624
mp 27592 27593 27625
intro 27626
mp 27528 13324 27627
intro 27628
mp 27530 27584 27629
intro 27630
dne 27631
mp 27528 13324 27632
intro 27633
gen 27634
mp 379 27516 27635
intro 27636
dne 27637
intro 27638
mp 374 13324 13324
intro 27640
intro 27641
mp 382 13324 27642
intro 27643
dne 27644
mp 374 27639 27645
mp 27510 13324 27646
intro 27647
gen 27648
mp 385 13324 27649
intro 27650
dne 27651
intro 27652
gen 27653
mp 27458 27499 27654
gen 27655
mp 388 27446 27656
intro 27657
gen 25405
mp 369 27658 27659
intro 27660
spec 219 1 13324
mp 213 27662 25379
intro 27663
gen 27664
mp 364 27661 27665
intro 27666
mp 102 13324 23421
spec 92 1 13324
mp 92 13324 27669
intro 13324
intro 27671
gen 27672
mp 350 27670 27673
intro 27674
mp 353 27668 27675
intro 27676
gen 27677
mp 357 27667 27678
intro 27679
spec 235 1 13324
spec 234 0 27681
mp 345 27682 13324
mp 112 27683 22839
intro 27684
gen 27685
mp 347 27680 27686
intro 27687
= 5 51
imp 27689 89
mp 326 13324 13324
intro 27691
intro 27692
mp 328 13324 27693
intro 27694
dne 27695
spec 325 5 27696
mp 333 27697 13324
= 51 5
= 51 1
imp 27700 89
imp 318 27701
spec 210 51 13324
spec 27702 5 27703
mp 301 13324 13324
intro 27705
intro 27706
mp 313 13324 27707
intro 27708
dne 27709
mp 301 27704 27710
subst 308 5 51 13324 22823
mp 27699 27711 27712
intro 27713
mp 27690 27698 27714
intro 27715
mp 334 13324 27716
mp 335 27717 23146
intro 27718
intro 27719
intro 27720
gen 27721
gen 27722
mp 342 27688 27723
intro 27724
mp 286 13324 13324
= 274 134
= 26268 13
imp 27728 286
= 24844 13
imp 27730 24488
all 27731
spec 46 17 13324
spec 27732 1 27733
spec 27729 133 27734
= 13 26612
subst 984 133 5 13324 22328
subst 308 5 133 27737 22823
refl 134
law 27739
subst 27736 133 5 27738 27740
subst 26879 8 134 27741 13324
mp 27727 27735 27742
mp 287 27726 27743
intro 27744
intro 27745
+ 275 5
= 276 27747
spec 24846 275 24852
= 260 1
* 1 1
+ 27751 17
+ 259 17
= 27752 27753
= 1 18
subst 26806 274 8 13324 26809
refl 8
law 27757
subst 27755 8 274 27756 27758
refl 27747
law 27760
subst 27754 274 8 27759 27761
subst 27750 278 27747 27762 13324
mp 27748 27749 27763
mp 286 27746 27764
intro 27765
* 25 25
+ 27767 17
= 260 27768
= 252 25
imp 27769 27770
* 26767 26767
+ 27772 522
= 27773 278
= 26767 8
imp 27774 27775
all 27776
+ 809 17
* 27778 27778
+ 27779 809
= 27780 278
= 27778 8
imp 27781 27782
all 27783
all 27784
spec 284 133 13324
spec 27785 17 27786
spec 27777 5 27787
spec 27771 1 27788
mp 279 27789 13324
mp 280 27766 27790
intro 27791
gen 27792
gen 27793
gen 27794
gen 27795
mp 295 27725 27796
intro 27797
= 26711 18
imp 27799 89
all 27800
imp 27801 89
imp 27802 89
= 278 276
= 1540 260
imp 27805 89
all 27806
imp 27807 89
s 276
+ 27809 1
= 27810 5
imp 27811 89
all 27812
imp 27813 89
= 264 1
imp 27815 89
imp 27814 27816
spec 210 278 13324
spec 27817 276 27818
s 18
+ 27820 1
= 27821 252
imp 27822 89
all 27823
imp 27824 89
s 274
+ 27826 1
= 27827 26742
imp 27828 89
all 27829
imp 27830 89
* 26742 26742
+ 27832 522
= 27810 27833
imp 27834 89
all 27835
imp 27836 89
imp 27831 27837
s 3695
+ 27839 1
= 27840 18
imp 27841 89
all 27842
imp 27843 89
s 3697
+ 27845 1
= 27846 264
imp 27847 89
all 27848
imp 27849 89
imp 27844 27850
all 27851
all 27852
spec 272 5 13324
spec 27853 1 27854
spec 270 133 27855
spec 27838 17 27856
= 8 274
imp 27858 89
= 19 252
imp 27860 89
all 27861
imp 27862 89
+ 274 1
= 27864 5
imp 27865 89
all 27866
imp 27867 89
= 18 1
imp 27869 89
= 27827 5
imp 27871 89
all 27872
imp 27873 89
imp 27870 27874
imp 27868 27875
spec 231 8 13324
spec 27876 274 27877
imp 26776 89
= 8 26767
imp 27880 89
all 27881
imp 27882 89
imp 27879 27883
spec 227 274 13324
spec 27884 8 27885
mp 27803 27886 13324
mp 27863 27878 27887
subst 27755 8 274 13324 27758
mp 280 13324 27889
intro 27890
mp 27859 27888 27891
mp 27825 27857 27892
mp 27808 27819 27893
= 1 260
refl 276
law 27896
subst 27895 276 278 13324 27897
mp 27804 27894 27898
mp 89 13324 27899
intro 27900
s 27773
+ 27902 1
= 27903 5
imp 27904 89
all 27905
imp 27906 89
imp 27750 89
imp 27907 27908
spec 210 276 13324
spec 27909 278 27910
s 26767
+ 27912 1
= 27913 156
imp 27914 89
all 27915
imp 27916 89
* 156 156
+ 27918 133
= 27903 27919
imp 27920 89
all 27921
imp 27922 89
imp 27917 27923
s 26823
+ 27925 1
= 27926 18
imp 27927 89
all 27928
imp 27929 89
* 26823 26823
+ 27931 809
s 27932
+ 27933 1
= 27934 264
imp 27935 89
all 27936
imp 27937 89
imp 27930 27938
all 27939
+ 1186 133
s 27941
+ 27942 1
= 27943 18
imp 27944 89
all 27945
imp 27946 89
* 27941 27941
+ 27948 1186
s 27949
+ 27950 1
= 27951 264
imp 27952 89
all 27953
imp 27954 89
imp 27947 27955
all 27956
all 27957
spec 272 133 13324
spec 27958 17 27959
spec 27940 5 27960
spec 27924 1 27961
imp 280 89
imp 26879 89
= 27913 5
imp 27965 89
all 27966
imp 27967 89
imp 27964 27968
imp 26776 27969
spec 231 274 13324
spec 27970 8 27971
mp 27802 27972 13324
mp 27963 27973 13324
mp 258 27962 27974
mp 268 27911 27975
mp 279 27976 13324
mp 89 13324 27977
intro 27978
mp 27803 27901 27979
intro 27980
dne 27981
intro 27982
dne 27983
intro 27984
gen 27985
gen 27986
gen 27987
gen 27988
mp 285 27798 27989
intro 27990
+ 259 252
s 27992
+ 27993 1
= 27994 264
imp 27995 89
all 27996
imp 27997 89
= 262 27993
imp 27999 89
all 28000
imp 28001 89
+ 27772 26767
s 28003
= 27903 28004
imp 28005 89
all 28006
imp 28007 89
+ 28004 1
= 28009 5
imp 28010 89
all 28011
imp 28012 89
imp 28013 27907
imp 28008 28014
= 27934 17
imp 28016 89
all 28017
imp 28018 89
= 27934 5
imp 28020 89
all 28021
imp 28022 89
imp 129 28023
imp 28019 28024
all 28025
+ 275 274
s 28027
spec 146 27809 13324
spec 28026 28028 28029
spec 28015 278 28030
+ 260 1
= 28032 27992
imp 28033 89
all 28034
imp 28035 89
+ 27773 1
= 28037 5
imp 28038 89
all 28039
imp 28040 89
= 27903 6
imp 28042 89
all 28043
imp 28044 89
imp 28041 28045
spec 196 276 13324
spec 28046 28027 28047
= 149 252
imp 28049 89
all 28050
imp 28051 89
+ 259 1
= 28053 259
imp 28054 89
all 28055
imp 28056 89
+ 27772 1
= 28058 27772
imp 28059 89
all 28060
imp 28061 89
+ 27772 5
= 28037 28063
imp 28064 89
all 28065
imp 28066 89
imp 22655 28067
imp 28062 28068
+ 27931 1
= 28070 27931
imp 28071 89
all 28072
imp 28073 89
+ 27931 17
+ 28075 1
+ 27931 5
= 28076 28077
imp 28078 89
all 28079
imp 28080 89
imp 129 28081
imp 28074 28082
all 28083
+ 2912 1
= 28085 133
imp 28086 89
all 28087
imp 28088 89
+ 2912 17
+ 28090 1
= 28091 156
imp 28092 89
all 28093
imp 28094 89
imp 129 28095
imp 28089 28096
all 28097
all 28098
spec 165 275 13324
spec 28099 275 28100
spec 28084 133 28101
spec 28069 274 28102
spec 107 275 13324
mp 28057 28103 28104
= 22651 26742
imp 28106 89
all 28107
imp 28108 89
spec 118 133 13324
spec 28109 17 28110
mp 28052 28105 28111
mp 28036 28048 28112
mp 28002 28031 28113
* 253 253
+ 28115 1
= 28116 264
imp 28117 89
all 28118
imp 28119 89
= 27994 28115
imp 28121 89
all 28122
imp 28123 89
* 27912 27912
= 28009 28125
imp 28126 89
all 28127
imp 28128 89
+ 28125 1
= 28130 5
imp 28131 89
all 28132
imp 28133 89
imp 28134 28013
imp 28129 28135
+ 27931 26823
s 28137
+ 28138 1
= 28139 17
imp 28140 89
all 28141
imp 28142 89
= 28139 5
imp 28144 89
all 28145
imp 28146 89
imp 129 28147
imp 28143 28148
all 28149
* 27826 27826
spec 146 28028 13324
spec 28150 28151 28152
spec 28136 278 28153
+ 28028 274
= 28155 28151
spec 28122 274 13324
+ 27993 252
= 28158 1
* 17 17
* 133 133
+ 133 28161
+ 133 28162
+ 833 28163
+ 833 28164
+ 28160 28165
+ 17 28166
+ 17 28167
+ 51 28168
= 1 28115
= 28115 1
+ 51 26797
* 28172 28172
+ 51 26724
* 28174 28174
= 28175 1
+ 833 28162
+ 833 28177
+ 28160 28178
+ 17 28179
+ 28172 28180
* 148 148
+ 148 28182
+ 22895 28183
+ 22895 28184
+ 28161 28185
+ 133 28186
+ 28174 28187
= 28188 1
+ 26797 28180
+ 51 28190
+ 26724 28187
+ 51 28192
= 28193 358
= 28192 1
+ 133 28180
+ 17 28196
+ 148 28187
+ 133 28198
= 28199 134
= 28198 1
+ 133 28179
+ 17 28202
+ 148 28186
+ 133 28204
= 28205 134
= 28204 1
+ 133 28178
+ 28160 28208
+ 148 28185
+ 28161 28210
+ 28161 1
= 28211 28212
= 28210 1
+ 133 28177
+ 833 28215
+ 148 28184
+ 22895 28217
+ 22895 1
= 28218 28219
+ 148 28219
+ 22895 149
= 28221 28222
+ 522 8
+ 5 22651
= 28224 28225
all 28226
spec 34 133 13324
spec 28227 833 28228
spec 28223 28162 28229
refl 28216
law 28231
subst 28220 28215 28164 28230 28232
spec 28223 28177 28229
subst 28214 28216 28165 28233 28234
refl 28209
law 28236
subst 28213 28208 28165 28235 28237
+ 148 28212
+ 28161 149
= 28239 28240
spec 28227 28160 28228
spec 28241 28178 28242
subst 28207 28209 28166 28238 28243
refl 28203
law 28245
subst 28206 28202 28166 28244 28246
+ 148 134
+ 133 149
= 28248 28249
spec 28227 17 28228
spec 28250 28179 28251
subst 28201 28203 28167 28247 28252
refl 28197
law 28254
subst 28200 28196 28167 28253 28255
= 26725 28249
+ 148 8
= 26731 28258
all 28259
spec 23 17 13324
spec 28260 133 28261
spec 28257 28180 28262
subst 28195 28197 28168 28256 28263
refl 28191
law 28265
subst 28194 28190 28168 28264 28266
+ 28174 1
+ 51 26725
= 28268 28269
+ 27178 1
+ 51 8
= 28271 28272
all 28273
spec 23 51 13324
spec 28274 26797 28275
spec 28270 28180 28276
subst 28189 28191 28169 28267 28277
* 51 28172
* 26797 28172
+ 28279 28280
* 51 28174
* 26724 28174
+ 28282 28283
= 28284 1
+ 28172 28280
+ 28174 28283
= 28287 28268
= 28283 1
+ 28160 833
+ 17 28290
+ 28291 28177
+ 28161 22895
+ 133 28293
+ 28294 28184
= 28295 1
+ 28290 28177
+ 17 28297
+ 28293 28184
+ 133 28299
= 28300 134
+ 28293 1
+ 28161 28219
= 28302 28303
+ 28182 5
+ 28305 1
+ 28182 8
= 28306 28307
all 28308
spec 23 28160 13324
spec 28309 833 28310
spec 28304 28177 28311
refl 28298
law 28313
subst 28301 28297 28179 28312 28314
+ 28294 1
+ 133 28302
= 28316 28317
spec 28260 28290 28261
spec 28318 28177 28319
subst 28296 28298 28180 28315 28320
* 17 28172
* 133 28172
+ 28322 28323
* 133 28174
* 148 28174
+ 28325 28326
= 28327 1
+ 28291 28323
+ 28294 28326
= 28330 28316
= 28326 1
+ 833 28161
+ 133 28333
spec 28223 28161 28229
* 133 51
* 133 26797
+ 28336 28337
* 148 26724
+ 22995 28339
= 28340 1
+ 133 28337
+ 148 28339
= 28343 149
= 28339 1
+ 625 28161
+ 683 28182
+ 1 28182
= 28347 28348
refl 28346
law 28350
subst 28349 625 833 23568 28351
* 148 134
+ 683 558
= 28353 28354
* 522 8
+ 523 525
= 28356 28357
all 28358
spec 74 133 13324
spec 28359 17 28360
spec 28355 133 28361
subst 28345 28346 28333 28352 28362
refl 28342
law 28364
subst 28344 28337 28333 28363 28365
+ 1 28339
= 28340 28367
spec 53 133 13324
refl 28338
law 28370
subst 28368 28336 133 28369 28371
subst 28341 28342 28334 28366 28372
* 148 358
+ 22995 558
= 28374 28375
spec 28359 51 28360
spec 28376 26797 28377
subst 28332 28338 28334 28373 28378
subst 28332 28334 28177 28335 28379
refl 28329
law 28381
subst 28331 28323 28177 28380 28382
+ 1 28326
= 28327 28384
= 28325 1
* 17 26797
+ 22963 28387
* 133 26724
+ 28336 28389
= 28390 1
+ 17 28387
+ 133 28389
= 28393 134
* 133 134
+ 28161 414
= 28395 28396
* 148 8
+ 556 558
= 28398 28399
all 28400
spec 74 17 13324
spec 28401 17 28402
spec 28397 133 28403
refl 28392
law 28405
subst 28394 28387 28290 28404 28406
+ 1 28389
= 28390 28408
refl 28388
law 28410
subst 28409 22963 17 22964 28411
subst 28391 28392 28291 28407 28412
* 133 358
+ 28336 414
= 28414 28415
spec 28401 51 28402
spec 28416 26797 28417
subst 28386 28388 28291 28413 28418
refl 28324
law 28420
subst 28385 28322 28291 28419 28421
subst 28328 28329 28292 28383 28422
* 26724 1
+ 414 558
= 28424 28425
* 26612 1
+ 558 59
= 28427 28428
all 28429
spec 80 17 13324
spec 28430 133 28431
spec 28426 28172 28432
subst 28289 28324 28292 28423 28433
subst 28289 28292 28180 28321 28434
refl 28286
law 28436
subst 28288 28280 28180 28435 28437
+ 1 28283
= 28284 28439
= 28282 1
* 51 51
* 51 26797
+ 28442 28443
* 51 26724
+ 28442 28445
= 28446 1
+ 51 28443
+ 51 28445
= 28449 358
= 28445 1
+ 22731 1161
+ 1161 20902
= 28453 1
+ 17 1161
+ 133 20902
= 28456 134
spec 56 133 13324
refl 28455
law 28459
subst 28457 1161 133 28458 28460
+ 1 20902
= 28453 28462
spec 56 17 13324
refl 28452
law 28465
subst 28463 22731 17 28464 28466
subst 28454 28455 26797 28461 28467
* 51 134
+ 1161 55
= 28469 28470
* 51 8
+ 1039 55
= 28472 28473
all 28474
spec 74 51 13324
spec 28475 17 28476
spec 28471 133 28477
subst 28451 28452 26797 28468 28478
refl 28448
law 28480
subst 28450 28443 26797 28479 28481
+ 1 28445
= 28446 28483
spec 56 51 13324
refl 28444
law 28486
subst 28484 28442 51 28485 28487
subst 28447 28448 28172 28482 28488
* 51 358
+ 28442 55
= 28490 28491
spec 28475 51 28476
spec 28492 26797 28493
subst 28441 28444 28172 28489 28494
refl 28281
law 28496
subst 28440 28279 28172 28495 28497
subst 28285 28286 28181 28438 28498
* 28174 1
+ 55 28424
= 28500 28501
* 27178 1
+ 55 59
= 28503 28504
all 28505
spec 80 51 13324
spec 28506 26797 28507
spec 28502 28172 28508
subst 28176 28281 28181 28499 28509
subst 28176 28181 28169 28278 28510
* 28172 27826
* 28174 253
= 28513 28500
= 253 1
+ 26797 51
+ 26724 51
= 28517 1
+ 51 133
+ 17 28519
+ 133 358
+ 51 134
= 28521 28522
+ 5 149
= 28258 28524
all 28525
spec 34 17 13324
spec 28526 51 28527
spec 28523 133 28528
+ 17 27144
+ 133 27157
= 28531 134
spec 25882 51 25883
refl 28530
law 28534
subst 28532 27144 28519 28533 28535
spec 28257 51 28262
subst 28518 28530 28520 28536 28537
subst 28518 28520 28172 28529 28538
s 26797
= 1 28517
+ 26797 0
s 28542
+ 26724 0
s 28544
= 28545 214
add0 26797
law 28547
refl 28543
law 28549
subst 28546 28542 26797 28548 28550
addS 26797 0
law 28552
subst 28518 28543 28540 28551 28553
refl 28516
law 28555
subst 28541 28516 28540 28554 28556
= 253 214
refl 27826
law 28559
subst 28558 274 26797 26807 28560
subst 28515 28540 28516 28557 28561
subst 28515 28516 28172 28539 28562
refl 28512
law 28564
subst 28514 27826 28172 28563 28565
* 1 253
= 28115 28567
refl 28151
law 28569
subst 28568 27826 28172 28563 28570
subst 28171 28512 28173 28566 28571
subst 28171 28173 28169 28511 28572
subst 28170 28151 28169 28573 28570
+ 51 28180
+ 28575 26797
+ 51 28187
+ 28577 26724
= 28578 1
+ 28180 26797
+ 51 28580
+ 28187 26724
+ 51 28582
= 28583 358
= 28582 1
+ 28179 26797
+ 17 28586
+ 28186 26724
+ 133 28588
= 28589 134
= 28588 1
+ 17 28165
+ 28160 28592
+ 28161 134
+ 133 28212
= 28594 28595
+ 28182 1
+ 5 28597
= 28307 28598
all 28599
spec 34 28160 13324
spec 28600 17 28601
spec 28596 28165 28602
+ 28178 26797
+ 28160 28604
+ 28185 26724
+ 28161 28606
= 28607 28212
= 28606 1
+ 17 28164
+ 833 28610
+ 22895 134
+ 133 28219
= 28612 28613
+ 23238 8
+ 23238 1
+ 5 28616
= 28615 28617
all 28618
spec 34 833 13324
spec 28619 17 28620
spec 28614 28164 28621
+ 28177 26797
+ 833 28623
+ 28184 26724
+ 22895 28625
= 28626 28219
= 28625 1
+ 17 28163
+ 833 28629
spec 28614 28163 28621
+ 28162 26797
+ 833 28632
+ 28183 26724
+ 22895 28634
= 28635 28219
= 28634 1
+ 17 28162
+ 133 28638
spec 28250 28162 28251
+ 28161 26797
+ 133 28641
+ 28182 26724
+ 148 28643
= 28644 149
= 28643 1
+ 28161 133
+ 17 28647
+ 28182 148
+ 133 28649
= 28650 134
= 28597 28348
spec 15 28161 13324
spec 28652 133 28653
refl 28648
law 28655
subst 28651 28647 28162 28654 28656
+ 28182 134
+ 133 28597
= 28658 28659
* 522 522
+ 28661 8
+ 28661 1
+ 5 28663
= 28662 28664
all 28665
spec 34 28161 13324
spec 28666 17 28667
spec 28660 133 28668
subst 28646 28648 28638 28657 28669
refl 28642
law 28671
subst 28645 28641 28638 28670 28672
+ 28183 1
+ 148 28597
= 28674 28675
= 26743 28224
all 28677
spec 23 133 13324
spec 28678 28161 28679
spec 28676 26797 28680
subst 28637 28642 28639 28673 28681
subst 28637 28639 28629 28640 28682
refl 28633
law 28684
subst 28636 28632 28629 28683 28685
+ 28184 1
+ 22895 28674
= 28687 28688
+ 23238 5
+ 28690 1
= 28691 28615
all 28692
spec 23 833 13324
spec 28693 28162 28694
spec 28689 26797 28695
subst 28628 28633 28630 28686 28696
subst 28628 28630 28610 28631 28697
refl 28624
law 28699
subst 28627 28623 28610 28698 28700
+ 28185 1
+ 22895 28687
= 28702 28703
spec 28693 28177 28694
spec 28704 26797 28705
subst 28609 28624 28611 28701 28706
subst 28609 28611 28592 28622 28707
refl 28605
law 28709
subst 28608 28604 28592 28708 28710
+ 28186 1
+ 28161 28702
= 28712 28713
spec 28309 28178 28310
spec 28714 26797 28715
subst 28591 28605 28593 28711 28716
subst 28591 28593 28167 28603 28717
refl 28587
law 28719
subst 28590 28586 28167 28718 28720
+ 28187 1
+ 133 28712
= 28722 28723
spec 28260 28179 28261
spec 28724 26797 28725
subst 28585 28587 28168 28721 28726
refl 28581
law 28728
subst 28584 28580 28168 28727 28729
+ 28577 1
+ 51 28722
= 28731 28732
spec 28274 28180 28275
spec 28733 26797 28734
subst 28579 28581 28169 28730 28735
+ 28575 274
+ 28577 252
= 28738 28731
refl 28737
law 28740
subst 28739 274 26797 26807 28741
+ 1 252
= 28158 28743
= 27993 1
+ 28180 51
+ 28187 51
= 28747 1
+ 51 28179
+ 17 28749
spec 28523 28179 28528
+ 28179 51
+ 17 28752
+ 28186 51
+ 133 28754
= 28755 134
= 28754 1
+ 51 28178
+ 28160 28758
+ 28161 358
+ 51 28212
= 28760 28761
spec 28600 51 28601
spec 28762 28178 28763
+ 28178 51
+ 28160 28765
+ 28185 51
+ 28161 28767
= 28768 28212
= 28767 1
+ 51 28177
+ 833 28771
+ 22895 358
+ 51 28219
= 28773 28774
spec 28619 51 28620
spec 28775 28177 28776
+ 28177 51
+ 833 28778
+ 28184 51
+ 22895 28780
= 28781 28219
= 28780 1
+ 51 28162
+ 833 28784
spec 28775 28162 28776
+ 28162 51
+ 833 28787
+ 28183 51
+ 22895 28789
= 28790 28219
= 28789 1
+ 51 28161
+ 133 28793
+ 148 358
+ 51 149
= 28795 28796
spec 28227 51 28228
spec 28797 28161 28798
+ 28161 51
+ 133 28800
+ 28182 51
+ 148 28802
= 28803 149
spec 28652 51 28653
refl 28801
law 28806
subst 28804 28800 28793 28805 28807
spec 28676 51 28680
subst 28792 28801 28794 28808 28809
subst 28792 28794 28784 28799 28810
refl 28788
law 28812
subst 28791 28787 28784 28811 28813
spec 28689 51 28695
subst 28783 28788 28785 28814 28815
subst 28783 28785 28771 28786 28816
refl 28779
law 28818
subst 28782 28778 28771 28817 28819
spec 28704 51 28705
subst 28770 28779 28772 28820 28821
subst 28770 28772 28758 28777 28822
refl 28766
law 28824
subst 28769 28765 28758 28823 28825
spec 28714 51 28715
subst 28757 28766 28759 28826 28827
subst 28757 28759 28749 28764 28828
refl 28753
law 28830
subst 28756 28752 28749 28829 28831
spec 28724 51 28725
subst 28748 28753 28750 28832 28833
subst 28748 28750 28575 28751 28834
s 28180
= 1 28747
+ 28180 0
s 28838
+ 28187 0
s 28840
= 28841 214
add0 28180
law 28843
refl 28839
law 28845
subst 28842 28838 28180 28844 28846
addS 28180 0
law 28848
subst 28748 28839 28836 28847 28849
refl 28746
law 28851
subst 28837 28746 28836 28850 28852
= 27993 214
= 27992 1
+ 833 28333
+ 28160 28856
+ 28857 26797
+ 22895 28182
+ 22895 28859
+ 28161 28860
+ 28861 26724
= 28862 1
+ 17 28178
+ 28160 28864
spec 28596 28178 28602
+ 28856 26797
+ 28160 28867
+ 28860 26724
+ 28161 28869
= 28870 28212
= 28869 1
+ 17 28177
+ 833 28873
spec 28614 28177 28621
+ 28333 26797
+ 833 28876
+ 28859 26724
+ 22895 28878
= 28879 28219
= 28878 1
+ 833 28638
spec 28614 28162 28621
+ 833 28641
+ 22895 28643
= 28885 28219
refl 28884
law 28887
subst 28886 28641 28638 28670 28888
+ 28859 1
+ 22895 28597
= 28890 28891
spec 28693 28161 28694
spec 28892 26797 28893
subst 28881 28884 28882 28889 28894
subst 28881 28882 28873 28883 28895
refl 28877
law 28897
subst 28880 28876 28873 28896 28898
+ 28860 1
+ 22895 28890
= 28900 28901
spec 28693 28333 28694
spec 28902 26797 28903
subst 28872 28877 28874 28899 28904
subst 28872 28874 28864 28875 28905
refl 28868
law 28907
subst 28871 28867 28864 28906 28908
+ 28861 1
+ 28161 28900
= 28910 28911
spec 28309 28856 28310
spec 28912 26797 28913
subst 28863 28868 28865 28909 28914
subst 28863 28865 28180 28866 28915
+ 28857 274
+ 28861 252
= 28918 28910
refl 28917
law 28920
subst 28919 274 26797 26807 28921
= 27992 28743
= 259 1
* 26797 26797
* 26724 26724
= 28926 1
+ 28290 28333
spec 28304 28333 28311
+ 28387 28337
+ 28389 28339
= 28931 1
+ 28290 28337
+ 28293 28339
= 28934 28302
refl 28933
law 28936
subst 28935 28337 28333 28363 28937
= 28931 28367
refl 28930
law 28940
subst 28939 28387 28290 28404 28941
subst 28932 28933 28928 28938 28942
spec 28426 26797 28432
subst 28927 28930 28928 28943 28944
subst 28927 28928 28857 28929 28945
* 26797 274
* 26724 252
= 28948 28424
refl 28947
law 28950
subst 28949 274 26797 26807 28951
* 1 252
= 259 28953
refl 275
law 28955
subst 28954 274 26797 26807 28956
subst 28924 28947 28925 28952 28957
subst 28924 28925 28857 28946 28958
refl 28027
law 28960
subst 28923 275 28857 28959 28961
subst 28855 28917 28858 28922 28962
subst 28855 28858 28180 28916 28963
refl 28028
law 28965
subst 28854 28027 28180 28964 28966
subst 28745 28836 28746 28853 28967
subst 28745 28746 28575 28835 28968
refl 28155
law 28970
subst 28744 28028 28575 28969 28971
subst 28159 28737 28576 28742 28972
subst 28159 28576 28169 28736 28973
subst 28159 28169 28151 28574 28974
mp 28156 28157 28975
intro 28976
mp 28124 28154 28977
+ 263 1
= 28979 264
imp 28980 89
all 28981
imp 28982 89
= 28116 263
imp 28984 89
all 28985
imp 28986 89
= 28130 275
imp 28988 89
all 28989
imp 28990 89
+ 275 1
= 28992 5
imp 28993 89
all 28994
imp 28995 89
imp 28996 28134
imp 28991 28997
* 27925 27925
+ 28999 1
= 29000 17
imp 29001 89
all 29002
imp 29003 89
= 29000 5
imp 29005 89
all 29006
imp 29007 89
imp 129 29008
imp 29004 29009
all 29010
spec 146 28151 13324
spec 29011 277 29012
spec 28998 278 29013
= 27913 274
imp 29015 89
all 29016
imp 29017 89
* 274 5
= 28130 29019
imp 29020 89
all 29021
imp 29022 89
imp 27968 29023
imp 29018 29024
= 27926 252
imp 29026 89
all 29027
imp 29028 89
* 27925 17
+ 29030 1
* 252 5
= 29031 29032
imp 29033 89
all 29034
imp 29035 89
imp 129 29036
imp 29029 29037
all 29038
s 2911
+ 29040 1
= 29041 133
imp 29042 89
all 29043
imp 29044 89
* 29040 17
+ 29046 1
= 29047 169
imp 29048 89
all 29049
imp 29050 89
imp 129 29051
imp 29045 29052
all 29053
all 29054
spec 178 27826 13324
spec 29055 8 29056
spec 29039 27826 29057
spec 29025 8 29058
mp 258 29059 13324
mp 258 29060 13324
mp 28987 29014 29061
= 28992 27747
imp 29063 89
all 29064
imp 29065 89
spec 118 277 13324
spec 29066 5 29067
mp 28983 29062 29068
mp 28120 28978 29069
mp 27998 28114 29070
intro 29071
gen 29072
gen 29073
gen 29074
gen 29075
mp 273 27991 29076
intro 29077
imp 138 89
= 242 241
= 134 148
imp 29081 89
all 29082
imp 29083 89
= 241 23448
imp 29085 23872
imp 29084 29086
= 23448 242
imp 29088 286
imp 27130 29089
all 29090
spec 247 5 13324
spec 29091 17 29092
spec 29087 1 29093
imp 23813 89
imp 29095 917
spec 227 17 13324
spec 29096 5 29097
mp 29079 29098 13324
mp 771 29094 29099
* 133 6
= 1 29101
refl 241
law 29103
subst 29102 241 242 13324 29104
mp 29080 29100 29105
subst 308 5 17 29106 22823
mp 37 13324 29107
intro 29108
= 23448 241
= 133 17
imp 29110 29111
imp 153 29112
* 148 214
= 29114 242
imp 29115 24488
imp 26751 29116
all 29117
spec 247 17 13324
spec 29118 5 29119
spec 29113 1 29120
mp 138 29121 13324
mp 243 29122 13324
mp 37 13324 29123
intro 29124
mp 29079 29109 29125
intro 29126
dne 29127
intro 29128
gen 29129
gen 29130
gen 29131
mp 251 29078 29132
intro 29133
* 1 6
= 29135 0
= 148 149
+ 148 0
= 1 29138
refl 24207
law 29140
subst 29139 24207 133 24209 29141
subst 29137 0 1 22845 29142
subst 26841 134 17 13324 29143
intro 29144
= 27604 0
+ 22927 1
= 29147 0
imp 29148 212
spec 239 64 13324
spec 29149 1 29150
+ 22927 5
= 29152 1
* 5 189
= 1 29154
mulS 1 5
law 29156
refl 29135
law 29158
subst 29155 29135 27604 29157 29159
subst 29153 29135 0 13324 29160
mp 29146 29151 29161
mp 212 29145 29162
intro 29163
+ 29101 29135
+ 29101 0
= 29165 29166
+ 1 29154
= 29168 27232
= 29154 0
imp 29169 29170
* 17 370
+ 1 29172
= 29173 13
= 29172 5
imp 29174 29175
all 29176
spec 46 29135 13324
spec 29177 0 29178
spec 29171 29101 29179
* 148 189
+ 29181 29154
= 29182 1
* 134 6
* 26612 189
= 29185 1
* 17 6
* 133 189
= 29188 1
+ 29181 0
= 1 29190
add0 29101
law 29192
refl 29166
law 29194
subst 29191 29166 29101 29193 29195
= 1 29181
refl 29101
law 29198
subst 29197 29101 29187 13324 29199
subst 29189 29101 29166 29196 29200
* 1 189
= 29185 29202
refl 29184
law 29204
subst 29203 134 17 13324 29205
subst 29186 29187 29166 29201 29206
+ 23196 133
+ 64 29208
+ 1 29209
= 1 29185
* 26268 27178
+ 5 148
+ 51 17
* 29213 29214
= 29215 1
+ 1 64
+ 29217 29208
+ 5 22927
+ 29219 1
+ 5 29147
= 29220 29221
spec 23 1 13324
spec 22 64 29223
spec 29222 29208 29224
* 1 27178
* 133 27178
+ 29226 29227
* 5 29214
* 148 29214
+ 29229 29230
= 29231 1
+ 29217 29227
+ 29219 29230
= 29234 29220
= 29230 1
+ 133 23196
spec 25882 23196 25883
+ 28336 169
+ 22995 167
= 29240 1
+ 133 169
+ 148 167
= 29243 149
refl 29242
law 29245
subst 29244 169 23196 23488 29246
+ 1 167
= 29240 29248
refl 29239
law 29250
subst 29249 28336 133 28369 29251
subst 29241 29242 29237 29247 29252
spec 28376 5 28377
subst 29236 29239 29237 29253 29254
subst 29236 29237 29208 29238 29255
refl 29233
law 29257
subst 29235 29227 29208 29256 29258
+ 1 29230
= 29231 29260
= 29229 1
+ 52 64
* 5 51
+ 29264 22927
+ 1 22927
= 29265 29266
spec 53 1 13324
refl 29263
law 29269
subst 29267 52 1 29268 29270
* 5 358
+ 29264 59
= 29272 29273
spec 74 1 13324
spec 73 51 29275
spec 29274 5 29276
subst 29262 29263 29217 29271 29277
refl 29228
law 29279
subst 29261 29226 29217 29278 29280
subst 29232 29233 29218 29259 29281
* 29213 1
+ 59 558
= 29283 29284
spec 80 1 13324
spec 79 133 29286
spec 29285 27178 29287
subst 29216 29228 29218 29282 29288
subst 29216 29218 29210 29225 29289
* 26268 6
* 29213 189
= 29292 29283
refl 29291
law 29294
subst 29293 6 27178 27196 29295
spec 25882 1 25883
subst 29203 134 26268 29297 29205
subst 29186 29291 29212 29296 29298
subst 29186 29212 29210 29290 29299
subst 29211 29184 29210 29300 29205
+ 29208 29217
+ 828 148
+ 29303 29219
= 29304 1
+ 64 133
+ 1 29306
+ 23196 29307
+ 22927 148
+ 5 29309
+ 828 29310
= 29311 1
+ 23196 29306
+ 1 29313
+ 828 29309
+ 5 29315
= 29316 8
+ 828 29147
+ 828 1
+ 22927 29319
= 29318 29320
+ 994 8
+ 994 1
+ 5 29323
= 29322 29324
all 29325
spec 34 23196 13324
spec 29326 64 29327
spec 29321 133 29328
refl 29314
law 29330
subst 29317 29313 29209 29329 29331
+ 828 8
+ 5 29319
= 29333 29334
spec 29326 1 29327
spec 29335 29306 29336
subst 29312 29314 29210 29332 29337
+ 133 29217
+ 23196 29339
+ 148 29219
+ 828 29341
= 29342 29319
= 29341 1
+ 133 64
+ 1 29345
+ 148 22927
+ 5 29347
= 29348 8
spec 25882 64 25883
refl 29346
law 29351
subst 29349 29345 29306 29350 29352
spec 28227 1 28228
spec 28525 64 29354
subst 29344 29346 29307 29353 29355
refl 29340
law 29357
subst 29343 29339 29307 29356 29358
+ 29303 1
+ 828 149
= 29360 29361
+ 994 5
+ 29363 1
= 29364 29322
all 29365
spec 23 23196 13324
spec 29366 133 29367
spec 29362 29217 29368
subst 29305 29340 29308 29359 29369
subst 29305 29308 29210 29338 29370
+ 29208 29135
+ 29303 29154
= 29373 29360
= 29154 1
= 29154 59
subst 29376 6 27178 27196 29159
subst 29375 29226 29217 29278 29377
refl 29372
law 29379
subst 29374 29135 29217 29378 29380
= 29182 29168
= 29181 1
= 29181 558
subst 29384 6 27178 27196 29199
subst 29383 29227 29208 29256 29385
refl 29165
law 29387
subst 29382 29101 29208 29386 29388
subst 29183 29372 29302 29381 29389
subst 29183 29302 29210 29371 29390
subst 29183 29210 29184 29301 29391
subst 29183 29184 29166 29207 29392
mp 29167 29180 29393
mp 29136 29164 29394
mp 29111 13324 29395
intro 29396
gen 29397
mp 137 13324 29398
intro 29399
dne 29400
intro 29401
intro 29402
gen 29403
gen 29404
gen 29405
mp 248 29134 29406
intro 29407
+ 5 214
= 29409 0
= 214 0
imp 29410 29411
imp 238 29412
all 29413
= 27232 0
imp 29415 25358
ind 238
mp 29416 29417 25374
= 9 0
nz 8
law 29420
= 27820 1
+ 17 6
= 1 29423
addS 5 1
law 29425
refl 29409
law 29427
subst 29424 29409 9 29426 29428
subst 29422 29409 0 13324 29429
mp 29419 29421 29430
intro 29431
dne 29432
intro 29433
intro 29434
gen 29435
mp 29414 29418 29436
gen 29437
mp 240 29408 29438
intro 29439
= 190 17
imp 29441 89
all 29442
imp 29443 89
spec 202 5 13324
spec 27215 1 27216
spec 23825 5 29446
imp 288 23823
imp 142 29448
spec 231 5 13324
spec 29449 1 29450
mp 129 29451 13324
mp 208 29452 13324
mp 207 29447 29453
mp 225 29454 13324
mp 29444 29445 29455
intro 29456
dne 29457
intro 29458
intro 29459
gen 29460
gen 29461
mp 236 29440 29462
intro 29463
mp 213 27662 13324
= 657 133
imp 29466 89
all 29467
imp 29468 89
spec 29467 1 13324
+ 656 5
= 29471 1
= 1 154
refl 156
law 29474
subst 29473 156 17 13324 29475
subst 408 17 156 29476 22078
= 29471 149
+ 51 26268
+ 133 214
+ 148 6
= 1 29481
= 29481 1
+ 148 27178
= 29484 1
+ 51 26612
= 29486 358
refl 28522
law 29488
subst 29487 134 26268 29297 29489
spec 28797 1 28798
subst 29485 28522 29479 29490 29491
= 29481 149
refl 29480
law 29494
subst 29493 214 358 27244 29495
subst 29483 28521 29479 29492 29496
subst 29482 29480 29479 29497 29495
+ 28519 1
+ 51 148
+ 29500 5
= 29501 1
+ 29500 1
= 29503 28796
spec 28274 133 28275
spec 29504 1 29505
subst 29502 28522 29479 29490 29506
= 29471 13
= 656 1
= 1 27157
= 27157 1
s 24207
s 29138
= 29513 214
refl 29512
law 29515
subst 29514 24207 133 24209 29516
addS 133 0
law 29518
subst 29511 29512 370 29517 29519
refl 27144
law 29521
subst 29510 27144 370 29520 29522
subst 29509 27144 28519 28533 29523
refl 678
law 29525
subst 29508 370 28519 29524 29526
subst 29472 29499 29479 29507 29527
subst 29472 29479 29480 29498 29528
subst 29478 214 5 27347 29529
subst 29472 156 17 29477 29530
mp 23816 29470 29531
intro 29532
mp 29469 13324 29533
intro 29534
gen 29535
mp 217 29465 29536
intro 29537
dne 29538
mp 23819 13324 29539
intro 29540
= 133 134
= 1 24207
add0 17
law 29544
refl 27184
law 29546
subst 29543 27184 17 29545 29547
subst 29542 0 1 22845 29548
subst 24462 25 5 13324 29549
mp 37 13324 29550
intro 29551
dne 29552
mp 23819 13324 29553
intro 29554
mp 213 29541 29555
intro 29556
dne 29557
mp 23819 13324 29558
intro 29559
gen 29560
mp 128 13324 29561
intro 29562
dne 29563
intro 29564
intro 29565
gen 29566
gen 29567
mp 232 29464 29568
intro 29569
imp 207 89
= 8 189
imp 29572 89
all 29573
imp 29574 89
imp 29571 29575
all 29576
imp 227 29577
all 29578
imp 112 89
imp 29580 345
all 29581
ind 227
mp 112 13324 22839
intro 29584
dne 29585
intro 29586
gen 29587
mp 29582 29583 29588
spec 195 17 22676
spec 29096 1 13324
imp 23813 24701
spec 196 17 13324
spec 29592 1 29593
mp 142 29594 13324
subst 24673 214 5 27347 29595
mp 23819 13324 29596
intro 29597
mp 25282 29591 29598
mp 910 29590 29599
subst 940 214 5 27347 29600
mp 23727 13324 29601
intro 29602
gen 29603
mp 217 29465 29604
intro 29605
dne 29606
mp 29575 13324 29607
intro 29608
= 8 370
imp 29610 89
all 29611
imp 29612 89
spec 112 6 13324
subst 29613 0 1 22845 29614
mp 29575 13324 29615
intro 29616
mp 213 29609 29617
intro 29618
dne 29619
intro 29620
gen 29621
intro 29622
gen 29623
mp 29579 29589 29624
mp 228 29570 29625
intro 29626
imp 29411 89
= 6 214
imp 29629 89
all 29630
imp 29631 89
imp 29628 29632
imp 219 29633
all 29634
imp 25358 89
= 0 214
imp 29637 89
all 29638
imp 29639 89
imp 29636 29640
ind 219
mp 25358 13324 22854
intro 29643
dne 29644
intro 29645
mp 29641 29642 29646
= 214 214
spec 29630 1 13324
refl 214
law 29650
mp 29648 29649 29651
intro 29652
intro 29653
intro 29654
gen 29655
mp 29635 29647 29656
mp 220 29627 29657
intro 29658
mp 207 29447 13324
spec 130 5 22746
subst 308 5 1 13324 22823
mp 323 29661 29662
mp 225 29660 29663
mp 29444 29445 29664
intro 29665
intro 29666
gen 29667
gen 29668
mp 211 29659 29669
intro 29670
nz 1
law 29672
= 29409 25801
+ 1 6
= 29675 27232
= 6 0
imp 29676 29677
+ 1 189
= 29679 13
= 189 5
imp 29680 29681
all 29682
spec 46 214 13324
spec 29683 0 29684
spec 29678 5 29685
= 29423 1
+ 189 5
= 29688 1
= 1 27184
refl 25801
law 29691
subst 29690 25801 5 25803 29692
subst 29689 5 25801 29693 13324
+ 51 13
= 1 29688
+ 29214 5
= 29697 1
+ 51 18
= 29699 358
refl 28272
law 29701
subst 29700 8 13 26698 29702
+ 29214 1
+ 51 25
= 29704 29705
spec 28274 5 28275
spec 29706 1 29707
subst 29698 28272 29695 29703 29708
= 29688 13
refl 7
law 29711
subst 29710 6 27178 27196 29712
subst 29689 28271 29695 29709 29713
subst 29696 7 29695 29714 29712
+ 5 358
+ 17 27178
= 29717 1
+ 17 358
= 29719 29705
+ 133 8
+ 5 134
= 29721 29722
all 29723
spec 34 5 13324
spec 29724 51 29725
spec 29720 1 29726
subst 29718 28272 29695 29703 29727
= 29423 25
subst 29729 214 358 27244 29428
subst 29687 29716 29695 29728 29730
subst 29687 29695 7 29715 29731
subst 29687 7 25801 29694 29732
mp 29674 29686 29733
mp 29411 29673 29734
mp 89 13324 29735
intro 29736
gen 29737
mp 200 13324 29738
intro 29739
dne 29740
intro 29741
gen 29742
mp 203 29671 29743
intro 29744
spec 24735 1 13324
+ 370 5
= 29747 214
= 1 156
refl 25
law 29750
subst 29749 25 5 13324 29751
subst 308 5 25 29752 22823
= 29747 1
+ 51 42
s 25
s 156
= 1 29757
= 29757 1
+ 42 51
+ 26237 51
= 29761 1
+ 1 29214
= 29716 28272
spec 34 1 13324
spec 33 51 29765
spec 29764 17 29766
+ 1 27116
+ 5 27144
= 29769 8
spec 26269 51 26270
refl 29768
law 29772
subst 29770 27116 29214 29771 29773
+ 26237 1
= 29775 29722
spec 22 17 29223
spec 29776 51 29777
subst 29762 29768 29763 29774 29778
subst 29762 29763 29755 29767 29779
s 42
= 1 29761
+ 42 0
s 29783
+ 26237 0
s 29785
= 29786 214
add0 42
law 29788
refl 29784
law 29790
subst 29787 29783 42 29789 29791
addS 42 0
law 29793
subst 29762 29784 29781 29792 29794
refl 29760
law 29796
subst 29782 29760 29781 29795 29797
= 29757 214
refl 29756
law 29800
subst 29799 25 42 26271 29801
subst 29759 29781 29760 29798 29802
subst 29759 29760 29755 29780 29803
subst 29758 29756 29755 29804 29801
+ 28519 5
= 29806 1
+ 51 156
= 29808 358
refl 29705
law 29810
subst 29809 25 42 26271 29811
= 29499 28522
spec 28274 17 28275
spec 29813 1 29814
subst 29807 29705 29755 29812 29815
= 29747 13
= 370 1
= 1 27144
= 27144 1
= 29512 214
refl 27185
law 29822
subst 29821 27184 17 29545 29823
addS 17 0
law 29825
subst 29820 27185 189 29824 29826
refl 27116
law 29828
subst 29819 27116 189 29827 29829
subst 29818 27116 29214 29771 29830
refl 190
law 29832
subst 29817 189 29214 29831 29833
subst 29754 29704 29755 29816 29834
subst 29754 29755 29756 29805 29835
subst 29748 25 5 29753 29836
mp 191 29746 29837
intro 29838
mp 24737 13324 29839
intro 29840
gen 29841
mp 128 13324 29842
intro 29843
dne 29844
intro 29845
gen 29846
gen 29847
mp 197 29745 29848
intro 29849
spec 151 1 13324
+ 134 5
= 29852 18
= 26731 134
= 26612 133
imp 29854 29855
+ 522 17
+ 29857 1
= 29858 8
= 29857 5
imp 29859 29860
all 29861
spec 40 134 13324
spec 29862 17 29863
spec 29856 5 29864
+ 26612 17
= 29866 1
+ 1 26237
+ 154 5
= 1 29869
= 29869 1
+ 26531 5
= 29872 1
+ 5 26268
spec 29724 1 29725
spec 32 133 29875
+ 17 26612
= 29877 25
refl 29722
law 29879
subst 29878 134 26268 29297 29880
+ 26531 1
+ 17 149
= 29882 29883
= 180 29721
all 29885
spec 23 5 13324
spec 29886 133 29887
spec 29884 1 29888
subst 29873 29722 29874 29881 29889
subst 29873 29874 29868 29876 29890
= 29869 13
refl 180
law 29893
subst 29892 156 26237 26556 29894
subst 29871 29775 29868 29891 29895
subst 29870 180 29868 29896 29894
+ 26268 5
+ 29213 17
= 29899 1
+ 1 156
+ 5 154
= 29902 8
refl 29901
law 29904
subst 29903 156 26237 26556 29905
+ 29213 1
= 29907 28524
spec 22 133 29223
spec 29908 5 29909
subst 29900 29901 29868 29906 29910
= 29866 42
refl 29852
law 29913
subst 29912 134 26268 29297 29914
subst 29867 29898 29868 29911 29915
subst 29867 29868 180 29897 29916
subst 29867 180 18 13324 29917
mp 29853 29865 29918
mp 135 29851 29919
intro 29920
mp 153 13324 29921
intro 29922
gen 29923
mp 183 13324 29924
intro 29925
dne 29926
intro 29927
gen 29928
gen 29929
gen 29930
mp 188 29850 29931
intro 29932
+ 20219 1
= 29934 167
imp 29935 89
all 29936
imp 29937 89
+ 20222 1
= 29939 20219
imp 29940 89
all 29941
imp 29942 89
+ 23196 558
+ 20219 29944
= 29945 167
spec 29941 29944 13324
+ 828 64
+ 20222 29948
= 29949 22928
= 1 27778
refl 26742
law 29952
subst 29951 26742 148 13324 29953
subst 973 148 26742 29954 22215
* 27778 5
+ 828 29956
+ 20222 29957
* 27778 1
= 29958 29959
= 1 26612
subst 29961 134 17 13324 27740
subst 408 17 134 29962 22078
= 29958 1
+ 23196 994
+ 22083 29965
+ 64 29966
* 26742 134
* 27778 26612
= 1 29969
= 29969 1
+ 5 522
* 29972 26268
+ 17 809
* 29974 29213
= 29975 1
+ 64 23196
+ 22083 994
+ 29977 29978
+ 22927 828
+ 22458 22064
+ 29980 29981
= 29982 1
+ 23196 29978
+ 64 29984
+ 828 29981
+ 22927 29986
= 29987 29147
+ 22458 1
+ 828 29989
+ 22458 29319
= 29990 29991
spec 29326 22083 29327
spec 29992 994 29993
refl 29985
law 29995
subst 29988 29984 29966 29994 29996
+ 29980 1
= 29998 29320
+ 833 5
+ 30000 1
+ 833 8
= 30001 30002
all 30003
spec 23 64 13324
spec 30004 23196 30005
spec 29999 29978 30006
subst 29983 29985 29967 29997 30007
* 5 26268
* 522 26268
+ 30009 30010
* 17 29213
* 809 29213
+ 30012 30013
= 30014 1
+ 29977 30010
+ 29980 30013
= 30017 29998
= 30013 1
+ 525 20219
+ 22466 20222
= 30021 1
+ 22083 20219
+ 22458 20222
= 30024 29989
spec 22314 133 22315
refl 30023
law 30027
subst 30025 20219 994 30026 30028
+ 1 20222
= 30021 30030
refl 30020
law 30032
subst 30031 525 22083 22469 30033
subst 30022 30023 29978 30029 30034
* 809 8
+ 22466 2158
= 30036 30037
spec 27018 1 27019
spec 30038 133 30039
subst 30019 30020 29978 30035 30040
refl 30016
law 30042
subst 30018 30010 29978 30041 30043
+ 1 30013
= 30014 30045
= 30012 1
+ 59 23196
+ 69 828
+ 1 828
= 30049 30050
= 70 23046
spec 66 5 13324
spec 30052 1 30053
refl 30048
law 30055
subst 30051 59 64 30054 30056
* 133 8
+ 169 414
= 30058 30059
all 30060
spec 74 5 13324
spec 30061 1 30062
spec 72 133 30063
subst 30047 30048 29977 30057 30064
refl 30011
law 30066
subst 30046 30009 29977 30065 30067
subst 30015 30016 29979 30044 30068
* 29974 1
+ 70 2158
= 30070 30071
* 156 1
+ 414 59
= 30073 30074
all 30075
spec 80 5 13324
spec 30076 522 30077
spec 30072 26268 30078
subst 29976 30011 29979 30069 30079
subst 29976 29979 29967 30008 30080
* 29972 134
* 29974 26612
= 30083 30070
refl 30082
law 30085
subst 30084 134 26268 29297 30086
* 1 26612
= 29969 30088
spec 26339 5 26340
refl 29968
law 30091
subst 30089 26742 29972 30090 30092
subst 29971 30082 29973 30087 30093
subst 29971 29973 29967 30081 30094
subst 29970 29968 29967 30095 30092
+ 22083 23196
+ 64 30097
+ 994 30098
+ 22458 828
+ 22927 30100
+ 22064 30101
= 30102 1
+ 994 30097
+ 64 30104
+ 22064 30100
+ 22927 30106
= 30107 29147
= 30106 1
+ 994 23196
+ 22083 30110
+ 22064 828
+ 22458 30112
= 30113 29989
+ 22064 1
+ 1 22064
= 30115 30116
spec 15 994 13324
spec 30117 23196 30118
refl 30111
law 30120
subst 30114 30110 29965 30119 30121
+ 22064 29989
+ 22458 30115
= 30123 30124
+ 22120 8
+ 22120 1
+ 5 30127
= 30126 30128
all 30129
spec 34 994 13324
spec 30130 22083 30131
spec 30125 23196 30132
subst 30109 30111 29966 30122 30133
refl 30105
law 30135
subst 30108 30104 29966 30134 30136
+ 22064 29147
+ 22927 30115
= 30138 30139
spec 30130 64 30131
spec 30140 30097 30141
subst 30103 30105 29967 30137 30142
* 26742 1
+ 23196 30144
+ 994 30145
+ 22064 29957
= 30147 30115
= 29957 1
+ 64 22083
+ 23196 30150
+ 22927 22458
+ 828 30152
= 30153 1
+ 23196 22083
+ 64 30155
+ 828 22458
+ 22927 30157
= 30158 29147
= 29319 30050
spec 15 23196 13324
spec 30160 22083 30161
refl 30156
law 30163
subst 30159 30155 30097 30162 30164
spec 29321 22083 29328
subst 30154 30156 30098 30165 30166
= 29957 29319
= 29956 1
* 29972 1
* 29974 5
= 30171 1
+ 59 525
+ 69 22466
= 30174 1
+ 64 525
+ 22927 22466
= 30177 29147
refl 30176
law 30179
subst 30178 525 22083 22469 30180
= 30174 26987
refl 30173
law 30183
subst 30182 59 64 30054 30184
subst 30175 30176 30150 30181 30185
spec 30072 1 30078
subst 30172 30173 30150 30186 30187
= 29956 64
refl 30144
law 30190
subst 30189 26742 29972 30090 30191
subst 30169 30170 30150 30188 30192
refl 30145
law 30194
subst 30168 30144 30150 30193 30195
subst 30149 30151 30098 30167 30196
refl 30146
law 30198
subst 30148 30145 30098 30197 30199
+ 1 29957
= 29958 30201
+ 20219 30145
refl 30203
law 30204
subst 30202 20219 994 30026 30205
subst 29964 30146 30099 30200 30206
subst 29964 30099 29967 30143 30207
subst 29964 29967 29968 30096 30208
subst 29960 134 17 29963 30209
subst 29950 26742 148 29955 30210
mp 29946 29947 30211
intro 30212
mp 29943 13324 30213
intro 30214
gen 30215
mp 137 13324 30216
intro 30217
dne 30218
mp 29938 13324 30219
intro 30220
gen 30221
mp 152 13324 30222
intro 30223
dne 30224
intro 30225
intro 30226
gen 30227
gen 30228
gen 30229
gen 30230
mp 179 29933 30231
intro 30232
+ 3695 1
= 30234 154
imp 30235 89
all 30236
imp 30237 89
+ 809 148
+ 30239 1
= 30240 3695
imp 30241 89
all 30242
imp 30243 89
+ 3695 8
= 30245 154
spec 30242 8 13324
+ 30239 18
= 30248 26268
+ 27778 1
= 30248 30250
= 30248 1
+ 133 522
+ 5 30253
+ 1 30254
+ 26742 134
+ 27778 26612
= 1 30257
= 30257 1
+ 29972 26268
+ 29974 29213
= 30261 1
+ 1 30253
+ 5 30263
spec 32 30253 29875
+ 522 26268
+ 5 30266
+ 809 29213
+ 17 30268
= 30269 25
= 30268 1
+ 1 3695
+ 5 30239
= 30273 8
spec 26339 133 26340
refl 30272
law 30276
subst 30274 3695 30253 30275 30277
+ 1186 8
+ 5 1328
= 30279 30280
all 30281
spec 34 522 13324
spec 30282 1 30283
spec 26228 133 30284
subst 30271 30272 30263 30278 30285
refl 30267
law 30287
subst 30270 30266 30263 30286 30288
+ 29974 1
+ 17 2112
= 30290 30291
spec 29886 522 29887
spec 30292 26268 30293
subst 30262 30267 30264 30289 30294
subst 30262 30264 30255 30265 30295
+ 29972 134
+ 29974 26612
= 30298 30290
refl 30297
law 30300
subst 30299 134 26268 29297 30301
+ 1 26612
= 30257 30303
refl 30256
law 30305
subst 30304 26742 29972 30090 30306
subst 30259 30297 30260 30302 30307
subst 30259 30260 30255 30296 30308
subst 30258 30256 30255 30309 30306
+ 30253 13
+ 148 809
+ 30312 26676
= 30313 1
+ 1 29972
+ 133 30315
+ 5 29974
+ 148 30317
= 30318 1
+ 133 29972
+ 1 30320
+ 148 29974
+ 5 30322
= 30323 8
+ 148 25
= 30325 29883
spec 28227 5 28228
spec 30326 522 30327
refl 30321
law 30329
subst 30324 30320 30254 30328 30330
spec 28525 29972 29354
subst 30319 30321 30255 30331 30332
+ 522 13
+ 133 30334
+ 809 26676
+ 148 30336
= 30337 149
= 30336 1
+ 1 26742
+ 5 27778
= 30341 8
refl 30340
law 30343
subst 30342 26742 29972 30090 30344
spec 26228 5 30284
subst 30339 30340 30315 30345 30346
refl 30335
law 30348
subst 30338 30334 30315 30347 30349
+ 30312 1
+ 148 2112
= 30351 30352
spec 28678 522 28679
spec 30353 13 30354
subst 30314 30335 30316 30350 30355
subst 30314 30316 30255 30333 30356
+ 30253 8
+ 30312 18
= 30359 30351
refl 30358
law 30361
subst 30360 8 13 26698 30362
+ 1 18
= 30248 30364
refl 30245
law 30366
subst 30365 3695 30253 30275 30367
subst 30252 30358 30311 30363 30368
subst 30252 30311 30255 30357 30369
subst 30252 30255 30256 30310 30370
subst 30251 134 17 29963 30371
subst 30249 26742 148 29955 30372
mp 30246 30247 30373
intro 30374
mp 30244 13324 30375
intro 30376
gen 30377
mp 137 13324 30378
intro 30379
dne 30380
mp 30238 13324 30381
intro 30382
gen 30383
mp 152 13324 30384
intro 30385
dne 30386
intro 30387
intro 30388
gen 30389
gen 30390
gen 30391
gen 30392
mp 166 30233 30393
intro 30394
= 28258 17
spec 24719 8 13324
+ 522 18
= 30398 1
= 30398 13
= 1 29857
refl 26612
law 30402
subst 30401 26612 133 13324 30403
subst 984 133 26612 30404 22328
+ 1 29213
+ 29857 5
= 1 30407
= 30407 1
+ 17 522
+ 30410 5
= 30411 1
+ 5 24844
spec 32 148 29875
+ 17 26742
= 30415 25
spec 25985 1 25986
refl 28524
law 30418
subst 30416 149 24844 30417 30419
+ 30410 1
+ 17 22651
= 30421 30422
spec 29886 148 29887
spec 30423 1 30424
subst 30412 28524 30413 30420 30425
subst 30412 30413 30406 30414 30426
= 30407 13
spec 25985 5 25986
refl 26731
law 30430
subst 30428 26612 29213 30429 30431
subst 30409 29907 30406 30427 30432
subst 30408 26731 30406 30433 30431
+ 148 13
+ 522 26676
= 30436 1
+ 5 29857
= 30438 8
refl 30303
law 30440
subst 30439 26612 29213 30429 30441
spec 26229 1 26230
spec 28226 5 30443
subst 30437 30303 30406 30442 30444
= 30398 22651
refl 28258
law 30447
subst 30446 8 13 26698 30448
subst 30399 30435 30406 30445 30449
subst 30399 30406 26731 30434 30450
subst 30400 26612 133 30405 30451
subst 30399 134 17 29963 30452
mp 30396 30397 30453
intro 30454
mp 24721 13324 30455
intro 30456
gen 30457
mp 137 13324 30458
intro 30459
dne 30460
mp 27130 13324 30461
intro 30462
gen 30463
mp 137 13324 30464
intro 30465
dne 30466
intro 30467
intro 30468
gen 30469
gen 30470
gen 30471
mp 147 30395 30472
intro 30473
= 25801 1
spec 127 0 13324
= 27184 1
subst 30477 5 1 13324 25803
mp 30475 30476 30478
intro 30479
intro 30480
gen 30481
gen 30482
mp 132 30474 30483
intro 30484
= 27156 214
spec 121 51 13324
= 1 6
subst 30488 214 358 27244 29651
subst 27231 358 214 30489 27227
mp 30486 30487 30490
intro 30491
gen 30492
mp 124 30485 30493
intro 30494
= 8 8
spec 115 1 13324
mp 30496 30497 27758
intro 30498
gen 30499
gen 30500
mp 119 30495 30501
intro 30502
spec 110 1 13324
mp 3 30504 24411
intro 30505
gen 30506
mp 113 30503 30507
intro 30508
= 27232 1
spec 105 0 13324
mp 30510 30511 27236
intro 30512
gen 30513
mp 108 30509 30514
intro 30515
* 1 0
= 30517 0
spec 100 0 13324
mul0 1
law 30520
mp 30518 30519 30521
intro 30522
gen 30523
mp 103 30516 30524
intro 30525
spec 95 1 13324
mp 56 30527 22749
intro 30528
gen 30529
mp 98 30526 30530
intro 30531
spec 90 51 13324
mp 53 30533 29268
intro 30534
gen 30535
mp 93 30532 30536
intro 30537
* 69 214
* 17 242
= 30539 30540
imp 84 30541
all 30542
* 59 0
* 5 30517
= 30544 30545
ind 84
* 69 0
= 30548 1
= 24196 70
= 1 25360
refl 30517
law 30552
subst 30551 30517 0 30521 30553
refl 25360
law 30555
subst 30550 0 30517 30554 30556
= 1 24196
mul0 5
law 30559
subst 30558 25360 0 30560 30556
subst 22208 25360 30545 30557 30561
mul0 59
law 30563
subst 30549 0 30545 30562 30564
mp 30546 30547 30565
* 625 6
= 30567 1
+ 82 69
* 625 5
+ 30570 625
= 30571 1
+ 83 69
* 133 69
+ 30574 625
= 30575 1
+ 59 5
* 17 30577
+ 69 17
* 133 30579
= 30580 414
= 1 29187
mulS 5 1
law 30583
refl 242
law 30585
subst 30582 242 30577 30584 30586
refl 30578
law 30588
subst 30581 30577 242 30587 30589
= 1 30580
* 133 393
+ 30574 414
= 30592 30593
spec 28401 59 28402
spec 30594 5 30595
subst 30591 30578 30573 30596 30589
subst 30576 30578 30540 30590 30597
+ 1 625
= 30571 30599
refl 30569
law 30601
subst 30600 82 83 13324 30602
subst 30572 30573 30540 30598 30603
mulS 69 1
law 30605
subst 30568 30569 30540 30604 30606
intro 30607
gen 30608
mp 30543 30566 30609
gen 30610
gen 30611
mp 87 30538 30612
intro 30613
= 29019 1
* 1 18
* 5 274
= 30617 1
+ 23046 64
+ 23196 22927
= 30620 1
+ 70 64
+ 169 22927
= 30623 22755
spec 66 1 13324
spec 65 5 30625
refl 30622
law 30627
subst 30624 64 59 30626 30628
= 30620 29266
spec 65 17 30625
refl 30619
law 30632
subst 30630 23046 70 30631 30633
subst 30621 30622 77 30629 30634
* 5 134
+ 23196 59
= 30636 30637
spec 73 17 29275
spec 30638 5 30639
subst 30618 30619 77 30635 30640
* 274 1
* 1 274
= 30642 30643
spec 66 18 13324
spec 30644 1 30645
subst 30615 30616 77 30641 30646
gen 30647
gen 30648
gen 30649
mp 81 30614 30650
intro 30651
* 17 29409
+ 69 241
= 30653 30654
imp 72 30655
all 30656
* 5 27232
+ 59 25360
= 30658 30659
ind 72
* 17 25801
= 30662 1
= 69 1
+ 59 0
+ 69 0
= 30666 393
refl 30665
law 30668
subst 30667 0 25360 30561 30669
= 1 30666
add0 59
law 30672
subst 30671 30665 59 30673 30669
subst 30664 30665 30659 30670 30674
= 30662 70
refl 30658
law 30677
subst 30676 27232 1 27236 30678
subst 30663 59 30659 30675 30679
mp 30660 30661 30680
* 133 29423
= 30682 1
* 17 9
* 133 27820
= 30685 1
+ 68 17
* 133 18
+ 30688 133
= 30689 1
+ 71 17
+ 625 169
+ 30692 133
= 30693 1
+ 70 17
+ 69 30695
+ 169 133
+ 625 30697
= 30698 626
mulS 17 1
law 30700
subst 29102 241 30695 30701 29104
refl 30696
law 30703
subst 30699 30695 241 30702 30704
+ 30692 1
+ 625 22755
= 30706 30707
+ 24469 1
+ 683 8
= 30709 30710
all 30711
spec 23 69 13324
spec 30712 70 30713
spec 30708 17 30714
subst 30694 30696 30654 30705 30715
= 30689 26268
refl 30687
law 30718
subst 30717 68 71 13324 30719
subst 30690 30691 30654 30716 30720
mulS 17 8
law 30722
subst 30686 30687 30654 30721 30723
= 30682 414
refl 30653
law 30726
subst 30725 29409 9 29426 30727
subst 30683 30684 30654 30724 30728
intro 30729
gen 30730
mp 30657 30681 30731
gen 30732
gen 30733
mp 75 30652 30734
intro 30735
* 214 5
= 242 30737
imp 65 30738
all 30739
= 30517 48
ind 65
= 25360 1
= 1 24414
spec 49 1 13324
refl 48
law 30746
subst 30744 48 0 30745 30747
subst 30743 0 48 30748 30521
mp 30741 30742 30749
= 29187 1
= 30579 1
+ 64 5
* 6 17
= 1 30754
spec 62 1 13324
spec 61 5 30756
refl 30737
law 30758
subst 30755 30737 30753 30757 30759
= 30579 42
refl 30577
law 30762
subst 30761 59 64 13324 30763
subst 30752 30753 30737 30760 30764
subst 30751 30577 30737 30765 30584
intro 30766
gen 30767
mp 30740 30750 30768
gen 30769
mp 67 30736 30770
intro 30771
* 6 214
+ 242 214
= 30773 30774
imp 61 30775
all 30776
+ 30517 0
= 27481 30778
ind 61
= 27485 1
+ 25360 0
= 1 30782
add0 30517
law 30784
refl 30778
law 30786
subst 30783 30778 30517 30785 30787
subst 22208 30517 30778 30788 30554
subst 30781 0 30778 30789 27489
mp 30779 30780 30790
* 189 6
= 30792 1
+ 24750 189
= 30794 1
+ 60 6
+ 69 5
+ 30797 189
= 30798 1
+ 60 5
s 30800
+ 30797 17
s 30802
= 30803 1
+ 30577 1
s 30805
+ 30579 5
s 30807
= 30808 1
+ 30577 214
+ 30579 6
= 30811 29675
refl 30810
law 30813
subst 30812 30577 242 30587 30814
= 1 30811
addS 30577 1
law 30817
subst 30816 30810 30806 30818 30814
subst 30809 30810 30774 30815 30819
= 30803 214
+ 30797 1
+ 393 5
= 30822 30823
+ 24402 1
+ 626 5
= 30825 30826
all 30827
spec 29 59 13324
spec 30828 1 30829
spec 30824 5 30830
refl 30801
law 30832
subst 30821 30800 30805 30831 30833
subst 30804 30806 30774 30820 30834
addS 60 5
law 30836
subst 30799 30801 30774 30835 30837
= 30794 29679
subst 30839 58 60 13324 27613
subst 30795 30796 30774 30838 30840
mulS 6 1
law 30842
subst 30793 27611 30774 30841 30843
intro 30844
gen 30845
mp 30777 30791 30846
gen 30847
mp 63 30772 30848
intro 30849
* 51 214
= 30851 214
imp 56 30852
all 30853
* 51 0
= 30855 0
ind 56
mul0 51
law 30858
mp 30856 30857 30859
* 51 6
= 30861 1
+ 55 51
+ 1039 51
= 30864 1
+ 55 0
s 30866
+ 1039 0
s 30868
= 30869 1
s 55
= 1040 214
refl 30871
law 30873
subst 30872 55 1 13324 30874
= 30869 214
add0 55
law 30877
refl 30867
law 30879
subst 30876 30866 55 30878 30880
subst 30870 30871 214 30875 30881
addS 55 0
law 30883
subst 30865 30867 214 30882 30884
mulS 51 1
law 30886
subst 30862 30863 214 30885 30887
intro 30888
gen 30889
mp 30854 30860 30890
mp 57 30850 30891
intro 30892
= 29264 1
+ 30517 1
+ 25360 5
= 30896 1
= 30896 13
refl 30895
law 30899
subst 30898 30517 0 30521 30900
subst 30897 2 1 24411 30901
mulS 1 0
law 30903
subst 30894 30895 1 30902 30904
gen 30905
mp 54 30893 30906
intro 30907
* 0 214
= 30909 0
imp 49 30910
all 30911
* 0 0
= 30913 0
ind 49
mul0 0
law 30916
mp 30914 30915 30917
* 0 6
= 30919 1
+ 48 0
+ 24414 0
= 30922 1
add0 48
law 30924
subst 30923 48 0 13324 30925
mulS 0 1
law 30927
subst 30920 30921 0 30926 30928
intro 30929
gen 30930
mp 30912 30918 30931
mp 50 30908 30932
intro 30933
= 134 25
imp 30935 29111
= 149 8
imp 30937 24488
all 30938
spec 40 17 13324
spec 30939 5 30940
spec 30936 1 30941
= 156 1
= 26237 1
spec 14 5 27226
subst 30944 13 8 30945 13324
subst 30943 42 8 30946 26271
mp 36 30942 30947
intro 30948
gen 30949
gen 30950
gen 30951
mp 47 30934 30952
intro 30953
+ 17 214
= 30955 29409
imp 30956 37
imp 38 30957
all 30958
= 25801 27232
imp 30960 125
ind 38
subst 30477 27232 1 27236 13324
subst 287 25801 1 30963 29693
intro 30964
mp 30961 30962 30965
= 29756 9
inj 25 8
law 30968
+ 133 6
= 30970 1
subst 30971 29409 9 29426 13324
= 1 30970
addS 17 1
law 30974
refl 30955
law 30976
subst 30973 30955 29756 30975 30977
subst 29759 30955 9 30972 30978
mp 30967 30969 30979
mp 36 13324 30980
intro 30981
intro 30982
gen 30983
mp 30959 30966 30984
gen 30985
gen 30986
mp 41 30954 30987
intro 30988
+ 133 18
= 30990 1
+ 274 5
= 30992 1
+ 26676 1
+ 26797 1
+ 17 134
= 30995 30996
spec 29886 17 29887
spec 30997 1 30998
= 30992 13
spec 26269 5 26270
refl 19
law 31002
subst 31000 18 26676 31001 31003
subst 30993 30994 31 30999 31004
= 1 30992
+ 133 25
= 27864 31007
spec 28260 5 28261
spec 31008 1 31009
subst 31006 19 20 31010 31003
subst 30991 19 31 31005 31011
gen 31012
gen 31013
gen 31014
mp 35 30989 31015
intro 31016
+ 17 13
+ 156 17
= 1 31019
spec 28260 1 28261
spec 29885 5 31021
refl 26
law 31023
subst 31020 26 31018 31022 31024
= 30990 134
refl 20
law 31027
subst 31026 8 13 26698 31028
subst 30991 31018 26 31025 31029
subst 30993 20 26 31030 31010
gen 31031
gen 31032
gen 31033
mp 30 31017 31034
intro 31035
+ 18 214
+ 17 29409
= 31037 31038
imp 21 31039
all 31040
+ 8 0
+ 5 27232
= 31042 31043
ind 21
+ 18 0
= 31046 1
= 18 25
= 1 25801
refl 27232
law 31050
subst 31049 27232 1 27236 31051
subst 31048 1 27232 31052 27758
add0 8
law 31054
subst 31047 8 31043 31053 31055
mp 31044 31045 31056
+ 274 6
= 31058 1
s 19
s 30992
= 31061 1
s 20
s 30990
= 31064 1
+ 17 9
+ 133 27820
= 31067 134
refl 31066
law 31069
subst 31068 9 29409 29429 31070
= 1 31067
addS 17 8
law 31073
subst 31072 31066 31063 31074 31070
subst 31065 31066 31038 31071 31075
= 31061 214
refl 31060
law 31078
subst 31077 19 20 13324 31079
subst 31062 31063 31038 31076 31080
addS 18 1
law 31082
subst 31059 31060 31038 31081 31083
intro 31084
gen 31085
mp 31041 31057 31086
gen 31087
gen 31088
mp 24 31036 31089
intro 31090
+ 214 5
= 29409 31092
imp 14 31093
all 31094
= 27232 2
ind 14
= 1 26732
refl 2
law 31099
subst 31098 2 1 24411 31100
subst 30475 1 2 31101 27236
mp 31096 31097 31102
s 13
+ 6 17
= 1 31105
spec 11 1 13324
spec 10 5 31107
refl 31092
law 31109
subst 31106 31092 31104 31108 31110
= 27820 214
refl 9
law 31113
subst 31112 8 13 13324 31114
subst 29422 31104 31092 31111 31115
subst 29687 9 31092 31116 29426
intro 31117
gen 31118
mp 31095 31103 31119
gen 31120
mp 16 31091 31121
intro 31122
+ 6 214
s 29409
= 31124 31125
imp 10 31126
all 31127
+ 214 0
= 31129 27233
ind 10
+ 6 0
= 31132 1
subst 29629 1 27232 31052 29651
add0 214
law 31135
subst 31133 214 27233 31134 31136
mp 31130 31131 31137
+ 189 6
= 31139 1
s 7
s 29688
= 31142 1
s 9
s 27820
= 31145 214
refl 31144
law 31147
subst 31146 9 29409 29429 31148
= 31142 214
refl 31141
law 31151
subst 31150 7 9 13324 31152
subst 31143 31144 31125 31149 31153
addS 6 1
law 31155
subst 31140 31141 31125 31154 31156
intro 31157
gen 31158
mp 31128 31138 31159
gen 31160
mp 12 31123 31161
intro 31162
+ 0 214
= 31164 214
imp 3 31165
all 31166
+ 0 0
= 31168 0
ind 3
add0 0
law 31171
mp 31169 31170 31172
+ 0 6
= 31174 1
s 2
s 26732
= 31177 214
refl 31176
law 31179
subst 31178 2 1 13324 31180
addS 0 1
law 31182
subst 31175 31176 214 31181 31183
intro 31184
gen 31185
mp 31167 31173 31186
mp 4 31163 31187"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 10
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 13
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 10 result6
    (link Peanis.Theory.pa target part6.rest 13 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
