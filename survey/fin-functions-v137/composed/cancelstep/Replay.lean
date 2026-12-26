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
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
s 0
+ 7 2
v n10
s 9
= 8 10
bot
imp 11 12
all 13
imp 14 12
s 1
+ 16 2
v n3
* 7 18
s 19
= 17 20
imp 21 12
all 22
imp 23 12
v n4
* 2 20
+ 26 1
= 25 27
imp 28 12
all 29
imp 30 12
imp 31 12
imp 24 32
imp 33 12
z
s 35
s 36
+ 37 2
* 36 1
s 39
= 38 40
imp 41 12
all 42
imp 43 12
* 2 40
+ 45 36
= 0 46
imp 47 12
all 48
imp 49 12
imp 50 12
imp 44 51
imp 52 12
v n8
= 8 54
imp 55 12
all 56
imp 57 12
v n17
* 1 59
s 60
+ 61 2
s 7
* 63 18
s 64
= 62 65
imp 66 12
all 67
imp 68 12
* 2 65
+ 70 60
= 25 71
imp 72 12
all 73
imp 74 12
imp 75 12
imp 69 76
imp 77 12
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
imp 89 12
all 90
imp 91 12
* 2 88
+ 93 25
= 0 94
imp 95 12
all 96
imp 97 12
imp 98 12
imp 92 99
imp 100 12
imp 101 12
imp 82 102
imp 103 12
imp 104 12
imp 53 105
imp 106 12
imp 107 12
all 108
imp 109 12
imp 110 12
all 111
imp 112 12
+ 36 2
= 114 0
imp 115 12
all 116
imp 117 12
= 114 1
imp 118 119
+ 0 2
= 121 36
imp 122 12
all 123
imp 124 12
= 2 35
imp 125 126
imp 127 12
imp 120 128
imp 129 12
+ 36 35
* 131 131
+ 132 36
+ 35 133
* 134 134
+ 135 35
+ 18 136
* 137 137
+ 138 18
+ 36 139
* 140 140
+ 141 36
+ 2 142
* 143 143
+ 144 2
= 0 145
imp 146 12
imp 130 147
imp 148 12
imp 149 12
imp 113 150
imp 151 12
imp 152 12
all 153
imp 154 12
imp 155 12
all 156
imp 157 12
imp 34 158
imp 15 159
all 160
all 161
imp 162 12
imp 6 163
imp 164 12
imp 165 12
all 166
imp 167 12
imp 168 12
all 169
imp 170 12
* 36 0
s 172
= 17 173
imp 174 12
all 175
imp 176 12
* 2 173
+ 178 1
= 18 179
imp 180 12
all 181
imp 182 12
imp 183 12
imp 177 184
imp 185 12
s 18
+ 187 2
= 188 54
imp 189 12
all 190
imp 191 12
v n5
* 187 193
s 194
= 8 195
imp 196 12
all 197
imp 198 12
* 2 195
+ 200 0
= 85 201
imp 202 12
all 203
imp 204 12
imp 205 12
imp 199 206
imp 207 12
s 187
* 209 193
s 210
= 17 211
imp 212 12
all 213
imp 214 12
* 2 211
+ 216 1
= 85 217
imp 218 12
all 219
imp 220 12
imp 221 12
imp 215 222
imp 223 12
+ 18 0
* 225 225
+ 226 18
= 193 227
= 25 5
v n15
s 230
= 8 231
imp 232 12
all 233
imp 234 12
v n9
s 236
= 38 237
imp 238 12
all 239
imp 240 12
* 1 2
= 242 10
imp 243 12
all 244
imp 245 12
= 2 36
imp 247 12
= 2 237
imp 248 249
imp 246 250
all 251
imp 252 12
imp 241 253
imp 254 12
* 237 2
= 256 230
imp 257 12
all 258
imp 259 12
= 256 0
imp 261 12
all 262
imp 263 12
imp 264 12
imp 260 265
imp 266 12
imp 267 12
imp 255 268
imp 269 12
v n21
s 271
v n12
* 272 273
v n14
= 274 275
v n11
v n7
+ 54 278
* 279 279
+ 280 54
+ 236 281
* 282 282
+ 283 236
+ 9 284
* 285 285
+ 286 9
+ 277 287
* 288 288
+ 289 277
+ 273 290
* 291 291
+ 292 273
s 293
+ 294 2
v n18
* 231 296
s 297
= 295 298
imp 299 12
all 300
imp 301 12
v n19
* 2 298
+ 304 293
= 303 305
imp 306 12
all 307
imp 308 12
imp 309 12
imp 302 310
imp 311 12
+ 0 1
* 313 313
+ 314 0
+ 18 315
* 316 316
+ 317 18
+ 25 318
* 319 319
+ 320 25
+ 193 321
* 322 322
+ 323 193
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
imp 334 12
all 335
imp 336 12
* 2 333
+ 338 327
= 303 339
imp 340 12
all 341
imp 342 12
imp 343 12
imp 337 344
imp 345 12
* 277 25
* 9 193
+ 236 0
+ 54 18
+ 278 2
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
imp 368 12
imp 346 369
imp 370 12
imp 371 12
imp 312 372
imp 373 12
imp 374 12
imp 276 375
imp 376 12
imp 377 12
all 378
imp 379 12
imp 380 12
all 381
imp 382 12
imp 383 12
all 384
imp 385 12
imp 386 12
all 387
imp 388 12
imp 389 12
all 390
imp 391 12
imp 392 12
all 393
imp 394 12
imp 395 12
all 396
imp 397 12
imp 398 12
all 399
imp 400 12
imp 401 12
all 402
imp 403 12
imp 404 12
all 405
imp 406 12
imp 407 12
all 408
imp 409 12
imp 410 12
all 411
imp 412 12
imp 413 12
all 414
imp 415 12
imp 270 416
imp 270 12
* 7 193
s 419
= 17 420
imp 421 12
all 422
imp 423 12
* 2 420
+ 425 1
= 85 426
imp 427 12
all 428
imp 429 12
imp 430 12
imp 424 431
imp 432 12
+ 0 5
* 434 434
+ 435 0
+ 18 436
* 437 437
+ 438 18
+ 25 439
* 440 440
+ 441 25
+ 193 442
* 443 443
+ 444 193
= 85 445
imp 446 12
all 447
imp 448 12
imp 449 12
all 450
imp 451 12
imp 452 12
all 453
imp 454 12
imp 455 12
all 456
imp 457 12
imp 458 12
all 459
imp 460 12
imp 461 12
all 462
imp 463 12
imp 464 12
imp 433 465
imp 466 12
imp 418 467
imp 468 12
imp 417 469
imp 470 12
imp 34 471
imp 235 472
all 473
all 474
imp 475 12
imp 229 476
imp 477 12
imp 478 12
imp 228 479
imp 480 12
imp 481 12
all 482
imp 483 12
imp 484 12
all 485
imp 486 12
imp 487 12
all 488
imp 489 12
imp 490 12
all 491
imp 492 12
imp 224 493
imp 208 494
imp 192 495
all 496
all 497
all 498
s 193
* 500 0
s 501
= 84 502
imp 503 12
all 504
imp 505 12
* 2 502
+ 507 25
= 18 508
imp 509 12
all 510
imp 511 12
imp 512 12
imp 506 513
imp 514 12
= 193 5
imp 34 464
imp 15 517
all 518
all 519
imp 520 12
imp 516 521
imp 522 12
imp 523 12
all 524
imp 525 12
imp 526 12
all 527
imp 528 12
imp 529 12
imp 515 530
imp 531 12
imp 532 12
imp 499 533
imp 534 12
imp 535 12
imp 186 536
imp 537 12
imp 538 12
imp 171 539
imp 540 12
imp 541 12
all 542
imp 543 12
imp 544 12
all 545
imp 546 12
imp 547 12
all 548
imp 549 12
imp 550 12
all 551
imp 552 12
all 553
all 554
all 555
s 273
= 8 557
imp 558 12
all 559
imp 560 12
* 1 303
s 562
+ 563 2
= 564 65
imp 565 12
all 566
imp 567 12
+ 70 562
= 25 569
imp 570 12
all 571
imp 572 12
imp 573 12
imp 568 574
imp 575 12
imp 34 576
imp 58 577
all 578
all 579
imp 580 102
imp 581 12
imp 582 12
imp 53 583
imp 584 12
imp 585 12
all 586
imp 587 12
imp 588 12
all 589
imp 590 12
imp 591 150
imp 592 12
imp 593 12
all 594
imp 595 12
imp 596 12
all 597
imp 598 12
imp 34 599
imp 561 600
all 601
all 602
imp 603 12
imp 516 604
imp 605 12
imp 606 12
all 607
imp 608 12
imp 609 12
all 610
imp 611 12
* 36 193
s 613
= 84 614
imp 615 12
all 616
imp 617 12
* 2 614
+ 619 25
= 85 620
imp 621 12
all 622
imp 623 12
imp 624 12
imp 618 625
imp 626 12
= 188 9
imp 628 12
all 629
imp 630 12
* 187 54
s 632
= 8 633
imp 634 12
all 635
imp 636 12
* 2 633
+ 638 0
= 236 639
imp 640 12
all 641
imp 642 12
imp 643 12
imp 637 644
imp 645 12
* 209 54
s 647
= 17 648
imp 649 12
all 650
imp 651 12
* 2 648
+ 653 1
= 236 654
imp 655 12
all 656
imp 657 12
imp 658 12
imp 652 659
imp 660 12
s 59
= 8 662
imp 663 12
all 664
imp 665 12
= 256 59
imp 667 12
all 668
imp 669 12
imp 670 265
imp 671 12
imp 672 12
imp 255 673
imp 674 12
imp 675 416
imp 675 12
imp 677 467
imp 678 12
imp 676 679
imp 680 12
imp 34 681
imp 666 682
all 683
all 684
imp 685 12
imp 229 686
imp 687 12
imp 688 12
imp 228 689
imp 690 12
imp 691 12
all 692
imp 693 12
imp 694 12
all 695
imp 696 12
imp 697 12
all 698
imp 699 12
imp 700 12
all 701
imp 702 12
imp 661 703
imp 646 704
imp 631 705
all 706
all 707
all 708
s 278
* 710 193
s 711
= 188 712
imp 713 12
all 714
imp 715 12
* 2 712
+ 717 18
= 85 718
imp 719 12
all 720
imp 721 12
imp 722 12
imp 716 723
imp 724 12
imp 561 517
all 726
all 727
imp 728 12
imp 229 729
imp 730 12
imp 731 12
all 732
imp 733 12
imp 734 12
all 735
imp 736 12
imp 737 12
imp 725 738
imp 739 12
imp 740 12
imp 709 741
imp 742 12
imp 743 12
imp 627 744
imp 745 12
imp 746 12
imp 612 747
imp 748 12
= 8 710
imp 750 12
all 751
imp 752 12
s 54
= 17 754
imp 755 12
all 756
imp 757 12
s 315
+ 759 2
* 10 330
s 761
= 760 762
imp 763 12
all 764
imp 765 12
* 2 762
+ 767 315
= 275 768
imp 769 12
all 770
imp 771 12
imp 772 12
imp 766 773
imp 774 12
+ 25 18
* 776 776
+ 777 25
+ 193 778
* 779 779
+ 780 193
+ 85 781
* 782 782
+ 783 85
+ 278 784
* 785 785
+ 786 278
+ 54 787
* 788 788
+ 789 54
s 790
+ 791 2
* 237 1
s 793
= 792 794
imp 795 12
all 796
imp 797 12
* 2 794
+ 799 790
= 0 800
imp 801 12
all 802
imp 803 12
imp 804 12
imp 798 805
imp 806 12
imp 807 12
imp 775 808
imp 809 12
imp 810 12
all 811
imp 812 12
imp 813 12
all 814
imp 815 12
imp 816 12
all 817
imp 818 12
imp 819 12
all 820
imp 821 12
imp 822 12
all 823
imp 824 12
imp 825 12
all 826
imp 827 12
imp 828 12
all 829
imp 830 12
imp 831 12
all 832
imp 833 12
imp 758 834
imp 753 835
imp 749 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
v n16
s 847
* 848 59
s 849
= 760 850
imp 851 12
all 852
imp 853 12
* 2 850
+ 855 315
= 296 856
imp 857 12
all 858
imp 859 12
imp 860 12
imp 854 861
imp 862 12
+ 9 236
* 864 864
+ 865 9
+ 277 866
* 867 867
+ 868 277
+ 273 869
* 870 870
+ 871 273
+ 330 872
* 873 873
+ 874 330
+ 275 875
* 876 876
+ 877 275
s 878
+ 879 2
* 231 1
s 881
= 880 882
imp 883 12
all 884
imp 885 12
* 2 882
+ 887 878
= 0 888
imp 889 12
all 890
imp 891 12
imp 892 12
imp 886 893
imp 894 12
imp 895 12
imp 863 896
imp 897 12
imp 898 12
all 899
imp 900 12
imp 901 12
all 902
imp 903 12
= 792 882
imp 905 12
all 906
imp 907 12
+ 887 790
= 0 909
imp 910 12
all 911
imp 912 12
imp 913 12
imp 908 914
imp 915 12
imp 916 12
imp 863 917
imp 918 12
imp 919 12
all 920
imp 921 12
imp 922 12
all 923
imp 924 12
= 277 193
= 9 25
= 236 18
= 54 0
= 278 1
= 85 2
imp 931 12
imp 930 932
imp 933 12
imp 934 12
imp 929 935
imp 936 12
imp 937 12
imp 928 938
imp 939 12
imp 940 12
imp 927 941
imp 942 12
imp 943 12
imp 926 944
imp 945 12
imp 925 946
imp 904 947
all 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
all 963
= 8 754
imp 965 12
all 966
imp 967 12
* 36 278
s 969
= 760 970
imp 971 12
all 972
imp 973 12
* 2 970
+ 975 315
= 54 976
imp 977 12
all 978
imp 979 12
imp 980 12
imp 974 981
imp 982 12
* 83 1
s 984
= 188 985
imp 986 12
all 987
imp 988 12
* 2 985
+ 990 18
= 0 991
imp 992 12
all 993
imp 994 12
imp 995 12
imp 989 996
imp 997 12
imp 998 12
imp 983 999
imp 1000 12
imp 1001 12
all 1002
imp 1003 12
imp 1004 12
all 1005
imp 1006 12
* 1 230
s 1008
+ 1009 2
= 1010 65
imp 1011 12
all 1012
imp 1013 12
+ 70 1008
= 25 1015
imp 1016 12
all 1017
imp 1018 12
imp 1019 12
imp 1014 1020
imp 1021 12
imp 34 1022
imp 58 1023
all 1024
all 1025
imp 1026 102
imp 1027 12
imp 1028 12
imp 53 1029
imp 1030 12
imp 1031 12
all 1032
imp 1033 12
imp 1034 12
all 1035
imp 1036 12
imp 1037 150
imp 1038 12
imp 1039 12
all 1040
imp 1041 12
imp 1042 12
all 1043
imp 1044 12
imp 1007 1045
imp 968 1046
imp 749 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
= 85 5
= 8 331
imp 1059 12
all 1060
imp 1061 12
v n20
* 1 1063
s 1064
+ 1065 2
= 1066 65
imp 1067 12
all 1068
imp 1069 12
+ 70 1064
= 25 1071
imp 1072 12
all 1073
imp 1074 12
imp 1075 12
imp 1070 1076
imp 1077 12
imp 34 1078
imp 58 1079
all 1080
all 1081
imp 1082 102
imp 1083 12
imp 1084 12
imp 53 1085
imp 1086 12
imp 1087 12
all 1088
imp 1089 12
imp 1090 12
all 1091
imp 1092 12
imp 1093 150
imp 1094 12
imp 1095 12
all 1096
imp 1097 12
imp 1098 12
all 1099
imp 1100 12
imp 34 1101
imp 1062 1102
all 1103
all 1104
imp 1105 12
imp 1058 1106
imp 1107 12
imp 1108 12
all 1109
imp 1110 12
imp 1111 12
all 1112
imp 1113 12
+ 500 2
* 36 85
s 1116
= 1115 1117
imp 1118 12
all 1119
imp 1120 12
* 2 1117
+ 1122 193
= 278 1123
imp 1124 12
all 1125
imp 1126 12
imp 1127 12
imp 1121 1128
imp 1129 12
= 188 277
imp 1131 12
all 1132
imp 1133 12
* 187 236
s 1135
= 8 1136
imp 1137 12
all 1138
imp 1139 12
* 2 1136
+ 1141 0
= 9 1142
imp 1143 12
all 1144
imp 1145 12
imp 1146 12
imp 1140 1147
imp 1148 12
* 209 236
s 1150
= 17 1151
imp 1152 12
all 1153
imp 1154 12
* 2 1151
+ 1156 1
= 9 1157
imp 1158 12
all 1159
imp 1160 12
imp 1161 12
imp 1155 1162
imp 1163 12
s 296
= 8 1165
imp 1166 12
all 1167
imp 1168 12
= 256 296
imp 1170 12
all 1171
imp 1172 12
imp 1173 265
imp 1174 12
imp 1175 12
imp 255 1176
imp 1177 12
imp 1178 416
imp 1178 12
imp 1180 467
imp 1181 12
imp 1179 1182
imp 1183 12
imp 34 1184
imp 1169 1185
all 1186
all 1187
imp 1188 12
imp 229 1189
imp 1190 12
imp 1191 12
imp 228 1192
imp 1193 12
imp 1194 12
all 1195
imp 1196 12
imp 1197 12
all 1198
imp 1199 12
imp 1200 12
all 1201
imp 1202 12
imp 1203 12
all 1204
imp 1205 12
imp 1164 1206
imp 1149 1207
imp 1134 1208
all 1209
all 1210
all 1211
* 754 85
s 1213
= 84 1214
imp 1215 12
all 1216
imp 1217 12
* 2 1214
+ 1219 25
= 278 1220
imp 1221 12
all 1222
imp 1223 12
imp 1224 12
imp 1218 1225
imp 1226 12
imp 1062 517
all 1228
all 1229
imp 1230 12
imp 516 1231
imp 1232 12
imp 1233 12
all 1234
imp 1235 12
imp 1236 12
all 1237
imp 1238 12
imp 1239 12
imp 1227 1240
imp 1241 12
imp 1242 12
imp 1212 1243
imp 1244 12
imp 1245 12
imp 1130 1246
imp 1247 12
imp 1248 12
imp 1114 1249
imp 1250 12
= 8 237
imp 1252 12
all 1253
imp 1254 12
s 500
* 1256 54
s 1257
= 760 1258
imp 1259 12
all 1260
imp 1261 12
* 2 1258
+ 1263 315
= 236 1264
imp 1265 12
all 1266
imp 1267 12
imp 1268 12
imp 1262 1269
imp 1270 12
imp 1271 999
imp 1272 12
imp 1273 12
all 1274
imp 1275 12
imp 1276 12
all 1277
imp 1278 12
= 38 187
imp 1280 12
all 1281
imp 1282 12
= 242 83
imp 1284 12
all 1285
imp 1286 12
= 2 187
imp 248 1288
imp 1287 1289
all 1290
imp 1291 12
imp 1283 1292
imp 1293 12
* 187 2
= 1295 236
imp 1296 12
all 1297
imp 1298 12
= 1295 0
imp 1300 12
all 1301
imp 1302 12
imp 1303 12
imp 1299 1304
imp 1305 12
imp 1306 12
imp 1294 1307
imp 1308 12
* 231 273
= 1310 275
* 1165 271
s 1312
= 760 1313
imp 1314 12
all 1315
imp 1316 12
v n22
* 2 1313
+ 1319 315
= 1318 1320
imp 1321 12
all 1322
imp 1323 12
imp 1324 12
imp 1317 1325
imp 1326 12
* 662 1
s 1328
= 880 1329
imp 1330 12
all 1331
imp 1332 12
* 2 1329
+ 1334 878
= 0 1335
imp 1336 12
all 1337
imp 1338 12
imp 1339 12
imp 1333 1340
imp 1341 12
imp 1342 12
imp 1327 1343
imp 1344 12
imp 1345 12
all 1346
imp 1347 12
imp 1348 12
all 1349
imp 1350 12
imp 1327 917
imp 1352 12
imp 1353 12
all 1354
imp 1355 12
imp 1356 12
all 1357
imp 1358 12
imp 1359 369
imp 1360 12
imp 1361 12
imp 1351 1362
imp 1363 12
imp 1364 12
imp 1311 1365
imp 1366 12
imp 1367 12
all 1368
imp 1369 12
imp 1370 12
all 1371
imp 1372 12
imp 1373 12
all 1374
imp 1375 12
imp 1376 12
all 1377
imp 1378 12
imp 1379 12
all 1380
imp 1381 12
imp 1382 12
all 1383
imp 1384 12
imp 1385 12
all 1386
imp 1387 12
imp 1388 12
all 1389
imp 1390 12
imp 1391 12
all 1392
imp 1393 12
imp 1394 12
all 1395
imp 1396 12
imp 1397 12
all 1398
imp 1399 12
imp 1400 12
all 1401
imp 1402 12
imp 1403 12
all 1404
imp 1405 12
imp 1309 1406
imp 1309 12
* 500 54
s 1409
= 760 1410
imp 1411 12
all 1412
imp 1413 12
* 2 1410
+ 1415 315
= 236 1416
imp 1417 12
all 1418
imp 1419 12
imp 1420 12
imp 1414 1421
imp 1422 12
imp 1423 999
imp 1424 12
imp 1425 12
all 1426
imp 1427 12
imp 1428 12
all 1429
imp 1430 12
imp 1431 465
imp 1432 12
imp 1408 1433
imp 1434 12
imp 1407 1435
imp 1436 12
imp 1279 1437
imp 1255 1438
imp 192 1439
imp 1251 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
all 1449
all 1450
imp 1451 12
imp 1057 1452
imp 1453 12
imp 1454 12
imp 964 1455
imp 1456 12
imp 1457 12
imp 846 1458
imp 1459 12
imp 1460 12
imp 556 1461
imp 1462 12
= 275 5
= 8 272
imp 1465 12
all 1466
imp 1467 12
v n28
* 1 1469
s 1470
+ 1471 2
= 1472 65
imp 1473 12
all 1474
imp 1475 12
+ 70 1470
= 25 1477
imp 1478 12
all 1479
imp 1480 12
imp 1481 12
imp 1476 1482
imp 1483 12
imp 34 1484
imp 58 1485
all 1486
all 1487
imp 1488 102
imp 1489 12
imp 1490 12
imp 53 1491
imp 1492 12
imp 1493 12
all 1494
imp 1495 12
imp 1496 12
all 1497
imp 1498 12
imp 1499 150
imp 1500 12
imp 1501 12
all 1502
imp 1503 12
imp 1504 12
all 1505
imp 1506 12
imp 34 1507
imp 1468 1508
all 1509
all 1510
imp 1511 12
imp 1464 1512
imp 1513 12
imp 1514 12
all 1515
imp 1516 12
imp 1517 12
all 1518
imp 1519 12
+ 331 2
* 36 275
s 1522
= 1521 1523
imp 1524 12
all 1525
imp 1526 12
* 2 1523
+ 1528 330
= 230 1529
imp 1530 12
all 1531
imp 1532 12
imp 1533 12
imp 1527 1534
imp 1535 12
= 188 303
imp 1537 12
all 1538
imp 1539 12
* 187 59
s 1541
= 8 1542
imp 1543 12
all 1544
imp 1545 12
* 2 1542
+ 1547 0
= 296 1548
imp 1549 12
all 1550
imp 1551 12
imp 1552 12
imp 1546 1553
imp 1554 12
* 209 59
s 1556
= 17 1557
imp 1558 12
all 1559
imp 1560 12
* 2 1557
+ 1562 1
= 296 1563
imp 1564 12
all 1565
imp 1566 12
imp 1567 12
imp 1561 1568
imp 1569 12
v n26
s 1571
= 8 1572
imp 1573 12
all 1574
imp 1575 12
= 256 1571
imp 1577 12
all 1578
imp 1579 12
imp 1580 265
imp 1581 12
imp 1582 12
imp 255 1583
imp 1584 12
imp 1585 416
imp 1585 12
imp 1587 467
imp 1588 12
imp 1586 1589
imp 1590 12
imp 34 1591
imp 1576 1592
all 1593
all 1594
imp 1595 12
imp 229 1596
imp 1597 12
imp 1598 12
imp 228 1599
imp 1600 12
imp 1601 12
all 1602
imp 1603 12
imp 1604 12
all 1605
imp 1606 12
imp 1607 12
all 1608
imp 1609 12
imp 1610 12
all 1611
imp 1612 12
imp 1570 1613
imp 1555 1614
imp 1540 1615
all 1616
all 1617
all 1618
+ 557 2
* 848 275
s 1621
= 1620 1622
imp 1623 12
all 1624
imp 1625 12
* 2 1622
+ 1627 273
= 230 1628
imp 1629 12
all 1630
imp 1631 12
imp 1632 12
imp 1626 1633
imp 1634 12
= 330 5
imp 1468 517
all 1637
all 1638
imp 1639 12
imp 1636 1640
imp 1641 12
imp 1642 12
all 1643
imp 1644 12
imp 1645 12
all 1646
imp 1647 12
imp 1648 12
imp 1635 1649
imp 1650 12
imp 1651 12
imp 1619 1652
imp 1653 12
imp 1654 12
imp 1536 1655
imp 1656 12
imp 1657 12
imp 1520 1658
imp 1659 12
= 38 296
imp 1661 12
all 1662
imp 1663 12
= 38 277
imp 1665 12
all 1666
imp 1667 12
= 242 273
imp 1669 12
all 1670
imp 1671 12
= 2 277
imp 248 1673
imp 1672 1674
all 1675
imp 1676 12
imp 1668 1677
imp 1678 12
= 114 9
imp 1680 12
all 1681
imp 1682 12
= 8 230
imp 1684 12
all 1685
imp 1686 12
v n23
* 1 1688
s 1689
+ 1690 2
= 1691 65
imp 1692 12
all 1693
imp 1694 12
+ 70 1689
= 25 1696
imp 1697 12
all 1698
imp 1699 12
imp 1700 12
imp 1695 1701
imp 1702 12
imp 34 1703
imp 1687 1704
all 1705
all 1706
* 331 1
s 1708
= 188 1709
imp 1710 12
all 1711
imp 1712 12
* 2 1709
+ 1714 18
= 0 1715
imp 1716 12
all 1717
imp 1718 12
imp 1719 12
imp 1713 1720
imp 1721 12
imp 1722 12
imp 1707 1723
imp 1724 12
imp 1725 12
imp 53 1726
imp 1727 12
imp 1728 12
all 1729
imp 1730 12
imp 1731 12
all 1732
imp 1733 12
* 330 1
+ 0 1735
* 330 2
+ 36 1737
= 1736 1738
imp 1739 12
all 1740
imp 1741 12
imp 1742 12
all 1743
imp 1744 12
imp 1745 12
imp 1734 1746
imp 1747 12
imp 1748 12
all 1749
imp 1750 12
imp 119 12
all 1752
imp 1753 12
= 17 277
imp 1755 12
all 1756
imp 1757 12
= 8 85
imp 1759 12
all 1760
imp 1761 12
v n24
* 1 1763
s 1764
+ 1765 2
= 1766 65
imp 1767 12
all 1768
imp 1769 12
+ 70 1764
= 25 1771
imp 1772 12
all 1773
imp 1774 12
imp 1775 12
imp 1770 1776
imp 1777 12
imp 34 1778
imp 1762 1779
all 1780
all 1781
imp 1782 999
imp 1783 12
imp 1784 12
imp 53 1785
imp 1786 12
imp 1787 12
all 1788
imp 1789 12
imp 1790 12
all 1791
imp 1792 12
* 275 1
+ 0 1794
* 275 2
+ 36 1796
= 1795 1797
imp 1798 12
all 1799
imp 1800 12
imp 1801 12
all 1802
imp 1803 12
imp 1804 12
imp 1793 1805
imp 1806 12
imp 1807 12
all 1808
imp 1809 12
imp 1810 12
imp 1758 1811
imp 1754 1812
all 1813
= 38 236
imp 1815 12
all 1816
imp 1817 12
= 242 9
imp 1819 12
all 1820
imp 1821 12
= 2 236
imp 248 1823
imp 1822 1824
all 1825
imp 1826 12
imp 1818 1827
imp 1828 12
* 236 2
= 1830 59
imp 1831 12
all 1832
imp 1833 12
* 277 2
= 1835 236
imp 1836 12
all 1837
imp 1838 12
imp 1839 12
s 754
+ 1841 2
= 1842 848
imp 1843 12
all 1844
imp 1845 12
+ 236 2
= 1847 754
imp 1848 12
all 1849
imp 1850 12
= 114 278
imp 1852 12
all 1853
imp 1854 12
+ 710 2
= 1856 662
imp 1857 12
all 1858
imp 1859 12
= 3 237
imp 1861 12
all 1862
imp 1863 12
= 38 1
imp 1865 12
all 1866
imp 1867 12
= 242 0
imp 1869 12
all 1870
imp 1871 12
= 2 1
imp 248 1873
imp 1872 1874
all 1875
imp 1876 12
imp 1868 1877
imp 1878 12
= 242 296
imp 1880 12
all 1881
imp 1882 12
= 242 54
imp 1884 12
all 1885
imp 1886 12
imp 1883 1887
imp 1879 1888
imp 1864 1889
all 1890
= 1830 278
imp 1892 12
all 1893
imp 1894 12
* 9 2
= 1896 278
imp 1897 12
all 1898
imp 1899 12
* 9 236
* 1901 2
= 1902 278
imp 1903 12
all 1904
imp 1905 12
imp 1900 1906
s 10
* 1908 847
s 1909
= 760 1910
imp 1911 12
all 1912
imp 1913 12
* 2 1910
+ 1915 315
= 59 1916
imp 1917 12
all 1918
imp 1919 12
imp 1920 12
imp 1914 1921
imp 1922 12
imp 1923 808
imp 1924 12
imp 1925 12
all 1926
imp 1927 12
imp 1928 12
all 1929
imp 1930 12
= 38 754
imp 1932 12
all 1933
imp 1934 12
= 242 237
imp 1936 12
all 1937
imp 1938 12
= 2 754
imp 248 1940
imp 1939 1941
all 1942
imp 1943 12
imp 1935 1944
imp 1945 12
* 754 2
= 1947 59
imp 1948 12
all 1949
imp 1950 12
= 1947 278
imp 1952 12
all 1953
imp 1954 12
imp 1955 12
imp 1951 1956
imp 1957 12
imp 1958 12
imp 1946 1959
imp 1960 12
s 1063
* 1962 273
= 1963 303
s 1688
v n29
* 1965 1966
s 1967
= 760 1968
imp 1969 12
all 1970
imp 1971 12
v n30
* 2 1968
+ 1974 315
= 1973 1975
imp 1976 12
all 1977
imp 1978 12
imp 1979 12
imp 1972 1980
imp 1981 12
s 1318
* 1983 1
s 1984
= 880 1985
imp 1986 12
all 1987
imp 1988 12
* 2 1985
+ 1990 878
= 0 1991
imp 1992 12
all 1993
imp 1994 12
imp 1995 12
imp 1989 1996
imp 1997 12
imp 1998 12
imp 1982 1999
imp 2000 12
imp 2001 12
all 2002
imp 2003 12
imp 2004 12
all 2005
imp 2006 12
imp 1982 917
imp 2008 12
imp 2009 12
all 2010
imp 2011 12
imp 2012 12
all 2013
imp 2014 12
+ 275 330
* 2016 2016
+ 2017 275
+ 230 2018
* 2019 2019
+ 2020 230
+ 847 2021
* 2022 2022
+ 2023 847
+ 59 2024
* 2025 2025
+ 2026 59
+ 296 2027
* 2028 2028
+ 2029 296
= 2030 367
imp 2031 12
imp 2015 2032
imp 2033 12
imp 2034 12
imp 2007 2035
imp 2036 12
imp 2037 12
imp 1964 2038
imp 2039 12
imp 2040 12
all 2041
imp 2042 12
imp 2043 12
all 2044
imp 2045 12
imp 2046 12
all 2047
imp 2048 12
imp 2049 12
all 2050
imp 2051 12
imp 2052 12
all 2053
imp 2054 12
imp 2055 12
all 2056
imp 2057 12
imp 2058 12
all 2059
imp 2060 12
imp 2061 12
all 2062
imp 2063 12
imp 2064 12
all 2065
imp 2066 12
imp 2067 12
all 2068
imp 2069 12
imp 2070 12
all 2071
imp 2072 12
imp 2073 12
all 2074
imp 2075 12
imp 2076 12
all 2077
imp 2078 12
imp 1961 2079
imp 1961 12
* 10 847
s 2082
= 760 2083
imp 2084 12
all 2085
imp 2086 12
* 2 2083
+ 2088 315
= 59 2089
imp 2090 12
all 2091
imp 2092 12
imp 2093 12
imp 2087 2094
imp 2095 12
imp 2096 808
imp 2097 12
imp 2098 12
all 2099
imp 2100 12
imp 2101 12
all 2102
imp 2103 12
+ 278 85
* 2105 2105
+ 2106 278
+ 54 2107
* 2108 2108
+ 2109 54
+ 236 2110
* 2111 2111
+ 2112 236
+ 9 2113
* 2114 2114
+ 2115 9
+ 277 2116
* 2117 2117
+ 2118 277
= 2119 445
imp 2120 12
all 2121
imp 2122 12
imp 2123 12
all 2124
imp 2125 12
imp 2126 12
all 2127
imp 2128 12
imp 2129 12
all 2130
imp 2131 12
imp 2132 12
all 2133
imp 2134 12
imp 2135 12
all 2136
imp 2137 12
imp 2138 12
imp 2104 2139
imp 2140 12
imp 2081 2141
imp 2142 12
imp 2080 2143
imp 2144 12
+ 231 2
= 2146 1965
imp 2147 12
all 2148
imp 2149 12
+ 847 2
= 2151 230
imp 2152 12
all 2153
imp 2154 12
s 1763
= 1856 2156
imp 2157 12
all 2158
imp 2159 12
= 3 847
imp 2161 12
all 2162
imp 2163 12
v n25
= 242 2165
imp 2166 12
all 2167
imp 2168 12
imp 2169 1887
imp 1879 2170
imp 2164 2171
all 2172
* 847 2
= 2174 278
imp 2175 12
all 2176
imp 2177 12
* 59 2
= 2179 278
imp 2180 12
all 2181
imp 2182 12
* 59 847
* 2184 2
= 2185 278
imp 2186 12
all 2187
imp 2188 12
imp 2183 2189
* 662 1688
s 2191
= 760 2192
imp 2193 12
all 2194
imp 2195 12
* 2 2192
+ 2197 315
= 1763 2198
imp 2199 12
all 2200
imp 2201 12
imp 2202 12
imp 2196 2203
imp 2204 12
imp 2205 808
imp 2206 12
imp 2207 12
all 2208
imp 2209 12
imp 2210 12
all 2211
imp 2212 12
+ 271 2
= 2214 36
imp 2215 12
all 2216
imp 2217 12
= 0 35
imp 2218 2219
= 54 35
imp 2221 2219
* 1 1571
s 2223
+ 2224 2
= 2225 65
imp 2226 12
all 2227
imp 2228 12
+ 70 2223
= 25 2230
imp 2231 12
all 2232
imp 2233 12
imp 2234 12
imp 2229 2235
imp 2236 12
imp 34 2237
imp 58 2238
all 2239
all 2240
= 188 88
imp 2242 12
all 2243
imp 2244 12
+ 93 18
= 0 2246
imp 2247 12
all 2248
imp 2249 12
imp 2250 12
imp 2245 2251
imp 2252 12
imp 2253 12
imp 2241 2254
imp 2255 12
imp 2256 12
imp 53 2257
imp 2258 12
imp 2259 12
all 2260
imp 2261 12
imp 2262 12
all 2263
imp 2264 12
* 2 1
= 2266 236
imp 2267 12
imp 2265 2268
imp 2269 12
imp 2270 12
all 2271
imp 2272 12
= 38 271
imp 2274 12
all 2275
imp 2276 12
imp 2221 12
* 271 2
= 2279 1
imp 2280 12
all 2281
imp 2282 12
imp 2283 12
imp 2278 2284
imp 2277 2285
imp 2286 12
imp 2273 2287
imp 2288 12
imp 2289 12
imp 2222 2290
imp 2291 12
imp 2292 12
imp 2220 2293
imp 2294 12
imp 2295 12
all 2296
imp 2297 12
= 1 35
imp 2218 2299
= 278 35
imp 2301 2299
= 8 278
imp 2303 12
all 2304
imp 2305 12
imp 2306 2238
all 2307
all 2308
* 500 1
s 2310
= 188 2311
imp 2312 12
all 2313
imp 2314 12
* 2 2311
+ 2316 18
= 0 2317
imp 2318 12
all 2319
imp 2320 12
imp 2321 12
imp 2315 2322
imp 2323 12
imp 2324 12
imp 2309 2325
imp 2326 12
imp 2327 12
imp 53 2328
imp 2329 12
imp 2330 12
all 2331
imp 2332 12
imp 2333 12
all 2334
imp 2335 12
= 2266 54
imp 2337 12
imp 2336 2338
imp 2339 12
imp 2340 12
all 2341
imp 2342 12
imp 2301 12
imp 2344 2284
imp 2277 2345
imp 2346 12
imp 2343 2347
imp 2348 12
imp 2349 12
imp 2302 2350
imp 2351 12
imp 2352 12
imp 2300 2353
imp 2354 12
imp 2355 12
all 2356
imp 2357 12
= 1 2
imp 2358 2359
imp 2298 2360
all 2361
all 2362
imp 2213 2363
imp 2190 2364
imp 2178 2365
imp 2173 2366
imp 2160 2367
imp 1855 2368
imp 2155 2369
imp 2150 2370
all 2371
all 2372
all 2373
all 2374
all 2375
all 2376
all 2377
= 710 54
imp 2379 12
+ 275 2
= 2381 36
imp 2382 12
all 2383
imp 2384 12
imp 2385 2219
imp 580 2254
imp 2387 12
imp 2388 12
imp 53 2389
imp 2390 12
imp 2391 12
all 2392
imp 2393 12
imp 2394 12
all 2395
imp 2396 12
imp 2397 2268
imp 2398 12
imp 2399 12
all 2400
imp 2401 12
= 38 275
imp 2403 12
all 2404
imp 2405 12
= 1796 1
imp 2407 12
all 2408
imp 2409 12
imp 2410 12
imp 2278 2411
imp 2406 2412
imp 2413 12
imp 2402 2414
imp 2415 12
imp 2416 12
imp 2222 2417
imp 2418 12
imp 2419 12
imp 2386 2420
imp 2421 12
imp 2422 12
all 2423
imp 2424 12
imp 2385 2299
imp 2306 577
all 2427
all 2428
imp 2429 2325
imp 2430 12
imp 2431 12
imp 53 2432
imp 2433 12
imp 2434 12
all 2435
imp 2436 12
imp 2437 12
all 2438
imp 2439 12
imp 2440 2338
imp 2441 12
imp 2442 12
all 2443
imp 2444 12
imp 2344 2411
imp 2406 2446
imp 2447 12
imp 2445 2448
imp 2449 12
imp 2450 12
imp 2302 2451
imp 2452 12
imp 2453 12
imp 2426 2454
imp 2455 12
imp 2456 12
all 2457
imp 2458 12
imp 2459 2359
imp 2425 2460
all 2461
all 2462
imp 2380 2463
imp 2378 2464
imp 2145 2465
imp 1931 2466
imp 1907 2467
imp 1895 2468
imp 1891 2469
imp 1860 2470
imp 1855 2471
imp 1851 2472
imp 1846 2473
imp 1840 2474
imp 1834 2475
imp 1829 2476
imp 1814 2477
imp 1751 2478
imp 1683 2479
imp 1679 2480
imp 1664 2481
imp 1660 2482
all 2483
all 2484
all 2485
all 2486
all 2487
all 2488
all 2489
all 2490
all 2491
all 2492
all 2493
all 2494
all 2495
all 2496
all 2497
all 2498
all 2499
all 2500
imp 2379 2463
imp 2145 2502
imp 1931 2503
imp 1907 2504
imp 1895 2505
imp 1891 2506
imp 1860 2507
imp 1855 2508
imp 1851 2509
imp 1846 2510
imp 1840 2511
imp 1834 2512
imp 1829 2513
imp 1814 2514
imp 1751 2515
imp 1683 2516
imp 1679 2517
imp 1664 2518
imp 1660 2519
all 2520
all 2521
all 2522
all 2523
all 2524
all 2525
all 2526
all 2527
all 2528
all 2529
all 2530
all 2531
all 2532
all 2533
all 2534
all 2535
all 2536
all 2537
= 278 5
s 275
= 8 2540
imp 2541 12
all 2542
imp 2543 12
* 1 271
s 2545
+ 2546 2
= 2547 65
imp 2548 12
all 2549
imp 2550 12
+ 70 2545
= 25 2552
imp 2553 12
all 2554
imp 2555 12
imp 2556 12
imp 2551 2557
imp 2558 12
imp 34 2559
imp 58 2560
all 2561
all 2562
imp 2563 102
imp 2564 12
imp 2565 12
imp 53 2566
imp 2567 12
imp 2568 12
all 2569
imp 2570 12
imp 2571 12
all 2572
imp 2573 12
imp 2574 150
imp 2575 12
imp 2576 12
all 2577
imp 2578 12
imp 2579 12
all 2580
imp 2581 12
imp 34 2582
imp 2544 2583
all 2584
all 2585
imp 2586 12
imp 2539 2587
imp 2588 12
imp 2589 12
all 2590
imp 2591 12
imp 2592 12
all 2593
imp 2594 12
+ 86 2
= 2596 970
imp 2597 12
all 2598
imp 2599 12
+ 975 85
= 54 2601
imp 2602 12
all 2603
imp 2604 12
imp 2605 12
imp 2600 2606
imp 2607 12
= 188 273
imp 2609 12
all 2610
imp 2611 12
* 187 9
s 2613
= 8 2614
imp 2615 12
all 2616
imp 2617 12
* 2 2614
+ 2619 0
= 277 2620
imp 2621 12
all 2622
imp 2623 12
imp 2624 12
imp 2618 2625
imp 2626 12
* 209 9
s 2628
= 17 2629
imp 2630 12
all 2631
imp 2632 12
* 2 2629
+ 2634 1
= 277 2635
imp 2636 12
all 2637
imp 2638 12
imp 2639 12
imp 2633 2640
imp 2641 12
s 303
= 8 2643
imp 2644 12
all 2645
imp 2646 12
= 256 303
imp 2648 12
all 2649
imp 2650 12
imp 2651 265
imp 2652 12
imp 2653 12
imp 255 2654
imp 2655 12
imp 2656 416
imp 2656 12
imp 2658 467
imp 2659 12
imp 2657 2660
imp 2661 12
imp 34 2662
imp 2647 2663
all 2664
all 2665
imp 2666 12
imp 229 2667
imp 2668 12
imp 2669 12
imp 228 2670
imp 2671 12
imp 2672 12
all 2673
imp 2674 12
imp 2675 12
all 2676
imp 2677 12
imp 2678 12
all 2679
imp 2680 12
imp 2681 12
all 2682
imp 2683 12
imp 2642 2684
imp 2627 2685
imp 2612 2686
all 2687
all 2688
all 2689
* 237 278
s 2691
= 1115 2692
imp 2693 12
all 2694
imp 2695 12
* 2 2692
+ 2697 193
= 54 2698
imp 2699 12
all 2700
imp 2701 12
imp 2702 12
imp 2696 2703
imp 2704 12
imp 2544 517
all 2706
all 2707
imp 2708 12
imp 1058 2709
imp 2710 12
imp 2711 12
all 2712
imp 2713 12
imp 2714 12
all 2715
imp 2716 12
imp 2717 12
imp 2705 2718
imp 2719 12
imp 2720 12
imp 2690 2721
imp 2722 12
imp 2723 12
imp 2608 2724
imp 2725 12
imp 2726 12
imp 2595 2727
imp 2728 12
= 38 25
imp 2730 12
all 2731
imp 2732 12
= 242 193
imp 2734 12
all 2735
imp 2736 12
= 2 25
imp 248 2738
imp 2737 2739
all 2740
imp 2741 12
imp 2733 2742
imp 2743 12
= 114 18
imp 2745 12
all 2746
imp 2747 12
* 1 847
s 2749
+ 2750 2
= 2751 65
imp 2752 12
all 2753
imp 2754 12
+ 70 2749
= 25 2756
imp 2757 12
all 2758
imp 2759 12
imp 2760 12
imp 2755 2761
imp 2762 12
imp 34 2763
imp 58 2764
all 2765
all 2766
imp 2767 2254
imp 2768 12
imp 2769 12
imp 53 2770
imp 2771 12
imp 2772 12
all 2773
imp 2774 12
imp 2775 12
all 2776
imp 2777 12
* 85 1
+ 0 2779
* 85 2
+ 36 2781
= 2780 2782
imp 2783 12
all 2784
imp 2785 12
imp 2786 12
all 2787
imp 2788 12
imp 2789 12
imp 2778 2790
imp 2791 12
imp 2792 12
all 2793
imp 2794 12
= 17 25
imp 2796 12
all 2797
imp 2798 12
imp 1762 79
all 2800
all 2801
imp 2802 999
imp 2803 12
imp 2804 12
imp 53 2805
imp 2806 12
imp 2807 12
all 2808
imp 2809 12
imp 2810 12
all 2811
imp 2812 12
* 278 1
+ 0 2814
* 278 2
+ 36 2816
= 2815 2817
imp 2818 12
all 2819
imp 2820 12
imp 2821 12
all 2822
imp 2823 12
imp 2824 12
imp 2813 2825
imp 2826 12
imp 2827 12
all 2828
imp 2829 12
imp 2830 12
imp 2799 2831
imp 1754 2832
all 2833
= 38 0
imp 2835 12
all 2836
imp 2837 12
= 242 18
imp 2839 12
all 2840
imp 2841 12
= 2 0
imp 248 2843
imp 2842 2844
all 2845
imp 2846 12
imp 2838 2847
imp 2848 12
* 0 2
= 2850 9
imp 2851 12
all 2852
imp 2853 12
* 25 2
= 2855 0
imp 2856 12
all 2857
imp 2858 12
imp 2859 12
+ 754 2
= 2861 848
imp 2862 12
all 2863
imp 2864 12
= 1847 54
imp 2866 12
all 2867
imp 2868 12
= 3 236
imp 2870 12
all 2871
imp 2872 12
imp 2873 1889
all 2874
imp 2104 2463
imp 1907 2876
imp 1895 2877
imp 2875 2878
imp 1860 2879
imp 1855 2880
imp 2869 2881
imp 2865 2882
all 2883
all 2884
all 2885
all 2886
all 2887
all 2888
all 2889
imp 1931 2463
imp 1907 2891
imp 1895 2892
imp 1891 2893
imp 1860 2894
imp 1855 2895
imp 1851 2896
imp 1846 2897
all 2898
all 2899
all 2900
all 2901
all 2902
all 2903
all 2904
imp 2890 2905
imp 2860 2906
imp 2854 2907
imp 2849 2908
imp 2834 2909
imp 2795 2910
imp 2748 2911
imp 2744 2912
imp 1668 2913
imp 2729 2914
all 2915
all 2916
all 2917
all 2918
all 2919
all 2920
all 2921
all 2922
all 2923
all 2924
all 2925
imp 2538 2926
imp 2501 2927
imp 1463 2928"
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
imp 76 42
all 77
all 78
* 8 8
+ 80 5
= 17 81
v n10
s 83
= 72 84
imp 85 39
all 86
imp 87 39
* 71 46
s 89
= 7 90
imp 91 39
all 92
imp 93 39
v n4
* 1 90
+ 96 5
= 95 97
imp 98 39
all 99
imp 100 39
imp 101 39
imp 94 102
imp 103 39
s 0
s 105
+ 106 1
* 105 5
s 108
= 107 109
imp 110 39
all 111
imp 112 39
* 1 109
+ 114 105
= 17 115
imp 116 39
all 117
imp 118 39
imp 119 39
imp 113 120
imp 121 39
v n8
= 72 123
imp 124 39
all 125
imp 126 39
v n17
* 5 128
s 129
+ 130 1
s 71
* 132 46
s 133
= 131 134
imp 135 39
all 136
imp 137 39
* 1 134
+ 139 129
= 95 140
imp 141 39
all 142
imp 143 39
imp 144 39
imp 138 145
imp 146 39
imp 104 147
imp 127 148
all 149
all 150
s 95
+ 152 1
v n6
s 154
* 155 5
s 156
= 153 157
imp 158 39
all 159
imp 160 39
* 1 157
+ 162 95
= 17 163
imp 164 39
all 165
imp 166 39
imp 167 39
imp 161 168
imp 169 39
imp 170 39
imp 151 171
imp 172 39
imp 173 39
imp 122 174
imp 175 39
imp 176 39
all 177
imp 178 39
imp 179 39
all 180
imp 181 39
+ 105 1
= 183 17
imp 184 39
all 185
imp 186 39
= 183 5
imp 187 188
= 25 105
imp 190 39
all 191
imp 192 39
= 1 0
imp 193 194
imp 195 39
imp 189 196
imp 197 39
+ 105 0
* 199 199
+ 200 105
+ 0 201
* 202 202
+ 203 0
+ 46 204
* 205 205
+ 206 46
+ 105 207
* 208 208
+ 209 105
+ 1 210
* 211 211
+ 212 1
= 17 213
imp 214 39
imp 198 215
imp 216 39
imp 217 39
imp 182 218
imp 219 39
imp 220 39
all 221
imp 222 39
imp 223 39
all 224
imp 225 39
imp 104 226
imp 88 227
all 228
all 229
imp 230 39
imp 82 231
imp 232 39
imp 233 39
all 234
imp 235 39
imp 236 39
all 237
imp 238 39
* 105 17
s 240
= 7 241
imp 242 39
all 243
imp 244 39
* 1 241
+ 246 5
= 46 247
imp 248 39
all 249
imp 250 39
imp 251 39
imp 245 252
imp 253 39
s 46
+ 255 1
= 256 123
imp 257 39
all 258
imp 259 39
v n5
* 255 261
s 262
= 72 263
imp 264 39
all 265
imp 266 39
* 1 263
+ 268 17
= 154 269
imp 270 39
all 271
imp 272 39
imp 273 39
imp 267 274
imp 275 39
s 255
* 277 261
s 278
= 7 279
imp 280 39
all 281
imp 282 39
* 1 279
+ 284 5
= 154 285
imp 286 39
all 287
imp 288 39
imp 289 39
imp 283 290
imp 291 39
+ 46 17
* 293 293
+ 294 46
= 261 295
= 95 81
v n15
s 298
= 72 299
imp 300 39
all 301
imp 302 39
v n9
s 304
= 107 305
imp 306 39
all 307
imp 308 39
* 5 1
= 310 84
imp 311 39
all 312
imp 313 39
= 1 105
imp 315 39
= 1 305
imp 316 317
imp 314 318
all 319
imp 320 39
imp 309 321
imp 322 39
* 305 1
= 324 298
imp 325 39
all 326
imp 327 39
= 324 17
imp 329 39
all 330
imp 331 39
imp 332 39
imp 328 333
imp 334 39
imp 335 39
imp 323 336
imp 337 39
v n21
s 339
v n12
* 340 341
v n14
= 342 343
v n11
v n7
+ 123 346
* 347 347
+ 348 123
+ 304 349
* 350 350
+ 351 304
+ 83 352
* 353 353
+ 354 83
+ 345 355
* 356 356
+ 357 345
+ 341 358
* 359 359
+ 360 341
s 361
+ 362 1
v n18
* 299 364
s 365
= 363 366
imp 367 39
all 368
imp 369 39
v n19
* 1 366
+ 372 361
= 371 373
imp 374 39
all 375
imp 376 39
imp 377 39
imp 370 378
imp 379 39
* 18 18
+ 381 17
+ 46 382
* 383 383
+ 384 46
+ 95 385
* 386 386
+ 387 95
+ 261 388
* 389 389
+ 390 261
+ 154 391
* 392 392
+ 393 154
s 394
+ 395 1
v n13
s 397
* 398 364
s 399
= 396 400
imp 401 39
all 402
imp 403 39
* 1 400
+ 405 394
= 371 406
imp 407 39
all 408
imp 409 39
imp 410 39
imp 404 411
imp 412 39
* 345 95
* 83 261
+ 304 17
+ 123 46
+ 346 1
+ 154 5
+ 418 419
* 420 420
+ 421 418
+ 417 422
* 423 423
+ 424 417
+ 416 425
* 426 426
+ 427 416
+ 415 428
* 429 429
+ 430 415
+ 414 431
* 432 432
+ 433 414
= 397 434
imp 435 39
imp 413 436
imp 437 39
imp 438 39
imp 380 439
imp 440 39
imp 441 39
imp 344 442
imp 443 39
imp 444 39
all 445
imp 446 39
imp 447 39
all 448
imp 449 39
imp 450 39
all 451
imp 452 39
imp 453 39
all 454
imp 455 39
imp 456 39
all 457
imp 458 39
imp 459 39
all 460
imp 461 39
imp 462 39
all 463
imp 464 39
imp 465 39
all 466
imp 467 39
imp 468 39
all 469
imp 470 39
imp 471 39
all 472
imp 473 39
imp 474 39
all 475
imp 476 39
imp 477 39
all 478
imp 479 39
imp 480 39
all 481
imp 482 39
imp 338 483
imp 338 39
* 71 261
s 486
= 7 487
imp 488 39
all 489
imp 490 39
* 1 487
+ 492 5
= 154 493
imp 494 39
all 495
imp 496 39
imp 497 39
imp 491 498
imp 499 39
+ 17 81
* 501 501
+ 502 17
+ 46 503
* 504 504
+ 505 46
+ 95 506
* 507 507
+ 508 95
+ 261 509
* 510 510
+ 511 261
= 154 512
imp 513 39
all 514
imp 515 39
imp 516 39
all 517
imp 518 39
imp 519 39
all 520
imp 521 39
imp 522 39
all 523
imp 524 39
imp 525 39
all 526
imp 527 39
imp 528 39
all 529
imp 530 39
imp 531 39
imp 500 532
imp 533 39
imp 485 534
imp 535 39
imp 484 536
imp 537 39
imp 104 538
imp 303 539
all 540
all 541
imp 542 39
imp 297 543
imp 544 39
imp 545 39
imp 296 546
imp 547 39
imp 548 39
all 549
imp 550 39
imp 551 39
all 552
imp 553 39
imp 554 39
all 555
imp 556 39
imp 557 39
all 558
imp 559 39
imp 292 560
imp 276 561
imp 260 562
all 563
all 564
all 565
s 261
* 567 17
s 568
= 153 569
imp 570 39
all 571
imp 572 39
* 1 569
+ 574 95
= 46 575
imp 576 39
all 577
imp 578 39
imp 579 39
imp 573 580
imp 581 39
= 261 81
imp 104 531
imp 88 584
all 585
all 586
imp 587 39
imp 583 588
imp 589 39
imp 590 39
all 591
imp 592 39
imp 593 39
all 594
imp 595 39
imp 596 39
imp 582 597
imp 598 39
imp 599 39
imp 566 600
imp 601 39
imp 602 39
imp 254 603
imp 604 39
imp 605 39
imp 239 606
imp 607 39
imp 608 39
all 609
imp 610 39
imp 611 39
all 612
imp 613 39
imp 614 39
all 615
imp 616 39
imp 617 39
all 618
imp 619 39
all 620
all 621
all 622
s 341
= 72 624
imp 625 39
all 626
imp 627 39
* 5 371
s 629
+ 630 1
= 631 134
imp 632 39
all 633
imp 634 39
+ 139 629
= 95 636
imp 637 39
all 638
imp 639 39
imp 640 39
imp 635 641
imp 642 39
imp 104 643
imp 127 644
all 645
all 646
imp 647 171
imp 648 39
imp 649 39
imp 122 650
imp 651 39
imp 652 39
all 653
imp 654 39
imp 655 39
all 656
imp 657 39
imp 658 218
imp 659 39
imp 660 39
all 661
imp 662 39
imp 663 39
all 664
imp 665 39
imp 104 666
imp 628 667
all 668
all 669
imp 670 39
imp 583 671
imp 672 39
imp 673 39
all 674
imp 675 39
imp 676 39
all 677
imp 678 39
* 105 261
s 680
= 153 681
imp 682 39
all 683
imp 684 39
* 1 681
+ 686 95
= 154 687
imp 688 39
all 689
imp 690 39
imp 691 39
imp 685 692
imp 693 39
= 256 83
imp 695 39
all 696
imp 697 39
* 255 123
s 699
= 72 700
imp 701 39
all 702
imp 703 39
* 1 700
+ 705 17
= 304 706
imp 707 39
all 708
imp 709 39
imp 710 39
imp 704 711
imp 712 39
* 277 123
s 714
= 7 715
imp 716 39
all 717
imp 718 39
* 1 715
+ 720 5
= 304 721
imp 722 39
all 723
imp 724 39
imp 725 39
imp 719 726
imp 727 39
s 128
= 72 729
imp 730 39
all 731
imp 732 39
= 324 128
imp 734 39
all 735
imp 736 39
imp 737 333
imp 738 39
imp 739 39
imp 323 740
imp 741 39
imp 742 483
imp 742 39
imp 744 534
imp 745 39
imp 743 746
imp 747 39
imp 104 748
imp 733 749
all 750
all 751
imp 752 39
imp 297 753
imp 754 39
imp 755 39
imp 296 756
imp 757 39
imp 758 39
all 759
imp 760 39
imp 761 39
all 762
imp 763 39
imp 764 39
all 765
imp 766 39
imp 767 39
all 768
imp 769 39
imp 728 770
imp 713 771
imp 698 772
all 773
all 774
all 775
s 346
* 777 261
s 778
= 256 779
imp 780 39
all 781
imp 782 39
* 1 779
+ 784 46
= 154 785
imp 786 39
all 787
imp 788 39
imp 789 39
imp 783 790
imp 791 39
imp 628 584
all 793
all 794
imp 795 39
imp 297 796
imp 797 39
imp 798 39
all 799
imp 800 39
imp 801 39
all 802
imp 803 39
imp 804 39
imp 792 805
imp 806 39
imp 807 39
imp 776 808
imp 809 39
imp 810 39
imp 694 811
imp 812 39
imp 813 39
imp 679 814
imp 815 39
= 72 777
imp 817 39
all 818
imp 819 39
s 123
= 7 821
imp 822 39
all 823
imp 824 39
s 382
+ 826 1
* 84 397
s 828
= 827 829
imp 830 39
all 831
imp 832 39
* 1 829
+ 834 382
= 343 835
imp 836 39
all 837
imp 838 39
imp 839 39
imp 833 840
imp 841 39
+ 95 46
* 843 843
+ 844 95
+ 261 845
* 846 846
+ 847 261
+ 154 848
* 849 849
+ 850 154
+ 346 851
* 852 852
+ 853 346
+ 123 854
* 855 855
+ 856 123
s 857
+ 858 1
* 305 5
s 860
= 859 861
imp 862 39
all 863
imp 864 39
* 1 861
+ 866 857
= 17 867
imp 868 39
all 869
imp 870 39
imp 871 39
imp 865 872
imp 873 39
imp 874 39
imp 842 875
imp 876 39
imp 877 39
all 878
imp 879 39
imp 880 39
all 881
imp 882 39
imp 883 39
all 884
imp 885 39
imp 886 39
all 887
imp 888 39
imp 889 39
all 890
imp 891 39
imp 892 39
all 893
imp 894 39
imp 895 39
all 896
imp 897 39
imp 898 39
all 899
imp 900 39
imp 825 901
imp 820 902
imp 816 903
all 904
all 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
v n16
s 914
* 915 128
s 916
= 827 917
imp 918 39
all 919
imp 920 39
* 1 917
+ 922 382
= 364 923
imp 924 39
all 925
imp 926 39
imp 927 39
imp 921 928
imp 929 39
+ 83 304
* 931 931
+ 932 83
+ 345 933
* 934 934
+ 935 345
+ 341 936
* 937 937
+ 938 341
+ 397 939
* 940 940
+ 941 397
+ 343 942
* 943 943
+ 944 343
s 945
+ 946 1
* 299 5
s 948
= 947 949
imp 950 39
all 951
imp 952 39
* 1 949
+ 954 945
= 17 955
imp 956 39
all 957
imp 958 39
imp 959 39
imp 953 960
imp 961 39
imp 962 39
imp 930 963
imp 964 39
imp 965 39
all 966
imp 967 39
imp 968 39
all 969
imp 970 39
= 859 949
imp 972 39
all 973
imp 974 39
+ 954 857
= 17 976
imp 977 39
all 978
imp 979 39
imp 980 39
imp 975 981
imp 982 39
imp 983 39
imp 930 984
imp 985 39
imp 986 39
all 987
imp 988 39
imp 989 39
all 990
imp 991 39
= 345 261
= 83 95
= 304 46
= 123 17
= 346 5
= 154 1
imp 998 39
imp 997 999
imp 1000 39
imp 1001 39
imp 996 1002
imp 1003 39
imp 1004 39
imp 995 1005
imp 1006 39
imp 1007 39
imp 994 1008
imp 1009 39
imp 1010 39
imp 993 1011
imp 1012 39
imp 992 1013
imp 971 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
all 1030
= 72 821
imp 1032 39
all 1033
imp 1034 39
* 105 346
s 1036
= 827 1037
imp 1038 39
all 1039
imp 1040 39
* 1 1037
+ 1042 382
= 123 1043
imp 1044 39
all 1045
imp 1046 39
imp 1047 39
imp 1041 1048
imp 1049 39
* 152 5
s 1051
= 256 1052
imp 1053 39
all 1054
imp 1055 39
* 1 1052
+ 1057 46
= 17 1058
imp 1059 39
all 1060
imp 1061 39
imp 1062 39
imp 1056 1063
imp 1064 39
imp 1065 39
imp 1050 1066
imp 1067 39
imp 1068 39
all 1069
imp 1070 39
imp 1071 39
all 1072
imp 1073 39
* 5 298
s 1075
+ 1076 1
= 1077 134
imp 1078 39
all 1079
imp 1080 39
+ 139 1075
= 95 1082
imp 1083 39
all 1084
imp 1085 39
imp 1086 39
imp 1081 1087
imp 1088 39
imp 104 1089
imp 127 1090
all 1091
all 1092
imp 1093 171
imp 1094 39
imp 1095 39
imp 122 1096
imp 1097 39
imp 1098 39
all 1099
imp 1100 39
imp 1101 39
all 1102
imp 1103 39
imp 1104 218
imp 1105 39
imp 1106 39
all 1107
imp 1108 39
imp 1109 39
all 1110
imp 1111 39
imp 1074 1112
imp 1035 1113
imp 816 1114
all 1115
all 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
= 154 81
= 72 398
imp 1126 39
all 1127
imp 1128 39
v n20
* 5 1130
s 1131
+ 1132 1
= 1133 134
imp 1134 39
all 1135
imp 1136 39
+ 139 1131
= 95 1138
imp 1139 39
all 1140
imp 1141 39
imp 1142 39
imp 1137 1143
imp 1144 39
imp 104 1145
imp 127 1146
all 1147
all 1148
imp 1149 171
imp 1150 39
imp 1151 39
imp 122 1152
imp 1153 39
imp 1154 39
all 1155
imp 1156 39
imp 1157 39
all 1158
imp 1159 39
imp 1160 218
imp 1161 39
imp 1162 39
all 1163
imp 1164 39
imp 1165 39
all 1166
imp 1167 39
imp 104 1168
imp 1129 1169
all 1170
all 1171
imp 1172 39
imp 1125 1173
imp 1174 39
imp 1175 39
all 1176
imp 1177 39
imp 1178 39
all 1179
imp 1180 39
+ 567 1
* 105 154
s 1183
= 1182 1184
imp 1185 39
all 1186
imp 1187 39
* 1 1184
+ 1189 261
= 346 1190
imp 1191 39
all 1192
imp 1193 39
imp 1194 39
imp 1188 1195
imp 1196 39
= 256 345
imp 1198 39
all 1199
imp 1200 39
* 255 304
s 1202
= 72 1203
imp 1204 39
all 1205
imp 1206 39
* 1 1203
+ 1208 17
= 83 1209
imp 1210 39
all 1211
imp 1212 39
imp 1213 39
imp 1207 1214
imp 1215 39
* 277 304
s 1217
= 7 1218
imp 1219 39
all 1220
imp 1221 39
* 1 1218
+ 1223 5
= 83 1224
imp 1225 39
all 1226
imp 1227 39
imp 1228 39
imp 1222 1229
imp 1230 39
s 364
= 72 1232
imp 1233 39
all 1234
imp 1235 39
= 324 364
imp 1237 39
all 1238
imp 1239 39
imp 1240 333
imp 1241 39
imp 1242 39
imp 323 1243
imp 1244 39
imp 1245 483
imp 1245 39
imp 1247 534
imp 1248 39
imp 1246 1249
imp 1250 39
imp 104 1251
imp 1236 1252
all 1253
all 1254
imp 1255 39
imp 297 1256
imp 1257 39
imp 1258 39
imp 296 1259
imp 1260 39
imp 1261 39
all 1262
imp 1263 39
imp 1264 39
all 1265
imp 1266 39
imp 1267 39
all 1268
imp 1269 39
imp 1270 39
all 1271
imp 1272 39
imp 1231 1273
imp 1216 1274
imp 1201 1275
all 1276
all 1277
all 1278
* 821 154
s 1280
= 153 1281
imp 1282 39
all 1283
imp 1284 39
* 1 1281
+ 1286 95
= 346 1287
imp 1288 39
all 1289
imp 1290 39
imp 1291 39
imp 1285 1292
imp 1293 39
imp 1129 584
all 1295
all 1296
imp 1297 39
imp 583 1298
imp 1299 39
imp 1300 39
all 1301
imp 1302 39
imp 1303 39
all 1304
imp 1305 39
imp 1306 39
imp 1294 1307
imp 1308 39
imp 1309 39
imp 1279 1310
imp 1311 39
imp 1312 39
imp 1197 1313
imp 1314 39
imp 1315 39
imp 1181 1316
imp 1317 39
= 72 305
imp 1319 39
all 1320
imp 1321 39
s 567
* 1323 123
s 1324
= 827 1325
imp 1326 39
all 1327
imp 1328 39
* 1 1325
+ 1330 382
= 304 1331
imp 1332 39
all 1333
imp 1334 39
imp 1335 39
imp 1329 1336
imp 1337 39
imp 1338 1066
imp 1339 39
imp 1340 39
all 1341
imp 1342 39
imp 1343 39
all 1344
imp 1345 39
= 107 255
imp 1347 39
all 1348
imp 1349 39
= 310 152
imp 1351 39
all 1352
imp 1353 39
= 1 255
imp 316 1355
imp 1354 1356
all 1357
imp 1358 39
imp 1350 1359
imp 1360 39
* 255 1
= 1362 304
imp 1363 39
all 1364
imp 1365 39
= 1362 17
imp 1367 39
all 1368
imp 1369 39
imp 1370 39
imp 1366 1371
imp 1372 39
imp 1373 39
imp 1361 1374
imp 1375 39
* 299 341
= 1377 343
* 1232 339
s 1379
= 827 1380
imp 1381 39
all 1382
imp 1383 39
v n22
* 1 1380
+ 1386 382
= 1385 1387
imp 1388 39
all 1389
imp 1390 39
imp 1391 39
imp 1384 1392
imp 1393 39
* 729 5
s 1395
= 947 1396
imp 1397 39
all 1398
imp 1399 39
* 1 1396
+ 1401 945
= 17 1402
imp 1403 39
all 1404
imp 1405 39
imp 1406 39
imp 1400 1407
imp 1408 39
imp 1409 39
imp 1394 1410
imp 1411 39
imp 1412 39
all 1413
imp 1414 39
imp 1415 39
all 1416
imp 1417 39
imp 1394 984
imp 1419 39
imp 1420 39
all 1421
imp 1422 39
imp 1423 39
all 1424
imp 1425 39
imp 1426 436
imp 1427 39
imp 1428 39
imp 1418 1429
imp 1430 39
imp 1431 39
imp 1378 1432
imp 1433 39
imp 1434 39
all 1435
imp 1436 39
imp 1437 39
all 1438
imp 1439 39
imp 1440 39
all 1441
imp 1442 39
imp 1443 39
all 1444
imp 1445 39
imp 1446 39
all 1447
imp 1448 39
imp 1449 39
all 1450
imp 1451 39
imp 1452 39
all 1453
imp 1454 39
imp 1455 39
all 1456
imp 1457 39
imp 1458 39
all 1459
imp 1460 39
imp 1461 39
all 1462
imp 1463 39
imp 1464 39
all 1465
imp 1466 39
imp 1467 39
all 1468
imp 1469 39
imp 1470 39
all 1471
imp 1472 39
imp 1376 1473
imp 1376 39
* 567 123
s 1476
= 827 1477
imp 1478 39
all 1479
imp 1480 39
* 1 1477
+ 1482 382
= 304 1483
imp 1484 39
all 1485
imp 1486 39
imp 1487 39
imp 1481 1488
imp 1489 39
imp 1490 1066
imp 1491 39
imp 1492 39
all 1493
imp 1494 39
imp 1495 39
all 1496
imp 1497 39
imp 1498 532
imp 1499 39
imp 1475 1500
imp 1501 39
imp 1474 1502
imp 1503 39
imp 1346 1504
imp 1322 1505
imp 260 1506
imp 1318 1507
all 1508
all 1509
all 1510
all 1511
all 1512
all 1513
all 1514
all 1515
all 1516
all 1517
imp 1518 39
imp 1124 1519
imp 1520 39
imp 1521 39
imp 1031 1522
imp 1523 39
imp 1524 39
imp 913 1525
imp 1526 39
imp 1527 39
imp 623 1528
imp 1529 39
imp 1530 1508
all 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
all 1540
= 343 81
= 72 340
imp 1543 39
all 1544
imp 1545 39
v n28
* 5 1547
s 1548
+ 1549 1
= 1550 134
imp 1551 39
all 1552
imp 1553 39
+ 139 1548
= 95 1555
imp 1556 39
all 1557
imp 1558 39
imp 1559 39
imp 1554 1560
imp 1561 39
imp 104 1562
imp 127 1563
all 1564
all 1565
imp 1566 171
imp 1567 39
imp 1568 39
imp 122 1569
imp 1570 39
imp 1571 39
all 1572
imp 1573 39
imp 1574 39
all 1575
imp 1576 39
imp 1577 218
imp 1578 39
imp 1579 39
all 1580
imp 1581 39
imp 1582 39
all 1583
imp 1584 39
imp 104 1585
imp 1546 1586
all 1587
all 1588
imp 1589 39
imp 1542 1590
imp 1591 39
imp 1592 39
all 1593
imp 1594 39
imp 1595 39
all 1596
imp 1597 39
+ 398 1
* 105 343
s 1600
= 1599 1601
imp 1602 39
all 1603
imp 1604 39
* 1 1601
+ 1606 397
= 298 1607
imp 1608 39
all 1609
imp 1610 39
imp 1611 39
imp 1605 1612
imp 1613 39
= 256 371
imp 1615 39
all 1616
imp 1617 39
* 255 128
s 1619
= 72 1620
imp 1621 39
all 1622
imp 1623 39
* 1 1620
+ 1625 17
= 364 1626
imp 1627 39
all 1628
imp 1629 39
imp 1630 39
imp 1624 1631
imp 1632 39
* 277 128
s 1634
= 7 1635
imp 1636 39
all 1637
imp 1638 39
* 1 1635
+ 1640 5
= 364 1641
imp 1642 39
all 1643
imp 1644 39
imp 1645 39
imp 1639 1646
imp 1647 39
v n26
s 1649
= 72 1650
imp 1651 39
all 1652
imp 1653 39
= 324 1649
imp 1655 39
all 1656
imp 1657 39
imp 1658 333
imp 1659 39
imp 1660 39
imp 323 1661
imp 1662 39
imp 1663 483
imp 1663 39
imp 1665 534
imp 1666 39
imp 1664 1667
imp 1668 39
imp 104 1669
imp 1654 1670
all 1671
all 1672
imp 1673 39
imp 297 1674
imp 1675 39
imp 1676 39
imp 296 1677
imp 1678 39
imp 1679 39
all 1680
imp 1681 39
imp 1682 39
all 1683
imp 1684 39
imp 1685 39
all 1686
imp 1687 39
imp 1688 39
all 1689
imp 1690 39
imp 1648 1691
imp 1633 1692
imp 1618 1693
all 1694
all 1695
all 1696
+ 624 1
* 915 343
s 1699
= 1698 1700
imp 1701 39
all 1702
imp 1703 39
* 1 1700
+ 1705 341
= 298 1706
imp 1707 39
all 1708
imp 1709 39
imp 1710 39
imp 1704 1711
imp 1712 39
= 397 81
imp 1546 584
all 1715
all 1716
imp 1717 39
imp 1714 1718
imp 1719 39
imp 1720 39
all 1721
imp 1722 39
imp 1723 39
all 1724
imp 1725 39
imp 1726 39
imp 1713 1727
imp 1728 39
imp 1729 39
imp 1697 1730
imp 1731 39
imp 1732 39
imp 1614 1733
imp 1734 39
imp 1735 39
imp 1598 1736
imp 1737 39
= 107 364
imp 1739 39
all 1740
imp 1741 39
= 107 345
imp 1743 39
all 1744
imp 1745 39
= 310 341
imp 1747 39
all 1748
imp 1749 39
= 1 345
imp 316 1751
imp 1750 1752
all 1753
imp 1754 39
imp 1746 1755
imp 1756 39
= 183 83
imp 1758 39
all 1759
imp 1760 39
= 72 298
imp 1762 39
all 1763
imp 1764 39
v n23
* 5 1766
s 1767
+ 1768 1
= 1769 134
imp 1770 39
all 1771
imp 1772 39
+ 139 1767
= 95 1774
imp 1775 39
all 1776
imp 1777 39
imp 1778 39
imp 1773 1779
imp 1780 39
imp 104 1781
imp 1765 1782
all 1783
all 1784
* 398 5
s 1786
= 256 1787
imp 1788 39
all 1789
imp 1790 39
* 1 1787
+ 1792 46
= 17 1793
imp 1794 39
all 1795
imp 1796 39
imp 1797 39
imp 1791 1798
imp 1799 39
imp 1800 39
imp 1785 1801
imp 1802 39
imp 1803 39
imp 122 1804
imp 1805 39
imp 1806 39
all 1807
imp 1808 39
imp 1809 39
all 1810
imp 1811 39
* 397 5
+ 17 1813
* 397 1
+ 105 1815
= 1814 1816
imp 1817 39
all 1818
imp 1819 39
imp 1820 39
all 1821
imp 1822 39
imp 1823 39
imp 1812 1824
imp 1825 39
imp 1826 39
all 1827
imp 1828 39
imp 188 39
all 1830
imp 1831 39
= 7 345
imp 1833 39
all 1834
imp 1835 39
= 72 154
imp 1837 39
all 1838
imp 1839 39
v n24
* 5 1841
s 1842
+ 1843 1
= 1844 134
imp 1845 39
all 1846
imp 1847 39
+ 139 1842
= 95 1849
imp 1850 39
all 1851
imp 1852 39
imp 1853 39
imp 1848 1854
imp 1855 39
imp 104 1856
imp 1840 1857
all 1858
all 1859
imp 1860 1066
imp 1861 39
imp 1862 39
imp 122 1863
imp 1864 39
imp 1865 39
all 1866
imp 1867 39
imp 1868 39
all 1869
imp 1870 39
* 343 5
+ 17 1872
* 343 1
+ 105 1874
= 1873 1875
imp 1876 39
all 1877
imp 1878 39
imp 1879 39
all 1880
imp 1881 39
imp 1882 39
imp 1871 1883
imp 1884 39
imp 1885 39
all 1886
imp 1887 39
imp 1888 39
imp 1836 1889
imp 1832 1890
all 1891
= 107 304
imp 1893 39
all 1894
imp 1895 39
= 310 83
imp 1897 39
all 1898
imp 1899 39
= 1 304
imp 316 1901
imp 1900 1902
all 1903
imp 1904 39
imp 1896 1905
imp 1906 39
* 304 1
= 1908 128
imp 1909 39
all 1910
imp 1911 39
* 345 1
= 1913 304
imp 1914 39
all 1915
imp 1916 39
imp 1917 39
s 821
+ 1919 1
= 1920 915
imp 1921 39
all 1922
imp 1923 39
+ 304 1
= 1925 821
imp 1926 39
all 1927
imp 1928 39
= 183 346
imp 1930 39
all 1931
imp 1932 39
+ 777 1
= 1934 729
imp 1935 39
all 1936
imp 1937 39
= 8 305
imp 1939 39
all 1940
imp 1941 39
= 107 5
imp 1943 39
all 1944
imp 1945 39
= 310 17
imp 1947 39
all 1948
imp 1949 39
= 1 5
imp 316 1951
imp 1950 1952
all 1953
imp 1954 39
imp 1946 1955
imp 1956 39
= 310 364
imp 1958 39
all 1959
imp 1960 39
= 310 123
imp 1962 39
all 1963
imp 1964 39
imp 1961 1965
imp 1957 1966
imp 1942 1967
all 1968
= 1908 346
imp 1970 39
all 1971
imp 1972 39
* 83 1
= 1974 346
imp 1975 39
all 1976
imp 1977 39
* 83 304
* 1979 1
= 1980 346
imp 1981 39
all 1982
imp 1983 39
imp 1978 1984
s 84
* 1986 914
s 1987
= 827 1988
imp 1989 39
all 1990
imp 1991 39
* 1 1988
+ 1993 382
= 128 1994
imp 1995 39
all 1996
imp 1997 39
imp 1998 39
imp 1992 1999
imp 2000 39
imp 2001 875
imp 2002 39
imp 2003 39
all 2004
imp 2005 39
imp 2006 39
all 2007
imp 2008 39
= 107 821
imp 2010 39
all 2011
imp 2012 39
= 310 305
imp 2014 39
all 2015
imp 2016 39
= 1 821
imp 316 2018
imp 2017 2019
all 2020
imp 2021 39
imp 2013 2022
imp 2023 39
* 821 1
= 2025 128
imp 2026 39
all 2027
imp 2028 39
= 2025 346
imp 2030 39
all 2031
imp 2032 39
imp 2033 39
imp 2029 2034
imp 2035 39
imp 2036 39
imp 2024 2037
imp 2038 39
s 1130
* 2040 341
= 2041 371
s 1766
v n29
* 2043 2044
s 2045
= 827 2046
imp 2047 39
all 2048
imp 2049 39
v n30
* 1 2046
+ 2052 382
= 2051 2053
imp 2054 39
all 2055
imp 2056 39
imp 2057 39
imp 2050 2058
imp 2059 39
s 1385
* 2061 5
s 2062
= 947 2063
imp 2064 39
all 2065
imp 2066 39
* 1 2063
+ 2068 945
= 17 2069
imp 2070 39
all 2071
imp 2072 39
imp 2073 39
imp 2067 2074
imp 2075 39
imp 2076 39
imp 2060 2077
imp 2078 39
imp 2079 39
all 2080
imp 2081 39
imp 2082 39
all 2083
imp 2084 39
imp 2060 984
imp 2086 39
imp 2087 39
all 2088
imp 2089 39
imp 2090 39
all 2091
imp 2092 39
+ 343 397
* 2094 2094
+ 2095 343
+ 298 2096
* 2097 2097
+ 2098 298
+ 914 2099
* 2100 2100
+ 2101 914
+ 128 2102
* 2103 2103
+ 2104 128
+ 364 2105
* 2106 2106
+ 2107 364
= 2108 434
imp 2109 39
imp 2093 2110
imp 2111 39
imp 2112 39
imp 2085 2113
imp 2114 39
imp 2115 39
imp 2042 2116
imp 2117 39
imp 2118 39
all 2119
imp 2120 39
imp 2121 39
all 2122
imp 2123 39
imp 2124 39
all 2125
imp 2126 39
imp 2127 39
all 2128
imp 2129 39
imp 2130 39
all 2131
imp 2132 39
imp 2133 39
all 2134
imp 2135 39
imp 2136 39
all 2137
imp 2138 39
imp 2139 39
all 2140
imp 2141 39
imp 2142 39
all 2143
imp 2144 39
imp 2145 39
all 2146
imp 2147 39
imp 2148 39
all 2149
imp 2150 39
imp 2151 39
all 2152
imp 2153 39
imp 2154 39
all 2155
imp 2156 39
imp 2039 2157
imp 2039 39
* 84 914
s 2160
= 827 2161
imp 2162 39
all 2163
imp 2164 39
* 1 2161
+ 2166 382
= 128 2167
imp 2168 39
all 2169
imp 2170 39
imp 2171 39
imp 2165 2172
imp 2173 39
imp 2174 875
imp 2175 39
imp 2176 39
all 2177
imp 2178 39
imp 2179 39
all 2180
imp 2181 39
+ 346 154
* 2183 2183
+ 2184 346
+ 123 2185
* 2186 2186
+ 2187 123
+ 304 2188
* 2189 2189
+ 2190 304
+ 83 2191
* 2192 2192
+ 2193 83
+ 345 2194
* 2195 2195
+ 2196 345
= 2197 512
imp 2198 39
all 2199
imp 2200 39
imp 2201 39
all 2202
imp 2203 39
imp 2204 39
all 2205
imp 2206 39
imp 2207 39
all 2208
imp 2209 39
imp 2210 39
all 2211
imp 2212 39
imp 2213 39
all 2214
imp 2215 39
imp 2216 39
imp 2182 2217
imp 2218 39
imp 2159 2219
imp 2220 39
imp 2158 2221
imp 2222 39
+ 299 1
= 2224 2043
imp 2225 39
all 2226
imp 2227 39
+ 914 1
= 2229 298
imp 2230 39
all 2231
imp 2232 39
s 1841
= 1934 2234
imp 2235 39
all 2236
imp 2237 39
= 8 914
imp 2239 39
all 2240
imp 2241 39
v n25
= 310 2243
imp 2244 39
all 2245
imp 2246 39
imp 2247 1965
imp 1957 2248
imp 2242 2249
all 2250
* 914 1
= 2252 346
imp 2253 39
all 2254
imp 2255 39
* 128 1
= 2257 346
imp 2258 39
all 2259
imp 2260 39
* 128 914
* 2262 1
= 2263 346
imp 2264 39
all 2265
imp 2266 39
imp 2261 2267
* 729 1766
s 2269
= 827 2270
imp 2271 39
all 2272
imp 2273 39
* 1 2270
+ 2275 382
= 1841 2276
imp 2277 39
all 2278
imp 2279 39
imp 2280 39
imp 2274 2281
imp 2282 39
imp 2283 875
imp 2284 39
imp 2285 39
all 2286
imp 2287 39
imp 2288 39
all 2289
imp 2290 39
+ 339 1
= 2292 105
imp 2293 39
all 2294
imp 2295 39
= 17 0
imp 2296 2297
= 123 0
imp 2299 2297
* 5 1649
s 2301
+ 2302 1
= 2303 134
imp 2304 39
all 2305
imp 2306 39
+ 139 2301
= 95 2308
imp 2309 39
all 2310
imp 2311 39
imp 2312 39
imp 2307 2313
imp 2314 39
imp 104 2315
imp 127 2316
all 2317
all 2318
= 256 157
imp 2320 39
all 2321
imp 2322 39
+ 162 46
= 17 2324
imp 2325 39
all 2326
imp 2327 39
imp 2328 39
imp 2323 2329
imp 2330 39
imp 2331 39
imp 2319 2332
imp 2333 39
imp 2334 39
imp 122 2335
imp 2336 39
imp 2337 39
all 2338
imp 2339 39
imp 2340 39
all 2341
imp 2342 39
* 1 5
= 2344 304
imp 2345 39
imp 2343 2346
imp 2347 39
imp 2348 39
all 2349
imp 2350 39
= 107 339
imp 2352 39
all 2353
imp 2354 39
imp 2299 39
* 339 1
= 2357 5
imp 2358 39
all 2359
imp 2360 39
imp 2361 39
imp 2356 2362
imp 2355 2363
imp 2364 39
imp 2351 2365
imp 2366 39
imp 2367 39
imp 2300 2368
imp 2369 39
imp 2370 39
imp 2298 2371
imp 2372 39
imp 2373 39
all 2374
imp 2375 39
= 5 0
imp 2296 2377
= 346 0
imp 2379 2377
= 72 346
imp 2381 39
all 2382
imp 2383 39
imp 2384 2316
all 2385
all 2386
* 567 5
s 2388
= 256 2389
imp 2390 39
all 2391
imp 2392 39
* 1 2389
+ 2394 46
= 17 2395
imp 2396 39
all 2397
imp 2398 39
imp 2399 39
imp 2393 2400
imp 2401 39
imp 2402 39
imp 2387 2403
imp 2404 39
imp 2405 39
imp 122 2406
imp 2407 39
imp 2408 39
all 2409
imp 2410 39
imp 2411 39
all 2412
imp 2413 39
= 2344 123
imp 2415 39
imp 2414 2416
imp 2417 39
imp 2418 39
all 2419
imp 2420 39
imp 2379 39
imp 2422 2362
imp 2355 2423
imp 2424 39
imp 2421 2425
imp 2426 39
imp 2427 39
imp 2380 2428
imp 2429 39
imp 2430 39
imp 2378 2431
imp 2432 39
imp 2433 39
all 2434
imp 2435 39
imp 2436 37
imp 2376 2437
all 2438
all 2439
imp 2291 2440
imp 2268 2441
imp 2256 2442
imp 2251 2443
imp 2238 2444
imp 1933 2445
imp 2233 2446
imp 2228 2447
all 2448
all 2449
all 2450
all 2451
all 2452
all 2453
all 2454
= 777 123
imp 2456 39
+ 343 1
= 2458 105
imp 2459 39
all 2460
imp 2461 39
imp 2462 2297
imp 647 2332
imp 2464 39
imp 2465 39
imp 122 2466
imp 2467 39
imp 2468 39
all 2469
imp 2470 39
imp 2471 39
all 2472
imp 2473 39
imp 2474 2346
imp 2475 39
imp 2476 39
all 2477
imp 2478 39
= 107 343
imp 2480 39
all 2481
imp 2482 39
= 1874 5
imp 2484 39
all 2485
imp 2486 39
imp 2487 39
imp 2356 2488
imp 2483 2489
imp 2490 39
imp 2479 2491
imp 2492 39
imp 2493 39
imp 2300 2494
imp 2495 39
imp 2496 39
imp 2463 2497
imp 2498 39
imp 2499 39
all 2500
imp 2501 39
imp 2462 2377
imp 2384 644
all 2504
all 2505
imp 2506 2403
imp 2507 39
imp 2508 39
imp 122 2509
imp 2510 39
imp 2511 39
all 2512
imp 2513 39
imp 2514 39
all 2515
imp 2516 39
imp 2517 2416
imp 2518 39
imp 2519 39
all 2520
imp 2521 39
imp 2422 2488
imp 2483 2523
imp 2524 39
imp 2522 2525
imp 2526 39
imp 2527 39
imp 2380 2528
imp 2529 39
imp 2530 39
imp 2503 2531
imp 2532 39
imp 2533 39
all 2534
imp 2535 39
imp 2536 37
imp 2502 2537
all 2538
all 2539
imp 2457 2540
imp 2455 2541
imp 2223 2542
imp 2009 2543
imp 1985 2544
imp 1973 2545
imp 1969 2546
imp 1938 2547
imp 1933 2548
imp 1929 2549
imp 1924 2550
imp 1918 2551
imp 1912 2552
imp 1907 2553
imp 1892 2554
imp 1829 2555
imp 1761 2556
imp 1757 2557
imp 1742 2558
imp 1738 2559
all 2560
all 2561
all 2562
all 2563
all 2564
all 2565
all 2566
all 2567
all 2568
all 2569
all 2570
all 2571
all 2572
all 2573
all 2574
all 2575
all 2576
all 2577
imp 2578 2560
all 2579
all 2580
all 2581
all 2582
all 2583
all 2584
all 2585
all 2586
all 2587
all 2588
all 2589
all 2590
all 2591
all 2592
all 2593
all 2594
all 2595
all 2596
imp 2456 2540
imp 2223 2598
imp 2009 2599
imp 1985 2600
imp 1973 2601
imp 1969 2602
imp 1938 2603
imp 1933 2604
imp 1929 2605
imp 1924 2606
imp 1918 2607
imp 1912 2608
imp 1907 2609
imp 1892 2610
imp 1829 2611
imp 1761 2612
imp 1757 2613
imp 1742 2614
imp 1738 2615
all 2616
all 2617
all 2618
all 2619
all 2620
all 2621
all 2622
all 2623
all 2624
all 2625
all 2626
all 2627
all 2628
all 2629
all 2630
all 2631
all 2632
all 2633
imp 2634 2616
all 2635
all 2636
all 2637
all 2638
all 2639
all 2640
all 2641
all 2642
all 2643
all 2644
all 2645
all 2646
all 2647
all 2648
all 2649
all 2650
all 2651
all 2652
= 346 81
s 343
= 72 2655
imp 2656 39
all 2657
imp 2658 39
* 5 339
s 2660
+ 2661 1
= 2662 134
imp 2663 39
all 2664
imp 2665 39
+ 139 2660
= 95 2667
imp 2668 39
all 2669
imp 2670 39
imp 2671 39
imp 2666 2672
imp 2673 39
imp 104 2674
imp 127 2675
all 2676
all 2677
imp 2678 171
imp 2679 39
imp 2680 39
imp 122 2681
imp 2682 39
imp 2683 39
all 2684
imp 2685 39
imp 2686 39
all 2687
imp 2688 39
imp 2689 218
imp 2690 39
imp 2691 39
all 2692
imp 2693 39
imp 2694 39
all 2695
imp 2696 39
imp 104 2697
imp 2659 2698
all 2699
all 2700
imp 2701 39
imp 2654 2702
imp 2703 39
imp 2704 39
all 2705
imp 2706 39
imp 2707 39
all 2708
imp 2709 39
+ 155 1
= 2711 1037
imp 2712 39
all 2713
imp 2714 39
+ 1042 154
= 123 2716
imp 2717 39
all 2718
imp 2719 39
imp 2720 39
imp 2715 2721
imp 2722 39
= 256 341
imp 2724 39
all 2725
imp 2726 39
* 255 83
s 2728
= 72 2729
imp 2730 39
all 2731
imp 2732 39
* 1 2729
+ 2734 17
= 345 2735
imp 2736 39
all 2737
imp 2738 39
imp 2739 39
imp 2733 2740
imp 2741 39
* 277 83
s 2743
= 7 2744
imp 2745 39
all 2746
imp 2747 39
* 1 2744
+ 2749 5
= 345 2750
imp 2751 39
all 2752
imp 2753 39
imp 2754 39
imp 2748 2755
imp 2756 39
s 371
= 72 2758
imp 2759 39
all 2760
imp 2761 39
= 324 371
imp 2763 39
all 2764
imp 2765 39
imp 2766 333
imp 2767 39
imp 2768 39
imp 323 2769
imp 2770 39
imp 2771 483
imp 2771 39
imp 2773 534
imp 2774 39
imp 2772 2775
imp 2776 39
imp 104 2777
imp 2762 2778
all 2779
all 2780
imp 2781 39
imp 297 2782
imp 2783 39
imp 2784 39
imp 296 2785
imp 2786 39
imp 2787 39
all 2788
imp 2789 39
imp 2790 39
all 2791
imp 2792 39
imp 2793 39
all 2794
imp 2795 39
imp 2796 39
all 2797
imp 2798 39
imp 2757 2799
imp 2742 2800
imp 2727 2801
all 2802
all 2803
all 2804
* 305 346
s 2806
= 1182 2807
imp 2808 39
all 2809
imp 2810 39
* 1 2807
+ 2812 261
= 123 2813
imp 2814 39
all 2815
imp 2816 39
imp 2817 39
imp 2811 2818
imp 2819 39
imp 2659 584
all 2821
all 2822
imp 2823 39
imp 1125 2824
imp 2825 39
imp 2826 39
all 2827
imp 2828 39
imp 2829 39
all 2830
imp 2831 39
imp 2832 39
imp 2820 2833
imp 2834 39
imp 2835 39
imp 2805 2836
imp 2837 39
imp 2838 39
imp 2723 2839
imp 2840 39
imp 2841 39
imp 2710 2842
imp 2843 39
= 107 95
imp 2845 39
all 2846
imp 2847 39
= 310 261
imp 2849 39
all 2850
imp 2851 39
= 1 95
imp 316 2853
imp 2852 2854
all 2855
imp 2856 39
imp 2848 2857
imp 2858 39
= 183 46
imp 2860 39
all 2861
imp 2862 39
* 5 914
s 2864
+ 2865 1
= 2866 134
imp 2867 39
all 2868
imp 2869 39
+ 139 2864
= 95 2871
imp 2872 39
all 2873
imp 2874 39
imp 2875 39
imp 2870 2876
imp 2877 39
imp 104 2878
imp 127 2879
all 2880
all 2881
imp 2882 2332
imp 2883 39
imp 2884 39
imp 122 2885
imp 2886 39
imp 2887 39
all 2888
imp 2889 39
imp 2890 39
all 2891
imp 2892 39
* 154 5
+ 17 2894
* 154 1
+ 105 2896
= 2895 2897
imp 2898 39
all 2899
imp 2900 39
imp 2901 39
all 2902
imp 2903 39
imp 2904 39
imp 2893 2905
imp 2906 39
imp 2907 39
all 2908
imp 2909 39
= 7 95
imp 2911 39
all 2912
imp 2913 39
imp 1840 148
all 2915
all 2916
imp 2917 1066
imp 2918 39
imp 2919 39
imp 122 2920
imp 2921 39
imp 2922 39
all 2923
imp 2924 39
imp 2925 39
all 2926
imp 2927 39
* 346 5
+ 17 2929
* 346 1
+ 105 2931
= 2930 2932
imp 2933 39
all 2934
imp 2935 39
imp 2936 39
all 2937
imp 2938 39
imp 2939 39
imp 2928 2940
imp 2941 39
imp 2942 39
all 2943
imp 2944 39
imp 2945 39
imp 2914 2946
imp 1832 2947
all 2948
= 107 17
imp 2950 39
all 2951
imp 2952 39
= 310 46
imp 2954 39
all 2955
imp 2956 39
= 1 17
imp 316 2958
imp 2957 2959
all 2960
imp 2961 39
imp 2953 2962
imp 2963 39
* 17 1
= 2965 83
imp 2966 39
all 2967
imp 2968 39
* 95 1
= 2970 17
imp 2971 39
all 2972
imp 2973 39
imp 2974 39
+ 821 1
= 2976 915
imp 2977 39
all 2978
imp 2979 39
= 1925 123
imp 2981 39
all 2982
imp 2983 39
= 8 304
imp 2985 39
all 2986
imp 2987 39
imp 2988 1967
all 2989
imp 2182 2540
imp 1985 2991
imp 1973 2992
imp 2990 2993
imp 1938 2994
imp 1933 2995
imp 2984 2996
imp 2980 2997
all 2998
all 2999
all 3000
all 3001
all 3002
all 3003
all 3004
imp 2009 2540
imp 1985 3006
imp 1973 3007
imp 1969 3008
imp 1938 3009
imp 1933 3010
imp 1929 3011
imp 1924 3012
all 3013
all 3014
all 3015
all 3016
all 3017
all 3018
all 3019
imp 3005 3020
imp 2975 3021
imp 2969 3022
imp 2964 3023
imp 2949 3024
imp 2910 3025
imp 2863 3026
imp 2859 3027
imp 1746 3028
imp 2844 3029
imp 2634 3030
imp 2578 3031
imp 1530 3032
all 3033
all 3034
all 3035
all 3036
all 3037
all 3038
all 3039
all 3040
all 3041
all 3042
all 3043
= 123 81
* 5 1385
s 3046
+ 3047 1
= 3048 134
imp 3049 39
all 3050
imp 3051 39
+ 139 3046
= 95 3053
imp 3054 39
all 3055
imp 3056 39
imp 3057 39
imp 3052 3058
imp 3059 39
imp 104 3060
imp 127 3061
all 3062
all 3063
imp 3064 171
imp 3065 39
imp 3066 39
imp 122 3067
imp 3068 39
imp 3069 39
all 3070
imp 3071 39
imp 3072 39
all 3073
imp 3074 39
imp 3075 218
imp 3076 39
imp 3077 39
all 3078
imp 3079 39
imp 3080 39
all 3081
imp 3082 39
imp 104 3083
imp 303 3084
all 3085
all 3086
imp 3087 39
imp 3045 3088
imp 3089 39
imp 3090 39
all 3091
imp 3092 39
imp 3093 39
all 3094
imp 3095 39
* 105 123
s 3097
= 1934 3098
imp 3099 39
all 3100
imp 3101 39
* 1 3098
+ 3103 346
= 304 3104
imp 3105 39
all 3106
imp 3107 39
imp 3108 39
imp 3102 3109
imp 3110 39
= 256 397
imp 3112 39
all 3113
imp 3114 39
* 255 345
s 3116
= 72 3117
imp 3118 39
all 3119
imp 3120 39
* 1 3117
+ 3122 17
= 341 3123
imp 3124 39
all 3125
imp 3126 39
imp 3127 39
imp 3121 3128
imp 3129 39
* 277 345
s 3131
= 7 3132
imp 3133 39
all 3134
imp 3135 39
* 1 3132
+ 3137 5
= 341 3138
imp 3139 39
all 3140
imp 3141 39
imp 3142 39
imp 3136 3143
imp 3144 39
= 72 2040
imp 3146 39
all 3147
imp 3148 39
= 324 1130
imp 3150 39
all 3151
imp 3152 39
imp 3153 333
imp 3154 39
imp 3155 39
imp 323 3156
imp 3157 39
imp 3158 483
imp 3158 39
imp 3160 534
imp 3161 39
imp 3159 3162
imp 3163 39
imp 104 3164
imp 3149 3165
all 3166
all 3167
imp 3168 39
imp 297 3169
imp 3170 39
imp 3171 39
imp 296 3172
imp 3173 39
imp 3174 39
all 3175
imp 3176 39
imp 3177 39
all 3178
imp 3179 39
imp 3180 39
all 3181
imp 3182 39
imp 3183 39
all 3184
imp 3185 39
imp 3145 3186
imp 3130 3187
imp 3115 3188
all 3189
all 3190
all 3191
* 84 123
s 3193
= 2711 3194
imp 3195 39
all 3196
imp 3197 39
* 1 3194
+ 3199 154
= 304 3200
imp 3201 39
all 3202
imp 3203 39
imp 3204 39
imp 3198 3205
imp 3206 39
imp 303 584
all 3208
all 3209
imp 3210 39
imp 2654 3211
imp 3212 39
imp 3213 39
all 3214
imp 3215 39
imp 3216 39
all 3217
imp 3218 39
imp 3219 39
imp 3207 3220
imp 3221 39
imp 3222 39
imp 3192 3223
imp 3224 39
imp 3225 39
imp 3111 3226
imp 3227 39
imp 3228 39
imp 3096 3229
imp 3230 39
= 107 341
imp 3232 39
all 3233
imp 3234 39
= 107 261
imp 3236 39
all 3237
imp 3238 39
= 310 154
imp 3240 39
all 3241
imp 3242 39
= 1 261
imp 316 3244
imp 3243 3245
all 3246
imp 3247 39
imp 3239 3248
imp 3249 39
= 183 95
imp 3251 39
all 3252
imp 3253 39
= 72 304
imp 3255 39
all 3256
imp 3257 39
imp 3258 148
all 3259
all 3260
* 777 5
s 3262
= 256 3263
imp 3264 39
all 3265
imp 3266 39
* 1 3263
+ 3268 46
= 17 3269
imp 3270 39
all 3271
imp 3272 39
imp 3273 39
imp 3267 3274
imp 3275 39
imp 3276 39
imp 3261 3277
imp 3278 39
imp 3279 39
imp 122 3280
imp 3281 39
imp 3282 39
all 3283
imp 3284 39
imp 3285 39
all 3286
imp 3287 39
imp 3288 2940
imp 3289 39
imp 3290 39
all 3291
imp 3292 39
= 7 261
imp 3294 39
all 3295
imp 3296 39
* 5 364
s 3298
+ 3299 1
= 3300 134
imp 3301 39
all 3302
imp 3303 39
+ 139 3298
= 95 3305
imp 3306 39
all 3307
imp 3308 39
imp 3309 39
imp 3304 3310
imp 3311 39
imp 104 3312
imp 1840 3313
all 3314
all 3315
imp 3316 1066
imp 3317 39
imp 3318 39
imp 122 3319
imp 3320 39
imp 3321 39
all 3322
imp 3323 39
imp 3324 39
all 3325
imp 3326 39
* 123 5
+ 17 3328
* 123 1
+ 105 3330
= 3329 3331
imp 3332 39
all 3333
imp 3334 39
imp 3335 39
all 3336
imp 3337 39
imp 3338 39
imp 3327 3339
imp 3340 39
imp 3341 39
all 3342
imp 3343 39
imp 3344 39
imp 3297 3345
imp 1832 3346
all 3347
= 107 46
imp 3349 39
all 3350
imp 3351 39
= 310 95
imp 3353 39
all 3354
imp 3355 39
= 1 46
imp 316 3357
imp 3356 3358
all 3359
imp 3360 39
imp 3352 3361
imp 3362 39
* 46 1
= 3364 345
imp 3365 39
all 3366
imp 3367 39
* 261 1
= 3369 46
imp 3370 39
all 3371
imp 3372 39
imp 3373 39
= 2976 729
imp 3375 39
all 3376
imp 3377 39
+ 83 1
= 3379 123
imp 3380 39
all 3381
imp 3382 39
= 1934 1232
imp 3384 39
all 3385
imp 3386 39
= 310 371
imp 3388 39
all 3389
imp 3390 39
imp 3391 1965
imp 1957 3392
imp 2988 3393
all 3394
= 1913 346
imp 3396 39
all 3397
imp 3398 39
* 345 83
* 3400 1
= 3401 346
imp 3402 39
all 3403
imp 3404 39
imp 3399 3405
* 84 128
s 3407
= 827 3408
imp 3409 39
all 3410
imp 3411 39
* 1 3408
+ 3413 382
= 364 3414
imp 3415 39
all 3416
imp 3417 39
imp 3418 39
imp 3412 3419
imp 3420 39
imp 3421 875
imp 3422 39
imp 3423 39
all 3424
imp 3425 39
imp 3426 39
all 3427
imp 3428 39
+ 298 1
= 3430 105
imp 3431 39
all 3432
imp 3433 39
imp 3434 2297
imp 1149 2332
imp 3436 39
imp 3437 39
imp 122 3438
imp 3439 39
imp 3440 39
all 3441
imp 3442 39
imp 3443 39
all 3444
imp 3445 39
imp 3446 2346
imp 3447 39
imp 3448 39
all 3449
imp 3450 39
= 107 298
imp 3452 39
all 3453
imp 3454 39
* 298 1
= 3456 5
imp 3457 39
all 3458
imp 3459 39
imp 3460 39
imp 2356 3461
imp 3455 3462
imp 3463 39
imp 3451 3464
imp 3465 39
imp 3466 39
imp 2300 3467
imp 3468 39
imp 3469 39
imp 3435 3470
imp 3471 39
imp 3472 39
all 3473
imp 3474 39
imp 3434 2377
imp 2384 1146
all 3477
all 3478
imp 3479 2403
imp 3480 39
imp 3481 39
imp 122 3482
imp 3483 39
imp 3484 39
all 3485
imp 3486 39
imp 3487 39
all 3488
imp 3489 39
imp 3490 2416
imp 3491 39
imp 3492 39
all 3493
imp 3494 39
imp 2422 3461
imp 3455 3496
imp 3497 39
imp 3495 3498
imp 3499 39
imp 3500 39
imp 2380 3501
imp 3502 39
imp 3503 39
imp 3476 3504
imp 3505 39
imp 3506 39
all 3507
imp 3508 39
imp 3509 37
imp 3475 3510
all 3511
all 3512
imp 3429 3513
imp 3406 3514
imp 1978 3515
imp 3395 3516
imp 3387 3517
imp 1933 3518
imp 3383 3519
imp 3378 3520
all 3521
all 3522
all 3523
all 3524
all 3525
all 3526
all 3527
= 1920 729
imp 3529 39
all 3530
imp 3531 39
= 3379 821
imp 3533 39
all 3534
imp 3535 39
imp 1942 3393
all 3537
* 1986 128
s 3539
= 827 3540
imp 3541 39
all 3542
imp 3543 39
* 1 3540
+ 3545 382
= 364 3546
imp 3547 39
all 3548
imp 3549 39
imp 3550 39
imp 3544 3551
imp 3552 39
imp 3553 875
imp 3554 39
imp 3555 39
all 3556
imp 3557 39
imp 3558 39
all 3559
imp 3560 39
imp 3561 3513
imp 3406 3562
imp 1978 3563
imp 3538 3564
imp 3387 3565
imp 1933 3566
imp 3536 3567
imp 3532 3568
all 3569
all 3570
all 3571
all 3572
all 3573
all 3574
all 3575
imp 3528 3576
imp 3374 3577
imp 3368 3578
imp 3363 3579
imp 3348 3580
imp 3293 3581
imp 3254 3582
imp 3250 3583
imp 3235 3584
imp 3231 3585
imp 2634 3586
imp 2578 3587
imp 1530 3588
= 304 81
= 72 915
imp 3591 39
all 3592
imp 3593 39
imp 127 1782
all 3595
all 3596
imp 3597 171
imp 3598 39
imp 3599 39
imp 122 3600
imp 3601 39
imp 3602 39
all 3603
imp 3604 39
imp 3605 39
all 3606
imp 3607 39
imp 3608 218
imp 3609 39
imp 3610 39
all 3611
imp 3612 39
imp 3613 39
all 3614
imp 3615 39
imp 104 3616
imp 3594 3617
all 3618
all 3619
imp 3620 39
imp 3590 3621
imp 3622 39
imp 3623 39
all 3624
imp 3625 39
imp 3626 39
all 3627
imp 3628 39
* 105 304
s 3630
= 2976 3631
imp 3632 39
all 3633
imp 3634 39
* 1 3631
+ 3636 123
= 83 3637
imp 3638 39
all 3639
imp 3640 39
imp 3641 39
imp 3635 3642
imp 3643 39
= 256 343
imp 3645 39
all 3646
imp 3647 39
* 255 341
s 3649
= 72 3650
imp 3651 39
all 3652
imp 3653 39
* 1 3650
+ 3655 17
= 397 3656
imp 3657 39
all 3658
imp 3659 39
imp 3660 39
imp 3654 3661
imp 3662 39
* 277 341
s 3664
= 7 3665
imp 3666 39
all 3667
imp 3668 39
* 1 3665
+ 3670 5
= 397 3671
imp 3672 39
all 3673
imp 3674 39
imp 3675 39
imp 3669 3676
imp 3677 39
= 324 339
imp 3679 39
all 3680
imp 3681 39
imp 3682 333
imp 3683 39
imp 3684 39
imp 323 3685
imp 3686 39
imp 3687 483
imp 3687 39
imp 3689 534
imp 3690 39
imp 3688 3691
imp 3692 39
imp 104 3693
imp 1546 3694
all 3695
all 3696
imp 3697 39
imp 297 3698
imp 3699 39
imp 3700 39
imp 296 3701
imp 3702 39
imp 3703 39
all 3704
imp 3705 39
imp 3706 39
all 3707
imp 3708 39
imp 3709 39
all 3710
imp 3711 39
imp 3712 39
all 3713
imp 3714 39
imp 3678 3715
imp 3663 3716
imp 3648 3717
all 3718
all 3719
all 3720
s 345
* 3722 304
s 3723
= 1934 3724
imp 3725 39
all 3726
imp 3727 39
* 1 3724
+ 3729 346
= 83 3730
imp 3731 39
all 3732
imp 3733 39
imp 3734 39
imp 3728 3735
imp 3736 39
imp 3594 584
all 3738
all 3739
imp 3740 39
imp 3045 3741
imp 3742 39
imp 3743 39
all 3744
imp 3745 39
imp 3746 39
all 3747
imp 3748 39
imp 3749 39
imp 3737 3750
imp 3751 39
imp 3752 39
imp 3721 3753
imp 3754 39
imp 3755 39
imp 3644 3756
imp 3757 39
imp 3758 39
imp 3629 3759
imp 3760 39
= 107 397
imp 3762 39
all 3763
imp 3764 39
= 107 154
imp 3766 39
all 3767
imp 3768 39
= 310 346
imp 3770 39
all 3771
imp 3772 39
= 1 154
imp 316 3774
imp 3773 3775
all 3776
imp 3777 39
imp 3769 3778
imp 3779 39
= 183 261
imp 3781 39
all 3782
imp 3783 39
= 72 83
imp 3785 39
all 3786
imp 3787 39
imp 3788 3313
all 3789
all 3790
* 821 5
s 3792
= 256 3793
imp 3794 39
all 3795
imp 3796 39
* 1 3793
+ 3798 46
= 17 3799
imp 3800 39
all 3801
imp 3802 39
imp 3803 39
imp 3797 3804
imp 3805 39
imp 3806 39
imp 3791 3807
imp 3808 39
imp 3809 39
imp 122 3810
imp 3811 39
imp 3812 39
all 3813
imp 3814 39
imp 3815 39
all 3816
imp 3817 39
imp 3818 3339
imp 3819 39
imp 3820 39
all 3821
imp 3822 39
= 7 154
imp 3824 39
all 3825
imp 3826 39
imp 1840 644
all 3828
all 3829
imp 3830 1066
imp 3831 39
imp 3832 39
imp 122 3833
imp 3834 39
imp 3835 39
all 3836
imp 3837 39
imp 3838 39
all 3839
imp 3840 39
* 304 5
+ 17 3842
+ 105 1908
= 3843 3844
imp 3845 39
all 3846
imp 3847 39
imp 3848 39
all 3849
imp 3850 39
imp 3851 39
imp 3841 3852
imp 3853 39
imp 3854 39
all 3855
imp 3856 39
imp 3857 39
imp 3827 3858
imp 1832 3859
all 3860
= 2965 341
imp 3862 39
all 3863
imp 3864 39
= 2896 17
imp 3866 39
all 3867
imp 3868 39
imp 3869 39
= 2976 1232
imp 3871 39
all 3872
imp 3873 39
= 1934 2758
imp 3875 39
all 3876
imp 3877 39
= 310 1130
imp 3879 39
all 3880
imp 3881 39
imp 3882 1965
imp 1957 3883
imp 2988 3884
all 3885
* 341 1
= 3887 346
imp 3888 39
all 3889
imp 3890 39
* 341 304
* 3892 1
= 3893 346
imp 3894 39
all 3895
imp 3896 39
imp 3891 3897
* 84 364
s 3899
= 827 3900
imp 3901 39
all 3902
imp 3903 39
* 1 3900
+ 3905 382
= 371 3906
imp 3907 39
all 3908
imp 3909 39
imp 3910 39
imp 3904 3911
imp 3912 39
imp 3913 875
imp 3914 39
imp 3915 39
all 3916
imp 3917 39
imp 3918 39
all 3919
imp 3920 39
= 2229 105
imp 3922 39
all 3923
imp 3924 39
imp 3925 2297
imp 2678 2332
imp 3927 39
imp 3928 39
imp 122 3929
imp 3930 39
imp 3931 39
all 3932
imp 3933 39
imp 3934 39
all 3935
imp 3936 39
imp 3937 2346
imp 3938 39
imp 3939 39
all 3940
imp 3941 39
= 107 914
imp 3943 39
all 3944
imp 3945 39
= 2252 5
imp 3947 39
all 3948
imp 3949 39
imp 3950 39
imp 2356 3951
imp 3946 3952
imp 3953 39
imp 3942 3954
imp 3955 39
imp 3956 39
imp 2300 3957
imp 3958 39
imp 3959 39
imp 3926 3960
imp 3961 39
imp 3962 39
all 3963
imp 3964 39
imp 3925 2377
imp 2384 2675
all 3967
all 3968
imp 3969 2403
imp 3970 39
imp 3971 39
imp 122 3972
imp 3973 39
imp 3974 39
all 3975
imp 3976 39
imp 3977 39
all 3978
imp 3979 39
imp 3980 2416
imp 3981 39
imp 3982 39
all 3983
imp 3984 39
imp 2422 3951
imp 3946 3986
imp 3987 39
imp 3985 3988
imp 3989 39
imp 3990 39
imp 2380 3991
imp 3992 39
imp 3993 39
imp 3966 3994
imp 3995 39
imp 3996 39
all 3997
imp 3998 39
imp 3999 37
imp 3965 4000
all 4001
all 4002
imp 3921 4003
imp 3898 4004
imp 1973 4005
imp 3886 4006
imp 3878 4007
imp 1933 4008
imp 2984 4009
imp 3874 4010
all 4011
all 4012
all 4013
all 4014
all 4015
all 4016
all 4017
= 1920 1232
imp 4019 39
all 4020
imp 4021 39
imp 1942 3884
all 4023
* 1986 364
s 4025
= 827 4026
imp 4027 39
all 4028
imp 4029 39
* 1 4026
+ 4031 382
= 371 4032
imp 4033 39
all 4034
imp 4035 39
imp 4036 39
imp 4030 4037
imp 4038 39
imp 4039 875
imp 4040 39
imp 4041 39
all 4042
imp 4043 39
imp 4044 39
all 4045
imp 4046 39
imp 4047 4003
imp 3898 4048
imp 1973 4049
imp 4024 4050
imp 3878 4051
imp 1933 4052
imp 1929 4053
imp 4022 4054
all 4055
all 4056
all 4057
all 4058
all 4059
all 4060
all 4061
imp 4018 4062
imp 3870 4063
imp 3865 4064
imp 2964 4065
imp 3861 4066
imp 3823 4067
imp 3784 4068
imp 3780 4069
imp 3765 4070
imp 3761 4071
imp 2634 4072
imp 2578 4073
imp 1530 4074
all 4075
= 83 81
imp 127 1857
all 4078
all 4079
imp 4080 171
imp 4081 39
imp 4082 39
imp 122 4083
imp 4084 39
imp 4085 39
all 4086
imp 4087 39
imp 4088 39
all 4089
imp 4090 39
imp 4091 218
imp 4092 39
imp 4093 39
all 4094
imp 4095 39
imp 4096 39
all 4097
imp 4098 39
imp 104 4099
imp 733 4100
all 4101
all 4102
imp 4103 39
imp 4077 4104
imp 4105 39
imp 4106 39
all 4107
imp 4108 39
imp 4109 39
all 4110
imp 4111 39
+ 305 1
* 105 83
s 4114
= 4113 4115
imp 4116 39
all 4117
imp 4118 39
* 1 4115
+ 4120 304
= 345 4121
imp 4122 39
all 4123
imp 4124 39
imp 4125 39
imp 4119 4126
imp 4127 39
= 256 298
imp 4129 39
all 4130
imp 4131 39
* 255 397
s 4133
= 72 4134
imp 4135 39
all 4136
imp 4137 39
* 1 4134
+ 4139 17
= 343 4140
imp 4141 39
all 4142
imp 4143 39
imp 4144 39
imp 4138 4145
imp 4146 39
* 277 397
s 4148
= 7 4149
imp 4150 39
all 4151
imp 4152 39
* 1 4149
+ 4154 5
= 343 4155
imp 4156 39
all 4157
imp 4158 39
imp 4159 39
imp 4153 4160
imp 4161 39
= 72 2061
imp 4163 39
all 4164
imp 4165 39
= 324 1385
imp 4167 39
all 4168
imp 4169 39
imp 4170 333
imp 4171 39
imp 4172 39
imp 323 4173
imp 4174 39
imp 4175 483
imp 4175 39
imp 4177 534
imp 4178 39
imp 4176 4179
imp 4180 39
imp 104 4181
imp 4166 4182
all 4183
all 4184
imp 4185 39
imp 297 4186
imp 4187 39
imp 4188 39
imp 296 4189
imp 4190 39
imp 4191 39
all 4192
imp 4193 39
imp 4194 39
all 4195
imp 4196 39
imp 4197 39
all 4198
imp 4199 39
imp 4200 39
all 4201
imp 4202 39
imp 4162 4203
imp 4147 4204
imp 4132 4205
all 4206
all 4207
all 4208
* 624 83
s 4210
= 2976 4211
imp 4212 39
all 4213
imp 4214 39
* 1 4211
+ 4216 123
= 345 4217
imp 4218 39
all 4219
imp 4220 39
imp 4221 39
imp 4215 4222
imp 4223 39
imp 733 584
all 4225
all 4226
imp 4227 39
imp 3590 4228
imp 4229 39
imp 4230 39
all 4231
imp 4232 39
imp 4233 39
all 4234
imp 4235 39
imp 4236 39
imp 4224 4237
imp 4238 39
imp 4239 39
imp 4209 4240
imp 4241 39
imp 4242 39
imp 4128 4243
imp 4244 39
imp 4245 39
imp 4112 4246
imp 4247 39
= 107 346
imp 4249 39
all 4250
imp 4251 39
= 1 346
imp 316 4253
imp 1965 4254
all 4255
imp 4256 39
imp 4252 4257
imp 4258 39
imp 2474 3852
imp 4260 39
imp 4261 39
all 4262
imp 4263 39
imp 1840 1146
all 4265
all 4266
imp 4267 1066
imp 4268 39
imp 4269 39
imp 122 4270
imp 4271 39
imp 4272 39
all 4273
imp 4274 39
imp 4275 39
all 4276
imp 4277 39
* 83 5
+ 17 4279
+ 105 1974
= 4280 4281
imp 4282 39
all 4283
imp 4284 39
imp 4285 39
all 4286
imp 4287 39
imp 4288 39
imp 4278 4289
imp 4290 39
imp 4291 39
all 4292
imp 4293 39
imp 4294 39
imp 2914 4295
imp 1832 4296
all 4297
= 2965 397
imp 4299 39
all 4300
imp 4301 39
= 2931 17
imp 4303 39
all 4304
imp 4305 39
imp 4306 39
= 2976 2758
imp 4308 39
all 4309
imp 4310 39
= 1934 2040
imp 4312 39
all 4313
imp 4314 39
= 310 339
imp 4316 39
all 4317
imp 4318 39
imp 4319 1965
imp 1957 4320
imp 2988 4321
all 4322
* 84 371
s 4324
= 827 4325
imp 4326 39
all 4327
imp 4328 39
* 1 4325
+ 4330 382
= 1130 4331
imp 4332 39
all 4333
imp 4334 39
imp 4335 39
imp 4329 4336
imp 4337 39
imp 4338 875
imp 4339 39
imp 4340 39
all 4341
imp 4342 39
imp 4343 39
all 4344
imp 4345 39
+ 128 1
= 4347 105
imp 4348 39
all 4349
imp 4350 39
imp 4351 2297
imp 3064 2332
imp 4353 39
imp 4354 39
imp 122 4355
imp 4356 39
imp 4357 39
all 4358
imp 4359 39
imp 4360 39
all 4361
imp 4362 39
imp 4363 2346
imp 4364 39
imp 4365 39
all 4366
imp 4367 39
= 107 128
imp 4369 39
all 4370
imp 4371 39
= 2257 5
imp 4373 39
all 4374
imp 4375 39
imp 4376 39
imp 2356 4377
imp 4372 4378
imp 4379 39
imp 4368 4380
imp 4381 39
imp 4382 39
imp 2300 4383
imp 4384 39
imp 4385 39
imp 4352 4386
imp 4387 39
imp 4388 39
all 4389
imp 4390 39
imp 4351 2377
imp 2384 3061
all 4393
all 4394
imp 4395 2403
imp 4396 39
imp 4397 39
imp 122 4398
imp 4399 39
imp 4400 39
all 4401
imp 4402 39
imp 4403 39
all 4404
imp 4405 39
imp 4406 2416
imp 4407 39
imp 4408 39
all 4409
imp 4410 39
imp 2422 4377
imp 4372 4412
imp 4413 39
imp 4411 4414
imp 4415 39
imp 4416 39
imp 2380 4417
imp 4418 39
imp 4419 39
imp 4392 4420
imp 4421 39
imp 4422 39
all 4423
imp 4424 39
imp 4425 37
imp 4391 4426
all 4427
all 4428
imp 4346 4429
imp 1985 4430
imp 1973 4431
imp 4323 4432
imp 4315 4433
imp 1933 4434
imp 2984 4435
imp 4311 4436
all 4437
all 4438
all 4439
all 4440
all 4441
all 4442
all 4443
= 1920 2758
imp 4445 39
all 4446
imp 4447 39
imp 1942 4321
all 4449
* 1986 371
s 4451
= 827 4452
imp 4453 39
all 4454
imp 4455 39
* 1 4452
+ 4457 382
= 1130 4458
imp 4459 39
all 4460
imp 4461 39
imp 4462 39
imp 4456 4463
imp 4464 39
imp 4465 875
imp 4466 39
imp 4467 39
all 4468
imp 4469 39
imp 4470 39
all 4471
imp 4472 39
imp 4473 4429
imp 1985 4474
imp 1973 4475
imp 4450 4476
imp 4315 4477
imp 1933 4478
imp 1929 4479
imp 4448 4480
all 4481
all 4482
all 4483
all 4484
all 4485
all 4486
all 4487
imp 4444 4488
imp 4307 4489
imp 4302 4490
imp 2964 4491
imp 4298 4492
imp 4264 4493
imp 2863 4494
imp 4259 4495
imp 2483 4496
imp 4248 4497
imp 2634 4498
imp 2578 4499
imp 1530 4500
all 4501
all 4502
= 345 81
* 5 2243
s 4505
+ 4506 1
= 4507 134
imp 4508 39
all 4509
imp 4510 39
+ 139 4505
= 95 4512
imp 4513 39
all 4514
imp 4515 39
imp 4516 39
imp 4511 4517
imp 4518 39
imp 104 4519
imp 127 4520
all 4521
all 4522
imp 4523 171
imp 4524 39
imp 4525 39
imp 122 4526
imp 4527 39
imp 4528 39
all 4529
imp 4530 39
imp 4531 39
all 4532
imp 4533 39
imp 4534 218
imp 4535 39
imp 4536 39
all 4537
imp 4538 39
imp 4539 39
all 4540
imp 4541 39
imp 104 4542
imp 1236 4543
all 4544
all 4545
imp 4546 39
imp 4504 4547
imp 4548 39
imp 4549 39
all 4550
imp 4551 39
imp 4552 39
all 4553
imp 4554 39
+ 84 1
* 105 345
s 4557
= 4556 4558
imp 4559 39
all 4560
imp 4561 39
* 1 4558
+ 4563 83
= 341 4564
imp 4565 39
all 4566
imp 4567 39
imp 4568 39
imp 4562 4569
imp 4570 39
= 256 914
imp 4572 39
all 4573
imp 4574 39
* 255 343
s 4576
= 72 4577
imp 4578 39
all 4579
imp 4580 39
* 1 4577
+ 4582 17
= 298 4583
imp 4584 39
all 4585
imp 4586 39
imp 4587 39
imp 4581 4588
imp 4589 39
* 277 343
s 4591
= 7 4592
imp 4593 39
all 4594
imp 4595 39
* 1 4592
+ 4597 5
= 298 4598
imp 4599 39
all 4600
imp 4601 39
imp 4602 39
imp 4596 4603
imp 4604 39
= 72 2043
imp 4606 39
all 4607
imp 4608 39
= 324 1766
imp 4610 39
all 4611
imp 4612 39
imp 4613 333
imp 4614 39
imp 4615 39
imp 323 4616
imp 4617 39
imp 4618 483
imp 4618 39
imp 4620 534
imp 4621 39
imp 4619 4622
imp 4623 39
imp 104 4624
imp 4609 4625
all 4626
all 4627
imp 4628 39
imp 297 4629
imp 4630 39
imp 4631 39
imp 296 4632
imp 4633 39
imp 4634 39
all 4635
imp 4636 39
imp 4637 39
all 4638
imp 4639 39
imp 4640 39
all 4641
imp 4642 39
imp 4643 39
all 4644
imp 4645 39
imp 4605 4646
imp 4590 4647
imp 4575 4648
all 4649
all 4650
all 4651
* 398 345
s 4653
= 4113 4654
imp 4655 39
all 4656
imp 4657 39
* 1 4654
+ 4659 304
= 341 4660
imp 4661 39
all 4662
imp 4663 39
imp 4664 39
imp 4658 4665
imp 4666 39
imp 1236 584
all 4668
all 4669
imp 4670 39
imp 4077 4671
imp 4672 39
imp 4673 39
all 4674
imp 4675 39
imp 4676 39
all 4677
imp 4678 39
imp 4679 39
imp 4667 4680
imp 4681 39
imp 4682 39
imp 4652 4683
imp 4684 39
imp 4685 39
imp 4571 4686
imp 4687 39
imp 4688 39
imp 4555 4689
imp 4690 39
imp 3446 2905
imp 4692 39
imp 4693 39
all 4694
imp 4695 39
imp 1840 2675
all 4697
all 4698
imp 4699 1066
imp 4700 39
imp 4701 39
imp 122 4702
imp 4703 39
imp 4704 39
all 4705
imp 4706 39
imp 4707 39
all 4708
imp 4709 39
imp 4710 2940
imp 4711 39
imp 4712 39
all 4713
imp 4714 39
imp 4715 39
imp 2914 4716
imp 1832 4717
all 4718
= 2965 343
imp 4720 39
all 4721
imp 4722 39
= 2976 2040
imp 4724 39
all 4725
imp 4726 39
= 1934 340
imp 4728 39
all 4729
imp 4730 39
= 310 1385
imp 4732 39
all 4733
imp 4734 39
imp 4735 1965
imp 1957 4736
imp 2988 4737
all 4738
* 84 1130
s 4740
= 827 4741
imp 4742 39
all 4743
imp 4744 39
* 1 4741
+ 4746 382
= 339 4747
imp 4748 39
all 4749
imp 4750 39
imp 4751 39
imp 4745 4752
imp 4753 39
imp 4754 875
imp 4755 39
imp 4756 39
all 4757
imp 4758 39
imp 4759 39
all 4760
imp 4761 39
imp 4762 2540
imp 1985 4763
imp 1973 4764
imp 4739 4765
imp 4731 4766
imp 1933 4767
imp 2984 4768
imp 4727 4769
all 4770
all 4771
all 4772
all 4773
all 4774
all 4775
all 4776
= 1920 2040
imp 4778 39
all 4779
imp 4780 39
imp 1942 4737
all 4782
* 1986 1130
s 4784
= 827 4785
imp 4786 39
all 4787
imp 4788 39
* 1 4785
+ 4790 382
= 339 4791
imp 4792 39
all 4793
imp 4794 39
imp 4795 39
imp 4789 4796
imp 4797 39
imp 4798 875
imp 4799 39
imp 4800 39
all 4801
imp 4802 39
imp 4803 39
all 4804
imp 4805 39
imp 4806 2540
imp 1985 4807
imp 1973 4808
imp 4783 4809
imp 4731 4810
imp 1933 4811
imp 1929 4812
imp 4781 4813
all 4814
all 4815
all 4816
all 4817
all 4818
all 4819
all 4820
imp 4777 4821
imp 2975 4822
imp 4723 4823
imp 2964 4824
imp 4719 4825
imp 4696 4826
imp 2863 4827
imp 2859 4828
imp 3455 4829
imp 4691 4830
imp 2634 4831
imp 2578 4832
imp 1530 4833
all 4834
all 4835
all 4836
= 341 81
imp 2319 171
imp 4839 39
imp 4840 39
imp 122 4841
imp 4842 39
imp 4843 39
all 4844
imp 4845 39
imp 4846 39
all 4847
imp 4848 39
imp 4849 218
imp 4850 39
imp 4851 39
all 4852
imp 4853 39
imp 4854 39
all 4855
imp 4856 39
imp 104 4857
imp 2762 4858
all 4859
all 4860
imp 4861 39
imp 4838 4862
imp 4863 39
imp 4864 39
all 4865
imp 4866 39
imp 4867 39
all 4868
imp 4869 39
+ 3722 1
* 105 341
s 4872
= 4871 4873
imp 4874 39
all 4875
imp 4876 39
* 1 4873
+ 4878 345
= 397 4879
imp 4880 39
all 4881
imp 4882 39
imp 4883 39
imp 4877 4884
imp 4885 39
= 256 128
imp 4887 39
all 4888
imp 4889 39
* 255 298
s 4891
= 72 4892
imp 4893 39
all 4894
imp 4895 39
* 1 4892
+ 4897 17
= 914 4898
imp 4899 39
all 4900
imp 4901 39
imp 4902 39
imp 4896 4903
imp 4904 39
* 277 298
s 4906
= 7 4907
imp 4908 39
all 4909
imp 4910 39
* 1 4907
+ 4912 5
= 914 4913
imp 4914 39
all 4915
imp 4916 39
imp 4917 39
imp 4911 4918
imp 4919 39
= 72 2234
imp 4921 39
all 4922
imp 4923 39
= 324 1841
imp 4925 39
all 4926
imp 4927 39
imp 4928 333
imp 4929 39
imp 4930 39
imp 323 4931
imp 4932 39
imp 4933 483
imp 4933 39
imp 4935 534
imp 4936 39
imp 4934 4937
imp 4938 39
imp 104 4939
imp 4924 4940
all 4941
all 4942
imp 4943 39
imp 297 4944
imp 4945 39
imp 4946 39
imp 296 4947
imp 4948 39
imp 4949 39
all 4950
imp 4951 39
imp 4952 39
all 4953
imp 4954 39
imp 4955 39
all 4956
imp 4957 39
imp 4958 39
all 4959
imp 4960 39
imp 4920 4961
imp 4905 4962
imp 4890 4963
all 4964
all 4965
all 4966
* 2655 341
s 4968
= 1182 4969
imp 4970 39
all 4971
imp 4972 39
* 1 4969
+ 4974 261
= 397 4975
imp 4976 39
all 4977
imp 4978 39
imp 4979 39
imp 4973 4980
imp 4981 39
imp 2762 584
all 4983
all 4984
imp 4985 39
imp 1125 4986
imp 4987 39
imp 4988 39
all 4989
imp 4990 39
imp 4991 39
all 4992
imp 4993 39
imp 4994 39
imp 4982 4995
imp 4996 39
imp 4997 39
imp 4967 4998
imp 4999 39
imp 5000 39
imp 4886 5001
imp 5002 39
imp 5003 39
imp 4870 5004
imp 5005 39
imp 3937 2905
imp 5007 39
imp 5008 39
all 5009
imp 5010 39
imp 1840 3061
all 5012
all 5013
imp 5014 1066
imp 5015 39
imp 5016 39
imp 122 5017
imp 5018 39
imp 5019 39
all 5020
imp 5021 39
imp 5022 39
all 5023
imp 5024 39
imp 5025 2940
imp 5026 39
imp 5027 39
all 5028
imp 5029 39
imp 5030 39
imp 2914 5031
imp 1832 5032
all 5033
= 2965 298
imp 5035 39
all 5036
imp 5037 39
= 2976 340
imp 5039 39
all 5040
imp 5041 39
= 1934 2061
imp 5043 39
all 5044
imp 5045 39
= 310 1766
imp 5047 39
all 5048
imp 5049 39
imp 5050 1965
imp 1957 5051
imp 2988 5052
all 5053
* 84 339
s 5055
= 827 5056
imp 5057 39
all 5058
imp 5059 39
* 1 5056
+ 5061 382
= 1385 5062
imp 5063 39
all 5064
imp 5065 39
imp 5066 39
imp 5060 5067
imp 5068 39
imp 5069 875
imp 5070 39
imp 5071 39
all 5072
imp 5073 39
imp 5074 39
all 5075
imp 5076 39
imp 5077 2540
imp 1985 5078
imp 1973 5079
imp 5054 5080
imp 5046 5081
imp 1933 5082
imp 2984 5083
imp 5042 5084
all 5085
all 5086
all 5087
all 5088
all 5089
all 5090
all 5091
= 1920 340
imp 5093 39
all 5094
imp 5095 39
imp 1942 5052
all 5097
* 1986 339
s 5099
= 827 5100
imp 5101 39
all 5102
imp 5103 39
* 1 5100
+ 5105 382
= 1385 5106
imp 5107 39
all 5108
imp 5109 39
imp 5110 39
imp 5104 5111
imp 5112 39
imp 5113 875
imp 5114 39
imp 5115 39
all 5116
imp 5117 39
imp 5118 39
all 5119
imp 5120 39
imp 5121 2540
imp 1985 5122
imp 1973 5123
imp 5098 5124
imp 5046 5125
imp 1933 5126
imp 1929 5127
imp 5096 5128
all 5129
all 5130
all 5131
all 5132
all 5133
all 5134
all 5135
imp 5092 5136
imp 2975 5137
imp 5038 5138
imp 2964 5139
imp 5034 5140
imp 5011 5141
imp 2863 5142
imp 2859 5143
imp 3946 5144
imp 5006 5145
imp 2634 5146
imp 2578 5147
imp 1530 5148
all 5149
all 5150
all 5151
all 5152
v n27
* 5 5154
s 5155
+ 5156 1
= 5157 134
imp 5158 39
all 5159
imp 5160 39
+ 139 5155
= 95 5162
imp 5163 39
all 5164
imp 5165 39
imp 5166 39
imp 5161 5167
imp 5168 39
imp 104 5169
imp 127 5170
all 5171
all 5172
imp 5173 171
imp 5174 39
imp 5175 39
imp 122 5176
imp 5177 39
imp 5178 39
all 5179
imp 5180 39
imp 5181 39
all 5182
imp 5183 39
imp 5184 218
imp 5185 39
imp 5186 39
all 5187
imp 5188 39
imp 5189 39
all 5190
imp 5191 39
imp 104 5192
imp 3149 5193
all 5194
all 5195
imp 5196 39
imp 2654 5197
imp 5198 39
imp 5199 39
all 5200
imp 5201 39
imp 5202 39
all 5203
imp 5204 39
* 105 397
s 5206
= 2711 5207
imp 5208 39
all 5209
imp 5210 39
* 1 5207
+ 5212 154
= 343 5213
imp 5214 39
all 5215
imp 5216 39
imp 5217 39
imp 5211 5218
imp 5219 39
= 256 364
imp 5221 39
all 5222
imp 5223 39
* 255 914
s 5225
= 72 5226
imp 5227 39
all 5228
imp 5229 39
* 1 5226
+ 5231 17
= 128 5232
imp 5233 39
all 5234
imp 5235 39
imp 5236 39
imp 5230 5237
imp 5238 39
* 277 914
s 5240
= 7 5241
imp 5242 39
all 5243
imp 5244 39
* 1 5241
+ 5246 5
= 128 5247
imp 5248 39
all 5249
imp 5250 39
imp 5251 39
imp 5245 5252
imp 5253 39
s 2243
= 72 5255
imp 5256 39
all 5257
imp 5258 39
= 324 2243
imp 5260 39
all 5261
imp 5262 39
imp 5263 333
imp 5264 39
imp 5265 39
imp 323 5266
imp 5267 39
imp 5268 483
imp 5268 39
imp 5270 534
imp 5271 39
imp 5269 5272
imp 5273 39
imp 104 5274
imp 5259 5275
all 5276
all 5277
imp 5278 39
imp 297 5279
imp 5280 39
imp 5281 39
imp 296 5282
imp 5283 39
imp 5284 39
all 5285
imp 5286 39
imp 5287 39
all 5288
imp 5289 39
imp 5290 39
all 5291
imp 5292 39
imp 5293 39
all 5294
imp 5295 39
imp 5254 5296
imp 5239 5297
imp 5224 5298
all 5299
all 5300
all 5301
* 299 397
s 5303
= 1182 5304
imp 5305 39
all 5306
imp 5307 39
* 1 5304
+ 5309 261
= 343 5310
imp 5311 39
all 5312
imp 5313 39
imp 5314 39
imp 5308 5315
imp 5316 39
imp 3149 584
all 5318
all 5319
imp 5320 39
imp 1125 5321
imp 5322 39
imp 5323 39
all 5324
imp 5325 39
imp 5326 39
all 5327
imp 5328 39
imp 5329 39
imp 5317 5330
imp 5331 39
imp 5332 39
imp 5302 5333
imp 5334 39
imp 5335 39
imp 5220 5336
imp 5337 39
imp 5338 39
imp 5205 5339
imp 5340 39
imp 4363 2905
imp 5342 39
imp 5343 39
all 5344
imp 5345 39
imp 1840 1782
all 5347
all 5348
imp 5349 1066
imp 5350 39
imp 5351 39
imp 122 5352
imp 5353 39
imp 5354 39
all 5355
imp 5356 39
imp 5357 39
all 5358
imp 5359 39
imp 5360 2940
imp 5361 39
imp 5362 39
all 5363
imp 5364 39
imp 5365 39
imp 2914 5366
imp 1832 5367
all 5368
= 2965 914
imp 5370 39
all 5371
imp 5372 39
= 2976 2061
imp 5374 39
all 5375
imp 5376 39
= 1934 2043
imp 5378 39
all 5379
imp 5380 39
= 310 1841
imp 5382 39
all 5383
imp 5384 39
imp 5385 1965
imp 1957 5386
imp 2988 5387
all 5388
* 84 1385
s 5390
= 827 5391
imp 5392 39
all 5393
imp 5394 39
* 1 5391
+ 5396 382
= 1766 5397
imp 5398 39
all 5399
imp 5400 39
imp 5401 39
imp 5395 5402
imp 5403 39
imp 5404 875
imp 5405 39
imp 5406 39
all 5407
imp 5408 39
imp 5409 39
all 5410
imp 5411 39
imp 5412 2540
imp 1985 5413
imp 1973 5414
imp 5389 5415
imp 5381 5416
imp 1933 5417
imp 2984 5418
imp 5377 5419
all 5420
all 5421
all 5422
all 5423
all 5424
all 5425
all 5426
= 1920 2061
imp 5428 39
all 5429
imp 5430 39
imp 1942 5387
all 5432
* 1986 1385
s 5434
= 827 5435
imp 5436 39
all 5437
imp 5438 39
* 1 5435
+ 5440 382
= 1766 5441
imp 5442 39
all 5443
imp 5444 39
imp 5445 39
imp 5439 5446
imp 5447 39
imp 5448 875
imp 5449 39
imp 5450 39
all 5451
imp 5452 39
imp 5453 39
all 5454
imp 5455 39
imp 5456 2540
imp 1985 5457
imp 1973 5458
imp 5433 5459
imp 5381 5460
imp 1933 5461
imp 1929 5462
imp 5431 5463
all 5464
all 5465
all 5466
all 5467
all 5468
all 5469
all 5470
imp 5427 5471
imp 2975 5472
imp 5373 5473
imp 2964 5474
imp 5369 5475
imp 5346 5476
imp 2863 5477
imp 2859 5478
imp 4372 5479
imp 5341 5480
imp 2634 5481
imp 2578 5482
imp 1530 5483
all 5484
all 5485
all 5486
all 5487
all 5488
imp 2654 1590
imp 5490 39
imp 5491 39
all 5492
imp 5493 39
imp 5494 39
all 5495
imp 5496 39
= 298 2716
imp 5498 39
all 5499
imp 5500 39
imp 5501 39
imp 2715 5502
imp 5503 39
= 364 2735
imp 5505 39
all 5506
imp 5507 39
imp 5508 39
imp 2733 5509
imp 5510 39
= 364 2750
imp 5512 39
all 5513
imp 5514 39
imp 5515 39
imp 2748 5516
imp 5517 39
imp 5518 1691
imp 5511 5519
imp 1618 5520
all 5521
all 5522
all 5523
* 915 346
s 5525
= 1182 5526
imp 5527 39
all 5528
imp 5529 39
* 1 5526
+ 5531 261
= 298 5532
imp 5533 39
all 5534
imp 5535 39
imp 5536 39
imp 5530 5537
imp 5538 39
imp 1125 1718
imp 5540 39
imp 5541 39
all 5542
imp 5543 39
imp 5544 39
all 5545
imp 5546 39
imp 5547 39
imp 5539 5548
imp 5549 39
imp 5550 39
imp 5524 5551
imp 5552 39
imp 5553 39
imp 5504 5554
imp 5555 39
imp 5556 39
imp 5497 5557
imp 5558 39
imp 3597 2332
imp 5560 39
imp 5561 39
imp 122 5562
imp 5563 39
imp 5564 39
all 5565
imp 5566 39
imp 5567 39
all 5568
imp 5569 39
imp 5570 2905
imp 5571 39
imp 5572 39
all 5573
imp 5574 39
imp 1871 2940
imp 5576 39
imp 5577 39
all 5578
imp 5579 39
imp 5580 39
imp 2914 5581
imp 1832 5582
all 5583
= 2965 128
imp 5585 39
all 5586
imp 5587 39
= 2976 2043
imp 5589 39
all 5590
imp 5591 39
imp 2988 2249
all 5593
= 1841 2167
imp 5595 39
all 5596
imp 5597 39
imp 5598 39
imp 2165 5599
imp 5600 39
imp 5601 875
imp 5602 39
imp 5603 39
all 5604
imp 5605 39
imp 5606 39
all 5607
imp 5608 39
imp 5609 2540
imp 1985 5610
imp 1973 5611
imp 5594 5612
imp 2238 5613
imp 1933 5614
imp 2984 5615
imp 5592 5616
all 5617
all 5618
all 5619
all 5620
all 5621
all 5622
all 5623
= 1920 2043
imp 5625 39
all 5626
imp 5627 39
imp 1942 2249
all 5629
= 1841 1994
imp 5631 39
all 5632
imp 5633 39
imp 5634 39
imp 1992 5635
imp 5636 39
imp 5637 875
imp 5638 39
imp 5639 39
all 5640
imp 5641 39
imp 5642 39
all 5643
imp 5644 39
imp 5645 2540
imp 1985 5646
imp 1973 5647
imp 5630 5648
imp 2238 5649
imp 1933 5650
imp 1929 5651
imp 5628 5652
all 5653
all 5654
all 5655
all 5656
all 5657
all 5658
all 5659
imp 5624 5660
imp 2975 5661
imp 5588 5662
imp 2964 5663
imp 5584 5664
imp 5575 5665
imp 2863 5666
imp 2859 5667
imp 1742 5668
imp 5559 5669
imp 2634 5670
imp 2578 5671
imp 1530 5672
all 5673
all 5674
all 5675
all 5676
all 5677
all 5678
* 5 2044
s 5680
+ 5681 1
= 5682 134
imp 5683 39
all 5684
imp 5685 39
+ 139 5680
= 95 5687
imp 5688 39
all 5689
imp 5690 39
imp 5691 39
imp 5686 5692
imp 5693 39
imp 104 5694
imp 127 5695
all 5696
all 5697
imp 5698 171
imp 5699 39
imp 5700 39
imp 122 5701
imp 5702 39
imp 5703 39
all 5704
imp 5705 39
imp 5706 39
all 5707
imp 5708 39
imp 5709 218
imp 5710 39
imp 5711 39
all 5712
imp 5713 39
imp 5714 39
all 5715
imp 5716 39
imp 104 5717
imp 4166 5718
all 5719
all 5720
imp 5721 39
imp 2654 5722
imp 5723 39
imp 5724 39
all 5725
imp 5726 39
imp 5727 39
all 5728
imp 5729 39
= 256 1130
imp 5731 39
all 5732
imp 5733 39
s 5154
= 72 5735
imp 5736 39
all 5737
imp 5738 39
= 324 5154
imp 5740 39
all 5741
imp 5742 39
imp 5743 333
imp 5744 39
imp 5745 39
imp 323 5746
imp 5747 39
imp 5748 483
imp 5748 39
imp 5750 534
imp 5751 39
imp 5749 5752
imp 5753 39
imp 104 5754
imp 5739 5755
all 5756
all 5757
imp 5758 39
imp 297 5759
imp 5760 39
imp 5761 39
imp 296 5762
imp 5763 39
imp 5764 39
all 5765
imp 5766 39
imp 5767 39
all 5768
imp 5769 39
imp 5770 39
all 5771
imp 5772 39
imp 5773 39
all 5774
imp 5775 39
imp 2757 5776
imp 2742 5777
imp 5734 5778
all 5779
all 5780
all 5781
* 729 346
s 5783
= 1182 5784
imp 5785 39
all 5786
imp 5787 39
* 1 5784
+ 5789 261
= 123 5790
imp 5791 39
all 5792
imp 5793 39
imp 5794 39
imp 5788 5795
imp 5796 39
imp 4166 584
all 5798
all 5799
imp 5800 39
imp 1125 5801
imp 5802 39
imp 5803 39
all 5804
imp 5805 39
imp 5806 39
all 5807
imp 5808 39
imp 5809 39
imp 5797 5810
imp 5811 39
imp 5812 39
imp 5782 5813
imp 5814 39
imp 5815 39
imp 2723 5816
imp 5817 39
imp 5818 39
imp 5730 5819
imp 5820 39
= 107 371
imp 5822 39
all 5823
imp 5824 39
imp 4080 2332
imp 5826 39
imp 5827 39
imp 122 5828
imp 5829 39
imp 5830 39
all 5831
imp 5832 39
imp 5833 39
all 5834
imp 5835 39
imp 5836 2905
imp 5837 39
imp 5838 39
all 5839
imp 5840 39
imp 1840 4520
all 5842
all 5843
imp 5844 1066
imp 5845 39
imp 5846 39
imp 122 5847
imp 5848 39
imp 5849 39
all 5850
imp 5851 39
imp 5852 39
all 5853
imp 5854 39
imp 5855 2940
imp 5856 39
imp 5857 39
all 5858
imp 5859 39
imp 5860 39
imp 2914 5861
imp 1832 5862
all 5863
= 2965 364
imp 5865 39
all 5866
imp 5867 39
= 2976 2234
imp 5869 39
all 5870
imp 5871 39
= 1934 5255
imp 5873 39
all 5874
imp 5875 39
= 310 1649
imp 5877 39
all 5878
imp 5879 39
imp 5880 1965
imp 1957 5881
imp 2988 5882
all 5883
imp 5884 2993
imp 5876 5885
imp 1933 5886
imp 2984 5887
imp 5872 5888
all 5889
all 5890
all 5891
all 5892
all 5893
all 5894
all 5895
= 1920 2234
imp 5897 39
all 5898
imp 5899 39
imp 1942 5882
all 5901
imp 5902 3008
imp 5876 5903
imp 1933 5904
imp 1929 5905
imp 5900 5906
all 5907
all 5908
all 5909
all 5910
all 5911
all 5912
all 5913
imp 5896 5914
imp 2975 5915
imp 5868 5916
imp 2964 5917
imp 5864 5918
imp 5841 5919
imp 2863 5920
imp 2859 5921
imp 5825 5922
imp 5821 5923
imp 2634 5924
imp 2578 5925
imp 1530 5926
all 5927
all 5928
all 5929
all 5930
all 5931
all 5932
all 5933
* 5 2051
s 5935
+ 5936 1
= 5937 134
imp 5938 39
all 5939
imp 5940 39
+ 139 5935
= 95 5942
imp 5943 39
all 5944
imp 5945 39
imp 5946 39
imp 5941 5947
imp 5948 39
imp 104 5949
imp 127 5950
all 5951
all 5952
imp 5953 171
imp 5954 39
imp 5955 39
imp 122 5956
imp 5957 39
imp 5958 39
all 5959
imp 5960 39
imp 5961 39
all 5962
imp 5963 39
imp 5964 218
imp 5965 39
imp 5966 39
all 5967
imp 5968 39
imp 5969 39
all 5970
imp 5971 39
imp 104 5972
imp 4609 5973
all 5974
all 5975
imp 5976 39
imp 2654 5977
imp 5978 39
imp 5979 39
all 5980
imp 5981 39
imp 5982 39
all 5983
imp 5984 39
s 1547
= 72 5986
imp 5987 39
all 5988
imp 5989 39
= 324 1547
imp 5991 39
all 5992
imp 5993 39
imp 5994 333
imp 5995 39
imp 5996 39
imp 323 5997
imp 5998 39
imp 5999 483
imp 5999 39
imp 6001 534
imp 6002 39
imp 6000 6003
imp 6004 39
imp 104 6005
imp 5990 6006
all 6007
all 6008
imp 6009 39
imp 297 6010
imp 6011 39
imp 6012 39
imp 296 6013
imp 6014 39
imp 6015 39
all 6016
imp 6017 39
imp 6018 39
all 6019
imp 6020 39
imp 6021 39
all 6022
imp 6023 39
imp 6024 39
all 6025
imp 6026 39
imp 2757 6027
imp 2742 6028
imp 2727 6029
all 6030
all 6031
all 6032
imp 4609 584
all 6034
all 6035
imp 6036 39
imp 1125 6037
imp 6038 39
imp 6039 39
all 6040
imp 6041 39
imp 6042 39
all 6043
imp 6044 39
imp 6045 39
imp 2820 6046
imp 6047 39
imp 6048 39
imp 6033 6049
imp 6050 39
imp 6051 39
imp 2723 6052
imp 6053 39
imp 6054 39
imp 5985 6055
imp 6056 39
= 107 1130
imp 6058 39
all 6059
imp 6060 39
imp 4523 2332
imp 6062 39
imp 6063 39
imp 122 6064
imp 6065 39
imp 6066 39
all 6067
imp 6068 39
imp 6069 39
all 6070
imp 6071 39
imp 6072 2905
imp 6073 39
imp 6074 39
all 6075
imp 6076 39
imp 1840 2316
all 6078
all 6079
imp 6080 1066
imp 6081 39
imp 6082 39
imp 122 6083
imp 6084 39
imp 6085 39
all 6086
imp 6087 39
imp 6088 39
all 6089
imp 6090 39
imp 6091 2940
imp 6092 39
imp 6093 39
all 6094
imp 6095 39
imp 6096 39
imp 2914 6097
imp 1832 6098
all 6099
= 2965 371
imp 6101 39
all 6102
imp 6103 39
= 1934 1650
imp 6105 39
all 6106
imp 6107 39
= 310 5154
imp 6109 39
all 6110
imp 6111 39
imp 6112 1965
imp 1957 6113
imp 2988 6114
all 6115
imp 6116 2993
imp 6108 6117
imp 1933 6118
imp 2984 6119
imp 2980 6120
all 6121
all 6122
all 6123
all 6124
all 6125
all 6126
all 6127
imp 1942 6114
all 6129
imp 6130 3008
imp 6108 6131
imp 1933 6132
imp 1929 6133
imp 1924 6134
all 6135
all 6136
all 6137
all 6138
all 6139
all 6140
all 6141
imp 6128 6142
imp 2975 6143
imp 6104 6144
imp 2964 6145
imp 6100 6146
imp 6077 6147
imp 2863 6148
imp 2859 6149
imp 6061 6150
imp 6057 6151
imp 2634 6152
imp 2578 6153
imp 1530 6154
all 6155
all 6156
all 6157
all 6158
all 6159
all 6160
all 6161
all 6162
v n31
* 5 6164
s 6165
+ 6166 1
= 6167 134
imp 6168 39
all 6169
imp 6170 39
+ 139 6165
= 95 6172
imp 6173 39
all 6174
imp 6175 39
imp 6176 39
imp 6171 6177
imp 6178 39
imp 104 6179
imp 127 6180
all 6181
all 6182
imp 6183 171
imp 6184 39
imp 6185 39
imp 122 6186
imp 6187 39
imp 6188 39
all 6189
imp 6190 39
imp 6191 39
all 6192
imp 6193 39
imp 6194 218
imp 6195 39
imp 6196 39
all 6197
imp 6198 39
imp 6199 39
all 6200
imp 6201 39
imp 104 6202
imp 2659 6203
all 6204
all 6205
imp 6206 39
imp 2654 6207
imp 6208 39
imp 6209 39
all 6210
imp 6211 39
imp 6212 39
all 6213
imp 6214 39
imp 6215 2842
imp 6216 39
imp 2343 2905
imp 6218 39
imp 6219 39
all 6220
imp 6221 39
imp 1840 5170
all 6223
all 6224
imp 6225 1066
imp 6226 39
imp 6227 39
imp 122 6228
imp 6229 39
imp 6230 39
all 6231
imp 6232 39
imp 6233 39
all 6234
imp 6235 39
imp 6236 2940
imp 6237 39
imp 6238 39
all 6239
imp 6240 39
imp 6241 39
imp 2914 6242
imp 1832 6243
all 6244
imp 6245 3024
imp 6222 6246
imp 2863 6247
imp 2859 6248
imp 2355 6249
imp 6217 6250
imp 2634 6251
imp 2578 6252
imp 1530 6253
all 6254
all 6255
all 6256
all 6257
all 6258
all 6259
all 6260
all 6261
all 6262
hyp
spec 3043 83 6264
spec 6263 304 6265
spec 6163 123 6266
spec 5934 346 6267
spec 5679 154 6268
spec 5489 261 6269
spec 5153 95 6270
spec 4837 46 6271
spec 4503 17 6272
spec 4076 5 6273
spec 3589 1 6274
mp 1530 6275 6264
mp 2578 6276 6264
mp 2634 6277 6264
gen 6278
gen 6279
gen 6280
gen 6281
gen 6282
gen 6283
gen 6284
gen 6285
gen 6286
gen 6287
gen 6288
intro 6289
intro 6290
intro 6291
intro 6292
= 298 81
imp 6294 5722
imp 6295 39
imp 6296 39
all 6297
imp 6298 39
imp 6299 39
all 6300
imp 6301 39
+ 2655 1
* 105 298
s 6304
= 6303 6305
imp 6306 39
all 6307
imp 6308 39
* 1 6305
+ 6310 343
= 914 6311
imp 6312 39
all 6313
imp 6314 39
imp 6315 39
imp 6309 6316
imp 6317 39
* 255 364
s 6319
= 72 6320
imp 6321 39
all 6322
imp 6323 39
* 1 6320
+ 6325 17
= 371 6326
imp 6327 39
all 6328
imp 6329 39
imp 6330 39
imp 6324 6331
imp 6332 39
* 277 364
s 6334
= 7 6335
imp 6336 39
all 6337
imp 6338 39
* 1 6335
+ 6340 5
= 371 6341
imp 6342 39
all 6343
imp 6344 39
imp 6345 39
imp 6339 6346
imp 6347 39
imp 6348 5776
imp 6333 6349
imp 5734 6350
all 6351
all 6352
all 6353
* 729 298
s 6355
= 1599 6356
imp 6357 39
all 6358
imp 6359 39
* 1 6356
+ 6361 397
= 914 6362
imp 6363 39
all 6364
imp 6365 39
imp 6366 39
imp 6360 6367
imp 6368 39
imp 1542 5801
imp 6370 39
imp 6371 39
all 6372
imp 6373 39
imp 6374 39
all 6375
imp 6376 39
imp 6377 39
imp 6369 6378
imp 6379 39
imp 6380 39
imp 6354 6381
imp 6382 39
imp 6383 39
imp 6318 6384
imp 6385 39
imp 6386 39
imp 6302 6387
imp 6388 39
= 310 397
imp 6390 39
all 6391
imp 6392 39
= 1 341
imp 316 6394
imp 6393 6395
all 6396
imp 6397 39
imp 3235 6398
imp 6399 39
= 183 345
imp 6401 39
all 6402
imp 6403 39
= 72 914
imp 6405 39
all 6406
imp 6407 39
imp 6408 1857
all 6409
all 6410
* 2655 5
s 6412
= 256 6413
imp 6414 39
all 6415
imp 6416 39
* 1 6413
+ 6418 46
= 17 6419
imp 6420 39
all 6421
imp 6422 39
imp 6423 39
imp 6417 6424
imp 6425 39
imp 6426 39
imp 6411 6427
imp 6428 39
imp 6429 39
imp 122 6430
imp 6431 39
imp 6432 39
all 6433
imp 6434 39
imp 6435 39
all 6436
imp 6437 39
imp 6438 1883
imp 6439 39
imp 6440 39
all 6441
imp 6442 39
= 7 341
imp 6444 39
all 6445
imp 6446 39
* 298 5
+ 17 6448
+ 105 3456
= 6449 6450
imp 6451 39
all 6452
imp 6453 39
imp 6454 39
all 6455
imp 6456 39
imp 6457 39
imp 5855 6458
imp 6459 39
imp 6460 39
all 6461
imp 6462 39
imp 6463 39
imp 6447 6464
imp 1832 6465
all 6466
= 107 83
imp 6468 39
all 6469
imp 6470 39
= 310 345
imp 6472 39
all 6473
imp 6474 39
= 1 83
imp 316 6476
imp 6475 6477
all 6478
imp 6479 39
imp 6471 6480
imp 6481 39
= 1974 364
imp 6483 39
all 6484
imp 6485 39
= 3887 83
imp 6487 39
all 6488
imp 6489 39
imp 6490 39
s 305
+ 6492 1
= 6493 729
imp 6494 39
all 6495
imp 6496 39
= 3379 305
imp 6498 39
all 6499
imp 6500 39
= 183 123
imp 6502 39
all 6503
imp 6504 39
= 8 84
imp 6506 39
all 6507
imp 6508 39
= 310 304
imp 6510 39
all 6511
imp 6512 39
imp 3391 6513
imp 1957 6514
imp 6509 6515
all 6516
= 1974 123
imp 6518 39
all 6519
imp 6520 39
= 1913 123
imp 6522 39
all 6523
imp 6524 39
= 3401 123
imp 6526 39
all 6527
imp 6528 39
imp 6525 6529
s 3722
* 6531 128
s 6532
= 827 6533
imp 6534 39
all 6535
imp 6536 39
* 1 6533
+ 6538 382
= 364 6539
imp 6540 39
all 6541
imp 6542 39
imp 6543 39
imp 6537 6544
imp 6545 39
+ 261 46
* 6547 6547
+ 6548 261
+ 154 6549
* 6550 6550
+ 6551 154
+ 346 6552
* 6553 6553
+ 6554 346
+ 123 6555
* 6556 6556
+ 6557 123
+ 304 6558
* 6559 6559
+ 6560 304
s 6561
+ 6562 1
* 84 5
s 6564
= 6563 6565
imp 6566 39
all 6567
imp 6568 39
* 1 6565
+ 6570 6561
= 17 6571
imp 6572 39
all 6573
imp 6574 39
imp 6575 39
imp 6569 6576
imp 6577 39
imp 6578 39
imp 6546 6579
imp 6580 39
imp 6581 39
all 6582
imp 6583 39
imp 6584 39
all 6585
imp 6586 39
= 324 123
imp 6588 39
all 6589
imp 6590 39
imp 6591 39
imp 1240 6592
imp 6593 39
imp 6594 39
imp 323 6595
imp 6596 39
= 342 1130
* 2234 2051
s 6599
= 827 6600
imp 6601 39
all 6602
imp 6603 39
* 1 6600
+ 6605 382
= 6164 6606
imp 6607 39
all 6608
imp 6609 39
imp 6610 39
imp 6604 6611
imp 6612 39
* 2043 5
s 6614
= 947 6615
imp 6616 39
all 6617
imp 6618 39
* 1 6615
+ 6620 945
= 17 6621
imp 6622 39
all 6623
imp 6624 39
imp 6625 39
imp 6619 6626
imp 6627 39
imp 6628 39
imp 6613 6629
imp 6630 39
imp 6631 39
all 6632
imp 6633 39
imp 6634 39
all 6635
imp 6636 39
imp 6613 984
imp 6638 39
imp 6639 39
all 6640
imp 6641 39
imp 6642 39
all 6643
imp 6644 39
+ 298 397
* 6646 6646
+ 6647 298
+ 914 6648
* 6649 6649
+ 6650 914
+ 128 6651
* 6652 6652
+ 6653 128
+ 364 6654
* 6655 6655
+ 6656 364
+ 371 6657
* 6658 6658
+ 6659 371
= 6660 434
imp 6661 39
imp 6645 6662
imp 6663 39
imp 6664 39
imp 6637 6665
imp 6666 39
imp 6667 39
imp 6598 6668
imp 6669 39
imp 6670 39
all 6671
imp 6672 39
imp 6673 39
all 6674
imp 6675 39
imp 6676 39
all 6677
imp 6678 39
imp 6679 39
all 6680
imp 6681 39
imp 6682 39
all 6683
imp 6684 39
imp 6685 39
all 6686
imp 6687 39
imp 6688 39
all 6689
imp 6690 39
imp 6691 39
all 6692
imp 6693 39
imp 6694 39
all 6695
imp 6696 39
imp 6697 39
all 6698
imp 6699 39
imp 6700 39
all 6701
imp 6702 39
imp 6703 39
all 6704
imp 6705 39
imp 6706 39
all 6707
imp 6708 39
imp 6597 6709
imp 6597 39
* 3722 128
s 6712
= 827 6713
imp 6714 39
all 6715
imp 6716 39
* 1 6713
+ 6718 382
= 364 6719
imp 6720 39
all 6721
imp 6722 39
imp 6723 39
imp 6717 6724
imp 6725 39
imp 6726 6579
imp 6727 39
imp 6728 39
all 6729
imp 6730 39
imp 6731 39
all 6732
imp 6733 39
+ 123 154
* 6735 6735
+ 6736 123
+ 304 6737
* 6738 6738
+ 6739 304
+ 83 6740
* 6741 6741
+ 6742 83
+ 345 6743
* 6744 6744
+ 6745 345
+ 341 6746
* 6747 6747
+ 6748 341
= 6749 512
imp 6750 39
all 6751
imp 6752 39
imp 6753 39
all 6754
imp 6755 39
imp 6756 39
all 6757
imp 6758 39
imp 6759 39
all 6760
imp 6761 39
imp 6762 39
all 6763
imp 6764 39
imp 6765 39
all 6766
imp 6767 39
imp 6768 39
imp 6734 6769
imp 6770 39
imp 6711 6771
imp 6772 39
imp 6710 6773
imp 6774 39
+ 915 1
= 6776 2234
imp 6777 39
all 6778
imp 6779 39
= 4347 914
imp 6781 39
all 6782
imp 6783 39
= 8 128
imp 6785 39
all 6786
imp 6787 39
imp 6788 5882
all 6789
* 364 1
= 6791 346
imp 6792 39
all 6793
imp 6794 39
* 364 128
* 6796 1
= 6797 346
imp 6798 39
all 6799
imp 6800 39
imp 6795 6801
* 1232 1841
s 6803
= 827 6804
imp 6805 39
all 6806
imp 6807 39
* 1 6804
+ 6809 382
= 2243 6810
imp 6811 39
all 6812
imp 6813 39
imp 6814 39
imp 6808 6815
imp 6816 39
imp 6817 875
imp 6818 39
imp 6819 39
all 6820
imp 6821 39
imp 6822 39
all 6823
imp 6824 39
+ 1385 1
= 6826 105
imp 6827 39
all 6828
imp 6829 39
imp 6830 2297
imp 5173 2332
imp 6832 39
imp 6833 39
imp 122 6834
imp 6835 39
imp 6836 39
all 6837
imp 6838 39
imp 6839 39
all 6840
imp 6841 39
imp 6842 2346
imp 6843 39
imp 6844 39
all 6845
imp 6846 39
= 107 1385
imp 6848 39
all 6849
imp 6850 39
* 1385 1
= 6852 5
imp 6853 39
all 6854
imp 6855 39
imp 6856 39
imp 2356 6857
imp 6851 6858
imp 6859 39
imp 6847 6860
imp 6861 39
imp 6862 39
imp 2300 6863
imp 6864 39
imp 6865 39
imp 6831 6866
imp 6867 39
imp 6868 39
all 6869
imp 6870 39
imp 6830 2377
imp 2384 5170
all 6873
all 6874
imp 6875 2403
imp 6876 39
imp 6877 39
imp 122 6878
imp 6879 39
imp 6880 39
all 6881
imp 6882 39
imp 6883 39
all 6884
imp 6885 39
imp 6886 2416
imp 6887 39
imp 6888 39
all 6889
imp 6890 39
imp 2422 6857
imp 6851 6892
imp 6893 39
imp 6891 6894
imp 6895 39
imp 6896 39
imp 2380 6897
imp 6898 39
imp 6899 39
imp 6872 6900
imp 6901 39
imp 6902 39
all 6903
imp 6904 39
imp 6905 37
imp 6871 6906
all 6907
all 6908
imp 6825 6909
imp 6802 6910
imp 2261 6911
imp 6790 6912
imp 5876 6913
imp 1933 6914
imp 6784 6915
imp 6780 6916
all 6917
all 6918
all 6919
all 6920
all 6921
all 6922
all 6923
= 821 304
imp 6925 39
= 304 0
imp 6927 2297
= 2344 83
imp 6929 39
imp 3446 6930
imp 6931 39
imp 6932 39
all 6933
imp 6934 39
imp 6927 39
imp 6936 3461
imp 3455 6937
imp 6938 39
imp 6935 6939
imp 6940 39
imp 6941 39
imp 6928 6942
imp 6943 39
imp 6944 39
imp 3435 6945
imp 6946 39
imp 6947 39
all 6948
imp 6949 39
imp 2299 2377
imp 3490 2346
imp 6952 39
imp 6953 39
all 6954
imp 6955 39
imp 6956 3464
imp 6957 39
imp 6958 39
imp 6951 6959
imp 6960 39
imp 6961 39
imp 3476 6962
imp 6963 39
imp 6964 39
all 6965
imp 6966 39
imp 6967 37
imp 6950 6968
all 6969
all 6970
imp 6926 6971
imp 6924 6972
imp 6775 6973
imp 6587 6974
imp 6530 6975
imp 6521 6976
imp 6517 6977
imp 3874 6978
imp 6505 6979
imp 6501 6980
imp 6497 6981
imp 6491 6982
imp 6486 6983
imp 6482 6984
imp 6467 6985
imp 6443 6986
imp 6404 6987
imp 6400 6988
imp 5825 6989
imp 6389 6990
imp 2578 6991
= 914 81
imp 6993 5977
imp 6994 39
imp 6995 39
all 6996
imp 6997 39
imp 6998 39
all 6999
imp 7000 39
* 105 914
s 7002
= 2224 7003
imp 7004 39
all 7005
imp 7006 39
* 1 7003
+ 7008 298
= 128 7009
imp 7010 39
all 7011
imp 7012 39
imp 7013 39
imp 7007 7014
imp 7015 39
= 256 339
imp 7017 39
all 7018
imp 7019 39
* 255 371
s 7021
= 72 7022
imp 7023 39
all 7024
imp 7025 39
* 1 7022
+ 7027 17
= 1130 7028
imp 7029 39
all 7030
imp 7031 39
imp 7032 39
imp 7026 7033
imp 7034 39
* 277 371
s 7036
= 7 7037
imp 7038 39
all 7039
imp 7040 39
* 1 7037
+ 7042 5
= 1130 7043
imp 7044 39
all 7045
imp 7046 39
imp 7047 39
imp 7041 7048
imp 7049 39
imp 7050 6027
imp 7035 7051
imp 7020 7052
all 7053
all 7054
all 7055
* 1232 914
s 7057
= 6303 7058
imp 7059 39
all 7060
imp 7061 39
* 1 7058
+ 7063 343
= 128 7064
imp 7065 39
all 7066
imp 7067 39
imp 7068 39
imp 7062 7069
imp 7070 39
imp 6294 6037
imp 7072 39
imp 7073 39
all 7074
imp 7075 39
imp 7076 39
all 7077
imp 7078 39
imp 7079 39
imp 7071 7080
imp 7081 39
imp 7082 39
imp 7056 7083
imp 7084 39
imp 7085 39
imp 7016 7086
imp 7087 39
imp 7088 39
imp 7001 7089
imp 7090 39
= 310 343
imp 7092 39
all 7093
imp 7094 39
= 1 397
imp 316 7096
imp 7095 7097
all 7098
imp 7099 39
imp 3765 7100
imp 7101 39
= 183 341
imp 7103 39
all 7104
imp 7105 39
= 72 128
imp 7107 39
all 7108
imp 7109 39
imp 7110 4520
all 7111
all 7112
= 256 949
imp 7114 39
all 7115
imp 7116 39
+ 954 46
= 17 7118
imp 7119 39
all 7120
imp 7121 39
imp 7122 39
imp 7117 7123
imp 7124 39
imp 7125 39
imp 7113 7126
imp 7127 39
imp 7128 39
imp 122 7129
imp 7130 39
imp 7131 39
all 7132
imp 7133 39
imp 7134 39
all 7135
imp 7136 39
imp 7137 6458
imp 7138 39
imp 7139 39
all 7140
imp 7141 39
= 7 397
imp 7143 39
all 7144
imp 7145 39
* 914 5
+ 17 7147
+ 105 2252
= 7148 7149
imp 7150 39
all 7151
imp 7152 39
imp 7153 39
all 7154
imp 7155 39
imp 7156 39
imp 6091 7157
imp 7158 39
imp 7159 39
all 7160
imp 7161 39
imp 7162 39
imp 7146 7163
imp 1832 7164
all 7165
= 1913 371
imp 7167 39
all 7168
imp 7169 39
= 1815 345
imp 7171 39
all 7172
imp 7173 39
imp 7174 39
+ 1986 1
= 7176 1232
imp 7177 39
all 7178
imp 7179 39
+ 345 1
= 7181 84
imp 7182 39
all 7183
imp 7184 39
= 183 304
imp 7186 39
all 7187
imp 7188 39
= 4113 2758
imp 7190 39
all 7191
imp 7192 39
= 8 3722
imp 7194 39
all 7195
imp 7196 39
imp 3882 1900
imp 1957 7198
imp 7197 7199
all 7200
= 3887 304
imp 7202 39
all 7203
imp 7204 39
* 341 345
* 7206 1
= 7207 304
imp 7208 39
all 7209
imp 7210 39
imp 7205 7211
s 624
* 7213 364
s 7214
= 827 7215
imp 7216 39
all 7217
imp 7218 39
* 1 7215
+ 7220 382
= 371 7221
imp 7222 39
all 7223
imp 7224 39
imp 7225 39
imp 7219 7226
imp 7227 39
+ 346 845
* 7229 7229
+ 7230 346
+ 123 7231
* 7232 7232
+ 7233 123
+ 304 7234
* 7235 7235
+ 7236 304
+ 83 7237
* 7238 7238
+ 7239 83
s 7240
+ 7241 1
* 3722 5
s 7243
= 7242 7244
imp 7245 39
all 7246
imp 7247 39
* 1 7244
+ 7249 7240
= 17 7250
imp 7251 39
all 7252
imp 7253 39
imp 7254 39
imp 7248 7255
imp 7256 39
imp 7257 39
imp 7228 7258
imp 7259 39
imp 7260 39
all 7261
imp 7262 39
imp 7263 39
all 7264
imp 7265 39
= 107 84
imp 7267 39
all 7268
imp 7269 39
= 310 3722
imp 7271 39
all 7272
imp 7273 39
= 1 84
imp 316 7275
imp 7274 7276
all 7277
imp 7278 39
imp 7270 7279
imp 7280 39
* 84 1
= 7282 371
imp 7283 39
all 7284
imp 7285 39
= 7282 304
imp 7287 39
all 7288
imp 7289 39
imp 7290 39
imp 7286 7291
imp 7292 39
imp 7293 39
imp 7281 7294
imp 7295 39
* 2061 341
= 7297 339
* 5255 6164
s 7299
= 827 7300
imp 7301 39
all 7302
imp 7303 39
v n32
* 1 7300
+ 7306 382
= 7305 7307
imp 7308 39
all 7309
imp 7310 39
imp 7311 39
imp 7304 7312
imp 7313 39
* 2234 5
s 7315
= 947 7316
imp 7317 39
all 7318
imp 7319 39
* 1 7316
+ 7321 945
= 17 7322
imp 7323 39
all 7324
imp 7325 39
imp 7326 39
imp 7320 7327
imp 7328 39
imp 7329 39
imp 7314 7330
imp 7331 39
imp 7332 39
all 7333
imp 7334 39
imp 7335 39
all 7336
imp 7337 39
imp 7314 984
imp 7339 39
imp 7340 39
all 7341
imp 7342 39
imp 7343 39
all 7344
imp 7345 39
+ 128 2096
* 7347 7347
+ 7348 128
+ 364 7349
* 7350 7350
+ 7351 364
+ 371 7352
* 7353 7353
+ 7354 371
+ 1130 7355
* 7356 7356
+ 7357 1130
= 7358 434
imp 7359 39
imp 7346 7360
imp 7361 39
imp 7362 39
imp 7338 7363
imp 7364 39
imp 7365 39
imp 7298 7366
imp 7367 39
imp 7368 39
all 7369
imp 7370 39
imp 7371 39
all 7372
imp 7373 39
imp 7374 39
all 7375
imp 7376 39
imp 7377 39
all 7378
imp 7379 39
imp 7380 39
all 7381
imp 7382 39
imp 7383 39
all 7384
imp 7385 39
imp 7386 39
all 7387
imp 7388 39
imp 7389 39
all 7390
imp 7391 39
imp 7392 39
all 7393
imp 7394 39
imp 7395 39
all 7396
imp 7397 39
imp 7398 39
all 7399
imp 7400 39
imp 7401 39
all 7402
imp 7403 39
imp 7404 39
all 7405
imp 7406 39
imp 7296 7407
imp 7296 39
* 624 364
s 7410
= 827 7411
imp 7412 39
all 7413
imp 7414 39
* 1 7411
+ 7416 382
= 371 7417
imp 7418 39
all 7419
imp 7420 39
imp 7421 39
imp 7415 7422
imp 7423 39
imp 7424 7258
imp 7425 39
imp 7426 39
all 7427
imp 7428 39
imp 7429 39
all 7430
imp 7431 39
+ 83 2185
* 7433 7433
+ 7434 83
+ 345 7435
* 7436 7436
+ 7437 345
+ 341 7438
* 7439 7439
+ 7440 341
+ 397 7441
* 7442 7442
+ 7443 397
= 7444 512
imp 7445 39
all 7446
imp 7447 39
imp 7448 39
all 7449
imp 7450 39
imp 7451 39
all 7452
imp 7453 39
imp 7454 39
all 7455
imp 7456 39
imp 7457 39
all 7458
imp 7459 39
imp 7460 39
all 7461
imp 7462 39
imp 7463 39
imp 7432 7464
imp 7465 39
imp 7409 7466
imp 7467 39
imp 7408 7468
imp 7469 39
+ 729 1
= 7471 5255
imp 7472 39
all 7473
imp 7474 39
+ 364 1
= 7476 128
imp 7477 39
all 7478
imp 7479 39
= 8 364
imp 7481 39
all 7482
imp 7483 39
imp 7484 6114
all 7485
* 371 1
= 7487 346
imp 7488 39
all 7489
imp 7490 39
* 371 364
* 7492 1
= 7493 346
imp 7494 39
all 7495
imp 7496 39
imp 7491 7497
* 2758 2243
s 7499
= 827 7500
imp 7501 39
all 7502
imp 7503 39
* 1 7500
+ 7505 382
= 1649 7506
imp 7507 39
all 7508
imp 7509 39
imp 7510 39
imp 7504 7511
imp 7512 39
imp 7513 875
imp 7514 39
imp 7515 39
all 7516
imp 7517 39
imp 7518 39
all 7519
imp 7520 39
+ 1766 1
= 7522 105
imp 7523 39
all 7524
imp 7525 39
imp 7526 2297
imp 1566 2332
imp 7528 39
imp 7529 39
imp 122 7530
imp 7531 39
imp 7532 39
all 7533
imp 7534 39
imp 7535 39
all 7536
imp 7537 39
imp 7538 2346
imp 7539 39
imp 7540 39
all 7541
imp 7542 39
= 107 1766
imp 7544 39
all 7545
imp 7546 39
* 1766 1
= 7548 5
imp 7549 39
all 7550
imp 7551 39
imp 7552 39
imp 2356 7553
imp 7547 7554
imp 7555 39
imp 7543 7556
imp 7557 39
imp 7558 39
imp 2300 7559
imp 7560 39
imp 7561 39
imp 7527 7562
imp 7563 39
imp 7564 39
all 7565
imp 7566 39
imp 7526 2377
imp 2384 1563
all 7569
all 7570
imp 7571 2403
imp 7572 39
imp 7573 39
imp 122 7574
imp 7575 39
imp 7576 39
all 7577
imp 7578 39
imp 7579 39
all 7580
imp 7581 39
imp 7582 2416
imp 7583 39
imp 7584 39
all 7585
imp 7586 39
imp 2422 7553
imp 7547 7588
imp 7589 39
imp 7587 7590
imp 7591 39
imp 7592 39
imp 2380 7593
imp 7594 39
imp 7595 39
imp 7568 7596
imp 7597 39
imp 7598 39
all 7599
imp 7600 39
imp 7601 37
imp 7567 7602
all 7603
all 7604
imp 7521 7605
imp 7498 7606
imp 6795 7607
imp 7486 7608
imp 6108 7609
imp 1933 7610
imp 7480 7611
imp 7475 7612
all 7613
all 7614
all 7615
all 7616
all 7617
all 7618
all 7619
= 305 83
imp 7621 39
= 83 0
imp 7623 2297
= 2344 345
imp 7625 39
imp 3937 7626
imp 7627 39
imp 7628 39
all 7629
imp 7630 39
imp 7623 39
imp 7632 3951
imp 3946 7633
imp 7634 39
imp 7631 7635
imp 7636 39
imp 7637 39
imp 7624 7638
imp 7639 39
imp 7640 39
imp 3926 7641
imp 7642 39
imp 7643 39
all 7644
imp 7645 39
imp 6927 2377
imp 3980 6930
imp 7648 39
imp 7649 39
all 7650
imp 7651 39
imp 6936 3951
imp 3946 7653
imp 7654 39
imp 7652 7655
imp 7656 39
imp 7657 39
imp 7647 7658
imp 7659 39
imp 7660 39
imp 3966 7661
imp 7662 39
imp 7663 39
all 7664
imp 7665 39
imp 7666 37
imp 7646 7667
all 7668
all 7669
imp 7622 7670
imp 7620 7671
imp 7470 7672
imp 7266 7673
imp 7212 7674
imp 1917 7675
imp 7201 7676
imp 7193 7677
imp 7189 7678
imp 7185 7679
imp 7180 7680
imp 7175 7681
imp 7170 7682
imp 1757 7683
imp 7166 7684
imp 7142 7685
imp 7106 7686
imp 7102 7687
imp 6061 7688
imp 7091 7689
imp 2578 7690
all 7691
= 128 81
imp 4924 6203
all 7694
all 7695
imp 7696 39
imp 7693 7697
imp 7698 39
imp 7699 39
all 7700
imp 7701 39
imp 7702 39
all 7703
imp 7704 39
* 105 128
s 7706
= 6776 7707
imp 7708 39
all 7709
imp 7710 39
* 1 7707
+ 7712 914
= 364 7713
imp 7714 39
all 7715
imp 7716 39
imp 7717 39
imp 7711 7718
imp 7719 39
= 256 1385
imp 7721 39
all 7722
imp 7723 39
* 255 1130
s 7725
= 72 7726
imp 7727 39
all 7728
imp 7729 39
* 1 7726
+ 7731 17
= 339 7732
imp 7733 39
all 7734
imp 7735 39
imp 7736 39
imp 7730 7737
imp 7738 39
* 277 1130
s 7740
= 7 7741
imp 7742 39
all 7743
imp 7744 39
* 1 7741
+ 7746 5
= 339 7747
imp 7748 39
all 7749
imp 7750 39
imp 7751 39
imp 7745 7752
imp 7753 39
s 2044
= 72 7755
imp 7756 39
all 7757
imp 7758 39
= 324 2044
imp 7760 39
all 7761
imp 7762 39
imp 7763 333
imp 7764 39
imp 7765 39
imp 323 7766
imp 7767 39
imp 7768 483
imp 7768 39
imp 7770 534
imp 7771 39
imp 7769 7772
imp 7773 39
imp 104 7774
imp 7759 7775
all 7776
all 7777
imp 7778 39
imp 297 7779
imp 7780 39
imp 7781 39
imp 296 7782
imp 7783 39
imp 7784 39
all 7785
imp 7786 39
imp 7787 39
all 7788
imp 7789 39
imp 7790 39
all 7791
imp 7792 39
imp 7793 39
all 7794
imp 7795 39
imp 7754 7796
imp 7739 7797
imp 7724 7798
all 7799
all 7800
all 7801
* 2758 128
s 7803
= 2224 7804
imp 7805 39
all 7806
imp 7807 39
* 1 7804
+ 7809 298
= 364 7810
imp 7811 39
all 7812
imp 7813 39
imp 7814 39
imp 7808 7815
imp 7816 39
imp 4924 584
all 7818
all 7819
imp 7820 39
imp 6993 7821
imp 7822 39
imp 7823 39
all 7824
imp 7825 39
imp 7826 39
all 7827
imp 7828 39
imp 7829 39
imp 7817 7830
imp 7831 39
imp 7832 39
imp 7802 7833
imp 7834 39
imp 7835 39
imp 7720 7836
imp 7837 39
imp 7838 39
imp 7705 7839
imp 7840 39
= 310 298
imp 7842 39
all 7843
imp 7844 39
= 1 343
imp 316 7846
imp 7845 7847
all 7848
imp 7849 39
imp 2483 7850
imp 7851 39
= 183 397
imp 7853 39
all 7854
imp 7855 39
= 72 364
imp 7857 39
all 7858
imp 7859 39
imp 7860 2316
all 7861
all 7862
* 915 5
s 7864
= 256 7865
imp 7866 39
all 7867
imp 7868 39
* 1 7865
+ 7870 46
= 17 7871
imp 7872 39
all 7873
imp 7874 39
imp 7875 39
imp 7869 7876
imp 7877 39
imp 7878 39
imp 7863 7879
imp 7880 39
imp 7881 39
imp 122 7882
imp 7883 39
imp 7884 39
all 7885
imp 7886 39
imp 7887 39
all 7888
imp 7889 39
imp 7890 7157
imp 7891 39
imp 7892 39
all 7893
imp 7894 39
= 7 343
imp 7896 39
all 7897
imp 7898 39
* 128 5
+ 17 7900
+ 105 2257
= 7901 7902
imp 7903 39
all 7904
imp 7905 39
imp 7906 39
all 7907
imp 7908 39
imp 7909 39
imp 6236 7910
imp 7911 39
imp 7912 39
all 7913
imp 7914 39
imp 7915 39
imp 7899 7916
imp 1832 7917
all 7918
= 3887 1130
imp 7920 39
all 7921
imp 7922 39
= 1874 341
imp 7924 39
all 7925
imp 7926 39
imp 7927 39
+ 6531 1
= 7929 2758
imp 7930 39
all 7931
imp 7932 39
+ 341 1
= 7934 3722
imp 7935 39
all 7936
imp 7937 39
= 4556 2040
imp 7939 39
all 7940
imp 7941 39
= 8 624
imp 7943 39
all 7944
imp 7945 39
imp 4319 6475
imp 1957 7947
imp 7946 7948
all 7949
= 1815 83
imp 7951 39
all 7952
imp 7953 39
* 397 341
* 7955 1
= 7956 83
imp 7957 39
all 7958
imp 7959 39
imp 7954 7960
s 398
* 7962 371
s 7963
= 827 7964
imp 7965 39
all 7966
imp 7967 39
* 1 7964
+ 7969 382
= 1130 7970
imp 7971 39
all 7972
imp 7973 39
imp 7974 39
imp 7968 7975
imp 7976 39
+ 304 848
* 7978 7978
+ 7979 304
+ 83 7980
* 7981 7981
+ 7982 83
+ 345 7983
* 7984 7984
+ 7985 345
s 7986
+ 7987 1
* 624 5
s 7989
= 7988 7990
imp 7991 39
all 7992
imp 7993 39
* 1 7990
+ 7995 7986
= 17 7996
imp 7997 39
all 7998
imp 7999 39
imp 8000 39
imp 7994 8001
imp 8002 39
imp 8003 39
imp 7977 8004
imp 8005 39
imp 8006 39
all 8007
imp 8008 39
imp 8009 39
all 8010
imp 8011 39
= 107 3722
imp 8013 39
all 8014
imp 8015 39
= 310 624
imp 8017 39
all 8018
imp 8019 39
= 1 3722
imp 316 8021
imp 8020 8022
all 8023
imp 8024 39
imp 8016 8025
imp 8026 39
* 3722 1
= 8028 1130
imp 8029 39
all 8030
imp 8031 39
= 8028 83
imp 8033 39
all 8034
imp 8035 39
imp 8036 39
imp 8032 8037
imp 8038 39
imp 8039 39
imp 8027 8040
imp 8041 39
* 2043 341
= 8043 1385
* 1650 7305
s 8045
= 827 8046
imp 8047 39
all 8048
imp 8049 39
v n33
* 1 8046
+ 8052 382
= 8051 8053
imp 8054 39
all 8055
imp 8056 39
imp 8057 39
imp 8050 8058
imp 8059 39
* 5255 5
s 8061
= 947 8062
imp 8063 39
all 8064
imp 8065 39
* 1 8062
+ 8067 945
= 17 8068
imp 8069 39
all 8070
imp 8071 39
imp 8072 39
imp 8066 8073
imp 8074 39
imp 8075 39
imp 8060 8076
imp 8077 39
imp 8078 39
all 8079
imp 8080 39
imp 8081 39
all 8082
imp 8083 39
imp 8060 984
imp 8085 39
imp 8086 39
all 8087
imp 8088 39
imp 8089 39
all 8090
imp 8091 39
+ 371 2099
* 8093 8093
+ 8094 371
+ 1130 8095
* 8096 8096
+ 8097 1130
+ 339 8098
* 8099 8099
+ 8100 339
= 8101 434
imp 8102 39
imp 8092 8103
imp 8104 39
imp 8105 39
imp 8084 8106
imp 8107 39
imp 8108 39
imp 8044 8109
imp 8110 39
imp 8111 39
all 8112
imp 8113 39
imp 8114 39
all 8115
imp 8116 39
imp 8117 39
all 8118
imp 8119 39
imp 8120 39
all 8121
imp 8122 39
imp 8123 39
all 8124
imp 8125 39
imp 8126 39
all 8127
imp 8128 39
imp 8129 39
all 8130
imp 8131 39
imp 8132 39
all 8133
imp 8134 39
imp 8135 39
all 8136
imp 8137 39
imp 8138 39
all 8139
imp 8140 39
imp 8141 39
all 8142
imp 8143 39
imp 8144 39
all 8145
imp 8146 39
imp 8147 39
all 8148
imp 8149 39
imp 8042 8150
imp 8042 39
* 398 371
s 8153
= 827 8154
imp 8155 39
all 8156
imp 8157 39
* 1 8154
+ 8159 382
= 1130 8160
imp 8161 39
all 8162
imp 8163 39
imp 8164 39
imp 8158 8165
imp 8166 39
imp 8167 8004
imp 8168 39
imp 8169 39
all 8170
imp 8171 39
imp 8172 39
all 8173
imp 8174 39
+ 341 2188
* 8176 8176
+ 8177 341
+ 397 8178
* 8179 8179
+ 8180 397
+ 343 8181
* 8182 8182
+ 8183 343
= 8184 512
imp 8185 39
all 8186
imp 8187 39
imp 8188 39
all 8189
imp 8190 39
imp 8191 39
all 8192
imp 8193 39
imp 8194 39
all 8195
imp 8196 39
imp 8197 39
all 8198
imp 8199 39
imp 8200 39
all 8201
imp 8202 39
imp 8203 39
imp 8175 8204
imp 8205 39
imp 8152 8206
imp 8207 39
imp 8151 8208
imp 8209 39
+ 1232 1
= 8211 1650
imp 8212 39
all 8213
imp 8214 39
+ 371 1
= 8216 364
imp 8217 39
all 8218
imp 8219 39
= 1934 5735
imp 8221 39
all 8222
imp 8223 39
= 8 371
imp 8225 39
all 8226
imp 8227 39
= 310 1547
imp 8229 39
all 8230
imp 8231 39
imp 8232 1965
imp 1957 8233
imp 8228 8234
all 8235
* 1130 1
= 8237 346
imp 8238 39
all 8239
imp 8240 39
* 1130 371
* 8242 1
= 8243 346
imp 8244 39
all 8245
imp 8246 39
imp 8241 8247
* 2040 1649
s 8249
= 827 8250
imp 8251 39
all 8252
imp 8253 39
* 1 8250
+ 8255 382
= 5154 8256
imp 8257 39
all 8258
imp 8259 39
imp 8260 39
imp 8254 8261
imp 8262 39
imp 8263 875
imp 8264 39
imp 8265 39
all 8266
imp 8267 39
imp 8268 39
all 8269
imp 8270 39
+ 1841 1
= 8272 105
imp 8273 39
all 8274
imp 8275 39
imp 8276 2297
imp 5698 2332
imp 8278 39
imp 8279 39
imp 122 8280
imp 8281 39
imp 8282 39
all 8283
imp 8284 39
imp 8285 39
all 8286
imp 8287 39
imp 8288 2346
imp 8289 39
imp 8290 39
all 8291
imp 8292 39
= 107 1841
imp 8294 39
all 8295
imp 8296 39
* 1841 1
= 8298 5
imp 8299 39
all 8300
imp 8301 39
imp 8302 39
imp 2356 8303
imp 8297 8304
imp 8305 39
imp 8293 8306
imp 8307 39
imp 8308 39
imp 2300 8309
imp 8310 39
imp 8311 39
imp 8277 8312
imp 8313 39
imp 8314 39
all 8315
imp 8316 39
imp 8276 2377
imp 2384 5695
all 8319
all 8320
imp 8321 2403
imp 8322 39
imp 8323 39
imp 122 8324
imp 8325 39
imp 8326 39
all 8327
imp 8328 39
imp 8329 39
all 8330
imp 8331 39
imp 8332 2416
imp 8333 39
imp 8334 39
all 8335
imp 8336 39
imp 2422 8303
imp 8297 8338
imp 8339 39
imp 8337 8340
imp 8341 39
imp 8342 39
imp 2380 8343
imp 8344 39
imp 8345 39
imp 8318 8346
imp 8347 39
imp 8348 39
all 8349
imp 8350 39
imp 8351 37
imp 8317 8352
all 8353
all 8354
imp 8271 8355
imp 8248 8356
imp 7491 8357
imp 8236 8358
imp 8224 8359
imp 1933 8360
imp 8220 8361
imp 8215 8362
all 8363
all 8364
all 8365
all 8366
all 8367
all 8368
all 8369
= 84 345
imp 8371 39
= 345 0
imp 8373 2297
= 2344 341
imp 8375 39
imp 4363 8376
imp 8377 39
imp 8378 39
all 8379
imp 8380 39
imp 8373 39
imp 8382 4377
imp 4372 8383
imp 8384 39
imp 8381 8385
imp 8386 39
imp 8387 39
imp 8374 8388
imp 8389 39
imp 8390 39
imp 4352 8391
imp 8392 39
imp 8393 39
all 8394
imp 8395 39
imp 7623 2377
imp 4406 7626
imp 8398 39
imp 8399 39
all 8400
imp 8401 39
imp 7632 4377
imp 4372 8403
imp 8404 39
imp 8402 8405
imp 8406 39
imp 8407 39
imp 8397 8408
imp 8409 39
imp 8410 39
imp 4392 8411
imp 8412 39
imp 8413 39
all 8414
imp 8415 39
imp 8416 37
imp 8396 8417
all 8418
all 8419
imp 8372 8420
imp 8370 8421
imp 8210 8422
imp 8012 8423
imp 7961 8424
imp 6490 8425
imp 7950 8426
imp 7942 8427
imp 1761 8428
imp 7938 8429
imp 7933 8430
imp 7928 8431
imp 7923 8432
imp 6400 8433
imp 7919 8434
imp 7895 8435
imp 7856 8436
imp 7852 8437
imp 2355 8438
imp 7841 8439
imp 2578 8440
all 8441
all 8442
= 364 81
* 5 7305
s 8445
+ 8446 1
= 8447 134
imp 8448 39
all 8449
imp 8450 39
+ 139 8445
= 95 8452
imp 8453 39
all 8454
imp 8455 39
imp 8456 39
imp 8451 8457
imp 8458 39
imp 104 8459
imp 127 8460
all 8461
all 8462
imp 8463 171
imp 8464 39
imp 8465 39
imp 122 8466
imp 8467 39
imp 8468 39
all 8469
imp 8470 39
imp 8471 39
all 8472
imp 8473 39
imp 8474 218
imp 8475 39
imp 8476 39
all 8477
imp 8478 39
imp 8479 39
all 8480
imp 8481 39
imp 104 8482
imp 5259 8483
all 8484
all 8485
imp 8486 39
imp 8444 8487
imp 8488 39
imp 8489 39
all 8490
imp 8491 39
imp 8492 39
all 8493
imp 8494 39
* 105 364
s 8496
= 7471 8497
imp 8498 39
all 8499
imp 8500 39
* 1 8497
+ 8502 128
= 371 8503
imp 8504 39
all 8505
imp 8506 39
imp 8507 39
imp 8501 8508
imp 8509 39
= 256 1766
imp 8511 39
all 8512
imp 8513 39
* 255 339
s 8515
= 72 8516
imp 8517 39
all 8518
imp 8519 39
* 1 8516
+ 8521 17
= 1385 8522
imp 8523 39
all 8524
imp 8525 39
imp 8526 39
imp 8520 8527
imp 8528 39
* 277 339
s 8530
= 7 8531
imp 8532 39
all 8533
imp 8534 39
* 1 8531
+ 8536 5
= 1385 8537
imp 8538 39
all 8539
imp 8540 39
imp 8541 39
imp 8535 8542
imp 8543 39
s 2051
= 72 8545
imp 8546 39
all 8547
imp 8548 39
= 324 2051
imp 8550 39
all 8551
imp 8552 39
imp 8553 333
imp 8554 39
imp 8555 39
imp 323 8556
imp 8557 39
imp 8558 483
imp 8558 39
imp 8560 534
imp 8561 39
imp 8559 8562
imp 8563 39
imp 104 8564
imp 8549 8565
all 8566
all 8567
imp 8568 39
imp 297 8569
imp 8570 39
imp 8571 39
imp 296 8572
imp 8573 39
imp 8574 39
all 8575
imp 8576 39
imp 8577 39
all 8578
imp 8579 39
imp 8580 39
all 8581
imp 8582 39
imp 8583 39
all 8584
imp 8585 39
imp 8544 8586
imp 8529 8587
imp 8514 8588
all 8589
all 8590
all 8591
* 2040 364
s 8593
= 6776 8594
imp 8595 39
all 8596
imp 8597 39
* 1 8594
+ 8599 914
= 371 8600
imp 8601 39
all 8602
imp 8603 39
imp 8604 39
imp 8598 8605
imp 8606 39
imp 5259 584
all 8608
all 8609
imp 8610 39
imp 7693 8611
imp 8612 39
imp 8613 39
all 8614
imp 8615 39
imp 8616 39
all 8617
imp 8618 39
imp 8619 39
imp 8607 8620
imp 8621 39
imp 8622 39
imp 8592 8623
imp 8624 39
imp 8625 39
imp 8510 8626
imp 8627 39
imp 8628 39
imp 8495 8629
imp 8630 39
= 310 914
imp 8632 39
all 8633
imp 8634 39
= 1 298
imp 316 8636
imp 8635 8637
all 8638
imp 8639 39
imp 3455 8640
imp 8641 39
= 183 343
imp 8643 39
all 8644
imp 8645 39
= 72 371
imp 8647 39
all 8648
imp 8649 39
imp 8650 5170
all 8651
all 8652
= 256 1396
imp 8654 39
all 8655
imp 8656 39
+ 1401 46
= 17 8658
imp 8659 39
all 8660
imp 8661 39
imp 8662 39
imp 8657 8663
imp 8664 39
imp 8665 39
imp 8653 8666
imp 8667 39
imp 8668 39
imp 122 8669
imp 8670 39
imp 8671 39
all 8672
imp 8673 39
imp 8674 39
all 8675
imp 8676 39
imp 8677 7910
imp 8678 39
imp 8679 39
all 8680
imp 8681 39
= 7 298
imp 8683 39
all 8684
imp 8685 39
imp 1840 1563
all 8687
all 8688
imp 8689 1066
imp 8690 39
imp 8691 39
imp 122 8692
imp 8693 39
imp 8694 39
all 8695
imp 8696 39
imp 8697 39
all 8698
imp 8699 39
* 364 5
+ 17 8701
+ 105 6791
= 8702 8703
imp 8704 39
all 8705
imp 8706 39
imp 8707 39
all 8708
imp 8709 39
imp 8710 39
imp 8700 8711
imp 8712 39
imp 8713 39
all 8714
imp 8715 39
imp 8716 39
imp 8686 8717
imp 1832 8718
all 8719
= 1815 339
imp 8721 39
all 8722
imp 8723 39
= 3456 397
imp 8725 39
all 8726
imp 8727 39
imp 8728 39
+ 7213 1
= 8730 2040
imp 8731 39
all 8732
imp 8733 39
+ 397 1
= 8735 624
imp 8736 39
all 8737
imp 8738 39
= 4871 340
imp 8740 39
all 8741
imp 8742 39
= 8 398
imp 8744 39
all 8745
imp 8746 39
imp 4735 1750
imp 1957 8748
imp 8747 8749
all 8750
= 1874 345
imp 8752 39
all 8753
imp 8754 39
* 343 397
* 8756 1
= 8757 345
imp 8758 39
all 8759
imp 8760 39
imp 8755 8761
s 2655
* 8763 1130
s 8764
= 827 8765
imp 8766 39
all 8767
imp 8768 39
* 1 8765
+ 8770 382
= 339 8771
imp 8772 39
all 8773
imp 8774 39
imp 8775 39
imp 8769 8776
imp 8777 39
+ 345 851
* 8779 8779
+ 8780 345
+ 341 8781
* 8782 8782
+ 8783 341
s 8784
+ 8785 1
= 8786 1787
imp 8787 39
all 8788
imp 8789 39
+ 1792 8784
= 17 8791
imp 8792 39
all 8793
imp 8794 39
imp 8795 39
imp 8790 8796
imp 8797 39
imp 8798 39
imp 8778 8799
imp 8800 39
imp 8801 39
all 8802
imp 8803 39
imp 8804 39
all 8805
imp 8806 39
= 107 624
imp 8808 39
all 8809
imp 8810 39
= 310 398
imp 8812 39
all 8813
imp 8814 39
= 1 624
imp 316 8816
imp 8815 8817
all 8818
imp 8819 39
imp 8811 8820
imp 8821 39
* 624 1
= 8823 339
imp 8824 39
all 8825
imp 8826 39
= 8823 345
imp 8828 39
all 8829
imp 8830 39
imp 8831 39
imp 8827 8832
imp 8833 39
imp 8834 39
imp 8822 8835
imp 8836 39
* 2234 341
= 8838 1766
* 5735 8051
s 8840
= 827 8841
imp 8842 39
all 8843
imp 8844 39
v n34
* 1 8841
+ 8847 382
= 8846 8848
imp 8849 39
all 8850
imp 8851 39
imp 8852 39
imp 8845 8853
imp 8854 39
* 1650 5
s 8856
= 947 8857
imp 8858 39
all 8859
imp 8860 39
* 1 8857
+ 8862 945
= 17 8863
imp 8864 39
all 8865
imp 8866 39
imp 8867 39
imp 8861 8868
imp 8869 39
imp 8870 39
imp 8855 8871
imp 8872 39
imp 8873 39
all 8874
imp 8875 39
imp 8876 39
all 8877
imp 8878 39
imp 8855 984
imp 8880 39
imp 8881 39
all 8882
imp 8883 39
imp 8884 39
all 8885
imp 8886 39
+ 339 2102
* 8888 8888
+ 8889 339
+ 1385 8890
* 8891 8891
+ 8892 1385
= 8893 434
imp 8894 39
imp 8887 8895
imp 8896 39
imp 8897 39
imp 8879 8898
imp 8899 39
imp 8900 39
imp 8839 8901
imp 8902 39
imp 8903 39
all 8904
imp 8905 39
imp 8906 39
all 8907
imp 8908 39
imp 8909 39
all 8910
imp 8911 39
imp 8912 39
all 8913
imp 8914 39
imp 8915 39
all 8916
imp 8917 39
imp 8918 39
all 8919
imp 8920 39
imp 8921 39
all 8922
imp 8923 39
imp 8924 39
all 8925
imp 8926 39
imp 8927 39
all 8928
imp 8929 39
imp 8930 39
all 8931
imp 8932 39
imp 8933 39
all 8934
imp 8935 39
imp 8936 39
all 8937
imp 8938 39
imp 8939 39
all 8940
imp 8941 39
imp 8837 8942
imp 8837 39
* 2655 1130
s 8945
= 827 8946
imp 8947 39
all 8948
imp 8949 39
* 1 8946
+ 8951 382
= 339 8952
imp 8953 39
all 8954
imp 8955 39
imp 8956 39
imp 8950 8957
imp 8958 39
imp 8959 8799
imp 8960 39
imp 8961 39
all 8962
imp 8963 39
imp 8964 39
all 8965
imp 8966 39
+ 343 2191
* 8968 8968
+ 8969 343
+ 298 8970
* 8971 8971
+ 8972 298
= 8973 512
imp 8974 39
all 8975
imp 8976 39
imp 8977 39
all 8978
imp 8979 39
imp 8980 39
all 8981
imp 8982 39
imp 8983 39
all 8984
imp 8985 39
imp 8986 39
all 8987
imp 8988 39
imp 8989 39
all 8990
imp 8991 39
imp 8992 39
imp 8967 8993
imp 8994 39
imp 8944 8995
imp 8996 39
imp 8943 8997
imp 8998 39
+ 2758 1
= 9000 5735
imp 9001 39
all 9002
imp 9003 39
+ 1130 1
= 9005 371
imp 9006 39
all 9007
imp 9008 39
= 1934 5986
imp 9010 39
all 9011
imp 9012 39
= 8 1130
imp 9014 39
all 9015
imp 9016 39
= 310 2044
imp 9018 39
all 9019
imp 9020 39
imp 9021 1965
imp 1957 9022
imp 9017 9023
all 9024
= 2357 346
imp 9026 39
all 9027
imp 9028 39
* 339 1130
* 9030 1
= 9031 346
imp 9032 39
all 9033
imp 9034 39
imp 9029 9035
* 340 5154
s 9037
= 827 9038
imp 9039 39
all 9040
imp 9041 39
* 1 9038
+ 9043 382
= 1547 9044
imp 9045 39
all 9046
imp 9047 39
imp 9048 39
imp 9042 9049
imp 9050 39
imp 9051 875
imp 9052 39
imp 9053 39
all 9054
imp 9055 39
imp 9056 39
all 9057
imp 9058 39
+ 2243 1
= 9060 105
imp 9061 39
all 9062
imp 9063 39
imp 9064 2297
imp 5953 2332
imp 9066 39
imp 9067 39
imp 122 9068
imp 9069 39
imp 9070 39
all 9071
imp 9072 39
imp 9073 39
all 9074
imp 9075 39
imp 9076 2346
imp 9077 39
imp 9078 39
all 9079
imp 9080 39
= 107 2243
imp 9082 39
all 9083
imp 9084 39
* 2243 1
= 9086 5
imp 9087 39
all 9088
imp 9089 39
imp 9090 39
imp 2356 9091
imp 9085 9092
imp 9093 39
imp 9081 9094
imp 9095 39
imp 9096 39
imp 2300 9097
imp 9098 39
imp 9099 39
imp 9065 9100
imp 9101 39
imp 9102 39
all 9103
imp 9104 39
imp 9064 2377
imp 2384 5950
all 9107
all 9108
imp 9109 2403
imp 9110 39
imp 9111 39
imp 122 9112
imp 9113 39
imp 9114 39
all 9115
imp 9116 39
imp 9117 39
all 9118
imp 9119 39
imp 9120 2416
imp 9121 39
imp 9122 39
all 9123
imp 9124 39
imp 2422 9091
imp 9085 9126
imp 9127 39
imp 9125 9128
imp 9129 39
imp 9130 39
imp 2380 9131
imp 9132 39
imp 9133 39
imp 9106 9134
imp 9135 39
imp 9136 39
all 9137
imp 9138 39
imp 9139 37
imp 9105 9140
all 9141
all 9142
imp 9059 9143
imp 9036 9144
imp 8241 9145
imp 9025 9146
imp 9013 9147
imp 1933 9148
imp 9009 9149
imp 9004 9150
all 9151
all 9152
all 9153
all 9154
all 9155
all 9156
all 9157
= 3722 341
imp 9159 39
= 7476 105
imp 9161 39
all 9162
imp 9163 39
imp 9164 2297
= 341 0
imp 9166 2297
= 2344 397
imp 9168 39
imp 5570 9169
imp 9170 39
imp 9171 39
all 9172
imp 9173 39
imp 9166 39
= 6791 5
imp 9176 39
all 9177
imp 9178 39
imp 9179 39
imp 9175 9180
imp 1742 9181
imp 9182 39
imp 9174 9183
imp 9184 39
imp 9185 39
imp 9167 9186
imp 9187 39
imp 9188 39
imp 9165 9189
imp 9190 39
imp 9191 39
all 9192
imp 9193 39
imp 9164 2377
imp 8373 2377
imp 2384 1782
all 9197
all 9198
imp 9199 2403
imp 9200 39
imp 9201 39
imp 122 9202
imp 9203 39
imp 9204 39
all 9205
imp 9206 39
imp 9207 39
all 9208
imp 9209 39
imp 9210 8376
imp 9211 39
imp 9212 39
all 9213
imp 9214 39
imp 8382 9180
imp 1742 9216
imp 9217 39
imp 9215 9218
imp 9219 39
imp 9220 39
imp 9196 9221
imp 9222 39
imp 9223 39
imp 9195 9224
imp 9225 39
imp 9226 39
all 9227
imp 9228 39
imp 9229 37
imp 9194 9230
all 9231
all 9232
imp 9160 9233
imp 9158 9234
imp 8999 9235
imp 8807 9236
imp 8762 9237
imp 7174 9238
imp 8751 9239
imp 8743 9240
imp 6404 9241
imp 8739 9242
imp 8734 9243
imp 8729 9244
imp 8724 9245
imp 7102 9246
imp 8720 9247
imp 8682 9248
imp 8646 9249
imp 8642 9250
imp 6851 9251
imp 8631 9252
imp 2578 9253
all 9254
all 9255
all 9256
= 371 81
* 5 8051
s 9259
+ 9260 1
= 9261 134
imp 9262 39
all 9263
imp 9264 39
+ 139 9259
= 95 9266
imp 9267 39
all 9268
imp 9269 39
imp 9270 39
imp 9265 9271
imp 9272 39
imp 104 9273
imp 127 9274
all 9275
all 9276
imp 9277 171
imp 9278 39
imp 9279 39
imp 122 9280
imp 9281 39
imp 9282 39
all 9283
imp 9284 39
imp 9285 39
all 9286
imp 9287 39
imp 9288 218
imp 9289 39
imp 9290 39
all 9291
imp 9292 39
imp 9293 39
all 9294
imp 9295 39
imp 104 9296
imp 1654 9297
all 9298
all 9299
imp 9300 39
imp 9258 9301
imp 9302 39
imp 9303 39
all 9304
imp 9305 39
imp 9306 39
all 9307
imp 9308 39
* 105 371
s 9310
= 8211 9311
imp 9312 39
all 9313
imp 9314 39
* 1 9311
+ 9316 364
= 1130 9317
imp 9318 39
all 9319
imp 9320 39
imp 9321 39
imp 9315 9322
imp 9323 39
= 256 1841
imp 9325 39
all 9326
imp 9327 39
* 255 1385
s 9329
= 72 9330
imp 9331 39
all 9332
imp 9333 39
* 1 9330
+ 9335 17
= 1766 9336
imp 9337 39
all 9338
imp 9339 39
imp 9340 39
imp 9334 9341
imp 9342 39
* 277 1385
s 9344
= 7 9345
imp 9346 39
all 9347
imp 9348 39
* 1 9345
+ 9350 5
= 1766 9351
imp 9352 39
all 9353
imp 9354 39
imp 9355 39
imp 9349 9356
imp 9357 39
s 6164
= 72 9359
imp 9360 39
all 9361
imp 9362 39
= 324 6164
imp 9364 39
all 9365
imp 9366 39
imp 9367 333
imp 9368 39
imp 9369 39
imp 323 9370
imp 9371 39
imp 9372 483
imp 9372 39
imp 9374 534
imp 9375 39
imp 9373 9376
imp 9377 39
imp 104 9378
imp 9363 9379
all 9380
all 9381
imp 9382 39
imp 297 9383
imp 9384 39
imp 9385 39
imp 296 9386
imp 9387 39
imp 9388 39
all 9389
imp 9390 39
imp 9391 39
all 9392
imp 9393 39
imp 9394 39
all 9395
imp 9396 39
imp 9397 39
all 9398
imp 9399 39
imp 9358 9400
imp 9343 9401
imp 9328 9402
all 9403
all 9404
all 9405
* 340 371
s 9407
= 7471 9408
imp 9409 39
all 9410
imp 9411 39
* 1 9408
+ 9413 128
= 1130 9414
imp 9415 39
all 9416
imp 9417 39
imp 9418 39
imp 9412 9419
imp 9420 39
imp 1654 584
all 9422
all 9423
imp 9424 39
imp 8444 9425
imp 9426 39
imp 9427 39
all 9428
imp 9429 39
imp 9430 39
all 9431
imp 9432 39
imp 9433 39
imp 9421 9434
imp 9435 39
imp 9436 39
imp 9406 9437
imp 9438 39
imp 9439 39
imp 9324 9440
imp 9441 39
imp 9442 39
imp 9309 9443
imp 9444 39
= 310 128
imp 9446 39
all 9447
imp 9448 39
= 1 914
imp 316 9450
imp 9449 9451
all 9452
imp 9453 39
imp 3946 9454
imp 9455 39
= 183 298
imp 9457 39
all 9458
imp 9459 39
= 72 1130
imp 9461 39
all 9462
imp 9463 39
imp 9464 1563
all 9465
all 9466
* 1232 5
s 9468
= 256 9469
imp 9470 39
all 9471
imp 9472 39
* 1 9469
+ 9474 46
= 17 9475
imp 9476 39
all 9477
imp 9478 39
imp 9479 39
imp 9473 9480
imp 9481 39
imp 9482 39
imp 9467 9483
imp 9484 39
imp 9485 39
imp 122 9486
imp 9487 39
imp 9488 39
all 9489
imp 9490 39
imp 9491 39
all 9492
imp 9493 39
imp 9494 8711
imp 9495 39
imp 9496 39
all 9497
imp 9498 39
= 7 914
imp 9500 39
all 9501
imp 9502 39
imp 1840 5695
all 9504
all 9505
imp 9506 1066
imp 9507 39
imp 9508 39
imp 122 9509
imp 9510 39
imp 9511 39
all 9512
imp 9513 39
imp 9514 39
all 9515
imp 9516 39
* 371 5
+ 17 9518
+ 105 7487
= 9519 9520
imp 9521 39
all 9522
imp 9523 39
imp 9524 39
all 9525
imp 9526 39
imp 9527 39
imp 9517 9528
imp 9529 39
imp 9530 39
all 9531
imp 9532 39
imp 9533 39
imp 9503 9534
imp 1832 9535
all 9536
= 1874 1385
imp 9538 39
all 9539
imp 9540 39
= 2252 343
imp 9542 39
all 9543
imp 9544 39
imp 9545 39
+ 7962 1
= 9547 340
imp 9548 39
all 9549
imp 9550 39
= 2458 398
imp 9552 39
all 9553
imp 9554 39
= 1698 2061
imp 9556 39
all 9557
imp 9558 39
= 8 2655
imp 9560 39
all 9561
imp 9562 39
imp 5050 6393
imp 1957 9564
imp 9563 9565
all 9566
= 3456 341
imp 9568 39
all 9569
imp 9570 39
* 298 343
* 9572 1
= 9573 341
imp 9574 39
all 9575
imp 9576 39
imp 9571 9577
s 299
* 9579 339
s 9580
= 827 9581
imp 9582 39
all 9583
imp 9584 39
* 1 9581
+ 9586 382
= 1385 9587
imp 9588 39
all 9589
imp 9590 39
imp 9591 39
imp 9585 9592
imp 9593 39
+ 397 854
* 9595 9595
+ 9596 397
s 9597
+ 9598 1
= 9599 6413
imp 9600 39
all 9601
imp 9602 39
+ 6418 9597
= 17 9604
imp 9605 39
all 9606
imp 9607 39
imp 9608 39
imp 9603 9609
imp 9610 39
imp 9611 39
imp 9594 9612
imp 9613 39
imp 9614 39
all 9615
imp 9616 39
imp 9617 39
all 9618
imp 9619 39
= 107 398
imp 9621 39
all 9622
imp 9623 39
= 310 2655
imp 9625 39
all 9626
imp 9627 39
= 1 398
imp 316 9629
imp 9628 9630
all 9631
imp 9632 39
imp 9624 9633
imp 9634 39
* 398 1
= 9636 1385
imp 9637 39
all 9638
imp 9639 39
= 9636 341
imp 9641 39
all 9642
imp 9643 39
imp 9644 39
imp 9640 9645
imp 9646 39
imp 9647 39
imp 9635 9648
imp 9649 39
* 5255 341
= 9651 1841
* 5986 8846
s 9653
= 827 9654
imp 9655 39
all 9656
imp 9657 39
v n35
* 1 9654
+ 9660 382
= 9659 9661
imp 9662 39
all 9663
imp 9664 39
imp 9665 39
imp 9658 9666
imp 9667 39
* 5735 5
s 9669
= 947 9670
imp 9671 39
all 9672
imp 9673 39
* 1 9670
+ 9675 945
= 17 9676
imp 9677 39
all 9678
imp 9679 39
imp 9680 39
imp 9674 9681
imp 9682 39
imp 9683 39
imp 9668 9684
imp 9685 39
imp 9686 39
all 9687
imp 9688 39
imp 9689 39
all 9690
imp 9691 39
imp 9668 984
imp 9693 39
imp 9694 39
all 9695
imp 9696 39
imp 9697 39
all 9698
imp 9699 39
+ 1766 2105
* 9701 9701
+ 9702 1766
= 9703 434
imp 9704 39
imp 9700 9705
imp 9706 39
imp 9707 39
imp 9692 9708
imp 9709 39
imp 9710 39
imp 9652 9711
imp 9712 39
imp 9713 39
all 9714
imp 9715 39
imp 9716 39
all 9717
imp 9718 39
imp 9719 39
all 9720
imp 9721 39
imp 9722 39
all 9723
imp 9724 39
imp 9725 39
all 9726
imp 9727 39
imp 9728 39
all 9729
imp 9730 39
imp 9731 39
all 9732
imp 9733 39
imp 9734 39
all 9735
imp 9736 39
imp 9737 39
all 9738
imp 9739 39
imp 9740 39
all 9741
imp 9742 39
imp 9743 39
all 9744
imp 9745 39
imp 9746 39
all 9747
imp 9748 39
imp 9749 39
all 9750
imp 9751 39
imp 9650 9752
imp 9650 39
* 299 339
s 9755
= 827 9756
imp 9757 39
all 9758
imp 9759 39
* 1 9756
+ 9761 382
= 1385 9762
imp 9763 39
all 9764
imp 9765 39
imp 9766 39
imp 9760 9767
imp 9768 39
imp 9769 9612
imp 9770 39
imp 9771 39
all 9772
imp 9773 39
imp 9774 39
all 9775
imp 9776 39
+ 914 2194
* 9778 9778
+ 9779 914
= 9780 512
imp 9781 39
all 9782
imp 9783 39
imp 9784 39
all 9785
imp 9786 39
imp 9787 39
all 9788
imp 9789 39
imp 9790 39
all 9791
imp 9792 39
imp 9793 39
all 9794
imp 9795 39
imp 9796 39
all 9797
imp 9798 39
imp 9799 39
imp 9777 9800
imp 9801 39
imp 9754 9802
imp 9803 39
imp 9753 9804
imp 9805 39
+ 2040 1
= 9807 5986
imp 9808 39
all 9809
imp 9810 39
= 2292 1130
imp 9812 39
all 9813
imp 9814 39
= 1934 7755
imp 9816 39
all 9817
imp 9818 39
= 8 339
imp 9820 39
all 9821
imp 9822 39
= 310 2051
imp 9824 39
all 9825
imp 9826 39
imp 9827 1965
imp 1957 9828
imp 9823 9829
all 9830
= 6852 346
imp 9832 39
all 9833
imp 9834 39
* 1385 339
* 9836 1
= 9837 346
imp 9838 39
all 9839
imp 9840 39
imp 9835 9841
* 2061 1547
s 9843
= 827 9844
imp 9845 39
all 9846
imp 9847 39
* 1 9844
+ 9849 382
= 2044 9850
imp 9851 39
all 9852
imp 9853 39
imp 9854 39
imp 9848 9855
imp 9856 39
imp 9857 875
imp 9858 39
imp 9859 39
all 9860
imp 9861 39
imp 9862 39
all 9863
imp 9864 39
+ 1649 1
= 9866 105
imp 9867 39
all 9868
imp 9869 39
imp 9870 2297
imp 6183 2332
imp 9872 39
imp 9873 39
imp 122 9874
imp 9875 39
imp 9876 39
all 9877
imp 9878 39
imp 9879 39
all 9880
imp 9881 39
imp 9882 2346
imp 9883 39
imp 9884 39
all 9885
imp 9886 39
= 107 1649
imp 9888 39
all 9889
imp 9890 39
* 1649 1
= 9892 5
imp 9893 39
all 9894
imp 9895 39
imp 9896 39
imp 2356 9897
imp 9891 9898
imp 9899 39
imp 9887 9900
imp 9901 39
imp 9902 39
imp 2300 9903
imp 9904 39
imp 9905 39
imp 9871 9906
imp 9907 39
imp 9908 39
all 9909
imp 9910 39
imp 9870 2377
imp 2384 6180
all 9913
all 9914
imp 9915 2403
imp 9916 39
imp 9917 39
imp 122 9918
imp 9919 39
imp 9920 39
all 9921
imp 9922 39
imp 9923 39
all 9924
imp 9925 39
imp 9926 2416
imp 9927 39
imp 9928 39
all 9929
imp 9930 39
imp 2422 9897
imp 9891 9932
imp 9933 39
imp 9931 9934
imp 9935 39
imp 9936 39
imp 2380 9937
imp 9938 39
imp 9939 39
imp 9912 9940
imp 9941 39
imp 9942 39
all 9943
imp 9944 39
imp 9945 37
imp 9911 9946
all 9947
all 9948
imp 9865 9949
imp 9842 9950
imp 9029 9951
imp 9831 9952
imp 9819 9953
imp 1933 9954
imp 9815 9955
imp 9811 9956
all 9957
all 9958
all 9959
all 9960
all 9961
all 9962
all 9963
= 624 397
imp 9965 39
= 8216 105
imp 9967 39
all 9968
imp 9969 39
imp 9970 2297
= 397 0
imp 9972 2297
= 2344 343
imp 9974 39
imp 5836 9975
imp 9976 39
imp 9977 39
all 9978
imp 9979 39
imp 9972 39
= 7487 5
imp 9982 39
all 9983
imp 9984 39
imp 9985 39
imp 9981 9986
imp 5825 9987
imp 9988 39
imp 9980 9989
imp 9990 39
imp 9991 39
imp 9973 9992
imp 9993 39
imp 9994 39
imp 9971 9995
imp 9996 39
imp 9997 39
all 9998
imp 9999 39
imp 9970 2377
imp 2384 1857
all 10002
all 10003
imp 10004 2403
imp 10005 39
imp 10006 39
imp 122 10007
imp 10008 39
imp 10009 39
all 10010
imp 10011 39
imp 10012 39
all 10013
imp 10014 39
imp 10015 2416
imp 10016 39
imp 10017 39
all 10018
imp 10019 39
imp 2422 9986
imp 5825 10021
imp 10022 39
imp 10020 10023
imp 10024 39
imp 10025 39
imp 2380 10026
imp 10027 39
imp 10028 39
imp 10001 10029
imp 10030 39
imp 10031 39
all 10032
imp 10033 39
imp 10034 37
imp 10000 10035
all 10036
all 10037
imp 9966 10038
imp 9964 10039
imp 9806 10040
imp 9620 10041
imp 9578 10042
imp 7927 10043
imp 9567 10044
imp 9559 10045
imp 7106 10046
imp 9555 10047
imp 9551 10048
imp 9546 10049
imp 9541 10050
imp 7852 10051
imp 9537 10052
imp 9499 10053
imp 9460 10054
imp 9456 10055
imp 7547 10056
imp 9445 10057
imp 2578 10058
all 10059
all 10060
all 10061
all 10062
= 1130 81
* 5 8846
s 10065
+ 10066 1
= 10067 134
imp 10068 39
all 10069
imp 10070 39
+ 139 10065
= 95 10072
imp 10073 39
all 10074
imp 10075 39
imp 10076 39
imp 10071 10077
imp 10078 39
imp 104 10079
imp 127 10080
all 10081
all 10082
imp 10083 171
imp 10084 39
imp 10085 39
imp 122 10086
imp 10087 39
imp 10088 39
all 10089
imp 10090 39
imp 10091 39
all 10092
imp 10093 39
imp 10094 218
imp 10095 39
imp 10096 39
all 10097
imp 10098 39
imp 10099 39
all 10100
imp 10101 39
imp 104 10102
imp 5739 10103
all 10104
all 10105
imp 10106 39
imp 10064 10107
imp 10108 39
imp 10109 39
all 10110
imp 10111 39
imp 10112 39
all 10113
imp 10114 39
* 105 1130
s 10116
= 9000 10117
imp 10118 39
all 10119
imp 10120 39
* 1 10117
+ 10122 371
= 339 10123
imp 10124 39
all 10125
imp 10126 39
imp 10127 39
imp 10121 10128
imp 10129 39
= 256 2243
imp 10131 39
all 10132
imp 10133 39
* 255 1766
s 10135
= 72 10136
imp 10137 39
all 10138
imp 10139 39
* 1 10136
+ 10141 17
= 1841 10142
imp 10143 39
all 10144
imp 10145 39
imp 10146 39
imp 10140 10147
imp 10148 39
* 277 1766
s 10150
= 7 10151
imp 10152 39
all 10153
imp 10154 39
* 1 10151
+ 10156 5
= 1841 10157
imp 10158 39
all 10159
imp 10160 39
imp 10161 39
imp 10155 10162
imp 10163 39
s 7305
= 72 10165
imp 10166 39
all 10167
imp 10168 39
= 324 7305
imp 10170 39
all 10171
imp 10172 39
imp 10173 333
imp 10174 39
imp 10175 39
imp 323 10176
imp 10177 39
imp 10178 483
imp 10178 39
imp 10180 534
imp 10181 39
imp 10179 10182
imp 10183 39
imp 104 10184
imp 10169 10185
all 10186
all 10187
imp 10188 39
imp 297 10189
imp 10190 39
imp 10191 39
imp 296 10192
imp 10193 39
imp 10194 39
all 10195
imp 10196 39
imp 10197 39
all 10198
imp 10199 39
imp 10200 39
all 10201
imp 10202 39
imp 10203 39
all 10204
imp 10205 39
imp 10164 10206
imp 10149 10207
imp 10134 10208
all 10209
all 10210
all 10211
* 2061 1130
s 10213
= 8211 10214
imp 10215 39
all 10216
imp 10217 39
* 1 10214
+ 10219 364
= 339 10220
imp 10221 39
all 10222
imp 10223 39
imp 10224 39
imp 10218 10225
imp 10226 39
imp 5739 584
all 10228
all 10229
imp 10230 39
imp 9258 10231
imp 10232 39
imp 10233 39
all 10234
imp 10235 39
imp 10236 39
all 10237
imp 10238 39
imp 10239 39
imp 10227 10240
imp 10241 39
imp 10242 39
imp 10212 10243
imp 10244 39
imp 10245 39
imp 10130 10246
imp 10247 39
imp 10248 39
imp 10115 10249
imp 10250 39
= 1 128
imp 316 10252
imp 1961 10253
all 10254
imp 10255 39
imp 4372 10256
imp 10257 39
= 183 914
imp 10259 39
all 10260
imp 10261 39
= 72 339
imp 10263 39
all 10264
imp 10265 39
imp 10266 5695
all 10267
all 10268
* 2758 5
s 10270
= 256 10271
imp 10272 39
all 10273
imp 10274 39
* 1 10271
+ 10276 46
= 17 10277
imp 10278 39
all 10279
imp 10280 39
imp 10281 39
imp 10275 10282
imp 10283 39
imp 10284 39
imp 10269 10285
imp 10286 39
imp 10287 39
imp 122 10288
imp 10289 39
imp 10290 39
all 10291
imp 10292 39
imp 10293 39
all 10294
imp 10295 39
imp 10296 9528
imp 10297 39
imp 10298 39
all 10299
imp 10300 39
= 7 128
imp 10302 39
all 10303
imp 10304 39
imp 1840 5950
all 10306
all 10307
imp 10308 1066
imp 10309 39
imp 10310 39
imp 122 10311
imp 10312 39
imp 10313 39
all 10314
imp 10315 39
imp 10316 39
all 10317
imp 10318 39
* 1130 5
+ 17 10320
+ 105 8237
= 10321 10322
imp 10323 39
all 10324
imp 10325 39
imp 10326 39
all 10327
imp 10328 39
imp 10329 39
imp 10319 10330
imp 10331 39
imp 10332 39
all 10333
imp 10334 39
imp 10335 39
imp 10305 10336
imp 1832 10337
all 10338
= 3456 1766
imp 10340 39
all 10341
imp 10342 39
= 2257 298
imp 10344 39
all 10345
imp 10346 39
imp 10347 39
+ 8763 1
= 10349 2061
imp 10350 39
all 10351
imp 10352 39
= 3430 2655
imp 10354 39
all 10355
imp 10356 39
= 1599 2043
imp 10358 39
all 10359
imp 10360 39
= 8 299
imp 10362 39
all 10363
imp 10364 39
imp 5385 7095
imp 1957 10366
imp 10365 10367
all 10368
= 2252 397
imp 10370 39
all 10371
imp 10372 39
* 914 298
* 10374 1
= 10375 397
imp 10376 39
all 10377
imp 10378 39
imp 10373 10379
s 915
* 10381 1385
s 10382
= 827 10383
imp 10384 39
all 10385
imp 10386 39
* 1 10383
+ 10388 382
= 1766 10389
imp 10390 39
all 10391
imp 10392 39
imp 10393 39
imp 10387 10394
imp 10395 39
imp 10396 984
imp 10397 39
imp 10398 39
all 10399
imp 10400 39
imp 10401 39
all 10402
imp 10403 39
= 107 2655
imp 10405 39
all 10406
imp 10407 39
= 310 299
imp 10409 39
all 10410
imp 10411 39
= 1 2655
imp 316 10413
imp 10412 10414
all 10415
imp 10416 39
imp 10408 10417
imp 10418 39
* 2655 1
= 10420 1766
imp 10421 39
all 10422
imp 10423 39
= 10420 397
imp 10425 39
all 10426
imp 10427 39
imp 10428 39
imp 10424 10429
imp 10430 39
imp 10431 39
imp 10419 10432
imp 10433 39
* 1650 341
= 10435 2243
* 7755 9659
s 10437
= 827 10438
imp 10439 39
all 10440
imp 10441 39
v n36
* 1 10438
+ 10444 382
= 10443 10445
imp 10446 39
all 10447
imp 10448 39
imp 10449 39
imp 10442 10450
imp 10451 39
* 5986 5
s 10453
= 947 10454
imp 10455 39
all 10456
imp 10457 39
* 1 10454
+ 10459 945
= 17 10460
imp 10461 39
all 10462
imp 10463 39
imp 10464 39
imp 10458 10465
imp 10466 39
imp 10467 39
imp 10452 10468
imp 10469 39
imp 10470 39
all 10471
imp 10472 39
imp 10473 39
all 10474
imp 10475 39
imp 10452 984
imp 10477 39
imp 10478 39
all 10479
imp 10480 39
imp 10481 39
all 10482
imp 10483 39
imp 10484 2110
imp 10485 39
imp 10486 39
imp 10476 10487
imp 10488 39
imp 10489 39
imp 10436 10490
imp 10491 39
imp 10492 39
all 10493
imp 10494 39
imp 10495 39
all 10496
imp 10497 39
imp 10498 39
all 10499
imp 10500 39
imp 10501 39
all 10502
imp 10503 39
imp 10504 39
all 10505
imp 10506 39
imp 10507 39
all 10508
imp 10509 39
imp 10510 39
all 10511
imp 10512 39
imp 10513 39
all 10514
imp 10515 39
imp 10516 39
all 10517
imp 10518 39
imp 10519 39
all 10520
imp 10521 39
imp 10522 39
all 10523
imp 10524 39
imp 10525 39
all 10526
imp 10527 39
imp 10528 39
all 10529
imp 10530 39
imp 10434 10531
imp 10434 39
* 915 1385
s 10534
= 827 10535
imp 10536 39
all 10537
imp 10538 39
* 1 10535
+ 10540 382
= 1766 10541
imp 10542 39
all 10543
imp 10544 39
imp 10545 39
imp 10539 10546
imp 10547 39
imp 10548 984
imp 10549 39
imp 10550 39
all 10551
imp 10552 39
imp 10553 39
all 10554
imp 10555 39
imp 10556 2217
imp 10557 39
imp 10533 10558
imp 10559 39
imp 10532 10560
imp 10561 39
+ 340 1
= 10563 7755
imp 10564 39
all 10565
imp 10566 39
= 6826 339
imp 10568 39
all 10569
imp 10570 39
= 1934 8545
imp 10572 39
all 10573
imp 10574 39
= 8 1385
imp 10576 39
all 10577
imp 10578 39
= 310 6164
imp 10580 39
all 10581
imp 10582 39
imp 10583 1965
imp 1957 10584
imp 10579 10585
all 10586
= 7548 346
imp 10588 39
all 10589
imp 10590 39
* 1766 1385
* 10592 1
= 10593 346
imp 10594 39
all 10595
imp 10596 39
imp 10591 10597
imp 2060 875
imp 10599 39
imp 10600 39
all 10601
imp 10602 39
imp 10603 39
all 10604
imp 10605 39
+ 5154 1
= 10607 105
imp 10608 39
all 10609
imp 10610 39
imp 10611 2297
imp 8463 2332
imp 10613 39
imp 10614 39
imp 122 10615
imp 10616 39
imp 10617 39
all 10618
imp 10619 39
imp 10620 39
all 10621
imp 10622 39
imp 10623 2346
imp 10624 39
imp 10625 39
all 10626
imp 10627 39
= 107 5154
imp 10629 39
all 10630
imp 10631 39
* 5154 1
= 10633 5
imp 10634 39
all 10635
imp 10636 39
imp 10637 39
imp 2356 10638
imp 10632 10639
imp 10640 39
imp 10628 10641
imp 10642 39
imp 10643 39
imp 2300 10644
imp 10645 39
imp 10646 39
imp 10612 10647
imp 10648 39
imp 10649 39
all 10650
imp 10651 39
imp 10611 2377
imp 2384 8460
all 10654
all 10655
imp 10656 2403
imp 10657 39
imp 10658 39
imp 122 10659
imp 10660 39
imp 10661 39
all 10662
imp 10663 39
imp 10664 39
all 10665
imp 10666 39
imp 10667 2416
imp 10668 39
imp 10669 39
all 10670
imp 10671 39
imp 2422 10638
imp 10632 10673
imp 10674 39
imp 10672 10675
imp 10676 39
imp 10677 39
imp 2380 10678
imp 10679 39
imp 10680 39
imp 10653 10681
imp 10682 39
imp 10683 39
all 10684
imp 10685 39
imp 10686 37
imp 10652 10687
all 10688
all 10689
imp 10606 10690
imp 10598 10691
imp 9835 10692
imp 10587 10693
imp 10575 10694
imp 1933 10695
imp 10571 10696
imp 10567 10697
all 10698
all 10699
all 10700
all 10701
all 10702
all 10703
all 10704
= 398 343
imp 10706 39
= 9005 105
imp 10708 39
all 10709
imp 10710 39
imp 10711 2297
imp 6072 2346
imp 10713 39
imp 10714 39
all 10715
imp 10716 39
= 8237 5
imp 10718 39
all 10719
imp 10720 39
imp 10721 39
imp 2356 10722
imp 6061 10723
imp 10724 39
imp 10717 10725
imp 10726 39
imp 10727 39
imp 2300 10728
imp 10729 39
imp 10730 39
imp 10712 10731
imp 10732 39
imp 10733 39
all 10734
imp 10735 39
imp 10711 2377
imp 2384 4520
all 10738
all 10739
imp 10740 2403
imp 10741 39
imp 10742 39
imp 122 10743
imp 10744 39
imp 10745 39
all 10746
imp 10747 39
imp 10748 39
all 10749
imp 10750 39
imp 10751 2416
imp 10752 39
imp 10753 39
all 10754
imp 10755 39
imp 2422 10722
imp 6061 10757
imp 10758 39
imp 10756 10759
imp 10760 39
imp 10761 39
imp 2380 10762
imp 10763 39
imp 10764 39
imp 10737 10765
imp 10766 39
imp 10767 39
all 10768
imp 10769 39
imp 10770 37
imp 10736 10771
all 10772
all 10773
imp 10707 10774
imp 10705 10775
imp 10562 10776
imp 10404 10777
imp 10380 10778
imp 8728 10779
imp 10369 10780
imp 10361 10781
imp 7856 10782
imp 10357 10783
imp 10353 10784
imp 10348 10785
imp 10343 10786
imp 8642 10787
imp 10339 10788
imp 10301 10789
imp 10262 10790
imp 10258 10791
imp 8297 10792
imp 10251 10793
imp 2578 10794
all 10795
all 10796
all 10797
all 10798
all 10799
= 339 81
* 5 9659
s 10802
+ 10803 1
= 10804 134
imp 10805 39
all 10806
imp 10807 39
+ 139 10802
= 95 10809
imp 10810 39
all 10811
imp 10812 39
imp 10813 39
imp 10808 10814
imp 10815 39
imp 104 10816
imp 127 10817
all 10818
all 10819
imp 10820 171
imp 10821 39
imp 10822 39
imp 122 10823
imp 10824 39
imp 10825 39
all 10826
imp 10827 39
imp 10828 39
all 10829
imp 10830 39
imp 10831 218
imp 10832 39
imp 10833 39
all 10834
imp 10835 39
imp 10836 39
all 10837
imp 10838 39
imp 104 10839
imp 5990 10840
all 10841
all 10842
imp 10843 39
imp 10801 10844
imp 10845 39
imp 10846 39
all 10847
imp 10848 39
imp 10849 39
all 10850
imp 10851 39
* 105 339
s 10853
= 9807 10854
imp 10855 39
all 10856
imp 10857 39
* 1 10854
+ 10859 1130
= 1385 10860
imp 10861 39
all 10862
imp 10863 39
imp 10864 39
imp 10858 10865
imp 10866 39
= 256 1649
imp 10868 39
all 10869
imp 10870 39
* 255 1841
s 10872
= 72 10873
imp 10874 39
all 10875
imp 10876 39
* 1 10873
+ 10878 17
= 2243 10879
imp 10880 39
all 10881
imp 10882 39
imp 10883 39
imp 10877 10884
imp 10885 39
* 277 1841
s 10887
= 7 10888
imp 10889 39
all 10890
imp 10891 39
* 1 10888
+ 10893 5
= 2243 10894
imp 10895 39
all 10896
imp 10897 39
imp 10898 39
imp 10892 10899
imp 10900 39
s 8051
= 72 10902
imp 10903 39
all 10904
imp 10905 39
= 324 8051
imp 10907 39
all 10908
imp 10909 39
imp 10910 333
imp 10911 39
imp 10912 39
imp 323 10913
imp 10914 39
imp 10915 483
imp 10915 39
imp 10917 534
imp 10918 39
imp 10916 10919
imp 10920 39
imp 104 10921
imp 10906 10922
all 10923
all 10924
imp 10925 39
imp 297 10926
imp 10927 39
imp 10928 39
imp 296 10929
imp 10930 39
imp 10931 39
all 10932
imp 10933 39
imp 10934 39
all 10935
imp 10936 39
imp 10937 39
all 10938
imp 10939 39
imp 10940 39
all 10941
imp 10942 39
imp 10901 10943
imp 10886 10944
imp 10871 10945
all 10946
all 10947
all 10948
* 2043 339
s 10950
= 9000 10951
imp 10952 39
all 10953
imp 10954 39
* 1 10951
+ 10956 371
= 1385 10957
imp 10958 39
all 10959
imp 10960 39
imp 10961 39
imp 10955 10962
imp 10963 39
imp 5990 584
all 10965
all 10966
imp 10967 39
imp 10064 10968
imp 10969 39
imp 10970 39
all 10971
imp 10972 39
imp 10973 39
all 10974
imp 10975 39
imp 10976 39
imp 10964 10977
imp 10978 39
imp 10979 39
imp 10949 10980
imp 10981 39
imp 10982 39
imp 10867 10983
imp 10984 39
imp 10985 39
imp 10852 10986
imp 10987 39
= 1 364
imp 316 10989
imp 3391 10990
all 10991
imp 10992 39
imp 1742 10993
imp 10994 39
= 183 128
imp 10996 39
all 10997
imp 10998 39
= 72 1385
imp 11000 39
all 11001
imp 11002 39
imp 11003 5950
all 11004
all 11005
* 2040 5
s 11007
= 256 11008
imp 11009 39
all 11010
imp 11011 39
* 1 11008
+ 11013 46
= 17 11014
imp 11015 39
all 11016
imp 11017 39
imp 11018 39
imp 11012 11019
imp 11020 39
imp 11021 39
imp 11006 11022
imp 11023 39
imp 11024 39
imp 122 11025
imp 11026 39
imp 11027 39
all 11028
imp 11029 39
imp 11030 39
all 11031
imp 11032 39
imp 11033 10330
imp 11034 39
imp 11035 39
all 11036
imp 11037 39
= 7 364
imp 11039 39
all 11040
imp 11041 39
imp 1840 6180
all 11043
all 11044
imp 11045 1066
imp 11046 39
imp 11047 39
imp 122 11048
imp 11049 39
imp 11050 39
all 11051
imp 11052 39
imp 11053 39
all 11054
imp 11055 39
* 339 5
+ 17 11057
+ 105 2357
= 11058 11059
imp 11060 39
all 11061
imp 11062 39
imp 11063 39
all 11064
imp 11065 39
imp 11066 39
imp 11056 11067
imp 11068 39
imp 11069 39
all 11070
imp 11071 39
imp 11072 39
imp 11042 11073
imp 1832 11074
all 11075
= 2252 1841
imp 11077 39
all 11078
imp 11079 39
= 6791 914
imp 11081 39
all 11082
imp 11083 39
imp 11084 39
+ 9579 1
= 11086 2043
imp 11087 39
all 11088
imp 11089 39
= 2229 299
imp 11091 39
all 11092
imp 11093 39
= 8 915
imp 11095 39
all 11096
imp 11097 39
imp 11098 2249
all 11099
s 729
* 11101 1766
s 11102
= 827 11103
imp 11104 39
all 11105
imp 11106 39
* 1 11103
+ 11108 382
= 1841 11109
imp 11110 39
all 11111
imp 11112 39
imp 11113 39
imp 11107 11114
imp 11115 39
imp 11116 875
imp 11117 39
imp 11118 39
all 11119
imp 11120 39
imp 11121 39
all 11122
imp 11123 39
= 107 299
imp 11125 39
all 11126
imp 11127 39
= 310 915
imp 11129 39
all 11130
imp 11131 39
= 1 299
imp 316 11133
imp 11132 11134
all 11135
imp 11136 39
imp 11128 11137
imp 11138 39
* 299 1
= 11140 1841
imp 11141 39
all 11142
imp 11143 39
= 11140 346
imp 11145 39
all 11146
imp 11147 39
imp 11148 39
imp 11144 11149
imp 11150 39
imp 11151 39
imp 11139 11152
imp 11153 39
* 5735 341
= 11155 371
* 8545 10443
s 11157
= 827 11158
imp 11159 39
all 11160
imp 11161 39
v n37
* 1 11158
+ 11164 382
= 11163 11165
imp 11166 39
all 11167
imp 11168 39
imp 11169 39
imp 11162 11170
imp 11171 39
imp 11172 2077
imp 11173 39
imp 11174 39
all 11175
imp 11176 39
imp 11177 39
all 11178
imp 11179 39
imp 11172 984
imp 11181 39
imp 11182 39
all 11183
imp 11184 39
imp 11185 39
all 11186
imp 11187 39
imp 11188 2110
imp 11189 39
imp 11190 39
imp 11180 11191
imp 11192 39
imp 11193 39
imp 11156 11194
imp 11195 39
imp 11196 39
all 11197
imp 11198 39
imp 11199 39
all 11200
imp 11201 39
imp 11202 39
all 11203
imp 11204 39
imp 11205 39
all 11206
imp 11207 39
imp 11208 39
all 11209
imp 11210 39
imp 11211 39
all 11212
imp 11213 39
imp 11214 39
all 11215
imp 11216 39
imp 11217 39
all 11218
imp 11219 39
imp 11220 39
all 11221
imp 11222 39
imp 11223 39
all 11224
imp 11225 39
imp 11226 39
all 11227
imp 11228 39
imp 11229 39
all 11230
imp 11231 39
imp 11232 39
all 11233
imp 11234 39
imp 11154 11235
imp 11154 39
imp 2291 2217
imp 11238 39
imp 11237 11239
imp 11240 39
imp 11236 11241
imp 11242 39
+ 2061 1
= 11244 8545
imp 11245 39
all 11246
imp 11247 39
= 7522 1385
imp 11249 39
all 11250
imp 11251 39
= 1934 9359
imp 11253 39
all 11254
imp 11255 39
= 8 1766
imp 11257 39
all 11258
imp 11259 39
= 310 7305
imp 11261 39
all 11262
imp 11263 39
imp 11264 1965
imp 1957 11265
imp 11260 11266
all 11267
= 8298 346
imp 11269 39
all 11270
imp 11271 39
* 1841 1766
* 11273 1
= 11274 346
imp 11275 39
all 11276
imp 11277 39
imp 11272 11278
imp 6613 875
imp 11280 39
imp 11281 39
all 11282
imp 11283 39
imp 11284 39
all 11285
imp 11286 39
+ 1547 1
= 11288 105
imp 11289 39
all 11290
imp 11291 39
imp 11292 2297
imp 9277 2332
imp 11294 39
imp 11295 39
imp 122 11296
imp 11297 39
imp 11298 39
all 11299
imp 11300 39
imp 11301 39
all 11302
imp 11303 39
imp 11304 2346
imp 11305 39
imp 11306 39
all 11307
imp 11308 39
= 107 1547
imp 11310 39
all 11311
imp 11312 39
* 1547 1
= 11314 5
imp 11315 39
all 11316
imp 11317 39
imp 11318 39
imp 2356 11319
imp 11313 11320
imp 11321 39
imp 11309 11322
imp 11323 39
imp 11324 39
imp 2300 11325
imp 11326 39
imp 11327 39
imp 11293 11328
imp 11329 39
imp 11330 39
all 11331
imp 11332 39
imp 11292 2377
imp 2384 9274
all 11335
all 11336
imp 11337 2403
imp 11338 39
imp 11339 39
imp 122 11340
imp 11341 39
imp 11342 39
all 11343
imp 11344 39
imp 11345 39
all 11346
imp 11347 39
imp 11348 2416
imp 11349 39
imp 11350 39
all 11351
imp 11352 39
imp 2422 11319
imp 11313 11354
imp 11355 39
imp 11353 11356
imp 11357 39
imp 11358 39
imp 2380 11359
imp 11360 39
imp 11361 39
imp 11334 11362
imp 11363 39
imp 11364 39
all 11365
imp 11366 39
imp 11367 37
imp 11333 11368
all 11369
all 11370
imp 11287 11371
imp 11279 11372
imp 10591 11373
imp 11268 11374
imp 11256 11375
imp 1933 11376
imp 11252 11377
imp 11248 11378
all 11379
all 11380
all 11381
all 11382
all 11383
all 11384
all 11385
= 2655 298
imp 11387 39
imp 11388 2440
imp 11386 11389
imp 11243 11390
imp 11124 11391
imp 2268 11392
imp 2256 11393
imp 11100 11394
imp 2238 11395
imp 1933 11396
imp 11094 11397
imp 11090 11398
imp 11085 11399
imp 11080 11400
imp 9456 11401
imp 11076 11402
imp 11038 11403
imp 10999 11404
imp 10995 11405
imp 9085 11406
imp 10988 11407
imp 2578 11408
all 11409
all 11410
all 11411
all 11412
all 11413
all 11414
= 1385 81
* 5 10443
s 11417
+ 11418 1
= 11419 134
imp 11420 39
all 11421
imp 11422 39
+ 139 11417
= 95 11424
imp 11425 39
all 11426
imp 11427 39
imp 11428 39
imp 11423 11429
imp 11430 39
imp 104 11431
imp 127 11432
all 11433
all 11434
imp 11435 171
imp 11436 39
imp 11437 39
imp 122 11438
imp 11439 39
imp 11440 39
all 11441
imp 11442 39
imp 11443 39
all 11444
imp 11445 39
imp 11446 218
imp 11447 39
imp 11448 39
all 11449
imp 11450 39
imp 11451 39
all 11452
imp 11453 39
imp 104 11454
imp 7759 11455
all 11456
all 11457
imp 11458 39
imp 11416 11459
imp 11460 39
imp 11461 39
all 11462
imp 11463 39
imp 11464 39
all 11465
imp 11466 39
* 105 1385
s 11468
= 10563 11469
imp 11470 39
all 11471
imp 11472 39
* 1 11469
+ 11474 339
= 1766 11475
imp 11476 39
all 11477
imp 11478 39
imp 11479 39
imp 11473 11480
imp 11481 39
= 256 5154
imp 11483 39
all 11484
imp 11485 39
* 255 2243
s 11487
= 72 11488
imp 11489 39
all 11490
imp 11491 39
* 1 11488
+ 11493 17
= 1649 11494
imp 11495 39
all 11496
imp 11497 39
imp 11498 39
imp 11492 11499
imp 11500 39
* 277 2243
s 11502
= 7 11503
imp 11504 39
all 11505
imp 11506 39
* 1 11503
+ 11508 5
= 1649 11509
imp 11510 39
all 11511
imp 11512 39
imp 11513 39
imp 11507 11514
imp 11515 39
s 8846
= 72 11517
imp 11518 39
all 11519
imp 11520 39
= 324 8846
imp 11522 39
all 11523
imp 11524 39
imp 11525 333
imp 11526 39
imp 11527 39
imp 323 11528
imp 11529 39
imp 11530 483
imp 11530 39
imp 11532 534
imp 11533 39
imp 11531 11534
imp 11535 39
imp 104 11536
imp 11521 11537
all 11538
all 11539
imp 11540 39
imp 297 11541
imp 11542 39
imp 11543 39
imp 296 11544
imp 11545 39
imp 11546 39
all 11547
imp 11548 39
imp 11549 39
all 11550
imp 11551 39
imp 11552 39
all 11553
imp 11554 39
imp 11555 39
all 11556
imp 11557 39
imp 11516 11558
imp 11501 11559
imp 11486 11560
all 11561
all 11562
all 11563
* 2234 1385
s 11565
= 9807 11566
imp 11567 39
all 11568
imp 11569 39
* 1 11566
+ 11571 1130
= 1766 11572
imp 11573 39
all 11574
imp 11575 39
imp 11576 39
imp 11570 11577
imp 11578 39
imp 7759 584
all 11580
all 11581
imp 11582 39
imp 10801 11583
imp 11584 39
imp 11585 39
all 11586
imp 11587 39
imp 11588 39
all 11589
imp 11590 39
imp 11591 39
imp 11579 11592
imp 11593 39
imp 11594 39
imp 11564 11595
imp 11596 39
imp 11597 39
imp 11482 11598
imp 11599 39
imp 11600 39
imp 11467 11601
imp 11602 39
= 1 371
imp 316 11604
imp 3882 11605
all 11606
imp 11607 39
imp 5825 11608
imp 11609 39
= 183 364
imp 11611 39
all 11612
imp 11613 39
= 72 1766
imp 11615 39
all 11616
imp 11617 39
imp 11618 6180
all 11619
all 11620
* 340 5
s 11622
= 256 11623
imp 11624 39
all 11625
imp 11626 39
* 1 11623
+ 11628 46
= 17 11629
imp 11630 39
all 11631
imp 11632 39
imp 11633 39
imp 11627 11634
imp 11635 39
imp 11636 39
imp 11621 11637
imp 11638 39
imp 11639 39
imp 122 11640
imp 11641 39
imp 11642 39
all 11643
imp 11644 39
imp 11645 39
all 11646
imp 11647 39
imp 11648 11067
imp 11649 39
imp 11650 39
all 11651
imp 11652 39
= 7 371
imp 11654 39
all 11655
imp 11656 39
imp 1840 8460
all 11658
all 11659
imp 11660 1066
imp 11661 39
imp 11662 39
imp 122 11663
imp 11664 39
imp 11665 39
all 11666
imp 11667 39
imp 11668 39
all 11669
imp 11670 39
* 1385 5
+ 17 11672
+ 105 6852
= 11673 11674
imp 11675 39
all 11676
imp 11677 39
imp 11678 39
all 11679
imp 11680 39
imp 11681 39
imp 11671 11682
imp 11683 39
imp 11684 39
all 11685
imp 11686 39
imp 11687 39
imp 11657 11688
imp 1832 11689
all 11690
= 2257 2243
imp 11692 39
all 11693
imp 11694 39
= 7487 128
imp 11696 39
all 11697
imp 11698 39
imp 11699 39
= 4347 821
imp 11701 39
all 11702
imp 11703 39
* 1986 1841
s 11705
= 827 11706
imp 11707 39
all 11708
imp 11709 39
* 1 11706
+ 11711 382
= 2243 11712
imp 11713 39
all 11714
imp 11715 39
imp 11716 39
imp 11710 11717
imp 11718 39
imp 11719 875
imp 11720 39
imp 11721 39
all 11722
imp 11723 39
imp 11724 39
all 11725
imp 11726 39
= 2025 2243
imp 11728 39
all 11729
imp 11730 39
imp 11731 2034
imp 11732 39
imp 11733 39
imp 2024 11734
imp 11735 39
* 2043 11163
s 11737
= 827 11738
imp 11739 39
all 11740
imp 11741 39
v n38
* 1 11738
+ 11744 382
= 11743 11745
imp 11746 39
all 11747
imp 11748 39
imp 11749 39
imp 11742 11750
imp 11751 39
imp 11752 2077
imp 11753 39
imp 11754 39
all 11755
imp 11756 39
imp 11757 39
all 11758
imp 11759 39
imp 11752 984
imp 11761 39
imp 11762 39
all 11763
imp 11764 39
imp 11765 39
all 11766
imp 11767 39
imp 11768 2110
imp 11769 39
imp 11770 39
imp 11760 11771
imp 11772 39
imp 11773 39
imp 2042 11774
imp 11775 39
imp 11776 39
all 11777
imp 11778 39
imp 11779 39
all 11780
imp 11781 39
imp 11782 39
all 11783
imp 11784 39
imp 11785 39
all 11786
imp 11787 39
imp 11788 39
all 11789
imp 11790 39
imp 11791 39
all 11792
imp 11793 39
imp 11794 39
all 11795
imp 11796 39
imp 11797 39
all 11798
imp 11799 39
imp 11800 39
all 11801
imp 11802 39
imp 11803 39
all 11804
imp 11805 39
imp 11806 39
all 11807
imp 11808 39
imp 11809 39
all 11810
imp 11811 39
imp 11812 39
all 11813
imp 11814 39
imp 11736 11815
imp 11736 39
* 84 1841
s 11818
= 827 11819
imp 11820 39
all 11821
imp 11822 39
* 1 11819
+ 11824 382
= 2243 11825
imp 11826 39
all 11827
imp 11828 39
imp 11829 39
imp 11823 11830
imp 11831 39
imp 11832 875
imp 11833 39
imp 11834 39
all 11835
imp 11836 39
imp 11837 39
all 11838
imp 11839 39
imp 11840 2217
imp 11841 39
imp 11817 11842
imp 11843 39
imp 11816 11844
imp 11845 39
= 2224 9359
imp 11847 39
all 11848
imp 11849 39
= 8272 298
imp 11851 39
all 11852
imp 11853 39
= 1934 10165
imp 11855 39
all 11856
imp 11857 39
= 310 8051
imp 11859 39
all 11860
imp 11861 39
imp 11862 1965
imp 1957 11863
imp 2242 11864
all 11865
= 9086 346
imp 11867 39
all 11868
imp 11869 39
* 2243 1841
* 11871 1
= 11872 346
imp 11873 39
all 11874
imp 11875 39
imp 11870 11876
* 729 6164
s 11878
= 827 11879
imp 11880 39
all 11881
imp 11882 39
* 1 11879
+ 11884 382
= 7305 11885
imp 11886 39
all 11887
imp 11888 39
imp 11889 39
imp 11883 11890
imp 11891 39
imp 11892 875
imp 11893 39
imp 11894 39
all 11895
imp 11896 39
imp 11897 39
all 11898
imp 11899 39
+ 2044 1
= 11901 105
imp 11902 39
all 11903
imp 11904 39
imp 11905 2297
imp 10083 2332
imp 11907 39
imp 11908 39
imp 122 11909
imp 11910 39
imp 11911 39
all 11912
imp 11913 39
imp 11914 39
all 11915
imp 11916 39
imp 11917 2346
imp 11918 39
imp 11919 39
all 11920
imp 11921 39
= 107 2044
imp 11923 39
all 11924
imp 11925 39
* 2044 1
= 11927 5
imp 11928 39
all 11929
imp 11930 39
imp 11931 39
imp 2356 11932
imp 11926 11933
imp 11934 39
imp 11922 11935
imp 11936 39
imp 11937 39
imp 2300 11938
imp 11939 39
imp 11940 39
imp 11906 11941
imp 11942 39
imp 11943 39
all 11944
imp 11945 39
imp 11905 2377
imp 2384 10080
all 11948
all 11949
imp 11950 2403
imp 11951 39
imp 11952 39
imp 122 11953
imp 11954 39
imp 11955 39
all 11956
imp 11957 39
imp 11958 39
all 11959
imp 11960 39
imp 11961 2416
imp 11962 39
imp 11963 39
all 11964
imp 11965 39
imp 2422 11932
imp 11926 11967
imp 11968 39
imp 11966 11969
imp 11970 39
imp 11971 39
imp 2380 11972
imp 11973 39
imp 11974 39
imp 11947 11975
imp 11976 39
imp 11977 39
all 11978
imp 11979 39
imp 11980 37
imp 11946 11981
all 11982
all 11983
imp 11900 11984
imp 11877 11985
imp 11272 11986
imp 11866 11987
imp 11858 11988
imp 1933 11989
imp 11854 11990
imp 11850 11991
all 11992
all 11993
all 11994
all 11995
all 11996
all 11997
all 11998
= 777 914
imp 12000 39
imp 12001 6909
imp 11999 12002
imp 11846 12003
imp 11727 12004
imp 6802 12005
imp 2261 12006
imp 5902 12007
imp 5876 12008
imp 1933 12009
imp 11704 12010
imp 5900 12011
imp 11700 12012
imp 11695 12013
imp 10258 12014
imp 11691 12015
imp 11653 12016
imp 11614 12017
imp 11610 12018
imp 9891 12019
imp 11603 12020
imp 2578 12021
all 12022
all 12023
all 12024
all 12025
all 12026
all 12027
all 12028
= 1766 81
* 5 11163
s 12031
+ 12032 1
= 12033 134
imp 12034 39
all 12035
imp 12036 39
+ 139 12031
= 95 12038
imp 12039 39
all 12040
imp 12041 39
imp 12042 39
imp 12037 12043
imp 12044 39
imp 104 12045
imp 127 12046
all 12047
all 12048
imp 12049 171
imp 12050 39
imp 12051 39
imp 122 12052
imp 12053 39
imp 12054 39
all 12055
imp 12056 39
imp 12057 39
all 12058
imp 12059 39
imp 12060 218
imp 12061 39
imp 12062 39
all 12063
imp 12064 39
imp 12065 39
all 12066
imp 12067 39
imp 104 12068
imp 8549 12069
all 12070
all 12071
imp 12072 39
imp 12030 12073
imp 12074 39
imp 12075 39
all 12076
imp 12077 39
imp 12078 39
all 12079
imp 12080 39
* 105 1766
s 12082
= 11244 12083
imp 12084 39
all 12085
imp 12086 39
* 1 12083
+ 12088 1385
= 1841 12089
imp 12090 39
all 12091
imp 12092 39
imp 12093 39
imp 12087 12094
imp 12095 39
= 256 1547
imp 12097 39
all 12098
imp 12099 39
* 255 1649
s 12101
= 72 12102
imp 12103 39
all 12104
imp 12105 39
* 1 12102
+ 12107 17
= 5154 12108
imp 12109 39
all 12110
imp 12111 39
imp 12112 39
imp 12106 12113
imp 12114 39
* 277 1649
s 12116
= 7 12117
imp 12118 39
all 12119
imp 12120 39
* 1 12117
+ 12122 5
= 5154 12123
imp 12124 39
all 12125
imp 12126 39
imp 12127 39
imp 12121 12128
imp 12129 39
s 9659
= 72 12131
imp 12132 39
all 12133
imp 12134 39
= 324 9659
imp 12136 39
all 12137
imp 12138 39
imp 12139 333
imp 12140 39
imp 12141 39
imp 323 12142
imp 12143 39
imp 12144 483
imp 12144 39
imp 12146 534
imp 12147 39
imp 12145 12148
imp 12149 39
imp 104 12150
imp 12135 12151
all 12152
all 12153
imp 12154 39
imp 297 12155
imp 12156 39
imp 12157 39
imp 296 12158
imp 12159 39
imp 12160 39
all 12161
imp 12162 39
imp 12163 39
all 12164
imp 12165 39
imp 12166 39
all 12167
imp 12168 39
imp 12169 39
all 12170
imp 12171 39
imp 12130 12172
imp 12115 12173
imp 12100 12174
all 12175
all 12176
all 12177
* 5255 1766
s 12179
= 10563 12180
imp 12181 39
all 12182
imp 12183 39
* 1 12180
+ 12185 339
= 1841 12186
imp 12187 39
all 12188
imp 12189 39
imp 12190 39
imp 12184 12191
imp 12192 39
imp 8549 584
all 12194
all 12195
imp 12196 39
imp 11416 12197
imp 12198 39
imp 12199 39
all 12200
imp 12201 39
imp 12202 39
all 12203
imp 12204 39
imp 12205 39
imp 12193 12206
imp 12207 39
imp 12208 39
imp 12178 12209
imp 12210 39
imp 12211 39
imp 12096 12212
imp 12213 39
imp 12214 39
imp 12081 12215
imp 12216 39
= 1 1130
imp 316 12218
imp 4319 12219
all 12220
imp 12221 39
imp 6061 12222
imp 12223 39
= 183 371
imp 12225 39
all 12226
imp 12227 39
= 72 1841
imp 12229 39
all 12230
imp 12231 39
imp 12232 8460
all 12233
all 12234
= 256 2063
imp 12236 39
all 12237
imp 12238 39
+ 2068 46
= 17 12240
imp 12241 39
all 12242
imp 12243 39
imp 12244 39
imp 12239 12245
imp 12246 39
imp 12247 39
imp 12235 12248
imp 12249 39
imp 12250 39
imp 122 12251
imp 12252 39
imp 12253 39
all 12254
imp 12255 39
imp 12256 39
all 12257
imp 12258 39
imp 12259 11682
imp 12260 39
imp 12261 39
all 12262
imp 12263 39
= 7 1130
imp 12265 39
all 12266
imp 12267 39
imp 1840 9274
all 12269
all 12270
imp 12271 1066
imp 12272 39
imp 12273 39
imp 122 12274
imp 12275 39
imp 12276 39
all 12277
imp 12278 39
imp 12279 39
all 12280
imp 12281 39
* 1766 5
+ 17 12283
+ 105 7548
= 12284 12285
imp 12286 39
all 12287
imp 12288 39
imp 12289 39
all 12290
imp 12291 39
imp 12292 39
imp 12282 12293
imp 12294 39
imp 12295 39
all 12296
imp 12297 39
imp 12298 39
imp 12268 12299
imp 1832 12300
all 12301
= 1908 1649
imp 12303 39
all 12304
imp 12305 39
= 8237 304
imp 12307 39
all 12308
imp 12309 39
imp 12310 39
= 1920 5255
imp 12312 39
all 12313
imp 12314 39
* 371 304
* 12316 1
= 12317 346
imp 12318 39
all 12319
imp 12320 39
imp 7491 12321
* 1986 2243
s 12323
= 827 12324
imp 12325 39
all 12326
imp 12327 39
* 1 12324
+ 12329 382
= 1649 12330
imp 12331 39
all 12332
imp 12333 39
imp 12334 39
imp 12328 12335
imp 12336 39
imp 12337 875
imp 12338 39
imp 12339 39
all 12340
imp 12341 39
imp 12342 39
all 12343
imp 12344 39
= 2025 1649
imp 12346 39
all 12347
imp 12348 39
imp 12349 2034
imp 12350 39
imp 12351 39
imp 2024 12352
imp 12353 39
* 2043 11743
s 12355
= 827 12356
imp 12357 39
all 12358
imp 12359 39
v n39
* 1 12356
+ 12362 382
= 12361 12363
imp 12364 39
all 12365
imp 12366 39
imp 12367 39
imp 12360 12368
imp 12369 39
imp 12370 2077
imp 12371 39
imp 12372 39
all 12373
imp 12374 39
imp 12375 39
all 12376
imp 12377 39
imp 12370 984
imp 12379 39
imp 12380 39
all 12381
imp 12382 39
imp 12383 39
all 12384
imp 12385 39
imp 12386 2110
imp 12387 39
imp 12388 39
imp 12378 12389
imp 12390 39
imp 12391 39
imp 2042 12392
imp 12393 39
imp 12394 39
all 12395
imp 12396 39
imp 12397 39
all 12398
imp 12399 39
imp 12400 39
all 12401
imp 12402 39
imp 12403 39
all 12404
imp 12405 39
imp 12406 39
all 12407
imp 12408 39
imp 12409 39
all 12410
imp 12411 39
imp 12412 39
all 12413
imp 12414 39
imp 12415 39
all 12416
imp 12417 39
imp 12418 39
all 12419
imp 12420 39
imp 12421 39
all 12422
imp 12423 39
imp 12424 39
all 12425
imp 12426 39
imp 12427 39
all 12428
imp 12429 39
imp 12430 39
all 12431
imp 12432 39
imp 12354 12433
imp 12354 39
* 84 2243
s 12436
= 827 12437
imp 12438 39
all 12439
imp 12440 39
* 1 12437
+ 12442 382
= 1649 12443
imp 12444 39
all 12445
imp 12446 39
imp 12447 39
imp 12441 12448
imp 12449 39
imp 12450 875
imp 12451 39
imp 12452 39
all 12453
imp 12454 39
imp 12455 39
all 12456
imp 12457 39
imp 12458 2217
imp 12459 39
imp 12435 12460
imp 12461 39
imp 12434 12462
imp 12463 39
= 2224 10165
imp 12465 39
all 12466
imp 12467 39
= 1934 10902
imp 12469 39
all 12470
imp 12471 39
= 310 8846
imp 12473 39
all 12474
imp 12475 39
imp 12476 1965
imp 1957 12477
imp 2242 12478
all 12479
= 9892 346
imp 12481 39
all 12482
imp 12483 39
* 1649 914
* 12485 1
= 12486 346
imp 12487 39
all 12488
imp 12489 39
imp 12484 12490
* 729 7305
s 12492
= 827 12493
imp 12494 39
all 12495
imp 12496 39
* 1 12493
+ 12498 382
= 8051 12499
imp 12500 39
all 12501
imp 12502 39
imp 12503 39
imp 12497 12504
imp 12505 39
imp 12506 875
imp 12507 39
imp 12508 39
all 12509
imp 12510 39
imp 12511 39
all 12512
imp 12513 39
+ 2051 1
= 12515 105
imp 12516 39
all 12517
imp 12518 39
imp 12519 2297
imp 10820 2332
imp 12521 39
imp 12522 39
imp 122 12523
imp 12524 39
imp 12525 39
all 12526
imp 12527 39
imp 12528 39
all 12529
imp 12530 39
imp 12531 2346
imp 12532 39
imp 12533 39
all 12534
imp 12535 39
= 107 2051
imp 12537 39
all 12538
imp 12539 39
* 2051 1
= 12541 5
imp 12542 39
all 12543
imp 12544 39
imp 12545 39
imp 2356 12546
imp 12540 12547
imp 12548 39
imp 12536 12549
imp 12550 39
imp 12551 39
imp 2300 12552
imp 12553 39
imp 12554 39
imp 12520 12555
imp 12556 39
imp 12557 39
all 12558
imp 12559 39
imp 12519 2377
imp 2384 10817
all 12562
all 12563
imp 12564 2403
imp 12565 39
imp 12566 39
imp 122 12567
imp 12568 39
imp 12569 39
all 12570
imp 12571 39
imp 12572 39
all 12573
imp 12574 39
imp 12575 2416
imp 12576 39
imp 12577 39
all 12578
imp 12579 39
imp 2422 12546
imp 12540 12581
imp 12582 39
imp 12580 12583
imp 12584 39
imp 12585 39
imp 2380 12586
imp 12587 39
imp 12588 39
imp 12561 12589
imp 12590 39
imp 12591 39
all 12592
imp 12593 39
imp 12594 37
imp 12560 12595
all 12596
all 12597
imp 12514 12598
imp 12491 12599
imp 2256 12600
imp 12480 12601
imp 12472 12602
imp 1933 12603
imp 2233 12604
imp 12468 12605
all 12606
all 12607
all 12608
all 12609
all 12610
all 12611
all 12612
imp 2457 7605
imp 12613 12614
imp 12464 12615
imp 12345 12616
imp 12322 12617
imp 1973 12618
imp 6130 12619
imp 6108 12620
imp 1933 12621
imp 1929 12622
imp 12315 12623
imp 12311 12624
imp 12306 12625
imp 1907 12626
imp 12302 12627
imp 12264 12628
imp 12228 12629
imp 12224 12630
imp 10632 12631
imp 12217 12632
imp 2578 12633
all 12634
all 12635
all 12636
all 12637
all 12638
all 12639
all 12640
all 12641
= 1841 81
* 5 11743
s 12644
+ 12645 1
= 12646 134
imp 12647 39
all 12648
imp 12649 39
+ 139 12644
= 95 12651
imp 12652 39
all 12653
imp 12654 39
imp 12655 39
imp 12650 12656
imp 12657 39
imp 104 12658
imp 127 12659
all 12660
all 12661
imp 12662 171
imp 12663 39
imp 12664 39
imp 122 12665
imp 12666 39
imp 12667 39
all 12668
imp 12669 39
imp 12670 39
all 12671
imp 12672 39
imp 12673 218
imp 12674 39
imp 12675 39
all 12676
imp 12677 39
imp 12678 39
all 12679
imp 12680 39
imp 104 12681
imp 9363 12682
all 12683
all 12684
imp 12685 39
imp 12643 12686
imp 12687 39
imp 12688 39
all 12689
imp 12690 39
imp 12691 39
all 12692
imp 12693 39
+ 2043 1
* 105 1841
s 12696
= 12695 12697
imp 12698 39
all 12699
imp 12700 39
* 1 12697
+ 12702 1766
= 2243 12703
imp 12704 39
all 12705
imp 12706 39
imp 12707 39
imp 12701 12708
imp 12709 39
= 256 2044
imp 12711 39
all 12712
imp 12713 39
* 255 5154
s 12715
= 72 12716
imp 12717 39
all 12718
imp 12719 39
* 1 12716
+ 12721 17
= 1547 12722
imp 12723 39
all 12724
imp 12725 39
imp 12726 39
imp 12720 12727
imp 12728 39
* 277 5154
s 12730
= 7 12731
imp 12732 39
all 12733
imp 12734 39
* 1 12731
+ 12736 5
= 1547 12737
imp 12738 39
all 12739
imp 12740 39
imp 12741 39
imp 12735 12742
imp 12743 39
s 10443
= 72 12745
imp 12746 39
all 12747
imp 12748 39
= 324 10443
imp 12750 39
all 12751
imp 12752 39
imp 12753 333
imp 12754 39
imp 12755 39
imp 323 12756
imp 12757 39
imp 12758 483
imp 12758 39
imp 12760 534
imp 12761 39
imp 12759 12762
imp 12763 39
imp 104 12764
imp 12749 12765
all 12766
all 12767
imp 12768 39
imp 297 12769
imp 12770 39
imp 12771 39
imp 296 12772
imp 12773 39
imp 12774 39
all 12775
imp 12776 39
imp 12777 39
all 12778
imp 12779 39
imp 12780 39
all 12781
imp 12782 39
imp 12783 39
all 12784
imp 12785 39
imp 12744 12786
imp 12729 12787
imp 12714 12788
all 12789
all 12790
all 12791
* 1650 1841
s 12793
= 11244 12794
imp 12795 39
all 12796
imp 12797 39
* 1 12794
+ 12799 1385
= 2243 12800
imp 12801 39
all 12802
imp 12803 39
imp 12804 39
imp 12798 12805
imp 12806 39
imp 9363 584
all 12808
all 12809
imp 12810 39
imp 12030 12811
imp 12812 39
imp 12813 39
all 12814
imp 12815 39
imp 12816 39
all 12817
imp 12818 39
imp 12819 39
imp 12807 12820
imp 12821 39
imp 12822 39
imp 12792 12823
imp 12824 39
imp 12825 39
imp 12710 12826
imp 12827 39
imp 12828 39
imp 12694 12829
imp 12830 39
= 1 339
imp 316 12832
imp 4735 12833
all 12834
imp 12835 39
imp 2355 12836
imp 12837 39
imp 1765 9274
all 12839
all 12840
imp 12841 1801
imp 12842 39
imp 12843 39
imp 122 12844
imp 12845 39
imp 12846 39
all 12847
imp 12848 39
imp 12849 39
all 12850
imp 12851 39
imp 12852 12293
imp 12853 39
imp 12854 39
all 12855
imp 12856 39
imp 1840 10080
all 12858
all 12859
imp 12860 1066
imp 12861 39
imp 12862 39
imp 122 12863
imp 12864 39
imp 12865 39
all 12866
imp 12867 39
imp 12868 39
all 12869
imp 12870 39
* 1841 5
+ 17 12872
+ 105 8298
= 12873 12874
imp 12875 39
all 12876
imp 12877 39
imp 12878 39
all 12879
imp 12880 39
imp 12881 39
imp 12871 12882
imp 12883 39
imp 12884 39
all 12885
imp 12886 39
imp 12887 39
imp 1836 12888
imp 1832 12889
all 12890
= 1908 5154
imp 12892 39
all 12893
imp 12894 39
= 2357 304
imp 12896 39
all 12897
imp 12898 39
imp 12899 39
= 1920 1650
imp 12901 39
all 12902
imp 12903 39
imp 1942 8234
all 12905
* 1986 1649
s 12907
= 827 12908
imp 12909 39
all 12910
imp 12911 39
* 1 12908
+ 12913 382
= 5154 12914
imp 12915 39
all 12916
imp 12917 39
imp 12918 39
imp 12912 12919
imp 12920 39
imp 12921 875
imp 12922 39
imp 12923 39
all 12924
imp 12925 39
imp 12926 39
all 12927
imp 12928 39
= 2025 5154
imp 12930 39
all 12931
imp 12932 39
imp 12933 2034
imp 12934 39
imp 12935 39
imp 2024 12936
imp 12937 39
* 2043 12361
s 12939
= 827 12940
imp 12941 39
all 12942
imp 12943 39
v n40
* 1 12940
+ 12946 382
= 12945 12947
imp 12948 39
all 12949
imp 12950 39
imp 12951 39
imp 12944 12952
imp 12953 39
imp 12954 2077
imp 12955 39
imp 12956 39
all 12957
imp 12958 39
imp 12959 39
all 12960
imp 12961 39
imp 12954 984
imp 12963 39
imp 12964 39
all 12965
imp 12966 39
imp 12967 39
all 12968
imp 12969 39
imp 12970 2110
imp 12971 39
imp 12972 39
imp 12962 12973
imp 12974 39
imp 12975 39
imp 2042 12976
imp 12977 39
imp 12978 39
all 12979
imp 12980 39
imp 12981 39
all 12982
imp 12983 39
imp 12984 39
all 12985
imp 12986 39
imp 12987 39
all 12988
imp 12989 39
imp 12990 39
all 12991
imp 12992 39
imp 12993 39
all 12994
imp 12995 39
imp 12996 39
all 12997
imp 12998 39
imp 12999 39
all 13000
imp 13001 39
imp 13002 39
all 13003
imp 13004 39
imp 13005 39
all 13006
imp 13007 39
imp 13008 39
all 13009
imp 13010 39
imp 13011 39
all 13012
imp 13013 39
imp 13014 39
all 13015
imp 13016 39
imp 12938 13017
imp 12938 39
* 84 1649
s 13020
= 827 13021
imp 13022 39
all 13023
imp 13024 39
* 1 13021
+ 13026 382
= 5154 13027
imp 13028 39
all 13029
imp 13030 39
imp 13031 39
imp 13025 13032
imp 13033 39
imp 13034 875
imp 13035 39
imp 13036 39
all 13037
imp 13038 39
imp 13039 39
all 13040
imp 13041 39
imp 13042 2217
imp 13043 39
imp 13019 13044
imp 13045 39
imp 13018 13046
imp 13047 39
= 2224 10902
imp 13049 39
all 13050
imp 13051 39
= 1934 11517
imp 13053 39
all 13054
imp 13055 39
= 310 9659
imp 13057 39
all 13058
imp 13059 39
imp 13060 1965
imp 1957 13061
imp 2242 13062
all 13063
* 729 8051
s 13065
= 827 13066
imp 13067 39
all 13068
imp 13069 39
* 1 13066
+ 13071 382
= 8846 13072
imp 13073 39
all 13074
imp 13075 39
imp 13076 39
imp 13070 13077
imp 13078 39
imp 13079 875
imp 13080 39
imp 13081 39
all 13082
imp 13083 39
imp 13084 39
all 13085
imp 13086 39
+ 6164 1
= 13088 105
imp 13089 39
all 13090
imp 13091 39
imp 13092 2297
imp 11435 2332
imp 13094 39
imp 13095 39
imp 122 13096
imp 13097 39
imp 13098 39
all 13099
imp 13100 39
imp 13101 39
all 13102
imp 13103 39
imp 13104 2346
imp 13105 39
imp 13106 39
all 13107
imp 13108 39
= 107 6164
imp 13110 39
all 13111
imp 13112 39
* 6164 1
= 13114 5
imp 13115 39
all 13116
imp 13117 39
imp 13118 39
imp 2356 13119
imp 13113 13120
imp 13121 39
imp 13109 13122
imp 13123 39
imp 13124 39
imp 2300 13125
imp 13126 39
imp 13127 39
imp 13093 13128
imp 13129 39
imp 13130 39
all 13131
imp 13132 39
imp 13092 2377
imp 2384 11432
all 13135
all 13136
imp 13137 2403
imp 13138 39
imp 13139 39
imp 122 13140
imp 13141 39
imp 13142 39
all 13143
imp 13144 39
imp 13145 39
all 13146
imp 13147 39
imp 13148 2416
imp 13149 39
imp 13150 39
all 13151
imp 13152 39
imp 2422 13119
imp 13113 13154
imp 13155 39
imp 13153 13156
imp 13157 39
imp 13158 39
imp 2380 13159
imp 13160 39
imp 13161 39
imp 13134 13162
imp 13163 39
imp 13164 39
all 13165
imp 13166 39
imp 13167 37
imp 13133 13168
all 13169
all 13170
imp 13087 13171
imp 2268 13172
imp 2256 13173
imp 13064 13174
imp 13056 13175
imp 1933 13176
imp 2233 13177
imp 13052 13178
all 13179
all 13180
all 13181
all 13182
all 13183
all 13184
all 13185
imp 2457 8355
imp 13186 13187
imp 13048 13188
imp 12929 13189
imp 1985 13190
imp 1973 13191
imp 12906 13192
imp 8224 13193
imp 1933 13194
imp 1929 13195
imp 12904 13196
imp 12900 13197
imp 12895 13198
imp 1907 13199
imp 12891 13200
imp 12857 13201
imp 1761 13202
imp 12838 13203
imp 11313 13204
imp 12831 13205
imp 2578 13206
all 13207
all 13208
all 13209
all 13210
all 13211
all 13212
all 13213
all 13214
all 13215
= 2243 81
* 5 12361
s 13218
+ 13219 1
= 13220 134
imp 13221 39
all 13222
imp 13223 39
+ 139 13218
= 95 13225
imp 13226 39
all 13227
imp 13228 39
imp 13229 39
imp 13224 13230
imp 13231 39
imp 104 13232
imp 127 13233
all 13234
all 13235
imp 13236 171
imp 13237 39
imp 13238 39
imp 122 13239
imp 13240 39
imp 13241 39
all 13242
imp 13243 39
imp 13244 39
all 13245
imp 13246 39
imp 13247 218
imp 13248 39
imp 13249 39
all 13250
imp 13251 39
imp 13252 39
all 13253
imp 13254 39
imp 104 13255
imp 10169 13256
all 13257
all 13258
imp 13259 39
imp 13217 13260
imp 13261 39
imp 13262 39
all 13263
imp 13264 39
imp 13265 39
all 13266
imp 13267 39
+ 2234 1
* 105 2243
s 13270
= 13269 13271
imp 13272 39
all 13273
imp 13274 39
* 1 13271
+ 13276 1841
= 1649 13277
imp 13278 39
all 13279
imp 13280 39
imp 13281 39
imp 13275 13282
imp 13283 39
= 256 2051
imp 13285 39
all 13286
imp 13287 39
* 255 1547
s 13289
= 72 13290
imp 13291 39
all 13292
imp 13293 39
* 1 13290
+ 13295 17
= 2044 13296
imp 13297 39
all 13298
imp 13299 39
imp 13300 39
imp 13294 13301
imp 13302 39
* 277 1547
s 13304
= 7 13305
imp 13306 39
all 13307
imp 13308 39
* 1 13305
+ 13310 5
= 2044 13311
imp 13312 39
all 13313
imp 13314 39
imp 13315 39
imp 13309 13316
imp 13317 39
s 11163
= 72 13319
imp 13320 39
all 13321
imp 13322 39
= 324 11163
imp 13324 39
all 13325
imp 13326 39
imp 13327 333
imp 13328 39
imp 13329 39
imp 323 13330
imp 13331 39
imp 13332 483
imp 13332 39
imp 13334 534
imp 13335 39
imp 13333 13336
imp 13337 39
imp 104 13338
imp 13323 13339
all 13340
all 13341
imp 13342 39
imp 297 13343
imp 13344 39
imp 13345 39
imp 296 13346
imp 13347 39
imp 13348 39
all 13349
imp 13350 39
imp 13351 39
all 13352
imp 13353 39
imp 13354 39
all 13355
imp 13356 39
imp 13357 39
all 13358
imp 13359 39
imp 13318 13360
imp 13303 13361
imp 13288 13362
all 13363
all 13364
all 13365
* 5735 2243
s 13367
= 12695 13368
imp 13369 39
all 13370
imp 13371 39
* 1 13368
+ 13373 1766
= 1649 13374
imp 13375 39
all 13376
imp 13377 39
imp 13378 39
imp 13372 13379
imp 13380 39
imp 10169 584
all 13382
all 13383
imp 13384 39
imp 12643 13385
imp 13386 39
imp 13387 39
all 13388
imp 13389 39
imp 13390 39
all 13391
imp 13392 39
imp 13393 39
imp 13381 13394
imp 13395 39
imp 13396 39
imp 13366 13397
imp 13398 39
imp 13399 39
imp 13284 13400
imp 13401 39
imp 13402 39
imp 13268 13403
imp 13404 39
imp 1765 10080
all 13406
all 13407
imp 13408 1801
imp 13409 39
imp 13410 39
imp 122 13411
imp 13412 39
imp 13413 39
all 13414
imp 13415 39
imp 13416 39
all 13417
imp 13418 39
imp 13419 1824
imp 13420 39
imp 13421 39
all 13422
imp 13423 39
imp 1840 10817
all 13425
all 13426
imp 13427 1066
imp 13428 39
imp 13429 39
imp 122 13430
imp 13431 39
imp 13432 39
all 13433
imp 13434 39
imp 13435 39
all 13436
imp 13437 39
imp 13438 1883
imp 13439 39
imp 13440 39
all 13441
imp 13442 39
imp 13443 39
imp 1836 13444
imp 1832 13445
all 13446
= 1908 1547
imp 13448 39
all 13449
imp 13450 39
= 1920 5735
imp 13452 39
all 13453
imp 13454 39
imp 1942 9023
all 13456
* 1986 5154
s 13458
= 827 13459
imp 13460 39
all 13461
imp 13462 39
* 1 13459
+ 13464 382
= 1547 13465
imp 13466 39
all 13467
imp 13468 39
imp 13469 39
imp 13463 13470
imp 13471 39
imp 13472 875
imp 13473 39
imp 13474 39
all 13475
imp 13476 39
imp 13477 39
all 13478
imp 13479 39
= 2025 1547
imp 13481 39
all 13482
imp 13483 39
imp 13484 2034
imp 13485 39
imp 13486 39
imp 2024 13487
imp 13488 39
* 2043 12945
s 13490
= 827 13491
imp 13492 39
all 13493
imp 13494 39
v n41
* 1 13491
+ 13497 382
= 13496 13498
imp 13499 39
all 13500
imp 13501 39
imp 13502 39
imp 13495 13503
imp 13504 39
imp 13505 2077
imp 13506 39
imp 13507 39
all 13508
imp 13509 39
imp 13510 39
all 13511
imp 13512 39
imp 13505 984
imp 13514 39
imp 13515 39
all 13516
imp 13517 39
imp 13518 39
all 13519
imp 13520 39
imp 13521 2110
imp 13522 39
imp 13523 39
imp 13513 13524
imp 13525 39
imp 13526 39
imp 2042 13527
imp 13528 39
imp 13529 39
all 13530
imp 13531 39
imp 13532 39
all 13533
imp 13534 39
imp 13535 39
all 13536
imp 13537 39
imp 13538 39
all 13539
imp 13540 39
imp 13541 39
all 13542
imp 13543 39
imp 13544 39
all 13545
imp 13546 39
imp 13547 39
all 13548
imp 13549 39
imp 13550 39
all 13551
imp 13552 39
imp 13553 39
all 13554
imp 13555 39
imp 13556 39
all 13557
imp 13558 39
imp 13559 39
all 13560
imp 13561 39
imp 13562 39
all 13563
imp 13564 39
imp 13565 39
all 13566
imp 13567 39
imp 13489 13568
imp 13489 39
* 84 5154
s 13571
= 827 13572
imp 13573 39
all 13574
imp 13575 39
* 1 13572
+ 13577 382
= 1547 13578
imp 13579 39
all 13580
imp 13581 39
imp 13582 39
imp 13576 13583
imp 13584 39
imp 13585 875
imp 13586 39
imp 13587 39
all 13588
imp 13589 39
imp 13590 39
all 13591
imp 13592 39
imp 13593 2217
imp 13594 39
imp 13570 13595
imp 13596 39
imp 13569 13597
imp 13598 39
= 2224 11517
imp 13600 39
all 13601
imp 13602 39
= 1934 12131
imp 13604 39
all 13605
imp 13606 39
= 310 10443
imp 13608 39
all 13609
imp 13610 39
imp 13611 1965
imp 1957 13612
imp 2242 13613
all 13614
* 729 8846
s 13616
= 827 13617
imp 13618 39
all 13619
imp 13620 39
* 1 13617
+ 13622 382
= 9659 13623
imp 13624 39
all 13625
imp 13626 39
imp 13627 39
imp 13621 13628
imp 13629 39
imp 13630 875
imp 13631 39
imp 13632 39
all 13633
imp 13634 39
imp 13635 39
all 13636
imp 13637 39
imp 13638 2440
imp 2268 13639
imp 2256 13640
imp 13615 13641
imp 13607 13642
imp 1933 13643
imp 2233 13644
imp 13603 13645
all 13646
all 13647
all 13648
all 13649
all 13650
all 13651
all 13652
imp 13653 2541
imp 13599 13654
imp 13480 13655
imp 1985 13656
imp 1973 13657
imp 13457 13658
imp 9013 13659
imp 1933 13660
imp 1929 13661
imp 13455 13662
imp 1918 13663
imp 13451 13664
imp 1907 13665
imp 13447 13666
imp 13424 13667
imp 1761 13668
imp 1757 13669
imp 11926 13670
imp 13405 13671
imp 2578 13672
all 13673
all 13674
all 13675
all 13676
all 13677
all 13678
all 13679
all 13680
all 13681
all 13682
= 1649 81
* 5 12945
s 13685
+ 13686 1
= 13687 134
imp 13688 39
all 13689
imp 13690 39
+ 139 13685
= 95 13692
imp 13693 39
all 13694
imp 13695 39
imp 13696 39
imp 13691 13697
imp 13698 39
imp 104 13699
imp 127 13700
all 13701
all 13702
imp 13703 171
imp 13704 39
imp 13705 39
imp 122 13706
imp 13707 39
imp 13708 39
all 13709
imp 13710 39
imp 13711 39
all 13712
imp 13713 39
imp 13714 218
imp 13715 39
imp 13716 39
all 13717
imp 13718 39
imp 13719 39
all 13720
imp 13721 39
imp 104 13722
imp 10906 13723
all 13724
all 13725
imp 13726 39
imp 13684 13727
imp 13728 39
imp 13729 39
all 13730
imp 13731 39
imp 13732 39
all 13733
imp 13734 39
+ 5255 1
* 105 1649
s 13737
= 13736 13738
imp 13739 39
all 13740
imp 13741 39
* 1 13738
+ 13743 2243
= 5154 13744
imp 13745 39
all 13746
imp 13747 39
imp 13748 39
imp 13742 13749
imp 13750 39
= 256 6164
imp 13752 39
all 13753
imp 13754 39
* 255 2044
s 13756
= 72 13757
imp 13758 39
all 13759
imp 13760 39
* 1 13757
+ 13762 17
= 2051 13763
imp 13764 39
all 13765
imp 13766 39
imp 13767 39
imp 13761 13768
imp 13769 39
* 277 2044
s 13771
= 7 13772
imp 13773 39
all 13774
imp 13775 39
* 1 13772
+ 13777 5
= 2051 13778
imp 13779 39
all 13780
imp 13781 39
imp 13782 39
imp 13776 13783
imp 13784 39
s 11743
= 72 13786
imp 13787 39
all 13788
imp 13789 39
= 324 11743
imp 13791 39
all 13792
imp 13793 39
imp 13794 333
imp 13795 39
imp 13796 39
imp 323 13797
imp 13798 39
imp 13799 483
imp 13799 39
imp 13801 534
imp 13802 39
imp 13800 13803
imp 13804 39
imp 104 13805
imp 13790 13806
all 13807
all 13808
imp 13809 39
imp 297 13810
imp 13811 39
imp 13812 39
imp 296 13813
imp 13814 39
imp 13815 39
all 13816
imp 13817 39
imp 13818 39
all 13819
imp 13820 39
imp 13821 39
all 13822
imp 13823 39
imp 13824 39
all 13825
imp 13826 39
imp 13785 13827
imp 13770 13828
imp 13755 13829
all 13830
all 13831
all 13832
* 5986 1649
s 13834
= 1698 13835
imp 13836 39
all 13837
imp 13838 39
* 1 13835
+ 13840 341
= 5154 13841
imp 13842 39
all 13843
imp 13844 39
imp 13845 39
imp 13839 13846
imp 13847 39
imp 10906 584
all 13849
all 13850
imp 13851 39
imp 1714 13852
imp 13853 39
imp 13854 39
all 13855
imp 13856 39
imp 13857 39
all 13858
imp 13859 39
imp 13860 39
imp 13848 13861
imp 13862 39
imp 13863 39
imp 13833 13864
imp 13865 39
imp 13866 39
imp 13751 13867
imp 13868 39
imp 13869 39
imp 13735 13870
imp 13871 39
imp 1765 10817
all 13873
all 13874
imp 13875 1801
imp 13876 39
imp 13877 39
imp 122 13878
imp 13879 39
imp 13880 39
all 13881
imp 13882 39
imp 13883 39
all 13884
imp 13885 39
imp 13886 1824
imp 13887 39
imp 13888 39
all 13889
imp 13890 39
imp 1840 11432
all 13892
all 13893
imp 13894 1066
imp 13895 39
imp 13896 39
imp 122 13897
imp 13898 39
imp 13899 39
all 13900
imp 13901 39
imp 13902 39
all 13903
imp 13904 39
imp 13905 1883
imp 13906 39
imp 13907 39
all 13908
imp 13909 39
imp 13910 39
imp 1836 13911
imp 1832 13912
all 13913
= 1908 2044
imp 13915 39
all 13916
imp 13917 39
= 1920 5986
imp 13919 39
all 13920
imp 13921 39
imp 1942 9829
all 13923
* 1986 1547
s 13925
= 827 13926
imp 13927 39
all 13928
imp 13929 39
* 1 13926
+ 13931 382
= 2044 13932
imp 13933 39
all 13934
imp 13935 39
imp 13936 39
imp 13930 13937
imp 13938 39
imp 13939 875
imp 13940 39
imp 13941 39
all 13942
imp 13943 39
imp 13944 39
all 13945
imp 13946 39
= 2025 2044
imp 13948 39
all 13949
imp 13950 39
imp 13951 2034
imp 13952 39
imp 13953 39
imp 2024 13954
imp 13955 39
* 2043 13496
s 13957
= 827 13958
imp 13959 39
all 13960
imp 13961 39
v n42
* 1 13958
+ 13964 382
= 13963 13965
imp 13966 39
all 13967
imp 13968 39
imp 13969 39
imp 13962 13970
imp 13971 39
imp 13972 2077
imp 13973 39
imp 13974 39
all 13975
imp 13976 39
imp 13977 39
all 13978
imp 13979 39
imp 13972 984
imp 13981 39
imp 13982 39
all 13983
imp 13984 39
imp 13985 39
all 13986
imp 13987 39
imp 13988 2110
imp 13989 39
imp 13990 39
imp 13980 13991
imp 13992 39
imp 13993 39
imp 2042 13994
imp 13995 39
imp 13996 39
all 13997
imp 13998 39
imp 13999 39
all 14000
imp 14001 39
imp 14002 39
all 14003
imp 14004 39
imp 14005 39
all 14006
imp 14007 39
imp 14008 39
all 14009
imp 14010 39
imp 14011 39
all 14012
imp 14013 39
imp 14014 39
all 14015
imp 14016 39
imp 14017 39
all 14018
imp 14019 39
imp 14020 39
all 14021
imp 14022 39
imp 14023 39
all 14024
imp 14025 39
imp 14026 39
all 14027
imp 14028 39
imp 14029 39
all 14030
imp 14031 39
imp 14032 39
all 14033
imp 14034 39
imp 13956 14035
imp 13956 39
* 84 1547
s 14038
= 827 14039
imp 14040 39
all 14041
imp 14042 39
* 1 14039
+ 14044 382
= 2044 14045
imp 14046 39
all 14047
imp 14048 39
imp 14049 39
imp 14043 14050
imp 14051 39
imp 14052 875
imp 14053 39
imp 14054 39
all 14055
imp 14056 39
imp 14057 39
all 14058
imp 14059 39
imp 14060 2217
imp 14061 39
imp 14037 14062
imp 14063 39
imp 14036 14064
imp 14065 39
= 2224 12131
imp 14067 39
all 14068
imp 14069 39
= 1934 12745
imp 14071 39
all 14072
imp 14073 39
= 310 11163
imp 14075 39
all 14076
imp 14077 39
imp 14078 1965
imp 1957 14079
imp 2242 14080
all 14081
* 729 9659
s 14083
= 827 14084
imp 14085 39
all 14086
imp 14087 39
* 1 14084
+ 14089 382
= 10443 14090
imp 14091 39
all 14092
imp 14093 39
imp 14094 39
imp 14088 14095
imp 14096 39
imp 14097 875
imp 14098 39
imp 14099 39
all 14100
imp 14101 39
imp 14102 39
all 14103
imp 14104 39
imp 14105 2440
imp 2268 14106
imp 2256 14107
imp 14082 14108
imp 14074 14109
imp 1933 14110
imp 2233 14111
imp 14070 14112
all 14113
all 14114
all 14115
all 14116
all 14117
all 14118
all 14119
imp 14120 2541
imp 14066 14121
imp 13947 14122
imp 1985 14123
imp 1973 14124
imp 13924 14125
imp 9819 14126
imp 1933 14127
imp 1929 14128
imp 13922 14129
imp 1918 14130
imp 13918 14131
imp 1907 14132
imp 13914 14133
imp 13891 14134
imp 1761 14135
imp 1757 14136
imp 12540 14137
imp 13872 14138
imp 2578 14139
all 14140
all 14141
all 14142
all 14143
all 14144
all 14145
all 14146
all 14147
all 14148
all 14149
all 14150
* 5 13496
s 14152
+ 14153 1
= 14154 134
imp 14155 39
all 14156
imp 14157 39
+ 139 14152
= 95 14159
imp 14160 39
all 14161
imp 14162 39
imp 14163 39
imp 14158 14164
imp 14165 39
imp 104 14166
imp 127 14167
all 14168
all 14169
imp 14170 171
imp 14171 39
imp 14172 39
imp 122 14173
imp 14174 39
imp 14175 39
all 14176
imp 14177 39
imp 14178 39
all 14179
imp 14180 39
imp 14181 218
imp 14182 39
imp 14183 39
all 14184
imp 14185 39
imp 14186 39
all 14187
imp 14188 39
imp 104 14189
imp 11521 14190
all 14191
all 14192
imp 14193 39
imp 1542 14194
imp 14195 39
imp 14196 39
all 14197
imp 14198 39
imp 14199 39
all 14200
imp 14201 39
* 105 5154
s 14203
= 1599 14204
imp 14205 39
all 14206
imp 14207 39
* 1 14204
+ 14209 397
= 1547 14210
imp 14211 39
all 14212
imp 14213 39
imp 14214 39
imp 14208 14215
imp 14216 39
= 256 7305
imp 14218 39
all 14219
imp 14220 39
* 255 2051
s 14222
= 72 14223
imp 14224 39
all 14225
imp 14226 39
* 1 14223
+ 14228 17
= 6164 14229
imp 14230 39
all 14231
imp 14232 39
imp 14233 39
imp 14227 14234
imp 14235 39
* 277 2051
s 14237
= 7 14238
imp 14239 39
all 14240
imp 14241 39
* 1 14238
+ 14243 5
= 6164 14244
imp 14245 39
all 14246
imp 14247 39
imp 14248 39
imp 14242 14249
imp 14250 39
s 12361
= 72 14252
imp 14253 39
all 14254
imp 14255 39
= 324 12361
imp 14257 39
all 14258
imp 14259 39
imp 14260 333
imp 14261 39
imp 14262 39
imp 323 14263
imp 14264 39
imp 14265 483
imp 14265 39
imp 14267 534
imp 14268 39
imp 14266 14269
imp 14270 39
imp 104 14271
imp 14256 14272
all 14273
all 14274
imp 14275 39
imp 297 14276
imp 14277 39
imp 14278 39
imp 296 14279
imp 14280 39
imp 14281 39
all 14282
imp 14283 39
imp 14284 39
all 14285
imp 14286 39
imp 14287 39
all 14288
imp 14289 39
imp 14290 39
all 14291
imp 14292 39
imp 14251 14293
imp 14236 14294
imp 14221 14295
all 14296
all 14297
all 14298
* 7755 5154
s 14300
= 1698 14301
imp 14302 39
all 14303
imp 14304 39
* 1 14301
+ 14306 341
= 1547 14307
imp 14308 39
all 14309
imp 14310 39
imp 14311 39
imp 14305 14312
imp 14313 39
imp 11521 584
all 14315
all 14316
imp 14317 39
imp 1714 14318
imp 14319 39
imp 14320 39
all 14321
imp 14322 39
imp 14323 39
all 14324
imp 14325 39
imp 14326 39
imp 14314 14327
imp 14328 39
imp 14329 39
imp 14299 14330
imp 14331 39
imp 14332 39
imp 14217 14333
imp 14334 39
imp 14335 39
imp 14202 14336
imp 14337 39
imp 1765 11432
all 14339
all 14340
imp 14341 1801
imp 14342 39
imp 14343 39
imp 122 14344
imp 14345 39
imp 14346 39
all 14347
imp 14348 39
imp 14349 39
all 14350
imp 14351 39
imp 14352 1824
imp 14353 39
imp 14354 39
all 14355
imp 14356 39
imp 1840 12046
all 14358
all 14359
imp 14360 1066
imp 14361 39
imp 14362 39
imp 122 14363
imp 14364 39
imp 14365 39
all 14366
imp 14367 39
imp 14368 39
all 14369
imp 14370 39
imp 14371 1883
imp 14372 39
imp 14373 39
all 14374
imp 14375 39
imp 14376 39
imp 1836 14377
imp 1832 14378
all 14379
= 1908 2051
imp 14381 39
all 14382
imp 14383 39
= 1920 7755
imp 14385 39
all 14386
imp 14387 39
imp 1942 10585
all 14389
* 1986 2044
s 14391
= 827 14392
imp 14393 39
all 14394
imp 14395 39
* 1 14392
+ 14397 382
= 2051 14398
imp 14399 39
all 14400
imp 14401 39
imp 14402 39
imp 14396 14403
imp 14404 39
imp 14405 875
imp 14406 39
imp 14407 39
all 14408
imp 14409 39
imp 14410 39
all 14411
imp 14412 39
= 2025 2051
imp 14414 39
all 14415
imp 14416 39
imp 14417 2034
imp 14418 39
imp 14419 39
imp 2024 14420
imp 14421 39
* 2043 13963
s 14423
= 827 14424
imp 14425 39
all 14426
imp 14427 39
v n43
* 1 14424
+ 14430 382
= 14429 14431
imp 14432 39
all 14433
imp 14434 39
imp 14435 39
imp 14428 14436
imp 14437 39
imp 14438 2077
imp 14439 39
imp 14440 39
all 14441
imp 14442 39
imp 14443 39
all 14444
imp 14445 39
imp 14438 984
imp 14447 39
imp 14448 39
all 14449
imp 14450 39
imp 14451 39
all 14452
imp 14453 39
imp 14454 2110
imp 14455 39
imp 14456 39
imp 14446 14457
imp 14458 39
imp 14459 39
imp 2042 14460
imp 14461 39
imp 14462 39
all 14463
imp 14464 39
imp 14465 39
all 14466
imp 14467 39
imp 14468 39
all 14469
imp 14470 39
imp 14471 39
all 14472
imp 14473 39
imp 14474 39
all 14475
imp 14476 39
imp 14477 39
all 14478
imp 14479 39
imp 14480 39
all 14481
imp 14482 39
imp 14483 39
all 14484
imp 14485 39
imp 14486 39
all 14487
imp 14488 39
imp 14489 39
all 14490
imp 14491 39
imp 14492 39
all 14493
imp 14494 39
imp 14495 39
all 14496
imp 14497 39
imp 14498 39
all 14499
imp 14500 39
imp 14422 14501
imp 14422 39
* 84 2044
s 14504
= 827 14505
imp 14506 39
all 14507
imp 14508 39
* 1 14505
+ 14510 382
= 2051 14511
imp 14512 39
all 14513
imp 14514 39
imp 14515 39
imp 14509 14516
imp 14517 39
imp 14518 875
imp 14519 39
imp 14520 39
all 14521
imp 14522 39
imp 14523 39
all 14524
imp 14525 39
imp 14526 2217
imp 14527 39
imp 14503 14528
imp 14529 39
imp 14502 14530
imp 14531 39
= 2224 12745
imp 14533 39
all 14534
imp 14535 39
= 1934 13319
imp 14537 39
all 14538
imp 14539 39
= 310 11743
imp 14541 39
all 14542
imp 14543 39
imp 14544 1965
imp 1957 14545
imp 2242 14546
all 14547
* 729 10443
s 14549
= 827 14550
imp 14551 39
all 14552
imp 14553 39
* 1 14550
+ 14555 382
= 11163 14556
imp 14557 39
all 14558
imp 14559 39
imp 14560 39
imp 14554 14561
imp 14562 39
imp 14563 875
imp 14564 39
imp 14565 39
all 14566
imp 14567 39
imp 14568 39
all 14569
imp 14570 39
imp 14571 2440
imp 2268 14572
imp 2256 14573
imp 14548 14574
imp 14540 14575
imp 1933 14576
imp 2233 14577
imp 14536 14578
all 14579
all 14580
all 14581
all 14582
all 14583
all 14584
all 14585
imp 14586 2541
imp 14532 14587
imp 14413 14588
imp 1985 14589
imp 1973 14590
imp 14390 14591
imp 10575 14592
imp 1933 14593
imp 1929 14594
imp 14388 14595
imp 1918 14596
imp 14384 14597
imp 1907 14598
imp 14380 14599
imp 14357 14600
imp 1761 14601
imp 1757 14602
imp 13113 14603
imp 14338 14604
imp 2578 14605
all 14606
all 14607
all 14608
all 14609
all 14610
all 14611
all 14612
all 14613
all 14614
all 14615
all 14616
all 14617
* 5 13963
s 14619
+ 14620 1
= 14621 134
imp 14622 39
all 14623
imp 14624 39
+ 139 14619
= 95 14626
imp 14627 39
all 14628
imp 14629 39
imp 14630 39
imp 14625 14631
imp 14632 39
imp 104 14633
imp 127 14634
all 14635
all 14636
imp 14637 171
imp 14638 39
imp 14639 39
imp 122 14640
imp 14641 39
imp 14642 39
all 14643
imp 14644 39
imp 14645 39
all 14646
imp 14647 39
imp 14648 218
imp 14649 39
imp 14650 39
all 14651
imp 14652 39
imp 14653 39
all 14654
imp 14655 39
imp 104 14656
imp 12135 14657
all 14658
all 14659
imp 14660 39
imp 1542 14661
imp 14662 39
imp 14663 39
all 14664
imp 14665 39
imp 14666 39
all 14667
imp 14668 39
= 2044 1607
imp 14670 39
all 14671
imp 14672 39
imp 14673 39
imp 1605 14674
imp 14675 39
= 256 8051
imp 14677 39
all 14678
imp 14679 39
= 7305 1626
imp 14681 39
all 14682
imp 14683 39
imp 14684 39
imp 1624 14685
imp 14686 39
= 7305 1641
imp 14688 39
all 14689
imp 14690 39
imp 14691 39
imp 1639 14692
imp 14693 39
s 12945
= 72 14695
imp 14696 39
all 14697
imp 14698 39
= 324 12945
imp 14700 39
all 14701
imp 14702 39
imp 14703 333
imp 14704 39
imp 14705 39
imp 323 14706
imp 14707 39
imp 14708 483
imp 14708 39
imp 14710 534
imp 14711 39
imp 14709 14712
imp 14713 39
imp 104 14714
imp 14699 14715
all 14716
all 14717
imp 14718 39
imp 297 14719
imp 14720 39
imp 14721 39
imp 296 14722
imp 14723 39
imp 14724 39
all 14725
imp 14726 39
imp 14727 39
all 14728
imp 14729 39
imp 14730 39
all 14731
imp 14732 39
imp 14733 39
all 14734
imp 14735 39
imp 14694 14736
imp 14687 14737
imp 14680 14738
all 14739
all 14740
all 14741
* 8545 343
s 14743
= 1698 14744
imp 14745 39
all 14746
imp 14747 39
* 1 14744
+ 14749 341
= 2044 14750
imp 14751 39
all 14752
imp 14753 39
imp 14754 39
imp 14748 14755
imp 14756 39
imp 12135 584
all 14758
all 14759
imp 14760 39
imp 1714 14761
imp 14762 39
imp 14763 39
all 14764
imp 14765 39
imp 14766 39
all 14767
imp 14768 39
imp 14769 39
imp 14757 14770
imp 14771 39
imp 14772 39
imp 14742 14773
imp 14774 39
imp 14775 39
imp 14676 14776
imp 14777 39
imp 14778 39
imp 14669 14779
imp 14780 39
= 107 7305
imp 14782 39
all 14783
imp 14784 39
imp 1765 12046
all 14786
all 14787
imp 14788 1801
imp 14789 39
imp 14790 39
imp 122 14791
imp 14792 39
imp 14793 39
all 14794
imp 14795 39
imp 14796 39
all 14797
imp 14798 39
imp 14799 1824
imp 14800 39
imp 14801 39
all 14802
imp 14803 39
imp 1840 12659
all 14805
all 14806
imp 14807 1066
imp 14808 39
imp 14809 39
imp 122 14810
imp 14811 39
imp 14812 39
all 14813
imp 14814 39
imp 14815 39
all 14816
imp 14817 39
imp 14818 1883
imp 14819 39
imp 14820 39
all 14821
imp 14822 39
imp 14823 39
imp 1836 14824
imp 1832 14825
all 14826
= 1908 6164
imp 14828 39
all 14829
imp 14830 39
= 1920 8545
imp 14832 39
all 14833
imp 14834 39
imp 1942 11266
all 14836
= 6164 1994
imp 14838 39
all 14839
imp 14840 39
imp 14841 39
imp 1992 14842
imp 14843 39
imp 14844 875
imp 14845 39
imp 14846 39
all 14847
imp 14848 39
imp 14849 39
all 14850
imp 14851 39
= 2025 6164
imp 14853 39
all 14854
imp 14855 39
imp 14856 2034
imp 14857 39
imp 14858 39
imp 2024 14859
imp 14860 39
v n44
= 14862 2053
imp 14863 39
all 14864
imp 14865 39
imp 14866 39
imp 2050 14867
imp 14868 39
imp 14869 2077
imp 14870 39
imp 14871 39
all 14872
imp 14873 39
imp 14874 39
all 14875
imp 14876 39
imp 14869 984
imp 14878 39
imp 14879 39
all 14880
imp 14881 39
imp 14882 39
all 14883
imp 14884 39
imp 14885 2110
imp 14886 39
imp 14887 39
imp 14877 14888
imp 14889 39
imp 14890 39
imp 2042 14891
imp 14892 39
imp 14893 39
all 14894
imp 14895 39
imp 14896 39
all 14897
imp 14898 39
imp 14899 39
all 14900
imp 14901 39
imp 14902 39
all 14903
imp 14904 39
imp 14905 39
all 14906
imp 14907 39
imp 14908 39
all 14909
imp 14910 39
imp 14911 39
all 14912
imp 14913 39
imp 14914 39
all 14915
imp 14916 39
imp 14917 39
all 14918
imp 14919 39
imp 14920 39
all 14921
imp 14922 39
imp 14923 39
all 14924
imp 14925 39
imp 14926 39
all 14927
imp 14928 39
imp 14929 39
all 14930
imp 14931 39
imp 14861 14932
imp 14861 39
= 6164 2167
imp 14935 39
all 14936
imp 14937 39
imp 14938 39
imp 2165 14939
imp 14940 39
imp 14941 875
imp 14942 39
imp 14943 39
all 14944
imp 14945 39
imp 14946 39
all 14947
imp 14948 39
imp 14949 2217
imp 14950 39
imp 14934 14951
imp 14952 39
imp 14933 14953
imp 14954 39
= 2224 13319
imp 14956 39
all 14957
imp 14958 39
= 1934 13786
imp 14960 39
all 14961
imp 14962 39
= 310 12361
imp 14964 39
all 14965
imp 14966 39
imp 14967 1965
imp 1957 14968
imp 2242 14969
all 14970
= 11743 2276
imp 14972 39
all 14973
imp 14974 39
imp 14975 39
imp 2274 14976
imp 14977 39
imp 14978 875
imp 14979 39
imp 14980 39
all 14981
imp 14982 39
imp 14983 39
all 14984
imp 14985 39
imp 14986 2440
imp 2268 14987
imp 2256 14988
imp 14971 14989
imp 14963 14990
imp 1933 14991
imp 2233 14992
imp 14959 14993
all 14994
all 14995
all 14996
all 14997
all 14998
all 14999
all 15000
imp 15001 2541
imp 14955 15002
imp 14852 15003
imp 1985 15004
imp 1973 15005
imp 14837 15006
imp 11256 15007
imp 1933 15008
imp 1929 15009
imp 14835 15010
imp 1918 15011
imp 14831 15012
imp 1907 15013
imp 14827 15014
imp 14804 15015
imp 1761 15016
imp 1757 15017
imp 14785 15018
imp 14781 15019
imp 2578 15020
all 15021
all 15022
all 15023
all 15024
all 15025
all 15026
all 15027
all 15028
all 15029
all 15030
all 15031
all 15032
all 15033
* 5 14429
s 15035
+ 15036 1
= 15037 134
imp 15038 39
all 15039
imp 15040 39
+ 139 15035
= 95 15042
imp 15043 39
all 15044
imp 15045 39
imp 15046 39
imp 15041 15047
imp 15048 39
imp 104 15049
imp 127 15050
all 15051
all 15052
imp 15053 171
imp 15054 39
imp 15055 39
imp 122 15056
imp 15057 39
imp 15058 39
all 15059
imp 15060 39
imp 15061 39
all 15062
imp 15063 39
imp 15064 218
imp 15065 39
imp 15066 39
all 15067
imp 15068 39
imp 15069 39
all 15070
imp 15071 39
imp 104 15072
imp 12749 15073
all 15074
all 15075
imp 15076 39
imp 1542 15077
imp 15078 39
imp 15079 39
all 15080
imp 15081 39
imp 15082 39
all 15083
imp 15084 39
= 256 8846
imp 15086 39
all 15087
imp 15088 39
s 13496
= 72 15090
imp 15091 39
all 15092
imp 15093 39
= 324 13496
imp 15095 39
all 15096
imp 15097 39
imp 15098 333
imp 15099 39
imp 15100 39
imp 323 15101
imp 15102 39
imp 15103 483
imp 15103 39
imp 15105 534
imp 15106 39
imp 15104 15107
imp 15108 39
imp 104 15109
imp 15094 15110
all 15111
all 15112
imp 15113 39
imp 297 15114
imp 15115 39
imp 15116 39
imp 296 15117
imp 15118 39
imp 15119 39
all 15120
imp 15121 39
imp 15122 39
all 15123
imp 15124 39
imp 15125 39
all 15126
imp 15127 39
imp 15128 39
all 15129
imp 15130 39
imp 1648 15131
imp 1633 15132
imp 15089 15133
all 15134
all 15135
all 15136
* 9359 343
s 15138
= 1698 15139
imp 15140 39
all 15141
imp 15142 39
* 1 15139
+ 15144 341
= 298 15145
imp 15146 39
all 15147
imp 15148 39
imp 15149 39
imp 15143 15150
imp 15151 39
imp 12749 584
all 15153
all 15154
imp 15155 39
imp 1714 15156
imp 15157 39
imp 15158 39
all 15159
imp 15160 39
imp 15161 39
all 15162
imp 15163 39
imp 15164 39
imp 15152 15165
imp 15166 39
imp 15167 39
imp 15137 15168
imp 15169 39
imp 15170 39
imp 1614 15171
imp 15172 39
imp 15173 39
imp 15085 15174
imp 15175 39
= 107 8051
imp 15177 39
all 15178
imp 15179 39
imp 1765 12659
all 15181
all 15182
imp 15183 1801
imp 15184 39
imp 15185 39
imp 122 15186
imp 15187 39
imp 15188 39
all 15189
imp 15190 39
imp 15191 39
all 15192
imp 15193 39
imp 15194 1824
imp 15195 39
imp 15196 39
all 15197
imp 15198 39
imp 1840 13233
all 15200
all 15201
imp 15202 1066
imp 15203 39
imp 15204 39
imp 122 15205
imp 15206 39
imp 15207 39
all 15208
imp 15209 39
imp 15210 39
all 15211
imp 15212 39
imp 15213 1883
imp 15214 39
imp 15215 39
all 15216
imp 15217 39
imp 15218 39
imp 1836 15219
imp 1832 15220
all 15221
= 1908 7305
imp 15223 39
all 15224
imp 15225 39
= 1920 9359
imp 15227 39
all 15228
imp 15229 39
imp 1942 11864
all 15231
= 2025 7305
imp 15233 39
all 15234
imp 15235 39
imp 15236 2034
imp 15237 39
imp 15238 39
imp 2024 15239
imp 15240 39
imp 15241 2157
imp 15241 39
imp 15243 2219
imp 15244 39
imp 15242 15245
imp 15246 39
= 2224 13786
imp 15248 39
all 15249
imp 15250 39
= 1934 14252
imp 15252 39
all 15253
imp 15254 39
= 310 12945
imp 15256 39
all 15257
imp 15258 39
imp 15259 1965
imp 1957 15260
imp 2242 15261
all 15262
imp 15263 2443
imp 15255 15264
imp 1933 15265
imp 2233 15266
imp 15251 15267
all 15268
all 15269
all 15270
all 15271
all 15272
all 15273
all 15274
imp 15275 2541
imp 15247 15276
imp 2009 15277
imp 1985 15278
imp 1973 15279
imp 15232 15280
imp 11858 15281
imp 1933 15282
imp 1929 15283
imp 15230 15284
imp 1918 15285
imp 15226 15286
imp 1907 15287
imp 15222 15288
imp 15199 15289
imp 1761 15290
imp 1757 15291
imp 15180 15292
imp 15176 15293
imp 2578 15294
all 15295
all 15296
all 15297
all 15298
all 15299
all 15300
all 15301
all 15302
all 15303
all 15304
all 15305
all 15306
all 15307
all 15308
* 5 14862
s 15310
+ 15311 1
= 15312 134
imp 15313 39
all 15314
imp 15315 39
+ 139 15310
= 95 15317
imp 15318 39
all 15319
imp 15320 39
imp 15321 39
imp 15316 15322
imp 15323 39
imp 104 15324
imp 127 15325
all 15326
all 15327
imp 15328 171
imp 15329 39
imp 15330 39
imp 122 15331
imp 15332 39
imp 15333 39
all 15334
imp 15335 39
imp 15336 39
all 15337
imp 15338 39
imp 15339 218
imp 15340 39
imp 15341 39
all 15342
imp 15343 39
imp 15344 39
all 15345
imp 15346 39
imp 104 15347
imp 13323 15348
all 15349
all 15350
imp 15351 39
imp 1542 15352
imp 15353 39
imp 15354 39
all 15355
imp 15356 39
imp 15357 39
all 15358
imp 15359 39
s 13963
= 72 15361
imp 15362 39
all 15363
imp 15364 39
= 324 13963
imp 15366 39
all 15367
imp 15368 39
imp 15369 333
imp 15370 39
imp 15371 39
imp 323 15372
imp 15373 39
imp 15374 483
imp 15374 39
imp 15376 534
imp 15377 39
imp 15375 15378
imp 15379 39
imp 104 15380
imp 15365 15381
all 15382
all 15383
imp 15384 39
imp 297 15385
imp 15386 39
imp 15387 39
imp 296 15388
imp 15389 39
imp 15390 39
all 15391
imp 15392 39
imp 15393 39
all 15394
imp 15395 39
imp 15396 39
all 15397
imp 15398 39
imp 15399 39
all 15400
imp 15401 39
imp 1648 15402
imp 1633 15403
imp 1618 15404
all 15405
all 15406
all 15407
imp 13323 584
all 15409
all 15410
imp 15411 39
imp 1714 15412
imp 15413 39
imp 15414 39
all 15415
imp 15416 39
imp 15417 39
all 15418
imp 15419 39
imp 15420 39
imp 1713 15421
imp 15422 39
imp 15423 39
imp 15408 15424
imp 15425 39
imp 15426 39
imp 1614 15427
imp 15428 39
imp 15429 39
imp 15360 15430
imp 15431 39
= 107 8846
imp 15433 39
all 15434
imp 15435 39
imp 1765 13233
all 15437
all 15438
imp 15439 1801
imp 15440 39
imp 15441 39
imp 122 15442
imp 15443 39
imp 15444 39
all 15445
imp 15446 39
imp 15447 39
all 15448
imp 15449 39
imp 15450 1824
imp 15451 39
imp 15452 39
all 15453
imp 15454 39
imp 1840 13700
all 15456
all 15457
imp 15458 1066
imp 15459 39
imp 15460 39
imp 122 15461
imp 15462 39
imp 15463 39
all 15464
imp 15465 39
imp 15466 39
all 15467
imp 15468 39
imp 15469 1883
imp 15470 39
imp 15471 39
all 15472
imp 15473 39
imp 15474 39
imp 1836 15475
imp 1832 15476
all 15477
= 1908 8051
imp 15479 39
all 15480
imp 15481 39
imp 1942 12478
all 15483
= 2025 8051
imp 15485 39
all 15486
imp 15487 39
imp 15488 2034
imp 15489 39
imp 15490 39
imp 2024 15491
imp 15492 39
imp 15493 2157
imp 15493 39
imp 15495 2219
imp 15496 39
imp 15494 15497
imp 15498 39
= 1934 14695
imp 15500 39
all 15501
imp 15502 39
= 310 13496
imp 15504 39
all 15505
imp 15506 39
imp 15507 1965
imp 1957 15508
imp 2242 15509
all 15510
imp 15511 2443
imp 15503 15512
imp 1933 15513
imp 2233 15514
imp 2228 15515
all 15516
all 15517
all 15518
all 15519
all 15520
all 15521
all 15522
imp 15523 2541
imp 15499 15524
imp 2009 15525
imp 1985 15526
imp 1973 15527
imp 15484 15528
imp 12472 15529
imp 1933 15530
imp 1929 15531
imp 1924 15532
imp 1918 15533
imp 15482 15534
imp 1907 15535
imp 15478 15536
imp 15455 15537
imp 1761 15538
imp 1757 15539
imp 15436 15540
imp 15432 15541
imp 2578 15542
all 15543
all 15544
all 15545
all 15546
all 15547
all 15548
all 15549
all 15550
all 15551
all 15552
all 15553
all 15554
all 15555
all 15556
all 15557
v n45
* 5 15559
s 15560
+ 15561 1
= 15562 134
imp 15563 39
all 15564
imp 15565 39
+ 139 15560
= 95 15567
imp 15568 39
all 15569
imp 15570 39
imp 15571 39
imp 15566 15572
imp 15573 39
imp 104 15574
imp 127 15575
all 15576
all 15577
imp 15578 171
imp 15579 39
imp 15580 39
imp 122 15581
imp 15582 39
imp 15583 39
all 15584
imp 15585 39
imp 15586 39
all 15587
imp 15588 39
imp 15589 218
imp 15590 39
imp 15591 39
all 15592
imp 15593 39
imp 15594 39
all 15595
imp 15596 39
imp 104 15597
imp 1546 15598
all 15599
all 15600
imp 15601 39
imp 1542 15602
imp 15603 39
imp 15604 39
all 15605
imp 15606 39
imp 15607 39
all 15608
imp 15609 39
imp 15610 1736
imp 15611 39
= 107 9659
imp 15613 39
all 15614
imp 15615 39
imp 1765 13700
all 15617
all 15618
imp 15619 1801
imp 15620 39
imp 15621 39
imp 122 15622
imp 15623 39
imp 15624 39
all 15625
imp 15626 39
imp 15627 39
all 15628
imp 15629 39
imp 15630 1824
imp 15631 39
imp 15632 39
all 15633
imp 15634 39
imp 1840 14167
all 15636
all 15637
imp 15638 1066
imp 15639 39
imp 15640 39
imp 122 15641
imp 15642 39
imp 15643 39
all 15644
imp 15645 39
imp 15646 39
all 15647
imp 15648 39
imp 15649 1883
imp 15650 39
imp 15651 39
all 15652
imp 15653 39
imp 15654 39
imp 1836 15655
imp 1832 15656
all 15657
imp 15658 2554
imp 15635 15659
imp 1761 15660
imp 1757 15661
imp 15616 15662
imp 15612 15663
imp 2578 15664
all 15665
all 15666
all 15667
all 15668
all 15669
all 15670
all 15671
all 15672
all 15673
all 15674
all 15675
all 15676
all 15677
all 15678
all 15679
all 15680
spec 2596 128 6264
spec 15681 914 15682
spec 15558 298 15683
spec 15309 343 15684
spec 15034 397 15685
spec 14618 341 15686
spec 14151 345 15687
spec 13683 83 15688
spec 13216 304 15689
spec 12642 123 15690
spec 12029 346 15691
spec 11415 154 15692
spec 10800 261 15693
spec 10063 95 15694
spec 9257 46 15695
spec 8443 17 15696
spec 7692 5 15697
spec 6992 1 15698
mp 2578 15699 6264
mp 1738 15700 6264
mp 1742 15701 6264
mp 1757 15702 6264
mp 1761 15703 6264
mp 1829 15704 6264
mp 1892 15705 6264
mp 1907 15706 6264
mp 1912 15707 6264
mp 1918 15708 6264
mp 1924 15709 6264
mp 1929 15710 6264
mp 1933 15711 6264
mp 1938 15712 6264
mp 1969 15713 6264
mp 1973 15714 6264
mp 1985 15715 6264
mp 2009 15716 6264
mp 2223 15717 6264
mp 2455 15718 6264
mp 2457 15719 6264
mp 2540 6264 15720
intro 15721
imp 6925 6971
imp 6775 15723
imp 6587 15724
imp 6530 15725
imp 6521 15726
imp 6517 15727
imp 3874 15728
imp 6505 15729
imp 6501 15730
imp 6497 15731
imp 6491 15732
imp 6486 15733
imp 6482 15734
imp 6467 15735
imp 6443 15736
imp 6404 15737
imp 6400 15738
imp 5825 15739
imp 6389 15740
imp 2634 15741
imp 7621 7670
imp 7470 15743
imp 7266 15744
imp 7212 15745
imp 1917 15746
imp 7201 15747
imp 7193 15748
imp 7189 15749
imp 7185 15750
imp 7180 15751
imp 7175 15752
imp 7170 15753
imp 1757 15754
imp 7166 15755
imp 7142 15756
imp 7106 15757
imp 7102 15758
imp 6061 15759
imp 7091 15760
imp 2634 15761
all 15762
imp 8371 8420
imp 8210 15764
imp 8012 15765
imp 7961 15766
imp 6490 15767
imp 7950 15768
imp 7942 15769
imp 1761 15770
imp 7938 15771
imp 7933 15772
imp 7928 15773
imp 7923 15774
imp 6400 15775
imp 7919 15776
imp 7895 15777
imp 7856 15778
imp 7852 15779
imp 2355 15780
imp 7841 15781
imp 2634 15782
all 15783
all 15784
imp 9159 9233
imp 8999 15786
imp 8807 15787
imp 8762 15788
imp 7174 15789
imp 8751 15790
imp 8743 15791
imp 6404 15792
imp 8739 15793
imp 8734 15794
imp 8729 15795
imp 8724 15796
imp 7102 15797
imp 8720 15798
imp 8682 15799
imp 8646 15800
imp 8642 15801
imp 6851 15802
imp 8631 15803
imp 2634 15804
all 15805
all 15806
all 15807
imp 9965 10038
imp 9806 15809
imp 9620 15810
imp 9578 15811
imp 7927 15812
imp 9567 15813
imp 9559 15814
imp 7106 15815
imp 9555 15816
imp 9551 15817
imp 9546 15818
imp 9541 15819
imp 7852 15820
imp 9537 15821
imp 9499 15822
imp 9460 15823
imp 9456 15824
imp 7547 15825
imp 9445 15826
imp 2634 15827
all 15828
all 15829
all 15830
all 15831
imp 10706 10774
imp 10562 15833
imp 10404 15834
imp 10380 15835
imp 8728 15836
imp 10369 15837
imp 10361 15838
imp 7856 15839
imp 10357 15840
imp 10353 15841
imp 10348 15842
imp 10343 15843
imp 8642 15844
imp 10339 15845
imp 10301 15846
imp 10262 15847
imp 10258 15848
imp 8297 15849
imp 10251 15850
imp 2634 15851
all 15852
all 15853
all 15854
all 15855
all 15856
imp 11387 2440
imp 11243 15858
imp 11124 15859
imp 2268 15860
imp 2256 15861
imp 11100 15862
imp 2238 15863
imp 1933 15864
imp 11094 15865
imp 11090 15866
imp 11085 15867
imp 11080 15868
imp 9456 15869
imp 11076 15870
imp 11038 15871
imp 10999 15872
imp 10995 15873
imp 9085 15874
imp 10988 15875
imp 2634 15876
all 15877
all 15878
all 15879
all 15880
all 15881
all 15882
imp 12000 6909
imp 11846 15884
imp 11727 15885
imp 6802 15886
imp 2261 15887
imp 5902 15888
imp 5876 15889
imp 1933 15890
imp 11704 15891
imp 5900 15892
imp 11700 15893
imp 11695 15894
imp 10258 15895
imp 11691 15896
imp 11653 15897
imp 11614 15898
imp 11610 15899
imp 9891 15900
imp 11603 15901
imp 2634 15902
all 15903
all 15904
all 15905
all 15906
all 15907
all 15908
all 15909
imp 2456 7605
imp 12464 15911
imp 12345 15912
imp 12322 15913
imp 1973 15914
imp 6130 15915
imp 6108 15916
imp 1933 15917
imp 1929 15918
imp 12315 15919
imp 12311 15920
imp 12306 15921
imp 1907 15922
imp 12302 15923
imp 12264 15924
imp 12228 15925
imp 12224 15926
imp 10632 15927
imp 12217 15928
imp 2634 15929
all 15930
all 15931
all 15932
all 15933
all 15934
all 15935
all 15936
all 15937
imp 2456 8355
imp 13048 15939
imp 12929 15940
imp 1985 15941
imp 1973 15942
imp 12906 15943
imp 8224 15944
imp 1933 15945
imp 1929 15946
imp 12904 15947
imp 12900 15948
imp 12895 15949
imp 1907 15950
imp 12891 15951
imp 12857 15952
imp 1761 15953
imp 12838 15954
imp 11313 15955
imp 12831 15956
imp 2634 15957
all 15958
all 15959
all 15960
all 15961
all 15962
all 15963
all 15964
all 15965
all 15966
imp 13599 2598
imp 13480 15968
imp 1985 15969
imp 1973 15970
imp 13457 15971
imp 9013 15972
imp 1933 15973
imp 1929 15974
imp 13455 15975
imp 1918 15976
imp 13451 15977
imp 1907 15978
imp 13447 15979
imp 13424 15980
imp 1761 15981
imp 1757 15982
imp 11926 15983
imp 13405 15984
imp 2634 15985
all 15986
all 15987
all 15988
all 15989
all 15990
all 15991
all 15992
all 15993
all 15994
all 15995
imp 14066 2598
imp 13947 15997
imp 1985 15998
imp 1973 15999
imp 13924 16000
imp 9819 16001
imp 1933 16002
imp 1929 16003
imp 13922 16004
imp 1918 16005
imp 13918 16006
imp 1907 16007
imp 13914 16008
imp 13891 16009
imp 1761 16010
imp 1757 16011
imp 12540 16012
imp 13872 16013
imp 2634 16014
all 16015
all 16016
all 16017
all 16018
all 16019
all 16020
all 16021
all 16022
all 16023
all 16024
all 16025
imp 14532 2598
imp 14413 16027
imp 1985 16028
imp 1973 16029
imp 14390 16030
imp 10575 16031
imp 1933 16032
imp 1929 16033
imp 14388 16034
imp 1918 16035
imp 14384 16036
imp 1907 16037
imp 14380 16038
imp 14357 16039
imp 1761 16040
imp 1757 16041
imp 13113 16042
imp 14338 16043
imp 2634 16044
all 16045
all 16046
all 16047
all 16048
all 16049
all 16050
all 16051
all 16052
all 16053
all 16054
all 16055
all 16056
imp 14955 2598
imp 14852 16058
imp 1985 16059
imp 1973 16060
imp 14837 16061
imp 11256 16062
imp 1933 16063
imp 1929 16064
imp 14835 16065
imp 1918 16066
imp 14831 16067
imp 1907 16068
imp 14827 16069
imp 14804 16070
imp 1761 16071
imp 1757 16072
imp 14785 16073
imp 14781 16074
imp 2634 16075
all 16076
all 16077
all 16078
all 16079
all 16080
all 16081
all 16082
all 16083
all 16084
all 16085
all 16086
all 16087
all 16088
imp 15247 2598
imp 2009 16090
imp 1985 16091
imp 1973 16092
imp 15232 16093
imp 11858 16094
imp 1933 16095
imp 1929 16096
imp 15230 16097
imp 1918 16098
imp 15226 16099
imp 1907 16100
imp 15222 16101
imp 15199 16102
imp 1761 16103
imp 1757 16104
imp 15180 16105
imp 15176 16106
imp 2634 16107
all 16108
all 16109
all 16110
all 16111
all 16112
all 16113
all 16114
all 16115
all 16116
all 16117
all 16118
all 16119
all 16120
all 16121
imp 15499 2598
imp 2009 16123
imp 1985 16124
imp 1973 16125
imp 15484 16126
imp 12472 16127
imp 1933 16128
imp 1929 16129
imp 1924 16130
imp 1918 16131
imp 15482 16132
imp 1907 16133
imp 15478 16134
imp 15455 16135
imp 1761 16136
imp 1757 16137
imp 15436 16138
imp 15432 16139
imp 2634 16140
all 16141
all 16142
all 16143
all 16144
all 16145
all 16146
all 16147
all 16148
all 16149
all 16150
all 16151
all 16152
all 16153
all 16154
all 16155
imp 15658 2610
imp 15635 16157
imp 1761 16158
imp 1757 16159
imp 15616 16160
imp 15612 16161
imp 2634 16162
all 16163
all 16164
all 16165
all 16166
all 16167
all 16168
all 16169
all 16170
all 16171
all 16172
all 16173
all 16174
all 16175
all 16176
all 16177
all 16178
spec 2652 128 6264
spec 16179 914 16180
spec 16156 298 16181
spec 16122 343 16182
spec 16089 397 16183
spec 16057 341 16184
spec 16026 345 16185
spec 15996 83 16186
spec 15967 304 16187
spec 15938 123 16188
spec 15910 346 16189
spec 15883 154 16190
spec 15857 261 16191
spec 15832 95 16192
spec 15808 46 16193
spec 15785 17 16194
spec 15763 5 16195
spec 15742 1 16196
mp 2634 16197 6264
mp 1738 16198 6264
mp 1742 16199 6264
mp 1757 16200 6264
mp 1761 16201 6264
mp 1829 16202 6264
mp 1892 16203 6264
mp 1907 16204 6264
mp 1912 16205 6264
mp 1918 16206 6264
mp 1924 16207 6264
mp 1929 16208 6264
mp 1933 16209 6264
mp 1938 16210 6264
mp 1969 16211 6264
mp 1973 16212 6264
mp 1985 16213 6264
mp 2009 16214 6264
mp 2223 16215 6264
mp 2456 16216 6264
mp 2540 6264 16217
intro 16218
mp 2457 15722 16219
intro 16220
dne 16221
intro 16222
= 2976 914
imp 16224 39
all 16225
imp 16226 39
= 4113 128
imp 16228 39
all 16229
imp 16230 39
= 256 6565
imp 16232 39
all 16233
imp 16234 39
+ 6570 46
= 17 16236
imp 16237 39
all 16238
imp 16239 39
imp 16240 39
imp 16235 16241
imp 16242 39
imp 16243 39
imp 6546 16244
imp 16245 39
imp 16246 39
all 16247
imp 16248 39
imp 16249 39
all 16250
imp 16251 39
imp 6645 436
imp 16253 39
imp 16254 39
imp 6637 16255
imp 16256 39
imp 16257 39
imp 6598 16258
imp 16259 39
imp 16260 39
all 16261
imp 16262 39
imp 16263 39
all 16264
imp 16265 39
imp 16266 39
all 16267
imp 16268 39
imp 16269 39
all 16270
imp 16271 39
imp 16272 39
all 16273
imp 16274 39
imp 16275 39
all 16276
imp 16277 39
imp 16278 39
all 16279
imp 16280 39
imp 16281 39
all 16282
imp 16283 39
imp 16284 39
all 16285
imp 16286 39
imp 16287 39
all 16288
imp 16289 39
imp 16290 39
all 16291
imp 16292 39
imp 16293 39
all 16294
imp 16295 39
imp 16296 39
all 16297
imp 16298 39
imp 6597 16299
imp 6726 16244
imp 16301 39
imp 16302 39
all 16303
imp 16304 39
imp 16305 39
all 16306
imp 16307 39
imp 16308 532
imp 16309 39
imp 6711 16310
imp 16311 39
imp 16300 16312
imp 16313 39
imp 16252 16314
imp 3874 16315
imp 16231 16316
imp 6389 16317
imp 1530 16318
= 4556 364
imp 16320 39
all 16321
imp 16322 39
imp 7228 1066
imp 16324 39
imp 16325 39
all 16326
imp 16327 39
imp 16328 39
all 16329
imp 16330 39
= 7282 17
imp 16332 39
all 16333
imp 16334 39
imp 16335 39
imp 7286 16336
imp 16337 39
imp 16338 39
imp 7281 16339
imp 16340 39
= 7297 343
imp 7314 1410
imp 16343 39
imp 16344 39
all 16345
imp 16346 39
imp 16347 39
all 16348
imp 16349 39
imp 7346 436
imp 16351 39
imp 16352 39
imp 16350 16353
imp 16354 39
imp 16355 39
imp 16342 16356
imp 16357 39
imp 16358 39
all 16359
imp 16360 39
imp 16361 39
all 16362
imp 16363 39
imp 16364 39
all 16365
imp 16366 39
imp 16367 39
all 16368
imp 16369 39
imp 16370 39
all 16371
imp 16372 39
imp 16373 39
all 16374
imp 16375 39
imp 16376 39
all 16377
imp 16378 39
imp 16379 39
all 16380
imp 16381 39
imp 16382 39
all 16383
imp 16384 39
imp 16385 39
all 16386
imp 16387 39
imp 16388 39
all 16389
imp 16390 39
imp 16391 39
all 16392
imp 16393 39
imp 16394 39
all 16395
imp 16396 39
imp 16341 16397
imp 16341 39
imp 7424 1066
imp 16400 39
imp 16401 39
all 16402
imp 16403 39
imp 16404 39
all 16405
imp 16406 39
imp 16407 532
imp 16408 39
imp 16399 16409
imp 16410 39
imp 16398 16411
imp 16412 39
imp 16331 16413
imp 2762 16414
imp 16323 16415
imp 7091 16416
imp 1530 16417
all 16418
* 1323 371
s 16420
= 827 16421
imp 16422 39
all 16423
imp 16424 39
* 1 16421
+ 16426 382
= 1130 16427
imp 16428 39
all 16429
imp 16430 39
imp 16431 39
imp 16425 16432
imp 16433 39
imp 16434 1066
imp 16435 39
imp 16436 39
all 16437
imp 16438 39
imp 16439 39
all 16440
imp 16441 39
= 1362 1130
imp 16443 39
all 16444
imp 16445 39
imp 16446 1371
imp 16447 39
imp 16448 39
imp 1361 16449
imp 16450 39
* 1232 7305
s 16452
= 827 16453
imp 16454 39
all 16455
imp 16456 39
* 1 16453
+ 16458 382
= 8051 16459
imp 16460 39
all 16461
imp 16462 39
imp 16463 39
imp 16457 16464
imp 16465 39
imp 16466 1410
imp 16467 39
imp 16468 39
all 16469
imp 16470 39
imp 16471 39
all 16472
imp 16473 39
imp 16466 984
imp 16475 39
imp 16476 39
all 16477
imp 16478 39
imp 16479 39
all 16480
imp 16481 39
imp 16482 436
imp 16483 39
imp 16484 39
imp 16474 16485
imp 16486 39
imp 16487 39
imp 1378 16488
imp 16489 39
imp 16490 39
all 16491
imp 16492 39
imp 16493 39
all 16494
imp 16495 39
imp 16496 39
all 16497
imp 16498 39
imp 16499 39
all 16500
imp 16501 39
imp 16502 39
all 16503
imp 16504 39
imp 16505 39
all 16506
imp 16507 39
imp 16508 39
all 16509
imp 16510 39
imp 16511 39
all 16512
imp 16513 39
imp 16514 39
all 16515
imp 16516 39
imp 16517 39
all 16518
imp 16519 39
imp 16520 39
all 16521
imp 16522 39
imp 16523 39
all 16524
imp 16525 39
imp 16526 39
all 16527
imp 16528 39
imp 16451 16529
imp 16451 39
* 567 371
s 16532
= 827 16533
imp 16534 39
all 16535
imp 16536 39
* 1 16533
+ 16538 382
= 1130 16539
imp 16540 39
all 16541
imp 16542 39
imp 16543 39
imp 16537 16544
imp 16545 39
imp 16546 1066
imp 16547 39
imp 16548 39
all 16549
imp 16550 39
imp 16551 39
all 16552
imp 16553 39
imp 16554 532
imp 16555 39
imp 16531 16556
imp 16557 39
imp 16530 16558
imp 16559 39
imp 16442 16560
imp 3149 16561
imp 1618 16562
imp 7841 16563
imp 1530 16564
all 16565
all 16566
= 153 8594
imp 16568 39
all 16569
imp 16570 39
+ 8599 95
= 371 16572
imp 16573 39
all 16574
imp 16575 39
imp 16576 39
imp 16571 16577
imp 16578 39
imp 583 8611
imp 16580 39
imp 16581 39
all 16582
imp 16583 39
imp 16584 39
all 16585
imp 16586 39
imp 16587 39
imp 16579 16588
imp 16589 39
imp 16590 39
imp 8592 16591
imp 16592 39
imp 16593 39
imp 8510 16594
imp 16595 39
imp 16596 39
imp 8495 16597
imp 16598 39
* 1323 1130
s 16600
= 827 16601
imp 16602 39
all 16603
imp 16604 39
* 1 16601
+ 16606 382
= 339 16607
imp 16608 39
all 16609
imp 16610 39
imp 16611 39
imp 16605 16612
imp 16613 39
imp 16614 1066
imp 16615 39
imp 16616 39
all 16617
imp 16618 39
imp 16619 39
all 16620
imp 16621 39
= 1362 339
imp 16623 39
all 16624
imp 16625 39
imp 16626 1371
imp 16627 39
imp 16628 39
imp 1361 16629
imp 16630 39
* 1232 8051
s 16632
= 827 16633
imp 16634 39
all 16635
imp 16636 39
* 1 16633
+ 16638 382
= 8846 16639
imp 16640 39
all 16641
imp 16642 39
imp 16643 39
imp 16637 16644
imp 16645 39
imp 16646 1410
imp 16647 39
imp 16648 39
all 16649
imp 16650 39
imp 16651 39
all 16652
imp 16653 39
imp 16646 984
imp 16655 39
imp 16656 39
all 16657
imp 16658 39
imp 16659 39
all 16660
imp 16661 39
imp 16662 436
imp 16663 39
imp 16664 39
imp 16654 16665
imp 16666 39
imp 16667 39
imp 1378 16668
imp 16669 39
imp 16670 39
all 16671
imp 16672 39
imp 16673 39
all 16674
imp 16675 39
imp 16676 39
all 16677
imp 16678 39
imp 16679 39
all 16680
imp 16681 39
imp 16682 39
all 16683
imp 16684 39
imp 16685 39
all 16686
imp 16687 39
imp 16688 39
all 16689
imp 16690 39
imp 16691 39
all 16692
imp 16693 39
imp 16694 39
all 16695
imp 16696 39
imp 16697 39
all 16698
imp 16699 39
imp 16700 39
all 16701
imp 16702 39
imp 16703 39
all 16704
imp 16705 39
imp 16706 39
all 16707
imp 16708 39
imp 16631 16709
imp 16631 39
* 567 1130
s 16712
= 827 16713
imp 16714 39
all 16715
imp 16716 39
* 1 16713
+ 16718 382
= 339 16719
imp 16720 39
all 16721
imp 16722 39
imp 16723 39
imp 16717 16724
imp 16725 39
imp 16726 1066
imp 16727 39
imp 16728 39
all 16729
imp 16730 39
imp 16731 39
all 16732
imp 16733 39
imp 16734 532
imp 16735 39
imp 16711 16736
imp 16737 39
imp 16710 16738
imp 16739 39
imp 16622 16740
imp 1546 16741
imp 5734 16742
imp 16599 16743
imp 1530 16744
all 16745
all 16746
all 16747
imp 1125 9301
imp 16749 39
imp 16750 39
all 16751
imp 16752 39
imp 16753 39
all 16754
imp 16755 39
= 1182 9311
imp 16757 39
all 16758
imp 16759 39
+ 9316 261
= 1130 16761
imp 16762 39
all 16763
imp 16764 39
imp 16765 39
imp 16760 16766
imp 16767 39
= 153 9408
imp 16769 39
all 16770
imp 16771 39
+ 9413 95
= 1130 16773
imp 16774 39
all 16775
imp 16776 39
imp 16777 39
imp 16772 16778
imp 16779 39
imp 583 9425
imp 16781 39
imp 16782 39
all 16783
imp 16784 39
imp 16785 39
all 16786
imp 16787 39
imp 16788 39
imp 16780 16789
imp 16790 39
imp 16791 39
imp 9406 16792
imp 16793 39
imp 16794 39
imp 16768 16795
imp 16796 39
imp 16797 39
imp 16756 16798
imp 16799 39
* 1323 339
s 16801
= 827 16802
imp 16803 39
all 16804
imp 16805 39
* 1 16802
+ 16807 382
= 1385 16808
imp 16809 39
all 16810
imp 16811 39
imp 16812 39
imp 16806 16813
imp 16814 39
imp 16815 1066
imp 16816 39
imp 16817 39
all 16818
imp 16819 39
imp 16820 39
all 16821
imp 16822 39
= 1362 1385
imp 16824 39
all 16825
imp 16826 39
imp 16827 1371
imp 16828 39
imp 16829 39
imp 1361 16830
imp 16831 39
* 1232 8846
s 16833
= 827 16834
imp 16835 39
all 16836
imp 16837 39
* 1 16834
+ 16839 382
= 9659 16840
imp 16841 39
all 16842
imp 16843 39
imp 16844 39
imp 16838 16845
imp 16846 39
imp 16847 1410
imp 16848 39
imp 16849 39
all 16850
imp 16851 39
imp 16852 39
all 16853
imp 16854 39
imp 16847 984
imp 16856 39
imp 16857 39
all 16858
imp 16859 39
imp 16860 39
all 16861
imp 16862 39
imp 16863 436
imp 16864 39
imp 16865 39
imp 16855 16866
imp 16867 39
imp 16868 39
imp 1378 16869
imp 16870 39
imp 16871 39
all 16872
imp 16873 39
imp 16874 39
all 16875
imp 16876 39
imp 16877 39
all 16878
imp 16879 39
imp 16880 39
all 16881
imp 16882 39
imp 16883 39
all 16884
imp 16885 39
imp 16886 39
all 16887
imp 16888 39
imp 16889 39
all 16890
imp 16891 39
imp 16892 39
all 16893
imp 16894 39
imp 16895 39
all 16896
imp 16897 39
imp 16898 39
all 16899
imp 16900 39
imp 16901 39
all 16902
imp 16903 39
imp 16904 39
all 16905
imp 16906 39
imp 16907 39
all 16908
imp 16909 39
imp 16832 16910
imp 16832 39
* 567 339
s 16913
= 827 16914
imp 16915 39
all 16916
imp 16917 39
* 1 16914
+ 16919 382
= 1385 16920
imp 16921 39
all 16922
imp 16923 39
imp 16924 39
imp 16918 16925
imp 16926 39
imp 16927 1066
imp 16928 39
imp 16929 39
all 16930
imp 16931 39
imp 16932 39
all 16933
imp 16934 39
imp 16935 532
imp 16936 39
imp 16912 16937
imp 16938 39
imp 16911 16939
imp 16940 39
imp 16823 16941
imp 4166 16942
imp 7020 16943
imp 16800 16944
imp 1530 16945
all 16946
all 16947
all 16948
all 16949
imp 1125 10107
imp 16951 39
imp 16952 39
all 16953
imp 16954 39
imp 16955 39
all 16956
imp 16957 39
= 339 1190
imp 16959 39
all 16960
imp 16961 39
imp 16962 39
imp 1188 16963
imp 16964 39
= 1841 1209
imp 16966 39
all 16967
imp 16968 39
imp 16969 39
imp 1207 16970
imp 16971 39
= 1841 1224
imp 16973 39
all 16974
imp 16975 39
imp 16976 39
imp 1222 16977
imp 16978 39
imp 16979 10206
imp 16972 16980
imp 10134 16981
all 16982
all 16983
all 16984
* 2061 154
s 16986
= 153 16987
imp 16988 39
all 16989
imp 16990 39
* 1 16987
+ 16992 95
= 339 16993
imp 16994 39
all 16995
imp 16996 39
imp 16997 39
imp 16991 16998
imp 16999 39
imp 583 10231
imp 17001 39
imp 17002 39
all 17003
imp 17004 39
imp 17005 39
all 17006
imp 17007 39
imp 17008 39
imp 17000 17009
imp 17010 39
imp 17011 39
imp 16985 17012
imp 17013 39
imp 17014 39
imp 16965 17015
imp 17016 39
imp 17017 39
imp 16958 17018
imp 17019 39
= 1766 1331
imp 17021 39
all 17022
imp 17023 39
imp 17024 39
imp 1329 17025
imp 17026 39
imp 17027 1066
imp 17028 39
imp 17029 39
all 17030
imp 17031 39
imp 17032 39
all 17033
imp 17034 39
= 1362 1766
imp 17036 39
all 17037
imp 17038 39
imp 17039 1371
imp 17040 39
imp 17041 39
imp 1361 17042
imp 17043 39
= 10443 1387
imp 17045 39
all 17046
imp 17047 39
imp 17048 39
imp 1384 17049
imp 17050 39
imp 17051 1410
imp 17052 39
imp 17053 39
all 17054
imp 17055 39
imp 17056 39
all 17057
imp 17058 39
imp 17051 984
imp 17060 39
imp 17061 39
all 17062
imp 17063 39
imp 17064 39
all 17065
imp 17066 39
imp 17067 436
imp 17068 39
imp 17069 39
imp 17059 17070
imp 17071 39
imp 17072 39
imp 1378 17073
imp 17074 39
imp 17075 39
all 17076
imp 17077 39
imp 17078 39
all 17079
imp 17080 39
imp 17081 39
all 17082
imp 17083 39
imp 17084 39
all 17085
imp 17086 39
imp 17087 39
all 17088
imp 17089 39
imp 17090 39
all 17091
imp 17092 39
imp 17093 39
all 17094
imp 17095 39
imp 17096 39
all 17097
imp 17098 39
imp 17099 39
all 17100
imp 17101 39
imp 17102 39
all 17103
imp 17104 39
imp 17105 39
all 17106
imp 17107 39
imp 17108 39
all 17109
imp 17110 39
imp 17111 39
all 17112
imp 17113 39
imp 17044 17114
imp 17044 39
= 1766 1483
imp 17117 39
all 17118
imp 17119 39
imp 17120 39
imp 1481 17121
imp 17122 39
imp 17123 1066
imp 17124 39
imp 17125 39
all 17126
imp 17127 39
imp 17128 39
all 17129
imp 17130 39
imp 17131 532
imp 17132 39
imp 17116 17133
imp 17134 39
imp 17115 17135
imp 17136 39
imp 17035 17137
imp 4609 17138
imp 7724 17139
imp 17020 17140
imp 1530 17141
all 17142
all 17143
all 17144
all 17145
all 17146
imp 1125 10844
imp 17148 39
imp 17149 39
all 17150
imp 17151 39
imp 17152 39
all 17153
imp 17154 39
imp 1231 10943
imp 1216 17156
imp 10871 17157
all 17158
all 17159
all 17160
* 2043 154
s 17162
= 153 17163
imp 17164 39
all 17165
imp 17166 39
* 1 17163
+ 17168 95
= 346 17169
imp 17170 39
all 17171
imp 17172 39
imp 17173 39
imp 17167 17174
imp 17175 39
imp 583 10968
imp 17177 39
imp 17178 39
all 17179
imp 17180 39
imp 17181 39
all 17182
imp 17183 39
imp 17184 39
imp 17176 17185
imp 17186 39
imp 17187 39
imp 17161 17188
imp 17189 39
imp 17190 39
imp 1197 17191
imp 17192 39
imp 17193 39
imp 17155 17194
imp 17195 39
= 1362 1841
imp 17197 39
all 17198
imp 17199 39
imp 17200 1371
imp 17201 39
imp 17202 39
imp 1361 17203
imp 17204 39
imp 17205 1473
imp 17205 39
imp 17207 1500
imp 17208 39
imp 17206 17209
imp 17210 39
imp 1346 17211
imp 4924 17212
imp 8514 17213
imp 17196 17214
imp 1530 17215
all 17216
all 17217
all 17218
all 17219
all 17220
all 17221
imp 1125 11459
imp 17223 39
imp 17224 39
all 17225
imp 17226 39
imp 17227 39
all 17228
imp 17229 39
imp 1231 11558
imp 1216 17231
imp 1201 17232
all 17233
all 17234
all 17235
imp 583 11583
imp 17237 39
imp 17238 39
all 17239
imp 17240 39
imp 17241 39
all 17242
imp 17243 39
imp 17244 39
imp 1294 17245
imp 17246 39
imp 17247 39
imp 17236 17248
imp 17249 39
imp 17250 39
imp 1197 17251
imp 17252 39
imp 17253 39
imp 17230 17254
imp 17255 39
= 1362 2243
imp 17257 39
all 17258
imp 17259 39
imp 17260 1371
imp 17261 39
imp 17262 39
imp 1361 17263
imp 17264 39
imp 17265 1473
imp 17265 39
imp 17267 1500
imp 17268 39
imp 17266 17269
imp 17270 39
imp 1346 17271
imp 5259 17272
imp 260 17273
imp 17256 17274
imp 1530 17275
all 17276
all 17277
all 17278
all 17279
all 17280
all 17281
all 17282
imp 1129 12069
all 17284
all 17285
imp 17286 39
imp 1125 17287
imp 17288 39
imp 17289 39
all 17290
imp 17291 39
imp 17292 39
all 17293
imp 17294 39
imp 17295 1316
imp 17296 39
imp 17297 1507
imp 1530 17298
all 17299
all 17300
all 17301
all 17302
all 17303
all 17304
all 17305
all 17306
spec 1540 128 6264
spec 17307 914 17308
spec 17283 298 17309
spec 17222 343 17310
spec 17147 397 17311
spec 16950 341 17312
spec 16748 345 17313
spec 16567 346 17314
spec 16419 154 17315
spec 16319 512 17316
mp 1530 17317 6264
mp 1738 17318 6264
= 6493 6
imp 17320 39
all 17321
imp 17322 39
= 4113 5
imp 17324 39
all 17325
imp 17326 39
imp 17323 17327
spec 78 777 6264
spec 17328 298 17329
mp 1924 17330 6264
mp 16227 17319 17331
mp 1938 17332 6264
mp 2009 17333 6264
mp 2223 16223 17334
intro 17335
intro 17336
intro 17337
intro 17338
intro 17339
intro 17340
intro 17341
intro 17342
gen 17343
gen 17344
gen 17345
gen 17346
gen 17347
gen 17348
gen 17349
intro 17350
intro 17351
intro 17352
intro 17353
intro 17354
intro 17355
intro 17356
intro 17357
intro 17358
intro 17359
intro 17360
intro 17361
intro 17362
gen 17363
gen 17364
gen 17365
gen 17366
gen 17367
gen 17368
gen 17369
gen 17370
gen 17371
gen 17372
gen 17373
mp 3044 6293 17374
intro 17375
all 15761
all 15782
all 17378
all 15804
all 17380
all 17381
all 15827
all 17383
all 17384
all 17385
all 15851
all 17387
all 17388
all 17389
all 17390
all 15876
all 17392
all 17393
all 17394
all 17395
all 17396
all 15902
all 17398
all 17399
all 17400
all 17401
all 17402
all 17403
all 15929
all 17405
all 17406
all 17407
all 17408
all 17409
all 17410
all 17411
all 15957
all 17413
all 17414
all 17415
all 17416
all 17417
all 17418
all 17419
all 17420
all 15985
all 17422
all 17423
all 17424
all 17425
all 17426
all 17427
all 17428
all 17429
all 17430
all 16014
all 17432
all 17433
all 17434
all 17435
all 17436
all 17437
all 17438
all 17439
all 17440
all 17441
all 16044
all 17443
all 17444
all 17445
all 17446
all 17447
all 17448
all 17449
all 17450
all 17451
all 17452
all 17453
all 16075
all 17455
all 17456
all 17457
all 17458
all 17459
all 17460
all 17461
all 17462
all 17463
all 17464
all 17465
all 17466
all 16107
all 17468
all 17469
all 17470
all 17471
all 17472
all 17473
all 17474
all 17475
all 17476
all 17477
all 17478
all 17479
all 17480
all 16140
all 17482
all 17483
all 17484
all 17485
all 17486
all 17487
all 17488
all 17489
all 17490
all 17491
all 17492
all 17493
all 17494
all 17495
all 16162
all 17497
all 17498
all 17499
all 17500
all 17501
all 17502
all 17503
all 17504
all 17505
all 17506
all 17507
all 17508
all 17509
all 17510
all 17511
spec 2633 128 6264
spec 17512 914 17513
spec 17496 298 17514
spec 17481 343 17515
spec 17467 397 17516
spec 17454 341 17517
spec 17442 345 17518
spec 17431 83 17519
spec 17421 304 17520
spec 17412 123 17521
spec 17404 346 17522
spec 17397 154 17523
spec 17391 261 17524
spec 17386 95 17525
spec 17382 46 17526
spec 17379 17 17527
spec 17377 5 17528
spec 15741 1 17529
intro 17530
gen 17531
gen 17532
gen 17533
gen 17534
gen 17535
gen 17536
gen 17537
gen 17538
gen 17539
gen 17540
gen 17541
gen 17542
gen 17543
gen 17544
gen 17545
gen 17546
gen 17547
gen 17548
mp 2653 17376 17549
intro 17550
all 7690
all 8440
all 17553
all 9253
all 17555
all 17556
all 10058
all 17558
all 17559
all 17560
all 10794
all 17562
all 17563
all 17564
all 17565
all 11408
all 17567
all 17568
all 17569
all 17570
all 17571
all 12021
all 17573
all 17574
all 17575
all 17576
all 17577
all 17578
all 12633
all 17580
all 17581
all 17582
all 17583
all 17584
all 17585
all 17586
all 13206
all 17588
all 17589
all 17590
all 17591
all 17592
all 17593
all 17594
all 17595
all 13672
all 17597
all 17598
all 17599
all 17600
all 17601
all 17602
all 17603
all 17604
all 17605
all 14139
all 17607
all 17608
all 17609
all 17610
all 17611
all 17612
all 17613
all 17614
all 17615
all 17616
all 14605
all 17618
all 17619
all 17620
all 17621
all 17622
all 17623
all 17624
all 17625
all 17626
all 17627
all 17628
all 15020
all 17630
all 17631
all 17632
all 17633
all 17634
all 17635
all 17636
all 17637
all 17638
all 17639
all 17640
all 17641
all 15294
all 17643
all 17644
all 17645
all 17646
all 17647
all 17648
all 17649
all 17650
all 17651
all 17652
all 17653
all 17654
all 17655
all 15542
all 17657
all 17658
all 17659
all 17660
all 17661
all 17662
all 17663
all 17664
all 17665
all 17666
all 17667
all 17668
all 17669
all 17670
all 15664
all 17672
all 17673
all 17674
all 17675
all 17676
all 17677
all 17678
all 17679
all 17680
all 17681
all 17682
all 17683
all 17684
all 17685
all 17686
spec 2577 128 6264
spec 17687 914 17688
spec 17671 298 17689
spec 17656 343 17690
spec 17642 397 17691
spec 17629 341 17692
spec 17617 345 17693
spec 17606 83 17694
spec 17596 304 17695
spec 17587 123 17696
spec 17579 346 17697
spec 17572 154 17698
spec 17566 261 17699
spec 17561 95 17700
spec 17557 46 17701
spec 17554 17 17702
spec 17552 5 17703
spec 6991 1 17704
intro 17705
gen 17706
gen 17707
gen 17708
gen 17709
gen 17710
gen 17711
gen 17712
gen 17713
gen 17714
gen 17715
gen 17716
gen 17717
gen 17718
gen 17719
gen 17720
gen 17721
gen 17722
gen 17723
mp 2597 17551 17724
intro 17725
= 153 304
imp 17727 39
all 17728
imp 17729 39
= 256 84
imp 17731 39
all 17732
imp 17733 39
s 155
* 17735 304
s 17736
= 827 17737
imp 17738 39
all 17739
imp 17740 39
* 1 17737
+ 17742 382
= 83 17743
imp 17744 39
all 17745
imp 17746 39
imp 17747 39
imp 17741 17748
imp 17749 39
imp 17750 2403
imp 17751 39
imp 17752 39
all 17753
imp 17754 39
imp 17755 39
all 17756
imp 17757 39
= 107 152
imp 17759 39
all 17760
imp 17761 39
= 310 567
imp 17763 39
all 17764
imp 17765 39
= 1 152
imp 316 17767
imp 17766 17768
all 17769
imp 17770 39
imp 17762 17771
imp 17772 39
* 152 1
= 17774 83
imp 17775 39
all 17776
imp 17777 39
= 17774 46
imp 17779 39
all 17780
imp 17781 39
imp 17782 39
imp 17778 17783
imp 17784 39
imp 17785 39
imp 17773 17786
imp 17787 39
* 915 341
= 17789 298
* 2758 1385
s 17791
= 827 17792
imp 17793 39
all 17794
imp 17795 39
* 1 17792
+ 17797 382
= 1766 17798
imp 17799 39
all 17800
imp 17801 39
imp 17802 39
imp 17796 17803
imp 17804 39
= 947 9469
imp 17806 39
all 17807
imp 17808 39
+ 9474 945
= 17 17810
imp 17811 39
all 17812
imp 17813 39
imp 17814 39
imp 17809 17815
imp 17816 39
imp 17817 39
imp 17805 17818
imp 17819 39
imp 17820 39
all 17821
imp 17822 39
imp 17823 39
all 17824
imp 17825 39
imp 17805 984
imp 17827 39
imp 17828 39
all 17829
imp 17830 39
imp 17831 39
all 17832
imp 17833 39
imp 17834 436
imp 17835 39
imp 17836 39
imp 17826 17837
imp 17838 39
imp 17839 39
imp 17790 17840
imp 17841 39
imp 17842 39
all 17843
imp 17844 39
imp 17845 39
all 17846
imp 17847 39
imp 17848 39
all 17849
imp 17850 39
imp 17851 39
all 17852
imp 17853 39
imp 17854 39
all 17855
imp 17856 39
imp 17857 39
all 17858
imp 17859 39
imp 17860 39
all 17861
imp 17862 39
imp 17863 39
all 17864
imp 17865 39
imp 17866 39
all 17867
imp 17868 39
imp 17869 39
all 17870
imp 17871 39
imp 17872 39
all 17873
imp 17874 39
imp 17875 39
all 17876
imp 17877 39
imp 17878 39
all 17879
imp 17880 39
imp 17788 17881
imp 17788 39
* 155 304
s 17884
= 827 17885
imp 17886 39
all 17887
imp 17888 39
* 1 17885
+ 17890 382
= 83 17891
imp 17892 39
all 17893
imp 17894 39
imp 17895 39
imp 17889 17896
imp 17897 39
imp 17898 2403
imp 17899 39
imp 17900 39
all 17901
imp 17902 39
imp 17903 39
all 17904
imp 17905 39
imp 17906 532
imp 17907 39
imp 17883 17908
imp 17909 39
imp 17882 17910
imp 17911 39
imp 17758 17912
imp 17734 17913
imp 17730 17914
imp 2844 17915
= 1182 83
imp 17917 39
all 17918
imp 17919 39
= 72 3722
imp 17921 39
all 17922
imp 17923 39
s 777
* 17925 83
s 17926
= 827 17927
imp 17928 39
all 17929
imp 17930 39
* 1 17927
+ 17932 382
= 345 17933
imp 17934 39
all 17935
imp 17936 39
imp 17937 39
imp 17931 17938
imp 17939 39
imp 17940 1066
imp 17941 39
imp 17942 39
all 17943
imp 17944 39
imp 17945 39
all 17946
imp 17947 39
= 107 567
imp 17949 39
all 17950
imp 17951 39
= 310 155
imp 17953 39
all 17954
imp 17955 39
= 1 567
imp 316 17957
imp 17956 17958
all 17959
imp 17960 39
imp 17952 17961
imp 17962 39
* 567 1
= 17964 345
imp 17965 39
all 17966
imp 17967 39
= 17964 17
imp 17969 39
all 17970
imp 17971 39
imp 17972 39
imp 17968 17973
imp 17974 39
imp 17975 39
imp 17963 17976
imp 17977 39
* 729 341
= 17979 343
* 2040 1766
s 17981
= 827 17982
imp 17983 39
all 17984
imp 17985 39
* 1 17982
+ 17987 382
= 1841 17988
imp 17989 39
all 17990
imp 17991 39
imp 17992 39
imp 17986 17993
imp 17994 39
imp 17995 1410
imp 17996 39
imp 17997 39
all 17998
imp 17999 39
imp 18000 39
all 18001
imp 18002 39
imp 17995 984
imp 18004 39
imp 18005 39
all 18006
imp 18007 39
imp 18008 39
all 18009
imp 18010 39
imp 18011 436
imp 18012 39
imp 18013 39
imp 18003 18014
imp 18015 39
imp 18016 39
imp 17980 18017
imp 18018 39
imp 18019 39
all 18020
imp 18021 39
imp 18022 39
all 18023
imp 18024 39
imp 18025 39
all 18026
imp 18027 39
imp 18028 39
all 18029
imp 18030 39
imp 18031 39
all 18032
imp 18033 39
imp 18034 39
all 18035
imp 18036 39
imp 18037 39
all 18038
imp 18039 39
imp 18040 39
all 18041
imp 18042 39
imp 18043 39
all 18044
imp 18045 39
imp 18046 39
all 18047
imp 18048 39
imp 18049 39
all 18050
imp 18051 39
imp 18052 39
all 18053
imp 18054 39
imp 18055 39
all 18056
imp 18057 39
imp 17978 18058
imp 17978 39
* 777 83
s 18061
= 827 18062
imp 18063 39
all 18064
imp 18065 39
* 1 18062
+ 18067 382
= 345 18068
imp 18069 39
all 18070
imp 18071 39
imp 18072 39
imp 18066 18073
imp 18074 39
imp 18075 1066
imp 18076 39
imp 18077 39
all 18078
imp 18079 39
imp 18080 39
all 18081
imp 18082 39
imp 18083 532
imp 18084 39
imp 18060 18085
imp 18086 39
imp 18059 18087
imp 18088 39
imp 17948 18089
imp 17924 18090
imp 17920 18091
imp 3231 18092
all 18093
* 1323 345
s 18095
= 827 18096
imp 18097 39
all 18098
imp 18099 39
* 1 18096
+ 18101 382
= 341 18102
imp 18103 39
all 18104
imp 18105 39
imp 18106 39
imp 18100 18107
imp 18108 39
imp 18109 1066
imp 18110 39
imp 18111 39
all 18112
imp 18113 39
imp 18114 39
all 18115
imp 18116 39
= 1362 341
imp 18118 39
all 18119
imp 18120 39
imp 18121 1371
imp 18122 39
imp 18123 39
imp 1361 18124
imp 18125 39
imp 6817 1410
imp 18127 39
imp 18128 39
all 18129
imp 18130 39
imp 18131 39
all 18132
imp 18133 39
imp 6817 984
imp 18135 39
imp 18136 39
all 18137
imp 18138 39
imp 18139 39
all 18140
imp 18141 39
imp 18142 436
imp 18143 39
imp 18144 39
imp 18134 18145
imp 18146 39
imp 18147 39
imp 1378 18148
imp 18149 39
imp 18150 39
all 18151
imp 18152 39
imp 18153 39
all 18154
imp 18155 39
imp 18156 39
all 18157
imp 18158 39
imp 18159 39
all 18160
imp 18161 39
imp 18162 39
all 18163
imp 18164 39
imp 18165 39
all 18166
imp 18167 39
imp 18168 39
all 18169
imp 18170 39
imp 18171 39
all 18172
imp 18173 39
imp 18174 39
all 18175
imp 18176 39
imp 18177 39
all 18178
imp 18179 39
imp 18180 39
all 18181
imp 18182 39
imp 18183 39
all 18184
imp 18185 39
imp 18186 39
all 18187
imp 18188 39
imp 18126 18189
imp 18126 39
* 567 345
s 18192
= 827 18193
imp 18194 39
all 18195
imp 18196 39
* 1 18193
+ 18198 382
= 341 18199
imp 18200 39
all 18201
imp 18202 39
imp 18203 39
imp 18197 18204
imp 18205 39
imp 18206 1066
imp 18207 39
imp 18208 39
all 18209
imp 18210 39
imp 18211 39
all 18212
imp 18213 39
imp 18214 532
imp 18215 39
imp 18191 18216
imp 18217 39
imp 18190 18218
imp 18219 39
imp 18117 18220
imp 628 18221
imp 1201 18222
imp 3761 18223
all 18224
all 18225
= 153 4211
imp 18227 39
all 18228
imp 18229 39
+ 4216 95
= 345 18231
imp 18232 39
all 18233
imp 18234 39
imp 18235 39
imp 18230 18236
imp 18237 39
imp 583 4228
imp 18239 39
imp 18240 39
all 18241
imp 18242 39
imp 18243 39
all 18244
imp 18245 39
imp 18246 39
imp 18238 18247
imp 18248 39
imp 18249 39
imp 4209 18250
imp 18251 39
imp 18252 39
imp 4128 18253
imp 18254 39
imp 18255 39
imp 4112 18256
imp 18257 39
* 1323 341
s 18259
= 827 18260
imp 18261 39
all 18262
imp 18263 39
* 1 18260
+ 18265 382
= 397 18266
imp 18267 39
all 18268
imp 18269 39
imp 18270 39
imp 18264 18271
imp 18272 39
imp 18273 1066
imp 18274 39
imp 18275 39
all 18276
imp 18277 39
imp 18278 39
all 18279
imp 18280 39
= 1362 397
imp 18282 39
all 18283
imp 18284 39
imp 18285 1371
imp 18286 39
imp 18287 39
imp 1361 18288
imp 18289 39
* 1232 2243
s 18291
= 827 18292
imp 18293 39
all 18294
imp 18295 39
* 1 18292
+ 18297 382
= 1649 18298
imp 18299 39
all 18300
imp 18301 39
imp 18302 39
imp 18296 18303
imp 18304 39
imp 18305 1410
imp 18306 39
imp 18307 39
all 18308
imp 18309 39
imp 18310 39
all 18311
imp 18312 39
imp 18305 984
imp 18314 39
imp 18315 39
all 18316
imp 18317 39
imp 18318 39
all 18319
imp 18320 39
imp 18321 436
imp 18322 39
imp 18323 39
imp 18313 18324
imp 18325 39
imp 18326 39
imp 1378 18327
imp 18328 39
imp 18329 39
all 18330
imp 18331 39
imp 18332 39
all 18333
imp 18334 39
imp 18335 39
all 18336
imp 18337 39
imp 18338 39
all 18339
imp 18340 39
imp 18341 39
all 18342
imp 18343 39
imp 18344 39
all 18345
imp 18346 39
imp 18347 39
all 18348
imp 18349 39
imp 18350 39
all 18351
imp 18352 39
imp 18353 39
all 18354
imp 18355 39
imp 18356 39
all 18357
imp 18358 39
imp 18359 39
all 18360
imp 18361 39
imp 18362 39
all 18363
imp 18364 39
imp 18365 39
all 18366
imp 18367 39
imp 18290 18368
imp 18290 39
* 567 341
s 18371
= 827 18372
imp 18373 39
all 18374
imp 18375 39
* 1 18372
+ 18377 382
= 397 18378
imp 18379 39
all 18380
imp 18381 39
imp 18382 39
imp 18376 18383
imp 18384 39
imp 18385 1066
imp 18386 39
imp 18387 39
all 18388
imp 18389 39
imp 18390 39
all 18391
imp 18392 39
imp 18393 532
imp 18394 39
imp 18370 18395
imp 18396 39
imp 18369 18397
imp 18398 39
imp 18281 18399
imp 1129 18400
imp 2727 18401
imp 18258 18402
all 18403
all 18404
all 18405
imp 1125 4547
imp 18407 39
imp 18408 39
all 18409
imp 18410 39
imp 18411 39
all 18412
imp 18413 39
= 1182 4558
imp 18415 39
all 18416
imp 18417 39
+ 4563 261
= 341 18419
imp 18420 39
all 18421
imp 18422 39
imp 18423 39
imp 18418 18424
imp 18425 39
= 153 4654
imp 18427 39
all 18428
imp 18429 39
+ 4659 95
= 341 18431
imp 18432 39
all 18433
imp 18434 39
imp 18435 39
imp 18430 18436
imp 18437 39
imp 583 4671
imp 18439 39
imp 18440 39
all 18441
imp 18442 39
imp 18443 39
all 18444
imp 18445 39
imp 18446 39
imp 18438 18447
imp 18448 39
imp 18449 39
imp 4652 18450
imp 18451 39
imp 18452 39
imp 18426 18453
imp 18454 39
imp 18455 39
imp 18414 18456
imp 18457 39
* 1323 397
s 18459
= 827 18460
imp 18461 39
all 18462
imp 18463 39
* 1 18460
+ 18465 382
= 343 18466
imp 18467 39
all 18468
imp 18469 39
imp 18470 39
imp 18464 18471
imp 18472 39
imp 18473 1066
imp 18474 39
imp 18475 39
all 18476
imp 18477 39
imp 18478 39
all 18479
imp 18480 39
= 1362 343
imp 18482 39
all 18483
imp 18484 39
imp 18485 1371
imp 18486 39
imp 18487 39
imp 1361 18488
imp 18489 39
* 1232 1649
s 18491
= 827 18492
imp 18493 39
all 18494
imp 18495 39
* 1 18492
+ 18497 382
= 5154 18498
imp 18499 39
all 18500
imp 18501 39
imp 18502 39
imp 18496 18503
imp 18504 39
imp 18505 1410
imp 18506 39
imp 18507 39
all 18508
imp 18509 39
imp 18510 39
all 18511
imp 18512 39
imp 18505 984
imp 18514 39
imp 18515 39
all 18516
imp 18517 39
imp 18518 39
all 18519
imp 18520 39
imp 18521 436
imp 18522 39
imp 18523 39
imp 18513 18524
imp 18525 39
imp 18526 39
imp 1378 18527
imp 18528 39
imp 18529 39
all 18530
imp 18531 39
imp 18532 39
all 18533
imp 18534 39
imp 18535 39
all 18536
imp 18537 39
imp 18538 39
all 18539
imp 18540 39
imp 18541 39
all 18542
imp 18543 39
imp 18544 39
all 18545
imp 18546 39
imp 18547 39
all 18548
imp 18549 39
imp 18550 39
all 18551
imp 18552 39
imp 18553 39
all 18554
imp 18555 39
imp 18556 39
all 18557
imp 18558 39
imp 18559 39
all 18560
imp 18561 39
imp 18562 39
all 18563
imp 18564 39
imp 18565 39
all 18566
imp 18567 39
imp 18490 18568
imp 18490 39
* 567 397
s 18571
= 827 18572
imp 18573 39
all 18574
imp 18575 39
* 1 18572
+ 18577 382
= 343 18578
imp 18579 39
all 18580
imp 18581 39
imp 18582 39
imp 18576 18583
imp 18584 39
imp 18585 1066
imp 18586 39
imp 18587 39
all 18588
imp 18589 39
imp 18590 39
all 18591
imp 18592 39
imp 18593 532
imp 18594 39
imp 18570 18595
imp 18596 39
imp 18569 18597
imp 18598 39
imp 18481 18599
imp 2659 18600
imp 3115 18601
imp 18458 18602
all 18603
all 18604
all 18605
all 18606
imp 1125 4862
imp 18608 39
imp 18609 39
all 18610
imp 18611 39
imp 18612 39
all 18613
imp 18614 39
= 397 1190
imp 18616 39
all 18617
imp 18618 39
imp 18619 39
imp 1188 18620
imp 18621 39
= 914 1209
imp 18623 39
all 18624
imp 18625 39
imp 18626 39
imp 1207 18627
imp 18628 39
= 914 1224
imp 18630 39
all 18631
imp 18632 39
imp 18633 39
imp 1222 18634
imp 18635 39
imp 18636 4961
imp 18629 18637
imp 4890 18638
all 18639
all 18640
all 18641
* 2655 154
s 18643
= 153 18644
imp 18645 39
all 18646
imp 18647 39
* 1 18644
+ 18649 95
= 397 18650
imp 18651 39
all 18652
imp 18653 39
imp 18654 39
imp 18648 18655
imp 18656 39
imp 583 4986
imp 18658 39
imp 18659 39
all 18660
imp 18661 39
imp 18662 39
all 18663
imp 18664 39
imp 18665 39
imp 18657 18666
imp 18667 39
imp 18668 39
imp 18642 18669
imp 18670 39
imp 18671 39
imp 18622 18672
imp 18673 39
imp 18674 39
imp 18615 18675
imp 18676 39
= 298 1331
imp 18678 39
all 18679
imp 18680 39
imp 18681 39
imp 1329 18682
imp 18683 39
imp 18684 1066
imp 18685 39
imp 18686 39
all 18687
imp 18688 39
imp 18689 39
all 18690
imp 18691 39
= 1362 298
imp 18693 39
all 18694
imp 18695 39
imp 18696 1371
imp 18697 39
imp 18698 39
imp 1361 18699
imp 18700 39
= 1547 1387
imp 18702 39
all 18703
imp 18704 39
imp 18705 39
imp 1384 18706
imp 18707 39
imp 18708 1410
imp 18709 39
imp 18710 39
all 18711
imp 18712 39
imp 18713 39
all 18714
imp 18715 39
imp 18708 984
imp 18717 39
imp 18718 39
all 18719
imp 18720 39
imp 18721 39
all 18722
imp 18723 39
imp 18724 436
imp 18725 39
imp 18726 39
imp 18716 18727
imp 18728 39
imp 18729 39
imp 1378 18730
imp 18731 39
imp 18732 39
all 18733
imp 18734 39
imp 18735 39
all 18736
imp 18737 39
imp 18738 39
all 18739
imp 18740 39
imp 18741 39
all 18742
imp 18743 39
imp 18744 39
all 18745
imp 18746 39
imp 18747 39
all 18748
imp 18749 39
imp 18750 39
all 18751
imp 18752 39
imp 18753 39
all 18754
imp 18755 39
imp 18756 39
all 18757
imp 18758 39
imp 18759 39
all 18760
imp 18761 39
imp 18762 39
all 18763
imp 18764 39
imp 18765 39
all 18766
imp 18767 39
imp 18768 39
all 18769
imp 18770 39
imp 18701 18771
imp 18701 39
= 298 1483
imp 18774 39
all 18775
imp 18776 39
imp 18777 39
imp 1481 18778
imp 18779 39
imp 18780 1066
imp 18781 39
imp 18782 39
all 18783
imp 18784 39
imp 18785 39
all 18786
imp 18787 39
imp 18788 532
imp 18789 39
imp 18773 18790
imp 18791 39
imp 18772 18792
imp 18793 39
imp 18692 18794
imp 303 18795
imp 3648 18796
imp 18677 18797
all 18798
all 18799
all 18800
all 18801
all 18802
imp 1125 5197
imp 18804 39
imp 18805 39
all 18806
imp 18807 39
imp 18808 39
all 18809
imp 18810 39
imp 1231 5296
imp 1216 18812
imp 5224 18813
all 18814
all 18815
all 18816
* 299 154
s 18818
= 153 18819
imp 18820 39
all 18821
imp 18822 39
* 1 18819
+ 18824 95
= 346 18825
imp 18826 39
all 18827
imp 18828 39
imp 18829 39
imp 18823 18830
imp 18831 39
imp 583 5321
imp 18833 39
imp 18834 39
all 18835
imp 18836 39
imp 18837 39
all 18838
imp 18839 39
imp 18840 39
imp 18832 18841
imp 18842 39
imp 18843 39
imp 18817 18844
imp 18845 39
imp 18846 39
imp 1197 18847
imp 18848 39
imp 18849 39
imp 18811 18850
imp 18851 39
= 1362 914
imp 18853 39
all 18854
imp 18855 39
imp 18856 1371
imp 18857 39
imp 18858 39
imp 1361 18859
imp 18860 39
imp 18861 1473
imp 18861 39
imp 18863 1500
imp 18864 39
imp 18862 18865
imp 18866 39
imp 1346 18867
imp 3594 18868
imp 4132 18869
imp 18852 18870
all 18871
all 18872
all 18873
all 18874
all 18875
all 18876
imp 1125 1590
imp 18878 39
imp 18879 39
all 18880
imp 18881 39
imp 18882 39
all 18883
imp 18884 39
imp 1231 1691
imp 1216 18886
imp 1201 18887
all 18888
all 18889
all 18890
imp 583 1718
imp 18892 39
imp 18893 39
all 18894
imp 18895 39
imp 18896 39
all 18897
imp 18898 39
imp 18899 39
imp 1294 18900
imp 18901 39
imp 18902 39
imp 18891 18903
imp 18904 39
imp 18905 39
imp 1197 18906
imp 18907 39
imp 18908 39
imp 18885 18909
imp 18910 39
= 1362 128
imp 18912 39
all 18913
imp 18914 39
imp 18915 1371
imp 18916 39
imp 18917 39
imp 1361 18918
imp 18919 39
imp 18920 1473
imp 18920 39
imp 18922 1500
imp 18923 39
imp 18921 18924
imp 18925 39
imp 1346 18926
imp 733 18927
imp 260 18928
imp 18911 18929
all 18930
all 18931
all 18932
all 18933
all 18934
all 18935
all 18936
imp 1129 5718
all 18938
all 18939
imp 18940 39
imp 1125 18941
imp 18942 39
imp 18943 39
all 18944
imp 18945 39
imp 18946 39
all 18947
imp 18948 39
imp 18949 1316
imp 18950 39
imp 18951 1507
all 18952
all 18953
all 18954
all 18955
all 18956
all 18957
all 18958
all 18959
mp 1527 6264 6264
intro 18961
intro 18962
mp 1529 6264 18963
intro 18964
dne 18965
mp 1524 6264 6264
intro 18967
intro 18968
mp 1526 18966 18969
intro 18970
dne 18971
mp 1521 6264 6264
intro 18973
intro 18974
mp 1523 18972 18975
intro 18976
dne 18977
mp 1518 6264 6264
intro 18979
intro 18980
mp 1520 18978 18981
intro 18982
dne 18983
spec 1517 304 18984
spec 18960 123 18985
spec 18937 346 18986
spec 18877 154 18987
spec 18803 261 18988
spec 18607 95 18989
spec 18406 46 18990
spec 18226 17 18991
spec 18094 5 18992
spec 17916 1 18993
intro 18994
gen 18995
gen 18996
gen 18997
gen 18998
gen 18999
gen 19000
gen 19001
gen 19002
gen 19003
gen 19004
mp 1541 17726 19005
intro 19006
+ 17 105
+ 19008 1
+ 5 105
= 19009 19010
imp 19011 39
all 19012
imp 19013 39
+ 95 5
+ 19015 1
= 19016 18
imp 19017 39
all 19018
imp 19019 39
+ 95 1
= 19021 17
imp 19022 39
all 19023
imp 19024 39
imp 19020 19025
all 19026
spec 69 5 6264
spec 19027 1 19028
spec 67 105 19029
= 72 19010
imp 19031 39
all 19032
imp 19033 39
= 19009 71
imp 19035 39
all 19036
imp 19037 39
+ 46 105
+ 19039 1
= 19040 255
imp 19041 39
all 19042
imp 19043 39
= 256 5
imp 19045 39
all 19046
imp 19047 39
= 19040 5
imp 19049 39
all 19050
imp 19051 39
imp 19048 19052
imp 19044 19053
+ 1 105
+ 95 105
+ 19056 1
= 19057 17
imp 19058 39
all 19059
imp 19060 39
= 19057 5
imp 19062 39
all 19063
imp 19064 39
imp 42 19065
imp 19061 19066
all 19067
spec 59 19010 6264
spec 19068 6 19069
spec 19054 19055 19070
= 19010 6
= 19008 1
imp 19073 19052
spec 44 19010 6264
spec 19074 6 19075
+ 105 5
= 1 71
= 71 1
+ 1 17
= 25 19080
spec 15 5 6264
spec 19081 105 19082
= 1 19008
+ 5 0
s 19085
+ 17 0
s 19087
s 1
= 19088 19089
add0 5
law 19091
refl 19086
law 19093
subst 19090 19085 5 19092 19094
addS 5 0
law 19096
subst 19073 19086 6 19095 19097
refl 19010
law 19099
subst 19084 19010 6 19098 19100
subst 19079 19010 19077 19083 19101
refl 6
law 19103
subst 19078 6 19077 19102 19104
subst 19073 19077 6 19105 19083
mp 19072 19076 19106
mp 19038 19071 19107
= 7 19010
imp 19109 39
all 19110
imp 19111 39
= 256 71
imp 19113 39
all 19114
imp 19115 39
= 72 5
imp 19117 39
all 19118
imp 19119 39
imp 19120 19048
imp 19116 19121
= 153 17
imp 19123 39
all 19124
imp 19125 39
= 153 5
imp 19127 39
all 19128
imp 19129 39
imp 42 19130
imp 19126 19131
all 19132
spec 59 6 6264
spec 19133 19089 19134
spec 19122 19055 19135
mp 76 19136 6264
= 19089 19055
= 6 1
imp 19139 19120
spec 44 19089 6264
spec 19140 19055 19141
= 1 19010
spec 15 1 6264
spec 14 105 19144
refl 19055
law 19146
subst 19143 19055 183 19145 19147
= 19010 1
+ 1 0
s 19150
= 19086 19089
add0 1
law 19153
refl 19151
law 19155
subst 19152 19150 1 19154 19156
addS 1 0
law 19158
subst 19149 19151 19089 19157 19159
subst 19143 19055 19089 19160 19147
subst 19139 19055 183 19145 19161
subst 19139 183 19055 19148 19162
mp 19138 19142 19163
mp 19112 19137 19164
mp 19034 19108 19165
mp 19014 19030 19166
intro 19167
gen 19168
gen 19169
mp 79 19007 19170
intro 19171
= 19021 46
imp 19173 39
all 19174
imp 19175 39
spec 19174 1 6264
+ 47 5
= 19178 18
= 19016 47
= 19015 46
imp 19180 19181
+ 261 17
+ 19183 1
= 19184 8
= 19183 5
imp 19185 19186
all 19187
spec 35 47 6264
spec 19188 17 19189
spec 19182 5 19190
+ 19015 17
= 19192 1
+ 5 46
+ 1 19194
+ 95 17
+ 19196 5
= 1 19197
= 19197 1
+ 19194 1
+ 17 95
+ 19201 5
= 19202 1
+ 1 46
+ 5 19204
+ 46 8
+ 5 47
= 19206 19207
all 19208
spec 29 5 6264
spec 19209 1 19210
spec 27 46 19211
+ 17 19015
= 19213 25
+ 1 95
= 19021 19215
spec 15 46 6264
spec 19216 1 19217
refl 19207
law 19219
subst 19214 47 19204 19218 19220
+ 19201 1
+ 17 19021
= 19222 19223
= 62 19206
all 19225
spec 23 5 6264
spec 19226 46 19227
spec 19224 1 19228
subst 19203 19207 19205 19221 19229
subst 19203 19205 19195 19212 19230
= 19197 13
spec 19216 5 19217
refl 62
law 19234
subst 19232 61 19194 19233 19235
subst 19199 19200 19195 19231 19236
subst 19198 62 19195 19237 19235
+ 19204 5
+ 5 95
+ 19240 17
= 19241 1
+ 1 61
+ 5 19196
= 19244 8
refl 19243
law 19246
subst 19245 61 19194 19233 19247
+ 19240 1
+ 5 19021
= 19249 19250
spec 23 1 6264
spec 22 46 19252
spec 19251 5 19253
subst 19242 19243 19195 19248 19254
= 19192 19080
refl 19178
law 19257
subst 19256 47 19204 19218 19258
subst 19193 19239 19195 19255 19259
subst 19193 19195 62 19238 19260
subst 19193 62 18 6264 19261
mp 19179 19191 19262
mp 48 19177 19263
intro 19264
mp 19176 6264 19265
intro 19266
gen 19267
mp 65 6264 19268
intro 19269
dne 19270
intro 19271
gen 19272
gen 19273
gen 19274
mp 70 19172 19275
intro 19276
+ 261 1
= 19278 46
imp 19279 39
all 19280
imp 19281 39
+ 95 8
= 19283 17
spec 19280 8 6264
+ 261 18
= 19286 1
= 1 19015
refl 47
law 19289
subst 19288 47 17 6264 19290
refl 17
law 19292
subst 3357 17 47 19291 19293
= 19286 13
= 1 19183
refl 19015
law 19297
subst 19296 19015 46 6264 19298
refl 46
law 19300
subst 2853 46 19015 19299 19301
+ 1 19240
+ 19183 5
= 1 19304
= 19304 1
+ 17 261
+ 19307 5
= 19308 1
+ 5 19215
spec 27 95 19211
+ 261 5
+ 17 19312
= 19313 25
+ 1 261
= 19278 19315
spec 15 95 6264
spec 19316 1 19317
refl 19250
law 19319
subst 19314 19021 19215 19318 19320
+ 19307 1
+ 17 19278
= 19322 19323
spec 19226 95 19227
spec 19324 1 19325
subst 19309 19250 19310 19321 19326
subst 19309 19310 19303 19311 19327
= 19304 13
spec 19316 5 19317
refl 19016
law 19331
subst 19329 19015 19240 19330 19332
subst 19306 19249 19303 19328 19333
subst 19305 19016 19303 19334 19332
+ 95 13
+ 5 17
+ 261 19337
= 19338 1
+ 1 19015
+ 5 19183
= 19341 8
refl 19340
law 19343
subst 19342 19015 19240 19330 19344
+ 261 8
+ 5 19278
= 19346 19347
+ 154 8
+ 154 1
+ 5 19350
= 19349 19351
all 19352
spec 29 95 6264
spec 19353 1 19354
spec 19348 5 19355
subst 19339 19340 19303 19345 19356
= 19286 19278
spec 19081 1 19082
refl 19283
law 19360
subst 19358 8 13 19359 19361
subst 19287 19336 19303 19357 19362
subst 19287 19303 19016 19335 19363
subst 19295 19015 46 19302 19364
subst 19287 47 17 19294 19365
mp 19284 19285 19366
intro 19367
mp 19282 6264 19368
intro 19369
gen 19370
mp 50 6264 19371
intro 19372
dne 19373
mp 19025 6264 19374
intro 19375
gen 19376
mp 50 6264 19377
intro 19378
dne 19379
intro 19380
intro 19381
gen 19382
gen 19383
gen 19384
mp 60 19277 19385
intro 19386
= 19085 1
spec 40 0 6264
= 19087 1
subst 19390 5 1 6264 19092
mp 19388 19389 19391
intro 19392
intro 19393
gen 19394
gen 19395
mp 45 19387 19396
intro 19397
+ 17 19089
+ 5 19089
= 19399 19400
imp 19401 32
imp 33 19402
all 19403
= 19085 19150
imp 19405 37
ind 33
= 17 1
subst 19390 19150 1 19154 6264
= 1 19087
refl 19085
law 19411
subst 19410 19085 5 19092 19412
subst 19408 19085 1 19409 19413
intro 19414
mp 19406 19407 19415
s 25
= 19417 9
inj 25 8
law 19419
s 61
= 19421 1
+ 46 6
= 19423 1
addS 5 1
law 19425
subst 19424 19400 9 19426 6264
= 1 19423
addS 17 1
law 19429
refl 19399
law 19431
subst 19428 19399 19417 19430 19432
subst 19422 19399 9 19427 19433
mp 19418 19420 19434
mp 31 6264 19435
intro 19436
intro 19437
gen 19438
mp 19404 19416 19439
gen 19440
gen 19441
mp 36 19398 19442
intro 19443
+ 46 18
= 19445 1
+ 293 5
= 19447 1
+ 19337 1
+ 17 46
+ 19450 1
+ 17 47
= 19451 19452
spec 19226 17 19227
spec 19453 1 19454
= 19447 13
= 47 19204
spec 15 17 6264
spec 19457 5 19458
refl 19
law 19460
subst 19456 18 19337 19459 19461
subst 19448 19449 26 19455 19462
= 1 19447
+ 293 1
+ 46 25
= 19465 19466
= 19016 19283
all 19468
spec 23 17 6264
spec 19469 5 19470
spec 19467 1 19471
subst 19464 19 20 19472 19461
subst 19446 19 26 19463 19473
gen 19474
gen 19475
gen 19476
mp 30 19444 19477
intro 19478
+ 18 19089
+ 17 19400
= 19480 19481
imp 21 19482
all 19483
+ 8 0
+ 5 19150
= 19485 19486
ind 21
+ 18 0
= 19489 1
= 18 25
= 1 19085
refl 19150
law 19493
subst 19492 19150 1 19154 19494
refl 8
law 19496
subst 19491 1 19150 19495 19497
add0 8
law 19499
subst 19490 8 19486 19498 19500
mp 19487 19488 19501
+ 293 6
= 19503 1
s 19
s 19447
= 19506 1
s 20
s 19445
= 19509 1
+ 17 9
s 18
+ 46 19512
= 19513 47
+ 17 6
= 1 19515
refl 19400
law 19517
subst 19516 19400 9 19426 19518
refl 19511
law 19520
subst 19514 9 19400 19519 19521
= 1 19513
addS 17 8
law 19524
subst 19523 19511 19508 19525 19521
subst 19510 19511 19481 19522 19526
= 19506 19089
refl 19505
law 19529
subst 19528 19 20 6264 19530
subst 19507 19508 19481 19527 19531
addS 18 1
law 19533
subst 19504 19505 19481 19532 19534
intro 19535
gen 19536
mp 19484 19502 19537
gen 19538
gen 19539
mp 24 19479 19540
intro 19541
+ 19089 5
= 19400 19543
imp 14 19544
all 19545
= 19150 2
ind 14
+ 0 5
= 1 19549
spec 3 1 6264
refl 2
law 19552
subst 19550 2 1 19551 19553
subst 19388 1 2 19554 19154
mp 19547 19548 19555
= 19515 1
= 19512 1
s 13
+ 6 17
= 1 19560
spec 11 1 6264
spec 10 5 19562
refl 19543
law 19564
subst 19561 19543 19559 19563 19565
= 19512 19089
refl 9
law 19568
subst 19567 8 13 6264 19569
subst 19558 19559 19543 19566 19570
subst 19557 9 19543 19571 19426
intro 19572
gen 19573
mp 19546 19556 19574
gen 19575
mp 16 19542 19576
intro 19577
+ 6 19089
s 19400
= 19579 19580
imp 10 19581
all 19582
+ 19089 0
= 19584 19151
ind 10
+ 6 0
= 19587 1
= 6 19089
refl 19089
law 19590
subst 19589 1 19150 19495 19591
add0 19089
law 19593
subst 19588 19089 19151 19592 19594
mp 19585 19586 19595
+ 71 6
= 19597 1
s 7
+ 71 5
s 19600
= 19601 1
s 9
s 19512
= 19604 19089
refl 19603
law 19606
subst 19605 9 19400 19519 19607
= 19601 19089
refl 19599
law 19610
subst 19609 7 9 6264 19611
subst 19602 19603 19580 19608 19612
addS 6 1
law 19614
subst 19598 19599 19580 19613 19615
intro 19616
gen 19617
mp 19583 19596 19618
gen 19619
mp 12 19578 19620
intro 19621
+ 0 19089
= 19623 19089
imp 3 19624
all 19625
+ 0 0
= 19627 0
ind 3
add0 0
law 19630
mp 19628 19629 19631
+ 0 6
= 19633 1
s 2
s 19549
= 19636 19089
refl 19635
law 19638
subst 19637 2 1 6264 19639
addS 0 1
law 19641
subst 19634 19635 19089 19640 19642
intro 19643
gen 19644
mp 19626 19632 19645
mp 4 19622 19646"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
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
