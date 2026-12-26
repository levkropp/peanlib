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
imp 1462 12"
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
= 25 18
imp 99 89
all 100
imp 101 89
all 102
all 103
= 8 6
imp 105 89
all 106
imp 107 89
all 108
= 5 1
= 25 5
imp 111 89
all 112
imp 113 89
imp 110 114
all 115
all 116
v n3
+ 118 1
= 119 17
imp 120 89
all 121
imp 122 89
= 119 5
imp 124 89
all 125
imp 126 89
imp 114 127
imp 123 128
all 129
all 130
all 131
v n4
+ 133 1
= 134 118
imp 135 89
all 136
imp 137 89
+ 133 17
+ 139 1
+ 118 5
= 140 141
imp 142 89
all 143
imp 144 89
imp 114 145
imp 138 146
all 147
all 148
all 149
all 150
* 133 17
+ 152 1
* 118 5
= 153 154
imp 155 89
all 156
imp 157 89
imp 114 158
imp 138 159
all 160
all 161
all 162
all 163
+ 141 1
= 165 18
imp 166 89
all 167
imp 168 89
imp 169 123
all 170
all 171
all 172
s 17
+ 174 1
= 175 6
imp 176 89
all 177
imp 178 89
imp 114 179
all 180
all 181
= 7 5
imp 183 89
all 184
imp 185 89
imp 186 89
all 187
= 175 5
imp 189 89
all 190
imp 191 89
imp 110 89
imp 192 193
all 194
all 195
= 1 0
imp 197 89
s 1
= 5 199
imp 200 89
all 201
imp 202 89
imp 198 203
all 204
imp 114 89
= 8 17
imp 207 89
all 208
imp 209 89
imp 206 210
all 211
all 212
imp 193 192
imp 114 214
all 215
all 216
imp 210 110
imp 114 218
all 219
all 220
+ 133 118
s 222
+ 223 1
= 224 18
imp 225 89
all 226
imp 227 89
* 222 222
+ 229 133
s 230
+ 231 1
* 18 18
+ 233 17
= 232 234
imp 235 89
all 236
imp 237 89
imp 228 238
all 239
all 240
all 241
all 242
+ 118 17
* 244 244
+ 245 118
* 8 8
+ 247 5
= 246 248
= 244 8
imp 249 250
all 251
all 252
all 253
all 254
= 118 5
= 17 1
imp 257 89
imp 256 258
imp 259 89
imp 249 260
all 261
all 262
all 263
all 264
+ 51 1
= 266 6
imp 267 89
all 268
imp 269 89
all 270
= 266 17
imp 272 89
all 273
imp 274 89
= 266 5
imp 276 89
all 277
imp 278 89
= 266 69
imp 280 89
all 281
imp 282 89
imp 279 283
imp 275 284
all 285
all 286
* 118 1
= 288 17
imp 289 89
all 290
imp 291 89
= 288 69
imp 293 89
all 294
imp 295 89
imp 292 296
all 297
all 298
all 299
imp 179 114
all 301
all 302
= 25 69
imp 304 89
all 305
imp 306 89
imp 279 307
all 308
all 309
= 8 118
imp 311 89
all 312
imp 313 89
= 59 17
imp 315 89
all 316
imp 317 89
imp 314 318
imp 279 319
all 320
imp 127 89
imp 321 322
imp 323 89
imp 324 89
imp 279 325
imp 326 89
imp 327 89
all 328
imp 329 89
all 330
all 331
s 118
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 17
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
imp 346 89
all 347
imp 348 89
all 349
all 350
* 174 118
s 352
= 7 353
imp 354 89
all 355
imp 356 89
* 353 1
+ 358 5
= 359 133
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
* 1 353
+ 367 5
= 133 368
imp 369 89
all 370
imp 371 89
imp 372 89
imp 357 373
imp 374 89
imp 366 375
all 376
all 377
all 378
all 379
imp 375 89
all 381
imp 382 89
all 383
all 384
all 385
imp 279 203
all 387
* 5 5
* 5 389
s 390
= 58 391
imp 392 89
all 393
imp 394 89
imp 279 395
all 396
* 118 17
* 398 59
* 154 70
= 399 400
all 401
all 402
all 403
all 404
= 266 133
imp 406 89
all 407
imp 408 89
= 8 133
imp 410 89
all 411
imp 412 89
v n5
= 59 414
imp 415 89
all 416
imp 417 89
imp 413 418
imp 279 419
all 420
= 25 118
imp 422 89
all 423
imp 424 89
= 7 17
imp 426 89
all 427
imp 428 89
* 174 414
s 430
* 431 5
* 333 414
s 433
* 434 1
s 435
= 432 436
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 429 443
imp 425 444
imp 421 445
imp 409 446
all 447
all 448
all 449
all 450
s 70
* 5 452
+ 453 1
* 17 454
s 455
s 69
* 457 452
= 456 458
all 459
all 460
all 461
= 59 118
imp 463 89
all 464
imp 465 89
imp 210 466
imp 279 467
all 468
= 7 118
imp 470 89
all 471
imp 472 89
* 6 133
s 474
* 475 1
* 333 133
s 477
* 478 17
s 479
= 476 480
imp 481 89
all 482
imp 483 89
imp 473 484
all 485
imp 486 89
all 487
imp 488 89
imp 469 489
imp 275 490
all 491
all 492
s 338
+ 398 5
* 494 495
+ 17 496
* 1 495
+ 498 17
* 499 333
+ 500 5
= 497 501
all 502
all 503
all 504
all 505
= 175 478
imp 507 89
all 508
imp 509 89
* 1 478
+ 511 17
= 414 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
* 478 1
= 520 5
imp 521 89
all 522
imp 523 89
+ 414 5
= 525 512
imp 526 89
all 527
imp 528 89
imp 529 89
imp 510 530
imp 531 89
imp 524 532
imp 519 533
all 534
all 535
all 536
all 537
all 538
= 266 118
imp 540 89
all 541
imp 542 89
= 59 133
imp 544 89
all 545
imp 546 89
imp 314 547
imp 279 548
all 549
= 5 512
imp 551 89
all 552
imp 553 89
imp 554 89
imp 510 555
imp 556 89
= 175 414
imp 558 89
all 559
imp 560 89
v n6
* 174 562
s 563
= 7 564
imp 565 89
all 566
imp 567 89
v n7
* 1 564
+ 570 5
= 569 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 568 576
imp 577 89
= 118 571
imp 579 89
all 580
imp 581 89
imp 582 89
imp 568 583
imp 584 89
imp 578 585
imp 561 586
all 587
all 588
imp 589 89
imp 557 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 314 595
imp 550 596
imp 543 597
all 598
all 599
all 600
all 601
imp 375 413
all 603
all 604
all 605
all 606
imp 206 429
all 608
all 609
s 133
+ 611 1
s 414
= 612 613
imp 614 89
all 615
imp 616 89
* 611 5
+ 618 118
= 619 414
* 611 1
+ 621 17
= 622 414
imp 623 210
imp 620 624
imp 617 625
all 626
all 627
all 628
all 629
all 630
all 631
= 175 333
imp 633 89
all 634
imp 635 89
+ 338 17
= 637 133
imp 638 89
all 639
imp 640 89
imp 641 89
imp 636 642
imp 643 89
= 339 133
imp 645 89
all 646
imp 647 89
imp 648 89
imp 337 649
imp 650 89
imp 651 110
imp 644 652
all 653
all 654
all 655
all 656
imp 375 366
all 658
all 659
all 660
all 661
= 7 478
imp 663 89
all 664
imp 665 89
+ 511 5
= 414 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 666 672
imp 673 89
imp 674 110
imp 519 675
all 676
all 677
all 678
all 679
all 680
= 134 5
imp 682 89
all 683
imp 684 89
* 174 133
s 686
= 7 687
imp 688 89
all 689
imp 690 89
* 1 687
+ 692 5
= 118 693
imp 694 89
all 695
imp 696 89
imp 697 89
imp 691 698
imp 699 89
imp 578 700
imp 561 701
all 702
all 703
imp 704 89
all 705
imp 706 89
imp 685 707
imp 321 708
imp 279 709
all 710
all 711
all 712
all 713
+ 333 1
s 618
= 715 716
imp 717 89
all 718
imp 719 89
* 1 716
+ 721 118
= 17 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 720 727
imp 728 89
= 175 562
imp 730 89
all 731
imp 732 89
* 174 569
s 734
= 7 735
imp 736 89
all 737
imp 738 89
v n8
* 1 735
+ 741 5
= 740 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 739 747
imp 748 89
imp 749 375
imp 733 750
all 751
all 752
imp 753 89
imp 729 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
all 762
all 763
all 764
all 765
* 174 740
s 767
= 7 768
imp 769 89
all 770
imp 771 89
v n9
* 1 768
+ 774 5
= 773 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 772 780
imp 781 89
imp 782 578
imp 561 783
all 784
all 785
= 175 118
imp 787 89
all 788
imp 789 89
= 414 693
imp 791 89
all 792
imp 793 89
imp 794 89
imp 691 795
imp 796 89
imp 797 578
imp 790 798
imp 786 799
all 800
all 801
all 802
all 803
all 804
all 805
all 806
s 51
+ 808 1
* 51 5
s 810
= 809 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 51
= 17 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
= 175 0
imp 825 89
all 826
imp 827 89
* 5 414
s 829
+ 830 1
s 174
* 832 118
s 833
= 831 834
imp 835 89
all 836
imp 837 89
* 1 834
+ 839 829
= 133 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 838 845
imp 846 89
imp 375 847
imp 828 848
all 849
all 850
imp 824 89
imp 851 852
imp 853 89
imp 854 89
imp 824 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 860 89
all 861
imp 862 89
all 863
* 5 569
s 865
+ 866 1
= 867 834
imp 868 89
all 869
imp 870 89
+ 839 865
= 133 872
imp 873 89
all 874
imp 875 89
imp 876 89
imp 871 877
imp 878 89
imp 375 879
imp 733 880
all 881
all 882
imp 729 89
imp 883 884
imp 885 89
imp 886 89
imp 824 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
s 562
= 175 896
imp 897 89
all 898
imp 899 89
imp 900 880
all 901
all 902
* 118 414
s 904
+ 905 1
s 611
* 907 5
s 908
= 906 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 904
= 17 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 922 89
imp 903 923
imp 924 89
imp 925 89
imp 824 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 895 934
all 935
all 936
all 937
imp 895 89
all 939
imp 940 89
all 941
all 942
imp 425 207
imp 123 197
imp 945 89
imp 944 946
imp 947 89
imp 948 89
all 949
imp 950 89
all 951
all 952
= 175 740
imp 954 89
all 955
imp 956 89
v n10
* 5 958
s 959
+ 960 1
= 961 834
imp 962 89
all 963
imp 964 89
+ 839 959
= 133 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
imp 375 973
imp 957 974
all 975
all 976
* 896 5
s 978
= 612 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 133
= 17 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
imp 992 89
imp 977 993
imp 994 89
imp 995 89
imp 824 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 275 276
= 25 51
imp 1006 89
all 1007
imp 1008 89
imp 1009 197
imp 1010 89
imp 1005 1011
imp 1012 89
+ 51 0
* 1014 1014
+ 1015 51
+ 0 1016
* 1017 1017
+ 1018 0
+ 118 1019
* 1020 1020
+ 1021 118
+ 51 1022
* 1023 1023
+ 1024 51
+ 1 1025
* 1026 1026
+ 1027 1
= 17 1028
imp 1029 89
imp 1013 1030
imp 1031 89
imp 1032 89
imp 1004 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 429 1044
all 1045
v n12
* 5 1047
s 1048
+ 1049 1
= 1050 834
imp 1051 89
all 1052
imp 1053 89
+ 839 1048
= 133 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1054 1060
imp 1061 89
imp 375 1062
imp 957 1063
all 1064
all 1065
imp 1066 993
imp 1067 89
imp 1068 89
imp 824 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 1033
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 375 1085
imp 561 1086
all 1087
all 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1046 1095
all 1096
all 1097
* 5 773
s 1099
+ 1100 1
= 1101 834
imp 1102 89
all 1103
imp 1104 89
+ 839 1099
= 133 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1105 1111
imp 1112 89
imp 375 1113
imp 957 1114
all 1115
all 1116
imp 1117 993
imp 1118 89
imp 1119 89
imp 824 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 1033
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
all 1139
all 1140
= 175 613
imp 1142 89
all 1143
imp 1144 89
imp 1145 1086
all 1146
all 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
all 1154
all 1155
= 17 248
v n13
* 5 1158
s 1159
+ 1160 1
= 1161 834
imp 1162 89
all 1163
imp 1164 89
+ 839 1159
= 133 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1165 1171
imp 1172 89
imp 375 1173
imp 957 1174
all 1175
all 1176
imp 1177 993
imp 1178 89
imp 1179 89
imp 824 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 1033
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 375 1196
imp 900 1197
all 1198
all 1199
imp 1200 89
imp 1157 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
all 1212
all 1213
+ 17 248
* 1215 1215
+ 1216 17
+ 118 1217
* 1218 1218
+ 1219 118
+ 133 1220
* 1221 1221
+ 1222 133
+ 414 1223
* 1224 1224
+ 1225 414
= 562 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1136 1245
all 1246
all 1247
all 1248
imp 375 1245
imp 1145 1250
all 1251
all 1252
imp 1148 1253
all 1254
all 1255
all 1256
all 1257
imp 900 1250
all 1259
all 1260
imp 1261 89
imp 1157 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1209 1270
all 1271
all 1272
all 1273
s 773
= 175 1275
imp 1276 89
all 1277
imp 1278 89
v n16
* 5 1280
s 1281
+ 1282 1
= 1283 834
imp 1284 89
all 1285
imp 1286 89
+ 839 1281
= 133 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1287 1293
imp 1294 89
imp 375 1295
imp 957 1296
all 1297
all 1298
imp 1299 993
imp 1300 89
imp 1301 89
imp 824 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 1033
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 375 1318
imp 1279 1319
all 1320
all 1321
imp 1322 89
imp 1157 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
* 51 17
s 1332
= 7 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 5
= 118 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
= 715 0
imp 1347 89
all 1348
imp 1349 89
= 175 434
imp 1351 89
all 1352
imp 1353 89
* 1 434
+ 1355 17
= 562 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
s 333
* 1364 414
s 1365
= 7 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 5
= 562 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
= 414 246
= 133 248
v n14
s 1382
= 175 1383
imp 1384 89
all 1385
imp 1386 89
= 809 1275
imp 1388 89
all 1389
imp 1390 89
s 958
= 59 1392
imp 1393 89
all 1394
imp 1395 89
= 1 51
imp 1397 89
= 1 1275
imp 1398 1399
imp 1396 1400
all 1401
imp 1402 89
imp 1391 1403
imp 1404 89
* 1275 1
= 1406 1382
imp 1407 89
all 1408
imp 1409 89
= 1406 17
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1410 1415
imp 1416 89
imp 1417 89
imp 1405 1418
imp 1419 89
v n21
s 1421
* 1422 1047
= 1423 1382
v n11
+ 740 569
* 1426 1426
+ 1427 740
+ 773 1428
* 1429 1429
+ 1430 773
+ 958 1431
* 1432 1432
+ 1433 958
+ 1425 1434
* 1435 1435
+ 1436 1425
+ 1047 1437
* 1438 1438
+ 1439 1047
s 1440
+ 1441 1
v n15
s 1443
v n18
* 1444 1445
s 1446
= 1442 1447
imp 1448 89
all 1449
imp 1450 89
v n19
* 1 1447
+ 1453 1440
= 1452 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1451 1459
imp 1460 89
+ 118 234
* 1462 1462
+ 1463 118
+ 133 1464
* 1465 1465
+ 1466 133
+ 414 1467
* 1468 1468
+ 1469 414
+ 562 1470
* 1471 1471
+ 1472 562
s 1473
+ 1474 1
s 1158
* 1476 1445
s 1477
= 1475 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 1473
= 1452 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
* 1425 133
* 958 414
+ 773 17
+ 740 118
+ 569 1
+ 562 5
+ 1496 1497
* 1498 1498
+ 1499 1496
+ 1495 1500
* 1501 1501
+ 1502 1495
+ 1494 1503
* 1504 1504
+ 1505 1494
+ 1493 1506
* 1507 1507
+ 1508 1493
+ 1492 1509
* 1510 1510
+ 1511 1492
= 1158 1512
imp 1513 89
imp 1491 1514
imp 1515 89
imp 1516 89
imp 1461 1517
imp 1518 89
imp 1519 89
imp 1424 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1420 1561
imp 1420 89
= 7 431
imp 1564 89
all 1565
imp 1566 89
* 1 431
+ 1568 5
= 562 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
imp 1245 89
imp 1576 1577
imp 1578 89
imp 1563 1579
imp 1580 89
imp 1562 1581
imp 1582 89
imp 375 1583
imp 1387 1584
all 1585
all 1586
imp 1587 89
imp 1381 1588
imp 1589 89
imp 1590 89
imp 1380 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1379 1605
imp 1363 1606
imp 1350 1607
all 1608
all 1609
all 1610
= 612 1333
imp 1612 89
all 1613
imp 1614 89
+ 1338 133
= 118 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1615 1621
imp 1622 89
= 414 248
imp 1279 1250
all 1625
all 1626
imp 1627 89
imp 1624 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1623 1637
imp 1638 89
imp 1639 89
imp 1611 1640
imp 1641 89
imp 1642 89
imp 1346 1643
imp 1644 89
imp 1645 89
imp 1331 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1209 1657
all 1658
all 1659
all 1660
= 809 562
imp 1662 89
all 1663
imp 1664 89
= 59 569
imp 1666 89
all 1667
imp 1668 89
= 1 562
imp 1398 1670
imp 1669 1671
all 1672
imp 1673 89
imp 1665 1674
imp 1675 89
* 562 1
= 1677 569
imp 1678 89
all 1679
imp 1680 89
= 1677 17
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1681 1686
imp 1687 89
imp 1688 89
imp 1676 1689
imp 1690 89
* 1445 1047
= 1692 1382
v n17
* 1444 1694
s 1695
= 1442 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 1440
= 1445 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
* 1476 1694
s 1710
= 1475 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 1473
= 1445 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 1514
imp 1725 89
imp 1726 89
imp 1709 1727
imp 1728 89
imp 1729 89
imp 1693 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1691 1771
imp 1691 89
imp 797 1577
imp 1774 89
imp 1773 1775
imp 1776 89
imp 1772 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 429 1782
all 1783
= 809 740
imp 1785 89
all 1786
imp 1787 89
= 59 773
imp 1789 89
all 1790
imp 1791 89
= 1 740
imp 1398 1793
imp 1792 1794
all 1795
imp 1796 89
imp 1788 1797
imp 1798 89
* 740 1
= 1800 773
imp 1801 89
all 1802
imp 1803 89
= 1800 17
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1804 1809
imp 1810 89
imp 1811 89
imp 1799 1812
imp 1813 89
v n20
* 1815 1047
= 1816 1382
* 1444 1452
s 1818
= 1442 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 1440
= 1815 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
* 1476 1452
s 1833
= 1475 1834
imp 1835 89
all 1836
imp 1837 89
* 1 1834
+ 1839 1473
= 1815 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1838 1845
imp 1846 89
imp 1847 1514
imp 1848 89
imp 1849 89
imp 1832 1850
imp 1851 89
imp 1852 89
imp 1817 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1814 1894
imp 1814 89
imp 578 1577
imp 1897 89
imp 1896 1898
imp 1899 89
imp 1895 1900
imp 1901 89
imp 375 1902
imp 561 1903
all 1904
all 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1784 1912
all 1913
all 1914
all 1915
all 1916
all 1917
s 569
= 175 1919
imp 1920 89
all 1921
imp 1922 89
imp 797 1245
imp 1923 1924
all 1925
all 1926
= 7 613
imp 1928 89
all 1929
imp 1930 89
= 809 414
imp 1932 89
all 1933
imp 1934 89
= 59 562
imp 1936 89
all 1937
imp 1938 89
= 1 414
imp 1398 1940
imp 1939 1941
all 1942
imp 1943 89
imp 1935 1944
imp 1945 89
* 414 1
= 1947 562
imp 1948 89
all 1949
imp 1950 89
= 1947 17
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1951 1956
imp 1957 89
imp 1958 89
imp 1946 1959
imp 1960 89
* 1694 1047
= 1962 1382
* 1444 1280
s 1964
= 1442 1965
imp 1966 89
all 1967
imp 1968 89
* 1 1965
+ 1970 1440
= 1694 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1969 1976
imp 1977 89
* 1476 1280
s 1979
= 1475 1980
imp 1981 89
all 1982
imp 1983 89
* 1 1980
+ 1985 1473
= 1694 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1984 1991
imp 1992 89
imp 1993 1514
imp 1994 89
imp 1995 89
imp 1978 1996
imp 1997 89
imp 1998 89
imp 1963 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 1961 2040
imp 1961 89
imp 375 1577
imp 2043 89
imp 2042 2044
imp 2045 89
imp 2041 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 1931 2051
imp 1927 2052
all 2053
all 2054
all 2055
all 2056
all 2057
s 740
= 175 2059
imp 2060 89
all 2061
imp 2062 89
= 809 569
imp 2064 89
all 2065
imp 2066 89
= 59 740
imp 2068 89
all 2069
imp 2070 89
= 1 569
imp 1398 2072
imp 2071 2073
all 2074
imp 2075 89
imp 2067 2076
imp 2077 89
* 569 1
= 2079 740
imp 2080 89
all 2081
imp 2082 89
= 2079 17
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2083 2088
imp 2089 89
imp 2090 89
imp 2078 2091
imp 2092 89
* 1452 1047
= 2094 1382
imp 2095 1520
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2093 2136
imp 2093 89
imp 2138 1579
imp 2139 89
imp 2137 2140
imp 2141 89
imp 375 2142
imp 2063 2143
all 2144
all 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 1261 2152
all 2153
all 2154
all 2155
all 2156
imp 1923 1250
all 2158
all 2159
imp 2160 89
imp 1157 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
= 175 1392
imp 2170 89
all 2171
imp 2172 89
= 809 773
imp 2174 89
all 2175
imp 2176 89
= 59 958
imp 2178 89
all 2179
imp 2180 89
= 1 773
imp 1398 2182
imp 2181 2183
all 2184
imp 2185 89
imp 2177 2186
imp 2187 89
* 773 1
= 2189 958
imp 2190 89
all 2191
imp 2192 89
= 2189 17
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2193 2198
imp 2199 89
imp 2200 89
imp 2188 2201
imp 2202 89
* 1421 1047
= 2204 1382
imp 2205 1520
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2203 2246
imp 2203 89
imp 2248 1579
imp 2249 89
imp 2247 2250
imp 2251 89
imp 375 2252
imp 2173 2253
all 2254
all 2255
imp 2256 89
imp 1381 2257
imp 2258 89
imp 2259 89
imp 1380 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2169 2277
all 2278
all 2279
all 2280
imp 2048 1245
all 2282
all 2283
all 2284
all 2285
all 2286
all 2287
imp 2063 1250
all 2289
all 2290
imp 2146 2291
all 2292
all 2293
all 2294
all 2295
all 2296
all 2297
imp 2291 89
imp 1157 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2274 2307
all 2308
all 2309
all 2310
all 2311
* 5 1694
s 2313
+ 2314 1
= 2315 834
imp 2316 89
all 2317
imp 2318 89
+ 839 2313
= 133 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2319 2325
imp 2326 89
imp 375 2327
imp 957 2328
all 2329
all 2330
imp 2331 993
imp 2332 89
imp 2333 89
imp 824 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 1033
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 375 2350
imp 2173 2351
all 2352
all 2353
imp 2354 89
imp 1157 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
= 715 740
imp 2364 89
all 2365
imp 2366 89
= 175 1444
imp 2368 89
all 2369
imp 2370 89
= 1406 1443
imp 2372 89
all 2373
imp 2374 89
imp 2375 1415
imp 2376 89
imp 2377 89
imp 1405 2378
imp 2379 89
imp 2380 1561
imp 2380 89
imp 2382 1579
imp 2383 89
imp 2381 2384
imp 2385 89
imp 375 2386
imp 2371 2387
all 2388
all 2389
imp 2390 89
imp 1381 2391
imp 2392 89
imp 2393 89
imp 1380 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 1379 2408
imp 1363 2409
imp 2367 2410
all 2411
all 2412
all 2413
* 613 17
s 2415
= 612 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 133
= 118 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2173 1250
all 2430
all 2431
imp 2432 89
imp 1624 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2429 2442
imp 2443 89
imp 2444 89
imp 2414 2445
imp 2446 89
imp 2447 89
imp 1346 2448
imp 2449 89
imp 2450 89
imp 2363 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
s 1425
= 175 2463
imp 2464 89
all 2465
imp 2466 89
* 5 1445
s 2468
+ 2469 1
= 2470 834
imp 2471 89
all 2472
imp 2473 89
+ 839 2468
= 133 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2474 2480
imp 2481 89
imp 375 2482
imp 957 2483
all 2484
all 2485
imp 2486 993
imp 2487 89
imp 2488 89
imp 824 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 1033
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 375 2505
imp 2467 2506
all 2507
all 2508
imp 2509 89
imp 1157 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
= 715 1275
imp 2519 89
all 2520
imp 2521 89
s 1280
= 175 2523
imp 2524 89
all 2525
imp 2526 89
= 1406 1280
imp 2528 89
all 2529
imp 2530 89
imp 2531 1415
imp 2532 89
imp 2533 89
imp 1405 2534
imp 2535 89
imp 2536 1561
imp 2536 89
imp 2538 1579
imp 2539 89
imp 2537 2540
imp 2541 89
imp 375 2542
imp 2527 2543
all 2544
all 2545
imp 2546 89
imp 1381 2547
imp 2548 89
imp 2549 89
imp 1380 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 1379 2564
imp 1363 2565
imp 2522 2566
all 2567
all 2568
all 2569
s 896
* 2571 17
s 2572
= 612 2573
imp 2574 89
all 2575
imp 2576 89
* 1 2573
+ 2578 133
= 118 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2577 2584
imp 2585 89
imp 2467 1250
all 2587
all 2588
imp 2589 89
imp 1624 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2586 2599
imp 2600 89
imp 2601 89
imp 2570 2602
imp 2603 89
imp 2604 89
imp 1346 2605
imp 2606 89
imp 2607 89
imp 2518 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2462 2622
all 2623
all 2624
all 2625
all 2626
imp 2462 89
all 2628
imp 2629 89
all 2630
all 2631
all 2632
s 1047
= 175 2634
imp 2635 89
all 2636
imp 2637 89
* 5 1452
s 2639
+ 2640 1
= 2641 834
imp 2642 89
all 2643
imp 2644 89
+ 839 2639
= 133 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 375 2653
imp 957 2654
all 2655
all 2656
imp 2657 993
imp 2658 89
imp 2659 89
imp 824 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 1033
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 375 2676
imp 2638 2677
all 2678
all 2679
imp 2680 89
imp 1624 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
* 51 414
s 2690
= 612 2691
imp 2692 89
all 2693
imp 2694 89
* 1 2691
+ 2696 133
= 562 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2695 2702
imp 2703 89
= 715 958
imp 2705 89
all 2706
imp 2707 89
* 333 740
s 2709
= 175 2710
imp 2711 89
all 2712
imp 2713 89
* 1 2710
+ 2715 17
= 773 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2714 2721
imp 2722 89
* 1364 740
s 2724
= 7 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 5
= 773 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
s 1694
= 175 2739
imp 2740 89
all 2741
imp 2742 89
= 1406 1694
imp 2744 89
all 2745
imp 2746 89
imp 2747 1415
imp 2748 89
imp 2749 89
imp 1405 2750
imp 2751 89
imp 2752 1561
imp 2752 89
imp 2754 1579
imp 2755 89
imp 2753 2756
imp 2757 89
imp 375 2758
imp 2743 2759
all 2760
all 2761
imp 2762 89
imp 1381 2763
imp 2764 89
imp 2765 89
imp 1380 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2738 2780
imp 2723 2781
imp 2708 2782
all 2783
all 2784
all 2785
* 1919 414
s 2787
= 715 2788
imp 2789 89
all 2790
imp 2791 89
* 1 2788
+ 2793 118
= 562 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2792 2799
imp 2800 89
imp 2638 1250
all 2802
all 2803
imp 2804 89
imp 1381 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 2801 2814
imp 2815 89
imp 2816 89
imp 2786 2817
imp 2818 89
imp 2819 89
imp 2704 2820
imp 2821 89
imp 2822 89
imp 2689 2823
imp 2824 89
imp 1157 2805
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 1576 2833
imp 1923 2834
imp 2825 2835
all 2836
all 2837
all 2838
all 2839
all 2840
all 2841
all 2842
all 2843
all 2844
= 7 2059
imp 2846 89
all 2847
imp 2848 89
s 234
+ 2850 1
* 1392 1158
s 2852
= 2851 2853
imp 2854 89
all 2855
imp 2856 89
* 1 2853
+ 2858 234
= 1382 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2857 2864
imp 2865 89
+ 414 230
* 2867 2867
+ 2868 414
+ 562 2869
* 2870 2870
+ 2871 562
+ 569 2872
* 2873 2873
+ 2874 569
+ 740 2875
* 2876 2876
+ 2877 740
s 2878
+ 2879 1
* 1275 5
s 2881
= 2880 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 2878
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 89
imp 2866 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2849 2922
imp 1923 2923
imp 2825 2924
all 2925
all 2926
all 2927
all 2928
all 2929
all 2930
all 2931
all 2932
all 2933
* 896 569
s 2935
= 2851 2936
imp 2937 89
all 2938
imp 2939 89
* 1 2936
+ 2941 234
= 740 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2940 2947
imp 2948 89
* 613 5
s 2950
= 612 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 133
= 17 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
imp 2964 89
imp 2949 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
= 715 2951
imp 2974 89
all 2975
imp 2976 89
+ 2956 118
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 89
imp 2949 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 110
imp 2973 2995
all 2996
all 2997
all 2998
all 2999
all 3000
all 3001
* 2523 1694
s 3003
= 2851 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 234
= 1445 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
+ 958 773
* 3018 3018
+ 3019 958
+ 1425 3020
* 3021 3021
+ 3022 1425
+ 1047 3023
* 3024 3024
+ 3025 1047
+ 1158 3026
* 3027 3027
+ 3028 1158
+ 1382 3029
* 3030 3030
+ 3031 1382
s 3032
+ 3033 1
* 1444 5
s 3035
= 3034 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 3032
= 17 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
imp 3049 89
imp 3017 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
= 2880 3036
imp 3059 89
all 3060
imp 3061 89
+ 3041 2878
= 17 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3062 3068
imp 3069 89
imp 3070 89
imp 3017 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
= 1425 414
= 958 133
= 773 118
= 740 17
= 569 5
= 562 1
imp 3085 89
imp 3084 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
imp 3082 3092
imp 3093 89
imp 3094 89
imp 3081 3095
imp 3096 89
imp 3097 89
imp 3080 3098
imp 3099 89
imp 3079 3100
imp 3058 3101
all 3102
all 3103
all 3104
all 3105
all 3106
all 3107
all 3108
all 3109
all 3110
all 3111
all 3112
all 3113
all 3114
all 3115
all 3116
all 3117
* 51 569
s 3119
= 2851 3120
imp 3121 89
all 3122
imp 3123 89
* 1 3120
+ 3125 234
= 740 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3124 3131
imp 3132 89
imp 3133 884
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
* 5 1443
s 3142
+ 3143 1
= 3144 834
imp 3145 89
all 3146
imp 3147 89
+ 839 3142
= 133 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3148 3154
imp 3155 89
imp 375 3156
imp 957 3157
all 3158
all 3159
imp 3160 993
imp 3161 89
imp 3162 89
imp 824 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 1033
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3141 3179
imp 2063 3180
imp 2825 3181
all 3182
all 3183
all 3184
all 3185
all 3186
all 3187
all 3188
all 3189
all 3190
= 562 248
= 175 1476
imp 3193 89
all 3194
imp 3195 89
* 5 1815
s 3197
+ 3198 1
= 3199 834
imp 3200 89
all 3201
imp 3202 89
+ 839 3197
= 133 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 375 3211
imp 957 3212
all 3213
all 3214
imp 3215 993
imp 3216 89
imp 3217 89
imp 824 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 1033
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 375 3234
imp 3196 3235
all 3236
all 3237
imp 3238 89
imp 3192 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
+ 613 1
* 51 562
s 3249
= 3248 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 414
= 569 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
= 715 1425
imp 3264 89
all 3265
imp 3266 89
* 333 773
s 3268
= 175 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 17
= 958 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
* 1364 773
s 3283
= 7 3284
imp 3285 89
all 3286
imp 3287 89
* 1 3284
+ 3289 5
= 958 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3288 3295
imp 3296 89
s 1445
= 175 3298
imp 3299 89
all 3300
imp 3301 89
= 1406 1445
imp 3303 89
all 3304
imp 3305 89
imp 3306 1415
imp 3307 89
imp 3308 89
imp 1405 3309
imp 3310 89
imp 3311 1561
imp 3311 89
imp 3313 1579
imp 3314 89
imp 3312 3315
imp 3316 89
imp 375 3317
imp 3302 3318
all 3319
all 3320
imp 3321 89
imp 1381 3322
imp 3323 89
imp 3324 89
imp 1380 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3297 3339
imp 3282 3340
imp 3267 3341
all 3342
all 3343
all 3344
* 2059 562
s 3346
= 612 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 133
= 569 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
imp 3196 1250
all 3361
all 3362
imp 3363 89
imp 1624 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3360 3373
imp 3374 89
imp 3375 89
imp 3345 3376
imp 3377 89
imp 3378 89
imp 3263 3379
imp 3380 89
imp 3381 89
imp 3247 3382
imp 3383 89
s 613
* 3385 740
s 3386
= 2851 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 234
= 773 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
imp 3400 884
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
= 809 333
imp 3409 89
all 3410
imp 3411 89
= 59 611
imp 3413 89
all 3414
imp 3415 89
= 1 333
imp 1398 3417
imp 3416 3418
all 3419
imp 3420 89
imp 3412 3421
imp 3422 89
= 338 773
imp 3424 89
all 3425
imp 3426 89
= 338 17
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3427 3432
imp 3433 89
imp 3434 89
imp 3423 3435
imp 3436 89
* 1444 1047
= 3438 1382
* 3298 1421
s 3440
= 2851 3441
imp 3442 89
all 3443
imp 3444 89
v n22
* 1 3441
+ 3447 234
= 3446 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3445 3453
imp 3454 89
* 2739 5
s 3456
= 3034 3457
imp 3458 89
all 3459
imp 3460 89
* 1 3457
+ 3462 3032
= 17 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3461 3468
imp 3469 89
imp 3470 89
imp 3455 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3455 3071
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 1514
imp 3488 89
imp 3489 89
imp 3479 3490
imp 3491 89
imp 3492 89
imp 3439 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3437 3534
imp 3437 89
* 613 740
s 3537
= 2851 3538
imp 3539 89
all 3540
imp 3541 89
* 1 3538
+ 3543 234
= 773 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
imp 3551 884
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 1577
imp 3560 89
imp 3536 3561
imp 3562 89
imp 3535 3563
imp 3564 89
imp 3408 3565
imp 1279 3566
imp 2367 3567
imp 3384 3568
all 3569
all 3570
all 3571
all 3572
all 3573
all 3574
all 3575
all 3576
all 3577
all 3578
imp 3579 89
imp 3191 3580
imp 3581 89
imp 3582 89
imp 3118 3583
imp 3584 89
imp 3585 89
imp 2934 3586
imp 3587 89
hyp
mp 2633 3589 3589
mp 2934 3589 3589
mp 3118 3589 3589
mp 3191 3589 3589
mp 3579 3593 3589
intro 3594
mp 3582 3592 3595
intro 3596
mp 3585 3591 3597
intro 3598
mp 3588 3590 3599
intro 3600
intro 3601
* 611 569
s 3603
= 7 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 5
= 740 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
imp 3617 89
all 3618
imp 782 89
all 3620
imp 3621 89
= 958 368
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 357 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
all 3632
spec 385 562 3589
spec 3633 414 3634
spec 3622 17 3635
= 809 611
imp 3637 89
all 3638
imp 3639 89
= 59 613
imp 3641 89
all 3642
imp 3643 89
= 1 611
imp 1398 3645
imp 3644 3646
all 3647
imp 3648 89
imp 3640 3649
imp 3650 89
= 621 958
imp 3652 89
all 3653
imp 3654 89
= 621 118
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3655 3660
imp 3661 89
imp 3662 89
imp 3651 3663
imp 3664 89
* 2523 1047
= 3666 1443
s 1452
* 3668 3446
s 3669
= 2851 3670
imp 3671 89
all 3672
imp 3673 89
v n23
* 1 3670
+ 3676 234
= 3675 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3674 3682
imp 3683 89
* 3298 5
s 3685
= 3034 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 3032
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 89
imp 3684 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3684 3071
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
= 1382 1512
imp 3717 89
imp 3716 3718
imp 3719 89
imp 3720 89
imp 3708 3721
imp 3722 89
imp 3723 89
imp 3667 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3665 3765
imp 3665 89
* 896 773
s 3768
= 2851 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 234
= 958 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
imp 3782 2965
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
= 569 1226
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3790 3810
imp 3811 89
imp 3767 3812
imp 3813 89
imp 3766 3814
imp 3815 89
= 7 3387
imp 3817 89
all 3818
imp 3819 89
+ 3392 5
= 773 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3820 3826
imp 3827 89
imp 3828 89
all 3829
* 174 773
s 3831
= 7 3832
imp 3833 89
all 3834
imp 3835 89
* 1 3832
+ 3837 5
= 958 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3836 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
= 1425 368
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 357 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
all 3858
spec 385 569 3589
spec 3859 562 3860
spec 3848 333 3861
= 809 613
imp 3863 89
all 3864
imp 3865 89
= 59 896
imp 3867 89
all 3868
imp 3869 89
= 1 613
imp 1398 3871
imp 3870 3872
all 3873
imp 3874 89
imp 3866 3875
imp 3876 89
* 613 1
= 3878 1425
imp 3879 89
all 3880
imp 3881 89
= 3878 133
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3882 3887
imp 3888 89
imp 3889 89
imp 3877 3890
imp 3891 89
* 2739 1047
= 3893 1280
s 1815
* 3895 3675
s 3896
= 2851 3897
imp 3898 89
all 3899
imp 3900 89
v n24
* 1 3897
+ 3903 234
= 3902 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3901 3909
imp 3910 89
* 3668 5
s 3912
= 3034 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 3032
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
imp 3926 89
imp 3911 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3911 3071
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
= 1443 1512
imp 3944 89
imp 3943 3945
imp 3946 89
imp 3947 89
imp 3935 3948
imp 3949 89
imp 3950 89
imp 3894 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3892 3992
imp 3892 89
* 1919 958
s 3995
= 2851 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 234
= 1425 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
= 3248 979
imp 4010 89
all 4011
imp 4012 89
+ 984 414
= 17 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
imp 4021 89
imp 4009 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
= 740 1226
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4030 4050
imp 4051 89
imp 3994 4052
imp 4053 89
imp 3993 4054
imp 4055 89
= 809 2463
imp 4057 89
all 4058
imp 4059 89
= 59 2634
imp 4061 89
all 4062
imp 4063 89
= 1 2463
imp 1398 4065
imp 4064 4066
all 4067
imp 4068 89
imp 4060 4069
imp 4070 89
* 2463 1
= 4072 1694
imp 4073 89
all 4074
imp 4075 89
= 4072 17
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4076 4081
imp 4082 89
imp 4083 89
imp 4071 4084
imp 4085 89
s 3675
* 4087 1047
= 4088 1382
imp 4089 1520
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4086 4130
imp 4086 89
imp 4132 1579
imp 4133 89
imp 4131 4134
imp 4135 89
imp 375 4136
imp 2743 4137
all 4138
all 4139
imp 4140 89
imp 1381 4141
imp 4142 89
imp 4143 89
imp 1380 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
= 175 3538
imp 4158 89
all 4159
imp 4160 89
+ 3543 17
= 773 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4161 4167
imp 4168 89
= 3248 958
imp 4170 89
all 4171
imp 4172 89
+ 896 1
= 4174 1425
imp 4175 89
all 4176
imp 4177 89
= 715 3769
imp 4179 89
all 4180
imp 4181 89
+ 3774 118
= 958 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4182 4188
imp 4189 89
* 2571 773
s 4191
= 7 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 5
= 958 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
= 562 246
= 809 2634
imp 4207 89
all 4208
imp 4209 89
= 59 1476
imp 4211 89
all 4212
imp 4213 89
= 1 2634
imp 1398 4215
imp 4214 4216
all 4217
imp 4218 89
imp 4210 4219
imp 4220 89
* 2634 1
= 4222 1445
imp 4223 89
all 4224
imp 4225 89
= 4222 17
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4226 4231
imp 4232 89
imp 4233 89
imp 4221 4234
imp 4235 89
s 3902
* 4237 1047
= 4238 1382
imp 4239 1520
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4236 4280
imp 4236 89
imp 4282 1579
imp 4283 89
imp 4281 4284
imp 4285 89
imp 375 4286
imp 3302 4287
all 4288
all 4289
imp 4290 89
imp 1381 4291
imp 4292 89
imp 4293 89
imp 4206 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4205 4308
imp 4190 4309
imp 4178 4310
+ 1919 1
= 4312 1047
imp 4313 89
all 4314
imp 4315 89
= 175 3996
imp 4317 89
all 4318
imp 4319 89
+ 4001 17
= 1425 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4320 4326
imp 4327 89
s 1919
* 4329 958
s 4330
= 7 4331
imp 4332 89
all 4333
imp 4334 89
* 1 4331
+ 4336 5
= 1425 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4335 4342
imp 4343 89
= 175 3668
imp 4345 89
all 4346
imp 4347 89
= 809 1476
imp 4349 89
all 4350
imp 4351 89
= 59 1383
imp 4353 89
all 4354
imp 4355 89
= 1 1476
imp 1398 4357
imp 4356 4358
all 4359
imp 4360 89
imp 4352 4361
imp 4362 89
* 1476 1
= 4364 1452
imp 4365 89
all 4366
imp 4367 89
= 4364 17
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4368 4373
imp 4374 89
imp 4375 89
imp 4363 4376
imp 4377 89
v n25
s 4379
* 4380 1047
= 4381 1382
imp 4382 1520
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4378 4423
imp 4378 89
imp 4425 1579
imp 4426 89
imp 4424 4427
imp 4428 89
imp 375 4429
imp 4348 4430
all 4431
all 4432
imp 4433 89
imp 1381 4434
imp 4435 89
imp 4436 89
imp 1380 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4344 4451
imp 4328 4452
imp 4316 4453
all 4454
= 715 1158
imp 4456 89
all 4457
imp 4458 89
* 333 1425
s 4460
= 175 4461
imp 4462 89
all 4463
imp 4464 89
* 1 4461
+ 4466 17
= 1047 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4465 4472
imp 4473 89
* 1364 1425
s 4475
= 7 4476
imp 4477 89
all 4478
imp 4479 89
* 1 4476
+ 4481 5
= 1047 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4480 4487
imp 4488 89
= 175 3895
imp 4490 89
all 4491
imp 4492 89
= 1406 1815
imp 4494 89
all 4495
imp 4496 89
imp 4497 1415
imp 4498 89
imp 4499 89
imp 1405 4500
imp 4501 89
imp 4502 1561
imp 4502 89
imp 4504 1579
imp 4505 89
imp 4503 4506
imp 4507 89
imp 375 4508
imp 4493 4509
all 4510
all 4511
imp 4512 89
imp 1381 4513
imp 4514 89
imp 4515 89
imp 1380 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4489 4530
imp 4474 4531
imp 4459 4532
all 4533
all 4534
spec 4535 133 3589
spec 4455 5 4536
spec 4311 1 4537
mp 4173 4538 3589
mp 4169 4539 3589
mp 3828 4540 3589
= 809 896
imp 4542 89
all 4543
imp 4544 89
= 59 1919
imp 4546 89
all 4547
imp 4548 89
= 1 896
imp 1398 4550
imp 4549 4551
all 4552
imp 4553 89
imp 4545 4554
imp 4555 89
* 896 1
= 4557 1047
imp 4558 89
all 4559
imp 4560 89
= 4557 414
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4561 4566
imp 4567 89
imp 4568 89
imp 4556 4569
imp 4570 89
* 3298 1047
= 4572 1694
* 1422 3902
s 4574
= 2851 4575
imp 4576 89
all 4577
imp 4578 89
* 1 4575
+ 4580 234
= 4379 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4579 4586
imp 4587 89
* 3895 5
s 4589
= 3034 4590
imp 4591 89
all 4592
imp 4593 89
* 1 4590
+ 4595 3032
= 17 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4594 4601
imp 4602 89
imp 4603 89
imp 4588 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4588 3071
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
= 1280 1512
imp 4621 89
imp 4620 4622
imp 4623 89
imp 4624 89
imp 4612 4625
imp 4626 89
imp 4627 89
imp 4573 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4571 4669
imp 4571 89
* 2059 1425
s 4672
= 2851 4673
imp 4674 89
all 4675
imp 4676 89
* 1 4673
+ 4678 234
= 1047 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4677 4684
imp 4685 89
* 1919 5
s 4687
= 4174 4688
imp 4689 89
all 4690
imp 4691 89
* 1 4688
+ 4693 562
= 17 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4692 4699
imp 4700 89
imp 4701 89
imp 4686 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
= 773 1226
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4710 4730
imp 4731 89
imp 4671 4732
imp 4733 89
imp 4670 4734
imp 4735 89
= 809 1919
imp 4737 89
all 4738
imp 4739 89
= 59 2059
imp 4741 89
all 4742
imp 4743 89
= 1 1919
imp 1398 4745
imp 4744 4746
all 4747
imp 4748 89
imp 4740 4749
imp 4750 89
* 1919 1
= 4752 1158
imp 4753 89
all 4754
imp 4755 89
= 4752 562
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4756 4761
imp 4762 89
imp 4763 89
imp 4751 4764
imp 4765 89
* 3668 1047
= 4767 1445
s 3446
* 4769 4379
s 4770
= 2851 4771
imp 4772 89
all 4773
imp 4774 89
v n26
* 1 4771
+ 4777 234
= 4776 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4775 4783
imp 4784 89
* 1422 5
s 4786
= 3034 4787
imp 4788 89
all 4789
imp 4790 89
* 1 4787
+ 4792 3032
= 17 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4791 4798
imp 4799 89
imp 4800 89
imp 4785 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4785 3071
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
= 1694 1512
imp 4818 89
imp 4817 4819
imp 4820 89
imp 4821 89
imp 4809 4822
imp 4823 89
imp 4824 89
imp 4768 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4766 4866
imp 4766 89
* 1275 1047
s 4869
= 2851 4870
imp 4871 89
all 4872
imp 4873 89
* 1 4870
+ 4875 234
= 1158 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4874 4881
imp 4882 89
* 2059 5
s 4884
= 4312 4885
imp 4886 89
all 4887
imp 4888 89
* 1 4885
+ 4890 569
= 17 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4889 4896
imp 4897 89
imp 4898 89
imp 4883 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
= 958 1226
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4907 4927
imp 4928 89
imp 4868 4929
imp 4930 89
imp 4867 4931
imp 4932 89
= 809 2059
imp 4934 89
all 4935
imp 4936 89
= 59 1275
imp 4938 89
all 4939
imp 4940 89
= 1 2059
imp 1398 4942
imp 4941 4943
all 4944
imp 4945 89
imp 4937 4946
imp 4947 89
* 2059 1
= 4949 1382
imp 4950 89
all 4951
imp 4952 89
= 4949 569
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4953 4958
imp 4959 89
imp 4960 89
imp 4948 4961
imp 4962 89
* 3895 1047
= 4964 1452
* 4087 4776
s 4966
= 2851 4967
imp 4968 89
all 4969
imp 4970 89
v n27
* 1 4967
+ 4973 234
= 4972 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4971 4979
imp 4980 89
* 4769 5
s 4982
= 3034 4983
imp 4984 89
all 4985
imp 4986 89
* 1 4983
+ 4988 3032
= 17 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4987 4994
imp 4995 89
imp 4996 89
imp 4981 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 4981 3071
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
= 1445 1512
imp 5014 89
imp 5013 5015
imp 5016 89
imp 5017 89
imp 5005 5018
imp 5019 89
imp 5020 89
imp 4965 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 4963 5062
imp 4963 89
+ 2059 1
= 5065 2882
imp 5066 89
all 5067
imp 5068 89
+ 2887 740
= 17 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
imp 5077 89
imp 2866 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
= 1425 1226
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5086 5106
imp 5107 89
imp 5064 5108
imp 5109 89
imp 5063 5110
imp 5111 89
= 1406 740
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 2375 5117
imp 5118 89
imp 5119 89
imp 1405 5120
imp 5121 89
= 1423 1815
* 4237 4972
s 5124
= 2851 5125
imp 5126 89
all 5127
imp 5128 89
v n28
* 1 5125
+ 5131 234
= 5130 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5129 5137
imp 5138 89
* 4087 5
s 5140
= 3034 5141
imp 5142 89
all 5143
imp 5144 89
* 1 5141
+ 5146 3032
= 17 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5145 5152
imp 5153 89
imp 5154 89
imp 5139 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5139 3071
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
= 1452 1512
imp 5172 89
imp 5171 5173
imp 5174 89
imp 5175 89
imp 5163 5176
imp 5177 89
imp 5178 89
imp 5123 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5122 5220
imp 5122 89
* 2463 1382
s 5223
= 2851 5224
imp 5225 89
all 5226
imp 5227 89
* 1 5224
+ 5229 234
= 1443 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5228 5235
imp 5236 89
+ 1275 1
* 1392 5
s 5239
= 5238 5240
imp 5241 89
all 5242
imp 5243 89
* 1 5240
+ 5245 773
= 17 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5244 5251
imp 5252 89
imp 5253 89
imp 5237 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
= 1047 1226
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
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5262 5282
imp 5283 89
imp 5222 5284
imp 5285 89
imp 5221 5286
imp 5287 89
= 232 4870
imp 5289 89
all 5290
imp 5291 89
+ 4875 230
= 1158 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5292 5298
imp 5299 89
s 1275
* 5301 1047
s 5302
= 2851 5303
imp 5304 89
all 5305
imp 5306 89
* 1 5303
+ 5308 234
= 1158 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5307 5314
imp 5315 89
s 2463
* 5317 1382
s 5318
= 2851 5319
imp 5320 89
all 5321
imp 5322 89
* 1 5319
+ 5324 234
= 1443 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5323 5330
imp 5331 89
imp 5332 5254
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
= 809 1392
imp 5340 89
all 5341
imp 5342 89
= 59 2463
imp 5344 89
all 5345
imp 5346 89
= 1 1392
imp 1398 5348
imp 5347 5349
all 5350
imp 5351 89
imp 5343 5352
imp 5353 89
* 1392 1
= 5355 1280
imp 5356 89
all 5357
imp 5358 89
= 5355 773
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5359 5364
imp 5365 89
imp 5366 89
imp 5354 5367
imp 5368 89
* 4769 1047
= 5370 1421
* 4380 5130
s 5372
= 2851 5373
imp 5374 89
all 5375
imp 5376 89
v n29
* 1 5373
+ 5379 234
= 5378 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5377 5385
imp 5386 89
* 4237 5
s 5388
= 3034 5389
imp 5390 89
all 5391
imp 5392 89
* 1 5389
+ 5394 3032
= 17 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5393 5400
imp 5401 89
imp 5402 89
imp 5387 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5387 3071
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
= 1815 1512
imp 5420 89
imp 5419 5421
imp 5422 89
imp 5423 89
imp 5411 5424
imp 5425 89
imp 5426 89
imp 5371 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5369 5468
imp 5369 89
* 2634 1443
s 5471
= 2851 5472
imp 5473 89
all 5474
imp 5475 89
* 1 5472
+ 5477 234
= 1280 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5476 5483
imp 5484 89
+ 1392 1
* 2463 5
s 5487
= 5486 5488
imp 5489 89
all 5490
imp 5491 89
* 1 5488
+ 5493 958
= 17 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5492 5499
imp 5500 89
imp 5501 89
imp 5485 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
= 1158 1226
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5510 5530
imp 5531 89
imp 5470 5532
imp 5533 89
imp 5469 5534
imp 5535 89
= 4072 958
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 4076 5541
imp 5542 89
imp 5543 89
imp 4071 5544
imp 5545 89
= 4088 3446
s 4776
* 5548 5378
s 5549
= 2851 5550
imp 5551 89
all 5552
imp 5553 89
v n30
* 1 5550
+ 5556 234
= 5555 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5554 5562
imp 5563 89
* 4380 5
s 5565
= 3034 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 3032
= 17 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
imp 5579 89
imp 5564 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5564 3071
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
= 1421 1512
imp 5597 89
imp 5596 5598
imp 5599 89
imp 5600 89
imp 5588 5601
imp 5602 89
imp 5603 89
imp 5547 5604
imp 5605 89
imp 5606 89
all 5607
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
imp 5546 5645
imp 5546 89
= 2851 1980
imp 5648 89
all 5649
imp 5650 89
+ 1985 234
= 1694 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5651 5657
imp 5658 89
+ 2463 1
* 2634 5
s 5661
= 5660 5662
imp 5663 89
all 5664
imp 5665 89
* 1 5662
+ 5667 1425
= 17 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5666 5673
imp 5674 89
imp 5675 89
imp 5659 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
= 1382 1226
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5684 5704
imp 5705 89
imp 5647 5706
imp 5707 89
imp 5646 5708
imp 5709 89
= 5 118
= 1 17
imp 5712 89
imp 5711 5713
imp 5714 89
* 4087 1445
s 5716
= 1442 5717
imp 5718 89
all 5719
imp 5720 89
* 1 5717
+ 5722 1440
= 1452 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
imp 1491 5598
imp 5731 89
imp 5732 89
imp 5730 5733
imp 5734 89
imp 5735 89
imp 5547 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5546 5777
* 1392 414
s 5779
= 5238 5780
imp 5781 89
all 5782
imp 5783 89
* 1 5780
+ 5785 773
= 562 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5784 5791
imp 5792 89
imp 5793 5704
imp 5794 89
imp 5647 5795
imp 5796 89
imp 5778 5797
imp 5798 89
mp 5778 3589 3589
intro 5800
intro 5801
mp 5798 3589 5802
intro 5803
dne 5804
mp 5546 5805 3589
= 4238 3675
s 4972
* 5808 5555
s 5809
= 2851 5810
imp 5811 89
all 5812
imp 5813 89
v n31
* 1 5810
+ 5816 234
= 5815 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5814 5822
imp 5823 89
* 5548 5
s 5825
= 3034 5826
imp 5827 89
all 5828
imp 5829 89
* 1 5826
+ 5831 3032
= 17 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
imp 5839 89
imp 5824 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5824 3071
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
= 3446 1512
imp 5857 89
imp 5856 5858
imp 5859 89
imp 5860 89
imp 5848 5861
imp 5862 89
imp 5863 89
imp 5807 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
= 4381 3902
s 5130
* 5907 5815
s 5908
= 2851 5909
imp 5910 89
all 5911
imp 5912 89
v n32
* 1 5909
+ 5915 234
= 5914 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5913 5921
imp 5922 89
* 5808 5
s 5924
= 3034 5925
imp 5926 89
all 5927
imp 5928 89
* 1 5925
+ 5930 3032
= 17 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5929 5936
imp 5937 89
imp 5938 89
imp 5923 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5923 3071
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
= 3675 1512
imp 5956 89
imp 5955 5957
imp 5958 89
imp 5959 89
imp 5947 5960
imp 5961 89
imp 5962 89
imp 5906 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
* 5548 1047
= 6005 4379
s 5378
* 6007 5914
s 6008
= 2851 6009
imp 6010 89
all 6011
imp 6012 89
v n33
* 1 6009
+ 6015 234
= 6014 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6013 6021
imp 6022 89
* 5907 5
s 6024
= 3034 6025
imp 6026 89
all 6027
imp 6028 89
* 1 6025
+ 6030 3032
= 17 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6029 6036
imp 6037 89
imp 6038 89
imp 6023 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6023 3071
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
= 3902 1512
imp 6056 89
imp 6055 6057
imp 6058 89
imp 6059 89
imp 6047 6060
imp 6061 89
imp 6062 89
imp 6006 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
* 5808 1047
= 6105 4776
s 5555
* 6107 6014
s 6108
= 2851 6109
imp 6110 89
all 6111
imp 6112 89
v n34
* 1 6109
+ 6115 234
= 6114 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6113 6121
imp 6122 89
* 6007 5
s 6124
= 3034 6125
imp 6126 89
all 6127
imp 6128 89
* 1 6125
+ 6130 3032
= 17 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6129 6136
imp 6137 89
imp 6138 89
imp 6123 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6123 3071
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
= 4379 1512
imp 6156 89
imp 6155 6157
imp 6158 89
imp 6159 89
imp 6147 6160
imp 6161 89
imp 6162 89
imp 6106 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
* 5907 1047
= 6205 4972
s 5815
* 6207 6114
s 6208
= 2851 6209
imp 6210 89
all 6211
imp 6212 89
v n35
* 1 6209
+ 6215 234
= 6214 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6213 6221
imp 6222 89
* 6107 5
s 6224
= 3034 6225
imp 6226 89
all 6227
imp 6228 89
* 1 6225
+ 6230 3032
= 17 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6229 6236
imp 6237 89
imp 6238 89
imp 6223 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6223 3071
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
= 4776 1512
imp 6256 89
imp 6255 6257
imp 6258 89
imp 6259 89
imp 6247 6260
imp 6261 89
imp 6262 89
imp 6206 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
* 6007 1047
= 6305 5130
s 5914
* 6307 6214
s 6308
= 2851 6309
imp 6310 89
all 6311
imp 6312 89
v n36
* 1 6309
+ 6315 234
= 6314 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6313 6321
imp 6322 89
* 6207 5
s 6324
= 3034 6325
imp 6326 89
all 6327
imp 6328 89
* 1 6325
+ 6330 3032
= 17 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6329 6336
imp 6337 89
imp 6338 89
imp 6323 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6323 3071
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
= 4972 1512
imp 6356 89
imp 6355 6357
imp 6358 89
imp 6359 89
imp 6347 6360
imp 6361 89
imp 6362 89
imp 6306 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
* 6107 1047
= 6405 5378
s 6014
* 6407 6314
s 6408
= 2851 6409
imp 6410 89
all 6411
imp 6412 89
v n37
* 1 6409
+ 6415 234
= 6414 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6413 6421
imp 6422 89
* 6307 5
s 6424
= 3034 6425
imp 6426 89
all 6427
imp 6428 89
* 1 6425
+ 6430 3032
= 17 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6429 6436
imp 6437 89
imp 6438 89
imp 6423 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6423 3071
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
= 5130 1512
imp 6456 89
imp 6455 6457
imp 6458 89
imp 6459 89
imp 6447 6460
imp 6461 89
imp 6462 89
imp 6406 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
* 6207 1047
= 6505 5555
s 6114
* 6507 6414
s 6508
= 2851 6509
imp 6510 89
all 6511
imp 6512 89
v n38
* 1 6509
+ 6515 234
= 6514 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6513 6521
imp 6522 89
* 6407 5
s 6524
= 3034 6525
imp 6526 89
all 6527
imp 6528 89
* 1 6525
+ 6530 3032
= 17 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6529 6536
imp 6537 89
imp 6538 89
imp 6523 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6523 3071
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
= 5378 1512
imp 6556 89
imp 6555 6557
imp 6558 89
imp 6559 89
imp 6547 6560
imp 6561 89
imp 6562 89
imp 6506 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
* 6307 1047
= 6605 5815
s 6214
* 6607 6514
s 6608
= 2851 6609
imp 6610 89
all 6611
imp 6612 89
v n39
* 1 6609
+ 6615 234
= 6614 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6613 6621
imp 6622 89
* 6507 5
s 6624
= 3034 6625
imp 6626 89
all 6627
imp 6628 89
* 1 6625
+ 6630 3032
= 17 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6629 6636
imp 6637 89
imp 6638 89
imp 6623 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6623 3071
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
= 5555 1512
imp 6656 89
imp 6655 6657
imp 6658 89
imp 6659 89
imp 6647 6660
imp 6661 89
imp 6662 89
imp 6606 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
* 6407 1047
= 6705 5914
s 6314
* 6707 6614
s 6708
= 2851 6709
imp 6710 89
all 6711
imp 6712 89
v n40
* 1 6709
+ 6715 234
= 6714 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6713 6721
imp 6722 89
* 6607 5
s 6724
= 3034 6725
imp 6726 89
all 6727
imp 6728 89
* 1 6725
+ 6730 3032
= 17 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6729 6736
imp 6737 89
imp 6738 89
imp 6723 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6723 3071
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
= 5815 1512
imp 6756 89
imp 6755 6757
imp 6758 89
imp 6759 89
imp 6747 6760
imp 6761 89
imp 6762 89
imp 6706 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
* 6507 1047
= 6805 6014
s 6414
* 6807 6714
s 6808
= 2851 6809
imp 6810 89
all 6811
imp 6812 89
v n41
* 1 6809
+ 6815 234
= 6814 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6813 6821
imp 6822 89
* 6707 5
s 6824
= 3034 6825
imp 6826 89
all 6827
imp 6828 89
* 1 6825
+ 6830 3032
= 17 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6829 6836
imp 6837 89
imp 6838 89
imp 6823 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6823 3071
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
= 5914 1512
imp 6856 89
imp 6855 6857
imp 6858 89
imp 6859 89
imp 6847 6860
imp 6861 89
imp 6862 89
imp 6806 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
* 6607 1047
= 6905 6114
s 6514
* 6907 6814
s 6908
= 2851 6909
imp 6910 89
all 6911
imp 6912 89
v n42
* 1 6909
+ 6915 234
= 6914 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6913 6921
imp 6922 89
* 6807 5
s 6924
= 3034 6925
imp 6926 89
all 6927
imp 6928 89
* 1 6925
+ 6930 3032
= 17 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 6929 6936
imp 6937 89
imp 6938 89
imp 6923 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6923 3071
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
= 6014 1512
imp 6956 89
imp 6955 6957
imp 6958 89
imp 6959 89
imp 6947 6960
imp 6961 89
imp 6962 89
imp 6906 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
* 6707 1047
= 7005 6214
s 6614
* 7007 6914
s 7008
= 2851 7009
imp 7010 89
all 7011
imp 7012 89
v n43
* 1 7009
+ 7015 234
= 7014 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7013 7021
imp 7022 89
* 6907 5
s 7024
= 3034 7025
imp 7026 89
all 7027
imp 7028 89
* 1 7025
+ 7030 3032
= 17 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7029 7036
imp 7037 89
imp 7038 89
imp 7023 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7023 3071
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
= 6114 1512
imp 7056 89
imp 7055 7057
imp 7058 89
imp 7059 89
imp 7047 7060
imp 7061 89
imp 7062 89
imp 7006 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
* 6607 3902
= 7105 6114
= 2880 5925
imp 7107 89
all 7108
imp 7109 89
+ 5930 2878
= 17 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7110 7116
imp 7117 89
imp 7118 89
imp 6923 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 6957
imp 7128 89
imp 7129 89
imp 6947 7130
imp 7131 89
imp 7132 89
imp 7106 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
spec 7102 1047 3589
* 6507 3675
= 7173 6014
+ 4379 3029
* 7175 7175
+ 7176 4379
s 7177
+ 7178 1
= 7179 6825
imp 7180 89
all 7181
imp 7182 89
+ 6830 7177
= 17 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7183 7189
imp 7190 89
imp 7191 89
imp 6823 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
= 2880 5826
imp 7201 89
all 7202
imp 7203 89
+ 5831 2878
= 17 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7204 7210
imp 7211 89
imp 7212 89
imp 6823 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
* 3446 133
+ 7222 1509
* 7223 7223
+ 7224 7222
= 5914 7225
imp 7226 89
imp 7221 7227
imp 7228 89
imp 7229 89
imp 7200 7230
imp 7231 89
imp 7232 89
imp 7174 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
spec 7169 1425 3589
* 6407 3446
= 7270 5914
+ 3675 3026
* 7272 7272
+ 7273 3675
+ 3902 7274
* 7275 7275
+ 7276 3902
s 7277
+ 7278 1
= 7279 6725
imp 7280 89
all 7281
imp 7282 89
+ 6730 7277
= 17 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7283 7289
imp 7290 89
imp 7291 89
imp 6723 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
= 2880 5566
imp 7301 89
all 7302
imp 7303 89
+ 5571 2878
= 17 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7304 7310
imp 7311 89
imp 7312 89
imp 6723 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
* 1421 133
* 1815 414
+ 7323 1506
* 7324 7324
+ 7325 7323
+ 7322 7326
* 7327 7327
+ 7328 7322
= 5815 7329
imp 7330 89
imp 7321 7331
imp 7332 89
imp 7333 89
imp 7300 7334
imp 7335 89
imp 7336 89
imp 7271 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
spec 7266 958 3589
* 6307 1421
= 7371 5815
+ 1421 3023
* 7373 7373
+ 7374 1421
+ 3446 7375
* 7376 7376
+ 7377 3446
+ 3675 7378
* 7379 7379
+ 7380 3675
s 7381
+ 7382 1
= 7383 6625
imp 7384 89
all 7385
imp 7386 89
+ 6630 7381
= 17 7388
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 7387 7393
imp 7394 89
imp 7395 89
imp 6623 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
= 2880 5389
imp 7405 89
all 7406
imp 7407 89
+ 5394 2878
= 17 7409
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 7408 7414
imp 7415 89
imp 7416 89
imp 6623 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
* 1815 133
* 1452 414
+ 1445 17
+ 7428 1503
* 7429 7429
+ 7430 7428
+ 7427 7431
* 7432 7432
+ 7433 7427
+ 7426 7434
* 7435 7435
+ 7436 7426
= 5555 7437
imp 7438 89
imp 7425 7439
imp 7440 89
imp 7441 89
imp 7404 7442
imp 7443 89
imp 7444 89
imp 7372 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
spec 7367 773 3589
* 6207 1815
= 7476 5555
+ 1452 3020
* 7478 7478
+ 7479 1452
+ 1815 7480
* 7481 7481
+ 7482 1815
+ 1421 7483
* 7484 7484
+ 7485 1421
+ 3446 7486
* 7487 7487
+ 7488 3446
s 7489
+ 7490 1
= 7491 6525
imp 7492 89
all 7493
imp 7494 89
+ 6530 7489
= 17 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7495 7501
imp 7502 89
imp 7503 89
imp 6523 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
= 2880 5141
imp 7513 89
all 7514
imp 7515 89
+ 5146 2878
= 17 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7516 7522
imp 7523 89
imp 7524 89
imp 6523 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
* 1452 133
* 1445 414
+ 1694 17
+ 1280 118
+ 7537 1500
* 7538 7538
+ 7539 7537
+ 7536 7540
* 7541 7541
+ 7542 7536
+ 7535 7543
* 7544 7544
+ 7545 7535
+ 7534 7546
* 7547 7547
+ 7548 7534
= 5378 7549
imp 7550 89
imp 7533 7551
imp 7552 89
imp 7553 89
imp 7512 7554
imp 7555 89
imp 7556 89
imp 7477 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
spec 7472 740 3589
* 6107 1452
= 7585 5378
+ 1694 773
* 7587 7587
+ 7588 1694
+ 1445 7589
* 7590 7590
+ 7591 1445
+ 1452 7592
* 7593 7593
+ 7594 1452
+ 1815 7595
* 7596 7596
+ 7597 1815
+ 1421 7598
* 7599 7599
+ 7600 1421
s 7601
+ 7602 1
= 7603 6425
imp 7604 89
all 7605
imp 7606 89
+ 6430 7601
= 17 7608
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 7607 7613
imp 7614 89
imp 7615 89
imp 6423 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
= 2880 4983
imp 7625 89
all 7626
imp 7627 89
+ 4988 2878
= 17 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7628 7634
imp 7635 89
imp 7636 89
imp 6423 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
* 1445 133
* 1694 414
+ 1280 17
+ 1443 118
+ 1382 1
+ 7650 1497
* 7651 7651
+ 7652 7650
+ 7649 7653
* 7654 7654
+ 7655 7649
+ 7648 7656
* 7657 7657
+ 7658 7648
+ 7647 7659
* 7660 7660
+ 7661 7647
+ 7646 7662
* 7663 7663
+ 7664 7646
= 5130 7665
imp 7666 89
imp 7645 7667
imp 7668 89
imp 7669 89
imp 7624 7670
imp 7671 89
imp 7672 89
imp 7586 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
spec 7581 569 3589
* 6007 1445
= 7698 5130
+ 1280 1443
* 7700 7700
+ 7701 1280
+ 1694 7702
* 7703 7703
+ 7704 1694
+ 1445 7705
* 7706 7706
+ 7707 1445
+ 1452 7708
* 7709 7709
+ 7710 1452
+ 1815 7711
* 7712 7712
+ 7713 1815
s 7714
+ 7715 1
= 7716 6325
imp 7717 89
all 7718
imp 7719 89
+ 6330 7714
= 17 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7720 7726
imp 7727 89
imp 7728 89
imp 6323 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
= 2880 4787
imp 7738 89
all 7739
imp 7740 89
+ 4792 2878
= 17 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7741 7747
imp 7748 89
imp 7749 89
imp 6323 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
* 1694 133
* 1280 414
+ 1443 17
+ 1382 118
+ 1158 1
+ 1047 5
+ 7763 7764
* 7765 7765
+ 7766 7763
+ 7762 7767
* 7768 7768
+ 7769 7762
+ 7761 7770
* 7771 7771
+ 7772 7761
+ 7760 7773
* 7774 7774
+ 7775 7760
+ 7759 7776
* 7777 7777
+ 7778 7759
= 4972 7779
imp 7780 89
imp 7758 7781
imp 7782 89
imp 7783 89
imp 7737 7784
imp 7785 89
imp 7786 89
imp 7699 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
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
spec 7694 562 3589
* 5907 1694
= 7809 4972
+ 1443 1382
* 7811 7811
+ 7812 1443
+ 1280 7813
* 7814 7814
+ 7815 1280
+ 1694 7816
* 7817 7817
+ 7818 1694
+ 1445 7819
* 7820 7820
+ 7821 1445
+ 1452 7822
* 7823 7823
+ 7824 1452
s 7825
+ 7826 1
= 7827 6225
imp 7828 89
all 7829
imp 7830 89
+ 6230 7825
= 17 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7831 7837
imp 7838 89
imp 7839 89
imp 6223 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
+ 1158 2875
* 7849 7849
+ 7850 1158
s 7851
+ 7852 1
= 7853 4590
imp 7854 89
all 7855
imp 7856 89
+ 4595 7851
= 17 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7857 7863
imp 7864 89
imp 7865 89
imp 6223 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
* 1280 133
* 1443 958
+ 1382 17
+ 1158 118
+ 1047 1
+ 1425 5
+ 7879 7880
* 7881 7881
+ 7882 7879
+ 7878 7883
* 7884 7884
+ 7885 7878
+ 7877 7886
* 7887 7887
+ 7888 7877
+ 7876 7889
* 7890 7890
+ 7891 7876
+ 7875 7892
* 7893 7893
+ 7894 7875
= 4776 7895
imp 7896 89
imp 7874 7897
imp 7898 89
imp 7899 89
imp 7848 7900
imp 7901 89
imp 7902 89
imp 7810 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
spec 7805 414 3589
* 5808 1280
= 7922 4776
+ 1382 1158
* 7924 7924
+ 7925 1382
+ 1443 7926
* 7927 7927
+ 7928 1443
+ 1280 7929
* 7930 7930
+ 7931 1280
+ 1694 7932
* 7933 7933
+ 7934 1694
+ 1445 7935
* 7936 7936
+ 7937 1445
s 7938
+ 7939 1
= 7940 6125
imp 7941 89
all 7942
imp 7943 89
+ 6130 7938
= 17 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7944 7950
imp 7951 89
imp 7952 89
imp 6123 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
+ 1425 2872
* 7962 7962
+ 7963 1425
+ 1047 7964
* 7965 7965
+ 7966 1047
s 7967
+ 7968 1
= 7969 3913
imp 7970 89
all 7971
imp 7972 89
+ 3918 7967
= 17 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7973 7979
imp 7980 89
imp 7981 89
imp 6123 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
* 1443 740
* 1382 773
+ 1158 17
+ 1047 118
+ 1425 1
+ 958 5
+ 7995 7996
* 7997 7997
+ 7998 7995
+ 7994 7999
* 8000 8000
+ 8001 7994
+ 7993 8002
* 8003 8003
+ 8004 7993
+ 7992 8005
* 8006 8006
+ 8007 7992
+ 7991 8008
* 8009 8009
+ 8010 7991
= 4379 8011
imp 8012 89
imp 7990 8013
imp 8014 89
imp 8015 89
imp 7961 8016
imp 8017 89
imp 8018 89
imp 7923 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
spec 7918 133 3589
* 5548 1443
= 8035 4379
+ 1158 1047
* 8037 8037
+ 8038 1158
+ 1382 8039
* 8040 8040
+ 8041 1382
+ 1443 8042
* 8043 8043
+ 8044 1443
+ 1280 8045
* 8046 8046
+ 8047 1280
+ 1694 8048
* 8049 8049
+ 8050 1694
s 8051
+ 8052 1
= 8053 6025
imp 8054 89
all 8055
imp 8056 89
+ 6030 8051
= 17 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8057 8063
imp 8064 89
imp 8065 89
imp 6023 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
+ 773 2869
* 8075 8075
+ 8076 773
+ 958 8077
* 8078 8078
+ 8079 958
+ 1425 8080
* 8081 8081
+ 8082 1425
s 8083
+ 8084 1
= 8085 3686
imp 8086 89
all 8087
imp 8088 89
+ 3691 8083
= 17 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 8089 8095
imp 8096 89
imp 8097 89
imp 6023 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
* 1382 569
* 1158 740
+ 1047 17
+ 1425 562
+ 958 1
+ 773 5
+ 8111 8112
* 8113 8113
+ 8114 8111
+ 8110 8115
* 8116 8116
+ 8117 8110
+ 8109 8118
* 8119 8119
+ 8120 8109
+ 8108 8121
* 8122 8122
+ 8123 8108
+ 8107 8124
* 8125 8125
+ 8126 8107
= 3902 8127
imp 8128 89
imp 8106 8129
imp 8130 89
imp 8131 89
imp 8074 8132
imp 8133 89
imp 8134 89
imp 8036 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
spec 8031 118 3589
* 4380 1382
= 8148 3902
+ 1047 1425
* 8150 8150
+ 8151 1047
+ 1158 8152
* 8153 8153
+ 8154 1158
+ 1382 8155
* 8156 8156
+ 8157 1382
+ 1443 8158
* 8159 8159
+ 8160 1443
+ 1280 8161
* 8162 8162
+ 8163 1280
s 8164
+ 8165 1
= 8166 5925
imp 8167 89
all 8168
imp 8169 89
+ 5930 8164
= 17 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 8170 8176
imp 8177 89
imp 8178 89
imp 5923 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
+ 569 230
* 8188 8188
+ 8189 569
+ 740 8190
* 8191 8191
+ 8192 740
+ 773 8193
* 8194 8194
+ 8195 773
+ 958 8196
* 8197 8197
+ 8198 958
s 8199
+ 8200 1
= 8201 3457
imp 8202 89
all 8203
imp 8204 89
+ 3462 8199
= 17 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8205 8211
imp 8212 89
imp 8213 89
imp 5923 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
* 1158 562
* 1047 569
+ 1425 133
+ 958 414
+ 773 1
+ 740 5
+ 8227 8228
* 8229 8229
+ 8230 8227
+ 8226 8231
* 8232 8232
+ 8233 8226
+ 8225 8234
* 8235 8235
+ 8236 8225
+ 8224 8237
* 8238 8238
+ 8239 8224
+ 8223 8240
* 8241 8241
+ 8242 8223
= 3675 8243
imp 8244 89
imp 8222 8245
imp 8246 89
imp 8247 89
imp 8187 8248
imp 8249 89
imp 8250 89
imp 8149 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
spec 8144 17 3589
* 4237 1158
= 8261 3675
+ 1425 958
* 8263 8263
+ 8264 1425
+ 1047 8265
* 8266 8266
+ 8267 1047
+ 1158 8268
* 8269 8269
+ 8270 1158
+ 1382 8271
* 8272 8272
+ 8273 1382
+ 1443 8274
* 8275 8275
+ 8276 1443
s 8277
+ 8278 1
= 8279 5826
imp 8280 89
all 8281
imp 8282 89
+ 5831 8277
= 17 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 8283 8289
imp 8290 89
imp 8291 89
imp 5824 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
+ 414 118
* 8301 8301
+ 8302 414
+ 562 8303
* 8304 8304
+ 8305 562
+ 569 8306
* 8307 8307
+ 8308 569
+ 740 8309
* 8310 8310
+ 8311 740
+ 773 8312
* 8313 8313
+ 8314 773
s 8315
+ 8316 1
* 2523 5
s 8318
= 8317 8319
imp 8320 89
all 8321
imp 8322 89
* 1 8319
+ 8324 8315
= 17 8325
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 8323 8330
imp 8331 89
imp 8332 89
imp 5824 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
* 1047 414
* 1425 562
+ 958 118
+ 773 133
+ 740 1
+ 569 17
+ 8346 8347
* 8348 8348
+ 8349 8346
+ 8345 8350
* 8351 8351
+ 8352 8345
+ 8344 8353
* 8354 8354
+ 8355 8344
+ 8343 8356
* 8357 8357
+ 8358 8343
+ 8342 8359
* 8360 8360
+ 8361 8342
= 3446 8362
imp 8363 89
imp 8341 8364
imp 8365 89
imp 8366 89
imp 8300 8367
imp 8368 89
imp 8369 89
imp 8262 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
spec 8257 5 3589
spec 8373 1 3589
mp 5547 3589 3589
+ 1815 5
* 8379 8379
+ 8380 1815
s 8381
+ 8382 1
= 8383 5373
imp 8384 89
all 8385
imp 8386 89
+ 5379 8381
= 5378 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8387 8393
imp 8394 89
+ 773 740
* 8396 8396
+ 8397 773
+ 958 8398
* 8399 8399
+ 8400 958
+ 1425 8401
* 8402 8402
+ 8403 1425
+ 1047 8404
* 8405 8405
+ 8406 1047
+ 1158 8407
* 8408 8408
+ 8409 1158
s 8410
+ 8411 1
= 8412 5389
imp 8413 89
all 8414
imp 8415 89
+ 5394 8410
= 1815 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8416 8422
imp 8423 89
imp 8424 89
imp 8395 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
spec 5586 1445 3589
+ 1452 1445
* 8432 8432
+ 8433 1452
s 8434
+ 8435 1
= 8436 5125
imp 8437 89
all 8438
imp 8439 89
+ 5131 8434
= 5130 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8440 8446
imp 8447 89
imp 5730 89
imp 8448 8449
imp 8450 89
spec 8428 1694 3589
mp 8448 3589 3589
mp 5730 8453 3589
intro 8454
mp 8451 8452 8455
intro 8456
mp 8430 8431 8457
intro 8458
mp 5588 3589 8459
+ 133 246
* 8461 8461
+ 8462 133
+ 414 8463
* 8464 8464
+ 8465 414
+ 562 8466
* 8467 8467
+ 8468 562
+ 569 8469
* 8470 8470
+ 8471 569
s 8472
+ 8473 1
* 1383 5
s 8475
= 8474 8476
imp 8477 89
all 8478
imp 8479 89
* 1 8476
+ 8481 8472
= 1815 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8480 8487
imp 8488 89
imp 8489 89
imp 8395 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
spec 5594 1445 3589
imp 1491 89
imp 8448 8497
imp 8498 89
spec 8493 1694 3589
mp 1491 8453 3589
intro 8501
mp 8499 8500 8502
intro 8503
mp 8495 8496 8504
intro 8505
mp 5596 3589 8506
mp 5597 8507 3589
intro 8508
mp 5600 8460 8509
intro 8510
mp 5603 8378 8511
intro 8512
mp 5606 8377 8513
intro 8514
mp 8375 8376 8515
intro 8516
mp 8259 8260 8517
intro 8518
mp 8146 8147 8519
intro 8520
mp 8033 8034 8521
intro 8522
mp 7920 7921 8523
intro 8524
mp 7807 7808 8525
intro 8526
mp 7696 7697 8527
intro 8528
mp 7583 7584 8529
intro 8530
mp 7474 7475 8531
intro 8532
mp 7369 7370 8533
intro 8534
mp 7268 7269 8535
intro 8536
mp 7171 7172 8537
intro 8538
intro 8539
mp 5597 3589 3589
intro 8541
intro 8542
mp 5731 3589 8543
intro 8544
dne 8545
mp 5597 8540 8546
intro 8547
mp 1491 3589 3589
intro 8549
intro 8550
mp 5731 3589 8551
intro 8552
dne 8553
mp 1491 8548 8554
intro 8555
mp 5732 3589 3589
intro 8557
intro 8558
mp 5734 3589 8559
intro 8560
dne 8561
mp 5732 8556 8562
intro 8563
mp 5730 3589 3589
intro 8565
intro 8566
mp 5734 3589 8567
intro 8568
dne 8569
mp 5730 8564 8570
intro 8571
mp 5735 3589 3589
intro 8573
intro 8574
mp 5737 3589 8575
intro 8576
dne 8577
mp 5735 8572 8578
intro 8579
intro 8378
intro 8581
mp 5737 3589 8582
intro 8583
dne 8584
mp 5547 8580 8585
intro 8586
mp 5738 8587 3589
mp 7104 3589 8588
intro 8589
gen 8590
mp 5740 3589 8591
intro 8592
dne 8593
mp 7004 3589 8594
intro 8595
gen 8596
mp 5743 3589 8597
intro 8598
dne 8599
mp 6904 3589 8600
intro 8601
gen 8602
mp 5746 3589 8603
intro 8604
dne 8605
mp 6804 3589 8606
intro 8607
gen 8608
mp 5749 3589 8609
intro 8610
dne 8611
mp 6704 3589 8612
intro 8613
gen 8614
mp 5752 3589 8615
intro 8616
dne 8617
mp 6604 3589 8618
intro 8619
gen 8620
mp 5755 3589 8621
intro 8622
dne 8623
mp 6504 3589 8624
intro 8625
gen 8626
mp 5758 3589 8627
intro 8628
dne 8629
mp 6404 3589 8630
intro 8631
gen 8632
mp 5761 3589 8633
intro 8634
dne 8635
mp 6304 3589 8636
intro 8637
gen 8638
mp 5764 3589 8639
intro 8640
dne 8641
mp 6204 3589 8642
intro 8643
gen 8644
mp 5767 3589 8645
intro 8646
dne 8647
mp 6104 3589 8648
intro 8649
gen 8650
mp 5770 3589 8651
intro 8652
dne 8653
mp 6004 3589 8654
intro 8655
gen 8656
mp 5773 3589 8657
intro 8658
dne 8659
mp 5905 3589 8660
intro 8661
gen 8662
mp 5776 5806 8663
intro 8664
dne 8665
intro 8666
mp 5646 3589 8667
+ 569 5
* 8669 8669
+ 8670 569
s 8671
+ 8672 1
= 8673 5472
imp 8674 89
all 8675
imp 8676 89
+ 5477 8671
= 1280 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 8677 8683
imp 8684 89
= 569 5494
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 5492 8690
imp 8691 89
imp 8692 89
imp 8685 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
spec 5682 414 3589
+ 562 414
* 8700 8700
+ 8701 562
s 8702
+ 8703 1
= 8704 5224
imp 8705 89
all 8706
imp 8707 89
+ 5229 8702
= 1443 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8708 8714
imp 8715 89
imp 5793 89
imp 8716 8717
imp 8718 89
spec 8696 133 3589
mp 8716 3589 3589
mp 5793 8721 3589
intro 8722
mp 8719 8720 8723
intro 8724
mp 8698 8699 8725
intro 8726
mp 5684 3589 8727
mp 5703 8728 3589
intro 8729
intro 8730
mp 5703 3589 3589
intro 8732
intro 8733
mp 5794 3589 8734
intro 8735
dne 8736
mp 5703 8731 8737
intro 8738
mp 5793 3589 3589
intro 8740
intro 8741
mp 5794 3589 8742
intro 8743
dne 8744
mp 5793 8739 8745
intro 8746
mp 5796 3589 3589
intro 8748
intro 8749
mp 5798 3589 8750
intro 8751
dne 8752
mp 5647 8753 3589
mp 5795 8747 8754
intro 8755
mp 5707 8668 8756
intro 8757
intro 8758
* 1392 118
s 8760
= 5238 8761
imp 8762 89
all 8763
imp 8764 89
* 1 8761
+ 8766 773
= 133 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8765 8772
imp 8773 89
= 5486 2739
imp 8775 89
all 8776
imp 8777 89
= 5660 3298
imp 8779 89
all 8780
imp 8781 89
* 2463 133
s 8783
= 7 8784
imp 8785 89
all 8786
imp 8787 89
* 1 8784
+ 8789 5
= 414 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8788 8795
imp 8796 89
= 4222 1425
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 4226 8802
imp 8803 89
imp 8804 89
imp 4221 8805
imp 8806 89
* 4237 1452
s 8808
= 1442 8809
imp 8810 89
all 8811
imp 8812 89
* 1 8809
+ 8814 1440
= 1815 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8813 8820
imp 8821 89
imp 8822 1850
imp 8823 89
imp 8824 89
imp 5807 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8807 8866
imp 8807 89
* 2463 562
s 8869
= 7 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 5
= 569 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
imp 8883 1577
imp 8884 89
imp 8868 8885
imp 8886 89
imp 8867 8887
imp 8888 89
imp 8797 8889
imp 8782 8890
* 1444 1815
s 8892
= 1442 8893
imp 8894 89
all 8895
imp 8896 89
* 1 8893
+ 8898 1440
= 1421 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 8897 8904
imp 8905 89
* 1476 1815
s 8907
= 1475 8908
imp 8909 89
all 8910
imp 8911 89
* 1 8908
+ 8913 1473
= 1421 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 8912 8919
imp 8920 89
imp 8921 1514
imp 8922 89
imp 8923 89
imp 8906 8924
imp 8925 89
imp 8926 89
imp 4382 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 4378 8968
imp 749 1577
imp 8970 89
imp 4425 8971
imp 8972 89
imp 8969 8973
imp 8974 89
imp 1576 8975
imp 4348 8976
all 8977
spec 8978 773 3589
spec 8891 740 8979
mp 8778 8980 3589
= 414 5494
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 5492 8986
imp 8987 89
* 2463 17
s 8989
= 5486 8990
imp 8991 89
all 8992
imp 8993 89
* 1 8990
+ 8995 958
= 5 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8994 9001
imp 9002 89
subst 9003 5 118 3589 3589
subst 8988 1 17 3589 9004
mp 8774 8981 9005
mp 5799 8759 9006
intro 9007
mp 5712 3589 3589
intro 9009
intro 9010
mp 5714 3589 9011
intro 9012
dne 9013
mp 5712 9008 9014
intro 9015
mp 5711 3589 3589
intro 9017
intro 9018
mp 5714 3589 9019
intro 9020
dne 9021
mp 5711 9016 9022
intro 9023
= 248 246
* 134 134
+ 9026 133
= 234 9027
= 17 133
imp 9029 193
imp 9030 89
imp 9028 9031
* 139 139
+ 9033 133
= 9034 248
= 133 5
imp 9036 258
imp 9037 89
imp 9035 9038
all 9039
all 9040
spec 264 5 3589
spec 9041 1 9042
spec 262 118 9043
spec 9032 17 9044
= 232 5319
imp 9046 89
all 9047
imp 9048 89
+ 5324 230
= 1443 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9049 9055
imp 9056 89
s 246
+ 9058 1
s 2634
* 9060 1443
s 9061
= 9059 9062
imp 9063 89
all 9064
imp 9065 89
* 1 9062
+ 9067 246
= 1280 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 9066 9073
imp 9074 89
= 7 9062
imp 9076 89
all 9077
imp 9078 89
+ 9067 5
= 1280 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9079 9085
imp 9086 89
= 234 1
imp 9087 9088
imp 9075 9089
s 1476
* 9091 1280
s 9092
= 175 9093
imp 9094 89
all 9095
imp 9096 89
* 1 9093
+ 9098 17
= 1694 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9097 9104
imp 9105 89
= 7 9093
imp 9107 89
all 9108
imp 9109 89
+ 9098 5
= 1694 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 9110 9116
imp 9117 89
imp 9118 110
imp 9106 9119
all 9120
* 333 1694
s 9122
= 175 9123
imp 9124 89
all 9125
imp 9126 89
* 1 9123
+ 9128 17
= 1445 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 9127 9134
imp 9135 89
= 7 9123
imp 9137 89
all 9138
imp 9139 89
+ 9128 5
= 1445 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9140 9146
imp 9147 89
imp 9148 110
imp 9136 9149
all 9150
all 9151
= 1452 512
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
imp 510 9157
imp 9158 89
= 1452 667
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 666 9164
imp 9165 89
imp 9166 110
imp 9159 9167
all 9168
all 9169
all 9170
spec 680 1382 3589
spec 9171 1158 9172
spec 9152 1392 9173
spec 9121 248 9174
spec 9090 246 9175
mp 5332 9176 3589
mp 9057 9177 3589
mp 9025 9045 9178
mp 5715 9024 9179
intro 9180
mp 5253 3589 3589
intro 9182
intro 9183
mp 5333 3589 9184
intro 9185
dne 9186
mp 5253 9181 9187
intro 9188
mp 5332 3589 3589
intro 9190
intro 9191
mp 5333 3589 9192
intro 9193
dne 9194
mp 5332 9189 9195
intro 9196
mp 5334 9197 3589
mp 5710 3589 9198
intro 9199
gen 9200
mp 5336 3589 9201
intro 9202
dne 9203
mp 5536 3589 9204
intro 9205
gen 9206
mp 5339 3589 9207
intro 9208
dne 9209
intro 9210
s 1392
* 9212 1158
s 9213
= 7 9214
imp 9215 89
all 9216
imp 9217 89
* 1 9214
+ 9219 5
= 1382 9220
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
imp 9218 9225
imp 9226 89
subst 9227 133 248 3589 3589
mp 5316 9211 9228
intro 9229
= 7 2853
imp 9231 89
all 9232
imp 9233 89
+ 2858 5
= 1382 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9234 9240
imp 9241 89
subst 9242 414 246 3589 3589
mp 5300 9230 9243
intro 9244
mp 4140 3589 3589
intro 9246
intro 9247
mp 4142 3589 9248
intro 9249
dne 9250
mp 4140 9245 9251
intro 9252
mp 1381 3589 3589
intro 9254
intro 9255
mp 4142 3589 9256
intro 9257
dne 9258
mp 1381 9253 9259
intro 9260
mp 4143 3589 3589
intro 9262
intro 9263
mp 4145 3589 9264
intro 9265
dne 9266
mp 4143 9261 9267
intro 9268
mp 1380 3589 3589
intro 9270
intro 9271
mp 4145 3589 9272
intro 9273
dne 9274
mp 1380 9269 9275
intro 9276
mp 4146 9277 3589
mp 5288 3589 9278
intro 9279
gen 9280
mp 4148 3589 9281
intro 9282
dne 9283
mp 5112 3589 9284
intro 9285
gen 9286
mp 4151 3589 9287
intro 9288
dne 9289
mp 4933 3589 9290
intro 9291
gen 9292
mp 4154 3589 9293
intro 9294
dne 9295
mp 4736 3589 9296
intro 9297
gen 9298
mp 4157 4541 9299
intro 9300
dne 9301
mp 4056 3589 9302
intro 9303
gen 9304
mp 3830 3862 9305
intro 9306
dne 9307
mp 3816 3589 9308
intro 9309
gen 9310
mp 3619 3636 9311
intro 9312
dne 9313
intro 9314
mp 3372 3589 3589
intro 9316
intro 9317
mp 3374 3589 9318
intro 9319
dne 9320
mp 3372 9315 9321
intro 9322
mp 3360 3589 3589
intro 9324
intro 9325
mp 3374 3589 9326
intro 9327
dne 9328
mp 3360 9323 9329
intro 9330
mp 3375 3589 3589
intro 9332
intro 9333
mp 3377 3589 9334
intro 9335
dne 9336
mp 3375 9331 9337
intro 9338
mp 3345 3589 3589
intro 9340
intro 9341
mp 3377 3589 9342
intro 9343
dne 9344
mp 3345 9339 9345
intro 9346
mp 3378 3589 3589
intro 9348
intro 9349
mp 3380 3589 9350
intro 9351
dne 9352
mp 3378 9347 9353
intro 9354
mp 3263 3589 3589
intro 9356
intro 9357
mp 3380 3589 9358
intro 9359
dne 9360
mp 3263 9355 9361
intro 9362
mp 3381 3589 3589
intro 9364
intro 9365
mp 3383 3589 9366
intro 9367
dne 9368
mp 3381 9363 9369
intro 9370
mp 3247 3589 3589
intro 9372
intro 9373
mp 3383 3589 9374
intro 9375
dne 9376
mp 3247 9371 9377
intro 9378
mp 3384 9379 3589
intro 9380
intro 9381
intro 9382
intro 9383
gen 9384
gen 9385
gen 9386
gen 9387
gen 9388
gen 9389
gen 9390
gen 9391
gen 9392
gen 9393
mp 3579 3602 9394
intro 9395
= 175 773
imp 9397 89
all 9398
imp 9399 89
imp 9400 1296
all 9401
all 9402
= 612 4688
imp 9404 89
all 9405
imp 9406 89
+ 4693 133
= 17 9408
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 9407 9413
imp 9414 89
imp 9415 89
imp 9403 9416
imp 9417 89
imp 9418 89
imp 824 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
+ 133 1019
* 9428 9428
+ 9429 133
+ 51 9430
* 9431 9431
+ 9432 51
+ 1 9433
* 9434 9434
+ 9435 1
= 118 9436
imp 9437 89
imp 1013 9438
imp 9439 89
imp 9440 89
imp 9427 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
= 175 958
imp 9450 89
all 9451
imp 9452 89
imp 9453 2328
all 9454
all 9455
= 612 4885
imp 9457 89
all 9458
imp 9459 89
+ 4890 133
= 17 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9460 9466
imp 9467 89
imp 9468 89
imp 9456 9469
imp 9470 89
imp 9471 89
imp 824 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
+ 414 1019
* 9481 9481
+ 9482 414
+ 51 9483
* 9484 9484
+ 9485 51
+ 1 9486
* 9487 9487
+ 9488 1
= 133 9489
imp 9490 89
imp 1013 9491
imp 9492 89
imp 9493 89
imp 9480 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
= 569 248
* 5 1421
s 9504
+ 9505 1
= 9506 834
imp 9507 89
all 9508
imp 9509 89
+ 839 9504
= 133 9511
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
imp 9510 9516
imp 9517 89
imp 375 9518
imp 957 9519
all 9520
all 9521
imp 9522 993
imp 9523 89
imp 9524 89
imp 824 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 1033
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 375 9541
imp 1387 9542
all 9543
all 9544
imp 9545 89
imp 9503 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
= 175 1425
imp 9554 89
all 9555
imp 9556 89
imp 9557 2483
all 9558
all 9559
= 612 2882
imp 9561 89
all 9562
imp 9563 89
+ 2887 133
= 17 9565
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 9564 9570
imp 9571 89
imp 9572 89
imp 9560 9573
imp 9574 89
imp 9575 89
imp 824 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
+ 562 1019
* 9585 9585
+ 9586 562
+ 51 9587
* 9588 9588
+ 9589 51
+ 1 9590
* 9591 9591
+ 9592 1
= 414 9593
imp 9594 89
imp 1013 9595
imp 9596 89
imp 9597 89
imp 9584 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
= 175 1047
imp 9607 89
all 9608
imp 9609 89
imp 9610 2654
all 9611
all 9612
= 612 5240
imp 9614 89
all 9615
imp 9616 89
+ 5245 133
= 17 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9617 9623
imp 9624 89
imp 9625 89
imp 9613 9626
imp 9627 89
imp 9628 89
imp 824 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
+ 569 1019
* 9638 9638
+ 9639 569
+ 51 9640
* 9641 9641
+ 9642 51
+ 1 9643
* 9644 9644
+ 9645 1
= 562 9646
imp 9647 89
imp 1013 9648
imp 9649 89
imp 9650 89
imp 9637 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
= 4174 2634
imp 9660 89
all 9661
imp 9662 89
= 4312 1476
imp 9664 89
all 9665
imp 9666 89
* 1919 17
s 9668
= 7 9669
imp 9670 89
all 9671
imp 9672 89
* 1 9669
+ 9674 5
= 118 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9673 9680
imp 9681 89
= 175 1158
imp 9683 89
all 9684
imp 9685 89
imp 9686 3212
all 9687
all 9688
= 612 5488
imp 9690 89
all 9691
imp 9692 89
+ 5493 133
= 17 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9693 9699
imp 9700 89
imp 9701 89
imp 9689 9702
imp 9703 89
imp 9704 89
imp 824 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
+ 740 1019
* 9714 9714
+ 9715 740
+ 51 9716
* 9717 9717
+ 9718 51
+ 1 9719
* 9720 9720
+ 9721 1
= 17 9722
imp 9723 89
imp 1013 9724
imp 9725 89
imp 9726 89
imp 9713 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9682 9735
imp 9667 9736
spec 9544 414 3589
spec 9737 133 9738
mp 9663 9739 3589
= 118 4694
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 4692 9745
imp 9746 89
* 1919 133
s 9748
= 4174 9749
imp 9750 89
all 9751
imp 9752 89
* 1 9749
+ 9754 562
= 5 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9753 9760
imp 9761 89
subst 9762 118 5 3589 3589
subst 9747 17 1 3589 9763
mp 4021 9740 9764
intro 9765
mp 257 3589 3589
intro 9767
intro 9768
mp 259 3589 9769
intro 9770
dne 9771
mp 257 9766 9772
intro 9773
mp 256 3589 3589
intro 9775
intro 9776
mp 259 3589 9777
intro 9778
dne 9779
mp 256 9774 9780
intro 9781
* 25 25
+ 9783 17
= 230 9784
= 133 17
= 118 1
imp 9787 89
imp 9786 9788
imp 9789 89
imp 9785 9790
+ 414 133
* 9792 9792
+ 9793 414
= 9794 248
= 414 5
= 133 1
imp 9797 89
imp 9796 9798
imp 9799 89
imp 9795 9800
all 9801
+ 562 17
* 9803 9803
+ 9804 562
= 9805 248
= 562 5
imp 9807 258
imp 9808 89
imp 9806 9809
all 9810
all 9811
spec 264 118 3589
spec 9812 17 9813
spec 9802 5 9814
spec 9791 1 9815
= 230 1
* 51 773
s 9818
= 5065 9819
imp 9820 89
all 9821
imp 9822 89
* 1 9819
+ 9824 740
= 958 9825
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
imp 9823 9830
imp 9831 89
= 232 9819
imp 9833 89
all 9834
imp 9835 89
+ 9824 230
= 958 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 9836 9842
imp 9843 89
s 9794
+ 9845 1
* 51 958
s 9847
= 9846 9848
imp 9849 89
all 9850
imp 9851 89
* 1 9848
+ 9853 9794
= 1425 9854
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
imp 9852 9859
imp 9860 89
= 7 9848
imp 9862 89
all 9863
imp 9864 89
+ 9853 5
= 1425 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9865 9871
imp 9872 89
imp 9873 9817
imp 9861 9874
* 51 1425
s 9876
= 175 9877
imp 9878 89
all 9879
imp 9880 89
* 1 9877
+ 9882 17
= 1047 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9881 9888
imp 9889 89
= 7 9877
imp 9891 89
all 9892
imp 9893 89
+ 9882 5
= 1047 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9894 9900
imp 9901 89
imp 9902 110
imp 9890 9903
all 9904
* 333 1047
s 9906
= 175 9907
imp 9908 89
all 9909
imp 9910 89
* 1 9907
+ 9912 17
= 1158 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 9911 9918
imp 9919 89
= 7 9907
imp 9921 89
all 9922
imp 9923 89
+ 9912 5
= 1158 9925
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 9924 9930
imp 9931 89
imp 9932 110
imp 9920 9933
all 9934
all 9935
= 1382 512
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
imp 510 9941
imp 9942 89
= 1382 667
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 666 9948
imp 9949 89
imp 9950 110
imp 9943 9951
all 9952
all 9953
all 9954
spec 680 773 3589
spec 9955 740 9956
spec 9936 0 9957
spec 9905 246 9958
spec 9875 569 9959
mp 9844 9960 3589
mp 9832 9961 3589
subst 9817 569 248 3589 9962
mp 249 9816 9963
mp 260 9782 9964
intro 9965
mp 9545 3589 3589
intro 9967
intro 9968
mp 9547 3589 9969
intro 9970
dne 9971
mp 9545 9966 9972
intro 9973
mp 9503 3589 3589
intro 9975
intro 9976
mp 9547 3589 9977
intro 9978
dne 9979
mp 9503 9974 9980
intro 9981
mp 9548 9982 3589
mp 9659 3589 9983
intro 9984
gen 9985
mp 9550 3589 9986
intro 9987
dne 9988
mp 9606 3589 9989
intro 9990
gen 9991
mp 9553 3589 9992
intro 9993
dne 9994
intro 9995
mp 729 3589 3589
intro 9997
intro 9998
mp 3134 3589 9999
intro 10000
dne 10001
mp 729 9996 10002
intro 10003
mp 3133 3589 3589
intro 10005
intro 10006
mp 3134 3589 10007
intro 10008
dne 10009
mp 3133 10004 10010
intro 10011
mp 3135 10012 3589
mp 9502 3589 10013
intro 10014
gen 10015
mp 3137 3589 10016
intro 10017
dne 10018
mp 9449 3589 10019
intro 10020
gen 10021
mp 3140 3589 10022
intro 10023
dne 10024
intro 10025
mp 2813 3589 3589
intro 10027
intro 10028
mp 2815 3589 10029
intro 10030
dne 10031
mp 2813 10026 10032
intro 10033
mp 2801 3589 3589
intro 10035
intro 10036
mp 2815 3589 10037
intro 10038
dne 10039
mp 2801 10034 10040
intro 10041
mp 2816 3589 3589
intro 10043
intro 10044
mp 2818 3589 10045
intro 10046
dne 10047
mp 2816 10042 10048
intro 10049
mp 2786 3589 3589
intro 10051
intro 10052
mp 2818 3589 10053
intro 10054
dne 10055
mp 2786 10050 10056
intro 10057
mp 2819 3589 3589
intro 10059
intro 10060
mp 2821 3589 10061
intro 10062
dne 10063
mp 2819 10058 10064
intro 10065
mp 2704 3589 3589
intro 10067
intro 10068
mp 2821 3589 10069
intro 10070
dne 10071
mp 2704 10066 10072
intro 10073
mp 2822 3589 3589
intro 10075
intro 10076
mp 2824 3589 10077
intro 10078
dne 10079
mp 2822 10074 10080
intro 10081
mp 2689 3589 3589
intro 10083
intro 10084
mp 2824 3589 10085
intro 10086
dne 10087
mp 2689 10082 10088
intro 10089
mp 2825 10090 3589
intro 10091
intro 10092
intro 10093
gen 10094
gen 10095
gen 10096
gen 10097
gen 10098
gen 10099
gen 10100
gen 10101
gen 10102
mp 3191 9396 10103
intro 10104
+ 569 562
* 10106 10106
+ 10107 569
+ 740 10108
* 10109 10109
+ 10110 740
+ 773 10111
* 10112 10112
+ 10113 773
+ 958 10114
* 10115 10115
+ 10116 958
= 10117 1223
imp 10118 89
imp 3080 10119
imp 10120 89
mp 3080 3589 3589
= 10114 1220
imp 10123 89
imp 3081 10124
imp 10125 89
mp 3081 3589 3589
= 10111 1217
imp 10128 89
imp 3082 10129
imp 10130 89
mp 3082 3589 3589
= 10108 248
imp 10133 89
imp 3083 10134
imp 10135 89
mp 3083 3589 3589
mp 3084 3589 3589
mp 3085 10138 3589
intro 10139
intro 10140
mp 3085 3589 3589
intro 10142
intro 10143
mp 3087 3589 10144
intro 10145
dne 10146
mp 3085 10141 10147
intro 10148
intro 10138
intro 10150
mp 3087 3589 10151
intro 10152
dne 10153
mp 3084 10149 10154
intro 10155
= 1428 9784
= 569 1
imp 10158 89
imp 3083 10159
imp 10160 89
imp 10157 10161
= 8398 248
= 773 5
= 740 1
imp 10165 89
imp 10164 10166
imp 10167 89
imp 10163 10168
all 10169
+ 958 17
* 10171 10171
+ 10172 958
= 10173 248
= 958 5
imp 10175 258
imp 10176 89
imp 10174 10177
all 10178
all 10179
spec 264 569 3589
spec 10180 562 10181
spec 10170 5 10182
spec 10162 1 10183
mp 10133 10184 3589
mp 3088 10156 10185
mp 3088 10137 10186
intro 10187
intro 10188
mp 10133 3589 3589
intro 10190
intro 10191
mp 10135 3589 10192
intro 10193
dne 10194
mp 10133 10189 10195
intro 10196
intro 10137
intro 10198
mp 10135 3589 10199
intro 10200
dne 10201
mp 3083 10197 10202
intro 10203
* 119 119
+ 10205 118
= 1431 10206
= 1428 1
imp 10208 89
imp 3082 10209
imp 10210 89
imp 10207 10211
= 8401 248
= 8398 1
imp 10214 89
imp 10175 10215
imp 10216 89
imp 10213 10217
all 10218
+ 1425 17
* 10220 10220
+ 10221 1425
= 10222 248
= 1425 5
imp 10224 258
imp 10225 89
imp 10223 10226
all 10227
all 10228
spec 264 740 3589
spec 10229 10108 10230
spec 10219 17 10231
spec 10212 248 10232
mp 10128 10233 3589
mp 10136 10204 10234
mp 3091 10132 10235
intro 10236
intro 10237
mp 10128 3589 3589
intro 10239
intro 10240
mp 10130 3589 10241
intro 10242
dne 10243
mp 10128 10238 10244
intro 10245
intro 10132
intro 10247
mp 10130 3589 10248
intro 10249
dne 10250
mp 3082 10246 10251
intro 10252
= 1434 9027
= 1431 1
imp 10255 89
imp 3081 10256
imp 10257 89
imp 10254 10258
= 8404 248
= 8401 1
imp 10261 89
imp 10224 10262
imp 10263 89
imp 10260 10264
all 10265
* 8109 8109
+ 10267 1047
= 10268 248
= 1047 5
imp 10270 258
imp 10271 89
imp 10269 10272
all 10273
all 10274
spec 264 773 3589
spec 10275 10111 10276
spec 10266 118 10277
spec 10259 1217 10278
mp 10123 10279 3589
mp 10131 10253 10280
mp 3094 10127 10281
intro 10282
intro 10283
mp 10123 3589 3589
intro 10285
intro 10286
mp 10125 3589 10287
intro 10288
dne 10289
mp 10123 10284 10290
intro 10291
intro 10127
intro 10293
mp 10125 3589 10294
intro 10295
dne 10296
mp 3081 10292 10297
intro 10298
+ 414 1
* 10300 10300
+ 10301 414
= 1437 10302
= 1434 1
imp 10304 89
imp 3080 10305
imp 10306 89
imp 10303 10307
= 8407 248
= 8404 1
imp 10310 89
imp 10270 10311
imp 10312 89
imp 10309 10313
all 10314
* 7993 7993
+ 10316 1158
= 10317 248
= 1158 5
imp 10319 258
imp 10320 89
imp 10318 10321
all 10322
all 10323
spec 264 958 3589
spec 10324 10114 10325
spec 10315 133 10326
spec 10308 1220 10327
mp 10118 10328 3589
mp 10126 10299 10329
mp 3097 10122 10330
intro 10331
intro 10332
mp 10118 3589 3589
intro 10334
intro 10335
mp 10120 3589 10336
intro 10337
dne 10338
mp 10118 10333 10339
intro 10340
intro 10122
intro 10342
mp 10120 3589 10343
intro 10344
dne 10345
mp 3080 10341 10346
intro 10347
+ 1425 10117
* 10349 10349
+ 10350 1425
= 10351 1226
+ 562 1
* 10353 10353
+ 10354 562
= 1440 10355
= 1047 562
= 1437 1
imp 10358 89
imp 10357 10359
imp 10360 89
imp 10356 10361
= 8410 248
= 8407 1
imp 10364 89
imp 10319 10365
imp 10366 89
imp 10363 10367
all 10368
* 7877 7877
+ 10370 1382
= 10371 248
= 1382 5
imp 10373 258
imp 10374 89
imp 10372 10375
all 10376
all 10377
spec 264 1425 3589
spec 10378 10117 10379
spec 10369 414 10380
spec 10362 1223 10381
* 2739 1445
s 10383
= 2851 10384
imp 10385 89
all 10386
imp 10387 89
* 1 10384
+ 10389 234
= 1452 10390
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10388 10395
imp 10396 89
= 8279 8319
imp 10398 89
all 10399
imp 10400 89
+ 8324 8277
= 17 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 10401 10407
imp 10408 89
imp 10409 89
imp 10397 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
= 715 8319
imp 10419 89
all 10420
imp 10421 89
+ 8324 118
= 17 10423
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 10422 10428
imp 10429 89
imp 10430 89
imp 10397 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
= 1440 1
imp 10439 10440
imp 10418 10441
* 3298 1452
s 10443
= 2851 10444
imp 10445 89
all 10446
imp 10447 89
* 1 10444
+ 10449 234
= 1815 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
imp 10448 10455
imp 10456 89
= 612 3457
imp 10458 89
all 10459
imp 10460 89
+ 3462 133
= 17 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10461 10467
imp 10468 89
imp 10469 89
imp 10457 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
= 715 3457
imp 10479 89
all 10480
imp 10481 89
+ 3462 118
= 17 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10482 10488
imp 10489 89
imp 10490 89
imp 10457 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 110
imp 10478 10500
all 10501
* 3668 1815
s 10503
= 2851 10504
imp 10505 89
all 10506
imp 10507 89
* 1 10504
+ 10509 234
= 1421 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10508 10515
imp 10516 89
imp 10517 2965
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10517 2986
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 110
imp 10525 10534
all 10535
all 10536
* 896 1421
s 10538
= 2851 10539
imp 10540 89
all 10541
imp 10542 89
* 1 10539
+ 10544 234
= 3446 10545
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 10543 10550
imp 10551 89
imp 10552 2965
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10552 2986
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 110
imp 10560 10569
all 10570
all 10571
all 10572
= 3675 2942
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 2940 10578
imp 10579 89
imp 10580 2965
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10580 2986
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 110
imp 10588 10597
all 10598
all 10599
all 10600
all 10601
spec 3001 1443 3589
spec 10602 1382 10603
spec 10573 1158 10604
spec 10537 1047 10605
spec 10502 10351 10606
spec 10442 1226 10607
mp 3058 10608 3589
mp 3079 10609 3589
mp 10352 10382 10610
mp 10121 10348 10611
intro 10612
intro 10613
gen 10614
gen 10615
gen 10616
gen 10617
gen 10618
gen 10619
gen 10620
gen 10621
gen 10622
gen 10623
gen 10624
gen 10625
gen 10626
gen 10627
gen 10628
gen 10629
mp 3118 10105 10630
intro 10631
= 118 17
* 2059 773
s 10634
= 2851 10635
imp 10636 89
all 10637
imp 10638 89
* 1 10635
+ 10640 234
= 958 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
imp 10639 10646
imp 10647 89
= 3248 4688
imp 10649 89
all 10650
imp 10651 89
+ 4693 414
= 17 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 10652 10658
imp 10659 89
imp 10660 89
imp 10648 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
= 133 118
= 414 133
* 1919 118
s 10671
= 3248 10672
imp 10673 89
all 10674
imp 10675 89
* 1 10672
+ 10677 414
= 133 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10676 10683
imp 10684 89
= 4174 10672
imp 10686 89
all 10687
imp 10688 89
+ 10677 562
= 133 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10689 10695
imp 10696 89
* 2059 133
s 10698
= 4312 10699
imp 10700 89
all 10701
imp 10702 89
* 1 10699
+ 10704 569
= 414 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10703 10710
imp 10711 89
= 7 10699
imp 10713 89
all 10714
imp 10715 89
+ 10704 5
= 414 10717
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 10716 10722
imp 10723 89
imp 10724 3085
imp 10712 10725
* 1275 414
s 10727
= 175 10728
imp 10729 89
all 10730
imp 10731 89
* 1 10728
+ 10733 17
= 562 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10732 10739
imp 10740 89
= 7 10728
imp 10742 89
all 10743
imp 10744 89
+ 10733 5
= 562 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10745 10751
imp 10752 89
imp 10753 110
imp 10741 10754
all 10755
* 333 562
s 10757
= 175 10758
imp 10759 89
all 10760
imp 10761 89
* 1 10758
+ 10763 17
= 569 10764
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 10762 10769
imp 10770 89
= 7 10758
imp 10772 89
all 10773
imp 10774 89
+ 10763 5
= 569 10776
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 10775 10781
imp 10782 89
imp 10783 110
imp 10771 10784
all 10785
all 10786
= 740 512
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
imp 510 10792
imp 10793 89
= 740 667
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 666 10799
imp 10800 89
imp 10801 110
imp 10794 10802
all 10803
all 10804
all 10805
spec 680 118 3589
spec 10806 17 10807
spec 10787 562 10808
spec 10756 414 10809
spec 10726 133 10810
mp 10697 10811 3589
= 4174 4885
imp 10813 89
all 10814
imp 10815 89
+ 4890 562
= 414 10817
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 10816 10822
imp 10823 89
= 1 118
refl 17
law 10826
subst 10825 17 1 3589 10827
* 2059 17
s 10829
= 4174 10830
imp 10831 89
all 10832
imp 10833 89
* 1 10830
+ 10835 562
= 5 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10834 10841
imp 10842 89
= 1 133
refl 118
law 10845
subst 10844 118 5 3589 10846
subst 10843 5 118 10847 3589
subst 10824 1 17 10828 10848
mp 10685 10812 10849
intro 10850
mp 257 10851 9772
intro 10852
mp 256 10853 9780
intro 10854
= 232 10635
imp 10856 89
all 10857
imp 10858 89
+ 10640 230
= 958 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 10859 10865
imp 10866 89
* 1275 958
s 10868
= 9846 10869
imp 10870 89
all 10871
imp 10872 89
* 1 10869
+ 10874 9794
= 1425 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10873 10880
imp 10881 89
= 7 10869
imp 10883 89
all 10884
imp 10885 89
+ 10874 5
= 1425 10887
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 10886 10892
imp 10893 89
imp 10894 9817
imp 10882 10895
* 1392 1425
s 10897
= 175 10898
imp 10899 89
all 10900
imp 10901 89
* 1 10898
+ 10903 17
= 1047 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 10902 10909
imp 10910 89
= 7 10898
imp 10912 89
all 10913
imp 10914 89
+ 10903 5
= 1047 10916
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 10915 10921
imp 10922 89
imp 10923 110
imp 10911 10924
all 10925
spec 9936 569 9957
spec 10926 246 10927
spec 10896 248 10928
mp 10867 10929 3589
mp 10648 10930 3589
mp 249 9816 10931
mp 260 10855 10932
intro 10933
mp 10660 3589 3589
intro 10935
intro 10936
mp 10662 3589 10937
intro 10938
dne 10939
mp 10660 10934 10940
intro 10941
mp 10648 3589 3589
intro 10943
intro 10944
mp 10662 3589 10945
intro 10946
dne 10947
mp 10648 10942 10948
intro 10949
mp 10663 10950 3589
mp 10670 3589 10951
intro 10952
gen 10953
mp 10665 3589 10954
intro 10955
dne 10956
mp 10669 3589 10957
intro 10958
gen 10959
mp 10668 3589 10960
intro 10961
dne 10962
intro 10963
mp 2964 3589 3589
intro 10965
intro 10966
mp 2966 3589 10967
intro 10968
dne 10969
mp 2964 10964 10970
intro 10971
mp 2949 3589 3589
intro 10973
intro 10974
mp 2966 3589 10975
intro 10976
dne 10977
mp 2949 10972 10978
intro 10979
mp 2967 10980 3589
mp 10633 3589 10981
intro 10982
gen 10983
mp 2969 3589 10984
intro 10985
dne 10986
mp 37 3589 10987
intro 10988
gen 10989
mp 2972 3589 10990
intro 10991
dne 10992
intro 10993
intro 10994
gen 10995
gen 10996
gen 10997
gen 10998
gen 10999
gen 11000
mp 3002 10632 11001
intro 11002
imp 10783 89
all 11004
imp 749 89
all 11006
imp 11007 89
= 773 368
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 357 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
all 11018
spec 385 414 3589
spec 11019 133 11020
spec 11008 5 11021
= 2880 5240
imp 11023 89
all 11024
imp 11025 89
+ 5245 2878
= 17 11027
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 11026 11032
imp 11033 89
imp 11034 89
imp 5237 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 1157 3364
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
= 715 2059
imp 11069 89
all 11070
imp 11071 89
imp 9553 89
= 4174 3120
imp 11074 89
all 11075
imp 11076 89
+ 3125 562
= 740 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11077 11083
imp 11084 89
= 715 1047
imp 11086 89
all 11087
imp 11088 89
* 333 958
s 11090
= 175 11091
imp 11092 89
all 11093
imp 11094 89
* 1 11091
+ 11096 17
= 1425 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11095 11102
imp 11103 89
* 1364 958
s 11105
= 7 11106
imp 11107 89
all 11108
imp 11109 89
* 1 11106
+ 11111 5
= 1425 11112
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 11110 11117
imp 11118 89
= 1406 1452
imp 11120 89
all 11121
imp 11122 89
imp 11123 1415
imp 11124 89
imp 11125 89
imp 1405 11126
imp 11127 89
imp 11128 1561
imp 11128 89
imp 11130 1579
imp 11131 89
imp 11129 11132
imp 11133 89
imp 375 11134
imp 4348 11135
all 11136
all 11137
imp 11138 89
imp 1381 11139
imp 11140 89
imp 11141 89
imp 1380 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11119 11156
imp 11104 11157
imp 11089 11158
all 11159
all 11160
all 11161
* 1275 569
s 11163
= 3248 11164
imp 11165 89
all 11166
imp 11167 89
* 1 11164
+ 11169 414
= 740 11170
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 11168 11175
imp 11176 89
imp 1387 1250
all 11178
all 11179
imp 11180 89
imp 3192 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11177 11190
imp 11191 89
imp 11192 89
imp 11162 11193
imp 11194 89
imp 11195 89
imp 11085 11196
imp 11197 89
imp 11198 89
imp 11073 11199
imp 11200 89
= 612 1275
imp 11202 89
all 11203
imp 11204 89
imp 1157 11181
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 3617 11213
imp 11205 11214
imp 11201 11215
= 740 248
* 5 3446
s 11218
+ 11219 1
= 11220 834
imp 11221 89
all 11222
imp 11223 89
+ 839 11218
= 133 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11224 11230
imp 11231 89
imp 375 11232
imp 957 11233
all 11234
all 11235
imp 11236 993
imp 11237 89
imp 11238 89
imp 824 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 1033
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 375 11255
imp 2371 11256
all 11257
all 11258
imp 11259 89
imp 11217 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
* 51 740
s 11269
= 4312 11270
imp 11271 89
all 11272
imp 11273 89
* 1 11270
+ 11275 569
= 773 11276
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
imp 11274 11281
imp 11282 89
all 4535
* 1392 740
s 11285
= 4174 11286
imp 11287 89
all 11288
imp 11289 89
* 1 11286
+ 11291 562
= 773 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11290 11297
imp 11298 89
imp 2371 1250
all 11300
all 11301
imp 11302 89
imp 9503 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11299 11312
imp 11313 89
imp 11314 89
imp 11284 11315
imp 11316 89
imp 11317 89
imp 11283 11318
imp 11319 89
imp 11320 89
imp 11268 11321
imp 11322 89
imp 1157 11303
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 782 11331
imp 2173 11332
imp 11323 11333
all 11334
= 773 248
* 5 3675
s 11337
+ 11338 1
= 11339 834
imp 11340 89
all 11341
imp 11342 89
+ 839 11337
= 133 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11343 11349
imp 11350 89
imp 375 11351
imp 957 11352
all 11353
all 11354
imp 11355 993
imp 11356 89
imp 11357 89
imp 824 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 1033
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 375 11374
imp 2527 11375
all 11376
all 11377
imp 11378 89
imp 11336 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
= 715 1382
imp 11388 89
all 11389
imp 11390 89
* 1364 1047
s 11392
= 7 11393
imp 11394 89
all 11395
imp 11396 89
* 1 11393
+ 11398 5
= 1158 11399
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
imp 11397 11404
imp 11405 89
= 175 1422
imp 11407 89
all 11408
imp 11409 89
= 1406 1421
imp 11411 89
all 11412
imp 11413 89
imp 11414 1415
imp 11415 89
imp 11416 89
imp 1405 11417
imp 11418 89
imp 11419 1561
imp 11419 89
imp 11421 1579
imp 11422 89
imp 11420 11423
imp 11424 89
imp 375 11425
imp 11410 11426
all 11427
all 11428
imp 11429 89
imp 1381 11430
imp 11431 89
imp 11432 89
imp 1380 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11406 11447
imp 9920 11448
imp 11391 11449
all 11450
all 11451
all 11452
* 2463 773
s 11454
= 715 11455
imp 11456 89
all 11457
imp 11458 89
* 1 11455
+ 11460 118
= 958 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11459 11466
imp 11467 89
imp 2527 1250
all 11469
all 11470
imp 11471 89
imp 1381 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11468 11481
imp 11482 89
imp 11483 89
imp 11453 11484
imp 11485 89
imp 11486 89
imp 9832 11487
imp 11488 89
imp 11489 89
imp 11387 11490
imp 11491 89
imp 1157 11472
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 3845 11500
imp 2467 11501
imp 11492 11502
all 11503
all 11504
* 5 3902
s 11506
+ 11507 1
= 11508 834
imp 11509 89
all 11510
imp 11511 89
+ 839 11506
= 133 11513
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 11512 11518
imp 11519 89
imp 375 11520
imp 957 11521
all 11522
all 11523
imp 11524 993
imp 11525 89
imp 11526 89
imp 824 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 1033
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 375 11543
imp 2743 11544
all 11545
all 11546
imp 11547 89
imp 1624 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
= 612 9848
imp 11557 89
all 11558
imp 11559 89
+ 9853 133
= 1425 11561
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 11560 11566
imp 11567 89
= 715 1443
imp 11569 89
all 11570
imp 11571 89
* 333 1158
s 11573
= 175 11574
imp 11575 89
all 11576
imp 11577 89
* 1 11574
+ 11579 17
= 1382 11580
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 11578 11585
imp 11586 89
* 1364 1158
s 11588
= 7 11589
imp 11590 89
all 11591
imp 11592 89
* 1 11589
+ 11594 5
= 1382 11595
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 11593 11600
imp 11601 89
= 175 4769
imp 11603 89
all 11604
imp 11605 89
= 1406 3446
imp 11607 89
all 11608
imp 11609 89
imp 11610 1415
imp 11611 89
imp 11612 89
imp 1405 11613
imp 11614 89
imp 11615 1561
imp 11615 89
imp 11617 1579
imp 11618 89
imp 11616 11619
imp 11620 89
imp 375 11621
imp 11606 11622
all 11623
all 11624
imp 11625 89
imp 1381 11626
imp 11627 89
imp 11628 89
imp 1380 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11602 11643
imp 11587 11644
imp 11572 11645
all 11646
all 11647
all 11648
* 2634 958
s 11650
= 715 11651
imp 11652 89
all 11653
imp 11654 89
* 1 11651
+ 11656 118
= 1425 11657
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 11655 11662
imp 11663 89
imp 2743 1250
all 11665
all 11666
imp 11667 89
imp 1381 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 11664 11677
imp 11678 89
imp 11679 89
imp 11649 11680
imp 11681 89
imp 11682 89
imp 11568 11683
imp 11684 89
imp 11685 89
imp 11556 11686
imp 11687 89
* 174 958
s 11689
= 7 11690
imp 11691 89
all 11692
imp 11693 89
* 1 11690
+ 11695 5
= 1425 11696
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 11694 11701
imp 11702 89
imp 1157 11668
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11703 11711
imp 2638 11712
imp 11688 11713
all 11714
all 11715
all 11716
* 5 4379
s 11718
+ 11719 1
= 11720 834
imp 11721 89
all 11722
imp 11723 89
+ 839 11718
= 133 11725
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
imp 11724 11730
imp 11731 89
imp 375 11732
imp 957 11733
all 11734
all 11735
imp 11736 993
imp 11737 89
imp 11738 89
imp 824 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11747 1033
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 375 11755
imp 3302 11756
all 11757
all 11758
imp 11759 89
imp 1624 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
= 1047 2697
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 2695 11773
imp 11774 89
= 715 1280
imp 11776 89
all 11777
imp 11778 89
= 1443 2716
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 2714 11784
imp 11785 89
= 1443 2731
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
imp 2729 11791
imp 11792 89
= 175 4087
imp 11794 89
all 11795
imp 11796 89
= 1406 3675
imp 11798 89
all 11799
imp 11800 89
imp 11801 1415
imp 11802 89
imp 11803 89
imp 1405 11804
imp 11805 89
imp 11806 1561
imp 11806 89
imp 11808 1579
imp 11809 89
imp 11807 11810
imp 11811 89
imp 375 11812
imp 11797 11813
all 11814
all 11815
imp 11816 89
imp 1381 11817
imp 11818 89
imp 11819 89
imp 1380 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11793 11834
imp 11786 11835
imp 11779 11836
all 11837
all 11838
all 11839
* 1476 414
s 11841
= 715 11842
imp 11843 89
all 11844
imp 11845 89
* 1 11842
+ 11847 118
= 1047 11848
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 11846 11853
imp 11854 89
imp 3302 1250
all 11856
all 11857
imp 11858 89
imp 1381 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 11855 11868
imp 11869 89
imp 11870 89
imp 11840 11871
imp 11872 89
imp 11873 89
imp 11775 11874
imp 11875 89
imp 11876 89
imp 11768 11877
imp 11878 89
= 1047 1569
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
imp 1567 11884
imp 11885 89
imp 1157 11859
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11886 11894
imp 3196 11895
imp 11879 11896
all 11897
all 11898
all 11899
all 11900
* 5 4776
s 11902
+ 11903 1
= 11904 834
imp 11905 89
all 11906
imp 11907 89
+ 839 11902
= 133 11909
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 11908 11914
imp 11915 89
imp 375 11916
imp 957 11917
all 11918
all 11919
imp 11920 993
imp 11921 89
imp 11922 89
imp 824 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11931 1033
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 375 11939
imp 4348 11940
all 11941
all 11942
imp 11943 89
imp 1624 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
= 715 1694
imp 11953 89
all 11954
imp 11955 89
= 175 4237
imp 11957 89
all 11958
imp 11959 89
= 1406 3902
imp 11961 89
all 11962
imp 11963 89
imp 11964 1415
imp 11965 89
imp 11966 89
imp 1405 11967
imp 11968 89
imp 11969 1561
imp 11969 89
imp 11971 1579
imp 11972 89
imp 11970 11973
imp 11974 89
imp 375 11975
imp 11960 11976
all 11977
all 11978
imp 11979 89
imp 1381 11980
imp 11981 89
imp 11982 89
imp 1380 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 2738 11997
imp 2723 11998
imp 11956 11999
all 12000
all 12001
all 12002
* 1383 414
s 12004
= 715 12005
imp 12006 89
all 12007
imp 12008 89
* 1 12005
+ 12010 118
= 562 12011
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 12009 12016
imp 12017 89
imp 4348 1250
all 12019
all 12020
imp 12021 89
imp 1381 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 12018 12031
imp 12032 89
imp 12033 89
imp 12003 12034
imp 12035 89
imp 12036 89
imp 2704 12037
imp 12038 89
imp 12039 89
imp 11952 12040
imp 12041 89
imp 1157 12022
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 1576 12050
imp 1387 12051
imp 12042 12052
all 12053
all 12054
all 12055
all 12056
all 12057
* 5 4972
s 12059
+ 12060 1
= 12061 834
imp 12062 89
all 12063
imp 12064 89
+ 839 12059
= 133 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12065 12071
imp 12072 89
imp 375 12073
imp 957 12074
all 12075
all 12076
imp 12077 993
imp 12078 89
imp 12079 89
imp 824 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 1033
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 375 12096
imp 4493 12097
all 12098
all 12099
imp 12100 89
imp 1624 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
= 175 4380
imp 12110 89
all 12111
imp 12112 89
= 1406 4379
imp 12114 89
all 12115
imp 12116 89
imp 12117 1415
imp 12118 89
imp 12119 89
imp 1405 12120
imp 12121 89
imp 12122 1561
imp 12122 89
imp 12124 1579
imp 12125 89
imp 12123 12126
imp 12127 89
imp 375 12128
imp 12113 12129
all 12130
all 12131
imp 12132 89
imp 1381 12133
imp 12134 89
imp 12135 89
imp 1380 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 2738 12150
imp 2723 12151
imp 2708 12152
all 12153
all 12154
all 12155
imp 4493 1250
all 12157
all 12158
imp 12159 89
imp 1381 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 2801 12169
imp 12170 89
imp 12171 89
imp 12156 12172
imp 12173 89
imp 12174 89
imp 2704 12175
imp 12176 89
imp 12177 89
imp 12109 12178
imp 12179 89
imp 1157 12160
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 1576 12188
imp 1923 12189
imp 12180 12190
all 12191
all 12192
all 12193
all 12194
all 12195
all 12196
* 5 5130
s 12198
+ 12199 1
= 12200 834
imp 12201 89
all 12202
imp 12203 89
+ 839 12198
= 133 12205
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 12204 12210
imp 12211 89
imp 375 12212
imp 957 12213
all 12214
all 12215
imp 12216 993
imp 12217 89
imp 12218 89
imp 824 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 1033
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 375 12235
imp 2638 12236
all 12237
all 12238
imp 12239 89
imp 1624 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 2823
imp 12249 89
imp 12250 2835
all 12251
all 12252
all 12253
all 12254
all 12255
all 12256
all 12257
spec 2844 773 3589
spec 12258 740 12259
spec 12197 569 12260
spec 12058 562 12261
spec 11901 414 12262
spec 11717 133 12263
spec 11505 118 12264
spec 11335 17 12265
spec 11216 1 12266
mp 3384 12267 3589
mp 11072 12268 3589
mp 10783 12269 3589
= 2880 5488
imp 12271 89
all 12272
imp 12273 89
+ 5493 2878
= 17 12275
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
imp 12274 12280
imp 12281 89
imp 12282 89
imp 5485 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
= 2880 5662
imp 12310 89
all 12311
imp 12312 89
+ 5667 2878
= 17 12314
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
imp 12313 12319
imp 12320 89
imp 12321 89
imp 5659 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
= 7 2416
imp 12349 89
all 12350
imp 12351 89
+ 2421 5
= 118 12353
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 12352 12358
imp 12359 89
imp 12360 89
all 12361
= 414 368
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 357 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
all 12372
spec 385 5 3589
spec 12373 1 12374
spec 383 118 12375
* 1383 1694
s 12377
= 2851 12378
imp 12379 89
all 12380
imp 12381 89
* 1 12378
+ 12383 234
= 1445 12384
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 12382 12389
imp 12390 89
* 1476 5
s 12392
= 2880 12393
imp 12394 89
all 12395
imp 12396 89
* 1 12393
+ 12398 2878
= 17 12399
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
imp 12397 12404
imp 12405 89
imp 12406 89
imp 12391 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
= 3248 2634
imp 12434 89
all 12435
imp 12436 89
= 4174 1476
imp 12438 89
all 12439
imp 12440 89
* 896 118
s 12442
= 7 12443
imp 12444 89
all 12445
imp 12446 89
* 1 12443
+ 12448 5
= 133 12449
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 12447 12454
imp 12455 89
imp 12456 1245
imp 12441 12457
imp 1387 1924
all 12459
spec 12460 133 3589
spec 12458 1 12461
mp 12437 12462 3589
mp 12360 12463 3589
= 2851 1447
imp 12465 89
all 12466
imp 12467 89
+ 1453 234
= 1452 12469
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 12468 12474
imp 12475 89
= 2880 8476
imp 12477 89
all 12478
imp 12479 89
+ 8481 2878
= 17 12481
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 12480 12486
imp 12487 89
imp 12488 89
imp 12476 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
* 2523 1452
s 12516
= 2851 12517
imp 12518 89
all 12519
imp 12520 89
* 1 12517
+ 12522 234
= 1815 12523
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
imp 12521 12528
imp 12529 89
imp 12530 3071
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
* 2739 1815
s 12557
= 2851 12558
imp 12559 89
all 12560
imp 12561 89
* 1 12558
+ 12563 234
= 1421 12564
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 12562 12569
imp 12570 89
= 2880 8319
imp 12572 89
all 12573
imp 12574 89
+ 8324 2878
= 17 12576
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
imp 12575 12581
imp 12582 89
imp 12583 89
imp 12571 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
= 2880 3457
imp 12611 89
all 12612
imp 12613 89
+ 3462 2878
= 17 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12614 12620
imp 12621 89
imp 12622 89
imp 3455 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
= 2880 3686
imp 12650 89
all 12651
imp 12652 89
+ 3691 2878
= 17 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 12653 12659
imp 12660 89
imp 12661 89
imp 3684 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
= 2880 3913
imp 12689 89
all 12690
imp 12691 89
+ 3918 2878
= 17 12693
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
imp 12692 12698
imp 12699 89
imp 12700 89
imp 3911 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
* 2463 740
s 12728
= 1475 12729
imp 12730 89
all 12731
imp 12732 89
* 1 12729
+ 12734 1473
= 773 12735
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 12733 12740
imp 12741 89
= 7853 3686
imp 12743 89
all 12744
imp 12745 89
+ 3691 7851
= 17 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12746 12752
imp 12753 89
imp 12754 89
imp 3684 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
spec 12725 414 3589
= 7969 3457
imp 12780 89
all 12781
imp 12782 89
+ 3462 7967
= 17 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12783 12789
imp 12790 89
imp 12791 89
imp 3455 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
spec 12776 133 3589
= 8085 8319
imp 12814 89
all 12815
imp 12816 89
+ 8324 8083
= 17 12818
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
imp 12817 12823
imp 12824 89
imp 12825 89
imp 12571 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
all 12841
imp 12842 89
spec 12810 118 3589
= 8201 3036
imp 12845 89
all 12846
imp 12847 89
+ 3041 8199
= 17 12849
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 12848 12854
imp 12855 89
imp 12856 89
imp 12530 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
spec 12841 17 3589
= 8317 8476
imp 12873 89
all 12874
imp 12875 89
+ 8481 8315
= 17 12877
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
imp 12876 12882
imp 12883 89
imp 12884 89
imp 12476 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
spec 12869 5 3589
spec 12894 1 3589
* 7996 7996
+ 12899 958
s 12900
+ 12901 1
= 12902 1980
imp 12903 89
all 12904
imp 12905 89
+ 1985 12900
= 1694 12907
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 12906 12912
imp 12913 89
= 8474 5662
imp 12915 89
all 12916
imp 12917 89
+ 5667 8472
= 958 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12918 12924
imp 12925 89
imp 12926 89
imp 12914 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
spec 12413 740 3589
s 8398
+ 12934 1
= 12935 5472
imp 12936 89
all 12937
imp 12938 89
+ 5477 8398
= 1280 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12939 12945
imp 12946 89
imp 12742 89
imp 12947 12948
imp 12949 89
spec 12930 569 3589
mp 12947 3589 3589
mp 12742 12952 3589
intro 12953
mp 12950 12951 12954
intro 12955
mp 12932 12933 12956
intro 12957
mp 12415 12898 12958
intro 12959
mp 12896 12897 12960
intro 12961
mp 12871 12872 12962
intro 12963
mp 12843 12844 12964
intro 12965
mp 12812 12813 12966
intro 12967
mp 12778 12779 12968
intro 12969
intro 12970
* 2634 773
s 12972
= 7 12973
imp 12974 89
all 12975
imp 12976 89
* 1 12973
+ 12978 5
= 958 12979
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 12977 12984
imp 12985 89
subst 12986 562 1226 3589 3589
mp 12742 12971 12987
mp 12727 3589 12988
intro 12989
gen 12990
mp 1229 3589 12991
intro 12992
dne 12993
mp 12688 3589 12994
intro 12995
gen 12996
mp 1232 3589 12997
intro 12998
dne 12999
mp 12649 3589 13000
intro 13001
gen 13002
mp 1235 3589 13003
intro 13004
dne 13005
mp 12610 3589 13006
intro 13007
gen 13008
mp 1238 3589 13009
intro 13010
dne 13011
mp 12556 3589 13012
intro 13013
gen 13014
mp 1241 3589 13015
intro 13016
dne 13017
mp 12515 3589 13018
intro 13019
gen 13020
mp 1244 12464 13021
intro 13022
dne 13023
mp 12433 3589 13024
intro 13025
gen 13026
mp 12362 12376 13027
intro 13028
dne 13029
intro 13030
= 7 3769
imp 13032 89
all 13033
imp 13034 89
+ 3774 5
= 958 13036
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 13035 13041
imp 13042 89
subst 13043 17 248 3589 3589
mp 3551 13031 13044
intro 13045
mp 3363 3589 3589
intro 13047
intro 13048
mp 11062 3589 13049
intro 13050
dne 13051
mp 3363 13046 13052
intro 13053
mp 1157 3589 3589
intro 13055
intro 13056
mp 11062 3589 13057
intro 13058
dne 13059
mp 1157 13054 13060
intro 13061
mp 11063 13062 3589
mp 12348 3589 13063
intro 13064
gen 13065
mp 11065 3589 13066
intro 13067
dne 13068
mp 12309 3589 13069
intro 13070
gen 13071
mp 11068 12270 13072
intro 13073
dne 13074
mp 11061 3589 13075
intro 13076
gen 13077
mp 11005 11022 13078
intro 13079
dne 13080
intro 13081
intro 13082
intro 13083
gen 13084
gen 13085
gen 13086
gen 13087
gen 13088
gen 13089
gen 13090
gen 13091
gen 13092
mp 2934 11003 13093
intro 13094
= 5 0
imp 13096 89
= 17 199
imp 13098 89
all 13099
spec 204 5 3589
mp 13097 13101 3589
= 118 248
imp 13103 3364
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
spec 3622 1 3635
imp 1381 11181
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
= 133 246
= 4949 1280
imp 13122 89
all 13123
imp 13124 89
= 4949 17
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 13125 13130
imp 13131 89
imp 13132 89
imp 4948 13133
imp 13134 89
= 4964 1382
imp 13136 1520
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 13135 13177
imp 13135 89
imp 13179 1579
imp 13180 89
imp 13178 13181
imp 13182 89
imp 375 13183
imp 2527 13184
all 13185
all 13186
imp 13187 89
imp 3192 13188
imp 13189 89
imp 13190 89
imp 13121 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 2780 11331
= 5355 1445
imp 13207 89
all 13208
imp 13209 89
= 5355 17
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
imp 13210 13215
imp 13216 89
imp 13217 89
imp 5354 13218
imp 13219 89
= 5370 1382
imp 13221 1520
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13220 13262
imp 13220 89
imp 13264 1579
imp 13265 89
imp 13263 13266
imp 13267 89
imp 375 13268
imp 3302 13269
all 13270
all 13271
imp 13272 89
imp 1381 13273
imp 13274 89
imp 13275 89
imp 1380 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 11500
all 13291
= 2189 1452
imp 13293 89
all 13294
imp 13295 89
imp 13296 2198
imp 13297 89
imp 13298 89
imp 2188 13299
imp 13300 89
imp 13301 2246
imp 13301 89
imp 13303 1579
imp 13304 89
imp 13302 13305
imp 13306 89
imp 375 13307
imp 4348 13308
all 13309
all 13310
imp 13311 89
imp 1381 13312
imp 13313 89
imp 13314 89
imp 1380 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 11711
all 13330
all 13331
spec 2311 773 3589
spec 13332 6 13333
spec 13292 1 13334
spec 13206 17 13335
* 832 569
s 13337
= 715 13338
imp 13339 89
all 13340
imp 13341 89
* 1 13338
+ 13343 118
= 740 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13342 13349
imp 13350 89
= 612 1425
imp 13352 89
all 13353
imp 13354 89
* 611 773
s 13356
= 175 13357
imp 13358 89
all 13359
imp 13360 89
* 1 13357
+ 13362 17
= 958 13363
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
imp 13361 13368
imp 13369 89
* 907 773
s 13371
= 7 13372
imp 13373 89
all 13374
imp 13375 89
* 1 13372
+ 13377 5
= 958 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13376 13383
imp 13384 89
imp 13385 13290
imp 13370 13386
imp 13355 13387
all 13388
spec 11161 5 3589
spec 13389 1 13390
spec 2783 17 13391
+ 832 1
= 13393 1275
imp 13394 89
all 13395
imp 13396 89
+ 1364 1
= 13398 6
imp 13399 89
all 13400
imp 13401 89
= 715 5
imp 13403 89
all 13404
imp 13405 89
imp 13402 13406
spec 302 6 3589
spec 13407 740 13408
= 7 1392
imp 13410 89
all 13411
imp 13412 89
subst 13413 118 6 3589 3589
mp 13397 13409 13414
mp 9400 13392 13415
mp 749 13416 3589
* 6 740
s 13418
= 612 13419
imp 13420 89
all 13421
imp 13422 89
* 1 13419
+ 13424 133
= 773 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 13423 13430
imp 13431 89
subst 13432 118 6 3589 3589
mp 13351 13417 13433
mp 13205 13336 13434
mp 13120 3589 13435
intro 13436
gen 13437
mp 11007 13112 13438
intro 13439
dne 13440
mp 13111 3589 13441
intro 13442
gen 13443
mp 13100 13102 13444
intro 13445
dne 13446
mp 2833 3589 13447
intro 13448
imp 11068 89
= 7 2691
imp 13451 89
all 13452
imp 13453 89
+ 2696 5
= 562 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 13454 13460
imp 13461 89
= 7 3250
imp 13463 89
all 13464
imp 13465 89
+ 3255 5
= 569 13467
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
imp 13466 13472
imp 13473 89
imp 13474 9797
imp 3263 13475
= 175 3120
imp 13477 89
all 13478
imp 13479 89
+ 3125 17
= 740 13481
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 13480 13486
imp 13487 89
= 7 3120
imp 13489 89
all 13490
imp 13491 89
+ 3125 5
= 740 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13492 13498
imp 13499 89
imp 13500 110
imp 13488 13501
all 13502
= 7 2710
imp 13504 89
all 13505
imp 13506 89
+ 2715 5
= 773 13508
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
imp 13507 13513
imp 13514 89
imp 13515 110
imp 2723 13516
all 13517
all 13518
= 958 512
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 510 13524
imp 13525 89
= 958 667
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 666 13531
imp 13532 89
imp 13533 110
imp 13526 13534
all 13535
all 13536
all 13537
spec 680 414 3589
spec 13538 133 13539
spec 13519 0 13540
spec 13503 118 13541
spec 13476 1 13542
mp 2704 13543 3589
* 6 562
s 13545
= 175 13546
imp 13547 89
all 13548
imp 13549 89
* 1 13546
+ 13551 17
= 569 13552
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 13550 13557
imp 13558 89
subst 13559 5 0 3589 3589
mp 13462 13544 13560
imp 1157 3239
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 13450
imp 900 9542
all 13571
all 13572
imp 13573 89
imp 1157 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 1270
all 13583
spec 1273 740 3589
spec 13584 569 13585
spec 13570 118 13586
mp 2689 13587 3589
subst 13450 118 1 13561 13588
mp 2833 3589 13589
intro 13590
mp 13097 13449 13591
intro 13592
dne 13593
intro 13594
mp 2813 13595 10032
intro 13596
mp 2801 13597 10040
intro 13598
mp 2816 13599 10048
intro 13600
mp 2786 13601 10056
intro 13602
mp 2819 13603 10064
intro 13604
mp 2704 13605 10072
intro 13606
mp 2822 13607 10080
intro 13608
mp 2689 13609 10088
intro 13610
mp 2825 13611 3589
intro 13612
intro 13613
intro 13614
gen 13615
gen 13616
gen 13617
gen 13618
gen 13619
gen 13620
gen 13621
gen 13622
gen 13623
mp 2845 13095 13624
intro 13625
imp 11072 2410
all 13627
all 13628
all 13629
* 3385 17
s 13631
= 612 13632
imp 13633 89
all 13634
imp 13635 89
* 1 13632
+ 13637 133
= 118 13638
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 13636 13643
imp 13644 89
imp 13645 2442
imp 13646 89
imp 13647 89
imp 13630 13648
imp 13649 89
imp 13650 89
imp 1346 13651
imp 13652 89
imp 13653 89
imp 2363 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 2630 13668
all 13669
imp 1657 89
all 13671
imp 13672 89
ind 2630
* 5 1382
s 13675
+ 13676 1
= 13677 834
imp 13678 89
all 13679
imp 13680 89
+ 839 13675
= 133 13682
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 13681 13687
imp 13688 89
imp 375 13689
imp 957 13690
all 13691
all 13692
imp 13693 993
imp 13694 89
imp 13695 89
imp 824 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13704 1033
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 375 13712
imp 900 13713
all 13714
all 13715
imp 13716 89
imp 1157 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
spec 1213 5 3589
spec 13728 1 13729
imp 1350 2410
all 13731
all 13732
all 13733
imp 1623 2442
imp 13735 89
imp 13736 89
imp 13734 13737
imp 13738 89
imp 13739 89
imp 1346 13740
imp 13741 89
imp 13742 89
imp 2363 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
spec 13755 1 3589
imp 1923 13713
all 13759
all 13760
imp 13761 89
imp 1157 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 13770 13754
imp 375 3179
imp 900 13772
all 13773
all 13774
imp 13775 89
imp 1157 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 1279 2506
all 13785
all 13786
imp 13787 89
imp 1157 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 13796 1646
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 13784 13807
all 13808
spec 1660 17 3589
spec 13809 5 13810
spec 13771 1 13811
mp 1209 13812 3589
mp 1657 13758 13813
intro 13814
mp 13757 3589 13815
intro 13816
gen 13817
mp 1211 13730 13818
intro 13819
dne 13820
mp 13673 13674 13821
= 715 773
imp 13823 89
all 13824
imp 13825 89
imp 13826 2566
all 13827
all 13828
all 13829
* 896 17
s 13831
= 612 13832
imp 13833 89
all 13834
imp 13835 89
* 1 13832
+ 13837 133
= 118 13838
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 13836 13843
imp 13844 89
imp 13845 2599
imp 13846 89
imp 13847 89
imp 13830 13848
imp 13849 89
imp 13850 89
imp 1346 13851
imp 13852 89
imp 13853 89
imp 2518 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 1157 2681
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
= 715 1392
imp 13874 89
all 13875
imp 13876 89
imp 1379 2780
imp 1363 13878
imp 13877 13879
all 13880
all 13881
all 13882
* 4329 17
s 13884
= 612 13885
imp 13886 89
all 13887
imp 13888 89
* 1 13885
+ 13890 133
= 118 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13889 13896
imp 13897 89
imp 1624 2805
imp 13899 89
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 13898 13907
imp 13908 89
imp 13909 89
imp 13883 13910
imp 13911 89
imp 13912 89
imp 1346 13913
imp 13914 89
imp 13915 89
imp 13873 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 13865 13930
imp 2367 13879
all 13932
all 13933
all 13934
imp 2429 13907
imp 13936 89
imp 13937 89
imp 13935 13938
imp 13939 89
imp 13940 89
imp 1346 13941
imp 13942 89
imp 13943 89
imp 13873 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 1379 3339
imp 1363 13956
imp 2522 13957
all 13958
all 13959
all 13960
imp 2586 3373
imp 13962 89
imp 13963 89
imp 13961 13964
imp 13965 89
imp 13966 89
imp 1346 13967
imp 13968 89
imp 13969 89
imp 13569 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13955 13984
all 13985
imp 2173 3235
all 13987
all 13988
imp 13989 89
imp 1157 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13998 2451
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 2467 9542
all 14010
all 14011
imp 14012 89
imp 1157 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 2608
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 14009 14035
all 14036
all 14037
spec 2626 118 3589
spec 14038 17 14039
spec 13986 5 14040
spec 13931 1 14041
mp 2462 14042 3589
mp 2622 3589 14043
intro 14044
gen 14045
mp 2629 3589 14046
intro 14047
dne 14048
intro 14049
gen 14050
mp 13670 13822 14051
gen 14052
gen 14053
mp 2633 13626 14054
intro 14055
= 715 2463
imp 14057 89
all 14058
imp 14059 89
imp 14060 13957
all 14061
all 14062
all 14063
s 2059
* 14065 17
s 14066
= 612 14067
imp 14068 89
all 14069
imp 14070 89
* 1 14067
+ 14072 133
= 118 14073
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 14071 14078
imp 14079 89
imp 14080 3373
imp 14081 89
imp 14082 89
imp 14064 14083
imp 14084 89
imp 14085 89
imp 1346 14086
imp 14087 89
imp 14088 89
imp 13569 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 1157 9546
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
= 715 2634
imp 14112 89
all 14113
imp 14114 89
imp 1379 11156
imp 1363 14116
imp 14115 14117
all 14118
all 14119
all 14120
* 5301 17
s 14122
= 612 14123
imp 14124 89
all 14125
imp 14126 89
* 1 14123
+ 14128 133
= 118 14129
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 14127 14134
imp 14135 89
imp 1624 11181
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
imp 14136 14145
imp 14146 89
imp 14147 89
imp 14121 14148
imp 14149 89
imp 14150 89
imp 1346 14151
imp 14152 89
imp 14153 89
imp 14111 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
= 740 246
= 4222 1158
imp 14170 89
all 14171
imp 14172 89
imp 14173 4231
imp 14174 89
imp 14175 89
imp 4221 14176
imp 14177 89
imp 14178 4280
imp 14178 89
imp 14180 1579
imp 14181 89
imp 14179 14182
imp 14183 89
imp 375 14184
imp 3196 14185
all 14186
all 14187
imp 14188 89
imp 1381 14189
imp 14190 89
imp 14191 89
imp 14169 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
all 14207
imp 1157 2590
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
= 4364 1382
imp 14217 89
all 14218
imp 14219 89
imp 14220 4373
imp 14221 89
imp 14222 89
imp 4363 14223
imp 14224 89
imp 14225 4423
imp 14225 89
imp 14227 1579
imp 14228 89
imp 14226 14229
imp 14230 89
imp 375 14231
imp 1387 14232
all 14233
all 14234
imp 14235 89
imp 1381 14236
imp 14237 89
imp 14238 89
imp 1380 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14216 14256
= 2189 1443
imp 14258 89
all 14259
imp 14260 89
imp 14261 2198
imp 14262 89
imp 14263 89
imp 2188 14264
imp 14265 89
imp 14266 2246
imp 14266 89
imp 14268 1579
imp 14269 89
imp 14267 14270
imp 14271 89
imp 375 14272
imp 2371 14273
all 14274
all 14275
imp 14276 89
imp 1381 14277
imp 14278 89
imp 14279 89
imp 1380 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 2833 14297
all 14298
spec 2280 414 3589
spec 14299 611 14300
spec 14257 118 14301
mp 2441 14302 3589
imp 1157 11260
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
= 715 1476
imp 14312 89
all 14313
imp 14314 89
imp 1379 4530
imp 1363 14316
imp 14315 14317
all 14318
all 14319
all 14320
* 9212 17
s 14322
= 612 14323
imp 14324 89
all 14325
imp 14326 89
* 1 14323
+ 14328 133
= 118 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14327 14334
imp 14335 89
imp 1624 11303
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 14336 14345
imp 14346 89
imp 14347 89
imp 14321 14348
imp 14349 89
imp 14350 89
imp 1346 14351
imp 14352 89
imp 14353 89
imp 14311 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
* 14065 5
s 14369
= 715 14370
imp 14371 89
all 14372
imp 14373 89
* 1 14370
+ 14375 118
= 17 14376
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 14374 14381
imp 14382 89
imp 2173 750
all 14384
all 14385
imp 14386 89
imp 14383 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
all 14393
* 5301 5
s 14395
= 715 14396
imp 14397 89
all 14398
imp 14399 89
* 1 14396
+ 14401 118
= 17 14402
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
imp 14400 14407
imp 14408 89
imp 782 375
imp 2467 14410
all 14411
all 14412
imp 14413 89
imp 14409 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
all 14420
imp 14421 89
imp 3845 375
imp 733 14423
all 14424
all 14425
imp 14426 89
imp 729 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
all 14435
= 1425 742
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
imp 739 14441
imp 14442 89
imp 14443 375
imp 733 14444
all 14445
all 14446
imp 14447 89
imp 729 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
all 14456
all 14457
spec 765 118 3589
spec 14458 17 14459
spec 14436 613 14460
spec 14422 1 14461
imp 1157 11379
imp 14463 89
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
= 715 1383
imp 14471 89
all 14472
imp 14473 89
imp 1379 11447
imp 1363 14475
imp 14474 14476
all 14477
all 14478
all 14479
* 5317 17
s 14481
= 612 14482
imp 14483 89
all 14484
imp 14485 89
* 1 14482
+ 14487 133
= 118 14488
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
imp 14486 14493
imp 14494 89
imp 1624 11472
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 14495 14504
imp 14505 89
imp 14506 89
imp 14480 14507
imp 14508 89
imp 14509 89
imp 1346 14510
imp 14511 89
imp 14512 89
imp 14470 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
imp 1157 11548
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
= 715 1444
imp 14536 89
all 14537
imp 14538 89
imp 1379 11643
imp 1363 14540
imp 14539 14541
all 14542
all 14543
all 14544
* 9060 17
s 14546
= 612 14547
imp 14548 89
all 14549
imp 14550 89
* 1 14547
+ 14552 133
= 118 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
imp 14551 14558
imp 14559 89
imp 1624 11668
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14560 14569
imp 14570 89
imp 14571 89
imp 14545 14572
imp 14573 89
imp 14574 89
imp 1346 14575
imp 14576 89
imp 14577 89
imp 14535 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
= 4174 14482
imp 14593 89
all 14594
imp 14595 89
+ 14487 562
= 118 14597
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 14596 14602
imp 14603 89
imp 9503 11472
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
imp 14604 14613
imp 14614 89
imp 14615 89
imp 14480 14616
imp 14617 89
imp 14618 89
imp 1346 14619
imp 14620 89
imp 14621 89
imp 14470 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
spec 14590 17 3589
= 133 1339
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 1337 14639
imp 14640 89
= 569 1356
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 1354 14646
imp 14647 89
= 569 1372
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 1370 14653
imp 14654 89
imp 14655 4530
imp 14648 14656
imp 14315 14657
all 14658
all 14659
all 14660
= 3248 14323
imp 14662 89
all 14663
imp 14664 89
+ 14328 414
= 133 14666
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 14665 14671
imp 14672 89
imp 3192 11303
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
imp 14673 14682
imp 14683 89
imp 14684 89
imp 14661 14685
imp 14686 89
imp 14687 89
imp 14641 14688
imp 14689 89
imp 14690 89
imp 14311 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
spec 14631 5 3589
spec 14697 1 3589
imp 1624 3239
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
= 612 811
imp 14710 89
all 14711
imp 14712 89
+ 816 133
= 17 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14713 14719
imp 14720 89
* 1364 133
s 14722
= 7 14723
imp 14724 89
all 14725
imp 14726 89
* 1 14723
+ 14728 5
= 414 14729
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 14727 14734
imp 14735 89
imp 14736 3339
imp 519 14737
imp 14060 14738
all 14739
all 14740
all 14741
imp 1381 3364
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 14383 14751
imp 14752 89
imp 14753 89
imp 14742 14754
imp 14755 89
imp 14756 89
imp 14721 14757
imp 14758 89
imp 14759 89
imp 14709 14760
imp 14761 89
spec 14157 118 3589
mp 14709 3589 3589
= 266 2059
imp 14765 89
all 14766
imp 14767 89
= 266 1275
imp 14769 89
all 14770
imp 14771 89
imp 13474 1346
imp 14772 14773
spec 14385 0 3589
spec 14774 118 14775
spec 270 569 3589
mp 14768 14776 14777
mp 2704 14778 3589
mp 14721 3589 14779
= 17 958
imp 14781 89
= 612 1047
imp 14783 89
all 14784
imp 14785 89
= 715 13357
imp 14787 89
all 14788
imp 14789 89
+ 13362 118
= 958 14791
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
imp 14790 14796
imp 14797 89
= 5355 1452
imp 14799 89
all 14800
imp 14801 89
imp 14802 13215
imp 14803 89
imp 14804 89
imp 5354 14805
imp 14806 89
imp 14807 13262
imp 14807 89
imp 14809 1579
imp 14810 89
imp 14808 14811
imp 14812 89
imp 375 14813
imp 4348 14814
all 14815
all 14816
imp 14817 89
imp 1381 14818
imp 14819 89
imp 14820 89
imp 4206 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 13385 14835
imp 14798 14836
imp 14786 14837
= 3248 1158
imp 14839 89
all 14840
imp 14841 89
* 613 958
s 14843
= 175 14844
imp 14845 89
all 14846
imp 14847 89
* 1 14844
+ 14849 17
= 1425 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14848 14855
imp 14856 89
* 3385 958
s 14858
= 7 14859
imp 14860 89
all 14861
imp 14862 89
* 1 14859
+ 14864 5
= 1425 14865
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
imp 14863 14870
imp 14871 89
= 4072 1815
imp 14873 89
all 14874
imp 14875 89
imp 14876 4081
imp 14877 89
imp 14878 89
imp 4071 14879
imp 14880 89
imp 14881 4130
imp 14881 89
imp 14883 1579
imp 14884 89
imp 14882 14885
imp 14886 89
imp 375 14887
imp 4493 14888
all 14889
all 14890
imp 14891 89
imp 1381 14892
imp 14893 89
imp 14894 89
imp 1380 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
imp 14872 14909
imp 14857 14910
imp 14842 14911
all 14912
imp 4489 11447
imp 4474 14914
imp 11391 14915
all 14916
all 14917
spec 14918 17 3589
spec 14913 5 14919
spec 14838 1 14920
mp 3267 14921 3589
imp 11703 578
imp 3196 14923
all 14924
all 14925
* 174 1425
s 14927
= 7 14928
imp 14929 89
all 14930
imp 14931 89
* 1 14928
+ 14933 5
= 1047 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14932 14939
imp 14940 89
imp 14941 749
imp 1387 14942
all 14943
all 14944
= 612 2634
imp 14946 89
all 14947
imp 14948 89
* 611 414
s 14950
= 7 14951
imp 14952 89
all 14953
imp 14954 89
* 1 14951
+ 14956 5
= 562 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14955 14962
imp 14963 89
= 7 13357
imp 14965 89
all 14966
imp 14967 89
+ 13362 5
= 958 14969
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14968 14974
imp 14975 89
imp 14964 14976
imp 14949 14977
imp 14945 14978
* 174 1047
s 14980
= 7 14981
imp 14982 89
all 14983
imp 14984 89
* 1 14981
+ 14986 5
= 1158 14987
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
imp 14985 14992
imp 14993 89
imp 14994 782
imp 2371 14995
all 14996
all 14997
imp 578 11703
imp 3196 14999
imp 14998 15000
all 15001
* 174 1158
s 15003
= 7 15004
imp 15005 89
all 15006
imp 15007 89
* 1 15004
+ 15009 5
= 1382 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15008 15015
imp 15016 89
imp 15017 3845
imp 561 15018
all 15019
all 15020
imp 749 14941
imp 790 15022
imp 15021 15023
all 15024
all 15025
* 174 1382
s 15027
= 7 15028
imp 15029 89
all 15030
imp 15031 89
* 1 15028
+ 15033 5
= 1443 15034
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 15032 15039
imp 15040 89
= 1425 571
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 568 15046
imp 15047 89
imp 15041 15048
imp 561 15049
all 15050
all 15051
= 773 693
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
imp 691 15057
imp 15058 89
imp 15059 14994
imp 790 15060
imp 15052 15061
all 15062
all 15063
all 15064
* 174 1443
s 15066
= 7 15067
imp 15068 89
all 15069
imp 15070 89
* 1 15067
+ 15072 5
= 1280 15073
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 15071 15078
imp 15079 89
imp 15080 578
imp 561 15081
all 15082
all 15083
imp 797 15017
imp 790 15085
imp 15084 15086
all 15087
all 15088
all 15089
all 15090
= 1694 775
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 772 15096
imp 15097 89
imp 15098 578
imp 561 15099
all 15100
all 15101
= 1443 571
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 568 15107
imp 15108 89
imp 797 15109
imp 790 15110
imp 15102 15111
all 15112
all 15113
all 15114
all 15115
all 15116
spec 806 740 3589
spec 15117 569 15118
spec 15091 133 15119
spec 15065 118 15120
spec 15026 1392 15121
spec 15002 17 15122
spec 14979 5 15123
mp 14926 15124 3589
mp 14060 15125 3589
mp 519 15126 3589
mp 2723 14922 15127
= 13398 2463
imp 15129 89
all 15130
imp 15131 89
+ 907 1
= 15133 2634
imp 15134 89
all 15135
imp 15136 89
* 907 414
s 15138
= 7 15139
imp 15140 89
all 15141
imp 15142 89
* 1 15139
+ 15144 5
= 562 15145
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 15143 15150
imp 15151 89
imp 15152 13385
imp 15137 15153
imp 14945 15154
spec 15002 174 15122
spec 15155 1 15156
mp 14926 15157 3589
= 612 5
imp 15159 89
all 15160
imp 15161 89
= 15133 6
imp 15163 89
all 15164
imp 15165 89
imp 15162 15166
spec 181 174 3589
spec 15167 958 15168
mp 3267 15169 3589
mp 15132 15158 15170
mp 14736 15171 3589
mp 2738 15128 15172
intro 15173
= 119 1425
imp 15175 89
all 15176
imp 15177 89
imp 9788 15162
imp 685 15179
spec 216 17 3589
spec 15180 958 15181
= 612 6
imp 15183 89
all 15184
imp 15185 89
imp 15186 685
spec 302 17 3589
spec 15187 958 15188
mp 14060 15189 3589
mp 15178 15182 15190
mp 14782 15191 3589
mp 3267 15174 15192
mp 3339 3589 15193
intro 15194
= 4752 1452
imp 15196 89
all 15197
imp 15198 89
= 4752 17
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 15199 15204
imp 15205 89
imp 15206 89
imp 4751 15207
imp 15208 89
= 4767 1382
imp 15210 1520
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
imp 15209 15251
imp 15209 89
imp 15253 1579
imp 15254 89
imp 15252 15255
imp 15256 89
imp 375 15257
imp 4348 15258
all 15259
all 15260
imp 15261 89
imp 1624 15262
imp 15263 89
imp 15264 89
imp 4206 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
subst 10825 17 958 3589 10827
= 809 3298
imp 15281 89
all 15282
imp 15283 89
= 59 3668
imp 15285 89
all 15286
imp 15287 89
= 1 3298
imp 1398 15289
imp 15288 15290
all 15291
imp 15292 89
imp 15284 15293
imp 15294 89
* 3298 1
= 15296 1452
imp 15297 89
all 15298
imp 15299 89
= 15296 17
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
imp 15300 15305
imp 15306 89
imp 15307 89
imp 15295 15308
imp 15309 89
= 6405 1382
imp 15311 1520
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 15310 15352
imp 15310 89
imp 15354 1579
imp 15355 89
imp 15353 15356
imp 15357 89
imp 375 15358
imp 4348 15359
all 15360
all 15361
imp 15362 89
imp 1624 15363
imp 15364 89
imp 15365 89
imp 13121 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
= 175 8784
imp 15381 89
all 15382
imp 15383 89
+ 8789 17
= 414 15385
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
imp 15384 15390
imp 15391 89
= 5486 8784
imp 15393 89
all 15394
imp 15395 89
+ 8789 958
= 414 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 15396 15402
imp 15403 89
* 2634 414
s 15405
= 5660 15406
imp 15407 89
all 15408
imp 15409 89
* 1 15406
+ 15411 1425
= 562 15412
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 15410 15417
imp 15418 89
= 7 15406
imp 15420 89
all 15421
imp 15422 89
+ 15411 5
= 562 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 15423 15429
imp 15430 89
= 958 1
imp 15431 15432
imp 15419 15433
* 1476 562
s 15435
= 175 15436
imp 15437 89
all 15438
imp 15439 89
* 1 15436
+ 15441 17
= 569 15442
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 15440 15447
imp 15448 89
= 7 15436
imp 15450 89
all 15451
imp 15452 89
+ 15441 5
= 569 15454
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
imp 15453 15459
imp 15460 89
imp 15461 110
imp 15449 15462
all 15463
* 333 569
s 15465
= 175 15466
imp 15467 89
all 15468
imp 15469 89
* 1 15466
+ 15471 17
= 740 15472
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 15470 15477
imp 15478 89
= 7 15466
imp 15480 89
all 15481
imp 15482 89
+ 15471 5
= 740 15484
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
imp 15483 15489
imp 15490 89
imp 15491 110
imp 15479 15492
all 15493
all 15494
= 773 512
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
imp 510 15500
imp 15501 89
= 773 667
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
imp 666 15507
imp 15508 89
imp 15509 110
imp 15502 15510
all 15511
all 15512
all 15513
spec 680 133 3589
spec 15514 118 15515
spec 15495 958 15516
spec 15464 773 15517
spec 15434 5 15518
= 5486 12729
imp 15520 89
all 15521
imp 15522 89
+ 12734 958
= 773 15524
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
imp 15523 15529
imp 15530 89
= 5660 2463
imp 15532 89
all 15533
imp 15534 89
+ 2634 1
= 15536 2634
imp 15537 89
all 15538
imp 15539 89
imp 12986 15431
imp 15540 15541
spec 14925 958 3589
spec 15542 773 15543
spec 92 1392 3589
mp 15535 15544 15545
mp 15531 15546 3589
mp 15404 15519 15547
* 6 414
s 15549
= 715 15550
imp 15551 89
all 15552
imp 15553 89
* 1 15550
+ 15555 118
= 562 15556
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 15554 15561
imp 15562 89
subst 15563 17 958 3589 3589
mp 15392 15548 15564
= 1382 246
imp 1381 15363
imp 15567 89
imp 15568 89
imp 15566 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
all 15581
imp 15582 89
* 5317 133
s 15584
= 7 15585
imp 15586 89
all 15587
imp 15588 89
* 1 15585
+ 15590 5
= 414 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15589 15596
imp 15597 89
= 4174 15585
imp 15599 89
all 15600
imp 15601 89
+ 15590 562
= 414 15603
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 15602 15608
imp 15609 89
* 9060 414
s 15611
= 4312 15612
imp 15613 89
all 15614
imp 15615 89
* 1 15612
+ 15617 569
= 562 15618
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 15616 15623
imp 15624 89
= 7 15612
imp 15626 89
all 15627
imp 15628 89
+ 15617 5
= 562 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15629 15635
imp 15636 89
imp 15637 3085
imp 15625 15638
* 9091 562
s 15640
= 175 15641
imp 15642 89
all 15643
imp 15644 89
* 1 15641
+ 15646 17
= 569 15647
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
imp 15645 15652
imp 15653 89
= 7 15641
imp 15655 89
all 15656
imp 15657 89
+ 15646 5
= 569 15659
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
imp 15658 15664
imp 15665 89
imp 15666 110
imp 15654 15667
all 15668
spec 15495 1392 15516
spec 15669 414 15670
spec 15639 1 15671
mp 15610 15672 3589
s 6
* 15674 414
s 15675
= 175 15676
imp 15677 89
all 15678
imp 15679 89
* 1 15676
+ 15681 17
= 562 15682
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
imp 15680 15687
imp 15688 89
subst 15689 17 958 3589 3589
mp 15598 15673 15690
subst 15583 414 1 15691 3589
subst 15380 773 5 15565 15692
subst 15279 958 17 15280 15693
mp 3339 3589 15694
intro 15695
mp 14782 15195 15696
intro 15697
dne 15698
intro 15699
intro 15700
intro 15701
gen 15702
gen 15703
gen 15704
mp 14742 3589 15705
mp 14383 3589 3589
= 958 246
= 809 1383
imp 15709 89
all 15710
imp 15711 89
= 59 1444
imp 15713 89
all 15714
imp 15715 89
= 1 1383
imp 1398 15717
imp 15716 15718
all 15719
imp 15720 89
imp 15712 15721
imp 15722 89
* 1383 1
= 15724 1443
imp 15725 89
all 15726
imp 15727 89
= 15724 17
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
imp 15728 15733
imp 15734 89
imp 15735 89
imp 15723 15736
imp 15737 89
= 6005 1382
imp 15739 1520
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 15738 15780
imp 15738 89
imp 15782 1579
imp 15783 89
imp 15781 15784
imp 15785 89
imp 375 15786
imp 2371 15787
all 15788
all 15789
imp 15790 89
imp 3192 15791
imp 15792 89
imp 15793 89
imp 15708 15794
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
= 1425 246
= 809 1444
imp 15810 89
all 15811
imp 15812 89
= 59 2523
imp 15814 89
all 15815
imp 15816 89
= 1 1444
imp 1398 15818
imp 15817 15819
all 15820
imp 15821 89
imp 15813 15822
imp 15823 89
* 1444 1
= 15825 1280
imp 15826 89
all 15827
imp 15828 89
= 15825 17
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
imp 15829 15834
imp 15835 89
imp 15836 89
imp 15824 15837
imp 15838 89
= 6105 1382
imp 15840 1520
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15839 15881
imp 15839 89
imp 15883 1579
imp 15884 89
imp 15882 15885
imp 15886 89
imp 375 15887
imp 2527 15888
all 15889
all 15890
imp 15891 89
imp 1381 15892
imp 15893 89
imp 15894 89
imp 15809 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 15909 11213
= 809 2523
imp 15911 89
all 15912
imp 15913 89
= 59 2739
imp 15915 89
all 15916
imp 15917 89
= 1 2523
imp 1398 15919
imp 15918 15920
all 15921
imp 15922 89
imp 15914 15923
imp 15924 89
* 2523 1
= 15926 1694
imp 15927 89
all 15928
imp 15929 89
= 15926 17
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 15930 15935
imp 15936 89
imp 15937 89
imp 15925 15938
imp 15939 89
= 6205 1382
imp 15941 1520
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
all 15980
imp 15981 89
imp 15940 15982
imp 15940 89
imp 15984 1579
imp 15985 89
imp 15983 15986
imp 15987 89
imp 375 15988
imp 2743 15989
all 15990
all 15991
imp 15992 89
imp 1381 15993
imp 15994 89
imp 15995 89
imp 1380 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 16010 11331
all 16011
= 2189 1445
imp 16013 89
all 16014
imp 16015 89
imp 16016 2198
imp 16017 89
imp 16018 89
imp 2188 16019
imp 16020 89
imp 16021 2246
imp 16021 89
imp 16023 1579
imp 16024 89
imp 16022 16025
imp 16026 89
imp 375 16027
imp 3302 16028
all 16029
all 16030
imp 16031 89
imp 1381 16032
imp 16033 89
imp 16034 89
imp 1380 16035
imp 16036 89
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 16049 11500
all 16050
all 16051
spec 2311 740 3589
spec 16052 1919 16053
spec 16012 562 16054
spec 15910 17 16055
mp 15808 16056 3589
mp 14750 15707 16057
intro 16058
mp 14753 15706 16059
intro 16060
mp 14756 14780 16061
intro 16062
mp 14759 14764 16063
intro 16064
mp 14762 14763 16065
intro 16066
mp 14159 14701 16067
intro 16068
mp 14699 14700 16069
intro 16070
mp 14633 14634 16071
intro 16072
intro 16073
mp 14386 3589 3589
intro 16075
intro 16076
mp 14388 3589 16077
intro 16078
dne 16079
mp 14386 16074 16080
intro 16081
intro 15707
intro 16083
mp 14388 3589 16084
intro 16085
dne 16086
mp 14383 16082 16087
intro 16088
mp 14389 16089 3589
mp 14592 3589 16090
intro 16091
gen 16092
mp 14391 3589 16093
intro 16094
dne 16095
mp 14527 3589 16096
intro 16097
gen 16098
mp 14394 14462 16099
intro 16100
dne 16101
mp 14368 3589 16102
intro 16103
gen 16104
mp 14208 14303 16105
intro 16106
dne 16107
intro 16108
mp 2441 3589 3589
intro 16110
intro 16111
mp 2443 3589 16112
intro 16113
dne 16114
mp 2441 16109 16115
intro 16116
mp 2429 3589 3589
intro 16118
intro 16119
mp 2443 3589 16120
intro 16121
dne 16122
mp 2429 16117 16123
intro 16124
mp 2444 3589 3589
intro 16126
intro 16127
mp 2446 3589 16128
intro 16129
dne 16130
mp 2444 16125 16131
intro 16132
mp 2414 3589 3589
intro 16134
intro 16135
mp 2446 3589 16136
intro 16137
dne 16138
mp 2414 16133 16139
intro 16140
mp 2447 3589 3589
intro 16142
intro 16143
mp 2449 3589 16144
intro 16145
dne 16146
mp 2447 16141 16147
intro 16148
mp 1346 3589 3589
intro 16150
intro 16151
mp 2449 3589 16152
intro 16153
dne 16154
mp 1346 16149 16155
intro 16156
mp 2450 3589 3589
intro 16158
intro 16159
mp 2452 3589 16160
intro 16161
dne 16162
mp 2450 16157 16163
intro 16164
mp 2363 3589 3589
intro 16166
intro 16167
mp 2452 3589 16168
intro 16169
dne 16170
mp 2363 16165 16171
intro 16172
mp 2453 16173 3589
mp 14168 3589 16174
intro 16175
gen 16176
mp 2455 3589 16177
intro 16178
dne 16179
mp 14103 3589 16180
intro 16181
gen 16182
mp 2458 3589 16183
intro 16184
dne 16185
mp 13930 3589 16186
intro 16187
gen 16188
mp 2461 3589 16189
intro 16190
dne 16191
intro 16192
gen 16193
gen 16194
gen 16195
gen 16196
mp 2627 14056 16197
intro 16198
imp 13103 1628
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 1381 2433
imp 16208 89
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
all 16213
imp 16214 89
imp 3192 2805
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
= 414 9784
imp 12369 1245
imp 2467 16225
all 16226
all 16227
imp 16228 89
imp 16224 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
spec 16221 5 3589
spec 16232 1 3589
= 809 958
imp 16237 89
all 16238
imp 16239 89
= 59 1425
imp 16241 89
all 16242
imp 16243 89
= 1 958
imp 1398 16245
imp 16244 16246
all 16247
imp 16248 89
imp 16240 16249
imp 16250 89
* 958 1
= 16252 1425
imp 16253 89
all 16254
imp 16255 89
= 16252 17
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 16256 16261
imp 16262 89
imp 16263 89
imp 16251 16264
imp 16265 89
* 3446 1047
= 16267 1382
imp 16268 1853
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16266 16309
imp 16266 89
imp 16311 1898
imp 16312 89
imp 16310 16313
imp 16314 89
imp 12369 16315
imp 2467 16316
all 16317
all 16318
imp 16319 16228
= 809 1425
imp 16321 89
all 16322
imp 16323 89
= 59 1047
imp 16325 89
all 16326
imp 16327 89
= 1 1425
imp 1398 16329
imp 16328 16330
all 16331
imp 16332 89
imp 16324 16333
imp 16334 89
* 1425 1
= 16336 1047
imp 16337 89
all 16338
imp 16339 89
= 16336 17
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
imp 16340 16345
imp 16346 89
imp 16347 89
imp 16335 16348
imp 16349 89
* 3675 1047
= 16351 1382
imp 16352 8927
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
imp 16350 16393
imp 16350 89
imp 16395 8971
imp 16396 89
imp 16394 16397
imp 16398 89
imp 375 16399
imp 2638 16400
all 16401
all 16402
imp 16403 2804
all 16404
= 809 1047
imp 16406 89
all 16407
imp 16408 89
= 59 1158
imp 16410 89
all 16411
imp 16412 89
= 1 1047
imp 1398 16414
imp 16413 16415
all 16416
imp 16417 89
imp 16409 16418
imp 16419 89
* 1047 1
= 16421 1158
imp 16422 89
all 16423
imp 16424 89
= 16421 17
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
imp 16425 16430
imp 16431 89
imp 16432 89
imp 16420 16433
imp 16434 89
* 3902 1047
= 16436 1382
= 3446 1454
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 1451 16442
imp 16443 89
= 3446 1484
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
imp 1482 16449
imp 16450 89
imp 16451 1514
imp 16452 89
imp 16453 89
imp 16444 16454
imp 16455 89
imp 16456 89
imp 16437 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 16435 16498
imp 16435 89
= 773 1569
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 1567 16505
imp 16506 89
imp 16507 1577
imp 16508 89
imp 16500 16509
imp 16510 89
imp 16499 16511
imp 16512 89
imp 375 16513
imp 3196 16514
all 16515
all 16516
imp 16517 3363
all 16518
all 16519
= 809 1158
imp 16521 89
all 16522
imp 16523 89
= 59 1382
imp 16525 89
all 16526
imp 16527 89
= 1 1158
imp 1398 16529
imp 16528 16530
all 16531
imp 16532 89
imp 16524 16533
imp 16534 89
* 1158 1
= 16536 1382
imp 16537 89
all 16538
imp 16539 89
= 16536 17
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 16540 16545
imp 16546 89
imp 16547 89
imp 16535 16548
imp 16549 89
* 4379 1047
= 16551 1382
imp 16552 1520
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
all 16591
imp 16592 89
imp 16550 16593
imp 16550 89
imp 16595 1579
imp 16596 89
imp 16594 16597
imp 16598 89
imp 375 16599
imp 1387 16600
all 16601
all 16602
imp 16603 11180
all 16604
all 16605
all 16606
= 2079 1443
imp 16608 89
all 16609
imp 16610 89
imp 16611 2088
imp 16612 89
imp 16613 89
imp 2078 16614
imp 16615 89
imp 16616 2136
imp 16616 89
imp 16618 1579
imp 16619 89
imp 16617 16620
imp 16621 89
imp 375 16622
imp 2371 16623
all 16624
all 16625
imp 16626 11302
all 16627
all 16628
all 16629
all 16630
spec 2297 569 3589
spec 16631 562 16632
spec 16607 118 16633
spec 16520 17 16634
spec 16405 5 16635
spec 16320 1 16636
mp 2256 16637 3589
mp 2432 9254 16638
intro 16639
mp 16209 16236 16640
intro 16641
mp 16234 16235 16642
intro 16643
intro 16644
mp 2256 3589 3589
intro 16646
intro 16647
mp 2258 3589 16648
intro 16649
dne 16650
mp 2256 16645 16651
intro 16652
mp 2258 3589 9256
intro 16654
dne 16655
mp 1381 16653 16656
intro 16657
mp 2259 3589 3589
intro 16659
intro 16660
mp 2261 3589 16661
intro 16662
dne 16663
mp 2259 16658 16664
intro 16665
mp 2261 3589 9272
intro 16667
dne 16668
mp 1380 16666 16669
intro 16670
mp 2262 16671 3589
mp 16223 3589 16672
intro 16673
gen 16674
mp 2264 3589 16675
intro 16676
dne 16677
mp 2598 3589 16678
intro 16679
gen 16680
mp 2267 3589 16681
intro 16682
dne 16683
mp 16215 3589 16684
intro 16685
gen 16686
mp 2270 3589 16687
intro 16688
dne 16689
mp 16207 3589 16690
intro 16691
gen 16692
mp 2273 3589 16693
intro 16694
dne 16695
intro 16696
gen 16697
gen 16698
gen 16699
gen 16700
mp 2312 16199 16701
intro 16702
= 1800 118
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 1804 16708
imp 16709 89
imp 16710 89
imp 1799 16711
imp 16712 89
= 1816 1443
= 1442 12517
imp 16715 89
all 16716
imp 16717 89
+ 12522 1440
= 1815 16719
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
imp 16718 16724
imp 16725 89
imp 16726 1850
imp 16727 89
imp 16728 89
imp 16714 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
imp 16713 16770
imp 16713 89
imp 10783 1577
imp 16773 89
imp 16772 16774
imp 16775 89
imp 16771 16776
imp 16777 89
imp 16778 1245
imp 2205 8927
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
all 16818
imp 16819 89
imp 2203 16820
imp 2248 8971
imp 16822 89
imp 16821 16823
imp 16824 89
imp 16825 1245
all 16826
= 3446 1971
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 1969 16832
imp 16833 89
= 3446 1986
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
imp 1984 16839
imp 16840 89
imp 16841 1514
imp 16842 89
imp 16843 89
imp 16834 16844
imp 16845 89
imp 16846 89
imp 16268 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
imp 16266 16888
imp 11015 1577
imp 16890 89
imp 16311 16891
imp 16892 89
imp 16889 16893
imp 16894 89
imp 16895 1245
all 16896
all 16897
imp 16352 1999
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 16350 16939
imp 16395 2044
imp 16941 89
imp 16940 16942
imp 16943 89
imp 16944 1245
all 16945
all 16946
all 16947
= 1947 1158
imp 16949 89
all 16950
imp 16951 89
imp 16952 1956
imp 16953 89
imp 16954 89
imp 1946 16955
imp 16956 89
imp 16957 2040
imp 16957 89
imp 16959 2044
imp 16960 89
imp 16958 16961
imp 16962 89
imp 16963 1245
all 16964
all 16965
all 16966
all 16967
spec 2287 569 3589
spec 16968 562 16969
spec 16948 414 16970
spec 16898 133 16971
spec 16827 5 16972
spec 16779 1 16973
imp 674 16778
imp 2522 16975
imp 1576 16825
imp 2173 16977
all 16978
spec 16979 5 3589
spec 16976 1 16980
mp 2063 16981 3589
mp 375 16982 3589
mp 2142 16974 16983
intro 16984
intro 16985
gen 16986
gen 16987
intro 16988
gen 16989
gen 16990
gen 16991
gen 16992
gen 16993
gen 16994
mp 2298 16703 16995
intro 16996
mp 2045 3589 3589
intro 16998
intro 16999
mp 2047 3589 17000
intro 17001
dne 17002
mp 2042 17003 3589
mp 1245 3589 3589
intro 17005
intro 17006
mp 2043 17004 17007
intro 17008
dne 17009
mp 1245 3589 17010
intro 17011
mp 2041 3589 3589
intro 17013
intro 17014
mp 2047 3589 17015
intro 17016
dne 17017
mp 1961 17018 3589
= 1443 1226
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
= 1280 1226
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
= 1694 1226
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
= 1445 1226
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
= 1452 1226
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
all 17112
imp 17113 89
* 1280 773
+ 17115 1223
* 17116 17116
+ 17117 17115
= 1445 17118
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
spec 17112 1492 3589
+ 7992 1220
* 17136 17136
+ 17137 7992
+ 7991 17138
* 17139 17139
+ 17140 7991
= 1694 17141
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
spec 17132 1493 3589
+ 1047 414
+ 17156 1217
* 17157 17157
+ 17158 17156
+ 8108 17159
* 17160 17160
+ 17161 8108
+ 8107 17162
* 17163 17163
+ 17164 8107
= 1280 17165
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
spec 17152 1494 3589
+ 8226 248
* 17177 17177
+ 17178 8226
+ 8225 17179
* 17180 17180
+ 17181 8225
+ 8224 17182
* 17183 17183
+ 17184 8224
+ 8223 17185
* 17186 17186
+ 17187 8223
= 1443 17188
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
spec 17173 1495 3589
+ 8228 1
* 17197 17197
+ 17198 8228
+ 8345 17199
* 17200 17200
+ 17201 8345
+ 8344 17202
* 17203 17203
+ 17204 8344
+ 8343 17205
* 17206 17206
+ 17207 8343
+ 8342 17208
* 17209 17209
+ 17210 8342
= 1382 17211
imp 17212 89
all 17213
imp 17214 89
spec 17193 1496 3589
spec 17213 1497 3589
mp 1513 17217 3589
intro 17218
mp 17215 17216 17219
intro 17220
mp 17195 17196 17221
intro 17222
mp 17175 17176 17223
intro 17224
mp 17154 17155 17225
intro 17226
mp 17134 17135 17227
intro 17228
intro 17229
mp 1513 3589 3589
intro 17231
intro 17232
mp 1994 3589 17233
intro 17234
dne 17235
mp 1513 17230 17236
intro 17237
mp 1993 3589 3589
intro 17239
intro 17240
mp 1994 3589 17241
intro 17242
dne 17243
mp 1993 17238 17244
intro 17245
mp 1995 3589 3589
intro 17247
intro 17248
mp 1997 3589 17249
intro 17250
dne 17251
mp 1995 17246 17252
intro 17253
mp 1978 3589 3589
intro 17255
intro 17256
mp 1997 3589 17257
intro 17258
dne 17259
mp 1978 17254 17260
intro 17261
mp 1998 3589 3589
intro 17263
intro 17264
mp 2000 3589 17265
intro 17266
dne 17267
mp 1998 17262 17268
intro 17269
mp 1963 3589 3589
intro 17271
intro 17272
mp 2000 3589 17273
intro 17274
dne 17275
mp 1963 17270 17276
intro 17277
mp 2001 17278 3589
mp 17114 3589 17279
intro 17280
gen 17281
mp 2003 3589 17282
intro 17283
dne 17284
mp 17095 3589 17285
intro 17286
gen 17287
mp 2006 3589 17288
intro 17289
dne 17290
mp 17076 3589 17291
intro 17292
gen 17293
mp 2009 3589 17294
intro 17295
dne 17296
mp 17057 3589 17297
intro 17298
gen 17299
mp 2012 3589 17300
intro 17301
dne 17302
mp 17038 3589 17303
intro 17304
gen 17305
mp 2015 3589 17306
intro 17307
dne 17308
mp 5703 3589 17309
intro 17310
gen 17311
mp 2018 3589 17312
intro 17313
dne 17314
mp 5529 3589 17315
intro 17316
gen 17317
mp 2021 3589 17318
intro 17319
dne 17320
mp 5281 3589 17321
intro 17322
gen 17323
mp 2024 3589 17324
intro 17325
dne 17326
mp 5105 3589 17327
intro 17328
gen 17329
mp 2027 3589 17330
intro 17331
dne 17332
mp 4926 3589 17333
intro 17334
gen 17335
mp 2030 3589 17336
intro 17337
dne 17338
mp 4729 3589 17339
intro 17340
gen 17341
mp 2033 3589 17342
intro 17343
dne 17344
mp 4049 3589 17345
intro 17346
gen 17347
mp 2036 3589 17348
intro 17349
dne 17350
mp 3809 3589 17351
intro 17352
gen 17353
mp 2039 17019 17354
intro 17355
dne 17356
mp 1245 3589 17357
intro 17358
mp 2042 17012 17359
intro 17360
dne 17361
intro 17362
gen 17363
gen 17364
gen 17365
gen 17366
gen 17367
gen 17368
mp 2288 16997 17369
intro 17370
imp 16268 1520
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
imp 16266 17412
imp 16311 1579
imp 17414 89
imp 17413 17415
imp 17416 89
imp 375 17417
imp 2467 17418
all 17419
all 17420
imp 17421 89
imp 1381 17422
imp 17423 89
imp 17424 89
imp 4206 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
= 569 246
imp 16352 1520
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
all 17473
imp 17474 89
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
all 17482
imp 17483 89
imp 16350 17484
imp 16395 1579
imp 17486 89
imp 17485 17487
imp 17488 89
imp 375 17489
imp 2638 17490
all 17491
all 17492
imp 17493 89
imp 1381 17494
imp 17495 89
imp 17496 89
imp 17443 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 1817 1520
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 1814 17555
imp 1896 1579
imp 17557 89
imp 17556 17558
imp 17559 89
imp 375 17560
imp 1279 17561
all 17562
all 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
all 17568
imp 2063 16225
all 17570
all 17571
= 1815 1454
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
imp 1451 17577
imp 17578 89
= 1815 1484
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
imp 1482 17584
imp 17585 89
imp 17586 1514
imp 17587 89
imp 17588 89
imp 17579 17589
imp 17590 89
imp 17591 89
imp 2205 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 2203 17633
= 569 1569
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 1567 17639
imp 17640 89
imp 17641 1577
imp 17642 89
imp 2248 17643
imp 17644 89
imp 17634 17645
imp 17646 89
imp 375 17647
imp 2173 17648
all 17649
all 17650
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
imp 17572 17657
all 17422
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 1627 17663
all 17664
= 2079 1047
imp 17666 89
all 17667
imp 17668 89
imp 17669 2088
imp 17670 89
imp 17671 89
imp 2078 17672
imp 17673 89
imp 17674 2136
imp 17674 89
imp 17676 1579
imp 17677 89
imp 17675 17678
imp 17679 89
imp 375 17680
imp 2638 17681
all 17682
all 17683
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
all 17688
imp 17689 89
imp 2432 17690
all 17691
all 17692
spec 2156 133 3589
spec 17693 118 17694
spec 17665 5 17695
spec 17658 1 17696
mp 2160 17697 3589
imp 16437 1520
imp 17699 89
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
imp 16435 17739
imp 16500 1579
imp 17741 89
imp 17740 17742
imp 17743 89
imp 375 17744
imp 3196 17745
all 17746
all 17747
imp 17748 89
imp 1381 17749
imp 17750 89
imp 17751 89
imp 14169 17752
imp 17753 89
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
= 773 246
imp 16603 89
imp 1381 17771
imp 17772 89
imp 17773 89
imp 17770 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
imp 9795 17749
imp 17792 89
imp 17793 89
imp 14169 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
spec 17789 248 3589
= 569 9805
= 230 248
imp 16352 16457
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 16350 17852
imp 16395 16509
imp 17854 89
imp 17853 17855
imp 17856 89
imp 375 17857
imp 2638 17858
all 17859
all 17860
imp 17861 89
imp 17811 17862
imp 17863 89
imp 17864 89
imp 17810 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
spec 17806 118 3589
= 562 9794
imp 16268 8927
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
imp 17910 89
all 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
imp 16266 17919
imp 16311 8971
imp 17921 89
imp 17920 17922
imp 17923 89
imp 375 17924
imp 2467 17925
all 17926
all 17927
imp 17928 89
imp 249 17929
imp 17930 89
imp 17931 89
imp 17878 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
spec 17874 17 3589
= 414 230
= 234 9784
imp 2205 1853
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 2203 17984
imp 2248 1898
imp 17986 89
imp 17985 17987
imp 17988 89
imp 12369 17989
imp 2173 17990
all 17991
all 17992
imp 17993 89
imp 17943 17994
imp 17995 89
imp 17996 89
imp 17942 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
spec 17938 5 3589
= 248 248
imp 18004 17565
imp 18005 89
imp 18006 89
imp 13121 18007
imp 18008 89
spec 18000 1 3589
mp 13121 3589 3589
refl 248
law 18012
mp 18004 3589 18013
mp 17564 18014 3589
intro 18015
mp 18006 18011 18016
intro 18017
mp 18009 18010 18018
intro 18019
mp 18002 18003 18020
intro 18021
mp 17940 17941 18022
intro 18023
mp 17876 17877 18024
intro 18025
mp 17808 17809 18026
intro 18027
mp 17791 3589 18028
intro 18029
gen 18030
mp 17566 3589 18031
intro 18032
dne 18033
mp 17769 3589 18034
intro 18035
gen 18036
mp 17569 17698 18037
intro 18038
dne 18039
intro 18040
mp 2160 3589 3589
intro 18042
intro 18043
mp 2162 3589 18044
intro 18045
dne 18046
mp 2160 18041 18047
intro 18048
mp 2162 3589 13057
intro 18050
dne 18051
mp 1157 18049 18052
intro 18053
mp 2163 18054 3589
mp 17514 3589 18055
intro 18056
gen 18057
mp 2165 3589 18058
intro 18059
dne 18060
mp 17442 3589 18061
intro 18062
gen 18063
mp 2168 3589 18064
intro 18065
dne 18066
intro 18067
gen 18068
gen 18069
gen 18070
mp 2281 17371 18071
intro 18072
all 2052
= 1452 1702
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
imp 1700 18079
imp 18080 89
= 1452 1717
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
imp 1715 18086
imp 18087 89
imp 18088 1514
imp 18089 89
imp 18090 89
imp 18081 18091
imp 18092 89
imp 18093 89
imp 2095 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
all 18133
imp 18134 89
imp 2093 18135
= 562 693
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 691 18141
imp 18142 89
imp 18143 1577
imp 18144 89
imp 2138 18145
imp 18146 89
imp 18136 18147
imp 18148 89
imp 18149 89
all 18150
imp 18151 89
imp 429 18152
all 18153
= 1421 1825
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
imp 1823 18159
imp 18160 89
= 1421 1840
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 1838 18166
imp 18167 89
imp 18168 1514
imp 18169 89
imp 18170 89
imp 18161 18171
imp 18172 89
imp 18173 89
imp 2205 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 2203 18215
= 740 571
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
imp 568 18221
imp 18222 89
imp 18223 1577
imp 18224 89
imp 2248 18225
imp 18226 89
imp 18216 18227
imp 18228 89
imp 375 18229
imp 561 18230
all 18231
all 18232
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18154 18239
all 18240
imp 1817 1730
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
all 18280
imp 18281 89
imp 1814 18282
imp 1896 1775
imp 18284 89
imp 18283 18285
imp 18286 89
imp 18287 89
all 18288
imp 18289 89
imp 429 18290
all 18291
imp 375 16315
imp 561 18293
all 18294
all 18295
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
imp 18292 18302
all 18303
all 18304
= 1677 958
imp 18306 89
all 18307
imp 18308 89
imp 18309 1686
imp 18310 89
imp 18311 89
imp 1676 18312
imp 18313 89
imp 18314 1771
imp 18314 89
imp 18316 1775
imp 18317 89
imp 18315 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
imp 429 18323
all 18324
= 1800 1047
imp 18326 89
all 18327
imp 18328 89
imp 18329 1809
imp 18330 89
imp 18331 89
imp 1799 18332
imp 18333 89
imp 18334 1894
imp 18334 89
imp 18336 1898
imp 18337 89
imp 18335 18338
imp 18339 89
imp 375 18340
imp 561 18341
all 18342
all 18343
imp 18344 89
all 18345
imp 18346 89
imp 18347 89
all 18348
imp 18349 89
imp 18325 18350
all 18351
all 18352
all 18353
spec 1917 118 3589
spec 18354 17 18355
spec 18305 5 18356
spec 18241 1 18357
spec 1913 333 18358
imp 1576 1245
imp 2063 18360
all 18361
all 18362
= 7 896
imp 18364 89
all 18365
imp 18366 89
imp 18367 1782
imp 18363 18368
= 569 693
imp 18370 89
all 18371
imp 18372 89
imp 18373 89
imp 691 18374
imp 18375 89
imp 18376 1245
imp 1279 18377
all 18378
all 18379
= 7 1919
imp 18381 89
all 18382
imp 18383 89
= 1452 1971
imp 18385 89
all 18386
imp 18387 89
imp 18388 89
imp 1969 18389
imp 18390 89
= 1452 1986
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
imp 1984 18396
imp 18397 89
imp 18398 1514
imp 18399 89
imp 18400 89
imp 18391 18401
imp 18402 89
imp 18403 89
imp 2095 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 2093 18445
= 562 368
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
imp 357 18451
imp 18452 89
imp 18453 1577
imp 18454 89
imp 2138 18455
imp 18456 89
imp 18446 18457
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
imp 18384 18462
imp 18380 18463
all 18464
imp 2173 1924
all 18466
all 18467
imp 1817 1999
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
all 18507
imp 18508 89
imp 1814 18509
imp 1896 2044
imp 18511 89
imp 18510 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 2849 18517
imp 18468 18518
all 18519
all 18520
imp 2467 1924
all 18522
all 18523
= 7 1275
imp 18525 89
all 18526
imp 18527 89
= 1947 958
imp 18529 89
all 18530
imp 18531 89
imp 18532 1956
imp 18533 89
imp 18534 89
imp 1946 18535
imp 18536 89
imp 18537 2040
imp 18537 89
imp 18539 2044
imp 18540 89
imp 18538 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
imp 18528 18546
imp 18524 18547
all 18548
all 18549
all 18550
spec 2057 133 3589
spec 18551 118 18552
spec 18521 17 18553
spec 18465 5 18554
spec 18369 1 18555
mp 1927 18556 3589
mp 1931 18557 3589
intro 18558
gen 18559
mp 18074 18359 18560
intro 18561
gen 18562
gen 18563
gen 18564
gen 18565
mp 2157 18073 18566
intro 18567
= 809 133
imp 18569 89
all 18570
imp 18571 89
imp 1398 10844
imp 418 18573
all 18574
imp 18575 89
imp 18572 18576
imp 18577 89
* 133 1
= 18579 414
imp 18580 89
all 18581
imp 18582 89
= 18579 5
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
imp 18583 18588
imp 18589 89
imp 18590 89
imp 18578 18591
imp 18592 89
imp 18593 89
imp 797 89
all 18595
imp 18596 89
imp 18453 89
all 18598
imp 18599 89
all 18600
spec 385 17 3589
spec 18601 5 18602
spec 18597 1 18603
= 1677 118
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
imp 1681 18609
imp 18610 89
imp 18611 89
imp 1676 18612
imp 18613 89
= 1692 1443
= 1442 3004
imp 18616 89
all 18617
imp 18618 89
+ 3009 1440
= 1445 18620
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
imp 18619 18625
imp 18626 89
imp 18627 1727
imp 18628 89
imp 18629 89
imp 18615 18630
imp 18631 89
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
all 18645
imp 18646 89
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18614 18671
imp 18614 89
imp 674 1577
imp 18674 89
imp 18673 18675
imp 18676 89
imp 18672 18677
imp 18678 89
imp 18679 89
all 18680
imp 18681 89
= 715 1919
imp 18683 89
all 18684
imp 18685 89
imp 674 1245
imp 18686 18687
spec 18362 5 3589
spec 18688 1 18689
mp 900 18690 3589
mp 375 18691 3589
= 2079 133
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
imp 2083 18697
imp 18698 89
imp 18699 89
imp 2078 18700
imp 18701 89
= 2094 1280
= 1442 10384
imp 18704 89
all 18705
imp 18706 89
+ 10389 1440
= 1452 18708
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
imp 18707 18713
imp 18714 89
imp 18715 1517
imp 18716 89
imp 18717 89
imp 18703 18718
imp 18719 89
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
all 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
all 18757
imp 18758 89
imp 18702 18759
imp 18702 89
imp 14964 1577
imp 18762 89
imp 18761 18763
imp 18764 89
imp 18760 18765
imp 18766 89
imp 18767 89
all 18768
imp 18769 89
= 1800 414
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
imp 1804 18775
imp 18776 89
imp 18777 89
imp 1799 18778
imp 18779 89
= 1816 1694
= 1442 10444
imp 18782 89
all 18783
imp 18784 89
+ 10449 1440
= 1815 18786
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 18785 18791
imp 18792 89
imp 18793 1850
imp 18794 89
imp 18795 89
imp 18781 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 18807 89
all 18808
imp 18809 89
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
all 18817
imp 18818 89
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
all 18835
imp 18836 89
imp 18780 18837
imp 18780 89
* 613 562
s 18840
= 7 18841
imp 18842 89
all 18843
imp 18844 89
* 1 18841
+ 18846 5
= 569 18847
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
imp 18845 18852
imp 18853 89
imp 18854 1577
imp 18855 89
imp 18839 18856
imp 18857 89
imp 18838 18858
imp 18859 89
imp 18860 89
all 18861
imp 18862 89
= 2189 562
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
imp 2193 18868
imp 18869 89
imp 18870 89
imp 2188 18871
imp 18872 89
= 2204 1445
= 1442 10504
imp 18875 89
all 18876
imp 18877 89
+ 10509 1440
= 1421 18879
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
imp 18878 18884
imp 18885 89
imp 18886 8924
imp 18887 89
imp 18888 89
imp 18874 18889
imp 18890 89
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
all 18913
imp 18914 89
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18873 18930
imp 18873 89
= 7 2936
imp 18933 89
all 18934
imp 18935 89
+ 2941 5
= 740 18937
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
imp 18936 18942
imp 18943 89
imp 18944 1577
imp 18945 89
imp 18932 18946
imp 18947 89
imp 18931 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
= 16252 569
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
imp 16256 18958
imp 18959 89
imp 18960 89
imp 16251 18961
imp 18962 89
= 16267 1452
* 3895 1421
s 18965
= 1442 18966
imp 18967 89
all 18968
imp 18969 89
* 1 18966
+ 18971 1440
= 3446 18972
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
imp 18970 18977
imp 18978 89
* 1476 1421
s 18980
= 1475 18981
imp 18982 89
all 18983
imp 18984 89
* 1 18981
+ 18986 1473
= 3446 18987
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
imp 18985 18992
imp 18993 89
imp 18994 1514
imp 18995 89
imp 18996 89
imp 18979 18997
imp 18998 89
imp 18999 89
imp 18964 19000
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
all 19021
imp 19022 89
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 18963 19041
imp 18963 89
* 1919 740
s 19044
= 7 19045
imp 19046 89
all 19047
imp 19048 89
* 1 19045
+ 19050 5
= 773 19051
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
imp 19049 19056
imp 19057 89
imp 19058 1577
imp 19059 89
imp 19043 19060
imp 19061 89
imp 19042 19062
imp 19063 89
imp 19064 89
all 19065
imp 19066 89
= 16336 740
imp 19068 89
all 19069
imp 19070 89
imp 19071 89
imp 16340 19072
imp 19073 89
imp 19074 89
imp 16335 19075
imp 19076 89
= 16351 1815
* 1422 3446
s 19079
= 1442 19080
imp 19081 89
all 19082
imp 19083 89
* 1 19080
+ 19085 1440
= 3675 19086
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
imp 19084 19091
imp 19092 89
* 1476 3446
s 19094
= 1475 19095
imp 19096 89
all 19097
imp 19098 89
* 1 19095
+ 19100 1473
= 3675 19101
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
imp 19099 19106
imp 19107 89
imp 19108 1514
imp 19109 89
imp 19110 89
imp 19093 19111
imp 19112 89
imp 19113 89
imp 19078 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
all 19132
imp 19133 89
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 19077 19155
imp 19077 89
= 7 10635
imp 19158 89
all 19159
imp 19160 89
+ 10640 5
= 958 19162
imp 19163 89
all 19164
imp 19165 89
imp 19166 89
imp 19161 19167
imp 19168 89
imp 19169 1577
imp 19170 89
imp 19157 19171
imp 19172 89
imp 19156 19173
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
= 16421 773
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 16425 19183
imp 19184 89
imp 19185 89
imp 16420 19186
imp 19187 89
= 16436 1421
* 4769 3675
s 19190
= 1442 19191
imp 19192 89
all 19193
imp 19194 89
* 1 19191
+ 19196 1440
= 3902 19197
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
imp 19195 19202
imp 19203 89
* 1476 3675
s 19205
= 1475 19206
imp 19207 89
all 19208
imp 19209 89
* 1 19206
+ 19211 1473
= 3902 19212
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
imp 19210 19217
imp 19218 89
imp 19219 1514
imp 19220 89
imp 19221 89
imp 19204 19222
imp 19223 89
imp 19224 89
imp 19189 19225
imp 19226 89
imp 19227 89
all 19228
imp 19229 89
imp 19230 89
all 19231
imp 19232 89
imp 19233 89
all 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
all 19246
imp 19247 89
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
all 19261
imp 19262 89
imp 19263 89
all 19264
imp 19265 89
imp 19188 19266
imp 19188 89
imp 10894 1577
imp 19269 89
imp 19268 19270
imp 19271 89
imp 19267 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
= 1475 10635
imp 19278 89
all 19279
imp 19280 89
+ 10640 1473
= 958 19282
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
imp 19281 19287
imp 19288 89
= 7938 1512
imp 19290 89
imp 19108 19291
imp 19292 89
imp 19293 89
imp 19093 19294
imp 19295 89
imp 19296 89
imp 19078 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
imp 19305 89
all 19306
imp 19307 89
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 19077 19338
imp 10352 89
all 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
imp 19289 19358
imp 19359 89
imp 19157 19360
imp 19361 89
imp 19339 19362
imp 19363 89
spec 19275 1226 3589
mp 19077 3589 3589
intro 19366
dne 19367
intro 19368
mp 19339 3589 19369
mp 19289 3589 3589
+ 569 8702
* 19372 19372
+ 19373 569
+ 740 19374
* 19375 19375
+ 19376 740
+ 773 19377
* 19378 19378
+ 19379 773
+ 958 19380
* 19381 19381
+ 19382 958
+ 958 1223
* 19384 19384
+ 19385 958
= 19383 19386
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
all 19400
imp 19401 89
spec 19355 414 3589
+ 562 9794
* 19404 19404
+ 19405 562
+ 569 19406
* 19407 19407
+ 19408 569
+ 740 19409
* 19410 19410
+ 19411 740
+ 773 19412
* 19413 19413
+ 19414 773
+ 740 1220
* 19416 19416
+ 19417 740
+ 773 19418
* 19419 19419
+ 19420 773
= 19415 19421
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
all 19432
imp 19433 89
spec 19400 133 3589
+ 562 1217
* 19436 19436
+ 19437 562
+ 569 19438
* 19439 19439
+ 19440 569
+ 740 19441
* 19442 19442
+ 19443 740
= 2878 19444
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
spec 19432 118 3589
+ 133 248
* 19456 19456
+ 19457 133
+ 414 19458
* 19459 19459
+ 19460 414
+ 562 19461
* 19462 19462
+ 19463 562
+ 569 19464
* 19465 19465
+ 19466 569
= 8472 19467
imp 19468 89
all 19469
imp 19470 89
imp 19471 89
all 19472
imp 19473 89
spec 19452 17 3589
+ 118 9784
* 19476 19476
+ 19477 118
+ 133 19478
* 19479 19479
+ 19480 133
+ 414 19481
* 19482 19482
+ 19483 414
+ 562 19484
* 19485 19485
+ 19486 562
= 1473 19487
imp 19488 89
all 19489
imp 19490 89
spec 19472 5 3589
= 1226 1226
spec 19489 1 3589
refl 1226
law 19495
mp 19493 19494 19496
intro 19497
mp 19491 19492 19498
intro 19499
mp 19474 19475 19500
intro 19501
mp 19454 19455 19502
intro 19503
mp 19434 19435 19504
intro 19505
mp 19402 19403 19506
intro 19507
mp 19357 19371 19508
intro 19509
intro 19510
mp 19361 19370 19511
intro 19512
mp 19364 19365 19513
intro 19514
intro 19515
subst 10894 562 1226 3589 3589
mp 19289 19516 19517
mp 19277 3589 19518
intro 19519
gen 19520
mp 1229 3589 19521
intro 19522
dne 19523
mp 19178 3589 19524
intro 19525
gen 19526
mp 1232 3589 19527
intro 19528
dne 19529
mp 19067 3589 19530
intro 19531
gen 19532
mp 1235 3589 19533
intro 19534
dne 19535
mp 18953 3589 19536
intro 19537
gen 19538
mp 1238 3589 19539
intro 19540
dne 19541
mp 18863 3589 19542
intro 19543
gen 19544
mp 1241 3589 19545
intro 19546
dne 19547
mp 18770 3589 19548
intro 19549
gen 19550
mp 1244 18692 19551
intro 19552
dne 19553
mp 18682 3589 19554
intro 19555
gen 19556
mp 382 18604 19557
intro 19558
dne 19559
mp 2051 3589 19560
intro 19561
imp 674 89
all 19563
imp 1576 89
all 19565
imp 19566 89
= 569 368
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
imp 357 19572
imp 19573 89
imp 19574 89
all 19575
imp 19576 89
all 19577
spec 385 118 3589
spec 19578 17 19579
spec 19567 5 19580
= 612 2059
imp 19582 89
all 19583
imp 19584 89
imp 14964 1245
imp 19585 19586
imp 578 1245
imp 1279 19588
all 19589
spec 19590 17 3589
spec 19587 1 19591
mp 18686 19592 3589
mp 674 19593 3589
= 16536 958
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
imp 16540 19599
imp 19600 89
imp 19601 89
imp 16535 19602
imp 19603 89
= 16551 3446
* 4087 3902
s 19606
= 1442 19607
imp 19608 89
all 19609
imp 19610 89
* 1 19607
+ 19612 1440
= 4379 19613
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
imp 19611 19618
imp 19619 89
* 1476 3902
s 19621
= 1475 19622
imp 19623 89
all 19624
imp 19625 89
* 1 19622
+ 19627 1473
= 4379 19628
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
imp 19626 19633
imp 19634 89
imp 19635 1514
imp 19636 89
imp 19637 89
imp 19620 19638
imp 19639 89
imp 19640 89
imp 19605 19641
imp 19642 89
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
all 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
imp 19604 19682
imp 19604 89
imp 10923 1577
imp 19685 89
imp 19684 19686
imp 19687 89
imp 19683 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
= 1475 10869
imp 19694 89
all 19695
imp 19696 89
+ 10874 1473
= 1425 19698
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
imp 19697 19703
imp 19704 89
* 1275 1425
s 19706
= 7 19707
imp 19708 89
all 19709
imp 19710 89
* 1 19707
+ 19712 5
= 1047 19713
imp 19714 89
all 19715
imp 19716 89
imp 19717 89
imp 19711 19718
imp 19719 89
imp 19720 89
all 19721
imp 14994 89
all 19723
imp 19724 89
= 1382 368
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 357 19730
imp 19731 89
imp 19732 89
all 19733
imp 19734 89
all 19735
spec 385 958 3589
spec 19736 773 19737
spec 19725 569 19738
= 809 1382
imp 19740 89
all 19741
imp 19742 89
= 59 1443
imp 19744 89
all 19745
imp 19746 89
= 1 1382
imp 1398 19748
imp 19747 19749
all 19750
imp 19751 89
imp 19743 19752
imp 19753 89
* 1382 1
= 19755 1443
imp 19756 89
all 19757
imp 19758 89
= 19755 1425
imp 19760 89
all 19761
imp 19762 89
imp 19763 89
imp 19759 19764
imp 19765 89
imp 19766 89
imp 19754 19767
imp 19768 89
* 4776 1047
= 19770 3675
* 4237 4379
s 19772
= 1442 19773
imp 19774 89
all 19775
imp 19776 89
* 1 19773
+ 19778 1440
= 4776 19779
imp 19780 89
all 19781
imp 19782 89
imp 19783 89
imp 19777 19784
imp 19785 89
* 1476 4379
s 19787
= 1475 19788
imp 19789 89
all 19790
imp 19791 89
* 1 19788
+ 19793 1473
= 4776 19794
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
imp 19792 19799
imp 19800 89
imp 19801 1514
imp 19802 89
imp 19803 89
imp 19786 19804
imp 19805 89
imp 19806 89
imp 19771 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
all 19843
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 19769 19848
imp 19769 89
* 2463 1047
s 19851
= 7 19852
imp 19853 89
all 19854
imp 19855 89
* 1 19852
+ 19857 5
= 1158 19858
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
imp 19856 19863
imp 19864 89
imp 19865 1577
imp 19866 89
imp 19850 19867
imp 19868 89
imp 19849 19869
imp 19870 89
imp 19871 89
all 19872
imp 19873 89
= 5238 1383
imp 19875 89
all 19876
imp 19877 89
= 5486 1444
imp 19879 89
all 19880
imp 19881 89
* 1392 1047
s 19883
= 7 19884
imp 19885 89
all 19886
imp 19887 89
* 1 19884
+ 19889 5
= 1158 19890
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
imp 19888 19895
imp 19896 89
imp 19897 1245
imp 19882 19898
imp 15017 1245
imp 2527 19900
all 19901
spec 19902 740 3589
spec 19899 1 19903
mp 19878 19904 3589
mp 19720 19905 3589
= 809 1443
imp 19907 89
all 19908
imp 19909 89
= 59 1280
imp 19911 89
all 19912
imp 19913 89
= 1 1443
imp 1398 19915
imp 19914 19916
all 19917
imp 19918 89
imp 19910 19919
imp 19920 89
* 1443 1
= 19922 1280
imp 19923 89
all 19924
imp 19925 89
= 19922 1047
imp 19927 89
all 19928
imp 19929 89
imp 19930 89
imp 19926 19931
imp 19932 89
imp 19933 89
imp 19921 19934
imp 19935 89
* 4972 1047
= 19937 3902
* 4380 4776
s 19939
= 1442 19940
imp 19941 89
all 19942
imp 19943 89
* 1 19940
+ 19945 1440
= 4972 19946
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
imp 19944 19951
imp 19952 89
* 1476 4776
s 19954
= 1475 19955
imp 19956 89
all 19957
imp 19958 89
* 1 19955
+ 19960 1473
= 4972 19961
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
imp 19959 19966
imp 19967 89
imp 19968 1514
imp 19969 89
imp 19970 89
imp 19953 19971
imp 19972 89
imp 19973 89
imp 19938 19974
imp 19975 89
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
all 19980
imp 19981 89
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
imp 19997 89
all 19998
imp 19999 89
imp 20000 89
all 20001
imp 20002 89
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 19936 20015
imp 19936 89
* 2634 1158
s 20018
= 7 20019
imp 20020 89
all 20021
imp 20022 89
* 1 20019
+ 20024 5
= 1382 20025
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
imp 20023 20030
imp 20031 89
imp 20032 1577
imp 20033 89
imp 20017 20034
imp 20035 89
imp 20016 20036
imp 20037 89
imp 20038 89
all 20039
imp 20040 89
= 809 1280
imp 20042 89
all 20043
imp 20044 89
= 59 1694
imp 20046 89
all 20047
imp 20048 89
= 1 1280
imp 1398 20050
imp 20049 20051
all 20052
imp 20053 89
imp 20045 20054
imp 20055 89
* 1280 1
= 20057 1694
imp 20058 89
all 20059
imp 20060 89
= 20057 1158
imp 20062 89
all 20063
imp 20064 89
imp 20065 89
imp 20061 20066
imp 20067 89
imp 20068 89
imp 20056 20069
imp 20070 89
* 5130 1047
= 20072 4379
* 5548 4972
s 20074
= 1442 20075
imp 20076 89
all 20077
imp 20078 89
* 1 20075
+ 20080 1440
= 5130 20081
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
imp 20079 20086
imp 20087 89
* 1476 4972
s 20089
= 1475 20090
imp 20091 89
all 20092
imp 20093 89
* 1 20090
+ 20095 1473
= 5130 20096
imp 20097 89
all 20098
imp 20099 89
imp 20100 89
imp 20094 20101
imp 20102 89
imp 20103 1514
imp 20104 89
imp 20105 89
imp 20088 20106
imp 20107 89
imp 20108 89
imp 20073 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
imp 20126 89
all 20127
imp 20128 89
imp 20129 89
all 20130
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
all 20136
imp 20137 89
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20071 20150
imp 20071 89
* 1476 1382
s 20153
= 7 20154
imp 20155 89
all 20156
imp 20157 89
* 1 20154
+ 20159 5
= 1443 20160
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
imp 20158 20165
imp 20166 89
imp 20167 1577
imp 20168 89
imp 20152 20169
imp 20170 89
imp 20151 20171
imp 20172 89
imp 20173 89
all 20174
imp 20175 89
= 809 1694
imp 20177 89
all 20178
imp 20179 89
= 59 1445
imp 20181 89
all 20182
imp 20183 89
= 1 1694
imp 1398 20185
imp 20184 20186
all 20187
imp 20188 89
imp 20180 20189
imp 20190 89
* 1694 1
= 20192 1445
imp 20193 89
all 20194
imp 20195 89
= 20192 1382
imp 20197 89
all 20198
imp 20199 89
imp 20200 89
imp 20196 20201
imp 20202 89
imp 20203 89
imp 20191 20204
imp 20205 89
* 5378 1047
= 20207 4776
* 5808 5130
s 20209
= 1442 20210
imp 20211 89
all 20212
imp 20213 89
* 1 20210
+ 20215 1440
= 5378 20216
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 20214 20221
imp 20222 89
* 1476 5130
s 20224
= 1475 20225
imp 20226 89
all 20227
imp 20228 89
* 1 20225
+ 20230 1473
= 5378 20231
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
imp 20229 20236
imp 20237 89
imp 20238 1514
imp 20239 89
imp 20240 89
imp 20223 20241
imp 20242 89
imp 20243 89
imp 20208 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
all 20268
imp 20269 89
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
all 20283
imp 20284 89
imp 20206 20285
imp 20206 89
* 1383 1443
s 20288
= 7 20289
imp 20290 89
all 20291
imp 20292 89
* 1 20289
+ 20294 5
= 1280 20295
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
imp 20293 20300
imp 20301 89
imp 20302 1577
imp 20303 89
imp 20287 20304
imp 20305 89
imp 20286 20306
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
= 809 1445
imp 20312 89
all 20313
imp 20314 89
= 59 1452
imp 20316 89
all 20317
imp 20318 89
= 1 1445
imp 1398 20320
imp 20319 20321
all 20322
imp 20323 89
imp 20315 20324
imp 20325 89
* 1445 1
= 20327 1452
imp 20328 89
all 20329
imp 20330 89
= 20327 1443
imp 20332 89
all 20333
imp 20334 89
imp 20335 89
imp 20331 20336
imp 20337 89
imp 20338 89
imp 20326 20339
imp 20340 89
* 5555 1047
= 20342 4972
* 5907 5378
s 20344
= 1442 20345
imp 20346 89
all 20347
imp 20348 89
* 1 20345
+ 20350 1440
= 5555 20351
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
imp 20349 20356
imp 20357 89
* 1476 5378
s 20359
= 1475 20360
imp 20361 89
all 20362
imp 20363 89
* 1 20360
+ 20365 1473
= 5555 20366
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
imp 20364 20371
imp 20372 89
imp 20373 1514
imp 20374 89
imp 20375 89
imp 20358 20376
imp 20377 89
imp 20378 89
imp 20343 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
all 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
all 20418
imp 20419 89
imp 20341 20420
imp 20341 89
= 7 1965
imp 20423 89
all 20424
imp 20425 89
+ 1970 5
= 1694 20427
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 20426 20432
imp 20433 89
imp 20434 1577
imp 20435 89
imp 20422 20436
imp 20437 89
imp 20421 20438
imp 20439 89
imp 20440 89
all 20441
imp 20442 89
= 809 1452
imp 20444 89
all 20445
imp 20446 89
= 59 1815
imp 20448 89
all 20449
imp 20450 89
= 1 1452
imp 1398 20452
imp 20451 20453
all 20454
imp 20455 89
imp 20447 20456
imp 20457 89
* 1452 1
= 20459 1815
imp 20460 89
all 20461
imp 20462 89
= 20459 1280
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
imp 20463 20468
imp 20469 89
imp 20470 89
imp 20458 20471
imp 20472 89
* 5815 1047
= 20474 5130
* 6007 5555
s 20476
= 1442 20477
imp 20478 89
all 20479
imp 20480 89
* 1 20477
+ 20482 1440
= 5815 20483
imp 20484 89
all 20485
imp 20486 89
imp 20487 89
imp 20481 20488
imp 20489 89
* 1476 5555
s 20491
= 1475 20492
imp 20493 89
all 20494
imp 20495 89
* 1 20492
+ 20497 1473
= 5815 20498
imp 20499 89
all 20500
imp 20501 89
imp 20502 89
imp 20496 20503
imp 20504 89
imp 20505 1514
imp 20506 89
imp 20507 89
imp 20490 20508
imp 20509 89
imp 20510 89
imp 20475 20511
imp 20512 89
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
all 20523
imp 20524 89
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
imp 20543 89
all 20544
imp 20545 89
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
all 20550
imp 20551 89
imp 20473 20552
imp 20473 89
= 7 3004
imp 20555 89
all 20556
imp 20557 89
+ 3009 5
= 1445 20559
imp 20560 89
all 20561
imp 20562 89
imp 20563 89
imp 20558 20564
imp 20565 89
imp 20566 1577
imp 20567 89
imp 20554 20568
imp 20569 89
imp 20553 20570
imp 20571 89
imp 20572 89
all 20573
imp 20574 89
= 809 1815
imp 20576 89
all 20577
imp 20578 89
= 59 1421
imp 20580 89
all 20581
imp 20582 89
= 1 1815
imp 1398 20584
imp 20583 20585
all 20586
imp 20587 89
imp 20579 20588
imp 20589 89
* 1815 1
= 20591 1421
imp 20592 89
all 20593
imp 20594 89
= 20591 1694
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 20595 20600
imp 20601 89
imp 20602 89
imp 20590 20603
imp 20604 89
* 5914 1047
= 20606 5378
* 6107 5815
s 20608
= 1442 20609
imp 20610 89
all 20611
imp 20612 89
* 1 20609
+ 20614 1440
= 5914 20615
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
imp 20613 20620
imp 20621 89
* 1476 5815
s 20623
= 1475 20624
imp 20625 89
all 20626
imp 20627 89
* 1 20624
+ 20629 1473
= 5914 20630
imp 20631 89
all 20632
imp 20633 89
imp 20634 89
imp 20628 20635
imp 20636 89
imp 20637 1514
imp 20638 89
imp 20639 89
imp 20622 20640
imp 20641 89
imp 20642 89
imp 20607 20643
imp 20644 89
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
imp 20654 89
all 20655
imp 20656 89
imp 20657 89
all 20658
imp 20659 89
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
all 20667
imp 20668 89
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20605 20684
imp 20605 89
= 7 10384
imp 20687 89
all 20688
imp 20689 89
+ 10389 5
= 1452 20691
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
imp 20690 20696
imp 20697 89
imp 20698 1577
imp 20699 89
imp 20686 20700
imp 20701 89
imp 20685 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
= 1475 1696
imp 20708 89
all 20709
imp 20710 89
+ 1701 1473
= 1445 20712
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
imp 20711 20717
imp 20718 89
* 4379 1694
* 3902 1445
+ 3675 1443
+ 3446 1280
+ 1421 1158
+ 1815 1382
+ 20724 20725
* 20726 20726
+ 20727 20724
+ 20723 20728
* 20729 20729
+ 20730 20723
+ 20722 20731
* 20732 20732
+ 20733 20722
+ 20721 20734
* 20735 20735
+ 20736 20721
+ 20720 20737
* 20738 20738
+ 20739 20720
= 20740 1512
imp 20741 89
imp 20505 20742
imp 20743 89
imp 20744 89
imp 20490 20745
imp 20746 89
imp 20747 89
imp 20475 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
all 20757
imp 20758 89
imp 20759 89
all 20760
imp 20761 89
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 20771 89
all 20772
imp 20773 89
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20473 20789
* 1158 414
* 1047 562
+ 1425 118
+ 958 133
+ 740 17
+ 8112 20795
* 20796 20796
+ 20797 8112
+ 20794 20798
* 20799 20799
+ 20800 20794
+ 20793 20801
* 20802 20802
+ 20803 20793
+ 20792 20804
* 20805 20805
+ 20806 20792
+ 20791 20807
* 20808 20808
+ 20809 20791
s 20810
+ 20811 1
= 20812 3004
imp 20813 89
all 20814
imp 20815 89
+ 3009 20810
= 1445 20817
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
imp 20816 20822
imp 20823 89
* 1445 958
* 1694 1425
+ 1280 740
+ 1443 773
+ 1382 562
+ 1158 569
+ 20829 20830
* 20831 20831
+ 20832 20829
+ 20828 20833
* 20834 20834
+ 20835 20828
+ 20827 20836
* 20837 20837
+ 20838 20827
+ 20826 20839
* 20840 20840
+ 20841 20826
+ 20825 20842
* 20843 20843
+ 20844 20825
= 20845 1226
imp 20846 89
all 20847
imp 20848 89
imp 20849 89
all 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 20824 20865
imp 20866 89
imp 20554 20867
imp 20868 89
imp 20790 20869
imp 20870 89
* 1047 133
* 1425 414
+ 773 118
+ 8346 8669
* 20875 20875
+ 20876 8346
+ 20874 20877
* 20878 20878
+ 20879 20874
+ 10171 20880
* 20881 20881
+ 20882 10171
+ 20873 20883
* 20884 20884
+ 20885 20873
+ 20872 20886
* 20887 20887
+ 20888 20872
spec 20705 20889 3589
* 5555 4776
= 20891 4972
* 5808 5378
s 20893
= 1475 20894
imp 20895 89
all 20896
imp 20897 89
* 1 20894
+ 20899 1473
= 5555 20900
imp 20901 89
all 20902
imp 20903 89
imp 20904 89
imp 20898 20905
imp 20906 89
* 3902 1280
* 3675 1694
+ 3446 1382
+ 1421 1443
+ 1815 1047
+ 1452 1158
+ 20912 20913
* 20914 20914
+ 20915 20912
+ 20911 20916
* 20917 20917
+ 20918 20911
+ 20910 20919
* 20920 20920
+ 20921 20910
+ 20909 20922
* 20923 20923
+ 20924 20909
+ 20908 20925
* 20926 20926
+ 20927 20908
= 20928 1512
imp 20929 89
imp 20907 20930
imp 20931 89
imp 20932 89
imp 20358 20933
imp 20934 89
imp 20935 89
imp 20892 20936
imp 20937 89
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
all 20957
imp 20958 89
imp 20959 89
all 20960
imp 20961 89
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
all 20972
imp 20973 89
spec 20787 1382 3589
* 5378 4379
= 20976 4776
+ 3902 1437
* 20978 20978
+ 20979 3902
s 20980
+ 20981 1
= 20982 20210
imp 20983 89
all 20984
imp 20985 89
+ 20215 20980
= 5378 20987
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
imp 20986 20992
imp 20993 89
* 5548 5130
s 20995
= 1475 20996
imp 20997 89
all 20998
imp 20999 89
* 1 20996
+ 21001 1473
= 5378 21002
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 21000 21007
imp 21008 89
* 3675 1443
* 3446 1280
+ 1452 1425
+ 1445 1047
+ 21012 21013
* 21014 21014
+ 21015 21012
+ 20725 21016
* 21017 21017
+ 21018 20725
+ 20724 21019
* 21020 21020
+ 21021 20724
+ 21011 21022
* 21023 21023
+ 21024 21011
+ 21010 21025
* 21026 21026
+ 21027 21010
* 3675 133
+ 21029 1509
* 21030 21030
+ 21031 21029
= 21028 21032
imp 21033 89
imp 21009 21034
imp 21035 89
imp 21036 89
imp 20994 21037
imp 21038 89
imp 21039 89
imp 20977 21040
imp 21041 89
imp 21042 89
all 21043
imp 21044 89
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
all 21052
imp 21053 89
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
spec 20972 1047 3589
* 5130 3902
= 21077 4379
+ 3446 1434
* 21079 21079
+ 21080 3446
+ 3675 21081
* 21082 21082
+ 21083 3675
s 21084
+ 21085 1
= 21086 20075
imp 21087 89
all 21088
imp 21089 89
+ 20080 21084
= 5130 21091
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
imp 21090 21096
imp 21097 89
* 4380 4972
s 21099
= 1475 21100
imp 21101 89
all 21102
imp 21103 89
* 1 21100
+ 21105 1473
= 5130 21106
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
imp 21104 21111
imp 21112 89
* 3446 1382
* 1421 1443
+ 1445 958
+ 1694 1425
+ 21116 21117
* 21118 21118
+ 21119 21116
+ 20913 21120
* 21121 21121
+ 21122 20913
+ 20912 21123
* 21124 21124
+ 21125 20912
+ 21115 21126
* 21127 21127
+ 21128 21115
+ 21114 21129
* 21130 21130
+ 21131 21114
* 1421 414
+ 21133 1506
* 21134 21134
+ 21135 21133
+ 7222 21136
* 21137 21137
+ 21138 7222
= 21132 21139
imp 21140 89
imp 21113 21141
imp 21142 89
imp 21143 89
imp 21098 21144
imp 21145 89
imp 21146 89
imp 21078 21147
imp 21148 89
imp 21149 89
all 21150
imp 21151 89
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
all 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
imp 21161 89
all 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
all 21168
imp 21169 89
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
all 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
spec 21073 1425 3589
* 4972 3675
= 21181 3902
+ 1815 1431
* 21183 21183
+ 21184 1815
+ 1421 21185
* 21186 21186
+ 21187 1421
+ 3446 21188
* 21189 21189
+ 21190 3446
s 21191
+ 21192 1
= 21193 19940
imp 21194 89
all 21195
imp 21196 89
+ 19945 21191
= 4972 21198
imp 21199 89
all 21200
imp 21201 89
imp 21202 89
imp 21197 21203
imp 21204 89
* 4237 4776
s 21206
= 1475 21207
imp 21208 89
all 21209
imp 21210 89
* 1 21207
+ 21212 1473
= 4972 21213
imp 21214 89
all 21215
imp 21216 89
imp 21217 89
imp 21211 21218
imp 21219 89
* 1421 1158
* 1815 1382
+ 1280 958
+ 7587 21223
* 21224 21224
+ 21225 7587
+ 21013 21226
* 21227 21227
+ 21228 21013
+ 21012 21229
* 21230 21230
+ 21231 21012
+ 21222 21232
* 21233 21233
+ 21234 21222
+ 21221 21235
* 21236 21236
+ 21237 21221
+ 1452 17
+ 21239 1503
* 21240 21240
+ 21241 21239
+ 7323 21242
* 21243 21243
+ 21244 7323
+ 7322 21245
* 21246 21246
+ 21247 7322
= 21238 21248
imp 21249 89
imp 21220 21250
imp 21251 89
imp 21252 89
imp 21205 21253
imp 21254 89
imp 21255 89
imp 21182 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
all 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
spec 21177 958 3589
* 4776 3446
= 21287 3675
+ 1445 1428
* 21289 21289
+ 21290 1445
+ 1452 21291
* 21292 21292
+ 21293 1452
+ 1815 21294
* 21295 21295
+ 21296 1815
+ 1421 21297
* 21298 21298
+ 21299 1421
s 21300
+ 21301 1
= 21302 19773
imp 21303 89
all 21304
imp 21305 89
+ 19778 21300
= 4776 21307
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
imp 21306 21312
imp 21313 89
* 4087 4379
s 21315
= 1475 21316
imp 21317 89
all 21318
imp 21319 89
* 1 21316
+ 21321 1473
= 4776 21322
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
imp 21320 21327
imp 21328 89
* 1452 1158
+ 20827 20828
* 21331 21331
+ 21332 20827
+ 21117 21333
* 21334 21334
+ 21335 21117
+ 21116 21336
* 21337 21337
+ 21338 21116
+ 21330 21339
* 21340 21340
+ 21341 21330
+ 1816 21342
* 21343 21343
+ 21344 1816
+ 1694 118
+ 21346 1500
* 21347 21347
+ 21348 21346
+ 7428 21349
* 21350 21350
+ 21351 7428
+ 7427 21352
* 21353 21353
+ 21354 7427
+ 7426 21355
* 21356 21356
+ 21357 7426
= 21345 21358
imp 21359 89
imp 21329 21360
imp 21361 89
imp 21362 89
imp 21314 21363
imp 21364 89
imp 21365 89
imp 21288 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
imp 21371 89
all 21372
imp 21373 89
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
all 21381
imp 21382 89
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
all 21390
imp 21391 89
spec 21283 773 3589
* 4379 1421
= 21394 3446
+ 1280 569
* 21396 21396
+ 21397 1280
+ 1694 21398
* 21399 21399
+ 21400 1694
+ 1445 21401
* 21402 21402
+ 21403 1445
+ 1452 21404
* 21405 21405
+ 21406 1452
+ 1815 21407
* 21408 21408
+ 21409 1815
s 21410
+ 21411 1
= 21412 19607
imp 21413 89
all 21414
imp 21415 89
+ 19612 21410
= 4379 21417
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
imp 21416 21422
imp 21423 89
* 4769 3902
s 21425
= 1475 21426
imp 21427 89
all 21428
imp 21429 89
* 1 21426
+ 21431 1473
= 4379 21432
imp 21433 89
all 21434
imp 21435 89
imp 21436 89
imp 21430 21437
imp 21438 89
* 1452 1425
+ 1443 569
+ 1382 740
+ 21441 21442
* 21443 21443
+ 21444 21441
+ 21223 21445
* 21446 21446
+ 21447 21223
+ 7587 21448
* 21449 21449
+ 21450 7587
+ 1692 21451
* 21452 21452
+ 21453 1692
+ 21440 21454
* 21455 21455
+ 21456 21440
+ 1443 1
+ 21458 1497
* 21459 21459
+ 21460 21458
+ 7537 21461
* 21462 21462
+ 21463 7537
+ 7536 21464
* 21465 21465
+ 21466 7536
+ 7535 21467
* 21468 21468
+ 21469 7535
+ 7534 21470
* 21471 21471
+ 21472 7534
= 21457 21473
imp 21474 89
imp 21439 21475
imp 21476 89
imp 21477 89
imp 21424 21478
imp 21479 89
imp 21480 89
imp 21395 21481
imp 21482 89
imp 21483 89
all 21484
imp 21485 89
imp 21486 89
all 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
all 21499
imp 21500 89
imp 21501 89
all 21502
imp 21503 89
spec 21390 740 3589
* 3902 1815
= 21506 1421
= 7827 19191
imp 21508 89
all 21509
imp 21510 89
+ 19196 7825
= 3902 21512
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
imp 21511 21517
imp 21518 89
* 1422 3675
s 21520
= 1475 21521
imp 21522 89
all 21523
imp 21524 89
* 1 21521
+ 21526 1473
= 3902 21527
imp 21528 89
all 21529
imp 21530 89
imp 21531 89
imp 21525 21532
imp 21533 89
+ 1158 5
+ 7650 21535
* 21536 21536
+ 21537 7650
+ 7649 21538
* 21539 21539
+ 21540 7649
+ 7648 21541
* 21542 21542
+ 21543 7648
+ 7647 21544
* 21545 21545
+ 21546 7647
+ 7646 21547
* 21548 21548
+ 21549 7646
= 20845 21550
imp 21551 89
imp 21534 21552
imp 21553 89
imp 21554 89
imp 21519 21555
imp 21556 89
imp 21557 89
imp 21507 21558
imp 21559 89
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
all 21567
imp 21568 89
imp 21569 89
all 21570
imp 21571 89
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
spec 21502 569 3589
* 3675 1452
= 21580 1815
= 7940 19080
imp 21582 89
all 21583
imp 21584 89
+ 19085 7938
= 3675 21586
imp 21587 89
all 21588
imp 21589 89
imp 21590 89
imp 21585 21591
imp 21592 89
+ 1425 1470
* 21594 21594
+ 21595 1425
s 21596
+ 21597 1
* 3895 3446
s 21599
= 21598 21600
imp 21601 89
all 21602
imp 21603 89
* 1 21600
+ 21605 21596
= 3675 21606
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
imp 21604 21611
imp 21612 89
* 1694 773
* 1280 958
+ 1158 414
+ 1047 562
+ 21616 21617
* 21618 21618
+ 21619 21616
+ 21442 21620
* 21621 21621
+ 21622 21442
+ 21441 21623
* 21624 21624
+ 21625 21441
+ 21615 21626
* 21627 21627
+ 21628 21615
+ 21614 21629
* 21630 21630
+ 21631 21614
+ 21615 7773
* 21633 21633
+ 21634 21615
+ 7759 21635
* 21636 21636
+ 21637 7759
= 21632 21638
imp 21639 89
imp 21613 21640
imp 21641 89
imp 21642 89
imp 21593 21643
imp 21644 89
imp 21645 89
imp 21581 21646
imp 21647 89
imp 21648 89
all 21649
imp 21650 89
imp 21651 89
all 21652
imp 21653 89
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
all 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
spec 21576 414 3589
* 3446 1445
= 21665 1452
= 8053 18966
imp 21667 89
all 21668
imp 21669 89
+ 18971 8051
= 3446 21671
imp 21672 89
all 21673
imp 21674 89
imp 21675 89
imp 21670 21676
imp 21677 89
+ 773 1467
* 21679 21679
+ 21680 773
+ 958 21681
* 21682 21682
+ 21683 958
s 21684
+ 21685 1
* 3668 1421
s 21687
= 21686 21688
imp 21689 89
all 21690
imp 21691 89
* 1 21688
+ 21693 21684
= 3446 21694
imp 21695 89
all 21696
imp 21697 89
imp 21698 89
imp 21692 21699
imp 21700 89
* 1280 740
* 1443 773
+ 1047 133
+ 1425 414
+ 21704 21705
* 21706 21706
+ 21707 21704
+ 20830 21708
* 21709 21709
+ 21710 20830
+ 20829 21711
* 21712 21712
+ 21713 20829
+ 21703 21714
* 21715 21715
+ 21716 21703
+ 21702 21717
* 21718 21718
+ 21719 21702
+ 21703 7889
* 21721 21721
+ 21722 21703
+ 21702 21723
* 21724 21724
+ 21725 21702
= 21720 21726
imp 21727 89
imp 21701 21728
imp 21729 89
imp 21730 89
imp 21678 21731
imp 21732 89
imp 21733 89
imp 21666 21734
imp 21735 89
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
spec 21661 133 3589
* 1421 1694
= 21750 1445
= 8166 10504
imp 21752 89
all 21753
imp 21754 89
+ 10509 8164
= 1421 21756
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
imp 21755 21761
imp 21762 89
+ 569 1464
* 21764 21764
+ 21765 569
+ 740 21766
* 21767 21767
+ 21768 740
+ 773 21769
* 21770 21770
+ 21771 773
s 21772
+ 21773 1
* 3298 1815
s 21775
= 21774 21776
imp 21777 89
all 21778
imp 21779 89
* 1 21776
+ 21781 21772
= 1421 21782
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
imp 21780 21787
imp 21788 89
* 1443 569
* 1382 740
+ 20793 20794
* 21792 21792
+ 21793 20793
+ 21617 21794
* 21795 21795
+ 21796 21617
+ 21616 21797
* 21798 21798
+ 21799 21616
+ 21791 21800
* 21801 21801
+ 21802 21791
+ 21790 21803
* 21804 21804
+ 21805 21790
+ 21617 7999
* 21807 21807
+ 21808 21617
+ 7993 21809
* 21810 21810
+ 21811 7993
+ 21791 21812
* 21813 21813
+ 21814 21791
+ 21790 21815
* 21816 21816
+ 21817 21790
= 21806 21818
imp 21819 89
imp 21789 21820
imp 21821 89
imp 21822 89
imp 21763 21823
imp 21824 89
imp 21825 89
imp 21751 21826
imp 21827 89
imp 21828 89
all 21829
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
imp 21834 89
all 21835
imp 21836 89
spec 21746 118 3589
* 1815 1280
= 21839 1694
= 8279 10444
imp 21841 89
all 21842
imp 21843 89
+ 10449 8277
= 1815 21845
imp 21846 89
all 21847
imp 21848 89
imp 21849 89
imp 21844 21850
imp 21851 89
+ 414 234
* 21853 21853
+ 21854 414
+ 562 21855
* 21856 21856
+ 21857 562
+ 569 21858
* 21859 21859
+ 21860 569
+ 740 21861
* 21862 21862
+ 21863 740
s 21864
+ 21865 1
* 2739 1452
s 21867
= 21866 21868
imp 21869 89
all 21870
imp 21871 89
* 1 21868
+ 21873 21864
= 1815 21874
imp 21875 89
all 21876
imp 21877 89
imp 21878 89
imp 21872 21879
imp 21880 89
* 1382 562
* 1158 569
+ 10171 20874
* 21884 21884
+ 21885 10171
+ 21705 21886
* 21887 21887
+ 21888 21705
+ 21704 21889
* 21890 21890
+ 21891 21704
+ 21883 21892
* 21893 21893
+ 21894 21883
+ 21882 21895
* 21896 21896
+ 21897 21882
+ 21705 8115
* 21899 21899
+ 21900 21705
+ 21704 21901
* 21902 21902
+ 21903 21704
+ 21883 21904
* 21905 21905
+ 21906 21883
+ 21882 21907
* 21908 21908
+ 21909 21882
= 21898 21910
imp 21911 89
imp 21881 21912
imp 21913 89
imp 21914 89
imp 21852 21915
imp 21916 89
imp 21917 89
imp 21840 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
imp 21923 89
all 21924
imp 21925 89
spec 21835 17 3589
* 1452 1443
= 21928 1280
= 3034 10384
imp 21930 89
all 21931
imp 21932 89
+ 10389 3032
= 1452 21934
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
imp 21933 21939
imp 21940 89
* 141 141
+ 21942 118
+ 133 21943
* 21944 21944
+ 21945 133
+ 414 21946
* 21947 21947
+ 21948 414
+ 562 21949
* 21950 21950
+ 21951 562
+ 569 21952
* 21953 21953
+ 21954 569
s 21955
+ 21956 1
* 2523 1445
s 21958
= 21957 21959
imp 21960 89
all 21961
imp 21962 89
* 1 21959
+ 21964 21955
= 1452 21965
imp 21966 89
all 21967
imp 21968 89
imp 21969 89
imp 21963 21970
imp 21971 89
+ 8227 20795
* 21973 21973
+ 21974 8227
+ 20794 21975
* 21976 21976
+ 21977 20794
+ 20793 21978
* 21979 21979
+ 21980 20793
+ 20792 21981
* 21982 21982
+ 21983 20792
+ 20791 21984
* 21985 21985
+ 21986 20791
= 20810 21987
imp 21988 89
imp 21972 21989
imp 21990 89
imp 21991 89
imp 21941 21992
imp 21993 89
imp 21994 89
imp 21929 21995
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
spec 21924 5 3589
* 1445 1382
= 22002 1443
= 8412 3004
imp 22004 89
all 22005
imp 22006 89
+ 3009 8410
= 1445 22008
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
imp 22007 22013
imp 22014 89
= 20889 20889
imp 22016 89
imp 20719 22017
imp 22018 89
imp 22019 89
imp 22015 22020
imp 22021 89
imp 22022 89
imp 22003 22023
imp 22024 89
spec 21998 1 3589
mp 22003 3589 3589
mp 22015 3589 3589
mp 20719 3589 3589
refl 20889
law 22030
mp 22016 22029 22031
intro 22032
mp 22019 22028 22033
intro 22034
mp 22022 22027 22035
intro 22036
mp 22025 22026 22037
intro 22038
mp 22000 22001 22039
intro 22040
mp 21926 21927 22041
intro 22042
mp 21837 21838 22043
intro 22044
mp 21748 21749 22045
intro 22046
mp 21663 21664 22047
intro 22048
mp 21578 21579 22049
intro 22050
mp 21504 21505 22051
intro 22052
mp 21392 21393 22053
intro 22054
mp 21285 21286 22055
intro 22056
mp 21179 21180 22057
intro 22058
mp 21075 21076 22059
intro 22060
mp 20974 20975 22061
intro 22062
intro 22063
mp 20790 3589 22064
mp 20473 3589 3589
intro 22066
dne 22067
intro 22068
mp 20868 22065 22069
intro 22070
mp 20871 20890 22071
intro 22072
intro 22073
= 7 21959
imp 22075 89
all 22076
imp 22077 89
+ 21964 5
= 1452 22079
imp 22080 89
all 22081
imp 22082 89
imp 22083 89
imp 22078 22084
imp 22085 89
subst 22086 562 1226 3589 3589
mp 20719 22074 22087
mp 20707 3589 22088
intro 22089
gen 22090
mp 1229 3589 22091
intro 22092
dne 22093
mp 20575 3589 22094
intro 22095
gen 22096
mp 1232 3589 22097
intro 22098
dne 22099
mp 20443 3589 22100
intro 22101
gen 22102
mp 1235 3589 22103
intro 22104
dne 22105
mp 20311 3589 22106
intro 22107
gen 22108
mp 1238 3589 22109
intro 22110
dne 22111
mp 20176 3589 22112
intro 22113
gen 22114
mp 1241 3589 22115
intro 22116
dne 22117
mp 20041 3589 22118
intro 22119
gen 22120
mp 1244 19906 22121
intro 22122
dne 22123
mp 19874 3589 22124
intro 22125
gen 22126
mp 19722 19739 22127
intro 22128
dne 22129
intro 22130
subst 10923 562 1226 3589 3589
mp 19705 22131 22132
mp 19693 3589 22133
intro 22134
gen 22135
mp 1229 3589 22136
intro 22137
dne 22138
mp 19277 3589 22139
intro 22140
gen 22141
mp 1232 3589 22142
intro 22143
dne 22144
mp 19178 3589 22145
intro 22146
gen 22147
mp 1235 3589 22148
intro 22149
dne 22150
mp 19067 3589 22151
intro 22152
gen 22153
mp 1238 3589 22154
intro 22155
dne 22156
mp 18953 3589 22157
intro 22158
gen 22159
mp 1241 3589 22160
intro 22161
dne 22162
mp 18863 3589 22163
intro 22164
gen 22165
mp 1244 19594 22166
intro 22167
dne 22168
mp 18770 3589 22169
intro 22170
gen 22171
mp 19564 19581 22172
intro 22173
dne 22174
intro 22175
= 7 174
imp 22177 89
all 22178
imp 22179 89
imp 13406 192
imp 636 22181
= 715 17
imp 22183 89
all 22184
imp 22185 89
imp 114 13406
imp 22186 22187
all 22188
spec 131 199 3589
spec 22189 6 22190
spec 22182 613 22191
spec 181 1 3589
spec 180 5 22193
+ 810 1
= 22195 17
imp 22196 89
all 22197
imp 22198 89
= 8 810
imp 22200 89
all 22201
imp 22202 89
= 25 1332
imp 22204 89
all 22205
imp 22206 89
+ 1332 1
= 22208 5
imp 22209 89
all 22210
imp 22211 89
imp 22212 114
imp 22207 22213
spec 131 1 3589
spec 130 55 22215
spec 22214 5 22216
= 1 55
spec 116 1 3589
spec 115 55 22219
= 1 810
spec 56 1 3589
refl 55
law 22223
subst 22221 55 1 22222 22224
mp 22218 22220 22225
mp 22203 22217 22226
* 414 5
+ 22228 1
= 22229 17
imp 22230 89
all 22231
imp 22232 89
= 22195 22228
imp 22234 89
all 22235
imp 22236 89
* 562 17
= 22208 22238
imp 22239 89
all 22240
imp 22241 89
+ 22238 1
= 22243 5
imp 22244 89
all 22245
imp 22246 89
imp 22247 22212
imp 22242 22248
* 51 118
+ 22250 1
= 22251 17
imp 22252 89
all 22253
imp 22254 89
= 22251 5
imp 22256 89
all 22257
imp 22258 89
imp 114 22259
imp 22255 22260
all 22261
spec 131 55 3589
spec 22262 18579 22263
spec 22249 5 22264
= 266 414
imp 22266 89
all 22267
imp 22268 89
= 266 562
imp 22270 89
all 22271
imp 22272 89
* 562 5
= 22208 22274
imp 22275 89
all 22276
imp 22277 89
imp 114 22278
imp 22273 22279
= 266 569
imp 22281 89
all 22282
imp 22283 89
* 569 5
= 22208 22285
imp 22286 89
all 22287
imp 22288 89
imp 114 22289
imp 22284 22290
all 22291
= 22208 154
imp 22293 89
all 22294
imp 22295 89
imp 114 22296
imp 543 22297
all 22298
all 22299
spec 163 51 3589
spec 22300 133 22301
spec 22292 1 22302
spec 22280 1 22303
= 266 808
imp 22305 89
all 22306
imp 22307 89
= 809 5
imp 22309 89
all 22310
imp 22311 89
imp 22312 279
imp 22308 22313
imp 114 279
imp 275 22315
all 22316
spec 131 51 3589
spec 22317 808 22318
spec 22314 133 22319
spec 108 51 3589
mp 22308 22320 22321
mp 1935 3589 3589
intro 22323
intro 22324
mp 1945 3589 22325
intro 22326
dne 22327
mp 1935 22322 22328
mp 22269 22304 22329
spec 92 1 3589
mp 92 22330 22331
mp 22237 22265 22332
= 22228 1
imp 22334 22247
spec 116 18579 3589
spec 22335 5 22336
mp 18584 22337 3589
mp 22233 22333 22338
mp 22199 22227 22339
mp 210 22194 22340
mp 22180 22192 22341
mp 900 22342 3589
mp 18367 22176 22343
mp 18682 3589 22344
intro 22345
gen 22346
mp 18586 3589 22347
intro 22348
dne 22349
intro 22350
mp 18587 3589 3589
intro 22352
intro 22353
mp 18589 3589 22354
intro 22355
dne 22356
mp 18587 22351 22357
intro 22358
mp 18583 3589 3589
intro 22360
intro 22361
mp 18589 3589 22362
intro 22363
dne 22364
mp 18583 22359 22365
intro 22366
mp 18590 3589 3589
intro 22368
intro 22369
mp 18592 3589 22370
intro 22371
dne 22372
mp 18590 22367 22373
intro 22374
mp 18578 3589 3589
intro 22376
intro 22377
mp 18592 3589 22378
intro 22379
dne 22380
mp 18578 22375 22381
intro 22382
mp 18593 22383 3589
mp 2051 3589 22384
intro 22385
mp 18594 19562 22386
intro 22387
dne 22388
intro 22389
intro 22390
gen 22391
gen 22392
gen 22393
gen 22394
gen 22395
mp 2058 18568 22396
intro 22397
imp 22180 1782
all 22399
imp 1145 1903
all 22401
all 22402
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
all 22407
imp 22408 89
imp 22400 22409
imp 1913 22410
all 22411
= 7 0
imp 22413 89
all 22414
imp 22415 89
imp 22416 2051
all 22417
imp 828 2143
all 22419
all 22420
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
all 22425
imp 22426 89
imp 22418 22427
ind 1913
= 0 368
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
imp 357 22434
imp 22435 89
imp 22436 1779
imp 828 22437
all 22438
all 22439
imp 22440 89
all 22441
imp 22442 89
spec 22425 0 3589
* 174 0
s 22445
= 7 22446
imp 22447 89
all 22448
imp 22449 89
* 1 22446
+ 22451 5
= 0 22452
imp 22453 89
all 22454
imp 22455 89
imp 22456 89
imp 22450 22457
imp 22458 89
imp 22459 2048
imp 828 22460
all 22461
all 22462
spec 22441 0 3589
= 175 17
imp 22465 89
all 22466
imp 22467 89
spec 187 5 3589
= 2 17
imp 22470 89
all 22471
imp 22472 89
imp 97 13406
imp 1350 22474
= 612 17
imp 22476 89
all 22477
imp 22478 89
imp 114 15162
imp 22479 22480
all 22481
spec 131 6 3589
spec 22482 0 22483
spec 22475 5 22484
mp 828 22485 3589
spec 97 5 3589
mp 22473 22486 22487
mp 22468 22469 22488
intro 22489
dne 22490
intro 22491
intro 22492
gen 22493
gen 22494
mp 22463 22464 22495
intro 22496
mp 22443 22444 22497
intro 22498
intro 22499
mp 22428 22429 22500
imp 2142 89
all 22502
imp 22503 89
imp 337 22504
spec 22505 1 3589
= 25 174
imp 22507 89
all 22508
imp 22509 89
imp 127 192
imp 790 22511
spec 22189 5 22190
spec 22512 6 22513
mp 429 22514 3589
spec 108 5 3589
mp 22510 22515 22516
mp 22180 22506 22517
intro 22518
gen 22519
mp 1784 3589 22520
imp 375 16825
imp 900 22522
all 22523
all 22524
imp 22525 89
all 22526
imp 22527 89
imp 22528 89
all 22529
imp 22530 89
* 1444 1421
s 22532
= 1442 22533
imp 22534 89
all 22535
imp 22536 89
* 1 22533
+ 22538 1440
= 3446 22539
imp 22540 89
all 22541
imp 22542 89
imp 22543 89
imp 22537 22544
imp 22545 89
imp 22546 18997
imp 22547 89
imp 22548 89
imp 16268 22549
imp 22550 89
imp 22551 89
all 22552
imp 22553 89
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
all 22558
imp 22559 89
imp 22560 89
all 22561
imp 22562 89
imp 22563 89
all 22564
imp 22565 89
imp 22566 89
all 22567
imp 22568 89
imp 22569 89
all 22570
imp 22571 89
imp 22572 89
all 22573
imp 22574 89
imp 22575 89
all 22576
imp 22577 89
imp 22578 89
all 22579
imp 22580 89
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
imp 22587 89
all 22588
imp 22589 89
imp 16266 22590
imp 782 1577
imp 22592 89
imp 16311 22593
imp 22594 89
imp 22591 22595
imp 22596 89
imp 375 22597
imp 1923 22598
all 22599
all 22600
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
= 715 333
imp 22608 89
all 22609
imp 22610 89
= 7 611
imp 22612 89
all 22613
imp 22614 89
imp 1902 89
all 22616
imp 22617 89
imp 22615 22618
spec 22619 17 3589
spec 92 174 3589
mp 22611 22620 22621
* 1444 3446
s 22623
= 1442 22624
imp 22625 89
all 22626
imp 22627 89
* 1 22624
+ 22629 1440
= 3675 22630
imp 22631 89
all 22632
imp 22633 89
imp 22634 89
imp 22628 22635
imp 22636 89
imp 22637 19111
imp 22638 89
imp 22639 89
imp 16352 22640
imp 22641 89
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
all 22679
imp 22680 89
imp 16350 22681
imp 3845 1577
imp 22683 89
imp 16395 22684
imp 22685 89
imp 22682 22686
imp 22687 89
imp 375 22688
imp 2063 22689
all 22690
all 22691
imp 22692 89
all 22693
imp 22694 89
imp 22695 89
all 22696
imp 22697 89
= 715 979
imp 22699 89
all 22700
imp 22701 89
+ 984 118
= 17 22703
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
imp 22702 22708
imp 22709 89
imp 578 375
imp 957 22711
all 22712
all 22713
imp 22714 89
imp 22710 22715
imp 22716 89
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
all 22721
= 715 4688
imp 22723 89
all 22724
imp 22725 89
+ 4693 118
= 17 22727
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
imp 22726 22732
imp 22733 89
imp 9400 750
all 22735
all 22736
imp 22737 89
imp 22734 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 733 14410
all 22747
all 22748
imp 22749 89
imp 729 22750
imp 22751 89
imp 22752 89
all 22753
imp 22754 89
imp 22755 89
all 22756
imp 22757 89
all 22758
= 958 742
imp 22760 89
all 22761
imp 22762 89
imp 22763 89
imp 739 22764
imp 22765 89
imp 22766 375
imp 733 22767
all 22768
all 22769
imp 22770 89
imp 729 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
all 22779
all 22780
spec 765 17 3589
spec 22781 5 22782
spec 22759 118 22783
spec 22746 1 22784
* 1444 3675
s 22786
= 1442 22787
imp 22788 89
all 22789
imp 22790 89
* 1 22787
+ 22792 1440
= 3902 22793
imp 22794 89
all 22795
imp 22796 89
imp 22797 89
imp 22791 22798
imp 22799 89
imp 22800 19222
imp 22801 89
imp 22802 89
imp 16437 22803
imp 22804 89
imp 22805 89
all 22806
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
imp 22811 89
all 22812
imp 22813 89
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
all 22827
imp 22828 89
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 22835 89
all 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
imp 16435 22844
imp 11703 1577
imp 22846 89
imp 16500 22847
imp 22848 89
imp 22845 22849
imp 22850 89
imp 375 22851
imp 1279 22852
all 22853
all 22854
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
all 22859
imp 22860 89
* 1444 3902
s 22862
= 1442 22863
imp 22864 89
all 22865
imp 22866 89
* 1 22863
+ 22868 1440
= 4379 22869
imp 22870 89
all 22871
imp 22872 89
imp 22873 89
imp 22867 22874
imp 22875 89
imp 22876 19638
imp 22877 89
imp 22878 89
imp 16552 22879
imp 22880 89
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
all 22885
imp 22886 89
imp 22887 89
all 22888
imp 22889 89
imp 22890 89
all 22891
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
imp 22908 89
all 22909
imp 22910 89
imp 22911 89
all 22912
imp 22913 89
imp 22914 89
all 22915
imp 22916 89
imp 22917 89
all 22918
imp 22919 89
imp 16550 22920
imp 14941 1577
imp 22922 89
imp 16595 22923
imp 22924 89
imp 22921 22925
imp 22926 89
imp 375 22927
imp 2173 22928
all 22929
all 22930
imp 22931 89
all 22932
imp 22933 89
imp 22934 89
all 22935
imp 22936 89
imp 12369 22851
imp 1279 22938
all 22939
all 22940
imp 22941 89
all 22942
imp 22943 89
spec 22935 5 3589
spec 22942 1 3589
= 5 569
imp 22947 89
= 16421 118
imp 22949 89
all 22950
imp 22951 89
imp 22952 89
imp 16425 22953
imp 22954 89
imp 22955 89
imp 16420 22956
imp 22957 89
= 16436 1443
* 2523 3675
s 22960
= 1442 22961
imp 22962 89
all 22963
imp 22964 89
* 1 22961
+ 22966 1440
= 3902 22967
imp 22968 89
all 22969
imp 22970 89
imp 22971 89
imp 22965 22972
imp 22973 89
imp 22974 19222
imp 22975 89
imp 22976 89
imp 22959 22977
imp 22978 89
imp 22979 89
all 22980
imp 22981 89
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
all 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
imp 23006 89
all 23007
imp 23008 89
imp 23009 89
all 23010
imp 23011 89
imp 23012 89
all 23013
imp 23014 89
imp 23015 89
all 23016
imp 23017 89
imp 22958 23018
imp 22958 89
= 7 11091
imp 23021 89
all 23022
imp 23023 89
+ 11096 5
= 1425 23025
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
imp 23024 23030
imp 23031 89
imp 23032 1577
imp 23033 89
imp 23020 23034
imp 23035 89
imp 23019 23036
imp 23037 89
imp 15491 23038
imp 13826 23039
imp 782 22927
imp 9453 23041
all 23042
spec 23043 5 3589
spec 23040 1 23044
mp 957 23045 3589
imp 782 1576
imp 9453 23047
all 23048
all 23049
imp 3845 578
imp 9557 23051
all 23052
all 23053
imp 674 15491
imp 13826 23055
imp 23054 23056
imp 11703 749
imp 9610 23058
all 23059
all 23060
imp 1576 782
imp 9453 23062
imp 23061 23063
all 23064
imp 14941 782
imp 561 23066
all 23067
all 23068
imp 578 3845
imp 790 23070
imp 23069 23071
all 23072
all 23073
= 958 571
imp 23075 89
all 23076
imp 23077 89
imp 23078 89
imp 568 23079
imp 23080 89
imp 14994 23081
imp 561 23082
all 23083
all 23084
= 740 693
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
imp 691 23090
imp 23091 89
imp 23092 11703
imp 790 23093
imp 23085 23094
all 23095
all 23096
all 23097
imp 15017 578
imp 561 23099
all 23100
all 23101
imp 797 14941
imp 790 23103
imp 23102 23104
all 23105
all 23106
all 23107
all 23108
= 1443 775
imp 23110 89
all 23111
imp 23112 89
imp 23113 89
imp 772 23114
imp 23115 89
imp 23116 578
imp 561 23117
all 23118
all 23119
= 1158 571
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
imp 568 23125
imp 23126 89
imp 797 23127
imp 790 23128
imp 23120 23129
all 23130
all 23131
all 23132
all 23133
all 23134
spec 806 562 3589
spec 23135 414 23136
spec 23109 118 23137
spec 23098 17 23138
spec 23074 569 23139
spec 23065 5 23140
spec 23057 1 23141
mp 23050 23142 3589
mp 957 23143 3589
mp 375 23144 3589
mp 578 23046 23145
intro 23146
= 25 740
imp 23148 89
all 23149
imp 23150 89
imp 258 13406
imp 127 23152
spec 216 5 3589
spec 23153 569 23154
= 715 6
imp 23156 89
all 23157
imp 23158 89
imp 23159 127
spec 302 5 3589
spec 23160 569 23161
mp 2063 23162 3589
mp 23151 23155 23163
mp 22948 23164 3589
mp 957 23147 23165
mp 22688 3589 23166
intro 23167
= 16421 5
imp 23169 89
all 23170
imp 23171 89
imp 23172 89
imp 16425 23173
imp 23174 89
imp 23175 89
imp 16420 23176
imp 23177 89
= 16436 1158
* 1383 3675
s 23180
= 1442 23181
imp 23182 89
all 23183
imp 23184 89
* 1 23181
+ 23186 1440
= 3902 23187
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
imp 23185 23192
imp 23193 89
imp 19219 3718
imp 23195 89
imp 23196 89
imp 23194 23197
imp 23198 89
imp 23199 89
imp 23179 23200
imp 23201 89
imp 23202 89
all 23203
imp 23204 89
imp 23205 89
all 23206
imp 23207 89
imp 23208 89
all 23209
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
all 23215
imp 23216 89
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
all 23233
imp 23234 89
imp 23235 89
all 23236
imp 23237 89
imp 23238 89
all 23239
imp 23240 89
imp 23178 23241
imp 23178 89
* 6 958
s 23244
= 175 23245
imp 23246 89
all 23247
imp 23248 89
* 1 23245
+ 23250 17
= 1425 23251
imp 23252 89
all 23253
imp 23254 89
imp 23255 89
imp 23249 23256
imp 23257 89
imp 23258 3810
imp 23259 89
imp 23243 23260
imp 23261 89
imp 23242 23262
imp 23263 89
refl 5
law 23265
subst 5712 5 569 3589 23266
* 2059 118
s 23268
= 7 23269
imp 23270 89
all 23271
imp 23272 89
* 1 23269
+ 23274 5
= 133 23275
imp 23276 89
all 23277
imp 23278 89
imp 23279 89
imp 23273 23280
imp 23281 89
= 3248 23269
imp 23283 89
all 23284
imp 23285 89
+ 23274 414
= 133 23287
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
imp 23286 23292
imp 23293 89
* 1275 133
s 23295
= 4174 23296
imp 23297 89
all 23298
imp 23299 89
* 1 23296
+ 23301 562
= 414 23302
imp 23303 89
all 23304
imp 23305 89
imp 23306 89
imp 23300 23307
imp 23308 89
= 7 23296
imp 23310 89
all 23311
imp 23312 89
+ 23301 5
= 414 23314
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
imp 23313 23319
imp 23320 89
= 414 1
imp 23321 23322
imp 23309 23323
= 175 5780
imp 23325 89
all 23326
imp 23327 89
+ 5785 17
= 562 23329
imp 23330 89
all 23331
imp 23332 89
imp 23333 89
imp 23328 23334
imp 23335 89
= 7 5780
imp 23337 89
all 23338
imp 23339 89
+ 5785 5
= 562 23341
imp 23342 89
all 23343
imp 23344 89
imp 23345 89
imp 23340 23346
imp 23347 89
imp 23348 110
imp 23336 23349
all 23350
spec 10787 569 10808
spec 23351 133 23352
spec 23324 1 23353
mp 23294 23354 3589
= 175 475
imp 23356 89
all 23357
imp 23358 89
* 1 475
+ 23360 17
= 414 23361
imp 23362 89
all 23363
imp 23364 89
imp 23365 89
imp 23359 23366
imp 23367 89
subst 23368 5 569 3589 3589
mp 23282 23355 23369
subst 19274 133 1 23370 3589
subst 23264 569 5 23267 23371
mp 22688 3589 23372
intro 23373
mp 22948 23168 23374
intro 23375
dne 23376
intro 23377
intro 23378
gen 23379
gen 23380
mp 22692 22946 23381
intro 23382
mp 22944 22945 23383
intro 23384
intro 23385
mp 22714 3589 3589
intro 23387
intro 23388
mp 22716 3589 23389
intro 23390
dne 23391
mp 22714 23386 23392
intro 23393
mp 22710 3589 3589
intro 23395
intro 23396
mp 22716 3589 23397
intro 23398
dne 23399
mp 22710 23394 23400
intro 23401
mp 22717 23402 3589
mp 22937 3589 23403
intro 23404
gen 23405
mp 22719 3589 23406
intro 23407
dne 23408
mp 22861 3589 23409
intro 23410
gen 23411
mp 22722 22785 23412
intro 23413
dne 23414
mp 22698 3589 23415
intro 23416
gen 23417
mp 18769 22622 23418
intro 23419
dne 23420
mp 22607 3589 23421
intro 23422
gen 23423
mp 1908 3589 23424
intro 23425
dne 23426
mp 22531 3589 23427
intro 23428
gen 23429
mp 1911 22521 23430
intro 23431
dne 23432
intro 23433
intro 23434
gen 23435
mp 22412 22501 23436
gen 23437
gen 23438
gen 23439
gen 23440
mp 1918 22398 23441
intro 23442
= 715 811
imp 23444 89
all 23445
imp 23446 89
+ 816 118
= 17 23448
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
imp 23447 23453
imp 23454 89
imp 22459 375
imp 828 23456
all 23457
all 23458
imp 23459 89
imp 23455 23460
imp 23461 89
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
all 23466
imp 23467 89
imp 733 23456
all 23469
all 23470
imp 23471 89
imp 729 23472
imp 23473 89
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
all 23478
imp 23479 89
all 23480
= 0 742
imp 23482 89
all 23483
imp 23484 89
imp 23485 89
imp 739 23486
imp 23487 89
imp 23488 375
imp 733 23489
all 23490
all 23491
imp 23492 89
imp 729 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
imp 23498 89
all 23499
imp 23500 89
all 23501
all 23502
spec 765 0 3589
spec 23503 0 23504
spec 23481 0 23505
spec 23468 1 23506
= 3248 1333
imp 23508 89
all 23509
imp 23510 89
+ 1338 414
= 118 23512
imp 23513 89
all 23514
imp 23515 89
imp 23516 89
imp 23511 23517
imp 23518 89
imp 3192 2433
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
imp 23524 89
all 23525
imp 23526 89
imp 23527 89
imp 23519 23528
imp 23529 89
imp 23530 89
imp 13734 23531
imp 23532 89
imp 23533 89
imp 1346 23534
imp 23535 89
imp 23536 89
imp 2363 23537
imp 23538 89
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
imp 23545 89
all 23546
imp 23547 89
imp 1350 2566
all 23549
all 23550
all 23551
= 4174 1333
imp 23553 89
all 23554
imp 23555 89
+ 1338 562
= 118 23557
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
imp 23556 23562
imp 23563 89
imp 9503 2590
imp 23565 89
imp 23566 89
all 23567
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 23564 23573
imp 23574 89
imp 23575 89
imp 23552 23576
imp 23577 89
imp 23578 89
imp 1346 23579
imp 23580 89
imp 23581 89
imp 2518 23582
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
all 23588
imp 23589 89
imp 23590 89
all 23591
imp 23592 89
imp 14655 2408
imp 14648 23594
imp 1350 23595
all 23596
all 23597
all 23598
= 133 23512
imp 23600 89
all 23601
imp 23602 89
imp 23603 89
imp 23511 23604
imp 23605 89
imp 23606 23528
imp 23607 89
imp 23608 89
imp 23599 23609
imp 23610 89
imp 23611 89
imp 14641 23612
imp 23613 89
imp 23614 89
imp 2363 23615
imp 23616 89
imp 23617 89
all 23618
imp 23619 89
imp 23620 89
all 23621
imp 23622 89
spec 23591 5 3589
spec 23621 1 3589
imp 2063 13772
all 23626
all 23627
imp 23628 89
imp 1381 23629
imp 23630 89
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
all 23635
imp 23636 89
= 1406 1158
imp 23638 89
all 23639
imp 23640 89
imp 23641 1415
imp 23642 89
imp 23643 89
imp 1405 23644
imp 23645 89
imp 23646 1561
imp 23646 89
imp 23648 1579
imp 23649 89
imp 23647 23650
imp 23651 89
imp 375 23652
imp 3196 23653
all 23654
all 23655
imp 23656 89
imp 1381 23657
imp 23658 89
imp 23659 89
imp 1380 23660
imp 23661 89
imp 23662 89
all 23663
imp 23664 89
imp 23665 89
all 23666
imp 23667 89
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
imp 14736 23674
imp 519 23675
imp 1350 23676
all 23677
all 23678
all 23679
imp 1381 2299
imp 23681 89
imp 23682 89
all 23683
imp 23684 89
imp 23685 89
all 23686
imp 23687 89
imp 23688 89
imp 23455 23689
imp 23690 89
imp 23691 89
imp 23680 23692
imp 23693 89
imp 23694 89
imp 23455 23695
imp 23696 89
imp 23697 89
imp 23637 23698
imp 23699 89
spec 1649 17 3589
mp 23637 3589 3589
mp 23455 3589 3589
= 715 118
imp 23704 89
all 23705
imp 23706 89
spec 187 17 3589
= 2 118
imp 23709 89
all 23710
imp 23711 89
= 612 0
imp 23713 89
all 23714
imp 23715 89
imp 97 15162
imp 23716 23717
= 3248 17
imp 23719 89
all 23720
imp 23721 89
= 3248 5
imp 23723 89
all 23724
imp 23725 89
imp 114 23726
imp 23722 23727
all 23728
spec 131 174 3589
spec 23729 0 23730
spec 23718 17 23731
mp 1350 23732 3589
spec 97 17 3589
mp 23712 23733 23734
mp 23707 23708 23735
intro 23736
dne 23737
intro 23738
intro 23739
intro 23740
gen 23741
gen 23742
gen 23743
mp 23680 3589 23744
imp 1157 1628
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 1331 23753
imp 900 2351
all 23755
all 23756
imp 23757 89
imp 1157 23758
imp 23759 89
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
all 23764
imp 23765 89
imp 23766 1270
all 23767
spec 1273 133 3589
spec 23768 118 23769
spec 23754 17 23770
mp 23637 23771 3589
mp 23688 23703 23772
intro 23773
mp 23691 23745 23774
intro 23775
mp 23694 23703 23776
intro 23777
mp 23697 23702 23778
intro 23779
mp 23700 23701 23780
intro 23781
mp 1651 23625 23782
intro 23783
mp 23623 23624 23784
intro 23785
intro 23786
mp 23459 3589 3589
intro 23788
intro 23789
mp 23461 3589 23790
intro 23791
dne 23792
mp 23459 23787 23793
intro 23794
intro 23703
intro 23796
mp 23461 3589 23797
intro 23798
dne 23799
mp 23455 23795 23800
intro 23801
mp 23462 23802 3589
mp 23593 3589 23803
intro 23804
gen 23805
mp 23464 3589 23806
intro 23807
dne 23808
mp 23548 3589 23809
intro 23810
gen 23811
mp 23467 23507 23812
intro 23813
dne 23814
intro 23815
gen 23816
gen 23817
gen 23818
mp 1661 23443 23819
intro 23820
imp 13103 2161
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
imp 23826 89
all 23827
imp 23828 89
= 118 9784
imp 1923 16225
all 23831
all 23832
imp 23833 89
imp 23830 23834
imp 23835 89
imp 23836 89
all 23837
imp 23838 89
spec 23686 5 3589
spec 23837 1 3589
imp 12369 13712
imp 1923 23842
all 23843
all 23844
imp 23845 23833
imp 23628 2291
all 23847
imp 1145 1319
all 23849
all 23850
imp 23851 1253
all 23852
all 23853
spec 1257 133 3589
spec 23854 118 23855
spec 23848 5 23856
spec 23846 1 23857
mp 1200 23858 3589
mp 1261 13055 23859
intro 23860
mp 1264 23841 23861
intro 23862
mp 23839 23840 23863
intro 23864
intro 23865
mp 1200 3589 3589
intro 23867
intro 23868
mp 1202 3589 23869
intro 23870
dne 23871
mp 1200 23866 23872
intro 23873
mp 1202 3589 13057
intro 23875
dne 23876
mp 1157 23874 23877
intro 23878
mp 1203 23879 3589
mp 23688 3589 23880
intro 23881
gen 23882
mp 1205 3589 23883
intro 23884
dne 23885
mp 23829 3589 23886
intro 23887
gen 23888
mp 1208 3589 23889
intro 23890
dne 23891
intro 23892
gen 23893
gen 23894
gen 23895
mp 1274 23821 23896
intro 23897
imp 9400 1174
all 23899
all 23900
imp 23901 9416
imp 23902 89
imp 23903 89
imp 824 23904
imp 23905 89
imp 23906 89
all 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
= 17 9436
imp 23913 89
imp 1013 23914
imp 23915 89
imp 23916 89
imp 23912 23917
imp 23918 89
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 23925 1245
imp 13712 1245
all 23927
spec 1248 414 3589
spec 23928 5 23929
spec 23926 1 23930
= 715 896
imp 23932 89
all 23933
imp 23934 89
imp 674 23925
imp 23935 23936
imp 1576 13712
imp 1923 23938
all 23939
spec 23940 5 3589
spec 23937 1 23941
mp 1145 23942 3589
mp 375 23943 3589
mp 1085 23931 23944
intro 23945
intro 23946
gen 23947
gen 23948
intro 23949
gen 23950
gen 23951
gen 23952
gen 23953
mp 1258 23898 23954
intro 23955
spec 4047 1 3589
+ 51 1220
* 23958 23958
+ 23959 51
+ 133 23960
* 23961 23961
+ 23962 133
= 562 23963
imp 23964 89
all 23965
imp 23966 89
imp 23967 89
all 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
all 23974
imp 23975 89
spec 3804 51 3589
+ 51 19438
* 23978 23978
+ 23979 51
+ 118 23980
* 23981 23981
+ 23982 118
= 414 23983
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
all 23988
imp 23989 89
imp 23990 89
all 23991
imp 23992 89
spec 23974 118 3589
+ 0 248
* 23995 23995
+ 23996 0
+ 414 23997
* 23998 23998
+ 23999 414
+ 51 24000
* 24001 24001
+ 24002 51
+ 17 24003
* 24004 24004
+ 24005 17
= 133 24006
imp 24007 89
all 24008
imp 24009 89
imp 24010 89
all 24011
imp 24012 89
spec 23991 0 3589
* 266 266
+ 24015 51
+ 0 24016
* 24017 24017
+ 24018 0
+ 133 24019
* 24020 24020
+ 24021 133
+ 51 24022
* 24023 24023
+ 24024 51
+ 5 24025
* 24026 24026
+ 24027 5
= 118 24028
imp 24029 89
all 24030
imp 24031 89
spec 24011 51 3589
spec 24030 0 3589
mp 1029 24034 3589
intro 24035
mp 24032 24033 24036
intro 24037
mp 24013 24014 24038
intro 24039
mp 23993 23994 24040
intro 24041
mp 23976 23977 24042
intro 24043
mp 3806 23957 24044
intro 24045
intro 24046
mp 1029 3589 3589
intro 24048
intro 24049
mp 1031 3589 24050
intro 24051
dne 24052
mp 1029 24047 24053
intro 24054
mp 1013 3589 3589
intro 24056
intro 24057
mp 1031 3589 24058
intro 24059
dne 24060
mp 1013 24055 24061
intro 24062
mp 1032 3589 3589
intro 24064
intro 24065
mp 1129 3589 24066
intro 24067
dne 24068
mp 1032 24063 24069
intro 24070
mp 1128 3589 3589
intro 24072
intro 24073
mp 1129 3589 24074
intro 24075
dne 24076
mp 1128 24071 24077
intro 24078
mp 1130 24079 3589
mp 4049 3589 24080
intro 24081
gen 24082
mp 1132 3589 24083
intro 24084
dne 24085
mp 3809 3589 24086
intro 24087
gen 24088
mp 1135 3589 24089
intro 24090
dne 24091
intro 24092
gen 24093
gen 24094
gen 24095
mp 1249 23956 24096
intro 24097
imp 1145 1197
all 24099
all 24100
imp 24101 89
all 24102
imp 24103 89
imp 24104 89
all 24105
imp 24106 89
spec 1155 5 3589
spec 24107 1 24108
imp 13770 89
all 24110
imp 24111 89
imp 1157 23629
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
all 24121
imp 24122 89
imp 249 13762
imp 24124 89
imp 24125 89
all 24126
imp 24127 89
imp 24128 89
all 24129
imp 24130 89
spec 24121 248 3589
imp 12369 1196
imp 900 24133
all 24134
all 24135
imp 24136 89
imp 17943 24137
imp 24138 89
imp 24139 89
all 24140
imp 24141 89
spec 24129 5 3589
imp 18004 1149
imp 24144 89
spec 24140 1 3589
mp 1148 18014 3589
intro 24147
mp 24145 24146 24148
intro 24149
mp 24142 24143 24150
intro 24151
mp 24131 24132 24152
intro 24153
mp 24123 3589 24154
intro 24155
gen 24156
mp 1150 3589 24157
intro 24158
dne 24159
mp 24112 3589 24160
intro 24161
gen 24162
mp 1153 24109 24163
intro 24164
dne 24165
gen 24166
gen 24167
mp 1214 24098 24168
intro 24169
imp 22180 1044
all 24171
* 5 1425
s 24173
+ 24174 1
= 24175 834
imp 24176 89
all 24177
imp 24178 89
+ 839 24173
= 133 24180
imp 24181 89
all 24182
imp 24183 89
imp 24184 89
imp 24179 24185
imp 24186 89
imp 375 24187
imp 957 24188
all 24189
all 24190
imp 24191 993
imp 24192 89
imp 24193 89
imp 824 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
all 24200
imp 24201 89
imp 24202 1033
imp 24203 89
imp 24204 89
all 24205
imp 24206 89
imp 24207 89
all 24208
imp 24209 89
imp 24210 89
all 24211
imp 24212 89
imp 429 24213
all 24214
imp 561 1197
all 24216
all 24217
imp 24218 89
all 24219
imp 24220 89
imp 24221 89
all 24222
imp 24223 89
imp 24215 24224
spec 1097 5 3589
spec 24225 199 24226
spec 1140 17 3589
spec 24213 1 24228
intro 24229
gen 24230
mp 24172 24227 24231
gen 24232
gen 24233
mp 1156 24170 24234
intro 24235
* 5 740
s 24237
+ 24238 1
= 24239 834
imp 24240 89
all 24241
imp 24242 89
+ 839 24237
= 133 24244
imp 24245 89
all 24246
imp 24247 89
imp 24248 89
imp 24243 24249
imp 24250 89
imp 375 24251
imp 733 24252
all 24253
all 24254
imp 24255 884
imp 24256 89
imp 24257 89
imp 824 24258
imp 24259 89
imp 24260 89
all 24261
imp 24262 89
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
all 24267
imp 24268 89
spec 942 5 3589
spec 24269 1 24270
imp 9400 974
all 24272
all 24273
imp 24274 9416
imp 24275 89
imp 24276 89
imp 824 24277
imp 24278 89
imp 24279 89
all 24280
imp 24281 89
imp 24282 89
all 24283
imp 24284 89
imp 24285 23917
imp 24286 89
imp 24287 89
all 24288
imp 24289 89
imp 24290 89
all 24291
imp 24292 89
imp 24293 89
all 24294
imp 24295 89
imp 1013 89
all 24297
spec 952 1 3589
spec 951 51 24299
imp 9453 24188
all 24301
all 24302
imp 24303 9469
imp 24304 89
imp 24305 89
imp 824 24306
imp 24307 89
imp 24308 89
all 24309
imp 24310 89
imp 24311 89
all 24312
imp 24313 89
= 17 9489
imp 24315 89
imp 1013 24316
imp 24317 89
imp 24318 89
imp 24314 24319
imp 24320 89
imp 24321 89
all 24322
imp 24323 89
imp 24324 89
all 24325
imp 24326 89
imp 24327 89
all 24328
imp 24329 89
+ 17 9433
* 24331 24331
+ 24332 17
= 24333 9436
imp 24334 89
imp 1013 24335
imp 24336 89
imp 24337 89
imp 24285 24338
imp 24339 89
imp 24340 89
all 24341
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
+ 17 1019
* 24347 24347
+ 24348 17
+ 51 24349
* 24350 24350
+ 24351 51
+ 1 24352
* 24353 24353
+ 24354 1
spec 24328 24355 3589
imp 1117 4022
imp 24357 89
imp 24358 89
imp 824 24359
imp 24360 89
imp 24361 89
all 24362
imp 24363 89
imp 24364 89
all 24365
imp 24366 89
imp 543 272
= 119 51
imp 24369 89
all 24370
imp 24371 89
imp 24372 197
imp 24373 89
imp 24368 24374
imp 24375 89
+ 5 1025
* 24377 24377
+ 24378 5
= 24379 1028
imp 24380 89
imp 24376 24381
imp 24382 89
imp 24383 89
imp 24367 24384
imp 24385 89
imp 24386 89
all 24387
imp 24388 89
spec 24344 5 3589
= 175 569
imp 24391 89
all 24392
imp 24393 89
imp 24394 24252
all 24395
all 24396
imp 24397 2965
imp 24398 89
imp 24399 89
imp 824 24400
imp 24401 89
imp 24402 89
all 24403
imp 24404 89
imp 24405 89
all 24406
imp 24407 89
= 24355 24355
imp 24409 89
imp 1013 24410
imp 24411 89
imp 24412 89
imp 24408 24413
imp 24414 89
spec 24387 1 3589
mp 24408 3589 3589
refl 24355
law 24418
mp 24409 24056 24419
intro 24420
mp 24412 24417 24421
intro 24422
mp 24415 24416 24423
intro 24424
mp 24389 24390 24425
intro 24426
mp 24346 24356 24427
intro 24428
mp 24330 3589 24429
intro 24430
gen 24431
mp 24298 24300 24432
intro 24433
dne 24434
mp 24296 3589 24435
intro 24436
gen 24437
mp 940 24271 24438
intro 24439
dne 24440
gen 24441
gen 24442
mp 1141 24236 24443
intro 24444
imp 24172 1154
imp 1096 24446
all 24447
imp 22416 1139
all 24449
imp 375 24210
imp 828 24451
all 24452
all 24453
imp 24454 89
all 24455
imp 24456 89
imp 24457 89
all 24458
imp 24459 89
imp 24450 24460
ind 1096
imp 22436 1041
imp 828 24463
all 24464
all 24465
imp 24466 89
all 24467
imp 24468 89
spec 24458 0 3589
imp 22459 1136
imp 828 24471
all 24472
all 24473
spec 24467 0 3589
mp 24474 24475 22495
intro 24476
mp 24469 24470 24477
intro 24478
intro 24479
mp 24461 24462 24480
imp 337 24213
spec 24482 1 3589
mp 22180 24483 22517
intro 24484
gen 24485
mp 1046 3589 24486
all 1201
imp 24488 89
imp 24489 89
all 24490
imp 24491 89
all 13762
imp 24493 89
imp 24494 89
all 24495
imp 24496 89
imp 1085 89
all 24498
imp 24499 89
imp 22615 24500
spec 24501 17 3589
mp 22611 24502 22621
all 23629
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
all 1323
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
all 2355
imp 24514 89
imp 24515 89
all 24516
imp 24517 89
imp 12369 1318
imp 1279 24519
all 24520
all 24521
imp 24522 89
all 24523
imp 24524 89
spec 24516 5 3589
spec 24523 1 3589
imp 9427 23917
imp 24528 89
imp 24529 89
all 24530
imp 24531 89
imp 24532 89
all 24533
imp 24534 89
imp 15491 24535
imp 13826 24536
imp 782 2350
imp 9453 24538
all 24539
spec 24540 5 3589
spec 24537 1 24541
mp 957 24542 3589
mp 578 24543 23145
intro 24544
mp 957 24545 23165
mp 3179 3589 24546
intro 24547
imp 24394 1296
all 24549
all 24550
imp 24551 2965
imp 24552 89
imp 24553 89
imp 824 24554
imp 24555 89
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
all 24560
imp 24561 89
= 118 24355
imp 24563 89
imp 1013 24564
imp 24565 89
imp 24566 89
imp 24562 24567
imp 24568 89
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
all 24573
imp 24574 89
= 175 1443
imp 24576 89
all 24577
imp 24578 89
imp 24579 1296
all 24580
all 24581
= 612 12393
imp 24583 89
all 24584
imp 24585 89
+ 12398 133
= 17 24587
imp 24588 89
all 24589
imp 24590 89
imp 24591 89
imp 24586 24592
imp 24593 89
imp 24594 89
imp 24582 24595
imp 24596 89
imp 24597 89
imp 824 24598
imp 24599 89
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
all 24604
imp 24605 89
+ 958 1019
* 24607 24607
+ 24608 958
+ 51 24609
* 24610 24610
+ 24611 51
+ 1 24612
* 24613 24613
+ 24614 1
= 17 24615
imp 24616 89
imp 1013 24617
imp 24618 89
imp 24619 89
imp 24606 24620
imp 24621 89
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
all 24626
imp 24627 89
subst 24628 133 1 23370 3589
subst 24575 569 5 23267 24629
mp 3179 3589 24630
intro 24631
mp 22948 24548 24632
intro 24633
dne 24634
intro 24635
intro 24636
gen 24637
gen 24638
mp 23628 24527 24639
intro 24640
mp 24525 24526 24641
intro 24642
intro 24643
mp 22714 24644 23392
intro 24645
mp 22710 24646 23400
intro 24647
mp 22717 24648 3589
mp 24518 3589 24649
intro 24650
gen 24651
mp 22719 3589 24652
intro 24653
dne 24654
mp 24513 3589 24655
intro 24656
gen 24657
mp 22722 22785 24658
intro 24659
dne 24660
mp 24508 3589 24661
intro 24662
gen 24663
mp 24329 24503 24664
intro 24665
dne 24666
mp 24497 3589 24667
intro 24668
gen 24669
mp 1091 3589 24670
intro 24671
dne 24672
mp 24492 3589 24673
intro 24674
gen 24675
mp 1094 24487 24676
intro 24677
dne 24678
intro 24679
intro 24680
gen 24681
mp 24448 24481 24682
gen 24683
mp 1098 24445 24684
intro 24685
imp 322 314
spec 212 5 3589
spec 24687 1 24688
mp 206 24689 3589
= 119 133
imp 24691 89
all 24692
imp 24693 89
imp 24694 422
imp 138 197
imp 24696 89
imp 24695 24697
imp 24698 89
imp 24699 89
all 24700
imp 24701 89
spec 24700 1 3589
intro 3589
mp 944 3589 24704
mp 123 3589 3589
intro 24706
dne 24707
intro 24708
mp 945 24705 24709
intro 24710
mp 948 24703 24711
intro 24712
mp 24702 3589 24713
intro 24714
gen 24715
mp 209 24690 24716
intro 24717
dne 24718
mp 951 3589 24719
intro 24720
+ 1 0
= 24722 5
imp 210 24723
= 0 0
imp 114 24725
imp 24726 89
imp 24724 24727
imp 24728 89
spec 949 0 3589
+ 5 0
= 24731 1
spec 220 1 3589
spec 219 5 24733
mp 210 24734 3589
mp 114 24735 3589
add0 1
law 24737
subst 24732 1 5 24736 24738
intro 24739
mp 24724 3589 24740
refl 0
law 24742
intro 24743
mp 24726 24741 24744
intro 24745
mp 24729 24730 24746
intro 24747
mp 951 3589 24748
intro 24749
mp 206 24721 24750
intro 24751
dne 24752
gen 24753
gen 24754
mp 953 24686 24755
intro 24756
= 715 909
imp 24758 89
all 24759
imp 24760 89
+ 914 118
= 17 24762
imp 24763 89
all 24764
imp 24765 89
imp 24766 89
imp 24761 24767
imp 24768 89
imp 24769 89
imp 903 24770
imp 24771 89
imp 24772 89
imp 824 24773
imp 24774 89
imp 24775 89
all 24776
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
imp 24781 89
all 24782
imp 24783 89
imp 941 24784
all 24785
* 5 562
s 24787
+ 24788 1
= 24789 834
imp 24790 89
all 24791
imp 24792 89
+ 839 24787
= 133 24794
imp 24795 89
all 24796
imp 24797 89
imp 24798 89
imp 24793 24799
imp 24800 89
imp 375 24801
imp 828 24802
all 24803
all 24804
imp 23455 89
imp 24805 24806
imp 24807 89
imp 24808 89
imp 824 24809
imp 24810 89
imp 24811 89
all 24812
imp 24813 89
imp 24814 89
all 24815
imp 24816 89
imp 24817 89
all 24818
imp 24819 89
ind 941
spec 24818 51 3589
spec 863 1 3589
mp 863 24822 24823
intro 24824
mp 24820 24821 24825
imp 1923 24252
all 24827
all 24828
* 3385 5
s 24830
= 715 24831
imp 24832 89
all 24833
imp 24834 89
* 1 24831
+ 24836 118
= 17 24837
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
imp 24835 24842
imp 24843 89
imp 24844 89
imp 24829 24845
imp 24846 89
imp 24847 89
imp 824 24848
imp 24849 89
imp 24850 89
all 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
* 1 17
spec 24857 24860 3589
imp 24397 2986
imp 24862 89
imp 24863 89
imp 824 24864
imp 24865 89
imp 24866 89
all 24867
imp 24868 89
imp 24869 89
all 24870
imp 24871 89
* 118 562
s 24873
+ 24874 1
= 24875 24831
imp 24876 89
all 24877
imp 24878 89
+ 24836 24873
= 17 24880
imp 24881 89
all 24882
imp 24883 89
imp 24884 89
imp 24879 24885
imp 24886 89
imp 24887 89
imp 24829 24888
imp 24889 89
imp 24890 89
imp 824 24891
imp 24892 89
imp 24893 89
all 24894
imp 24895 89
imp 24896 89
all 24897
imp 24898 89
imp 24872 24899
imp 733 1114
all 24901
all 24902
imp 24903 884
imp 24904 89
imp 24905 89
imp 824 24906
imp 24907 89
imp 24908 89
all 24909
imp 24910 89
imp 24911 89
all 24912
imp 24913 89
imp 900 1114
all 24915
all 24916
* 118 569
s 24918
+ 24919 1
= 24920 909
imp 24921 89
all 24922
imp 24923 89
+ 914 24918
= 17 24925
imp 24926 89
all 24927
imp 24928 89
imp 24929 89
imp 24924 24930
imp 24931 89
imp 24932 89
imp 24917 24933
imp 24934 89
imp 24935 89
imp 824 24936
imp 24937 89
imp 24938 89
all 24939
imp 24940 89
imp 24941 89
all 24942
imp 24943 89
imp 24914 24944
all 24945
spec 937 17 3589
spec 24946 5 24947
spec 24900 1 24948
mp 895 24949 3589
mp 934 24861 24950
intro 24951
mp 24859 3589 24952
intro 24953
gen 24954
mp 940 3589 24955
intro 24956
dne 24957
intro 24958
gen 24959
mp 24786 24826 24960
gen 24961
mp 943 24757 24962
intro 24963
* 133 562
s 24965
+ 24966 1
= 24967 24831
imp 24968 89
all 24969
imp 24970 89
+ 24836 24965
= 17 24972
imp 24973 89
all 24974
imp 24975 89
imp 24976 89
imp 24971 24977
imp 24978 89
imp 24979 89
imp 24829 24980
imp 24981 89
imp 24982 89
imp 824 24983
imp 24984 89
imp 24985 89
all 24986
imp 24987 89
imp 24988 89
all 24989
imp 24990 89
imp 2063 1114
all 24992
all 24993
* 414 569
s 24995
+ 24996 1
* 2571 5
s 24998
= 24997 24999
imp 25000 89
all 25001
imp 25002 89
* 1 24999
+ 25004 24995
= 17 25005
imp 25006 89
all 25007
imp 25008 89
imp 25009 89
imp 25003 25010
imp 25011 89
imp 25012 89
imp 24994 25013
imp 25014 89
imp 25015 89
imp 824 25016
imp 25017 89
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
all 25022
imp 25023 89
imp 1576 375
imp 2063 25025
all 25026
all 25027
imp 25028 89
imp 25012 25029
imp 25030 89
imp 25031 89
all 25032
imp 25033 89
imp 25034 89
all 25035
* 4329 5
s 25037
= 715 25038
imp 25039 89
all 25040
imp 25041 89
* 1 25038
+ 25043 118
= 17 25044
imp 25045 89
all 25046
imp 25047 89
imp 25048 89
imp 25042 25049
imp 25050 89
imp 1279 22711
all 25052
all 25053
imp 25054 89
imp 25051 25055
imp 25056 89
imp 25057 89
all 25058
imp 25059 89
imp 25060 89
all 25061
imp 25062 89
* 17 133
= 773 742
imp 25065 89
all 25066
imp 25067 89
imp 25068 89
imp 739 25069
imp 25070 89
imp 25071 375
imp 733 25072
all 25073
all 25074
imp 25075 89
imp 729 25076
imp 25077 89
imp 25078 89
all 25079
imp 25080 89
imp 25081 89
all 25082
imp 25083 89
all 25084
all 25085
spec 765 5 3589
spec 25086 1 25087
spec 763 333 25088
spec 25063 25064 25089
imp 1279 974
all 25091
all 25092
* 562 740
s 25094
+ 25095 1
= 25096 25038
imp 25097 89
all 25098
imp 25099 89
+ 25043 25094
= 17 25101
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
imp 25100 25106
imp 25107 89
imp 25108 89
imp 25093 25109
imp 25110 89
imp 25111 89
imp 824 25112
imp 25113 89
imp 25114 89
all 25115
imp 25116 89
imp 25117 89
all 25118
imp 25119 89
imp 2173 24188
all 25121
all 25122
* 569 773
s 25124
+ 25125 1
= 25126 14370
imp 25127 89
all 25128
imp 25129 89
+ 14375 25124
= 17 25131
imp 25132 89
all 25133
imp 25134 89
imp 25135 89
imp 25130 25136
imp 25137 89
imp 25138 89
imp 25123 25139
imp 25140 89
imp 25141 89
imp 824 25142
imp 25143 89
imp 25144 89
all 25145
imp 25146 89
imp 25147 89
all 25148
imp 25149 89
= 118 817
imp 25151 89
all 25152
imp 25153 89
imp 25154 89
imp 815 25155
imp 25156 89
= 414 966
imp 25158 89
all 25159
imp 25160 89
imp 25161 89
imp 965 25162
imp 25163 89
imp 12369 25164
imp 1279 25165
all 25166
all 25167
= 118 25101
imp 25169 89
all 25170
imp 25171 89
imp 25172 89
imp 25100 25173
imp 25174 89
imp 25175 89
imp 25168 25176
imp 25177 89
imp 25178 89
imp 25157 25179
imp 25180 89
imp 25181 89
all 25182
imp 25183 89
spec 25148 5 3589
spec 25182 1 3589
s 22250
= 809 25187
imp 25188 89
all 25189
imp 25190 89
* 1 25187
+ 25192 51
= 133 25193
imp 25194 89
all 25195
imp 25196 89
imp 25197 89
imp 25191 25198
imp 25199 89
= 266 896
imp 25201 89
all 25202
imp 25203 89
= 266 1919
imp 25205 89
all 25206
imp 25207 89
* 51 133
s 25209
= 7 25210
imp 25211 89
all 25212
imp 25213 89
* 1 25210
+ 25215 5
= 414 25216
imp 25217 89
all 25218
imp 25219 89
imp 25220 89
imp 25214 25221
imp 25222 89
imp 25223 1346
imp 25208 25224
spec 25027 0 3589
spec 25225 51 25226
spec 270 414 3589
mp 25204 25227 25228
mp 25200 25229 3589
mp 824 3589 25230
* 832 414
s 25232
= 1101 25233
imp 25234 89
all 25235
imp 25236 89
* 1 25233
+ 25238 1099
= 562 25239
imp 25240 89
all 25241
imp 25242 89
imp 25243 89
imp 25237 25244
imp 25245 89
= 13393 2059
imp 25247 89
all 25248
imp 25249 89
= 13398 1275
imp 25251 89
all 25252
imp 25253 89
* 1364 562
s 25255
= 7 25256
imp 25257 89
all 25258
imp 25259 89
* 1 25256
+ 25261 5
= 569 25262
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
imp 25260 25267
imp 25268 89
imp 25269 14736
imp 25254 25270
* 1 740
imp 749 1576
imp 2173 25273
all 25274
spec 25275 6 3589
spec 25271 25272 25276
imp 13406 13402
spec 181 6 3589
spec 25278 569 25279
mp 957 25280 3589
mp 25250 25277 25281
= 961 25256
imp 25283 89
all 25284
imp 25285 89
+ 25261 959
= 569 25287
imp 25288 89
all 25289
imp 25290 89
imp 25291 89
imp 25286 25292
imp 25293 89
imp 10783 25294
imp 13826 25295
= 24175 13338
imp 25297 89
all 25298
imp 25299 89
+ 13343 24173
= 740 25301
imp 25302 89
all 25303
imp 25304 89
imp 25305 89
imp 25300 25306
imp 25307 89
imp 749 25308
imp 9453 25309
all 25310
spec 25311 5 3589
spec 25296 1 25312
mp 957 25313 3589
all 25275
imp 2467 783
all 25316
all 25317
imp 674 10783
imp 2522 25319
imp 25318 25320
imp 3845 749
imp 2638 25322
all 25323
all 25324
imp 1576 749
imp 2173 25326
imp 25325 25327
all 25328
imp 11703 782
imp 561 25330
all 25331
all 25332
imp 578 782
imp 790 25334
imp 25333 25335
all 25336
all 25337
imp 14941 23081
imp 561 25339
all 25340
all 25341
imp 23092 3845
imp 790 25343
imp 25342 25344
all 25345
all 25346
all 25347
imp 14994 578
imp 561 25349
all 25350
all 25351
imp 797 11703
imp 790 25353
imp 25352 25354
all 25355
all 25356
all 25357
all 25358
= 1382 775
imp 25360 89
all 25361
imp 25362 89
imp 25363 89
imp 772 25364
imp 25365 89
imp 25366 578
imp 561 25367
all 25368
all 25369
= 1047 571
imp 25371 89
all 25372
imp 25373 89
imp 25374 89
imp 568 25375
imp 25376 89
imp 797 25377
imp 790 25378
imp 25370 25379
all 25380
all 25381
all 25382
all 25383
all 25384
spec 806 414 3589
spec 25385 133 25386
spec 25359 118 25387
spec 25348 17 25388
spec 25338 1919 25389
spec 25329 5 25390
spec 25321 1 25391
mp 25315 25392 3589
mp 2063 25393 3589
mp 375 25394 3589
mp 1576 25314 25395
mp 25246 25282 25396
intro 25397
mp 957 25398 23165
mp 1113 3589 25399
intro 25400
* 17 958
s 25402
+ 25403 1
* 15674 133
s 25405
= 25404 25406
imp 25407 89
all 25408
imp 25409 89
* 1 25406
+ 25411 25402
= 414 25412
imp 25413 89
all 25414
imp 25415 89
imp 25416 89
imp 25410 25417
imp 25418 89
* 5301 133
s 25420
= 961 25421
imp 25422 89
all 25423
imp 25424 89
* 1 25421
+ 25426 959
= 414 25427
imp 25428 89
all 25429
imp 25430 89
imp 25431 89
imp 25425 25432
imp 25433 89
= 4312 23269
imp 25435 89
all 25436
imp 25437 89
+ 23274 569
= 133 25439
imp 25440 89
all 25441
imp 25442 89
imp 25443 89
imp 25438 25444
imp 25445 89
= 5065 23296
imp 25447 89
all 25448
imp 25449 89
+ 23301 740
= 414 25451
imp 25452 89
all 25453
imp 25454 89
imp 25455 89
imp 25450 25456
imp 25457 89
imp 23321 10158
imp 25458 25459
spec 23351 562 23352
spec 25460 1 25461
* 2059 414
s 25463
= 4312 25464
imp 25465 89
all 25466
imp 25467 89
* 1 25464
+ 25469 569
= 562 25470
imp 25471 89
all 25472
imp 25473 89
imp 25474 89
imp 25468 25475
imp 25476 89
= 5065 2059
imp 25478 89
all 25479
imp 25480 89
= 5238 1275
imp 25482 89
all 25483
imp 25484 89
* 1275 562
s 25486
= 7 25487
imp 25488 89
all 25489
imp 25490 89
* 1 25487
+ 25492 5
= 569 25493
imp 25494 89
all 25495
imp 25496 89
imp 25497 89
imp 25491 25498
imp 25499 89
imp 25500 23321
imp 25485 25501
spec 25275 569 3589
spec 25502 562 25503
spec 92 1919 3589
mp 25481 25504 25505
mp 25477 25506 3589
mp 25446 25462 25507
mp 23282 25508 23369
subst 25434 562 1 25509 3589
subst 25419 569 5 23267 25510
mp 1113 3589 25511
intro 25512
mp 22948 25401 25513
intro 25514
dne 25515
intro 25516
intro 25517
gen 25518
gen 25519
mp 24994 3589 25520
mp 25012 25521 3589
intro 25522
mp 25015 25231 25523
intro 25524
mp 25018 25186 25525
intro 25526
mp 25184 25185 25527
intro 25528
intro 25529
mp 25028 3589 3589
intro 25531
intro 25532
mp 25030 3589 25533
intro 25534
dne 25535
mp 25028 25530 25536
intro 25537
mp 25012 3589 3589
intro 25539
intro 25540
mp 25030 3589 25541
intro 25542
dne 25543
mp 25012 25538 25544
intro 25545
mp 25031 25546 3589
mp 25150 3589 25547
intro 25548
gen 25549
mp 25033 3589 25550
intro 25551
dne 25552
mp 25120 3589 25553
intro 25554
gen 25555
mp 25036 25090 25556
intro 25557
dne 25558
intro 25559
mp 885 3589 9999
intro 25561
dne 25562
mp 729 25560 25563
intro 25564
mp 883 3589 3589
intro 25566
intro 25567
mp 885 3589 25568
intro 25569
dne 25570
mp 883 25565 25571
intro 25572
mp 886 3589 3589
intro 25574
intro 25575
mp 888 3589 25576
intro 25577
dne 25578
mp 886 25573 25579
intro 25580
mp 824 3589 3589
intro 25582
intro 25583
mp 888 3589 25584
intro 25585
dne 25586
mp 824 25581 25587
intro 25588
mp 889 25589 3589
mp 25024 3589 25590
intro 25591
gen 25592
mp 891 3589 25593
intro 25594
dne 25595
mp 24991 3589 25596
intro 25597
gen 25598
mp 894 3589 25599
intro 25600
dne 25601
intro 25602
gen 25603
gen 25604
gen 25605
mp 938 24964 25606
intro 25607
= 51 817
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
imp 815 25613
imp 25614 89
= 51 368
imp 25616 89
all 25617
imp 25618 89
imp 25619 89
imp 357 25620
imp 25621 89
* 5 133
s 25623
+ 25624 1
= 25625 834
imp 25626 89
all 25627
imp 25628 89
+ 839 25623
= 51 25630
imp 25631 89
all 25632
imp 25633 89
imp 25634 89
imp 25629 25635
imp 25636 89
imp 25622 25637
imp 828 25638
all 25639
all 25640
imp 25615 89
imp 25641 25642
imp 25643 89
imp 25644 89
imp 25615 25645
imp 25646 89
imp 25647 89
all 25648
imp 25649 89
spec 861 51 3589
* 51 51
s 25652
= 809 25653
imp 25654 89
all 25655
imp 25656 89
* 1 25653
+ 25658 51
= 51 25659
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
imp 25657 25664
imp 25665 89
* 174 51
s 25667
= 7 25668
imp 25669 89
all 25670
imp 25671 89
* 1 25668
+ 25673 5
= 51 25674
imp 25675 89
all 25676
imp 25677 89
imp 25678 89
imp 25672 25679
imp 25680 89
* 5 118
s 25682
+ 25683 1
* 832 51
s 25685
= 25684 25686
imp 25687 89
all 25688
imp 25689 89
* 1 25686
+ 25691 25682
= 51 25692
imp 25693 89
all 25694
imp 25695 89
imp 25696 89
imp 25690 25697
imp 25698 89
imp 25681 25699
imp 828 25700
all 25701
all 25702
imp 25666 89
imp 25703 25704
imp 25705 89
imp 25706 89
imp 25666 25707
imp 25708 89
spec 25648 51 3589
+ 808 0
= 25711 25653
spec 25655 0 3589
= 25711 1
+ 51 51
= 1 25653
= 25653 1
= 1 25715
= 25715 1
s 1014
= 25720 199
add0 51
law 25722
refl 25720
law 25724
subst 25721 1014 51 25723 25725
addS 51 0
law 25727
subst 25719 25720 808 25726 25728
refl 25715
law 25730
subst 25718 25715 808 25729 25731
= 25653 199
spec 56 51 3589
refl 25653
law 25735
subst 25733 25652 51 25734 25736
subst 25717 808 25715 25732 25737
subst 25716 25653 25715 25738 25736
+ 25715 0
add0 25715
law 25741
= 25711 24722
refl 25711
law 25744
subst 25743 808 25715 25732 25745
subst 25714 25740 25715 25742 25746
subst 25714 25715 25653 25739 25747
mp 25712 25713 25748
intro 25749
mp 25657 3589 25750
* 0 25653
+ 25752 51
= 51 25753
spec 25661 0 3589
= 1 25753
= 25753 1
+ 0 51
spec 3 51 3589
+ 1 51
= 25753 25760
= 25752 1
* 0 25715
spec 49 25715 3589
= 25752 48
refl 25752
law 25766
subst 25765 25653 25715 25738 25767
subst 25762 25763 0 25764 25768
refl 25753
law 25770
subst 25761 25752 0 25769 25771
subst 25757 25758 51 25759 25772
subst 25756 25753 51 25773 25771
mp 25754 25755 25774
intro 25775
mp 25663 25751 25776
intro 25777
mp 25666 3589 25778
mp 25703 3589 22495
mp 25666 25780 25778
intro 25781
mp 25706 25779 25782
intro 25783
mp 25709 25710 25784
intro 25785
mp 25650 25651 25786
intro 25787
gen 25788
mp 864 25608 25789
intro 25790
imp 15491 89
all 25792
spec 3622 5 3635
* 611 740
s 25795
= 7 25796
imp 25797 89
all 25798
imp 25799 89
* 1 25796
+ 25801 5
= 773 25802
imp 25803 89
all 25804
imp 25805 89
imp 25806 89
imp 25800 25807
imp 25808 89
= 7 434
imp 25810 89
all 25811
imp 25812 89
+ 1355 5
= 562 25814
imp 25815 89
all 25816
imp 25817 89
imp 25818 89
imp 25813 25819
imp 25820 89
* 611 562
s 25822
= 175 25823
imp 25824 89
all 25825
imp 25826 89
* 1 25823
+ 25828 17
= 569 25829
imp 25830 89
all 25831
imp 25832 89
imp 25833 89
imp 25827 25834
imp 25835 89
= 7 25823
imp 25837 89
all 25838
imp 25839 89
+ 25828 5
= 569 25841
imp 25842 89
all 25843
imp 25844 89
imp 25845 89
imp 25840 25846
imp 25847 89
imp 25848 110
imp 25836 25849
* 613 569
s 25851
= 175 25852
imp 25853 89
all 25854
imp 25855 89
* 1 25852
+ 25857 17
= 740 25858
imp 25859 89
all 25860
imp 25861 89
imp 25862 89
imp 25856 25863
imp 25864 89
= 7 25852
imp 25866 89
all 25867
imp 25868 89
+ 25857 5
= 740 25870
imp 25871 89
all 25872
imp 25873 89
imp 25874 89
imp 25869 25875
imp 25876 89
imp 25877 110
imp 25865 25878
all 25879
spec 13519 17 13540
spec 25880 1 25881
spec 25850 5 25882
= 715 133
imp 25884 89
all 25885
imp 25886 89
= 612 414
imp 25888 89
all 25889
imp 25890 89
imp 25809 25848
imp 25891 25892
imp 733 25322
all 25894
spec 25895 17 3589
spec 25893 1 25896
mp 25887 25897 3589
mp 15491 25898 3589
mp 25821 25883 25899
mp 1363 25900 3589
subst 25809 1 5 25901 3589
mp 15479 3589 25902
intro 25903
gen 25904
mp 25793 25794 25905
intro 25906
dne 25907
intro 25908
intro 25909
intro 25910
gen 25911
gen 25912
gen 25913
gen 25914
gen 25915
gen 25916
gen 25917
mp 807 25791 25918
intro 25919
imp 413 318
imp 279 25921
all 25922
+ 414 17
+ 25924 1
= 25925 5
imp 25926 89
all 25927
imp 25928 89
imp 25929 89
imp 25923 25930
imp 25931 89
imp 25932 89
imp 279 25933
imp 25934 89
imp 25935 89
all 25936
+ 562 118
+ 25938 1
= 25939 5
imp 25940 89
all 25941
imp 25942 89
imp 25943 89
imp 321 25944
imp 25945 89
imp 25946 89
imp 279 25947
imp 25948 89
imp 25949 89
all 25950
imp 25951 89
spec 331 119 3589
spec 25952 5 25953
imp 24394 14410
all 25955
all 25956
imp 25957 89
imp 2964 25958
imp 25959 89
imp 25960 89
all 25961
imp 25962 89
imp 25963 89
all 25964
imp 25965 89
imp 749 700
imp 733 25967
all 25968
all 25969
imp 25970 89
all 25971
= 10300 5
imp 25973 89
all 25974
imp 25975 89
= 8 414
imp 25977 89
all 25978
imp 25979 89
imp 25980 318
imp 279 25981
all 25982
= 10353 5
imp 25984 89
all 25985
imp 25986 89
imp 782 700
imp 24394 25988
all 25989
all 25990
imp 25991 89
all 25992
imp 25993 89
imp 25987 25994
imp 25983 25995
imp 279 25996
= 1496 5
imp 25998 89
all 25999
imp 26000 89
imp 3845 700
imp 561 26002
all 26003
all 26004
imp 26005 89
all 26006
imp 26007 89
imp 26001 26008
imp 321 26009
imp 279 26010
all 26011
= 8346 5
imp 26013 89
all 26014
imp 26015 89
imp 15048 700
imp 561 26017
all 26018
all 26019
imp 26020 89
all 26021
imp 26022 89
imp 26016 26023
imp 321 26024
imp 279 26025
all 26026
all 26027
spec 713 133 3589
spec 26028 118 26029
spec 26012 17 26030
spec 25997 1 26031
mp 279 26032 3589
mp 25923 26033 3589
= 10300 25924
imp 26035 89
all 26036
imp 26037 89
= 10353 25938
imp 26039 89
all 26040
imp 26041 89
imp 25943 25987
imp 26042 26043
= 1496 17
imp 26045 89
all 26046
imp 26047 89
imp 114 26001
imp 26048 26049
all 26050
+ 133 5
spec 131 133 3589
spec 26051 26052 26053
spec 26044 1 26054
= 26052 26052
spec 26036 5 3589
refl 26052
law 26058
mp 26056 26057 26059
intro 26060
mp 26038 26055 26061
mp 25929 26062 3589
mp 25976 26034 26063
imp 957 14423
all 26065
all 26066
imp 26067 89
imp 4021 26068
imp 26069 89
imp 26070 89
all 26071
imp 26072 89
imp 26073 89
all 26074
imp 26075 89
* 613 118
s 26077
= 612 26078
imp 26079 89
all 26080
imp 26081 89
* 1 26078
+ 26083 133
= 5 26084
imp 26085 89
all 26086
imp 26087 89
imp 26088 89
imp 26082 26089
imp 26090 89
= 133 1569
imp 26092 89
all 26093
imp 26094 89
imp 26095 89
imp 1567 26096
imp 26097 89
= 118 1569
imp 26099 89
all 26100
imp 26101 89
imp 26102 89
imp 1567 26103
imp 26104 89
imp 26098 26105
imp 24394 26106
all 26107
all 26108
imp 26109 89
imp 26091 26110
imp 26111 89
imp 26112 89
all 26113
imp 25980 466
imp 279 26115
all 26116
= 8 562
imp 26118 89
all 26119
imp 26120 89
imp 26121 547
imp 279 26122
all 26123
* 896 133
s 26125
= 175 26126
imp 26127 89
all 26128
imp 26129 89
* 1 26126
+ 26131 17
= 5 26132
imp 26133 89
all 26134
imp 26135 89
imp 26136 89
imp 26130 26137
imp 26138 89
= 414 571
imp 26140 89
all 26141
imp 26142 89
imp 26143 89
imp 568 26144
imp 26145 89
imp 26146 585
imp 957 26147
all 26148
all 26149
imp 26150 89
imp 26139 26151
imp 26152 89
imp 26153 89
all 26154
imp 26155 89
imp 314 26156
imp 26124 26157
imp 543 26158
imp 314 418
imp 279 26160
all 26161
= 5 1356
imp 26163 89
all 26164
imp 26165 89
imp 26166 89
imp 1354 26167
imp 26168 89
= 562 742
imp 26170 89
all 26171
imp 26172 89
imp 26173 89
imp 739 26174
imp 26175 89
= 118 742
imp 26177 89
all 26178
imp 26179 89
imp 26180 89
imp 739 26181
imp 26182 89
imp 26176 26183
imp 561 26184
all 26185
all 26186
imp 26187 89
imp 26169 26188
imp 26189 89
imp 26190 89
all 26191
imp 26192 89
imp 413 26193
imp 26162 26194
imp 409 26195
all 26196
spec 601 1 3589
spec 600 5 26198
spec 26197 118 26199
spec 26159 17 26200
mp 275 26201 3589
mp 26117 26202 3589
= 25939 17
imp 26204 89
all 26205
imp 26206 89
= 119 25938
imp 26208 89
all 26209
imp 26210 89
+ 569 133
= 134 26212
imp 26213 89
all 26214
imp 26215 89
+ 26212 1
= 26217 5
imp 26218 89
all 26219
imp 26220 89
imp 26221 685
imp 26216 26222
= 10300 17
imp 26224 89
all 26225
imp 26226 89
imp 114 25976
imp 26227 26228
all 26229
spec 131 17 3589
spec 26230 25924 26231
spec 26223 5 26232
+ 17 414
= 26234 25924
spec 26209 414 3589
+ 1 118
= 119 26237
spec 15 17 3589
spec 26238 414 26239
mp 26235 26236 26240
intro 26241
mp 26211 26233 26242
mp 26207 26243 3589
mp 123 26203 26244
imp 11703 375
imp 9400 26246
all 26247
all 26248
imp 26249 89
imp 4701 26250
imp 26251 89
imp 26252 89
all 26253
imp 26254 89
imp 26255 89
all 26256
imp 26257 89
spec 26256 1 3589
imp 782 26105
imp 24394 26260
all 26261
all 26262
imp 26263 89
imp 26091 26264
imp 26265 89
spec 26071 17 3589
mp 26091 3589 3589
= 414 10776
imp 26269 89
all 26270
imp 26271 89
imp 26272 89
imp 10775 26273
imp 26274 89
= 133 10776
imp 26276 89
all 26277
imp 26278 89
imp 26279 89
imp 10775 26280
imp 26281 89
imp 26275 26282
imp 2367 26283
= 414 742
imp 26285 89
all 26286
imp 26287 89
imp 26288 89
imp 739 26289
imp 26290 89
imp 26176 26291
imp 9400 26292
all 26293
spec 26294 5 3589
spec 26284 1 26295
mp 24394 26296 3589
= 7 3269
imp 26298 89
all 26299
imp 26300 89
+ 3274 5
= 958 26302
imp 26303 89
all 26304
imp 26305 89
imp 26306 89
imp 26301 26307
imp 26308 89
imp 26309 26275
imp 2367 26310
imp 11703 26176
imp 9400 26312
all 26313
spec 26314 5 3589
spec 26311 1 26315
mp 24394 26316 3589
mp 782 26317 3589
mp 26098 26297 26318
intro 26319
intro 26320
gen 26321
gen 26322
mp 26263 26268 26323
intro 26324
mp 26266 26267 26325
intro 26326
mp 26073 26259 26327
intro 26328
intro 26329
mp 26109 3589 3589
intro 26331
intro 26332
mp 26111 3589 26333
intro 26334
dne 26335
mp 26109 26330 26336
intro 26337
intro 26268
intro 26339
mp 26111 3589 26340
intro 26341
dne 26342
mp 26091 26338 26343
intro 26344
mp 26112 26345 3589
mp 26258 3589 26346
intro 26347
gen 26348
mp 26114 26245 26349
intro 26350
dne 26351
mp 26076 3589 26352
intro 26353
gen 26354
mp 25972 26064 26355
intro 26356
dne 26357
intro 26358
mp 25929 3589 3589
intro 26360
intro 26361
mp 25931 3589 26362
intro 26363
dne 26364
mp 25929 26359 26365
intro 26366
mp 25923 3589 3589
intro 26368
intro 26369
mp 25931 3589 26370
intro 26371
dne 26372
mp 25923 26367 26373
intro 26374
mp 25932 3589 3589
intro 26376
intro 26377
mp 25934 3589 26378
intro 26379
dne 26380
mp 25932 26375 26381
intro 26382
mp 279 3589 3589
intro 26384
intro 26385
mp 25934 3589 26386
intro 26387
dne 26388
mp 279 26383 26389
intro 26390
mp 25935 26391 3589
mp 25966 3589 26392
intro 26393
gen 26394
mp 25937 25954 26395
intro 26396
dne 26397
gen 26398
gen 26399
gen 26400
gen 26401
mp 766 25920 26402
intro 26403
= 175 133
imp 26405 89
all 26406
imp 26407 89
imp 749 26105
imp 26408 26409
all 26410
all 26411
imp 26412 89
all 26413
imp 26414 89
imp 314 26415
all 26416
= 25 17
imp 26418 89
all 26419
imp 26420 89
spec 26416 5 3589
spec 92 5 3589
mp 26421 26422 26423
intro 26424
= 175 611
imp 26426 89
all 26427
imp 26428 89
imp 26429 26409
all 26430
all 26431
imp 26432 89
all 26433
imp 26434 89
imp 473 26435
imp 26416 26436
all 26437
imp 828 701
all 26439
all 26440
imp 26441 89
all 26442
imp 26443 89
imp 22473 26444
ind 26416
imp 1576 22436
imp 828 26447
all 26448
all 26449
spec 26442 0 3589
mp 26450 26451 22495
intro 26452
intro 26453
mp 26445 26446 26454
mp 314 3589 3589
imp 782 585
imp 1145 26457
all 26458
all 26459
imp 26460 89
all 26461
imp 26462 89
imp 3845 26183
imp 900 26464
all 26465
all 26466
imp 26467 89
all 26468
imp 26469 89
= 175 14951
imp 26471 89
all 26472
imp 26473 89
+ 14956 17
= 5 26475
imp 26476 89
all 26477
imp 26478 89
imp 26479 89
imp 26474 26480
imp 26481 89
imp 26291 26183
imp 733 26483
all 26484
all 26485
imp 26486 89
imp 26482 26487
imp 26488 89
imp 26489 89
all 26490
imp 25980 1939
imp 279 26492
all 26493
= 175 18841
imp 26495 89
all 26496
imp 26497 89
+ 18846 17
= 5 26499
imp 26500 89
all 26501
imp 26502 89
imp 26503 89
imp 26498 26504
imp 26505 89
= 562 775
imp 26507 89
all 26508
imp 26509 89
imp 26510 89
imp 772 26511
imp 26512 89
= 118 775
imp 26514 89
all 26515
imp 26516 89
imp 26517 89
imp 772 26518
imp 26519 89
imp 26513 26520
imp 24394 26521
all 26522
all 26523
imp 26524 89
imp 26506 26525
imp 26526 89
imp 26527 89
all 26528
imp 26529 89
imp 25980 26530
imp 26494 26531
imp 22269 26532
imp 314 1669
imp 279 26534
all 26535
= 5 15472
imp 26537 89
all 26538
imp 26539 89
imp 26540 89
imp 15470 26541
imp 26542 89
= 569 3838
imp 26544 89
all 26545
imp 26546 89
imp 26547 89
imp 3836 26548
imp 26549 89
= 118 3838
imp 26551 89
all 26552
imp 26553 89
imp 26554 89
imp 3836 26555
imp 26556 89
imp 26550 26557
imp 561 26558
all 26559
all 26560
imp 26561 89
imp 26543 26562
imp 26563 89
imp 26564 89
all 26565
imp 26566 89
imp 26121 26567
imp 26536 26568
imp 22273 26569
all 26570
imp 18223 585
imp 561 26572
all 26573
all 26574
imp 26575 89
imp 557 26576
imp 26577 89
imp 26578 89
all 26579
imp 26580 89
imp 314 26581
imp 550 26582
imp 543 26583
all 26584
all 26585
spec 601 5 3589
spec 26586 118 26587
spec 26571 17 26588
spec 26533 1 26589
mp 409 26590 3589
= 8 569
imp 26592 89
all 26593
imp 26594 89
imp 26595 1939
imp 279 26596
spec 26597 1 3589
mp 279 26598 3589
= 134 562
imp 26600 89
all 26601
imp 26602 89
= 25 414
imp 26604 89
all 26605
imp 26606 89
imp 25976 114
imp 26607 26608
spec 130 118 22215
spec 26609 414 26610
mp 413 26611 3589
mp 26603 26612 3589
mp 26121 26599 26613
intro 26614
intro 26615
gen 26616
mp 421 26591 26617
= 1496 133
imp 26619 89
all 26620
imp 26621 89
imp 26016 114
imp 23151 26623
spec 130 562 22215
spec 26624 118 26625
= 8 740
imp 26627 89
all 26628
imp 26629 89
imp 3617 26630
= 8 773
imp 26632 89
all 26633
imp 26634 89
imp 782 26635
all 26636
= 8 958
imp 26638 89
all 26639
imp 26640 89
imp 3629 26641
all 26642
all 26643
spec 606 562 3589
spec 26644 414 26645
spec 26637 17 26646
spec 26631 1 26647
mp 10783 26648 3589
mp 26595 26626 26649
mp 26622 26650 3589
mp 413 26618 26651
imp 11703 26520
imp 1923 26653
all 26654
all 26655
imp 26656 89
all 26657
imp 26658 89
spec 26657 1 3589
= 5 414
imp 26661 89
= 715 569
imp 26663 89
all 26664
imp 26665 89
= 562 13508
imp 26667 89
all 26668
imp 26669 89
imp 26670 89
imp 13507 26671
imp 26672 89
= 133 13508
imp 26674 89
all 26675
imp 26676 89
imp 26677 89
imp 13507 26678
imp 26679 89
imp 26673 26680
imp 26666 26681
= 414 3838
imp 26683 89
all 26684
imp 26685 89
imp 26686 89
imp 3836 26687
imp 26688 89
imp 26550 26689
imp 957 26690
all 26691
spec 26692 5 3589
spec 26682 1 26693
mp 733 26694 3589
imp 23032 26673
imp 26666 26696
imp 14941 26550
imp 957 26698
all 26699
spec 26700 5 3589
spec 26697 1 26701
mp 733 26702 3589
mp 3845 26703 3589
mp 26291 26695 26704
intro 26705
= 25 562
imp 26707 89
all 26708
imp 26709 89
spec 23153 414 23154
spec 23160 414 23161
mp 900 26712 3589
mp 26710 26711 26713
mp 26662 26714 3589
mp 733 26706 26715
mp 26183 3589 26716
intro 26717
= 175 13419
imp 26719 89
all 26720
imp 26721 89
+ 13424 17
= 133 26723
imp 26724 89
all 26725
imp 26726 89
imp 26727 89
imp 26722 26728
imp 26729 89
subst 5712 5 414 3589 23266
= 133 19051
imp 26732 89
all 26733
imp 26734 89
imp 26735 89
imp 19049 26736
imp 26737 89
= 612 3769
imp 26739 89
all 26740
imp 26741 89
+ 3774 133
= 958 26743
imp 26744 89
all 26745
imp 26746 89
imp 26747 89
imp 26742 26748
imp 26749 89
= 3248 3996
imp 26751 89
all 26752
imp 26753 89
+ 4001 414
= 1425 26755
imp 26756 89
all 26757
imp 26758 89
imp 26759 89
imp 26754 26760
imp 26761 89
= 7 3996
imp 26763 89
all 26764
imp 26765 89
+ 4001 5
= 1425 26767
imp 26768 89
all 26769
imp 26770 89
imp 26771 89
imp 26766 26772
imp 26773 89
imp 26774 9797
imp 26762 26775
= 175 4673
imp 26777 89
all 26778
imp 26779 89
+ 4678 17
= 1047 26781
imp 26782 89
all 26783
imp 26784 89
imp 26785 89
imp 26780 26786
imp 26787 89
= 7 4673
imp 26789 89
all 26790
imp 26791 89
+ 4678 5
= 1047 26793
imp 26794 89
all 26795
imp 26796 89
imp 26797 89
imp 26792 26798
imp 26799 89
imp 26800 110
imp 26788 26801
all 26802
spec 9936 414 9957
spec 26803 118 26804
spec 26776 1 26805
mp 26750 26806 3589
mp 13043 26807 3589
subst 26738 118 1 26808 3589
intro 26809
refl 414
law 26811
subst 1670 414 5 26731 26812
subst 23258 5 414 26813 3589
mp 13043 26810 26814
subst 26730 414 5 26731 26815
mp 26183 3589 26816
intro 26817
mp 26662 26718 26818
intro 26819
dne 26820
intro 26821
intro 26822
gen 26823
gen 26824
mp 26467 26660 26825
intro 26826
intro 26827
mp 26486 3589 3589
intro 26829
intro 26830
mp 26488 3589 26831
intro 26832
dne 26833
mp 26486 26828 26834
intro 26835
mp 26482 3589 3589
intro 26837
intro 26838
mp 26488 3589 26839
intro 26840
dne 26841
mp 26482 26836 26842
intro 26843
mp 26489 26844 3589
mp 26659 3589 26845
intro 26846
gen 26847
mp 26491 26652 26848
intro 26849
dne 26850
mp 26470 3589 26851
intro 26852
gen 26853
mp 11005 11022 26854
intro 26855
dne 26856
mp 26463 3589 26857
intro 26858
gen 26859
mp 26414 26456 26860
intro 26861
dne 26862
intro 26863
imp 192 114
imp 22510 26865
spec 130 199 22215
spec 26866 17 26867
spec 108 1 3589
mp 108 26868 26869
mp 473 26870 3589
mp 314 26864 26871
intro 26872
intro 26873
gen 26874
mp 26438 26455 26875
mp 26417 26425 26876
intro 26877
intro 26878
intro 26879
gen 26880
gen 26881
gen 26882
gen 26883
mp 714 26404 26884
intro 26885
+ 520 5
= 26887 414
imp 26888 89
all 26889
imp 26890 89
imp 26891 89
imp 666 26892
imp 26893 89
+ 520 17
= 26895 414
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
imp 510 26900
imp 26901 89
= 715 14951
imp 26903 89
all 26904
imp 26905 89
* 14951 1
+ 26907 118
= 26908 562
imp 26909 89
all 26910
imp 26911 89
imp 26912 89
imp 26906 26913
imp 26914 89
+ 26907 5
= 26916 562
imp 26917 89
all 26918
imp 26919 89
imp 26920 89
imp 14955 26921
imp 26922 89
imp 26923 257
imp 26915 26924
* 18841 1
+ 26926 17
= 26927 569
imp 26928 89
all 26929
imp 26930 89
imp 26931 89
imp 26498 26932
imp 26933 89
+ 26926 5
= 26935 569
imp 26936 89
all 26937
imp 26938 89
imp 26939 89
imp 18845 26940
imp 26941 89
imp 26942 110
imp 26934 26943
all 26944
= 637 740
imp 26946 89
all 26947
imp 26948 89
imp 26949 89
imp 636 26950
imp 26951 89
= 339 740
imp 26953 89
all 26954
imp 26955 89
imp 26956 89
imp 337 26957
imp 26958 89
imp 26959 110
imp 26952 26960
all 26961
all 26962
spec 656 133 3589
spec 26963 352 26964
spec 26945 5 26965
spec 26925 1 26966
imp 14964 26923
* 564 1
+ 26969 5
= 26970 569
imp 26971 89
all 26972
imp 26973 89
imp 26974 89
imp 568 26975
imp 26976 89
imp 578 26977
all 26978
= 740 368
imp 26980 89
all 26981
imp 26982 89
imp 26983 89
imp 357 26984
imp 26985 89
= 359 740
imp 26987 89
all 26988
imp 26989 89
imp 26990 89
imp 357 26991
imp 26992 89
imp 26986 26993
all 26994
all 26995
spec 661 133 3589
spec 26996 118 26997
spec 26979 17 26998
spec 26968 5 26999
mp 519 27000 3589
mp 26902 26967 27001
spec 26968 1 26999
mp 674 27003 3589
mp 26894 27002 27004
intro 27005
intro 27006
gen 27007
gen 27008
gen 27009
gen 27010
gen 27011
mp 681 26886 27012
intro 27013
mp 357 3589 3589
intro 27015
intro 27016
mp 374 3589 27017
intro 27018
dne 27019
mp 357 3589 27020
mp 372 3589 3589
intro 27022
intro 27023
mp 374 3589 27024
intro 27025
dne 27026
spec 26897 1 3589
* 478 5
+ 27029 17
= 27030 1
refl 133
law 27032
subst 1940 133 368 3589 27033
= 27030 42
= 520 511
spec 66 353 3589
spec 27036 1 27037
refl 359
law 27039
subst 27035 358 367 27038 27040
subst 27031 368 133 27034 27041
mp 360 27028 27042
intro 27043
mp 26899 3589 27044
intro 27045
gen 27046
mp 371 27027 27047
intro 27048
dne 27049
mp 363 27021 27050
intro 27051
intro 27052
gen 27053
gen 27054
gen 27055
gen 27056
mp 662 27014 27057
intro 27058
imp 623 89
all 27060
+ 618 17
= 619 27062
+ 1 133
= 27064 26237
imp 27065 10669
+ 1 414
= 27067 13
imp 27068 9796
all 27069
spec 46 118 3589
spec 27070 17 27071
spec 27066 618 27072
+ 2415 133
= 27074 1
+ 3878 118
+ 2415 118
= 27076 27077
= 1 5
imp 314 257
imp 127 27080
spec 220 5 3589
spec 27081 1 27082
= 715 613
imp 27084 89
all 27085
imp 27086 89
= 612 896
imp 27088 89
all 27089
imp 27090 89
+ 2950 118
= 27092 562
+ 3878 133
= 27094 562
imp 27095 210
imp 27093 27096
imp 27091 27097
= 3248 1919
imp 27099 89
all 27100
imp 27101 89
+ 978 133
= 27103 569
+ 4557 414
= 27105 569
imp 27106 210
imp 27104 27107
imp 27102 27108
all 27109
= 4174 2059
imp 27111 89
all 27112
imp 27113 89
+ 4687 414
= 27115 740
+ 4752 17
= 27117 740
imp 27118 210
imp 27116 27119
imp 27114 27120
all 27121
all 27122
+ 4884 118
= 27124 773
+ 4949 17
= 27126 773
imp 27127 210
imp 27125 27128
imp 11205 27129
all 27130
all 27131
all 27132
= 619 958
= 622 958
imp 27135 210
imp 27134 27136
imp 617 27137
all 27138
all 27139
all 27140
all 27141
spec 631 414 3589
spec 27142 133 27143
spec 27133 17 27144
spec 27123 118 27145
spec 27110 1 27146
spec 27098 5 27147
mp 27087 27148 3589
mp 623 27149 3589
mp 620 27150 3589
mp 114 27083 27151
= 3248 896
imp 27153 89
all 27154
imp 27155 89
= 27074 562
= 27076 562
imp 27158 314
imp 27157 27159
imp 27156 27160
= 4174 1919
imp 27162 89
all 27163
imp 27164 89
+ 978 414
= 27166 569
+ 4557 133
= 27168 569
imp 27169 210
imp 27167 27170
imp 27165 27171
all 27172
= 4312 2059
imp 27174 89
all 27175
imp 27176 89
+ 4687 562
= 27178 740
imp 27179 27119
imp 27177 27180
all 27181
all 27182
spec 27133 118 27144
spec 27183 17 27184
spec 27173 5 27185
spec 27161 1 27186
mp 617 27187 3589
mp 620 27188 3589
mp 623 27189 3589
mp 210 27152 27190
subst 5712 5 1 27191 23266
refl 1
law 27193
subst 27079 1 5 27192 27194
refl 27062
law 27196
subst 27078 5 1 27195 27197
= 1 27092
refl 622
law 27200
subst 27199 622 414 3589 27201
subst 3085 622 27062 27198 27202
subst 27075 414 27062 27203 3589
mp 27063 27073 27204
mp 10633 3589 27205
intro 27206
gen 27207
mp 27061 3589 27208
intro 27209
dne 27210
mp 37 3589 27211
intro 27212
gen 27213
mp 640 3589 27214
intro 27215
dne 27216
intro 27217
mp 648 3589 3589
intro 27219
intro 27220
mp 650 3589 27221
intro 27222
dne 27223
mp 648 27218 27224
intro 27225
mp 337 3589 3589
intro 27227
intro 27228
mp 650 3589 27229
intro 27230
dne 27231
mp 337 27226 27232
intro 27233
mp 651 27234 3589
intro 27235
mp 641 3589 3589
intro 27237
intro 27238
mp 643 3589 27239
intro 27240
dne 27241
mp 641 27236 27242
intro 27243
mp 636 3589 3589
intro 27245
intro 27246
mp 643 3589 27247
intro 27248
dne 27249
mp 636 27244 27250
intro 27251
mp 644 27252 3589
intro 27253
intro 27254
gen 27255
gen 27256
gen 27257
gen 27258
mp 657 27059 27259
intro 27260
s 27074
+ 27262 1
= 27263 27074
imp 27264 89
all 27265
imp 27266 89
spec 187 619 3589
+ 27092 1
= 27269 27074
imp 27270 89
all 27271
imp 27272 89
= 27263 27092
imp 27274 89
all 27275
imp 27276 89
+ 12442 414
s 27278
+ 27279 1
+ 13831 133
= 27280 27281
imp 27282 89
all 27283
imp 27284 89
+ 27281 1
= 27286 5
imp 27287 89
all 27288
imp 27289 89
= 27280 5
imp 27291 89
all 27292
imp 27293 89
imp 27290 27294
imp 27285 27295
+ 9748 562
s 27297
+ 27298 1
= 27299 17
imp 27300 89
all 27301
imp 27302 89
= 27299 5
imp 27304 89
all 27305
imp 27306 89
imp 114 27307
imp 27303 27308
all 27309
s 619
spec 131 27311 3589
spec 27310 622 27312
spec 27296 619 27313
+ 2415 613
+ 27315 1
= 27316 27092
imp 27317 89
all 27318
imp 27319 89
= 27263 27315
imp 27321 89
all 27322
imp 27323 89
+ 12442 896
= 27280 27325
imp 27326 89
all 27327
imp 27328 89
+ 27325 1
= 27330 5
imp 27331 89
all 27332
imp 27333 89
imp 27334 27294
imp 27329 27335
+ 618 611
spec 27310 27337 27312
spec 27336 622 27338
+ 2415 611
+ 27340 1
= 27341 27315
imp 27342 89
all 27343
imp 27344 89
= 27263 27340
imp 27346 89
all 27347
imp 27348 89
+ 12442 613
= 27280 27350
imp 27351 89
all 27352
imp 27353 89
+ 27350 1
= 27355 5
imp 27356 89
all 27357
imp 27358 89
imp 27359 27294
imp 27354 27360
+ 618 333
spec 27310 27362 27312
spec 27361 27337 27363
= 27311 27362
= 27262 1
imp 27366 27294
spec 116 27311 3589
spec 27367 27362 27368
= 1 27340
addS 618 118
law 27371
refl 27362
law 27373
subst 27370 27362 27311 27372 27374
mp 27365 27369 27375
mp 27349 27364 27376
+ 2415 1
= 27378 2415
imp 27379 89
all 27380
imp 27381 89
+ 12442 1
= 27383 12442
imp 27384 89
all 27385
imp 27386 89
+ 12442 5
= 27355 27388
imp 27389 89
all 27390
imp 27391 89
imp 23726 27392
imp 27387 27393
+ 9748 1
= 27395 9748
imp 27396 89
all 27397
imp 27398 89
+ 9748 17
+ 27400 1
+ 9748 5
= 27401 27402
imp 27403 89
all 27404
imp 27405 89
imp 114 27406
imp 27399 27407
all 27408
+ 25463 1
= 27410 118
imp 27411 89
all 27412
imp 27413 89
+ 25463 17
+ 27415 1
= 27416 141
imp 27417 89
all 27418
imp 27419 89
imp 114 27420
imp 27414 27421
all 27422
all 27423
spec 150 618 3589
spec 27424 618 27425
spec 27409 333 27426
spec 27394 611 27427
spec 92 618 3589
mp 27382 27428 27429
mp 617 27430 3589
mp 27345 27377 27431
mp 27324 27339 27432
+ 2950 1
= 27434 27092
imp 27435 89
all 27436
imp 27437 89
= 27316 2950
imp 27439 89
all 27440
imp 27441 89
= 27330 13831
imp 27443 89
all 27444
imp 27445 89
+ 13831 1
= 27447 5
imp 27448 89
all 27449
imp 27450 89
imp 27451 27334
imp 27446 27452
+ 9748 1919
+ 27454 1
= 27455 17
imp 27456 89
all 27457
imp 27458 89
= 27455 5
imp 27460 89
all 27461
imp 27462 89
imp 114 27463
imp 27459 27464
all 27465
spec 131 27337 3589
spec 27466 621 27467
spec 27453 622 27468
* 613 174
+ 27470 1
= 27471 2950
imp 27472 89
all 27473
imp 27474 89
= 27316 27470
imp 27476 89
all 27477
imp 27478 89
* 896 333
= 27330 27480
imp 27481 89
all 27482
imp 27483 89
+ 27480 1
= 27485 5
imp 27486 89
all 27487
imp 27488 89
imp 27489 27334
imp 27484 27490
* 611 6
spec 27466 27492 27467
spec 27491 621 27493
= 27337 27492
= 27315 1
imp 27496 27334
spec 116 27337 3589
spec 27497 27492 27498
= 1 27470
mulS 611 5
law 27501
refl 27492
law 27503
subst 27500 27492 27337 27502 27504
mp 27495 27499 27505
mp 27479 27494 27506
= 3248 613
imp 27508 89
all 27509
imp 27510 89
= 4174 896
imp 27512 89
all 27513
imp 27514 89
= 27485 978
imp 27516 89
all 27517
imp 27518 89
imp 13406 27519
imp 27515 27520
= 4312 1919
imp 27522 89
all 27523
imp 27524 89
+ 9668 1
= 27526 4687
imp 27527 89
all 27528
imp 27529 89
imp 114 27530
imp 27525 27531
all 27532
= 5065 118
imp 27534 89
all 27535
imp 27536 89
+ 10829 1
= 27538 154
imp 27539 89
all 27540
imp 27541 89
imp 114 27542
imp 27537 27543
all 27544
all 27545
spec 163 611 3589
spec 27546 611 27547
spec 27533 6 27548
spec 27521 1 27549
spec 92 611 3589
mp 27511 27550 27551
mp 192 27552 3589
mp 27475 27507 27553
mp 27442 27469 27554
= 622 622
spec 27436 17 3589
mp 27556 27557 27201
intro 27558
mp 27438 27555 27559
mp 27320 27433 27560
mp 27277 27314 27561
= 622 619
= 27092 1
imp 27564 27290
spec 116 622 3589
spec 27565 619 27566
= 1 27074
refl 619
law 27569
subst 27568 619 414 3589 27570
subst 27564 414 619 27571 3589
mp 27563 27567 27572
mp 27273 27562 27573
mp 27267 27268 27574
intro 27575
imp 210 89
spec 609 1 3589
spec 608 5 27578
mp 27577 27579 3589
mp 192 27576 27580
intro 27581
dne 27582
intro 27583
intro 27584
intro 27585
gen 27586
gen 27587
gen 27588
gen 27589
gen 27590
gen 27591
mp 632 27261 27592
intro 27593
imp 27079 89
spec 216 1 3589
spec 215 5 27596
mp 210 27597 24690
imp 257 127
spec 116 5 3589
spec 27599 1 27600
subst 27079 1 5 3589 27194
mp 110 27601 27602
mp 114 3589 27603
intro 27604
mp 27595 27598 27605
intro 27606
gen 27607
gen 27608
mp 610 27594 27609
intro 27610
+ 5 367
= 27612 133
spec 26605 367 3589
* 5 478
+ 17 27615
= 27616 1
= 25 42
spec 15 5 3589
spec 27618 367 27619
subst 27617 368 133 27034 27620
mp 27613 27614 27621
intro 27622
mp 26607 3589 27623
intro 27624
gen 27625
mp 371 27027 27626
intro 27627
dne 27628
intro 27629
gen 27630
gen 27631
gen 27632
gen 27633
mp 607 27611 27634
intro 27635
= 7 133
imp 27637 89
all 27638
imp 27639 89
* 15550 1
* 14951 17
s 27642
= 27641 27643
imp 27644 89
all 27645
imp 27646 89
imp 27640 27647
all 27648
imp 27649 89
all 27650
imp 210 418
imp 279 27652
all 27653
* 13546 1
* 10758 17
s 27656
= 27655 27657
imp 27658 89
all 27659
imp 27660 89
imp 473 27661
all 27662
imp 27663 89
all 27664
imp 27665 89
imp 27654 27666
imp 409 27667
spec 492 17 3589
spec 27668 5 27669
mp 543 27670 3589
mp 550 27671 3589
+ 14956 118
= 5 27673
imp 27674 89
all 27675
imp 27676 89
imp 27677 89
imp 26906 27678
imp 27679 89
imp 749 26183
imp 733 27681
all 27682
all 27683
imp 27684 89
imp 27680 27685
imp 27686 89
imp 27687 89
all 27688
imp 27689 89
s 27029
* 477 414
+ 27692 17
* 27691 27693
+ 414 27694
= 27695 512
imp 27696 89
all 27697
imp 27698 89
imp 27699 89
imp 510 27700
imp 27701 89
* 18841 118
s 27703
* 18840 569
+ 27705 133
* 27704 27706
+ 569 27707
= 27708 571
imp 27709 89
all 27710
imp 27711 89
imp 27712 89
imp 568 27713
imp 27714 89
imp 578 27715
imp 561 27716
all 27717
all 27718
imp 27719 89
imp 27702 27720
imp 27721 89
s 358
* 352 133
+ 27724 5
* 27723 27725
+ 133 27726
spec 27688 27727 3589
= 25 477
imp 27729 89
all 27730
imp 27731 89
imp 127 23159
spec 181 5 3589
spec 27733 352 27734
= 134 477
imp 27736 89
all 27737
imp 27738 89
= 25 133
imp 27740 89
all 27741
imp 27742 89
= 119 414
imp 27744 89
all 27745
imp 27746 89
imp 25976 127
imp 27747 27748
= 134 17
imp 27750 89
all 27751
imp 27752 89
imp 114 685
imp 27753 27754
all 27755
spec 131 5 3589
spec 27756 118 27757
spec 27749 352 27758
mp 27743 27759 3589
+ 25209 1
= 27761 477
imp 27762 89
all 27763
imp 27764 89
= 134 25209
imp 27766 89
all 27767
imp 27768 89
= 10300 2690
imp 27770 89
all 27771
imp 27772 89
+ 2690 1
= 27774 5
imp 27775 89
all 27776
imp 27777 89
imp 27778 25976
imp 27773 27779
= 10353 17
imp 27781 89
all 27782
imp 27783 89
imp 114 25987
imp 27784 27785
all 27786
spec 131 118 3589
spec 27787 22250 27788
spec 27780 352 27789
= 118 22250
imp 9797 25976
spec 116 118 3589
spec 27792 22250 27793
= 1 25209
spec 56 118 3589
refl 22250
law 27797
subst 27795 22250 118 27796 27798
mp 27791 27794 27799
mp 27769 27790 27800
= 134 133
imp 27802 89
all 27803
imp 27804 89
= 266 333
imp 27806 89
all 27807
imp 27808 89
= 266 611
imp 27810 89
all 27811
imp 27812 89
= 27774 618
imp 27814 89
all 27815
imp 27816 89
imp 25976 27817
imp 27813 27818
= 266 613
imp 27820 89
all 27821
imp 27822 89
= 22208 2950
imp 27824 89
all 27825
imp 27826 89
imp 114 27827
imp 27823 27828
all 27829
spec 22300 174 22301
spec 27830 118 27831
spec 27819 118 27832
spec 270 17 3589
mp 27809 27833 27834
spec 92 118 3589
mp 27805 27835 27836
mp 27765 27801 27837
mp 27739 27760 27838
mp 27732 27735 27839
mp 510 3589 27840
* 1 27725
+ 27842 133
* 27843 353
+ 27844 5
= 27727 27845
spec 27697 27843 3589
s 520
* 27848 27693
+ 414 27849
* 1 27693
+ 27851 414
* 27852 478
+ 27853 17
= 27850 27854
s 26907
* 14950 562
+ 27857 5
* 27856 27858
+ 562 27859
* 1 27858
+ 27861 562
* 27862 14951
+ 27863 5
= 27860 27864
all 27865
s 26926
* 18840 17
+ 27868 5
* 27867 27869
+ 17 27870
* 1 27869
+ 27872 17
* 27873 18841
+ 27874 5
= 27871 27875
all 27876
all 27877
spec 505 352 3589
spec 27878 133 27879
spec 27866 5 27880
spec 27855 1 27881
mp 27846 27847 27882
intro 27883
mp 27699 27841 27884
intro 27885
mp 27702 3589 27886
= 26969 27707
imp 27888 89
all 27889
imp 27890 89
* 15466 1
= 27892 5
imp 27893 89
all 27894
imp 27895 89
= 8228 15472
imp 27897 89
all 27898
imp 27899 89
imp 27900 89
imp 15470 27901
imp 27902 89
imp 27896 27903
imp 15479 27904
+ 27857 118
* 27643 27906
= 175 25796
imp 27908 89
all 27909
imp 27910 89
+ 25801 17
= 773 27912
imp 27913 89
all 27914
imp 27915 89
imp 27916 89
imp 27911 27917
imp 27918 89
* 25796 1
= 27920 5
imp 27921 89
all 27922
imp 27923 89
= 8112 27912
imp 27925 89
all 27926
imp 27927 89
imp 27928 89
imp 27911 27929
imp 27930 89
imp 27924 27931
imp 27919 27932
all 27933
* 3269 1
= 27935 5
imp 27936 89
all 27937
imp 27938 89
= 7996 3275
imp 27940 89
all 27941
imp 27942 89
imp 27943 89
imp 3273 27944
imp 27945 89
imp 27939 27946
imp 3282 27947
all 27948
all 27949
= 1425 512
imp 27951 89
all 27952
imp 27953 89
imp 27954 89
imp 510 27955
imp 27956 89
= 7880 512
imp 27958 89
all 27959
imp 27960 89
imp 27961 89
imp 510 27962
imp 27963 89
imp 524 27964
imp 27957 27965
all 27966
all 27967
all 27968
spec 538 562 3589
spec 27969 414 27970
spec 27950 5 27971
spec 27934 1 27972
spec 27905 27907 27973
mp 578 27974 3589
= 26969 27704
imp 27976 89
all 27977
imp 27978 89
* 2936 133
s 27980
= 27892 27981
imp 27982 89
all 27983
imp 27984 89
* 27981 5
= 27892 27986
imp 27987 89
all 27988
imp 27989 89
imp 27985 27990
= 27920 17
imp 27992 89
all 27993
imp 27994 89
= 27920 69
imp 27996 89
all 27997
imp 27998 89
imp 27995 27999
all 28000
spec 299 15550 3589
spec 28001 27643 28002
spec 27991 27906 28003
= 7 562
imp 28005 89
all 28006
imp 28007 89
* 6 569
s 28009
* 28010 1
= 28011 27981
imp 28012 89
all 28013
imp 28014 89
imp 28008 28015
spec 28016 5 3589
mp 561 28017 3589
mp 27979 28004 28018
mp 27891 27975 28019
intro 28020
intro 28021
gen 28022
gen 28023
mp 27719 27887 28024
intro 28025
mp 27722 27728 28026
intro 28027
mp 27690 3589 28028
intro 28029
gen 28030
mp 27651 27672 28031
intro 28032
dne 28033
intro 28034
intro 28035
intro 28036
gen 28037
gen 28038
gen 28039
gen 28040
mp 602 27636 28041
intro 28042
mp 510 3589 3589
intro 28044
intro 28045
mp 518 3589 28046
intro 28047
dne 28048
mp 510 3589 28049
mp 516 3589 3589
intro 28051
intro 28052
mp 518 3589 28053
intro 28054
dne 28055
= 9803 27673
imp 28057 89
all 28058
imp 28059 89
= 26907 17
imp 28061 89
all 28062
+ 569 118
+ 18846 133
= 28064 28065
imp 28066 89
all 28067
imp 28068 89
* 8 14951
+ 28070 118
= 9803 28071
spec 28067 8 3589
* 18 18841
+ 28074 133
= 26237 28075
* 5 14951
+ 28077 118
refl 562
law 28079
subst 2072 562 28078 3589 28080
* 17 18841
+ 28082 133
+ 28083 1
= 28084 28075
* 18841 5
= 1 28086
refl 26907
law 28088
subst 28087 26907 17 3589 28089
subst 10825 17 26907 28090 10827
+ 28083 28086
= 28092 1
* 133 414
* 1 28094
* 1 414
* 5 28094
+ 829 118
+ 28097 28098
+ 5 28099
+ 28096 28100
+ 28095 28101
+ 1 28102
= 1 28075
= 28075 1
+ 28097 829
+ 5 28106
+ 28096 28107
+ 28095 28108
+ 1 28109
+ 28110 118
* 414 562
* 5 28112
* 17 28112
* 17 562
+ 28114 28115
+ 17 28116
+ 24787 28117
+ 28113 28118
+ 5 28119
+ 28120 133
= 28121 1
+ 28109 118
+ 1 28123
+ 28119 133
+ 5 28125
= 28126 8
= 28125 1
+ 28108 118
+ 28095 28129
+ 28118 133
+ 28113 28131
+ 28113 1
= 28132 28133
= 28131 1
+ 28107 118
+ 28096 28136
+ 28117 133
+ 24787 28138
+ 24787 1
= 28139 28140
= 28138 1
+ 28106 118
+ 5 28143
+ 28116 133
+ 17 28145
= 28146 25
+ 28116 1
+ 28115 1
+ 28114 28149
= 28148 28150
* 562 569
* 118 28152
+ 28153 5
+ 28154 1
+ 28153 8
= 28155 28156
all 28157
spec 23 28097 3589
spec 28158 829 28159
spec 28151 118 28160
refl 28144
law 28162
subst 28147 28143 28099 28161 28163
+ 28117 1
+ 17 28148
= 28165 28166
+ 118 8
= 165 28168
all 28169
spec 23 5 3589
spec 28170 28106 28171
spec 28167 118 28172
subst 28142 28144 28100 28164 28173
refl 28137
law 28175
subst 28141 28136 28100 28174 28176
+ 28118 1
+ 24787 28165
= 28178 28179
* 17 569
+ 28181 5
+ 28182 1
+ 28181 8
= 28183 28184
all 28185
spec 23 28096 3589
spec 28186 28107 28187
spec 28180 118 28188
subst 28135 28137 28101 28177 28189
refl 28130
law 28191
subst 28134 28129 28101 28190 28192
+ 28119 1
+ 28113 28178
= 28194 28195
* 17 28152
+ 28197 5
+ 28198 1
+ 28197 8
= 28199 28200
all 28201
spec 23 28095 3589
spec 28202 28108 28203
spec 28196 118 28204
subst 28128 28130 28102 28193 28205
refl 28124
law 28207
subst 28127 28123 28102 28206 28208
+ 28120 1
+ 5 28194
= 28210 28211
spec 23 1 3589
spec 22 28109 28213
spec 28212 118 28214
subst 28122 28124 28103 28209 28215
= 28075 27064
= 28074 1
+ 28094 414
+ 51 28219
* 13 28220
+ 5 17
+ 28112 562
+ 51 28223
* 28222 28224
= 28225 1
+ 28095 28096
+ 1 28227
+ 28228 28107
+ 28113 24787
+ 5 28230
+ 28231 28117
= 28232 1
+ 28227 28107
+ 1 28234
+ 28230 28117
+ 5 28236
= 28237 8
+ 28230 1
+ 28113 28140
= 28239 28240
spec 28202 28096 28203
spec 28241 28107 28242
refl 28235
law 28244
subst 28238 28234 28109 28243 28245
+ 28231 1
+ 5 28239
= 28247 28248
spec 22 28227 28213
spec 28249 28107 28250
subst 28233 28235 28110 28246 28251
* 1 28220
* 5 28220
+ 28253 28254
* 5 28224
* 17 28224
+ 28256 28257
= 28258 1
+ 28228 28254
+ 28231 28257
= 28261 28247
= 28257 1
* 5 51
* 5 28219
+ 28264 28265
* 17 51
* 17 28223
+ 28267 28268
= 28269 1
+ 5 28265
+ 17 28268
= 28272 25
+ 28112 1
* 17 28274
+ 28114 70
= 28275 28276
* 118 8
+ 154 288
= 28278 28279
all 28280
spec 74 5 3589
spec 28281 28094 28282
spec 28277 414 28283
refl 28271
law 28285
subst 28273 28265 28106 28284 28286
+ 1 28268
= 28269 28288
spec 53 5 3589
refl 28266
law 28291
subst 28289 28264 5 28290 28292
subst 28270 28271 28107 28287 28293
* 17 266
+ 28267 70
= 28295 28296
spec 28281 51 28282
spec 28297 28219 28298
subst 28263 28266 28107 28294 28299
refl 28260
law 28301
subst 28262 28254 28107 28300 28302
+ 1 28257
= 28258 28304
= 28256 1
* 1 28219
+ 52 28307
* 5 28223
+ 28264 28309
= 28310 1
+ 1 28307
+ 5 28309
= 28313 8
* 5 28274
+ 28113 59
= 28315 28316
spec 74 1 3589
spec 73 28094 28318
spec 28317 414 28319
refl 28312
law 28321
subst 28314 28307 28227 28320 28322
+ 1 28309
= 28310 28324
spec 53 1 3589
refl 28308
law 28327
subst 28325 52 1 28326 28328
subst 28311 28312 28228 28323 28329
* 5 266
+ 28264 59
= 28331 28332
spec 73 51 28318
spec 28333 28219 28334
subst 28306 28308 28228 28330 28335
refl 28255
law 28337
subst 28305 28253 28228 28336 28338
subst 28259 28260 28229 28303 28339
* 28222 1
+ 59 70
= 28341 28342
spec 80 1 3589
spec 79 5 28344
spec 28343 28220 28345
subst 28226 28255 28229 28340 28346
subst 28226 28229 28110 28252 28347
* 13 14951
* 28222 18841
= 28350 28341
= 18841 1
+ 28219 51
+ 28223 51
= 28354 1
+ 51 414
+ 28094 28356
+ 28112 266
+ 51 28274
= 28358 28359
+ 28152 8
+ 28152 1
+ 5 28362
= 28361 28363
all 28364
spec 34 28094 3589
spec 28365 51 28366
spec 28360 414 28367
+ 414 51
+ 28094 28369
+ 562 51
+ 28112 28371
= 28372 28274
+ 1 562
= 10353 28374
spec 15 414 3589
spec 28375 51 28376
refl 28370
law 28378
subst 28373 28369 28356 28377 28379
+ 28223 1
+ 28112 10353
= 28381 28382
+ 28152 5
+ 28384 1
= 28385 28361
all 28386
spec 23 28094 3589
spec 28387 414 28388
spec 28383 51 28389
subst 28355 28370 28357 28380 28390
subst 28355 28357 28220 28368 28391
s 28219
= 1 28354
+ 28219 0
s 28395
+ 28223 0
s 28397
= 28398 199
add0 28219
law 28400
refl 28396
law 28402
subst 28399 28395 28219 28401 28403
addS 28219 0
law 28405
subst 28355 28396 28393 28404 28406
refl 28353
law 28408
subst 28394 28353 28393 28407 28409
= 18841 199
= 18840 1
+ 51 133
* 28413 414
* 28356 562
= 28415 1
+ 414 28094
spec 28375 28094 28376
+ 2690 28094
+ 3249 28112
+ 1 28112
= 28420 28421
spec 56 414 3589
refl 28419
law 28424
subst 28422 2690 414 28423 28425
* 28356 1
+ 55 1947
= 28427 28428
+ 51 5
* 28430 1
+ 55 59
= 28431 28432
all 28433
spec 80 51 3589
spec 28434 133 28435
spec 28429 414 28436
subst 28416 28419 28417 28426 28437
subst 28416 28417 28219 28418 28438
* 1 562
= 18840 28440
= 613 1
+ 133 51
= 10300 27067
spec 15 133 3589
spec 28444 51 28445
= 1 28369
= 28369 1
+ 133 0
s 28449
+ 414 0
s 28451
= 28452 199
add0 133
law 28454
refl 28450
law 28456
subst 28453 28449 133 28455 28457
addS 133 0
law 28459
subst 28448 28450 611 28458 28460
refl 28443
law 28462
subst 28447 28443 611 28461 28463
subst 28442 28443 28413 28446 28464
refl 14950
law 28466
subst 28441 611 28413 28465 28467
subst 28412 28414 28219 28439 28468
refl 14951
law 28470
subst 28411 14950 28219 28469 28471
subst 28352 28393 28353 28410 28472
subst 28352 28353 28220 28392 28473
refl 28349
law 28475
subst 28351 14951 28220 28474 28476
= 28074 18846
spec 27618 1 27619
refl 28070
law 28480
subst 28478 8 13 28479 28481
subst 28218 28349 28221 28477 28482
subst 28218 28221 28110 28348 28483
refl 28071
law 28485
subst 28217 28070 28110 28484 28486
subst 28105 28111 28103 28216 28487
subst 28104 28071 28103 28488 28486
+ 28100 28228
+ 28115 133
+ 28114 28491
+ 17 28492
+ 28493 28231
= 28494 1
+ 28096 28099
+ 28095 28496
+ 1 28497
+ 5 28498
+ 24787 28492
+ 28113 28500
+ 5 28501
+ 17 28502
= 28503 1
+ 5 28497
+ 1 28505
+ 17 28501
+ 5 28507
= 28508 8
= 28507 1
+ 5 28496
+ 28095 28511
+ 17 28500
+ 28113 28513
= 28514 28133
+ 17 28140
+ 24787 25
= 28516 28517
+ 5 119
= 28168 28519
all 28520
spec 34 5 3589
spec 28521 28096 28522
spec 28518 28099 28523
refl 28512
law 28525
subst 28515 28511 28101 28524 28526
+ 17 28133
+ 28113 25
= 28528 28529
spec 28521 28095 28522
spec 28530 28496 28531
subst 28510 28512 28102 28527 28532
refl 28506
law 28534
subst 28509 28505 28102 28533 28535
spec 28521 1 28522
spec 32 28497 28537
subst 28504 28506 28103 28536 28538
+ 28099 28228
+ 5 28540
+ 28492 28231
+ 17 28542
= 28543 25
= 28542 1
+ 28096 28098
+ 28095 28546
+ 1 28547
+ 28097 28548
+ 24787 28491
+ 28113 28550
+ 5 28551
+ 28114 28552
= 28553 1
+ 28097 28547
+ 1 28555
+ 28114 28551
+ 5 28557
= 28558 8
= 28557 1
+ 28097 28546
+ 28095 28561
+ 28114 28550
+ 28113 28563
= 28564 28133
+ 28114 28140
+ 28114 1
+ 24787 28567
= 28566 28568
+ 28153 1
+ 5 28570
= 28156 28571
all 28572
spec 34 28097 3589
spec 28573 28096 28574
spec 28569 28098 28575
refl 28562
law 28577
subst 28565 28561 28496 28576 28578
+ 28114 28133
+ 28113 28567
= 28580 28581
spec 28573 28095 28574
spec 28582 28546 28583
subst 28560 28562 28497 28579 28584
refl 28556
law 28586
subst 28559 28555 28497 28585 28587
+ 28114 8
+ 5 28567
= 28589 28590
spec 28573 1 28574
spec 28591 28547 28592
subst 28554 28556 28498 28588 28593
+ 28098 28228
+ 28097 28595
+ 28491 28231
+ 28114 28597
= 28598 28567
= 28597 1
+ 28096 118
+ 28095 28601
+ 1 28602
+ 829 28603
+ 24787 133
+ 28113 28605
+ 5 28606
+ 28115 28607
= 28608 1
+ 829 28602
+ 1 28610
+ 28115 28606
+ 5 28612
= 28613 8
= 28612 1
+ 829 28601
+ 28095 28616
+ 28115 28605
+ 28113 28618
= 28619 28133
+ 28115 28140
+ 24787 28149
= 28621 28622
+ 24918 8
+ 24918 1
+ 5 28625
= 28624 28626
all 28627
spec 34 829 3589
spec 28628 28096 28629
spec 28623 118 28630
refl 28617
law 28632
subst 28620 28616 28546 28631 28633
+ 28115 28133
+ 28113 28149
= 28635 28636
spec 28628 28095 28629
spec 28637 28601 28638
subst 28615 28617 28547 28634 28639
refl 28611
law 28641
subst 28614 28610 28547 28640 28642
+ 28115 8
+ 5 28149
= 28644 28645
spec 28628 1 28629
spec 28646 28602 28647
subst 28609 28611 28548 28643 28648
+ 118 28228
+ 829 28650
+ 133 28231
+ 28115 28652
= 28653 28149
= 28652 1
+ 118 28227
+ 1 28656
+ 133 28230
+ 5 28658
= 28659 8
= 28658 1
+ 118 28096
+ 28095 28662
+ 133 24787
+ 28113 28664
= 28665 28133
= 134 27064
spec 15 118 3589
spec 28667 28096 28668
refl 28663
law 28670
subst 28666 28662 28601 28669 28671
+ 133 28133
+ 28113 134
= 28673 28674
+ 414 8
+ 5 10300
= 28676 28677
all 28678
spec 34 118 3589
spec 28679 28095 28680
spec 28675 28096 28681
subst 28661 28663 28602 28672 28682
refl 28657
law 28684
subst 28660 28656 28602 28683 28685
+ 133 8
+ 5 134
= 28687 28688
spec 28679 1 28680
spec 28689 28227 28690
subst 28655 28657 28603 28686 28691
refl 28651
law 28693
subst 28654 28650 28603 28692 28694
+ 28491 1
+ 28115 134
= 28696 28697
+ 24918 5
+ 28699 1
= 28700 28624
all 28701
spec 23 829 3589
spec 28702 118 28703
spec 28698 28228 28704
subst 28600 28651 28604 28695 28705
subst 28600 28604 28548 28649 28706
refl 28596
law 28708
subst 28599 28595 28548 28707 28709
+ 28492 1
+ 28114 28696
= 28711 28712
spec 28158 28098 28159
spec 28713 28228 28714
subst 28545 28596 28549 28710 28715
subst 28545 28549 28498 28594 28716
refl 28541
law 28718
subst 28544 28540 28498 28717 28719
+ 28493 1
+ 17 28711
= 28721 28722
spec 28170 28099 28171
spec 28723 28228 28724
subst 28495 28541 28499 28720 28725
subst 28495 28499 28103 28539 28726
+ 28100 26907
+ 28493 28086
= 28729 28721
= 28086 1
* 28220 1
* 28224 5
= 28733 1
* 28219 1
+ 55 28735
* 28223 5
+ 810 28737
= 28738 1
+ 1 28735
+ 5 28737
= 28741 8
= 28737 1
* 28094 1
+ 28744 1947
* 28112 5
+ 28746 22274
= 28747 1
+ 28095 1947
+ 28113 22274
= 28750 28133
= 1677 28440
spec 66 414 3589
spec 28752 1 28753
refl 28749
law 28755
subst 28751 1947 28096 28754 28756
+ 1 22274
= 28747 28758
= 28746 1
* 133 28096
* 414 24787
= 28762 1
* 1 133
* 28764 414
* 829 1
* 5 1947
= 28766 28767
spec 86 1 3589
spec 85 133 28769
spec 28768 414 28770
* 18579 414
* 22228 562
= 28773 28440
= 1947 28096
spec 66 133 3589
spec 28775 1 28776
refl 28772
law 28778
subst 28774 18579 28764 28777 28779
= 1 28773
* 22228 1
* 414 59
= 28782 28783
* 22274 1
* 562 59
= 28785 28786
all 28787
spec 86 133 3589
spec 28788 1 28789
spec 28784 414 28790
subst 28781 28772 28761 28791 28779
subst 28763 28772 28765 28780 28792
subst 28763 28765 28095 28771 28793
* 133 1947
* 414 22274
= 28796 1947
refl 28795
law 28798
subst 28797 1947 28096 28754 28799
* 28112 1
* 414 1677
= 28801 28802
spec 28788 414 28789
spec 28803 1 28804
subst 28760 28795 28761 28800 28805
subst 28760 28761 28095 28794 28806
refl 28745
law 28808
subst 28759 28744 28095 28807 28809
subst 28748 28749 28227 28757 28810
* 28223 1
+ 28801 1677
= 28812 28813
* 28384 1
* 28152 1
+ 28816 59
= 28815 28817
all 28818
spec 80 28094 3589
spec 28819 414 28820
spec 28814 1 28821
subst 28743 28745 28227 28811 28822
refl 28740
law 28824
subst 28742 28735 28227 28823 28825
+ 1 28737
= 28738 28827
refl 28736
law 28829
subst 28828 55 1 22222 28830
subst 28739 28740 28228 28826 28831
* 28224 1
+ 55 28812
= 28833 28834
spec 28434 28219 28435
spec 28835 1 28836
subst 28734 28736 28228 28832 28837
= 28086 64
subst 28839 14951 28220 28474 28089
subst 28731 28732 28228 28838 28840
refl 28728
law 28842
subst 28730 26907 28228 28841 28843
+ 1 28086
= 28092 28845
= 28083 1
= 28083 27064
= 28082 1
= 28082 70
refl 28077
law 28851
subst 28850 14951 28220 28474 28852
subst 28849 28254 28107 28300 28853
refl 28078
law 28855
subst 28848 28077 28107 28854 28856
subst 28847 28136 28100 28174 28857
+ 28078 26907
refl 28859
law 28860
subst 28846 28078 28100 28858 28861
subst 28093 28728 28490 28844 28862
subst 28093 28490 28103 28727 28863
subst 28093 28103 28071 28489 28864
subst 28085 26907 17 28091 28865
subst 28076 28078 562 28081 28866
mp 28072 28073 28867
intro 28868
mp 28069 3589 28869
intro 28870
gen 28871
mp 28063 3589 28872
intro 28873
dne 28874
mp 28060 3589 28875
intro 28876
gen 28877
mp 515 28056 28878
intro 28879
dne 28880
mp 529 28050 28881
intro 28882
intro 28883
intro 28884
gen 28885
gen 28886
gen 28887
gen 28888
gen 28889
mp 539 28043 28890
intro 28891
* 133 118
+ 28893 17
* 716 28894
+ 118 28895
= 28896 1
* 1 25682
* 17 118
* 1 28899
* 118 118
* 17 28901
* 1 28902
+ 17 28899
+ 5 28904
+ 28903 28905
+ 28900 28906
+ 28898 28907
+ 64 28908
* 5 28894
+ 28910 118
* 28911 611
+ 28912 17
= 1 28913
= 28913 1
+ 28903 28904
+ 28900 28916
+ 28898 28917
+ 64 28918
+ 28919 5
* 5 17
* 5 25064
* 118 133
* 5 28923
* 133 133
* 118 28925
* 5 28926
+ 118 28923
+ 28927 28928
+ 28924 28929
+ 28922 28930
+ 28921 28931
+ 28932 17
= 28933 1
+ 28918 5
+ 64 28935
+ 28931 17
+ 28921 28937
+ 28921 1
= 28938 28939
= 28937 1
+ 28917 5
+ 28898 28942
+ 28930 17
+ 28922 28944
+ 28922 1
= 28945 28946
= 28944 1
+ 28916 5
+ 28900 28949
+ 28929 17
+ 28924 28951
+ 28924 1
= 28952 28953
= 28951 1
+ 28904 5
+ 28903 28956
+ 28928 17
+ 28927 28958
+ 28927 1
= 28959 28960
= 28958 1
+ 5 28899
+ 17 28963
+ 118 25
+ 17 119
= 28965 28966
all 28689
spec 34 17 3589
spec 28968 5 28969
spec 28967 28899 28970
+ 28899 5
+ 17 28972
+ 28923 17
+ 118 28974
= 28975 119
+ 28923 1
+ 1 28923
= 28977 28978
spec 15 28899 3589
spec 28979 5 28980
refl 28973
law 28982
subst 28976 28972 28963 28981 28983
+ 28928 1
+ 118 28977
= 28985 28986
+ 26052 1
= 28988 28687
all 28989
spec 23 17 3589
spec 28990 28899 28991
spec 28987 5 28992
subst 28962 28973 28964 28984 28993
subst 28962 28964 28905 28971 28994
refl 28957
law 28996
subst 28961 28956 28905 28995 28997
+ 28929 1
+ 28927 28985
= 28999 29000
* 414 414
* 133 29002
* 17 29003
+ 29004 5
+ 29005 1
+ 29004 8
= 29006 29007
all 29008
spec 23 28903 3589
spec 29009 28904 29010
spec 29001 5 29011
subst 28955 28957 28906 28998 29012
refl 28950
law 29014
subst 28954 28949 28906 29013 29015
+ 28930 1
+ 28924 28999
= 29017 29018
* 17 28094
+ 29020 5
+ 29021 1
+ 29020 8
= 29022 29023
all 29024
spec 23 28900 3589
spec 29025 28916 29026
spec 29019 5 29027
subst 28948 28950 28907 29016 29028
refl 28943
law 29030
subst 28947 28942 28907 29029 29031
+ 28931 1
+ 28922 29017
= 29033 29034
* 17 904
+ 29036 5
+ 29037 1
+ 29036 8
= 29038 29039
all 29040
spec 23 28898 3589
spec 29041 28917 29042
spec 29035 5 29043
subst 28941 28943 28908 29032 29044
refl 28936
law 29046
subst 28940 28935 28908 29045 29047
+ 28932 1
+ 28921 29033
= 29049 29050
+ 28972 1
+ 28899 8
= 29052 29053
all 29054
spec 23 64 3589
spec 29055 28918 29056
spec 29051 5 29057
subst 28934 28936 28909 29048 29058
= 28913 42
= 28912 1
+ 28900 17
+ 64 29062
+ 51 118
* 29063 29064
+ 28924 118
+ 28921 29066
* 29067 28413
= 29068 1
+ 64 28898
+ 29070 28917
+ 28921 28922
+ 29072 1
+ 28921 28946
= 29073 29074
spec 29055 28898 29056
spec 29075 28917 29076
* 64 29064
* 29062 29064
+ 29078 29079
* 28921 28413
* 29066 28413
+ 29081 29082
= 29083 1
+ 29070 29079
+ 29072 29082
= 29086 29073
= 29082 1
+ 28900 28903
+ 29089 28904
+ 28924 28927
+ 29091 1
+ 28924 28960
= 29092 29093
spec 29025 28903 29026
spec 29094 28904 29095
* 28900 29064
* 17 29064
+ 29097 29098
* 28924 28413
* 118 28413
+ 29100 29101
= 29102 1
+ 29089 29098
+ 29091 29101
= 29105 29092
= 29101 1
+ 28267 28899
* 118 51
+ 29109 28923
= 29110 28978
spec 53 17 3589
refl 29108
law 29113
subst 29111 28267 17 29112 29114
* 118 266
+ 29109 288
= 29116 29117
* 133 8
* 133 5
+ 29120 18579
= 29119 29121
all 29122
spec 74 17 3589
spec 29123 51 29124
spec 29118 118 29125
subst 29107 29108 28904 29115 29126
refl 29104
law 29128
subst 29106 29098 28904 29127 29129
+ 1 29101
= 29102 29131
= 29100 1
* 28900 51
* 28900 118
+ 29134 29135
* 28924 51
* 28924 133
+ 29137 29138
= 29139 1
+ 28900 29135
+ 28924 29138
= 29142 28953
= 29138 1
* 28899 118
* 1 29145
* 28923 133
* 5 29147
= 29148 59
* 28923 1
* 118 18579
= 29150 29151
* 29120 1
* 133 59
= 29153 29154
all 29155
spec 86 17 3589
spec 29156 118 29157
spec 29152 118 29158
refl 29146
law 29160
subst 29149 29145 28902 29159 29161
* 28924 1
* 5 29150
= 29163 29164
spec 85 28899 28769
spec 29165 118 29166
subst 29144 29146 28903 29162 29167
refl 29141
law 29169
subst 29143 29135 28903 29168 29170
+ 1 29138
= 29139 29172
spec 53 28900 3589
refl 29136
law 29175
subst 29173 29134 28900 29174 29176
subst 29140 29141 29089 29171 29177
* 28924 266
+ 29137 29163
= 29179 29180
* 29020 8
* 29020 5
* 29020 1
+ 29183 29184
= 29182 29185
all 29186
spec 74 28900 3589
spec 29187 51 29188
spec 29181 118 29189
subst 29133 29136 29089 29178 29190
refl 29099
law 29192
subst 29132 29097 29089 29191 29193
subst 29103 29104 29090 29130 29194
* 29066 1
+ 29163 288
= 29196 29197
* 29021 1
+ 29184 59
= 29199 29200
all 29201
spec 80 28900 3589
spec 29202 17 29203
spec 29198 29064 29204
subst 29088 29099 29090 29195 29205
subst 29088 29090 28917 29096 29206
refl 29085
law 29208
subst 29087 29079 28917 29207 29209
+ 1 29082
= 29083 29211
= 29081 1
* 64 51
* 64 118
+ 29214 29215
* 28921 51
* 28921 133
+ 29217 29218
= 29219 1
+ 64 29215
+ 28921 29218
= 29222 28939
* 28921 1
* 5 70
= 29224 29225
spec 85 5 28769
spec 29226 118 29227
refl 29221
law 29229
subst 29223 29215 28898 29228 29230
+ 1 29218
= 29219 29232
spec 53 64 3589
refl 29216
law 29235
subst 29233 29214 64 29234 29236
subst 29220 29221 29070 29231 29237
* 28921 266
+ 29217 29224
= 29239 29240
* 28899 8
* 28899 5
* 28899 1
+ 29243 29244
= 29242 29245
all 29246
spec 74 64 3589
spec 29247 51 29248
spec 29241 118 29249
subst 29213 29216 29070 29238 29250
refl 29080
law 29252
subst 29212 29078 29070 29251 29253
subst 29084 29085 29071 29210 29254
* 29067 1
+ 29224 29196
= 29256 29257
* 28972 1
+ 29244 59
= 29259 29260
all 29261
spec 80 64 3589
spec 29262 29062 29263
spec 29258 29064 29264
subst 29069 29080 29071 29255 29265
subst 29069 29071 28919 29077 29266
* 29063 333
* 29067 611
= 29269 29256
= 611 1
+ 118 51
spec 28667 51 28668
= 1 28443
= 28443 1
+ 118 0
s 29276
= 28450 199
add0 118
law 29279
refl 29277
law 29281
subst 29278 29276 118 29280 29282
addS 118 0
law 29284
subst 29275 29277 333 29283 29285
refl 29272
law 29287
subst 29274 29272 333 29286 29288
subst 29271 29272 29064 29273 29289
refl 29268
law 29291
subst 29270 333 29064 29290 29292
* 1 611
= 28912 29294
= 28911 1
+ 64 28900
+ 29297 17
+ 28921 28924
+ 29299 1
+ 28921 28953
= 29300 29301
spec 29055 28900 29056
spec 29302 17 29303
= 28911 26237
= 28910 1
* 1 28963
* 5 25
+ 28921 59
= 29308 29309
spec 73 5 28318
spec 29310 28899 29311
= 28910 59
= 28894 1
= 28894 42
= 18579 28764
spec 66 118 3589
spec 29316 17 29317
refl 495
law 29319
subst 29315 398 28899 29318 29320
subst 29314 28972 28963 28981 29321
refl 498
law 29323
subst 29313 495 28963 29322 29324
subst 29306 29307 29297 29312 29325
refl 499
law 29327
subst 29305 498 29297 29326 29328
subst 29296 29298 29063 29304 29329
refl 500
law 29331
subst 29295 499 29063 29330 29332
subst 29061 29268 29065 29293 29333
subst 29061 29065 28919 29267 29334
refl 501
law 29336
subst 29060 500 28919 29335 29337
subst 28915 28920 28909 29059 29338
subst 28914 501 28909 29339 29337
+ 28903 28963
+ 28900 29341
+ 28898 29342
+ 64 29343
+ 17 29344
+ 17 28923
+ 28927 29346
+ 28924 29347
+ 28922 29348
+ 28921 29349
+ 118 29350
= 29351 1
+ 17 29343
+ 64 29353
+ 118 29349
+ 28921 29355
= 29356 28939
= 29355 1
+ 17 29342
+ 28898 29359
+ 118 29348
+ 28922 29361
= 29362 28946
= 29361 1
+ 17 29341
+ 28900 29365
+ 118 29347
+ 28924 29367
= 29368 28953
= 29367 1
+ 28903 28964
+ 118 29346
+ 28927 29372
= 29373 28960
refl 29371
law 29375
subst 29374 28964 28905 28971 29376
+ 118 28960
+ 28927 119
= 29378 29379
spec 28968 28903 28969
spec 29380 28963 29381
subst 29370 29371 28906 29377 29382
refl 29366
law 29384
subst 29369 29365 28906 29383 29385
+ 118 28953
+ 28924 119
= 29387 29388
spec 28968 28900 28969
spec 29389 29341 29390
subst 29364 29366 28907 29386 29391
refl 29360
law 29393
subst 29363 29359 28907 29392 29394
+ 118 28946
+ 28922 119
= 29396 29397
spec 28968 28898 28969
spec 29398 29342 29399
subst 29358 29360 28908 29395 29400
refl 29354
law 29402
subst 29357 29353 28908 29401 29403
+ 118 28939
+ 28921 119
= 29405 29406
spec 28968 64 28969
spec 29407 29343 29408
subst 29352 29354 28909 29404 29409
= 28896 119
= 28895 1
* 1 118
+ 1 29413
+ 51 29414
* 29415 28963
+ 5 25623
+ 51 29417
* 29418 29346
= 29419 1
+ 28898 29089
+ 64 29421
+ 28963 29422
+ 28922 29091
+ 28921 29424
+ 29346 29425
= 29426 1
+ 28903 28899
+ 28900 29428
+ 28898 29429
+ 64 29430
+ 5 29431
+ 28927 28923
+ 28924 29433
+ 28922 29434
+ 28921 29435
+ 17 29436
= 29437 1
+ 5 29430
+ 64 29439
+ 17 29435
+ 28921 29441
= 29442 28939
= 29441 1
+ 5 29429
+ 28898 29445
+ 17 29434
+ 28922 29447
= 29448 28946
= 29447 1
+ 5 29428
+ 28900 29451
+ 17 29433
+ 28924 29453
= 29454 28953
+ 17 28960
+ 28927 25
= 29456 29457
spec 28521 28903 28522
spec 29458 28899 29459
refl 29452
law 29461
subst 29455 29451 29341 29460 29462
+ 17 28953
+ 28924 25
= 29464 29465
spec 28521 28900 28522
spec 29466 29428 29467
subst 29450 29452 29342 29463 29468
refl 29446
law 29470
subst 29449 29445 29342 29469 29471
+ 17 28946
+ 28922 25
= 29473 29474
spec 28521 28898 28522
spec 29475 29429 29476
subst 29444 29446 29343 29472 29477
refl 29440
law 29479
subst 29443 29439 29343 29478 29480
+ 17 28939
+ 28921 25
= 29482 29483
spec 28521 64 28522
spec 29484 29430 29485
subst 29438 29440 29344 29481 29486
+ 28899 29422
+ 5 29488
+ 28923 29425
+ 17 29490
= 29491 25
= 29490 1
+ 28899 29421
+ 64 29494
+ 28923 29424
+ 28921 29496
= 29497 28939
= 29496 1
+ 28899 29089
+ 28898 29500
+ 28923 29091
+ 28922 29502
= 29503 28946
= 29502 1
+ 28899 28903
+ 28900 29506
+ 28923 28927
+ 28924 29508
= 29509 28953
spec 28979 28903 28980
refl 29507
law 29512
subst 29510 29506 29428 29511 29513
+ 28923 28953
+ 28924 28977
= 29515 29516
+ 28094 8
+ 28094 1
+ 5 29519
= 29518 29520
all 29521
spec 34 28899 3589
spec 29522 28900 29523
spec 29517 28903 29524
subst 29505 29507 29429 29514 29525
refl 29501
law 29527
subst 29504 29500 29429 29526 29528
+ 28923 28946
+ 28922 28977
= 29530 29531
spec 29522 28898 29523
spec 29532 29089 29533
subst 29499 29501 29430 29529 29534
refl 29495
law 29536
subst 29498 29494 29430 29535 29537
+ 28923 28939
+ 28921 28977
= 29539 29540
spec 29522 64 29523
spec 29541 29421 29542
subst 29493 29495 29431 29538 29543
refl 29489
law 29545
subst 29492 29488 29431 29544 29546
+ 29346 1
+ 17 28977
= 29548 29549
spec 28170 28899 28171
spec 29550 29422 29551
subst 29427 29489 29432 29547 29552
subst 29427 29432 29344 29487 29553
* 51 28963
* 29414 28963
+ 29555 29556
* 51 29346
* 29417 29346
+ 29558 29559
= 29560 1
+ 28963 29556
+ 29346 29559
= 29563 29548
= 29559 1
+ 28898 28903
+ 29297 29566
+ 28922 28927
+ 29299 29568
= 29569 1
+ 28900 29566
+ 64 29571
+ 28924 29568
+ 28921 29573
= 29574 28939
+ 28924 28946
+ 28922 28953
= 29576 29577
+ 29020 1
+ 5 29579
= 29023 29580
all 29581
spec 34 28900 3589
spec 29582 28898 29583
spec 29578 28903 29584
refl 29572
law 29586
subst 29575 29571 29421 29585 29587
spec 29302 29566 29303
subst 29570 29572 29422 29588 29589
* 29413 28963
+ 29307 29591
* 5 29346
* 25623 29346
+ 29593 29594
= 29595 1
+ 29297 29591
+ 29299 29594
= 29598 29300
= 29594 1
* 29413 5
* 29413 28899
+ 29601 29602
* 25623 17
* 25623 28923
+ 29604 29605
= 29606 1
+ 28898 29602
+ 28922 29605
= 29609 28946
= 29605 1
* 118 28899
* 1 29612
* 133 28923
* 5 29614
= 29615 59
= 29614 1
* 398 118
* 28893 133
= 29619 28764
refl 29618
law 29621
subst 29620 398 28899 29318 29622
= 1 29619
* 28893 1
* 133 288
= 29625 29626
all 28784
spec 86 118 3589
spec 29628 17 29629
spec 29627 118 29630
subst 29624 29618 29612 29631 29622
subst 29617 29618 29145 29623 29632
subst 29617 29145 28902 29159 29633
refl 29613
law 29635
subst 29616 29612 28902 29634 29636
* 25623 1
* 5 18579
= 29638 29639
spec 85 118 28769
spec 29640 28899 29641
subst 29611 29613 28903 29637 29642
refl 29608
law 29644
subst 29610 29602 28903 29643 29645
+ 1 29605
= 29606 29647
= 29604 1
* 1 154
* 5 152
= 29651 59
spec 29316 5 29317
refl 29650
law 29654
subst 29652 154 25682 29653 29655
spec 29640 5 29641
subst 29649 29650 28898 29656 29657
refl 29603
law 29659
subst 29648 29601 28898 29658 29660
subst 29607 29608 29566 29646 29661
* 25623 25
+ 29604 29638
= 29663 29664
* 17 414
* 29666 8
* 29666 5
* 29666 1
+ 29668 29669
= 29667 29670
all 29671
spec 74 29413 3589
spec 29672 5 29673
spec 29665 28899 29674
subst 29600 29603 29566 29662 29675
refl 29597
law 29677
subst 29599 29591 29566 29676 29678
+ 1 29594
= 29595 29680
refl 29592
law 29682
subst 29681 29307 29297 29312 29683
subst 29596 29597 29567 29679 29684
* 29417 1
+ 59 29638
= 29686 29687
spec 79 29413 28344
spec 29688 28963 29689
subst 29565 29592 29567 29685 29690
subst 29565 29567 29422 29590 29691
refl 29562
law 29693
subst 29564 29556 29422 29692 29694
+ 1 29559
= 29560 29696
= 29558 1
* 51 28899
+ 810 29699
* 51 28923
+ 1332 29701
= 29702 1
+ 5 29699
+ 17 29701
= 29705 25
spec 56 28899 3589
refl 29704
law 29708
subst 29706 29699 28899 29707 29709
+ 1 29701
= 29702 29711
spec 56 5 3589
refl 29700
law 29714
subst 29712 810 5 29713 29715
subst 29703 29704 28963 29710 29716
* 51 25
+ 1332 55
= 29718 29719
* 51 8
+ 810 55
= 29721 29722
all 29723
spec 74 51 3589
spec 29724 5 29725
spec 29720 28899 29726
subst 29698 29700 28963 29717 29727
refl 29557
law 29729
subst 29697 29555 28963 29728 29730
subst 29561 29562 29423 29695 29731
* 29418 1
+ 55 29686
= 29733 29734
spec 28434 29414 28435
spec 29735 28963 29736
subst 29420 29557 29423 29732 29737
subst 29420 29423 29344 29554 29738
* 29415 495
* 29418 28894
= 29741 29733
refl 29740
law 29743
subst 29742 495 28963 29322 29744
* 1 28894
= 28895 29746
= 716 1
+ 29414 51
+ 29417 51
= 29750 1
+ 51 29413
+ 1 29752
+ 5 266
+ 51 8
= 29754 29755
spec 34 1 3589
spec 33 51 29757
spec 29756 29413 29758
+ 29413 51
+ 1 29760
+ 25623 51
+ 5 29762
= 29763 8
+ 25623 1
+ 1 25623
= 29765 29766
spec 15 29413 3589
spec 29767 51 29768
refl 29761
law 29770
subst 29764 29760 29752 29769 29771
+ 29417 1
+ 5 29765
= 29773 29774
spec 22 29413 28213
spec 29775 51 29776
subst 29751 29761 29753 29772 29777
subst 29751 29753 29415 29759 29778
s 29414
= 1 29750
+ 29414 0
s 29782
+ 29417 0
s 29784
= 29785 199
add0 29414
law 29787
refl 29783
law 29789
subst 29786 29782 29414 29788 29790
addS 29414 0
law 29792
subst 29751 29783 29780 29791 29793
refl 29749
law 29795
subst 29781 29749 29780 29794 29796
= 716 199
= 618 1
* 29064 1
* 28413 5
= 29801 1
+ 55 288
+ 810 29120
= 29804 1
+ 1 288
+ 5 29120
= 29807 8
spec 29316 1 29317
refl 29806
law 29810
subst 29808 288 29413 29809 29811
+ 1 29120
= 29804 29813
refl 29803
law 29815
subst 29814 55 1 22222 29816
subst 29805 29806 29414 29812 29817
* 28413 1
+ 55 18579
= 29819 29820
spec 28434 118 28435
spec 29821 1 29822
subst 29802 29803 29414 29818 29823
= 618 64
refl 338
law 29826
subst 29825 333 29064 29290 29827
subst 29799 29800 29414 29824 29828
refl 494
law 29830
subst 29798 338 29414 29829 29831
subst 29748 29780 29749 29797 29832
subst 29748 29749 29415 29779 29833
refl 496
law 29835
subst 29747 494 29415 29834 29836
subst 29412 29740 29416 29745 29837
subst 29412 29416 29344 29739 29838
refl 497
law 29840
subst 29411 496 29344 29839 29841
subst 28897 29345 28909 29410 29842
subst 28897 28909 501 29340 29843
gen 29844
gen 29845
gen 29846
gen 29847
mp 506 28892 29848
intro 29849
imp 473 27647
all 29851
imp 29852 89
all 29853
imp 29854 89
imp 210 29855
all 29856
spec 29856 1 3589
mp 92 29858 22331
intro 29859
imp 337 27647
all 29861
imp 29862 89
all 29863
imp 29864 89
imp 429 29865
imp 29856 29866
all 29867
imp 22416 484
all 29869
imp 29870 89
all 29871
imp 29872 89
imp 97 29873
ind 29856
* 6 118
s 29876
* 29877 1
* 353 0
s 29879
= 29878 29880
imp 29881 89
all 29882
imp 29883 89
imp 22416 29884
all 29885
spec 29871 0 3589
spec 187 1 3589
imp 97 192
imp 828 29889
spec 22189 0 22190
spec 29890 1 29891
mp 22416 29892 3589
spec 97 1 3589
mp 97 29893 29894
mp 186 29888 29895
intro 29896
dne 29897
intro 29898
gen 29899
mp 29886 29887 29900
intro 29901
intro 29902
mp 29874 29875 29903
spec 26866 5 26867
mp 108 29905 26869
mp 429 29906 3589
mp 210 3589 29907
* 18841 17
s 29909
= 27655 29910
imp 29911 89
all 29912
imp 29913 89
imp 22615 29914
all 29915
imp 29916 89
all 29917
imp 29918 89
* 434 5
= 29920 27856
imp 29921 89
all 29922
imp 29923 89
imp 29924 89
all 29925
= 119 118
imp 29927 89
all 29928
imp 29929 89
* 564 5
= 29931 27867
imp 29932 89
all 29933
imp 29934 89
imp 29935 89
all 29936
imp 29937 89
imp 27640 29938
imp 27805 29939
imp 26494 29940
imp 22269 29941
imp 26121 1669
imp 279 29943
all 29944
* 735 5
s 27892
= 29946 29947
imp 29948 89
all 29949
imp 29950 89
imp 29951 89
all 29952
imp 29953 89
imp 429 29954
imp 26607 29955
imp 29945 29956
imp 22273 29957
all 29958
imp 413 2071
imp 279 29960
all 29961
* 768 5
* 2710 1
s 29964
= 29963 29965
imp 29966 89
all 29967
imp 29968 89
imp 29969 89
all 29970
imp 29971 89
imp 429 29972
imp 425 29973
imp 29962 29974
imp 22284 29975
all 29976
all 29977
spec 450 118 3589
spec 29978 17 29979
spec 29959 17 29980
spec 29942 5 29981
mp 409 29982 3589
mp 421 29983 3589
spec 92 17 3589
mp 29930 29984 29985
mp 790 29986 3589
* 2936 17
s 29988
= 28011 29989
imp 29990 89
all 29991
imp 29992 89
imp 1931 29993
all 29994
imp 29995 89
all 29996
imp 29997 89
* 13419 1
* 19045 17
s 30000
= 29999 30001
imp 30002 89
all 30003
imp 30004 89
imp 18367 30005
all 30006
imp 30007 89
all 30008
imp 30009 89
* 133 29989
+ 30011 17
* 2936 30012
s 30013
= 28011 30014
imp 30015 89
all 30016
imp 30017 89
imp 1931 30018
all 30019
* 17 27856
+ 30021 1
spec 30008 30022 3589
* 768 1
= 30024 5
imp 30025 89
all 30026
imp 30027 89
s 28086
* 27704 30029
* 118 30029
+ 30031 5
* 18841 30032
s 30033
= 1 30014
* 2936 1
s 30036
* 133 30037
+ 30038 1
* 2936 30039
s 30040
* 27981 30037
= 30041 30042
* 19045 1
s 30044
* 5 30045
+ 30046 1
* 19045 30047
s 30048
* 19045 5
s 30050
* 30051 30045
= 30049 30052
all 30053
spec 461 18841 3589
spec 30054 118 30055
spec 30043 5 30056
refl 30034
law 30058
subst 30035 30034 30030 30057 30059
imp 10844 89
* 27981 29989
= 28011 30062
imp 30063 89
all 30064
imp 30065 89
* 19045 414
s 30067
= 30024 30068
imp 30069 89
all 30070
imp 30071 89
* 30068 5
= 30024 30073
imp 30074 89
all 30075
imp 30076 89
imp 30072 30077
= 27935 17
imp 30079 89
all 30080
imp 30081 89
= 27935 69
imp 30083 89
all 30084
imp 30085 89
imp 30082 30086
all 30087
* 199 562
s 30089
spec 299 30090 3589
spec 30088 27704 30091
spec 30078 30029 30092
= 7 414
imp 30094 89
all 30095
imp 30096 89
= 29999 30068
imp 30098 89
all 30099
imp 30100 89
imp 28008 30101
spec 30102 1 3589
spec 215 133 27596
spec 302 1 3589
spec 301 133 30105
mp 1931 30106 3589
mp 25980 30104 30107
mp 30061 30108 3589
mp 30097 30103 30109
mp 28015 30093 30110
mp 30066 3589 30111
intro 30112
* 19045 118
s 30114
* 30068 30115
= 29999 30116
imp 30117 89
all 30118
imp 30119 89
subst 27079 1 133 3589 27194
* 896 740
s 30122
* 30123 1
= 30124 5
imp 30125 89
all 30126
imp 30127 89
* 30029 27704
= 1 30062
* 27981 1
* 1 27981
= 30131 30132
spec 66 27704 3589
spec 30133 30029 30134
refl 30030
law 30136
subst 30130 30030 30129 30135 30137
* 25852 1
= 30139 29989
imp 30140 89
all 30141
imp 30142 89
= 30124 30115
imp 30144 89
all 30145
imp 30146 89
* 30115 5
= 30124 30148
imp 30149 89
all 30150
imp 30151 89
imp 30147 30152
* 1919 773
s 30154
* 30155 1
= 30156 17
imp 30157 89
all 30158
imp 30159 89
= 30156 69
imp 30161 89
all 30162
imp 30163 89
imp 30160 30164
all 30165
spec 299 25823 3589
spec 30166 30029 30167
spec 30153 27704 30168
* 25823 17
= 30170 30029
spec 30141 17 3589
mp 30171 30172 3589
intro 30173
mp 30143 30169 30174
subst 30128 30129 30030 30138 30175
subst 30120 133 1 30121 30176
mp 30066 3589 30177
intro 30178
mp 30061 30113 30179
intro 30180
dne 30181
subst 30028 30030 30034 30060 30182
intro 30183
gen 30184
mp 30020 30023 30185
intro 30186
mp 30010 3589 30187
intro 30188
gen 30189
mp 29923 3589 30190
intro 30191
dne 30192
mp 29998 3589 30193
intro 30194
gen 30195
mp 29926 29987 30196
intro 30197
dne 30198
mp 29919 3589 30199
intro 30200
gen 30201
mp 29854 29908 30202
intro 30203
dne 30204
intro 30205
intro 30206
gen 30207
mp 29868 29904 30208
mp 29857 29860 30209
intro 30210
intro 30211
gen 30212
gen 30213
mp 493 29850 30214
intro 30215
s 154
* 17 30217
+ 30218 5
* 118 30219
s 30220
= 30221 1
* 17 17
* 5 30223
* 1 30224
+ 24860 28921
+ 30225 30226
+ 51 30227
s 398
* 30229 30217
= 1 30230
= 30230 1
+ 51 28921
+ 51 24860
* 30233 30234
+ 51 28899
+ 51 25682
* 30236 30237
= 30238 1
+ 30225 28921
+ 30234 30240
* 5 28902
+ 30242 28899
+ 30237 30243
= 30244 1
+ 24860 30240
+ 51 30246
+ 25682 30243
+ 51 30248
= 30249 266
+ 30242 1
+ 25682 30251
+ 25682 1
+ 30242 30253
= 30252 30254
+ 25064 8
+ 25064 1
+ 5 30257
= 30256 30258
all 30259
spec 34 24860 3589
spec 30260 30225 30261
spec 30255 28921 30262
refl 30247
law 30264
subst 30250 30246 30227 30263 30265
+ 30237 1
+ 51 30253
= 30267 30268
+ 28430 1
= 30270 29755
all 30271
spec 23 51 3589
spec 30272 24860 30273
spec 30269 30240 30274
subst 30245 30247 30228 30266 30275
* 51 30234
* 28921 30234
+ 30277 30278
* 51 30237
* 28899 30237
+ 30280 30281
= 30282 1
+ 30234 30278
+ 30237 30281
= 30285 30267
= 30281 1
+ 28921 30225
+ 28899 1
+ 1 28899
= 30289 30290
spec 15 28921 3589
spec 30291 30225 30292
* 28921 24860
+ 29217 30294
* 28899 51
* 28899 25682
+ 30296 30297
= 30298 1
+ 28921 30294
+ 28899 30297
= 30301 30289
= 30297 1
* 1 30223
* 5 30304
* 5 28901
* 17 30306
= 30307 1
* 64 30223
spec 29226 30223 29227
* 59 30223
* 69 28901
* 1 28901
= 30312 30313
= 70 24860
spec 66 5 3589
spec 30315 1 30316
refl 30311
law 30318
subst 30314 59 64 30317 30319
= 1 30312
* 154 1
* 118 59
= 30322 30323
all 30324
spec 86 5 3589
spec 30325 1 30326
spec 84 30223 30327
subst 30321 30311 30305 30328 30319
subst 30308 30311 30309 30320 30329
subst 30308 30309 30225 30310 30330
* 17 24860
* 5 30332
* 118 25682
* 17 30334
= 30335 70
= 30334 1
* 24860 17
* 25682 1
* 5 288
= 30339 30340
spec 85 17 28769
spec 30341 17 30342
* 70 17
* 154 118
= 30345 29413
= 288 29413
spec 66 17 3589
spec 30347 1 30348
refl 30344
law 30350
subst 30346 70 24860 30349 30351
= 1 30345
spec 29156 1 29157
spec 30324 17 30354
subst 30353 30344 30332 30355 30351
subst 30337 30344 30338 30352 30356
subst 30337 30338 30304 30343 30357
refl 30333
law 30359
subst 30336 30332 30304 30358 30360
* 17 288
= 29244 30362
spec 30325 17 30326
spec 30363 24860 30364
subst 30303 30333 30305 30361 30365
subst 30303 30305 30225 30331 30366
refl 30300
law 30368
subst 30302 30294 30225 30367 30369
+ 1 30297
= 30298 30371
spec 53 28921 3589
refl 30295
law 30374
subst 30372 29217 28921 30373 30375
subst 30299 30300 30288 30370 30376
* 28899 266
+ 30296 29244
= 30378 30379
* 28923 8
* 28923 5
+ 30382 29150
= 30381 30383
all 30384
spec 74 28921 3589
spec 30385 51 30386
spec 30380 24860 30387
subst 30287 30295 30288 30377 30388
subst 30287 30288 30240 30293 30389
refl 30284
law 30391
subst 30286 30278 30240 30390 30392
+ 1 30281
= 30282 30394
= 30280 1
* 51 24860
+ 25652 30397
* 51 25682
+ 25652 30399
= 30400 1
+ 51 30397
+ 51 30399
= 30403 266
spec 56 24860 3589
refl 30402
law 30406
subst 30404 30397 24860 30405 30407
+ 1 30399
= 30400 30409
refl 30398
law 30411
subst 30410 25652 51 25734 30412
subst 30401 30402 30234 30408 30413
* 51 266
+ 25652 55
= 30415 30416
spec 29724 51 29725
spec 30417 24860 30418
subst 30396 30398 30234 30414 30419
refl 30279
law 30421
subst 30395 30277 30234 30420 30422
subst 30283 30284 30241 30393 30423
* 30236 1
+ 55 29244
= 30425 30426
spec 28434 28921 28435
spec 30427 30234 30428
subst 30239 30279 30241 30424 30429
subst 30239 30241 30228 30276 30430
* 30233 452
* 30236 30217
= 30433 30425
= 30217 1
+ 24860 51
+ 1 25682
= 30253 30437
spec 15 24860 3589
spec 30438 51 30439
s 24860
+ 25682 51
= 1 30442
= 30442 1
+ 24860 0
s 30445
+ 25682 0
s 30447
= 30448 199
add0 24860
law 30450
refl 30446
law 30452
subst 30449 30445 24860 30451 30453
addS 24860 0
law 30455
subst 30444 30446 30441 30454 30456
refl 30436
law 30458
subst 30443 30436 30441 30457 30459
= 30217 199
refl 452
law 30462
subst 30461 70 24860 30349 30463
subst 30435 30441 30436 30460 30464
subst 30435 30436 30234 30440 30465
refl 30432
law 30467
subst 30434 452 30234 30466 30468
* 1 30217
= 30230 30470
= 30229 1
+ 28921 51
spec 30291 51 30292
s 28921
+ 28899 51
= 1 30476
= 30476 1
+ 28921 0
s 30479
+ 28899 0
s 30481
= 30482 199
add0 28921
law 30484
refl 30480
law 30486
subst 30483 30479 28921 30485 30487
addS 28921 0
law 30489
subst 30478 30480 30475 30488 30490
refl 30473
law 30492
subst 30477 30473 30475 30491 30493
= 30229 199
spec 30347 5 30348
refl 457
law 30497
subst 30495 69 28921 30496 30498
subst 30472 30475 30473 30494 30499
subst 30472 30473 30233 30474 30500
refl 458
law 30502
subst 30471 457 30233 30501 30503
subst 30232 30432 30235 30469 30504
subst 30232 30235 30228 30431 30505
subst 30231 458 30228 30506 30503
+ 30227 51
+ 25682 28899
+ 30242 30509
+ 30510 51
= 30511 1
+ 51 30226
+ 30225 30513
+ 30242 266
+ 51 30251
= 30515 30516
* 17 28926
+ 30518 8
+ 30518 1
+ 5 30520
= 30519 30521
all 30522
spec 34 30225 3589
spec 30523 51 30524
spec 30517 30226 30525
+ 30226 51
+ 30225 30527
+ 30509 51
+ 30242 30529
= 30530 30251
= 30529 1
+ 24860 30233
+ 25682 266
= 30534 30268
spec 30260 51 30261
spec 30535 28921 30536
+ 24860 30473
+ 25682 30476
= 30539 30253
refl 30538
law 30541
subst 30540 30473 30233 30474 30542
+ 30509 1
+ 25682 30289
= 30544 30545
+ 25064 5
+ 30547 1
= 30548 30256
all 30549
spec 23 24860 3589
spec 30550 28921 30551
spec 30546 51 30552
subst 30532 30538 30533 30543 30553
subst 30532 30533 30513 30537 30554
refl 30528
law 30556
subst 30531 30527 30513 30555 30557
+ 30510 1
+ 30242 30544
= 30559 30560
+ 30518 5
+ 30562 1
= 30563 30519
all 30564
spec 23 30225 3589
spec 30565 30226 30566
spec 30561 51 30567
subst 30512 30528 30514 30558 30568
subst 30512 30514 30228 30526 30569
s 30227
= 1 30511
+ 30227 0
s 30573
+ 30510 0
s 30575
= 30576 199
add0 30227
law 30578
refl 30574
law 30580
subst 30577 30573 30227 30579 30581
addS 30227 0
law 30583
subst 30512 30574 30571 30582 30584
refl 30508
law 30586
subst 30572 30508 30571 30585 30587
= 30221 199
= 30220 1
* 1 28921
+ 30591 5
+ 1 30592
* 17 30593
* 5 28899
+ 30595 17
+ 5 30596
* 118 30597
= 30598 1
* 17 30592
+ 70 30600
* 118 30596
+ 154 30602
= 30603 1
+ 24860 30600
+ 25682 30602
= 30606 30253
= 30602 1
* 17 30591
+ 30609 69
* 118 30595
+ 30611 398
= 30612 1
+ 30225 69
+ 30242 398
= 30615 30251
refl 30614
law 30617
subst 30616 69 28921 30496 30618
+ 1 398
= 30612 30620
= 30611 1
* 17 28921
* 1 30623
* 5 29612
= 30625 59
= 29612 1
* 28921 17
spec 30363 17 30364
* 69 17
= 29618 29413
refl 30630
law 30632
subst 30631 69 28921 30496 30633
= 1 29618
* 398 1
* 118 70
= 30636 30637
spec 29156 5 29157
spec 30638 17 30639
subst 30635 30630 30623 30640 30633
subst 30627 30630 30628 30634 30641
subst 30627 30628 30224 30629 30642
refl 30624
law 30644
subst 30626 30623 30224 30643 30645
* 24860 28921
spec 30341 28921 30342
* 70 28921
* 154 28899
= 30650 28900
refl 30649
law 30652
subst 30651 70 24860 30349 30653
= 1 30650
spec 30324 28921 30354
subst 30655 30649 30609 30656 30653
subst 30622 30649 30647 30654 30657
subst 30622 30647 30624 30648 30658
subst 30622 30624 30225 30646 30659
refl 30610
law 30661
subst 30621 30609 30225 30660 30662
subst 30613 30614 30240 30619 30663
+ 30595 1
* 118 30665
+ 30611 288
= 30666 30667
spec 29123 30591 29124
spec 30668 5 30669
subst 30608 30610 30240 30664 30670
refl 30605
law 30672
subst 30607 30600 30240 30671 30673
+ 1 30602
= 30603 30675
refl 30601
law 30677
subst 30676 70 24860 30349 30678
subst 30604 30605 30246 30674 30679
spec 29123 1 29124
spec 28280 30592 30681
subst 30599 30601 30246 30680 30682
subst 30599 30246 30227 30263 30683
= 30220 288
= 30219 1
+ 30592 1
+ 30596 5
= 30688 1
+ 30591 13
+ 30595 8
+ 5 30665
= 30691 30692
* 17 28923
+ 30694 8
+ 30694 1
+ 5 30696
= 30695 30697
all 30698
spec 34 30591 3589
spec 30699 1 30700
spec 30693 5 30701
+ 30591 8
+ 30595 18
= 30704 30665
refl 30703
law 30706
subst 30705 8 13 28479 30707
+ 30596 1
+ 30595 25
= 30709 30710
+ 30694 5
+ 30712 1
= 30713 30695
all 30714
spec 23 30591 3589
spec 30715 5 30716
spec 30711 1 30717
subst 30689 30703 30690 30708 30718
subst 30689 30690 30593 30702 30719
= 30219 13
= 30218 1
* 5 30234
* 17 30237
= 30724 1
+ 5 30591
spec 27618 30591 27619
* 5 24860
+ 28264 30728
* 17 25682
+ 28267 30730
= 30731 1
+ 5 30728
+ 17 30730
= 30734 25
= 30730 1
* 64 17
spec 29226 17 29227
* 59 17
* 69 118
= 30740 29413
refl 30739
law 30742
subst 30741 59 64 30317 30743
= 1 30740
spec 84 17 30327
subst 30745 30739 30728 30746 30743
subst 30736 30739 30737 30744 30747
subst 30736 30737 30591 30738 30748
refl 30733
law 30750
subst 30735 30728 30591 30749 30751
+ 1 30730
= 30731 30753
refl 30729
law 30755
subst 30754 28264 5 28290 30756
subst 30732 30733 30726 30752 30757
spec 28297 24860 28298
subst 30725 30729 30726 30758 30759
subst 30725 30726 30592 30727 30760
= 30218 70
refl 453
law 30763
subst 30762 452 30234 30466 30764
subst 30722 30723 30592 30761 30765
refl 454
law 30767
subst 30721 453 30592 30766 30768
subst 30686 30687 30593 30720 30769
refl 455
law 30771
subst 30685 454 30593 30770 30772
subst 30590 30594 30227 30684 30773
refl 456
law 30775
subst 30589 455 30227 30774 30776
subst 30222 30571 30508 30588 30777
subst 30222 30508 30228 30570 30778
subst 30222 30228 458 30507 30779
gen 30780
gen 30781
gen 30782
mp 462 30216 30783
intro 30784
* 10758 5
* 25823 1
s 30787
= 30786 30788
imp 30789 89
all 30790
imp 30791 89
imp 30792 89
all 30793
imp 30794 89
= 58 414
imp 30796 89
all 30797
spec 26493 199 3589
spec 270 1 3589
mp 270 30799 30800
imp 685 192
imp 26408 30802
spec 22189 17 22190
spec 30803 118 30804
+ 199 5
= 30806 17
spec 471 5 3589
+ 6 17
= 30809 1
+ 51 13
+ 174 5
= 1 30812
= 30812 1
+ 51 17
+ 30815 5
= 30816 1
+ 51 18
= 30818 266
refl 29755
law 30820
subst 30819 8 13 28479 30821
+ 30815 1
+ 51 25
= 30823 30824
spec 30272 5 30273
spec 30825 1 30826
subst 30817 29755 30811 30822 30827
= 30812 13
= 174 1
+ 5 51
spec 27618 51 27619
+ 17 51
= 1 30833
= 30833 1
s 24731
+ 17 0
s 30837
= 30838 199
add0 5
law 30840
refl 30836
law 30842
subst 30839 24731 5 30841 30843
addS 5 0
law 30845
subst 30835 30836 6 30844 30846
refl 30831
law 30848
subst 30834 30831 6 30847 30849
subst 30830 30831 28430 30832 30850
refl 7
law 30852
subst 30829 6 28430 30851 30853
subst 30814 30270 30811 30828 30854
subst 30813 7 30811 30855 30853
+ 266 5
spec 30272 1 30273
spec 30271 5 30858
= 30809 42
= 6 1
spec 15 1 3589
spec 14 51 30862
= 1 30831
= 30831 1
s 24722
= 30836 199
refl 30866
law 30868
subst 30867 24722 1 24738 30869
addS 1 0
law 30871
subst 30865 30866 199 30870 30872
refl 25760
law 30874
subst 30864 25760 199 30873 30875
subst 30861 25760 266 30863 30876
refl 30806
law 30878
subst 30860 199 266 30877 30879
subst 30810 30857 30811 30859 30880
subst 30810 30811 7 30856 30881
subst 30810 7 17 3589 30882
mp 30807 30808 30883
intro 30884
mp 473 30805 30885
mp 24694 30886 3589
mp 27640 30801 30887
* 3604 5
s 30139
= 30889 30890
imp 30891 89
all 30892
imp 30893 89
imp 30894 89
all 30895
imp 30896 89
* 10758 1
* 10757 10757
* 10757 30899
s 30900
= 30898 30901
imp 30902 89
all 30903
= 266 10757
imp 30905 89
all 30906
imp 30907 89
spec 396 430 3589
= 266 618
imp 30910 89
all 30911
imp 30912 89
imp 279 30913
imp 27813 30914
spec 286 174 3589
spec 30915 414 30916
mp 27809 30917 27834
mp 22273 30918 3589
mp 30908 30909 30919
* 3538 5
s 30124
= 30921 30922
imp 30923 89
all 30924
imp 30925 89
imp 30926 89
all 30927
imp 30928 89
* 611 17
* 611 3603
* 30930 30931
+ 30932 5
* 3604 30933
= 30934 30890
imp 30935 89
all 30936
imp 30937 89
* 333 5
* 333 10757
* 30939 30940
+ 30941 1
spec 30927 30942 3589
* 10758 30942
* 25823 30941
s 30945
= 30944 30946
spec 30936 30941 3589
= 30934 1
* 10758 30941
+ 30950 30898
* 3604 30932
+ 30952 30889
= 30953 1
+ 30950 30901
* 3603 3603
* 3603 30956
s 30957
+ 30952 30958
= 30959 1
* 563 30941
s 30961
+ 30950 30962
* 15465 30932
s 30964
+ 30952 30965
= 30966 1
+ 10758 563
* 30968 30941
s 30969
+ 3604 15465
* 30971 30932
s 30972
* 1 30932
s 30974
= 30973 30975
= 1 25852
= 25852 1
+ 333 174
* 30979 562
s 30980
+ 611 333
* 30982 569
s 30983
= 30984 1
+ 10757 563
s 30986
= 1 30971
+ 3604 1
+ 3603 1
s 30990
= 30989 30991
spec 11 10757 3589
spec 30992 563 30993
refl 30968
law 30995
subst 30988 30968 30987 30994 30996
= 30984 199
* 30982 1
+ 621 338
= 30999 31000
+ 613 5
* 31002 1
+ 3878 59
= 31003 31004
all 31005
spec 80 333 3589
spec 31006 174 31007
spec 31001 562 31008
refl 30981
law 31010
subst 30998 30980 30986 31009 31011
subst 30985 30987 30968 30997 31012
* 1 569
s 31014
= 25852 31015
+ 333 17
s 31017
= 1 30982
addS 333 17
law 31020
refl 30979
law 31022
subst 31019 30979 31018 31021 31023
= 613 199
+ 611 118
= 1 31026
refl 31017
law 31028
subst 31027 31017 133 3589 31029
refl 611
law 31031
subst 31025 133 31017 31030 31032
subst 28442 31018 30979 31024 31033
refl 25823
law 31035
subst 31016 611 30979 31034 31036
subst 30978 30981 30968 31013 31037
subst 30977 25823 30968 31038 31036
refl 30970
law 31040
subst 30976 30968 25823 31039 31041
+ 30950 30961
s 31043
+ 30952 30964
s 31045
= 31046 199
= 1 30972
* 30971 1
* 3604 1
* 15465 1
+ 31050 31051
= 31049 31052
+ 3538 5
* 31054 1
* 3538 1
+ 31056 59
= 31055 31057
all 31058
spec 80 10758 3589
spec 31059 563 31060
spec 31053 30941 31061
refl 30969
law 31063
subst 31048 30969 31043 31062 31064
refl 31044
law 31066
subst 31047 31043 30969 31065 31067
addS 30950 30961
law 31069
subst 30967 31044 30970 31068 31070
subst 30967 30970 30946 31042 31071
+ 30952 199
= 30959 31073
= 1 30964
= 30964 1
* 174 30939
* 562 30940
* 31077 31078
* 569 30931
* 1 31080
= 31081 30957
* 333 30930
= 1 31083
= 31083 1
* 174 5
* 333 31086
* 333 17
* 611 31088
= 31089 621
refl 31087
law 31091
subst 31090 31086 562 3589 31092
+ 30595 25682
+ 28921 31094
+ 5 31095
= 1 31089
= 31089 1
+ 5 28921
* 29064 31099
* 28413 28904
= 31101 1
+ 31099 31094
+ 28904 1
+ 17 30289
= 31104 31105
spec 28170 28921 28171
spec 31106 31094 31107
* 51 31099
* 118 31099
+ 31109 31110
* 51 28904
* 133 28904
+ 31112 31113
= 31114 1
+ 31099 31110
+ 28904 31113
= 31117 31104
= 31113 1
+ 25682 30595
+ 1 25064
= 30257 31121
spec 15 25682 3589
spec 31122 30595 31123
* 118 28921
+ 154 31125
* 133 28899
+ 152 31127
= 31128 1
+ 25682 31125
+ 25064 31127
= 31131 30257
= 31127 1
* 5 398
* 17 28893
= 31135 70
refl 31134
law 31137
subst 31136 398 28899 29318 31138
* 25682 17
* 25064 1
* 17 18579
= 31141 31142
spec 30325 118 30326
spec 31143 17 31144
* 154 17
* 152 118
= 31147 29413
refl 31146
law 31149
subst 31148 154 25682 29653 31150
= 1 31147
* 152 1
* 133 70
= 31153 31154
spec 29628 5 29629
spec 31155 17 31156
subst 31152 31146 31125 31157 31150
subst 31133 31146 31140 31151 31158
subst 31133 31140 31134 31145 31159
subst 31133 31134 30595 31139 31160
refl 31130
law 31162
subst 31132 31125 30595 31161 31163
+ 1 31127
= 31128 31165
refl 31126
law 31167
subst 31166 154 25682 29653 31168
subst 31129 31130 31120 31164 31169
* 133 25
+ 152 18579
= 31171 31172
* 414 8
+ 22228 1947
= 31174 31175
all 31176
spec 74 118 3589
spec 31177 5 31178
spec 31173 28921 31179
subst 31119 31126 31120 31170 31180
subst 31119 31120 31094 31124 31181
refl 31116
law 31183
subst 31118 31110 31094 31182 31184
+ 1 31113
= 31114 31186
= 31112 1
* 51 28921
+ 810 31189
+ 1332 29699
= 31191 1
+ 5 31189
+ 17 29699
= 31194 25
spec 56 28921 3589
refl 31193
law 31197
subst 31195 31189 28921 31196 31198
+ 1 29699
= 31191 31200
refl 31190
law 31202
subst 31201 810 5 29713 31203
subst 31192 31193 31099 31199 31204
spec 29720 28921 29726
subst 31188 31190 31099 31205 31206
refl 31111
law 31208
subst 31187 31109 31099 31207 31209
subst 31115 31116 31103 31185 31210
spec 29821 31099 29822
subst 31102 31111 31103 31211 31212
subst 31102 31103 31096 31108 31213
* 29064 31086
* 28413 31088
= 31216 29819
= 31088 1
* 30815 5
* 29064 17
= 31220 1
+ 810 69
+ 1332 398
= 31223 1
+ 5 69
+ 17 398
= 31226 25
refl 31225
law 31228
subst 31227 69 28921 30496 31229
= 31223 30620
refl 31222
law 31232
subst 31231 810 5 29713 31233
subst 31224 31225 31099 31230 31234
= 29800 29803
spec 28434 17 28435
spec 31236 5 31237
subst 31221 31222 31099 31235 31238
= 31088 24860
= 333 1
spec 26238 51 26239
= 1 29272
= 29272 1
= 29277 199
add0 17
law 31246
refl 30838
law 31248
subst 31245 30837 17 31247 31249
addS 17 0
law 31251
subst 31244 30838 174 31250 31252
refl 30833
law 31254
subst 31243 30833 174 31253 31255
subst 31241 30833 30815 31242 31256
refl 31086
law 31258
subst 31240 174 30815 31257 31259
subst 31218 31219 31099 31239 31260
refl 31215
law 31262
subst 31217 31086 31099 31261 31263
* 1 31088
= 31089 31265
subst 31266 333 29064 29290 31092
subst 31098 31215 31100 31264 31267
subst 31098 31100 31096 31214 31268
subst 31097 31087 31096 31269 31092
+ 5 25682
* 30815 31271
+ 17 25064
* 29064 31273
= 31274 1
+ 28921 30595
+ 31271 31276
+ 28899 30694
+ 31273 31278
= 31279 1
+ 25682 31276
+ 5 31281
+ 25064 31278
+ 17 31283
= 31284 25
= 31283 1
+ 28921 31120
+ 25064 30694
+ 28899 31288
= 31289 30289
refl 31287
law 31291
subst 31290 31120 31094 31124 31292
+ 25064 30289
+ 28899 30257
= 31294 31295
+ 904 8
+ 904 1
+ 5 31298
= 31297 31299
all 31300
spec 34 25682 3589
spec 31301 28921 31302
spec 31296 30595 31303
subst 31286 31287 31095 31293 31304
refl 31282
law 31306
subst 31285 31281 31095 31305 31307
+ 31273 1
+ 17 30257
= 31309 31310
spec 28170 25682 28171
spec 31311 31276 31312
subst 31280 31282 31096 31308 31313
* 51 31271
* 17 31271
+ 31315 31316
* 51 31273
* 118 31273
+ 31318 31319
= 31320 1
+ 31271 31316
+ 31273 31319
= 31323 31309
= 31319 1
+ 69 30730
* 118 25064
+ 398 31327
= 31328 1
+ 28921 30730
+ 28899 31327
= 31331 30289
= 31327 1
* 28921 118
spec 30363 118 30364
* 398 133
= 31336 28764
refl 30740
law 31338
subst 31337 69 28921 30496 31339
= 1 31336
spec 30638 118 30639
subst 31341 30740 30730 31342 31339
subst 31333 30740 31334 31340 31343
subst 31333 31334 30595 31335 31344
refl 31330
law 31346
subst 31332 30730 30595 31345 31347
+ 1 31327
= 31328 31349
refl 31326
law 31351
subst 31350 69 28921 30496 31352
subst 31329 31330 31276 31348 31353
* 118 25
+ 398 288
= 31355 31356
spec 29123 5 29124
spec 31357 25682 31358
subst 31325 31326 31276 31354 31359
refl 31322
law 31361
subst 31324 31316 31276 31360 31362
+ 1 31319
= 31320 31364
= 31318 1
+ 810 30399
* 51 25064
+ 1332 31368
= 31369 1
+ 5 30399
+ 17 31368
= 31372 25
spec 56 25682 3589
refl 31371
law 31375
subst 31373 30399 25682 31374 31376
+ 1 31368
= 31369 31378
refl 31367
law 31380
subst 31379 810 5 29713 31381
subst 31370 31371 31271 31377 31382
spec 29720 25682 29726
subst 31366 31367 31271 31383 31384
refl 31317
law 31386
subst 31365 31315 31271 31385 31387
subst 31321 31322 31277 31363 31388
spec 31236 31271 31237
subst 31275 31317 31277 31389 31390
subst 31275 31277 31096 31314 31391
* 30815 30939
* 29064 30930
= 31394 29800
= 30930 1
* 29064 5
* 28413 17
= 31398 1
+ 810 154
+ 1332 152
= 31401 1
+ 5 154
+ 17 152
= 31404 25
refl 31403
law 31406
subst 31405 154 25682 29653 31407
+ 1 152
= 31401 31409
refl 31400
law 31411
subst 31410 810 5 29713 31412
subst 31402 31403 31271 31408 31413
spec 29821 5 29822
subst 31399 31400 31271 31414 31415
= 30930 24860
refl 30939
law 31418
subst 31417 333 29064 29290 31419
subst 31396 31397 31271 31416 31420
refl 31393
law 31422
subst 31395 30939 31271 31421 31423
* 1 30930
= 31083 31425
refl 31077
law 31427
subst 31426 174 30815 31257 31428
subst 31085 31393 31272 31424 31429
subst 31085 31272 31096 31392 31430
subst 31085 31096 31087 31270 31431
subst 31085 31087 10757 31093 31432
subst 31084 31077 10757 31433 31428
* 3603 1
= 31435 30957
= 1 31080
= 31080 1
* 562 333
* 31439 10757
* 569 611
* 31441 3603
* 1 3603
= 31442 31443
= 2079 31014
spec 66 562 3589
spec 31445 333 31446
refl 31440
law 31448
subst 31444 31439 10757 31447 31449
= 1 31442
* 31441 1
* 569 621
= 31452 31453
* 740 5
* 31455 1
* 740 59
= 31456 31457
all 31458
spec 86 562 3589
spec 31459 333 31460
spec 31454 10757 31461
subst 31451 31440 31078 31462 31449
subst 31438 31440 30899 31450 31463
refl 31078
law 31465
subst 31437 31078 30899 31464 31466
refl 30900
law 31468
subst 31436 30899 31078 31467 31469
subst 31082 10757 31077 31434 31470
* 30930 1
* 15465 31472
* 31083 2079
= 31473 31474
* 25795 59
* 618 1800
= 31476 31477
all 31478
* 2415 59
* 2950 70
= 31480 31481
all 31482
all 31483
spec 404 174 3589
spec 31484 562 31485
spec 31479 30939 31486
spec 31475 30940 31487
subst 31076 31079 30900 31471 31488
refl 30961
law 31490
subst 31075 30961 30900 31489 31491
refl 30955
law 31493
subst 31074 30900 30961 31492 31494
subst 30960 30963 30946 31072 31495
+ 30952 1
= 30953 31497
refl 30951
law 31499
subst 31498 30898 30901 3589 31500
subst 30954 30955 30946 31496 31501
+ 30932 1
* 3604 31503
+ 30952 31050
= 31504 31505
* 3538 8
+ 30921 31056
= 31507 31508
all 31509
spec 74 10758 3589
spec 31510 30941 31511
spec 31506 1 31512
subst 30949 30951 30946 31502 31513
mp 30947 30948 31514
intro 31515
mp 30938 30943 31516
intro 31517
mp 30929 3589 31518
intro 31519
gen 31520
mp 30904 30920 31521
intro 31522
dne 31523
mp 30897 3589 31524
intro 31525
gen 31526
mp 30798 30888 31527
intro 31528
dne 31529
mp 30795 3589 31530
intro 31531
gen 31532
mp 428 3589 31533
intro 31534
dne 31535
intro 31536
intro 31537
intro 31538
intro 31539
gen 31540
gen 31541
gen 31542
gen 31543
mp 451 30785 31544
intro 31545
* 28893 69
= 31547 1
* 118 83
* 118 69
* 133 31550
= 31551 1
* 118 29225
* 152 154
= 1 31554
spec 31155 70 31156
refl 400
law 31557
subst 31555 400 31553 31556 31558
= 31551 18579
= 31550 1
* 17 154
= 1 31562
= 31562 1
= 31562 70
refl 29225
law 31566
subst 31565 70 24860 30349 31567
subst 31564 30728 30591 30749 31568
subst 31563 29225 30591 31569 31567
* 17 64
= 31125 1
* 1 69
= 31134 59
refl 31573
law 31575
subst 31574 69 28921 30496 31576
* 24860 5
spec 30341 5 30342
* 70 5
= 31146 24860
refl 31580
law 31582
subst 31581 70 24860 30349 31583
= 1 31146
spec 30324 5 30354
subst 31585 31580 31571 31586 31583
subst 31572 31580 31578 31584 31587
subst 31572 31578 31573 31579 31588
subst 31572 31573 30591 31577 31589
= 31550 288
refl 83
law 31592
subst 31591 59 64 30317 31593
subst 31561 31571 30591 31590 31594
subst 31561 30591 29225 31570 31595
refl 31549
law 31597
subst 31560 83 29225 31596 31598
subst 31552 31553 400 31559 31599
spec 29627 59 29630
subst 31548 31549 400 31600 31601
gen 31602
gen 31603
gen 31604
gen 31605
mp 405 31546 31606
intro 31607
spec 387 1 3589
mp 279 31609 3589
* 174 1
* 17 30223
s 31612
= 31611 31613
imp 31614 89
all 31615
imp 31616 89
s 59
* 6 31618
= 31619 391
spec 31615 31618 3589
s 64
* 199 31622
* 1 1
* 1 31624
s 31625
= 31623 31626
subst 5712 5 199 3589 23266
* 6 5
s 31629
* 15674 31630
= 31631 1
+ 31624 31625
+ 31624 31633
+ 31624 31634
+ 1 31635
+ 1 31636
+ 1 31637
+ 51 31638
+ 51 31639
* 199 199
* 199 31641
s 31642
* 6 6
* 6 31644
s 31645
= 1 31646
= 31646 1
+ 31639 51
+ 389 390
+ 389 31650
+ 389 31651
+ 5 31652
+ 5 31653
+ 5 31654
+ 51 31655
+ 31656 51
= 31657 1
+ 31638 51
+ 51 31659
+ 31655 51
+ 51 31661
= 31662 266
= 31661 1
+ 51 31637
+ 1 31665
spec 29756 31637 29758
+ 31637 51
+ 1 31668
+ 31654 51
+ 5 31670
= 31671 8
= 31670 1
+ 51 31636
+ 1 31674
spec 29756 31636 29758
+ 31636 51
+ 1 31677
+ 31653 51
+ 5 31679
= 31680 8
= 31679 1
+ 51 31635
+ 1 31683
spec 29756 31635 29758
+ 31635 51
+ 1 31686
+ 31652 51
+ 5 31688
= 31689 8
= 31688 1
+ 51 31634
+ 31624 31692
+ 389 266
+ 389 1
+ 51 31695
= 31694 31696
+ 30223 8
+ 30223 1
+ 5 31699
= 31698 31700
all 31701
spec 34 31624 3589
spec 31702 51 31703
spec 31697 31634 31704
+ 31634 51
+ 31624 31706
+ 31651 51
+ 389 31708
= 31709 31695
= 31708 1
+ 51 31633
+ 31624 31712
spec 31697 31633 31704
+ 31633 51
+ 31624 31715
+ 31650 51
+ 389 31717
= 31718 31695
= 31717 1
+ 51 31625
+ 31624 31721
spec 31697 31625 31704
+ 31625 51
+ 31624 31724
+ 390 51
+ 389 31726
= 31727 31695
+ 390 1
+ 1 390
= 31729 31730
spec 15 31625 3589
spec 31731 51 31732
refl 31725
law 31734
subst 31728 31724 31721 31733 31735
+ 31650 1
+ 389 31729
= 31737 31738
+ 30223 5
+ 31740 1
= 31741 31698
all 31742
spec 23 31624 3589
spec 31743 31625 31744
spec 31739 51 31745
subst 31720 31725 31722 31736 31746
subst 31720 31722 31712 31723 31747
refl 31716
law 31749
subst 31719 31715 31712 31748 31750
+ 31651 1
+ 389 31737
= 31752 31753
spec 31743 31633 31744
spec 31754 51 31755
subst 31711 31716 31713 31751 31756
subst 31711 31713 31692 31714 31757
refl 31707
law 31759
subst 31710 31706 31692 31758 31760
+ 31652 1
+ 389 31752
= 31762 31763
spec 31743 31634 31744
spec 31764 51 31765
subst 31691 31707 31693 31761 31766
subst 31691 31693 31683 31705 31767
refl 31687
law 31769
subst 31690 31686 31683 31768 31770
+ 31653 1
+ 5 31762
= 31772 31773
spec 22 31635 28213
spec 31774 51 31775
subst 31682 31687 31684 31771 31776
subst 31682 31684 31674 31685 31777
refl 31678
law 31779
subst 31681 31677 31674 31778 31780
+ 31654 1
+ 5 31772
= 31782 31783
spec 22 31636 28213
spec 31784 51 31785
subst 31673 31678 31675 31781 31786
subst 31673 31675 31665 31676 31787
refl 31669
law 31789
subst 31672 31668 31665 31788 31790
+ 31655 1
+ 5 31782
= 31792 31793
spec 22 31637 28213
spec 31794 51 31795
subst 31664 31669 31666 31791 31796
subst 31664 31666 31639 31667 31797
refl 31660
law 31799
subst 31663 31659 31639 31798 31800
+ 31656 1
+ 51 31792
= 31802 31803
spec 30272 31638 30273
spec 31804 51 31805
subst 31658 31660 31640 31801 31806
s 31639
= 1 31657
+ 31639 0
s 31810
+ 31656 0
s 31812
= 31813 199
add0 31639
law 31815
refl 31811
law 31817
subst 31814 31810 31639 31816 31818
addS 31639 0
law 31820
subst 31658 31811 31808 31819 31821
refl 31649
law 31823
subst 31809 31649 31808 31822 31824
= 31646 199
= 31645 1
+ 1 31624
+ 1 31828
+ 51 31829
* 266 31830
+ 5 389
+ 5 31832
+ 51 31833
* 28430 31834
= 31835 1
+ 1 31634
+ 31830 31837
+ 5 31651
+ 31834 31839
= 31840 1
+ 31829 31837
+ 51 31842
+ 31833 31839
+ 51 31844
= 31845 266
= 31844 1
+ 31828 31837
+ 1 31848
+ 31832 31839
+ 5 31850
= 31851 8
= 31850 1
+ 31624 31837
+ 1 31854
+ 389 31839
+ 5 31856
= 31857 8
+ 389 8
+ 5 31695
= 31859 31860
spec 31702 1 31703
spec 31861 31634 31862
refl 31855
law 31864
subst 31858 31854 31636 31863 31865
+ 31832 1
= 31867 31860
spec 22 31624 28213
spec 31868 31837 31869
subst 31853 31855 31637 31866 31870
refl 31849
law 31872
subst 31852 31848 31637 31871 31873
+ 31833 1
+ 5 31867
= 31875 31876
spec 22 31828 28213
spec 31877 31837 31878
subst 31847 31849 31638 31874 31879
refl 31843
law 31881
subst 31846 31842 31638 31880 31882
+ 31834 1
+ 51 31875
= 31884 31885
spec 30272 31829 30273
spec 31886 31837 31887
subst 31841 31843 31639 31883 31888
* 51 31830
* 1 31830
+ 31890 31891
* 51 31834
* 5 31834
+ 31893 31894
= 31895 1
+ 31830 31891
+ 31834 31894
= 31898 31884
= 31894 1
* 1 31829
+ 52 31901
* 5 31833
+ 28264 31903
= 31904 1
+ 1 31901
+ 5 31903
= 31907 8
= 31903 1
* 1 31828
+ 31624 31910
* 5 31832
+ 389 31912
= 31913 31695
* 5 8
+ 389 59
= 31915 31916
spec 73 1 28318
spec 31917 31624 31918
refl 31911
law 31920
subst 31914 31910 31633 31919 31921
spec 31917 31828 31918
subst 31909 31911 31634 31922 31923
refl 31906
law 31925
subst 31908 31901 31634 31924 31926
+ 1 31903
= 31904 31928
refl 31902
law 31930
subst 31929 52 1 28326 31931
subst 31905 31906 31837 31927 31932
spec 28333 31829 28334
subst 31900 31902 31837 31933 31934
refl 31897
law 31936
subst 31899 31891 31837 31935 31937
+ 1 31894
= 31895 31939
= 31893 1
* 51 31829
+ 25652 31942
* 51 31833
+ 25652 31944
= 31945 1
+ 51 31942
+ 51 31944
= 31948 266
= 31944 1
* 51 31828
+ 55 31951
* 51 31832
+ 810 31953
= 31954 1
+ 1 31951
+ 5 31953
= 31957 8
= 31953 1
* 51 31624
+ 55 31960
* 51 389
+ 810 31962
= 31963 1
+ 1 31960
+ 5 31962
= 31966 8
spec 56 31624 3589
refl 31965
law 31969
subst 31967 31960 31624 31968 31970
+ 1 31962
= 31963 31972
refl 31961
law 31974
subst 31973 55 1 22222 31975
subst 31964 31965 31828 31971 31976
spec 29724 1 29725
spec 29723 31624 31978
subst 31959 31961 31828 31977 31979
refl 31956
law 31981
subst 31958 31951 31828 31980 31982
+ 1 31953
= 31954 31984
refl 31952
law 31986
subst 31985 55 1 22222 31987
subst 31955 31956 31829 31983 31988
spec 29723 31828 31978
subst 31950 31952 31829 31989 31990
refl 31947
law 31992
subst 31949 31942 31829 31991 31993
+ 1 31944
= 31945 31995
refl 31943
law 31997
subst 31996 25652 51 25734 31998
subst 31946 31947 31830 31994 31999
spec 30417 31829 30418
subst 31941 31943 31830 32000 32001
refl 31892
law 32003
subst 31940 31890 31830 32002 32004
subst 31896 31897 31838 31938 32005
spec 28434 1 28435
spec 28433 31830 32007
subst 31836 31892 31838 32006 32008
subst 31836 31838 31639 31889 32009
* 266 31641
* 28430 31644
= 32012 28431
= 31644 1
* 28430 28430
= 32015 1
+ 266 31828
spec 30271 31828 30858
* 1 266
+ 30415 32019
* 51 28430
* 5 28430
+ 32021 32022
= 32023 1
+ 266 32019
+ 28430 32022
= 32026 30270
= 32022 1
+ 52 31624
+ 28264 389
+ 1 389
= 32030 32031
refl 32029
law 32033
subst 32032 52 1 28326 32034
spec 28333 1 28334
subst 32028 32029 31828 32035 32036
refl 32025
law 32038
subst 32027 32019 31828 32037 32039
+ 1 32022
= 32023 32041
= 32021 1
+ 25652 810
= 32044 1
+ 51 55
+ 51 810
= 32047 266
refl 32046
law 32049
subst 32048 55 1 22222 32050
+ 1 810
= 32044 32052
refl 30416
law 32054
subst 32053 25652 51 25734 32055
subst 32045 32046 266 32051 32056
spec 30417 1 30418
subst 32043 30416 266 32057 32058
refl 32020
law 32060
subst 32042 30415 266 32059 32061
subst 32024 32025 32017 32040 32062
spec 28433 266 32007
subst 32016 32020 32017 32063 32064
subst 32016 32017 31830 32018 32065
* 266 199
* 28430 6
= 32068 28431
refl 32067
law 32070
subst 32069 199 266 30877 32071
* 1 6
= 31644 32073
refl 31641
law 32075
subst 32074 199 266 30877 32076
subst 32014 32067 24015 32072 32077
subst 32014 24015 31830 32066 32078
refl 32011
law 32080
subst 32013 31641 31830 32079 32081
* 1 31644
= 31645 32083
refl 31642
law 32085
subst 32084 199 266 30877 32086
subst 31827 32011 31831 32082 32087
subst 31827 31831 31639 32010 32088
refl 31643
law 32090
subst 31826 31642 31639 32089 32091
subst 31648 31808 31649 31825 32092
subst 31648 31649 31640 31807 32093
subst 31647 31643 31640 32094 32091
+ 51 266
+ 51 31828
* 32096 32097
+ 51 28430
+ 51 31832
* 32099 32100
= 32101 1
+ 1 31837
+ 51 32103
+ 32097 32104
+ 5 31839
+ 51 32106
+ 32100 32107
= 32108 1
+ 31828 32104
+ 51 32110
+ 31832 32107
+ 51 32112
= 32113 266
= 32112 1
+ 31624 32104
+ 1 32116
+ 389 32107
+ 5 32118
= 32119 8
= 32118 1
+ 31624 32103
+ 51 32122
+ 389 32106
+ 51 32124
= 32125 266
= 32124 1
spec 31861 31837 31862
subst 32127 31855 31637 31866 32128
refl 32123
law 32130
subst 32126 32122 31637 32129 32131
spec 31697 32103 31704
subst 32121 32123 31665 32132 32133
refl 32117
law 32135
subst 32120 32116 31665 32134 32136
spec 31868 32104 31869
subst 32115 32117 31666 32137 32138
subst 32115 31666 31639 31667 32139
refl 32111
law 32141
subst 32114 32110 31639 32140 32142
+ 32100 1
+ 51 31867
= 32144 32145
spec 30272 31828 30273
spec 32146 32104 32147
subst 32109 32111 31640 32143 32148
* 51 32097
* 266 32097
+ 32150 32151
* 51 32100
* 28430 32100
+ 32153 32154
= 32155 1
+ 32097 32151
+ 32100 32154
= 32158 32144
= 32154 1
+ 1 31633
+ 32097 32161
+ 5 31650
+ 32100 32163
= 32164 1
+ 31828 32161
+ 51 32166
+ 31832 32163
+ 51 32168
= 32169 266
= 32168 1
+ 31624 32161
+ 1 32172
+ 389 32163
+ 5 32174
= 32175 8
spec 31861 31633 31862
refl 32173
law 32178
subst 32176 32172 31837 32177 32179
spec 31868 32161 31869
subst 32171 32173 32103 32180 32181
refl 32167
law 32183
subst 32170 32166 32103 32182 32184
spec 32146 32161 32147
subst 32165 32167 32104 32185 32186
* 1 32097
+ 32150 32188
* 5 32100
+ 32153 32190
= 32191 1
+ 32097 32188
+ 32100 32190
= 32194 32144
= 32190 1
+ 52 31910
+ 28264 31912
= 32198 1
+ 1 31910
+ 5 31912
= 32201 8
refl 32200
law 32203
subst 32202 31910 31633 31919 32204
+ 1 31912
= 32198 32206
refl 32197
law 32208
subst 32207 52 1 28326 32209
subst 32199 32200 32161 32205 32210
spec 28333 31828 28334
subst 32196 32197 32161 32211 32212
refl 32193
law 32214
subst 32195 32188 32161 32213 32215
+ 1 32190
= 32191 32217
= 32153 1
+ 25652 31951
+ 25652 31953
= 32221 1
+ 51 31951
+ 51 31953
= 32224 266
refl 32223
law 32226
subst 32225 31951 31828 31980 32227
= 32221 31984
refl 32220
law 32230
subst 32229 25652 51 25734 32231
subst 32222 32223 32097 32228 32232
spec 30417 31828 30418
subst 32219 32220 32097 32233 32234
refl 32189
law 32236
subst 32218 32150 32097 32235 32237
subst 32192 32193 32162 32216 32238
spec 28433 32097 32007
subst 32160 32189 32162 32239 32240
subst 32160 32162 32104 32187 32241
refl 32157
law 32243
subst 32159 32151 32104 32242 32244
+ 1 32154
= 32155 32246
refl 32152
law 32248
subst 32247 32150 32097 32235 32249
subst 32156 32157 32105 32245 32250
* 32099 1
+ 55 28431
= 32252 32253
spec 28434 266 28435
spec 32254 32097 32255
subst 32102 32152 32105 32251 32256
subst 32102 32105 31640 32149 32257
* 199 1
s 32259
* 32096 32260
* 32099 31630
= 32262 32252
= 31630 1
+ 31828 51
+ 31832 51
= 32266 1
+ 51 31624
+ 1 32268
spec 29756 31624 29758
+ 31624 51
+ 1 32271
+ 389 51
+ 5 32273
= 32274 8
= 31695 32031
spec 15 31624 3589
spec 32276 51 32277
refl 32272
law 32279
subst 32275 32271 32268 32278 32280
spec 31868 51 31869
subst 32267 32272 32269 32281 32282
subst 32267 32269 32097 32270 32283
s 31828
= 1 32266
+ 31828 0
s 32287
+ 31832 0
s 32289
= 32290 199
add0 31828
law 32292
refl 32288
law 32294
subst 32291 32287 31828 32293 32295
addS 31828 0
law 32297
subst 32267 32288 32285 32296 32298
refl 32265
law 32300
subst 32286 32265 32285 32299 32301
= 31630 199
= 31629 1
* 266 1
* 28430 5
= 32306 1
+ 55 31624
+ 810 389
= 32309 32031
refl 32308
law 32311
subst 32310 55 1 22222 32312
spec 28433 1 32007
subst 32307 32308 31828 32313 32314
= 31629 64
refl 32259
law 32317
subst 32316 199 266 30877 32318
subst 32304 32305 31828 32315 32319
refl 32260
law 32321
subst 32303 32259 31828 32320 32322
subst 32264 32285 32265 32302 32323
subst 32264 32265 32097 32284 32324
refl 32261
law 32326
subst 32263 32260 32097 32325 32327
* 1 31630
= 31631 32329
s 199
= 15674 1
+ 266 51
+ 28430 51
= 32334 1
+ 51 25760
+ 51 30831
= 32337 266
refl 32336
law 32339
subst 32338 25760 266 30863 32340
spec 30271 51 30858
subst 32335 32336 32096 32341 32342
s 266
= 1 32334
+ 266 0
s 32346
+ 28430 0
s 32348
= 32349 199
add0 266
law 32351
refl 32347
law 32353
subst 32350 32346 266 32352 32354
addS 266 0
law 32356
subst 32335 32347 32344 32355 32357
refl 32333
law 32359
subst 32345 32333 32344 32358 32360
= 15674 199
refl 32331
law 32363
subst 32362 199 266 30877 32364
subst 32332 32344 32333 32361 32365
subst 32332 32333 32096 32343 32366
* 32331 32260
refl 32368
law 32369
subst 32330 32331 32096 32367 32370
subst 31632 32261 32098 32328 32371
subst 31632 32098 31640 32258 32372
subst 31632 31640 31643 32095 32373
subst 31627 199 5 31628 32374
mp 31620 31621 32375
intro 32376
mp 31617 3589 32377
intro 32378
gen 32379
mp 202 31610 32380
intro 32381
dne 32382
intro 32383
gen 32384
mp 397 31608 32385
intro 32386
spec 204 1 3589
= 0 1
imp 32389 89
imp 279 32390
spec 195 0 3589
spec 32391 1 32392
mp 279 32393 3589
subst 27079 1 0 3589 27194
mp 32389 32394 32395
intro 32396
mp 198 32388 32397
intro 32398
gen 32399
mp 388 32387 32400
intro 32401
imp 366 89
all 32403
= 26887 17
imp 32405 89
all 32406
imp 32407 89
imp 32408 89
imp 666 32409
imp 32410 89
imp 32411 89
all 32412
imp 32413 89
* 199 5
spec 350 32415 3589
spec 32414 17 32416
imp 19564 89
spec 19563 1 3589
imp 26894 674
* 431 1
+ 32421 5
= 32422 562
imp 32423 89
all 32424
imp 32425 89
imp 32426 89
imp 1567 32427
imp 32428 89
imp 32429 1576
all 32430
= 359 569
imp 32432 89
all 32433
imp 32434 89
imp 32435 89
imp 357 32436
imp 32437 89
imp 32438 19574
all 32439
all 32440
spec 379 118 3589
spec 32441 17 32442
spec 32431 5 32443
spec 32420 1 32444
mp 366 32445 3589
mp 375 32419 32446
intro 32447
mp 32418 3589 32448
intro 32449
gen 32450
mp 32404 32417 32451
intro 32452
dne 32453
gen 32454
gen 32455
gen 32456
mp 386 32402 32457
intro 32458
mp 365 3589 27017
intro 32460
dne 32461
mp 357 3589 32462
mp 363 3589 3589
intro 32464
intro 32465
mp 365 3589 32466
intro 32467
dne 32468
spec 514 1 3589
= 1 27030
subst 32471 359 133 3589 27040
subst 23322 359 368 27041 32472
mp 369 32470 32473
intro 32474
mp 516 3589 32475
intro 32476
gen 32477
mp 362 32469 32478
intro 32479
dne 32480
mp 372 32463 32481
intro 32482
intro 32483
gen 32484
gen 32485
gen 32486
gen 32487
mp 380 32459 32488
intro 32489
= 339 174
imp 32491 89
all 32492
imp 32493 89
imp 32494 89
imp 337 32495
imp 32496 89
imp 32497 89
all 32498
imp 32499 89
imp 349 32500
all 32501
+ 31611 5
= 32503 0
imp 32504 89
all 32505
imp 32506 89
imp 32507 89
imp 22180 32508
imp 32509 89
imp 32510 89
all 32511
imp 32512 89
ind 349
+ 58 0
= 32515 0
imp 32516 89
all 32517
imp 32518 89
imp 32519 89
imp 270 32520
imp 32521 89
spec 32511 0 3589
mp 270 3589 30800
* 199 0
+ 32525 0
= 32526 0
spec 32517 0 3589
* 6 0
+ 32529 0
= 32530 1
mul0 199
law 32532
add0 32525
law 32534
subst 32531 32525 0 32533 32535
mp 32527 32528 32536
intro 32537
mp 32519 32524 32538
intro 32539
mp 32522 32523 32540
intro 32541
mp 32513 32514 32542
+ 621 5
= 32544 333
imp 32545 89
all 32546
imp 32547 89
imp 32548 89
imp 22615 32549
imp 32550 89
imp 32551 89
all 32552
imp 32553 89
mp 343 3589 3589
intro 32555
intro 32556
mp 345 3589 32557
intro 32558
dne 32559
+ 3878 5
= 32561 611
imp 32562 89
all 32563
imp 32564 89
imp 32565 89
imp 1931 32566
imp 32567 89
imp 32568 89
all 32569
imp 32570 89
= 6 333
imp 32572 89
= 13393 611
imp 32574 89
all 32575
imp 32576 89
+ 621 174
= 32578 333
imp 32579 89
all 32580
imp 32581 89
imp 32582 89
imp 32577 32583
imp 32584 89
spec 32569 6 3589
imp 30830 89
= 13398 5
imp 32588 89
all 32589
imp 32590 89
imp 32587 32591
imp 13406 32592
spec 216 6 3589
spec 32593 333 32594
mp 26429 32595 3589
mp 32573 32596 3589
mp 32577 3589 32597
+ 338 6
= 32599 174
spec 32580 1 3589
+ 618 174
= 32602 1
s 339
s 27062
= 32605 199
refl 32604
law 32607
subst 32606 339 17 3589 32608
addS 338 5
law 32610
subst 32603 32604 174 32609 32611
mp 32600 32601 32612
intro 32613
mp 32582 32598 32614
intro 32615
mp 32585 32586 32616
intro 32617
mp 32571 3589 32618
intro 32619
+ 621 0
= 32621 333
imp 32622 89
all 32623
imp 32624 89
imp 32625 89
imp 27813 32626
imp 32627 89
spec 32569 0 3589
spec 270 118 3589
mp 27813 3589 32630
* 333 199
+ 32632 0
= 32633 174
spec 32623 199 3589
+ 27492 0
= 32636 1
+ 338 333
= 27337 1
+ 64 1
+ 64 174
= 32640 32641
= 1 174
refl 6
law 32644
subst 32643 6 333 3589 32645
refl 333
law 32647
subst 3645 333 6 32646 32648
+ 58 6
refl 32650
law 32651
subst 32642 6 333 32649 32652
subst 32639 32599 174 32612 32653
mulS 333 1
law 32655
add0 32632
law 32657
subst 32637 32632 32638 32656 32658
subst 32637 32638 174 32654 32659
mp 32634 32635 32660
intro 32661
mp 32625 32631 32662
intro 32663
mp 32628 32629 32664
intro 32665
mp 32571 3589 32666
intro 32667
mp 32573 32620 32668
intro 32669
dne 32670
mp 32571 3589 32671
intro 32672
gen 32673
mp 342 32560 32674
intro 32675
dne 32676
intro 32677
mp 345 3589 27229
intro 32679
dne 32680
mp 337 32678 32681
mp 32554 3589 32682
intro 32683
gen 32684
mp 348 3589 32685
intro 32686
dne 32687
intro 32688
gen 32689
mp 32502 32543 32690
gen 32691
mp 351 32490 32692
intro 32693
= 8 333
imp 32695 89
all 32696
imp 32697 89
imp 32698 318
imp 279 32699
all 32700
imp 32701 322
imp 32702 89
imp 32703 89
imp 279 32704
imp 32705 89
imp 32706 89
all 32707
imp 32708 89
imp 330 32709
all 32710
= 8 0
imp 32712 89
all 32713
imp 32714 89
imp 32715 318
imp 279 32716
all 32717
imp 32718 206
imp 32719 89
imp 32720 89
imp 279 32721
imp 32722 89
imp 32723 89
all 32724
imp 32725 89
ind 330
= 59 174
imp 32728 89
all 32729
imp 32730 89
imp 32715 32731
imp 279 32732
all 32733
imp 108 89
imp 32734 32735
imp 32736 89
imp 32737 89
imp 270 32738
imp 32739 89
spec 32724 199 3589
= 266 0
imp 32742 89
all 32743
imp 32744 89
spec 187 0 3589
spec 22317 1 22318
spec 22316 0 32747
mp 279 32748 3589
mp 32715 32749 3589
mp 32745 32746 32750
intro 32751
dne 32752
intro 32753
intro 32754
gen 32755
mp 32734 3589 32756
mp 108 32757 26869
intro 32758
mp 32737 32524 32759
intro 32760
mp 32740 32741 32761
intro 32762
mp 32726 32727 32763
= 8 611
imp 32765 89
all 32766
imp 32767 89
imp 32768 318
imp 279 32769
all 32770
imp 685 89
imp 32771 32772
imp 32773 89
imp 32774 89
imp 279 32775
imp 32776 89
imp 32777 89
all 32778
imp 32779 89
* 5 174
= 266 32781
imp 32782 89
all 32783
imp 32784 89
* 17 333
= 59 32786
imp 32787 89
all 32788
imp 32789 89
imp 32698 32790
imp 279 32791
all 32792
= 119 32781
imp 32794 89
all 32795
imp 32796 89
imp 32797 89
imp 32793 32798
imp 32799 89
imp 32800 89
imp 32785 32801
imp 32802 89
spec 32778 32073 3589
= 266 174
imp 32805 89
all 32806
imp 32807 89
spec 286 1 3589
spec 285 6 32809
mp 279 32810 3589
spec 270 5 3589
mp 32808 32811 32812
mp 32785 3589 32813
imp 32643 89
= 70 118
imp 32816 89
all 32817
imp 32818 89
= 70 154
imp 32820 89
all 32821
imp 32822 89
imp 32819 32823
spec 299 1 3589
spec 298 5 32825
spec 32824 174 32826
imp 413 466
imp 279 32828
spec 32829 1 3589
mp 279 32830 3589
spec 301 17 30105
spec 215 174 27596
mp 32698 32833 3589
mp 32815 32834 3589
mp 337 32832 32835
mp 314 32831 32836
mp 318 32827 32837
mp 32790 3589 32838
intro 32839
= 64 32781
spec 32788 5 3589
= 24860 32786
subst 27079 1 174 3589 27194
* 1 333
= 338 32845
spec 66 174 3589
spec 32846 5 32847
subst 32843 174 1 32844 32848
mp 32841 32842 32849
intro 32850
mp 32790 3589 32851
intro 32852
mp 32815 32840 32853
intro 32854
dne 32855
intro 32856
intro 32857
gen 32858
mp 32793 3589 32859
= 8 32781
imp 32861 89
all 32862
imp 32863 89
spec 26230 1 26231
spec 27755 32073 32865
mp 127 32866 3589
spec 309 1 3589
spec 308 6 32868
mp 32808 32869 32812
mp 32864 32867 32870
mp 32797 32860 32871
intro 32872
mp 32800 32814 32873
intro 32874
mp 32803 32804 32875
intro 32876
intro 32877
mp 127 3589 3589
intro 32879
intro 32880
mp 323 3589 32881
intro 32882
dne 32883
mp 127 32878 32884
intro 32885
mp 321 3589 3589
intro 32887
intro 32888
mp 323 3589 32889
intro 32890
dne 32891
mp 321 32886 32892
intro 32893
mp 324 3589 3589
intro 32895
intro 32896
mp 326 3589 32897
intro 32898
dne 32899
mp 324 32894 32900
intro 32901
mp 326 3589 26386
intro 32903
dne 32904
mp 279 32902 32905
intro 32906
mp 327 32907 3589
mp 32780 3589 32908
intro 32909
gen 32910
mp 329 3589 32911
intro 32912
dne 32913
intro 32914
gen 32915
mp 32711 32764 32916
gen 32917
mp 332 32694 32918
intro 32919
+ 28267 1
= 32921 69
imp 32922 89
all 32923
imp 32924 89
= 25 28267
imp 32926 89
all 32927
imp 32928 89
= 119 29109
imp 32930 89
all 32931
imp 32932 89
+ 29109 1
= 32934 5
imp 32935 89
all 32936
imp 32937 89
imp 32938 127
imp 32933 32939
spec 27756 28264 27757
spec 32940 59 32941
= 5 28264
spec 27599 28264 27600
= 1 28267
refl 28264
law 32946
subst 32945 28264 5 28290 32947
mp 32943 32944 32948
mp 32929 32942 32949
= 32934 154
imp 32951 89
all 32952
imp 32953 89
imp 279 32954
imp 29930 32955
= 153 29120
imp 32957 89
all 32958
imp 32959 89
imp 114 32960
imp 27805 32961
all 32962
= 10300 118
imp 32964 89
all 32965
imp 32966 89
* 414 17
+ 32968 1
= 32969 154
imp 32970 89
all 32971
imp 32972 89
imp 114 32973
imp 32967 32974
all 32975
all 32976
spec 163 5 3589
spec 32977 5 32978
spec 32963 51 32979
spec 32956 1 32980
mp 26421 32981 26423
mp 279 32982 3589
mp 32925 32950 32983
intro 32984
gen 32985
gen 32986
mp 310 32920 32987
intro 32988
+ 30833 1
= 32990 30831
imp 32991 89
all 32992
imp 32993 89
= 28988 18
imp 32995 89
all 32996
imp 32997 89
imp 32998 27753
all 32999
spec 172 5 3589
spec 33000 1 33001
spec 170 51 33002
= 175 30831
imp 33004 89
all 33005
imp 33006 89
= 32990 174
imp 33008 89
all 33009
imp 33010 89
+ 29272 1
= 33012 333
imp 33013 89
all 33014
imp 33015 89
= 33012 5
imp 33017 89
all 33018
imp 33019 89
imp 13406 33020
imp 33016 33021
+ 28443 1
= 33023 17
imp 33024 89
all 33025
imp 33026 89
= 33023 5
imp 33028 89
all 33029
imp 33030 89
imp 114 33031
imp 33027 33032
all 33033
spec 131 30831 3589
spec 33034 6 33035
spec 33022 25760 33036
= 30831 6
imp 30835 33020
spec 116 30831 3589
spec 33039 6 33040
subst 32643 6 28430 30851 32645
subst 30835 28430 6 33042 30832
mp 33038 33041 33043
mp 33011 33037 33044
= 7 30831
imp 33046 89
all 33047
imp 33048 89
= 715 174
imp 33050 89
all 33051
imp 33052 89
imp 192 13406
imp 33053 33054
spec 22482 199 22483
spec 33055 25760 33056
mp 179 33057 3589
= 199 25760
imp 30861 192
spec 116 199 3589
spec 33060 25760 33061
subst 30864 25760 266 30863 30875
subst 30861 266 25760 33063 30877
mp 33059 33062 33064
mp 33049 33058 33065
mp 33007 33045 33066
mp 32994 33003 33067
intro 33068
gen 33069
gen 33070
mp 303 32989 33071
intro 33072
= 18579 398
imp 33074 89
all 33075
imp 33076 89
* 118 64
= 33078 69
spec 33075 64 3589
* 133 28921
= 33081 1
* 288 5
* 29120 17
= 33084 24860
refl 33083
law 33086
subst 33085 288 17 3589 33087
= 1 33084
spec 29628 1 29629
spec 29155 5 33090
subst 33089 33083 33078 33091 33087
subst 33082 33083 69 33088 33092
mp 33079 33080 33093
intro 33094
mp 33077 3589 33095
intro 33096
gen 33097
mp 291 3589 33098
intro 33099
dne 33100
intro 33101
gen 33102
gen 33103
gen 33104
mp 300 33073 33105
intro 33106
+ 25652 1
= 33108 69
imp 33109 89
all 33110
imp 33111 89
= 266 25652
imp 33113 89
all 33114
imp 33115 89
= 33108 5
imp 33117 89
all 33118
imp 33119 89
imp 33120 279
imp 33116 33121
spec 22317 25652 22318
spec 33122 59 33123
= 51 25652
= 51 1
imp 33126 279
spec 116 51 3589
spec 33127 25652 33128
= 1 25652
refl 25652
law 33131
subst 33130 25652 51 25734 33132
mp 33125 33129 33133
mp 33116 33124 33134
= 33108 154
imp 33136 89
all 33137
imp 33138 89
imp 279 33139
imp 543 33140
= 22208 29120
imp 33142 89
all 33143
imp 33144 89
imp 114 33145
imp 409 33146
all 33147
spec 22300 5 22301
spec 33148 51 33149
spec 33141 1 33150
mp 275 33151 3589
mp 279 33152 3589
mp 33112 33135 33153
intro 33154
intro 33155
gen 33156
gen 33157
mp 287 33107 33158
intro 33159
imp 97 270
spec 181 0 3589
spec 33161 1 33162
mp 97 33163 29894
gen 33164
mp 271 33160 33165
intro 33166
= 244 119
= 26237 13
imp 33169 256
= 27064 13
imp 33171 9036
all 33172
spec 46 17 3589
spec 33173 1 33174
spec 33170 118 33175
= 222 1
= 13 26052
subst 5712 5 118 10847 23266
refl 119
law 33180
subst 33178 118 5 33179 33181
subst 33177 8 119 33182 3589
mp 33168 33176 33183
mp 257 9775 33184
intro 33185
intro 33186
+ 245 5
= 246 33188
= 27064 42
imp 33190 9786
spec 27070 5 27071
spec 33191 245 33192
+ 31624 17
+ 229 17
= 33194 33195
= 1 18
= 1 222
refl 244
law 33199
subst 33198 244 8 3589 33200
refl 8
law 33202
subst 33197 8 244 33201 33203
refl 33188
law 33205
subst 33196 244 8 33204 33206
subst 9817 248 33188 33207 3589
mp 33189 33193 33208
mp 256 33187 33209
intro 33210
= 222 25
imp 9785 33212
= 9792 8
imp 9795 33214
all 33215
= 9803 8
imp 9806 33217
all 33218
all 33219
spec 254 118 3589
spec 33220 17 33221
spec 33216 5 33222
spec 33213 1 33223
mp 249 33224 3589
mp 250 33211 33225
intro 33226
gen 33227
gen 33228
gen 33229
gen 33230
mp 265 33167 33231
intro 33232
+ 222 1
= 33234 18
imp 33235 89
all 33236
imp 33237 89
imp 33238 89
= 2851 230
imp 33240 89
all 33241
imp 33242 89
= 9059 5
imp 33244 89
all 33245
imp 33246 89
imp 9088 89
imp 33247 33248
spec 195 248 3589
spec 33249 246 33250
s 18
+ 33252 1
= 33253 222
imp 33254 89
all 33255
imp 33256 89
s 244
+ 33258 1
= 33259 525
imp 33260 89
all 33261
imp 33262 89
* 525 525
+ 33264 414
= 9059 33265
imp 33266 89
all 33267
imp 33268 89
imp 33263 33269
s 8301
+ 33271 1
= 33272 18
imp 33273 89
all 33274
imp 33275 89
s 8303
+ 33277 1
= 33278 234
imp 33279 89
all 33280
imp 33281 89
imp 33276 33282
all 33283
all 33284
spec 242 5 3589
spec 33285 1 33286
spec 240 118 33287
spec 33270 17 33288
= 8 244
imp 33290 89
= 19 222
imp 33292 89
all 33293
imp 33294 89
+ 244 1
= 33296 5
imp 33297 89
all 33298
imp 33299 89
= 18 1
imp 33301 89
= 33259 5
imp 33303 89
all 33304
imp 33305 89
imp 33302 33306
imp 33300 33307
spec 216 8 3589
spec 33308 244 33309
+ 9792 1
= 33311 5
imp 33312 89
all 33313
imp 33314 89
imp 33315 89
= 8 9792
imp 33317 89
all 33318
imp 33319 89
imp 33316 33320
spec 212 244 3589
spec 33321 8 33322
mp 33239 33323 3589
mp 33295 33310 33324
subst 33197 8 244 3589 33203
mp 250 3589 33326
intro 33327
mp 33291 33325 33328
mp 33257 33289 33329
mp 33243 33251 33330
= 1 230
refl 246
law 33333
subst 33332 246 248 3589 33334
mp 9025 33331 33335
mp 89 3589 33336
intro 33337
= 9846 5
imp 33339 89
all 33340
imp 33341 89
imp 9817 89
imp 33342 33343
spec 195 246 3589
spec 33344 248 33345
s 9792
+ 33347 1
= 33348 141
imp 33349 89
all 33350
imp 33351 89
= 9846 21943
imp 33353 89
all 33354
imp 33355 89
imp 33352 33356
s 8700
+ 33358 1
= 33359 18
imp 33360 89
all 33361
imp 33362 89
= 8704 234
imp 33364 89
all 33365
imp 33366 89
imp 33363 33367
all 33368
s 28064
+ 33370 1
= 33371 18
imp 33372 89
all 33373
imp 33374 89
* 28064 28064
+ 33376 569
s 33377
+ 33378 1
= 33379 234
imp 33380 89
all 33381
imp 33382 89
imp 33375 33383
all 33384
all 33385
spec 242 118 3589
spec 33386 17 33387
spec 33369 5 33388
spec 33357 1 33389
imp 250 89
imp 33177 89
= 33348 5
imp 33393 89
all 33394
imp 33395 89
imp 33392 33396
imp 33315 33397
spec 216 244 3589
spec 33398 8 33399
mp 33238 33400 3589
mp 33391 33401 3589
mp 228 33390 33402
mp 238 33346 33403
mp 249 33404 3589
mp 89 3589 33405
intro 33406
mp 33239 33338 33407
intro 33408
dne 33409
intro 33410
dne 33411
intro 33412
gen 33413
gen 33414
gen 33415
gen 33416
mp 255 33233 33417
intro 33418
+ 229 222
s 33420
+ 33421 1
= 33422 234
imp 33423 89
all 33424
imp 33425 89
= 232 33421
imp 33427 89
all 33428
imp 33429 89
+ 9793 9792
s 33431
= 9846 33432
imp 33433 89
all 33434
imp 33435 89
+ 33432 1
= 33437 5
imp 33438 89
all 33439
imp 33440 89
imp 33441 33342
imp 33436 33442
= 8704 17
imp 33444 89
all 33445
imp 33446 89
= 8704 5
imp 33448 89
all 33449
imp 33450 89
imp 114 33451
imp 33447 33452
all 33453
+ 245 244
s 33455
spec 131 9058 3589
spec 33454 33456 33457
spec 33443 248 33458
+ 230 1
= 33460 33420
imp 33461 89
all 33462
imp 33463 89
+ 9794 1
= 33465 5
imp 33466 89
all 33467
imp 33468 89
= 9846 6
imp 33470 89
all 33471
imp 33472 89
imp 33469 33473
spec 181 246 3589
spec 33474 33455 33475
= 134 222
imp 33477 89
all 33478
imp 33479 89
+ 229 1
= 33481 229
imp 33482 89
all 33483
imp 33484 89
+ 9793 1
= 33486 9793
imp 33487 89
all 33488
imp 33489 89
+ 9793 5
= 33465 33491
imp 33492 89
all 33493
imp 33494 89
imp 25976 33495
imp 33490 33496
+ 8701 1
= 33498 8701
imp 33499 89
all 33500
imp 33501 89
+ 8701 17
+ 33503 1
+ 8701 5
= 33504 33505
imp 33506 89
all 33507
imp 33508 89
imp 114 33509
imp 33502 33510
all 33511
+ 10107 1
= 33513 118
imp 33514 89
all 33515
imp 33516 89
+ 10107 17
+ 33518 1
= 33519 141
imp 33520 89
all 33521
imp 33522 89
imp 114 33523
imp 33517 33524
all 33525
all 33526
spec 150 245 3589
spec 33527 245 33528
spec 33512 118 33529
spec 33497 244 33530
spec 92 245 3589
mp 33485 33531 33532
= 10300 525
imp 33534 89
all 33535
imp 33536 89
spec 103 118 3589
spec 33537 17 33538
mp 33480 33533 33539
mp 33464 33476 33540
mp 33430 33459 33541
* 223 223
+ 33543 1
= 33544 234
imp 33545 89
all 33546
imp 33547 89
= 33422 33543
imp 33549 89
all 33550
imp 33551 89
* 33347 33347
= 33437 33553
imp 33554 89
all 33555
imp 33556 89
+ 33553 1
= 33558 5
imp 33559 89
all 33560
imp 33561 89
imp 33562 33441
imp 33557 33563
+ 8701 8700
s 33565
+ 33566 1
= 33567 17
imp 33568 89
all 33569
imp 33570 89
= 33567 5
imp 33572 89
all 33573
imp 33574 89
imp 114 33575
imp 33571 33576
all 33577
* 33258 33258
spec 131 33456 3589
spec 33578 33579 33580
spec 33564 248 33581
+ 33456 244
= 33583 33579
spec 33550 244 3589
+ 33421 222
= 33586 1
+ 118 28901
+ 118 33588
+ 28899 33589
+ 28899 33590
+ 30223 33591
+ 17 33592
+ 17 33593
+ 51 33594
= 1 33543
= 33543 1
+ 17 118
+ 51 33598
* 33599 33599
+ 118 133
+ 51 33601
* 33602 33602
= 33603 1
+ 28899 33588
+ 28899 33605
+ 30223 33606
+ 17 33607
+ 33599 33608
+ 133 28925
+ 28923 33610
+ 28923 33611
+ 28901 33612
+ 118 33613
+ 33602 33614
= 33615 1
+ 33598 33608
+ 51 33617
+ 33601 33614
+ 51 33619
= 33620 266
= 33619 1
+ 118 33608
+ 17 33623
+ 133 33614
+ 118 33625
= 33626 119
= 33625 1
+ 118 33607
+ 17 33629
+ 133 33613
+ 118 33631
= 33632 119
= 33631 1
+ 118 33606
+ 30223 33635
+ 133 33612
+ 28901 33637
+ 28901 1
= 33638 33639
= 33637 1
+ 118 33605
+ 28899 33642
+ 133 33611
+ 28923 33644
= 33645 28977
+ 133 28977
+ 28923 134
= 33647 33648
spec 28679 28899 28680
spec 33649 33588 33650
refl 33643
law 33652
subst 33646 33642 33590 33651 33653
spec 33649 33605 33650
subst 33641 33643 33591 33654 33655
refl 33636
law 33657
subst 33640 33635 33591 33656 33658
+ 133 33639
+ 28901 134
= 33660 33661
spec 28679 30223 28680
spec 33662 33606 33663
subst 33634 33636 33592 33659 33664
refl 33630
law 33666
subst 33633 33629 33592 33665 33667
+ 133 119
+ 118 134
= 33669 33670
spec 28679 17 28680
spec 33671 33607 33672
subst 33628 33630 33593 33668 33673
refl 33624
law 33675
subst 33627 33623 33593 33674 33676
+ 33601 1
= 33678 33670
spec 28990 118 28991
spec 33679 33608 33680
subst 33622 33624 33594 33677 33681
refl 33618
law 33683
subst 33621 33617 33594 33682 33684
+ 33602 1
+ 51 33678
= 33686 33687
spec 30272 33598 30273
spec 33688 33608 33689
subst 33616 33618 33595 33685 33690
* 51 33599
* 33598 33599
+ 33692 33693
* 51 33602
* 33601 33602
+ 33695 33696
= 33697 1
+ 33599 33693
+ 33602 33696
= 33700 33686
= 33696 1
+ 30223 28899
+ 17 33703
+ 33704 33605
+ 28901 28923
+ 118 33706
+ 33707 33611
= 33708 1
+ 33703 33605
+ 17 33710
+ 33706 33611
+ 118 33712
= 33713 119
+ 33706 1
+ 28901 28977
= 33715 33716
+ 28925 5
+ 33718 1
+ 28925 8
= 33719 33720
all 33721
spec 23 30223 3589
spec 33722 28899 33723
spec 33717 33605 33724
refl 33711
law 33726
subst 33714 33710 33607 33725 33727
+ 33707 1
+ 118 33715
= 33729 33730
spec 28990 33703 28991
spec 33731 33605 33732
subst 33709 33711 33608 33728 33733
* 17 33599
* 118 33599
+ 33735 33736
* 118 33602
* 133 33602
+ 33738 33739
= 33740 1
+ 33704 33736
+ 33707 33739
= 33743 33729
= 33739 1
+ 28899 28901
+ 118 33746
spec 33649 28901 33650
* 118 33598
+ 29109 33749
* 133 51
* 133 33601
+ 33751 33752
= 33753 1
+ 118 33749
+ 133 33752
= 33756 134
= 33752 1
+ 398 28901
+ 28893 28925
+ 1 28925
= 33760 33761
refl 33759
law 33763
subst 33762 398 28899 29318 33764
* 133 119
+ 28893 18579
= 33766 33767
spec 31177 17 31178
spec 33768 118 33769
subst 33758 33759 33746 33765 33770
refl 33755
law 33772
subst 33757 33749 33746 33771 33773
+ 1 33752
= 33753 33775
spec 53 118 3589
refl 33750
law 33778
subst 33776 29109 118 33777 33779
subst 33754 33755 33747 33774 33780
* 133 266
+ 33751 18579
= 33782 33783
spec 31177 51 31178
spec 33784 33598 33785
subst 33745 33750 33747 33781 33786
subst 33745 33747 33605 33748 33787
refl 33742
law 33789
subst 33744 33736 33605 33788 33790
+ 1 33739
= 33740 33792
= 33738 1
* 17 33598
+ 28267 33795
* 118 33601
+ 29109 33797
= 33798 1
+ 17 33795
+ 118 33797
= 33801 119
* 118 119
+ 28901 288
= 33803 33804
spec 29123 17 29124
spec 33805 118 33806
refl 33800
law 33808
subst 33802 33795 33703 33807 33809
+ 1 33797
= 33798 33811
refl 33796
law 33813
subst 33812 28267 17 29112 33814
subst 33799 33800 33704 33810 33815
spec 29118 33598 29125
subst 33794 33796 33704 33816 33817
refl 33737
law 33819
subst 33793 33735 33704 33818 33820
subst 33741 33742 33705 33791 33821
* 33601 1
+ 288 18579
= 33823 33824
* 26052 1
+ 18579 59
= 33826 33827
all 33828
spec 80 17 3589
spec 33829 118 33830
spec 33825 33599 33831
subst 33702 33737 33705 33822 33832
subst 33702 33705 33608 33734 33833
refl 33699
law 33835
subst 33701 33693 33608 33834 33836
+ 1 33696
= 33697 33838
= 33695 1
* 51 33598
+ 25652 33841
* 51 33601
+ 25652 33843
= 33844 1
+ 51 33841
+ 51 33843
= 33847 266
= 33843 1
+ 1332 22250
+ 22250 25209
= 33851 1
+ 17 22250
+ 118 25209
= 33854 119
refl 33853
law 33856
subst 33855 22250 118 27796 33857
+ 1 25209
= 33851 33859
spec 56 17 3589
refl 33850
law 33862
subst 33860 1332 17 33861 33863
subst 33852 33853 33598 33858 33864
* 51 119
+ 22250 55
= 33866 33867
spec 29724 17 29725
spec 33868 118 33869
subst 33849 33850 33598 33865 33870
refl 33846
law 33872
subst 33848 33841 33598 33871 33873
+ 1 33843
= 33844 33875
refl 33842
law 33877
subst 33876 25652 51 25734 33878
subst 33845 33846 33599 33874 33879
spec 30417 33598 30418
subst 33840 33842 33599 33880 33881
refl 33694
law 33883
subst 33839 33692 33599 33882 33884
subst 33698 33699 33609 33837 33885
* 33602 1
+ 55 33823
= 33887 33888
spec 28434 33598 28435
spec 33889 33599 33890
subst 33604 33694 33609 33886 33891
subst 33604 33609 33595 33691 33892
* 33599 33258
* 33602 223
= 33895 33887
= 223 1
+ 33598 51
+ 33601 51
= 33899 1
+ 17 29064
+ 118 266
+ 51 119
= 33902 33903
spec 28968 51 28969
spec 33904 118 33905
+ 17 29272
+ 118 28443
= 33908 119
refl 33907
law 33910
subst 33909 29272 29064 29273 33911
spec 33679 51 33680
subst 33900 33907 33901 33912 33913
subst 33900 33901 33599 33906 33914
s 33598
= 1 33899
+ 33598 0
s 33918
+ 33601 0
s 33920
= 33921 199
add0 33598
law 33923
refl 33919
law 33925
subst 33922 33918 33598 33924 33926
addS 33598 0
law 33928
subst 33900 33919 33916 33927 33929
refl 33898
law 33931
subst 33917 33898 33916 33930 33932
= 223 199
spec 28667 17 28668
refl 33258
law 33936
subst 33934 244 33598 33935 33937
subst 33897 33916 33898 33933 33938
subst 33897 33898 33599 33915 33939
refl 33894
law 33941
subst 33896 33258 33599 33940 33942
* 1 223
= 33543 33944
refl 33579
law 33946
subst 33945 33258 33599 33940 33947
subst 33597 33894 33600 33943 33948
subst 33597 33600 33595 33893 33949
subst 33596 33579 33595 33950 33947
+ 51 33608
+ 33952 33598
+ 51 33614
+ 33954 33601
= 33955 1
+ 33608 33598
+ 51 33957
+ 33614 33601
+ 51 33959
= 33960 266
= 33959 1
+ 33607 33598
+ 17 33963
+ 33613 33601
+ 118 33965
= 33966 119
= 33965 1
+ 17 33591
+ 30223 33969
+ 28901 119
+ 118 33639
= 33971 33972
+ 28925 1
+ 5 33974
= 33720 33975
all 33976
spec 34 30223 3589
spec 33977 17 33978
spec 33973 33591 33979
+ 33606 33598
+ 30223 33981
+ 33612 33601
+ 28901 33983
= 33984 33639
= 33983 1
+ 17 33590
+ 28899 33987
+ 28923 119
= 33989 28986
spec 29522 17 29523
spec 33990 33590 33991
+ 33605 33598
+ 28899 33993
+ 33611 33601
+ 28923 33995
= 33996 28977
= 33995 1
+ 17 33589
+ 28899 33999
spec 33990 33589 33991
+ 33588 33598
+ 28899 34002
+ 33610 33601
+ 28923 34004
= 34005 28977
= 34004 1
+ 17 33588
+ 118 34008
spec 33671 33588 33672
+ 28901 33598
+ 118 34011
+ 28925 33601
+ 133 34013
= 34014 134
= 34013 1
+ 28901 118
+ 17 34017
+ 28925 133
+ 118 34019
= 34020 119
= 33974 33761
spec 15 28901 3589
spec 34022 118 34023
refl 34018
law 34025
subst 34021 34017 33588 34024 34026
+ 28925 119
+ 118 33974
= 34028 34029
+ 29002 8
+ 29002 1
+ 5 34032
= 34031 34033
all 34034
spec 34 28901 3589
spec 34035 17 34036
spec 34030 118 34037
subst 34016 34018 34008 34027 34038
refl 34012
law 34040
subst 34015 34011 34008 34039 34041
+ 33610 1
+ 133 33974
= 34043 34044
+ 525 1
= 34046 28676
all 34047
spec 23 118 3589
spec 34048 28901 34049
spec 34045 33598 34050
subst 34007 34012 34009 34042 34051
subst 34007 34009 33999 34010 34052
refl 34003
law 34054
subst 34006 34002 33999 34053 34055
+ 33611 1
+ 28923 34043
= 34057 34058
+ 28094 5
+ 34060 1
= 34061 29518
all 34062
spec 23 28899 3589
spec 34063 33588 34064
spec 34059 33598 34065
subst 33998 34003 34000 34056 34066
subst 33998 34000 33987 34001 34067
refl 33994
law 34069
subst 33997 33993 33987 34068 34070
+ 33612 1
+ 28923 34057
= 34072 34073
spec 34063 33605 34064
spec 34074 33598 34075
subst 33986 33994 33988 34071 34076
subst 33986 33988 33969 33992 34077
refl 33982
law 34079
subst 33985 33981 33969 34078 34080
+ 33613 1
+ 28901 34072
= 34082 34083
spec 33722 33606 33723
spec 34084 33598 34085
subst 33968 33982 33970 34081 34086
subst 33968 33970 33593 33980 34087
refl 33964
law 34089
subst 33967 33963 33593 34088 34090
+ 33614 1
+ 118 34082
= 34092 34093
spec 28990 33607 28991
spec 34094 33598 34095
subst 33962 33964 33594 34091 34096
refl 33958
law 34098
subst 33961 33957 33594 34097 34099
+ 33954 1
+ 51 34092
= 34101 34102
spec 30272 33608 30273
spec 34103 33598 34104
subst 33956 33958 33595 34100 34105
+ 33952 244
+ 33954 222
= 34108 34101
refl 34107
law 34110
subst 34109 244 33598 33935 34111
+ 1 222
= 33586 34113
= 33421 1
+ 33608 51
+ 33614 51
= 34117 1
+ 51 33607
+ 17 34119
spec 33904 33607 33905
+ 33607 51
+ 17 34122
+ 33613 51
+ 118 34124
= 34125 119
= 34124 1
+ 51 33606
+ 30223 34128
+ 28901 266
+ 51 33639
= 34130 34131
spec 33977 51 33978
spec 34132 33606 34133
+ 33606 51
+ 30223 34135
+ 33612 51
+ 28901 34137
= 34138 33639
= 34137 1
+ 51 33605
+ 28899 34141
+ 28923 266
+ 51 28977
= 34143 34144
spec 29522 51 29523
spec 34145 33605 34146
+ 33605 51
+ 28899 34148
+ 33611 51
+ 28923 34150
= 34151 28977
= 34150 1
+ 51 33588
+ 28899 34154
spec 34145 33588 34146
+ 33588 51
+ 28899 34157
+ 33610 51
+ 28923 34159
= 34160 28977
= 34159 1
+ 51 28901
+ 118 34163
+ 133 266
+ 51 134
= 34165 34166
spec 28679 51 28680
spec 34167 28901 34168
+ 28901 51
+ 118 34170
+ 28925 51
+ 133 34172
= 34173 134
spec 34022 51 34023
refl 34171
law 34176
subst 34174 34170 34163 34175 34177
spec 34045 51 34050
subst 34162 34171 34164 34178 34179
subst 34162 34164 34154 34169 34180
refl 34158
law 34182
subst 34161 34157 34154 34181 34183
spec 34059 51 34065
subst 34153 34158 34155 34184 34185
subst 34153 34155 34141 34156 34186
refl 34149
law 34188
subst 34152 34148 34141 34187 34189
spec 34074 51 34075
subst 34140 34149 34142 34190 34191
subst 34140 34142 34128 34147 34192
refl 34136
law 34194
subst 34139 34135 34128 34193 34195
spec 34084 51 34085
subst 34127 34136 34129 34196 34197
subst 34127 34129 34119 34134 34198
refl 34123
law 34200
subst 34126 34122 34119 34199 34201
spec 34094 51 34095
subst 34118 34123 34120 34202 34203
subst 34118 34120 33952 34121 34204
s 33608
= 1 34117
+ 33608 0
s 34208
+ 33614 0
s 34210
= 34211 199
add0 33608
law 34213
refl 34209
law 34215
subst 34212 34208 33608 34214 34216
addS 33608 0
law 34218
subst 34118 34209 34206 34217 34219
refl 34116
law 34221
subst 34207 34116 34206 34220 34222
= 33421 199
= 33420 1
+ 28899 33746
+ 30223 34226
+ 34227 33598
+ 28923 28925
+ 28923 34229
+ 28901 34230
+ 34231 33601
= 34232 1
+ 17 33606
+ 30223 34234
spec 33973 33606 33979
+ 34226 33598
+ 30223 34237
+ 34230 33601
+ 28901 34239
= 34240 33639
= 34239 1
+ 17 33605
+ 28899 34243
spec 33990 33605 33991
+ 33746 33598
+ 28899 34246
+ 34229 33601
+ 28923 34248
= 34249 28977
= 34248 1
+ 28899 34008
spec 33990 33588 33991
+ 28899 34011
+ 28923 34013
= 34255 28977
refl 34254
law 34257
subst 34256 34011 34008 34039 34258
+ 34229 1
+ 28923 33974
= 34260 34261
spec 34063 28901 34064
spec 34262 33598 34263
subst 34251 34254 34252 34259 34264
subst 34251 34252 34243 34253 34265
refl 34247
law 34267
subst 34250 34246 34243 34266 34268
+ 34230 1
+ 28923 34260
= 34270 34271
spec 34063 33746 34064
spec 34272 33598 34273
subst 34242 34247 34244 34269 34274
subst 34242 34244 34234 34245 34275
refl 34238
law 34277
subst 34241 34237 34234 34276 34278
+ 34231 1
+ 28901 34270
= 34280 34281
spec 33722 34226 33723
spec 34282 33598 34283
subst 34233 34238 34235 34279 34284
subst 34233 34235 33608 34236 34285
+ 34227 244
+ 34231 222
= 34288 34280
refl 34287
law 34290
subst 34289 244 33598 33935 34291
= 33420 34113
= 229 1
* 33598 33598
* 33601 33601
= 34296 1
+ 33703 33746
spec 33717 33746 33724
+ 33795 33749
+ 33797 33752
= 34301 1
+ 33703 33749
+ 33706 33752
= 34304 33715
refl 34303
law 34306
subst 34305 33749 33746 33771 34307
= 34301 33775
refl 34300
law 34310
subst 34309 33795 33703 33807 34311
subst 34302 34303 34298 34308 34312
spec 33825 33598 33831
subst 34297 34300 34298 34313 34314
subst 34297 34298 34227 34299 34315
* 33598 244
* 33601 222
= 34318 33823
refl 34317
law 34320
subst 34319 244 33598 33935 34321
* 1 222
= 229 34323
refl 245
law 34325
subst 34324 244 33598 33935 34326
subst 34294 34317 34295 34322 34327
subst 34294 34295 34227 34316 34328
refl 33455
law 34330
subst 34293 245 34227 34329 34331
subst 34225 34287 34228 34292 34332
subst 34225 34228 33608 34286 34333
refl 33456
law 34335
subst 34224 33455 33608 34334 34336
subst 34115 34206 34116 34223 34337
subst 34115 34116 33952 34205 34338
refl 33583
law 34340
subst 34114 33456 33952 34339 34341
subst 33587 34107 33953 34112 34342
subst 33587 33953 33595 34106 34343
subst 33587 33595 33579 33951 34344
mp 33584 33585 34345
intro 34346
mp 33552 33582 34347
+ 233 1
= 34349 234
imp 34350 89
all 34351
imp 34352 89
= 33544 233
imp 34354 89
all 34355
imp 34356 89
= 33558 245
imp 34358 89
all 34359
imp 34360 89
+ 245 1
= 34362 5
imp 34363 89
all 34364
imp 34365 89
imp 34366 33562
imp 34361 34367
* 33358 33358
+ 34369 1
= 34370 17
imp 34371 89
all 34372
imp 34373 89
= 34370 5
imp 34375 89
all 34376
imp 34377 89
imp 114 34378
imp 34374 34379
all 34380
spec 131 33579 3589
spec 34381 247 34382
spec 34368 248 34383
= 33348 244
imp 34385 89
all 34386
imp 34387 89
* 244 5
= 33558 34389
imp 34390 89
all 34391
imp 34392 89
imp 33396 34393
imp 34388 34394
= 33359 222
imp 34396 89
all 34397
imp 34398 89
* 33358 17
+ 34400 1
* 222 5
= 34401 34402
imp 34403 89
all 34404
imp 34405 89
imp 114 34406
imp 34399 34407
all 34408
s 10106
+ 34410 1
= 34411 118
imp 34412 89
all 34413
imp 34414 89
* 34410 17
+ 34416 1
= 34417 154
imp 34418 89
all 34419
imp 34420 89
imp 114 34421
imp 34415 34422
all 34423
all 34424
spec 163 33258 3589
spec 34425 8 34426
spec 34409 33258 34427
spec 34395 8 34428
mp 228 34429 3589
mp 228 34430 3589
mp 34357 34384 34431
= 34362 33188
imp 34433 89
all 34434
imp 34435 89
spec 103 247 3589
spec 34436 5 34437
mp 34353 34432 34438
mp 33548 34348 34439
mp 33426 33542 34440
intro 34441
gen 34442
gen 34443
gen 34444
gen 34445
mp 243 33419 34446
intro 34447
spec 22482 1 22483
spec 22188 5 34449
spec 23153 1 23154
mp 114 34451 3589
mp 193 34452 3589
mp 192 34450 34453
mp 210 34454 3589
mp 22468 22469 34455
intro 34456
dne 34457
intro 34458
intro 34459
gen 34460
gen 34461
mp 221 34448 34462
intro 34463
mp 198 32388 3589
= 612 118
imp 34466 89
all 34467
imp 34468 89
spec 34467 1 3589
+ 611 5
= 34471 1
= 1 139
refl 141
law 34474
subst 34473 141 17 3589 34475
subst 10825 17 141 34476 10827
= 34471 134
+ 51 26237
+ 118 199
+ 133 6
= 1 34481
= 34481 1
+ 133 28430
= 34484 1
+ 51 26052
= 34486 266
spec 28667 1 28668
refl 33903
law 34489
subst 34487 119 26237 34488 34490
spec 34167 1 34168
subst 34485 33903 34479 34491 34492
= 34481 134
refl 34480
law 34495
subst 34494 199 266 30877 34496
subst 34483 33902 34479 34493 34497
subst 34482 34480 34479 34498 34496
+ 29064 1
+ 28413 5
= 34501 1
+ 28413 1
= 34503 34166
spec 30272 118 30273
spec 34504 1 34505
subst 34502 33903 34479 34491 34506
= 34471 13
refl 715
law 34509
subst 34508 333 29064 29290 34510
subst 34472 34500 34479 34507 34511
subst 34472 34479 34480 34499 34512
subst 34478 199 5 31628 34513
subst 34472 141 17 34477 34514
mp 22183 34470 34515
intro 34516
mp 34469 3589 34517
intro 34518
gen 34519
mp 202 34465 34520
intro 34521
dne 34522
mp 22186 3589 34523
intro 34524
= 118 119
= 1 29276
refl 30837
law 34528
subst 34527 30837 17 31247 34529
subst 34526 0 1 32395 34530
subst 9787 25 5 3589 34531
mp 37 3589 34532
intro 34533
dne 34534
mp 22186 3589 34535
intro 34536
mp 198 34525 34537
intro 34538
dne 34539
mp 22186 3589 34540
intro 34541
gen 34542
mp 113 3589 34543
intro 34544
dne 34545
intro 34546
intro 34547
gen 34548
gen 34549
mp 217 34464 34550
intro 34551
imp 192 89
= 8 174
imp 34554 89
all 34555
imp 34556 89
imp 34553 34557
all 34558
imp 212 34559
all 34560
imp 97 89
imp 34562 32715
all 34563
ind 212
mp 97 3589 29894
intro 34566
dne 34567
intro 34568
gen 34569
mp 34564 34565 34570
= 25 333
imp 34572 89
all 34573
imp 34574 89
spec 180 17 22193
imp 32772 413
spec 34577 1 3589
imp 685 15186
spec 181 17 3589
spec 34579 1 34580
mp 127 34581 3589
subst 15162 199 5 31628 34582
mp 22186 3589 34583
intro 34584
mp 322 34578 34585
mp 314 34576 34586
subst 32768 199 5 31628 34587
mp 34575 3589 34588
intro 34589
gen 34590
mp 202 34465 34591
intro 34592
dne 34593
mp 34557 3589 34594
intro 34595
spec 97 6 3589
subst 32698 0 1 32395 34597
mp 34557 3589 34598
intro 34599
mp 198 34596 34600
intro 34601
dne 34602
intro 34603
gen 34604
intro 34605
gen 34606
mp 34561 34571 34607
mp 213 34552 34608
intro 34609
= 199 0
imp 34611 89
= 6 199
imp 34613 89
all 34614
imp 34615 89
imp 34612 34616
imp 204 34617
all 34618
imp 24725 89
= 0 199
imp 34621 89
all 34622
imp 34623 89
imp 34620 34624
ind 204
mp 24725 3589 24743
intro 34627
dne 34628
intro 34629
mp 34625 34626 34630
= 199 199
spec 34614 1 3589
refl 199
law 34634
mp 34632 34633 34635
intro 34636
intro 34637
intro 34638
gen 34639
mp 34619 34631 34640
mp 205 34610 34641
intro 34642
mp 192 34450 3589
spec 115 5 22219
subst 5712 5 1 3589 23266
mp 27079 34645 34646
mp 210 34644 34647
mp 22468 22469 34648
intro 34649
intro 34650
gen 34651
gen 34652
mp 196 34643 34653
intro 34654
nz 1
law 34656
+ 5 199
= 34658 24731
+ 1 6
= 34660 24722
= 6 0
imp 34661 34662
+ 1 174
= 34664 13
= 174 5
imp 34665 34666
all 34667
spec 46 199 3589
spec 34668 0 34669
spec 34663 5 34670
+ 17 6
= 34672 1
= 1 30837
refl 24731
law 34675
subst 34674 24731 5 30841 34676
subst 30814 5 24731 34677 3589
+ 17 28430
= 34679 1
+ 17 266
= 34681 30824
spec 28521 51 28522
spec 34682 1 34683
subst 34680 29755 30811 30822 34684
= 34672 25
refl 34658
law 34687
subst 34686 199 266 30877 34688
subst 34673 29754 30811 34685 34689
subst 34673 30811 7 30856 34690
subst 34673 7 24731 34678 34691
mp 34659 34671 34692
mp 34611 34657 34693
mp 89 3589 34694
intro 34695
gen 34696
mp 185 3589 34697
intro 34698
dne 34699
intro 34700
gen 34701
mp 188 34655 34702
intro 34703
spec 33051 1 3589
+ 333 5
= 34706 199
= 1 141
refl 25
law 34709
subst 34708 25 5 3589 34710
subst 5712 5 25 34711 23266
= 34706 1
+ 51 42
s 25
s 141
= 1 34716
= 34716 1
+ 42 51
+ 5 118
+ 34720 51
= 34721 1
+ 1 30815
spec 29756 17 29758
+ 1 30833
+ 5 29272
= 34726 8
refl 34725
law 34728
subst 34727 30833 30815 31242 34729
+ 34720 1
= 34731 28519
spec 22 17 28213
spec 34732 51 34733
subst 34722 34725 34723 34730 34734
subst 34722 34723 34714 34724 34735
s 42
= 1 34721
+ 42 0
s 34739
+ 34720 0
s 34741
= 34742 199
add0 42
law 34744
refl 34740
law 34746
subst 34743 34739 42 34745 34747
addS 42 0
law 34749
subst 34722 34740 34737 34748 34750
refl 34719
law 34752
subst 34738 34719 34737 34751 34753
= 34716 199
spec 26238 1 26239
refl 34715
law 34757
subst 34755 25 42 34756 34758
subst 34718 34737 34719 34754 34759
subst 34718 34719 34714 34736 34760
subst 34717 34715 34714 34761 34758
+ 29064 5
= 34763 1
+ 51 141
= 34765 266
refl 30824
law 34767
subst 34766 25 42 34756 34768
= 34500 33903
spec 30272 17 30273
spec 34770 1 34771
subst 34764 30824 34714 34769 34772
= 34706 13
refl 175
law 34775
subst 34774 174 30815 31257 34776
subst 34713 30823 34714 34773 34777
subst 34713 34714 34715 34762 34778
subst 34707 25 5 34712 34779
mp 176 34705 34780
intro 34781
mp 33053 3589 34782
intro 34783
gen 34784
mp 113 3589 34785
intro 34786
dne 34787
intro 34788
gen 34789
gen 34790
mp 182 34704 34791
intro 34792
spec 136 1 3589
+ 119 5
= 34795 18
= 28988 119
= 26052 118
imp 34797 34798
= 25925 8
= 25924 5
imp 34800 34801
all 34802
spec 40 119 3589
spec 34803 17 34804
spec 34799 5 34805
+ 26052 17
= 34807 1
+ 1 34720
+ 139 5
= 1 34810
= 34810 1
+ 17 133
+ 34813 5
= 34814 1
+ 5 26237
spec 32 118 28537
+ 17 26052
= 34818 25
refl 28519
law 34820
subst 34819 119 26237 34488 34821
+ 34813 1
+ 17 134
= 34823 34824
spec 28170 118 28171
spec 34825 1 34826
subst 34815 28519 34816 34822 34827
subst 34815 34816 34809 34817 34828
= 34810 13
spec 28667 5 28668
refl 165
law 34832
subst 34830 141 34720 34831 34833
subst 34812 34731 34809 34829 34834
subst 34811 165 34809 34835 34833
+ 26237 5
+ 5 133
+ 34838 17
= 34839 1
+ 1 141
+ 5 139
= 34842 8
refl 34841
law 34844
subst 34843 141 34720 34831 34845
+ 34838 1
= 34847 28688
spec 22 118 28213
spec 34848 5 34849
subst 34840 34841 34809 34846 34850
= 34807 42
refl 34795
law 34853
subst 34852 119 26237 34488 34854
subst 34808 34837 34809 34851 34855
subst 34808 34809 165 34836 34856
subst 34808 165 18 3589 34857
mp 34796 34806 34858
mp 120 34794 34859
intro 34860
mp 138 3589 34861
intro 34862
gen 34863
mp 168 3589 34864
intro 34865
dne 34866
intro 34867
gen 34868
gen 34869
gen 34870
mp 173 34793 34871
intro 34872
* 414 118
+ 34874 1
= 34875 152
imp 34876 89
all 34877
imp 34878 89
* 562 133
+ 34880 1
= 34881 34874
imp 34882 89
all 34883
imp 34884 89
+ 25682 18579
+ 34874 34886
= 34887 152
spec 34883 34886 3589
+ 25064 64
+ 34880 34890
= 34891 29413
= 1 9803
refl 525
law 34894
subst 34893 525 133 3589 34895
subst 1940 133 525 34896 27033
* 9803 5
+ 25064 34898
+ 34880 34899
* 9803 1
= 34900 34901
= 1 26052
subst 34903 119 17 3589 33181
subst 10825 17 119 34904 10827
= 34900 1
+ 25682 904
+ 28096 34907
+ 64 34908
* 525 119
* 9803 26052
= 1 34911
= 34911 1
+ 5 414
* 34914 26237
+ 17 562
* 34916 34838
= 34917 1
+ 64 25682
+ 28096 904
+ 34919 34920
+ 28921 25064
+ 24787 24965
+ 34922 34923
= 34924 1
+ 25682 34920
+ 64 34926
+ 25064 34923
+ 28921 34928
= 34929 28939
+ 25064 28140
+ 24787 30257
= 34931 34932
spec 31301 28096 31302
spec 34933 904 34934
refl 34927
law 34936
subst 34930 34926 34908 34935 34937
+ 34922 1
+ 28921 30257
= 34939 34940
spec 29055 25682 29056
spec 34941 34920 34942
subst 34925 34927 34909 34938 34943
* 5 26237
* 414 26237
+ 34945 34946
* 17 34838
* 562 34838
+ 34948 34949
= 34950 1
+ 34919 34946
+ 34922 34949
= 34953 34939
= 34949 1
+ 1947 34874
+ 22274 34880
= 34957 1
+ 28096 34874
+ 24787 34880
= 34960 28140
spec 28752 118 28753
refl 34959
law 34963
subst 34961 34874 904 34962 34964
+ 1 34880
= 34957 34966
refl 34956
law 34968
subst 34967 1947 28096 28754 34969
subst 34958 34959 34920 34965 34970
* 562 8
+ 22274 1677
= 34972 34973
* 569 8
+ 22285 2079
= 34975 34976
all 34977
spec 74 414 3589
spec 34978 1 34979
spec 34974 118 34980
subst 34955 34956 34920 34971 34981
refl 34952
law 34983
subst 34954 34946 34920 34982 34984
+ 1 34949
= 34950 34986
= 34948 1
+ 59 25682
+ 69 25064
= 34990 31121
refl 34989
law 34992
subst 34991 59 64 30317 34993
spec 28281 1 28282
spec 72 118 34995
subst 34988 34989 34919 34994 34996
refl 34947
law 34998
subst 34987 34945 34919 34997 34999
subst 34951 34952 34921 34985 35000
* 34916 1
+ 70 1677
= 35002 35003
* 141 1
+ 288 59
= 35005 35006
all 35007
spec 80 5 3589
spec 35008 414 35009
spec 35004 26237 35010
subst 34918 34947 34921 35001 35011
subst 34918 34921 34909 34944 35012
* 34914 119
* 34916 26052
= 35015 35002
refl 35014
law 35017
subst 35016 119 26237 34488 35018
* 1 26052
= 34911 35020
spec 28375 5 28376
refl 34910
law 35023
subst 35021 525 34914 35022 35024
subst 34913 35014 34915 35019 35025
subst 34913 34915 34909 35013 35026
subst 34912 34910 34909 35027 35024
+ 28096 25682
+ 64 35029
+ 904 35030
+ 24787 25064
+ 28921 35032
+ 24965 35033
= 35034 1
+ 904 35029
+ 64 35036
+ 24965 35032
+ 28921 35038
= 35039 28939
= 35038 1
+ 904 25682
+ 28096 35042
+ 24965 25064
+ 24787 35044
= 35045 28140
+ 24965 1
+ 1 24965
= 35047 35048
spec 15 904 3589
spec 35049 25682 35050
refl 35043
law 35052
subst 35046 35042 34907 35051 35053
+ 24965 28140
+ 24787 35047
= 35055 35056
+ 24995 8
+ 24995 1
+ 5 35059
= 35058 35060
all 35061
spec 34 904 3589
spec 35062 28096 35063
spec 35057 25682 35064
subst 35041 35043 34908 35054 35065
refl 35037
law 35067
subst 35040 35036 34908 35066 35068
+ 24965 28939
+ 28921 35047
= 35070 35071
spec 35062 64 35063
spec 35072 35029 35073
subst 35035 35037 34909 35069 35074
* 525 1
+ 25682 35076
+ 904 35077
+ 24965 34899
= 35079 35047
= 34899 1
+ 64 28096
+ 25682 35082
+ 28921 24787
+ 25064 35084
= 35085 1
+ 25682 28096
+ 64 35087
+ 25064 24787
+ 28921 35089
= 35090 28939
spec 31122 28096 31123
refl 35088
law 35093
subst 35091 35087 35029 35092 35094
+ 25064 28939
= 35096 34940
spec 31301 64 31302
spec 35097 28096 35098
subst 35086 35088 35030 35095 35099
= 34899 30257
= 34898 1
* 34914 1
* 34916 5
= 35104 1
+ 59 1947
+ 69 22274
= 35107 1
+ 64 1947
+ 28921 22274
= 35110 28939
refl 35109
law 35112
subst 35111 1947 28096 28754 35113
= 35107 28758
refl 35106
law 35116
subst 35115 59 64 30317 35117
subst 35108 35109 35082 35114 35118
spec 35004 1 35010
subst 35105 35106 35082 35119 35120
= 34898 64
refl 35076
law 35123
subst 35122 525 34914 35022 35124
subst 35102 35103 35082 35121 35125
refl 35077
law 35127
subst 35101 35076 35082 35126 35128
subst 35081 35083 35030 35100 35129
refl 35078
law 35131
subst 35080 35077 35030 35130 35132
+ 1 34899
= 34900 35134
+ 34874 35077
refl 35136
law 35137
subst 35135 34874 904 34962 35138
subst 34906 35078 35031 35133 35139
subst 34906 35031 34909 35075 35140
subst 34906 34909 34910 35028 35141
subst 34902 119 17 34905 35142
subst 34892 525 133 34897 35143
mp 34888 34889 35144
intro 35145
mp 34885 3589 35146
intro 35147
gen 35148
mp 122 3589 35149
intro 35150
dne 35151
mp 34879 3589 35152
intro 35153
gen 35154
mp 137 3589 35155
intro 35156
dne 35157
intro 35158
intro 35159
gen 35160
gen 35161
gen 35162
gen 35163
mp 164 34873 35164
intro 35165
+ 8301 1
= 35167 139
imp 35168 89
all 35169
imp 35170 89
+ 562 133
+ 35172 1
= 35173 8301
imp 35174 89
all 35175
imp 35176 89
+ 8301 8
= 35178 139
spec 35175 8 3589
+ 35172 18
= 35181 26237
+ 9803 1
= 35181 35183
= 35181 1
+ 118 414
+ 5 35186
+ 1 35187
+ 525 119
+ 9803 26052
= 1 35190
= 35190 1
+ 34914 26237
+ 34916 34838
= 35194 1
+ 1 35186
+ 5 35196
spec 32 35186 28537
+ 414 26237
+ 5 35199
+ 562 34838
+ 17 35201
= 35202 25
= 35201 1
+ 1 8301
+ 5 35172
= 35206 8
spec 28375 118 28376
refl 35205
law 35209
subst 35207 8301 35186 35208 35210
+ 562 8
+ 5 10353
= 35212 35213
+ 569 8
+ 5 1496
= 35215 35216
all 35217
spec 34 414 3589
spec 35218 1 35219
spec 35214 118 35220
subst 35204 35205 35196 35211 35221
refl 35200
law 35223
subst 35203 35199 35196 35222 35224
+ 34916 1
+ 17 10353
= 35226 35227
spec 28170 414 28171
spec 35228 26237 35229
subst 35195 35200 35197 35225 35230
subst 35195 35197 35188 35198 35231
+ 34914 119
+ 34916 26052
= 35234 35226
refl 35233
law 35236
subst 35235 119 26237 34488 35237
+ 1 26052
= 35190 35239
refl 35189
law 35241
subst 35240 525 34914 35022 35242
subst 35192 35233 35193 35238 35243
subst 35192 35193 35188 35232 35244
subst 35191 35189 35188 35245 35242
+ 35186 13
+ 133 562
+ 35248 28222
= 35249 1
+ 1 34914
+ 118 35251
+ 5 34916
+ 133 35253
= 35254 1
+ 118 34914
+ 1 35256
+ 133 34916
+ 5 35258
= 35259 8
+ 133 25
= 35261 34824
spec 28679 5 28680
spec 35262 414 35263
refl 35257
law 35265
subst 35260 35256 35187 35264 35266
spec 28689 34914 28690
subst 35255 35257 35188 35267 35268
+ 414 13
+ 118 35270
+ 562 28222
+ 133 35272
= 35273 134
= 35272 1
+ 1 525
+ 5 9803
= 35277 8
refl 35276
law 35279
subst 35278 525 34914 35022 35280
spec 35214 5 35220
subst 35275 35276 35251 35281 35282
refl 35271
law 35284
subst 35274 35270 35251 35283 35285
+ 35248 1
+ 133 10353
= 35287 35288
spec 34048 414 34049
spec 35289 13 35290
subst 35250 35271 35252 35286 35291
subst 35250 35252 35188 35269 35292
+ 35186 8
+ 35248 18
= 35295 35287
refl 35294
law 35297
subst 35296 8 13 28479 35298
+ 1 18
= 35181 35300
refl 35178
law 35302
subst 35301 8301 35186 35208 35303
subst 35185 35294 35247 35299 35304
subst 35185 35247 35188 35293 35305
subst 35185 35188 35189 35246 35306
subst 35184 119 17 34905 35307
subst 35182 525 133 34897 35308
mp 35179 35180 35309
intro 35310
mp 35177 3589 35311
intro 35312
gen 35313
mp 122 3589 35314
intro 35315
dne 35316
mp 35171 3589 35317
intro 35318
gen 35319
mp 137 3589 35320
intro 35321
dne 35322
intro 35323
intro 35324
gen 35325
gen 35326
gen 35327
gen 35328
mp 151 35166 35329
intro 35330
= 28687 17
spec 32965 8 3589
+ 414 18
= 35334 1
= 35334 13
= 1 25924
subst 35337 26052 118 3589 26059
subst 10844 118 26052 35338 10846
+ 1 34838
+ 25924 5
= 1 35341
= 35341 1
+ 26234 5
= 35344 1
+ 5 27064
spec 32 133 28537
+ 17 525
= 35348 25
spec 28444 1 28445
refl 28688
law 35351
subst 35349 134 27064 35350 35352
+ 26234 1
+ 17 10300
= 35354 35355
spec 28170 133 28171
spec 35356 1 35357
subst 35345 28688 35346 35353 35358
subst 35345 35346 35340 35347 35359
= 35341 13
spec 28444 5 28445
refl 28988
law 35363
subst 35361 26052 34838 35362 35364
subst 35343 34847 35340 35360 35365
subst 35342 28988 35340 35366 35364
+ 133 13
+ 414 28222
= 35369 1
+ 5 25924
= 35371 8
refl 35239
law 35373
subst 35372 26052 34838 35362 35374
all 35214
spec 34 133 3589
spec 35376 1 35377
spec 28678 5 35378
subst 35370 35239 35340 35375 35379
= 35334 10300
refl 28687
law 35382
subst 35381 8 13 28479 35383
subst 35335 35368 35340 35380 35384
subst 35335 35340 28988 35367 35385
subst 35336 26052 118 35339 35386
subst 35335 119 17 34905 35387
mp 35332 35333 35388
intro 35389
mp 32967 3589 35390
intro 35391
gen 35392
mp 122 3589 35393
intro 35394
dne 35395
mp 27753 3589 35396
intro 35397
gen 35398
mp 122 3589 35399
intro 35400
dne 35401
intro 35402
intro 35403
gen 35404
gen 35405
gen 35406
mp 132 35331 35407
intro 35408
spec 112 0 3589
= 30837 1
subst 35411 5 1 3589 30841
mp 24732 35410 35412
intro 35413
intro 35414
gen 35415
gen 35416
mp 117 35409 35417
intro 35418
= 25760 199
spec 106 51 3589
= 1 6
subst 35422 199 266 30877 34635
subst 30865 266 199 35423 30863
mp 35420 35421 35424
intro 35425
gen 35426
mp 109 35419 35427
intro 35428
= 8 8
spec 100 1 3589
mp 35430 35431 33203
intro 35432
gen 35433
gen 35434
mp 104 35429 35435
intro 35436
spec 95 1 3589
spec 3 1 3589
mp 3 35438 35439
intro 35440
gen 35441
mp 98 35437 35442
intro 35443
= 24722 1
spec 90 0 3589
mp 35445 35446 24738
intro 35447
gen 35448
mp 93 35444 35449
intro 35450
* 69 199
* 5 199
* 17 35453
= 35452 35454
imp 84 35455
all 35456
* 59 0
* 1 0
* 5 35459
= 35458 35460
ind 84
* 69 0
= 35463 1
* 5 0
* 17 0
= 35466 70
= 1 35465
mul0 1
law 35469
refl 35459
law 35471
subst 35468 35459 0 35470 35472
refl 35465
law 35474
subst 35467 0 35459 35473 35475
= 1 35466
mul0 5
law 35478
subst 35477 35465 0 35479 35475
subst 32389 35465 35460 35476 35480
mul0 59
law 35482
subst 35464 0 35460 35481 35483
mp 35461 35462 35484
* 398 6
= 35486 1
+ 82 69
* 398 5
+ 35489 398
= 35490 1
+ 83 69
+ 31550 398
= 35493 1
+ 59 5
* 17 35495
+ 69 17
* 118 35497
= 35498 288
* 17 6
= 1 35500
mulS 5 1
law 35502
refl 35453
law 35504
subst 35501 35453 35495 35503 35505
refl 35496
law 35507
subst 35499 35495 35453 35506 35508
= 1 35498
+ 69 1
* 118 35511
+ 31550 288
= 35512 35513
spec 29123 59 29124
spec 35514 5 35515
subst 35510 35496 35492 35516 35508
subst 35494 35496 35454 35509 35517
= 35490 30620
refl 35488
law 35520
subst 35519 82 83 3589 35521
subst 35491 35492 35454 35518 35522
mulS 69 1
law 35524
subst 35487 35488 35454 35523 35525
intro 35526
gen 35527
mp 35457 35485 35528
gen 35529
gen 35530
mp 87 35451 35531
intro 35532
= 34389 1
* 1 18
* 5 244
= 35536 1
+ 24860 64
+ 25682 28921
= 35539 1
+ 70 64
+ 154 28921
+ 154 1
= 35542 35543
spec 66 1 3589
spec 65 5 35545
refl 35541
law 35547
subst 35544 64 59 35546 35548
+ 1 28921
= 35539 35550
spec 65 17 35545
refl 35538
law 35553
subst 35551 24860 70 35552 35554
subst 35540 35541 77 35549 35555
* 5 119
+ 25682 59
= 35557 35558
spec 73 17 28318
spec 35559 5 35560
subst 35537 35538 77 35556 35561
* 244 1
* 1 244
= 35563 35564
spec 66 18 3589
spec 35565 1 35566
subst 35534 35535 77 35562 35567
gen 35568
gen 35569
gen 35570
mp 81 35533 35571
intro 35572
* 17 34658
* 17 199
+ 69 35575
= 35574 35576
imp 72 35577
all 35578
* 5 24722
+ 59 35465
= 35580 35581
ind 72
* 17 24731
= 35584 1
= 69 1
+ 59 0
+ 69 0
= 35588 35511
refl 35587
law 35590
subst 35589 0 35465 35480 35591
= 1 35588
add0 59
law 35594
subst 35593 35587 59 35595 35591
subst 35586 35587 35581 35592 35596
= 35584 70
refl 35580
law 35599
subst 35598 24722 1 24738 35600
subst 35585 59 35581 35597 35601
mp 35582 35583 35602
* 118 34672
= 35604 1
* 17 9
* 118 33252
= 35607 1
+ 68 17
* 118 18
+ 35610 118
= 35611 1
+ 71 17
+ 398 154
+ 35614 118
= 35615 1
+ 70 17
+ 69 35617
+ 154 118
+ 398 35619
+ 398 1
= 35620 35621
* 118 6
= 1 35623
mulS 17 1
law 35625
refl 35575
law 35627
subst 35624 35575 35617 35626 35628
refl 35618
law 35630
subst 35622 35617 35575 35629 35631
+ 35614 1
+ 398 35543
= 35633 35634
+ 28893 5
+ 35636 1
+ 28893 8
= 35637 35638
all 35639
spec 23 69 3589
spec 35640 70 35641
spec 35635 17 35642
subst 35616 35618 35576 35632 35643
= 35611 26237
refl 35609
law 35646
subst 35645 68 71 3589 35647
subst 35612 35613 35576 35644 35648
mulS 17 8
law 35650
subst 35608 35609 35576 35649 35651
= 35604 288
addS 5 1
law 35654
refl 35574
law 35656
subst 35653 34658 9 35655 35657
subst 35605 35606 35576 35652 35658
intro 35659
gen 35660
mp 35579 35603 35661
gen 35662
gen 35663
mp 75 35573 35664
intro 35665
= 35453 32415
imp 65 35667
all 35668
= 35459 48
ind 65
= 35465 1
* 0 5
= 1 35673
spec 49 1 3589
refl 48
law 35676
subst 35674 48 0 35675 35677
subst 35672 0 48 35678 35470
mp 35670 35671 35679
= 35500 1
= 35497 1
+ 64 5
* 6 17
= 1 35684
spec 62 1 3589
spec 61 5 35686
refl 32415
law 35688
subst 35685 32415 35683 35687 35689
= 35497 42
refl 35495
law 35692
subst 35691 59 64 3589 35693
subst 35682 35683 32415 35690 35694
subst 35681 35495 32415 35695 35503
intro 35696
gen 35697
mp 35669 35680 35698
gen 35699
mp 67 35666 35700
intro 35701
* 6 199
+ 35453 199
= 35703 35704
imp 61 35705
all 35706
+ 35459 0
= 32525 35708
ind 61
= 32529 1
+ 35465 0
= 1 35712
add0 35459
law 35714
refl 35708
law 35716
subst 35713 35708 35459 35715 35717
subst 32389 35459 35708 35718 35473
subst 35711 0 35708 35719 32533
mp 35709 35710 35720
* 174 6
= 35722 1
+ 31086 174
= 35724 1
+ 60 6
+ 69 5
+ 35727 174
= 35728 1
+ 60 5
s 35730
+ 35727 17
s 35732
= 35733 1
+ 35495 1
s 35735
+ 35497 5
s 35737
= 35738 1
+ 35495 199
+ 35497 6
= 35741 34660
refl 35740
law 35743
subst 35742 35495 35453 35506 35744
= 1 35741
addS 35495 1
law 35747
subst 35746 35740 35736 35748 35744
subst 35739 35740 35704 35745 35749
= 35733 199
+ 35727 1
+ 35511 5
= 35752 35753
+ 495 1
+ 35621 5
= 35755 35756
all 35757
spec 29 59 3589
spec 35758 1 35759
spec 35754 5 35760
refl 35731
law 35762
subst 35751 35730 35735 35761 35763
subst 35734 35736 35704 35750 35764
addS 60 5
law 35766
subst 35729 35731 35704 35765 35767
= 35724 34664
subst 35769 58 60 3589 32652
subst 35725 35726 35704 35768 35770
mulS 6 1
law 35772
subst 35723 32650 35704 35771 35773
intro 35774
gen 35775
mp 35707 35721 35776
gen 35777
mp 63 35702 35778
intro 35779
* 51 199
= 35781 199
imp 56 35782
all 35783
* 51 0
= 35785 0
ind 56
mul0 51
law 35788
mp 35786 35787 35789
* 51 6
= 35791 1
+ 55 51
+ 810 51
= 35794 1
+ 55 0
s 35796
+ 810 0
s 35798
= 35799 1
s 55
= 811 199
refl 35801
law 35803
subst 35802 55 1 3589 35804
= 35799 199
add0 55
law 35807
refl 35797
law 35809
subst 35806 35796 55 35808 35810
subst 35800 35801 199 35805 35811
addS 55 0
law 35813
subst 35795 35797 199 35812 35814
mulS 51 1
law 35816
subst 35792 35793 199 35815 35817
intro 35818
gen 35819
mp 35784 35790 35820
mp 57 35780 35821
intro 35822
= 28264 1
+ 35459 1
+ 35465 5
= 35826 1
= 35826 13
refl 35825
law 35829
subst 35828 35459 0 35470 35830
subst 35827 2 1 35439 35831
mulS 1 0
law 35833
subst 35824 35825 1 35832 35834
gen 35835
mp 54 35823 35836
intro 35837
* 0 199
= 35839 0
imp 49 35840
all 35841
* 0 0
= 35843 0
ind 49
mul0 0
law 35846
mp 35844 35845 35847
* 0 6
= 35849 1
+ 48 0
+ 35673 0
= 35852 1
add0 48
law 35854
subst 35853 48 0 3589 35855
mulS 0 1
law 35857
subst 35850 35851 0 35856 35858
intro 35859
gen 35860
mp 35842 35848 35861
mp 50 35838 35862
intro 35863
= 119 25
imp 35865 10633
= 134 8
imp 35867 9036
all 35868
spec 40 17 3589
spec 35869 5 35870
spec 35866 1 35871
= 141 1
= 34720 1
spec 14 5 30862
subst 35874 13 8 35875 3589
subst 35873 42 8 35876 34756
mp 36 35872 35877
intro 35878
gen 35879
gen 35880
gen 35881
mp 47 35864 35882
intro 35883
+ 17 199
= 35885 34658
imp 35886 37
imp 38 35887
all 35888
= 24731 24722
imp 35890 110
ind 38
subst 35411 24722 1 24738 3589
subst 257 24731 1 35893 34677
intro 35894
mp 35891 35892 35895
= 34715 9
inj 25 8
law 35898
+ 118 6
= 35900 1
subst 35901 34658 9 35655 3589
= 1 35900
addS 17 1
law 35904
refl 35885
law 35906
subst 35903 35885 34715 35905 35907
subst 34718 35885 9 35902 35908
mp 35897 35899 35909
mp 36 3589 35910
intro 35911
intro 35912
gen 35913
mp 35889 35896 35914
gen 35915
gen 35916
mp 41 35884 35917
intro 35918
+ 118 18
= 35920 1
+ 244 5
= 35922 1
+ 28222 1
+ 33598 1
= 35925 28966
spec 28170 17 28171
spec 35926 1 35927
= 35922 13
spec 26238 5 26239
refl 19
law 35931
subst 35929 18 28222 35930 35932
subst 35923 35924 31 35928 35933
= 1 35922
= 33296 28965
spec 28990 5 28991
spec 35936 1 35937
subst 35935 19 20 35938 35932
subst 35921 19 31 35934 35939
gen 35940
gen 35941
gen 35942
mp 35 35919 35943
intro 35944
+ 17 13
+ 141 17
= 1 35947
spec 28990 1 28991
spec 28169 5 35949
refl 26
law 35951
subst 35948 26 35946 35950 35952
= 35920 119
refl 20
law 35955
subst 35954 8 13 28479 35956
subst 35921 35946 26 35953 35957
subst 35923 20 26 35958 35938
gen 35959
gen 35960
gen 35961
mp 30 35945 35962
intro 35963
+ 18 199
+ 17 34658
= 35965 35966
imp 21 35967
all 35968
+ 8 0
+ 5 24722
= 35970 35971
ind 21
+ 18 0
= 35974 1
= 18 25
= 1 24731
refl 24722
law 35978
subst 35977 24722 1 24738 35979
subst 35976 1 24722 35980 33203
add0 8
law 35982
subst 35975 8 35971 35981 35983
mp 35972 35973 35984
+ 244 6
= 35986 1
s 19
s 35922
= 35989 1
s 20
s 35920
= 35992 1
+ 17 9
+ 118 33252
= 35995 119
= 1 34672
subst 35997 34658 9 35655 34688
refl 35994
law 35999
subst 35996 9 34658 35998 36000
= 1 35995
addS 17 8
law 36003
subst 36002 35994 35991 36004 36000
subst 35993 35994 35966 36001 36005
= 35989 199
refl 35988
law 36008
subst 36007 19 20 3589 36009
subst 35990 35991 35966 36006 36010
addS 18 1
law 36012
subst 35987 35988 35966 36011 36013
intro 36014
gen 36015
mp 35969 35985 36016
gen 36017
gen 36018
mp 24 35964 36019
intro 36020
= 34658 30806
imp 14 36022
all 36023
= 24722 2
ind 14
+ 0 5
= 1 36027
refl 2
law 36029
subst 36028 2 1 35439 36030
subst 24732 1 2 36031 24738
mp 36025 36026 36032
= 33252 1
s 13
= 1 30809
spec 11 1 3589
spec 10 5 36037
subst 36036 30806 36035 36038 30879
= 33252 199
refl 9
law 36041
subst 36040 8 13 3589 36042
subst 36034 36035 30806 36039 36043
subst 34673 9 30806 36044 35655
intro 36045
gen 36046
mp 36024 36033 36047
gen 36048
mp 16 36021 36049
intro 36050
+ 6 199
s 34658
= 36052 36053
imp 10 36054
all 36055
+ 199 0
= 36057 30866
ind 10
+ 6 0
= 36060 1
subst 34613 1 24722 35980 34635
add0 199
law 36063
subst 36061 199 30866 36062 36064
mp 36058 36059 36065
+ 174 6
= 36067 1
s 7
s 30812
= 36070 1
s 9
s 33252
= 36073 199
refl 36072
law 36075
subst 36074 9 34658 35998 36076
= 36070 199
refl 36069
law 36079
subst 36078 7 9 3589 36080
subst 36071 36072 36053 36077 36081
addS 6 1
law 36083
subst 36068 36069 36053 36082 36084
intro 36085
gen 36086
mp 36056 36066 36087
gen 36088
mp 12 36051 36089
intro 36090
+ 0 199
= 36092 199
imp 3 36093
all 36094
+ 0 0
= 36096 0
ind 3
add0 0
law 36099
mp 36097 36098 36100
+ 0 6
= 36102 1
s 2
s 36027
= 36105 199
refl 36104
law 36107
subst 36106 2 1 3589 36108
addS 0 1
law 36110
subst 36103 36104 199 36109 36111
intro 36112
gen 36113
mp 36095 36101 36114
mp 4 36091 36115"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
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
