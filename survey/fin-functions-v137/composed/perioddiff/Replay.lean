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
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
+ 32 1
s 73
+ 74 3
s 39
* 76 5
s 77
= 75 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 73
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
* 39 3
= 104 5
imp 105 9
all 106
imp 107 9
= 24 49
imp 109 9
all 110
imp 111 9
v n8
* 5 113
s 114
+ 115 3
= 116 55
imp 117 9
all 118
imp 119 9
+ 60 114
= 39 121
imp 122 9
all 123
imp 124 9
imp 125 9
imp 120 126
imp 127 9
imp 48 128
imp 112 129
all 130
all 131
s 32
+ 133 3
v n5
s 135
* 136 5
s 137
= 134 138
imp 139 9
all 140
imp 141 9
* 3 138
+ 143 32
= 13 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 142 149
imp 150 9
imp 151 9
imp 132 152
imp 153 9
imp 154 9
imp 22 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
all 161
imp 162 9
* 25 5
+ 13 164
* 25 3
+ 1 166
= 165 167
imp 168 9
all 169
imp 170 9
imp 171 9
all 172
imp 173 9
imp 174 9
imp 163 175
imp 176 9
imp 177 9
all 178
imp 179 9
imp 108 180
imp 180 108
imp 182 9
imp 181 183
imp 184 9
imp 103 185
all 186
all 187
all 188
all 189"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 8 6
imp 91 76
all 92
imp 93 76
all 94
= 5 1
= 25 5
imp 97 76
all 98
imp 99 76
imp 96 100
all 101
all 102
v n3
+ 104 1
= 105 17
imp 106 76
all 107
imp 108 76
= 105 5
imp 110 76
all 111
imp 112 76
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 1
= 120 104
imp 121 76
all 122
imp 123 76
+ 119 17
+ 125 1
+ 104 5
= 126 127
imp 128 76
all 129
imp 130 76
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 17
+ 138 1
* 104 5
= 139 140
imp 141 76
all 142
imp 143 76
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
+ 127 1
= 151 18
imp 152 76
all 153
imp 154 76
imp 155 109
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 76
all 163
imp 164 76
imp 100 165
all 166
all 167
= 7 5
imp 169 76
all 170
imp 171 76
imp 172 76
all 173
= 1 0
imp 175 76
s 1
= 5 177
imp 178 76
all 179
imp 180 76
imp 176 181
all 182
imp 100 76
= 8 17
imp 185 76
all 186
imp 187 76
imp 184 188
all 189
all 190
imp 96 76
= 161 5
imp 193 76
all 194
imp 195 76
imp 192 196
imp 100 197
all 198
all 199
imp 188 96
imp 100 201
all 202
all 203
v n5
* 205 5
+ 119 206
* 205 1
+ 104 208
= 207 209
imp 210 76
all 211
imp 212 76
imp 213 76
all 214
imp 215 76
+ 125 206
+ 104 17
+ 218 208
= 217 219
imp 220 76
all 221
imp 222 76
imp 223 76
all 224
imp 225 76
imp 216 226
all 227
all 228
all 229
all 230
= 63 5
imp 232 76
all 233
imp 234 76
+ 17 140
* 104 1
+ 0 237
= 236 238
imp 239 76
all 240
imp 241 76
imp 242 76
all 243
imp 244 76
imp 235 245
all 246
all 247
= 8 0
imp 249 76
all 250
imp 251 76
imp 252 175
all 253
= 237 17
imp 255 76
all 256
imp 257 76
= 237 18
imp 259 76
all 260
imp 261 76
= 237 5
imp 263 76
all 264
imp 265 76
imp 262 266
imp 258 267
all 268
all 269
all 270
imp 262 258
imp 266 272
all 273
all 274
all 275
imp 245 235
all 277
all 278
imp 226 216
all 280
all 281
all 282
all 283
= 7 17
imp 285 76
all 286
imp 287 76
imp 184 288
all 289
all 290
s 119
+ 292 1
s 205
= 293 294
imp 295 76
all 296
imp 297 76
* 292 5
+ 299 104
= 300 205
* 292 1
+ 302 17
= 303 205
imp 304 188
imp 301 305
imp 298 306
all 307
all 308
all 309
all 310
all 311
all 312
s 104
= 161 314
imp 315 76
all 316
imp 317 76
* 314 1
+ 319 17
= 320 119
imp 321 76
all 322
imp 323 76
imp 324 76
imp 318 325
imp 326 76
= 7 314
imp 328 76
all 329
imp 330 76
+ 319 5
= 332 119
imp 333 76
all 334
imp 335 76
imp 336 76
imp 331 337
imp 338 76
imp 339 96
imp 327 340
all 341
all 342
all 343
all 344
* 160 104
s 346
= 7 347
imp 348 76
all 349
imp 350 76
* 1 347
+ 352 5
= 119 353
imp 354 76
all 355
imp 356 76
imp 357 76
imp 351 358
imp 359 76
* 347 1
+ 361 5
= 362 119
imp 363 76
all 364
imp 365 76
imp 366 76
imp 351 367
imp 368 76
imp 360 369
all 370
all 371
all 372
all 373
* 314 119
s 375
= 161 376
imp 377 76
all 378
imp 379 76
* 1 376
+ 381 17
= 205 382
imp 383 76
all 384
imp 385 76
imp 386 76
imp 380 387
imp 388 76
= 7 376
imp 390 76
all 391
imp 392 76
+ 381 5
= 205 394
imp 395 76
all 396
imp 397 76
imp 398 76
imp 393 399
imp 400 76
imp 401 96
imp 389 402
all 403
all 404
all 405
all 406
all 407
s 0
s 409
+ 410 1
* 409 5
s 412
= 411 413
imp 414 76
all 415
imp 416 76
* 1 413
+ 418 409
= 17 419
imp 420 76
all 421
imp 422 76
imp 423 76
imp 417 424
imp 425 76
= 161 0
imp 427 76
all 428
imp 429 76
v n6
* 5 431
s 432
+ 433 1
s 160
* 435 104
s 436
= 434 437
imp 438 76
all 439
imp 440 76
* 1 437
+ 442 432
= 119 443
imp 444 76
all 445
imp 446 76
imp 447 76
imp 441 448
imp 449 76
imp 360 450
imp 430 451
all 452
all 453
+ 314 1
= 455 413
imp 456 76
all 457
imp 458 76
+ 418 104
= 17 460
imp 461 76
all 462
imp 463 76
imp 464 76
imp 459 465
imp 466 76
imp 467 76
imp 454 468
imp 469 76
imp 470 76
imp 426 471
imp 472 76
imp 473 76
all 474
imp 475 76
imp 476 76
all 477
imp 478 76
= 1 409
imp 479 480
all 481
all 482
+ 409 1
= 484 6
imp 485 76
all 486
imp 487 76
all 488
= 332 17
imp 490 76
all 491
imp 492 76
imp 493 76
imp 331 494
imp 495 76
imp 496 76
all 497
imp 498 76
all 499
all 500
imp 369 360
all 502
all 503
all 504
all 505
imp 360 76
all 507
imp 508 76
all 509
all 510
all 511
s 431
= 161 513
imp 514 76
all 515
imp 516 76
v n7
* 5 518
s 519
+ 520 1
= 521 437
imp 522 76
all 523
imp 524 76
+ 442 519
= 119 526
imp 527 76
all 528
imp 529 76
imp 530 76
imp 525 531
imp 532 76
imp 360 533
imp 517 534
all 535
all 536
s 292
* 538 5
s 539
= 455 540
imp 541 76
all 542
imp 543 76
* 1 540
+ 545 104
= 17 546
imp 547 76
all 548
imp 549 76
imp 550 76
imp 544 551
imp 552 76
imp 553 76
imp 537 554
imp 555 76
imp 556 76
imp 426 557
imp 558 76
imp 559 76
all 560
imp 561 76
imp 562 76
all 563
imp 564 76
= 161 518
imp 566 76
all 567
imp 568 76
v n8
* 5 570
s 571
+ 572 1
= 573 437
imp 574 76
all 575
imp 576 76
+ 442 571
= 119 578
imp 579 76
all 580
imp 581 76
imp 582 76
imp 577 583
imp 584 76
imp 360 585
imp 569 586
all 587
all 588
* 294 5
s 590
= 455 591
imp 592 76
all 593
imp 594 76
* 1 591
+ 596 104
= 17 597
imp 598 76
all 599
imp 600 76
imp 601 76
imp 595 602
imp 603 76
imp 604 76
imp 589 605
imp 606 76
imp 607 76
imp 426 608
imp 609 76
imp 610 76
all 611
imp 612 76
imp 613 76
all 614
imp 615 76
* 1 104
= 5 617
imp 618 76
imp 616 619
imp 620 76
imp 621 76
all 622
imp 623 76
imp 565 624
all 625
all 626
all 627
= 293 591
imp 629 76
all 630
imp 631 76
+ 596 119
= 17 633
imp 634 76
all 635
imp 636 76
imp 637 76
imp 632 638
imp 639 76
imp 640 76
imp 589 641
imp 642 76
imp 643 76
imp 426 644
imp 645 76
imp 646 76
all 647
imp 648 76
imp 649 76
all 650
imp 651 76
imp 616 96
imp 652 653
all 654
all 655
all 656
all 657
* 431 5
+ 17 659
* 431 1
+ 409 661
= 660 662
imp 663 76
all 664
imp 665 76
imp 666 76
all 667
imp 668 76
imp 669 76
imp 616 670
imp 671 76
imp 672 76
all 673
imp 674 76
* 119 1
= 676 5
imp 677 76
all 678
imp 679 76
imp 675 680
imp 680 675
hyp
= 161 431
imp 684 76
all 685
imp 686 76
imp 687 534
all 688
all 689
+ 104 409
s 691
+ 692 1
s 299
= 693 694
imp 695 76
all 696
imp 697 76
* 1 694
+ 699 691
= 17 700
imp 701 76
all 702
imp 703 76
imp 704 76
imp 698 705
imp 706 76
imp 707 76
imp 690 708
imp 709 76
imp 710 76
imp 426 711
imp 712 76
imp 713 76
all 714
imp 715 76
imp 716 76
all 717
imp 718 76
+ 17 409
+ 720 206
+ 409 208
= 721 722
imp 723 76
all 724
imp 725 76
imp 726 76
all 727
imp 728 76
imp 729 76
imp 719 730
imp 731 76
+ 1 409
spec 673 733 683
mp 719 683 683
+ 691 659
+ 17 661
= 736 737
imp 738 76
all 739
imp 740 76
imp 741 76
all 742
imp 743 76
+ 0 409
spec 3 409 683
+ 745 661
= 660 747
imp 748 76
all 749
imp 750 76
imp 751 76
all 752
imp 753 76
refl 733
law 755
+ 17 206
+ 0 208
= 757 758
imp 759 76
all 760
imp 761 76
imp 762 76
all 763
imp 764 76
+ 104 659
+ 0 661
= 766 767
imp 768 76
all 769
imp 770 76
imp 771 76
all 772
imp 773 76
+ 218 659
+ 0 17
+ 776 661
= 775 777
imp 778 76
all 779
imp 780 76
imp 781 76
all 782
imp 783 76
imp 774 784
* 518 5
+ 119 786
* 518 1
+ 104 788
= 787 789
imp 790 76
all 791
imp 792 76
imp 793 76
all 794
imp 795 76
+ 125 786
+ 218 788
= 797 798
imp 799 76
all 800
imp 801 76
imp 802 76
all 803
imp 804 76
imp 796 805
all 806
* 570 5
+ 119 808
* 570 1
+ 104 810
= 809 811
imp 812 76
all 813
imp 814 76
imp 815 76
all 816
imp 817 76
+ 125 808
+ 218 810
= 819 820
imp 821 76
all 822
imp 823 76
imp 824 76
all 825
imp 826 76
imp 818 827
all 828
all 829
spec 230 104 683
spec 830 1 831
spec 807 0 832
spec 785 409 833
= 208 5
imp 835 76
all 836
imp 837 76
= 660 767
imp 839 76
all 840
imp 841 76
imp 842 76
all 843
imp 844 76
imp 838 845
spec 247 104 683
spec 846 1 847
mp 680 848 683
mp 765 834 849
subst 754 733 733 756 850
subst 744 745 409 746 851
mp 729 735 852
intro 853
mp 732 734 854
intro 855
intro 856
mp 682 683 857
= 208 17
imp 859 76
all 860
imp 861 76
+ 17 786
+ 0 788
= 863 864
imp 865 76
all 866
imp 867 76
imp 868 76
all 869
imp 870 76
= 661 5
imp 872 76
all 873
imp 874 76
imp 871 875
spec 278 119 683
spec 876 5 877
= 736 747
imp 879 76
all 880
imp 881 76
imp 882 76
all 883
imp 884 76
+ 776 788
= 797 886
imp 887 76
all 888
imp 889 76
imp 890 76
all 891
imp 892 76
= 787 864
imp 894 76
all 895
imp 896 76
imp 897 76
all 898
imp 899 76
imp 893 900
+ 205 17
+ 902 808
= 903 820
imp 904 76
all 905
imp 906 76
imp 907 76
all 908
imp 909 76
+ 205 808
= 911 811
imp 912 76
all 913
imp 914 76
imp 915 76
all 916
imp 917 76
imp 910 918
all 919
v n9
* 921 5
+ 125 922
* 921 1
+ 218 924
= 923 925
imp 926 76
all 927
imp 928 76
imp 929 76
all 930
imp 931 76
+ 119 922
+ 104 924
= 933 934
imp 935 76
all 936
imp 937 76
imp 938 76
all 939
imp 940 76
imp 932 941
all 942
all 943
spec 283 119 683
spec 944 5 945
spec 920 0 946
spec 901 409 947
+ 119 409
+ 949 786
+ 17 788
= 950 951
imp 952 76
all 953
imp 954 76
imp 955 76
all 956
imp 957 76
= 1 745
refl 745
law 960
subst 959 745 409 746 961
+ 409 788
= 863 963
imp 964 76
all 965
imp 966 76
imp 967 76
all 968
imp 969 76
+ 5 409
s 949
+ 972 1
= 973 591
imp 974 76
all 975
imp 976 76
+ 596 949
= 17 978
imp 979 76
all 980
imp 981 76
imp 982 76
imp 977 983
imp 984 76
imp 985 76
imp 589 986
imp 987 76
imp 988 76
imp 426 989
imp 990 76
imp 991 76
all 992
imp 993 76
imp 994 76
all 995
imp 996 76
= 161 570
imp 998 76
all 999
imp 1000 76
* 5 921
s 1002
+ 1003 1
= 1004 437
imp 1005 76
all 1006
imp 1007 76
+ 442 1002
= 119 1009
imp 1010 76
all 1011
imp 1012 76
imp 1013 76
imp 1008 1014
imp 1015 76
imp 360 1016
imp 1001 1017
all 1018
all 1019
* 513 5
s 1021
= 293 1022
imp 1023 76
all 1024
imp 1025 76
* 1 1022
+ 1027 119
= 17 1028
imp 1029 76
all 1030
imp 1031 76
imp 1032 76
imp 1026 1033
imp 1034 76
imp 1035 76
imp 1020 1036
imp 1037 76
imp 1038 76
imp 426 1039
imp 1040 76
imp 1041 76
all 1042
imp 1043 76
imp 1044 76
all 1045
imp 1046 76
= 455 1022
imp 1048 76
all 1049
imp 1050 76
+ 1027 104
= 17 1052
imp 1053 76
all 1054
imp 1055 76
imp 1056 76
imp 1051 1057
imp 1058 76
imp 1059 76
imp 1020 1060
imp 1061 76
imp 1062 76
imp 426 1063
imp 1064 76
imp 1065 76
all 1066
imp 1067 76
imp 1068 76
all 1069
imp 1070 76
imp 1071 96
imp 1047 1072
= 161 921
imp 1074 76
all 1075
imp 1076 76
v n10
* 5 1078
s 1079
+ 1080 1
= 1081 437
imp 1082 76
all 1083
imp 1084 76
+ 442 1079
= 119 1086
imp 1087 76
all 1088
imp 1089 76
imp 1090 76
imp 1085 1091
imp 1092 76
imp 360 1093
imp 1077 1094
all 1095
all 1096
s 518
* 1098 5
s 1099
= 293 1100
imp 1101 76
all 1102
imp 1103 76
* 1 1100
+ 1105 119
= 17 1106
imp 1107 76
all 1108
imp 1109 76
imp 1110 76
imp 1104 1111
imp 1112 76
imp 1113 76
imp 1097 1114
imp 1115 76
imp 1116 76
imp 426 1117
imp 1118 76
imp 1119 76
all 1120
imp 1121 76
imp 1122 76
all 1123
imp 1124 76
= 455 1100
imp 1126 76
all 1127
imp 1128 76
+ 1105 104
= 17 1130
imp 1131 76
all 1132
imp 1133 76
imp 1134 76
imp 1129 1135
imp 1136 76
imp 1137 76
imp 1097 1138
imp 1139 76
imp 1140 76
imp 426 1141
imp 1142 76
imp 1143 76
all 1144
imp 1145 76
imp 1146 76
all 1147
imp 1148 76
imp 1149 96
imp 1125 1150
all 1151
v n11
* 5 1153
s 1154
+ 1155 1
= 1156 437
imp 1157 76
all 1158
imp 1159 76
+ 442 1154
= 119 1161
imp 1162 76
all 1163
imp 1164 76
imp 1165 76
imp 1160 1166
imp 1167 76
imp 360 1168
imp 569 1169
all 1170
all 1171
imp 1172 641
imp 1173 76
imp 1174 76
imp 426 1175
imp 1176 76
imp 1177 76
all 1178
imp 1179 76
imp 1180 76
all 1181
imp 1182 76
imp 1172 605
imp 1184 76
imp 1185 76
imp 426 1186
imp 1187 76
imp 1188 76
all 1189
imp 1190 76
imp 1191 76
all 1192
imp 1193 76
imp 1194 96
imp 1183 1195
all 1196
all 1197
spec 657 104 683
spec 1198 17 1199
spec 1152 1 1200
spec 1073 971 1201
mp 616 1202 683
mp 997 1203 683
subst 970 1 971 1204 683
subst 958 409 745 962 1205
mp 885 948 1206
mp 774 878 1207
intro 1208
mp 669 683 683
intro 1210
intro 1211
mp 671 683 1212
intro 1213
dne 1214
mp 669 1209 1215
intro 1216
mp 616 683 683
intro 1218
intro 1219
mp 671 683 1220
intro 1221
dne 1222
mp 616 1217 1223
intro 1224
mp 672 1225 683
mp 862 683 1226
intro 1227
gen 1228
mp 674 683 1229
intro 1230
dne 1231
intro 1232
mp 681 858 1233
intro 1234
intro 1235
gen 1236
gen 1237
gen 1238
gen 1239
intro 1240
= 161 1098
imp 1242 76
all 1243
imp 1244 76
imp 1245 586
all 1246
all 1247
s 294
* 1249 5
s 1250
= 293 1251
imp 1252 76
all 1253
imp 1254 76
* 1 1251
+ 1256 119
= 17 1257
imp 1258 76
all 1259
imp 1260 76
imp 1261 76
imp 1255 1262
imp 1263 76
imp 1264 76
imp 1248 1265
imp 1266 76
imp 1267 76
imp 426 1268
imp 1269 76
imp 1270 76
all 1271
imp 1272 76
imp 1273 76
all 1274
imp 1275 76
= 455 1251
imp 1277 76
all 1278
imp 1279 76
+ 1256 104
= 17 1281
imp 1282 76
all 1283
imp 1284 76
imp 1285 76
imp 1280 1286
imp 1287 76
imp 1288 76
imp 1248 1289
imp 1290 76
imp 1291 76
imp 426 1292
imp 1293 76
imp 1294 76
all 1295
imp 1296 76
imp 1297 76
all 1298
imp 1299 76
imp 1300 96
imp 1276 1301
all 1302
all 1303
imp 656 1304
all 1305
imp 430 534
all 1307
all 1308
= 293 413
imp 1310 76
all 1311
imp 1312 76
+ 418 119
= 17 1314
imp 1315 76
all 1316
imp 1317 76
imp 1318 76
imp 1313 1319
imp 1320 76
imp 1321 76
imp 1309 1322
imp 1323 76
imp 1324 76
imp 426 1325
imp 1326 76
imp 1327 76
all 1328
imp 1329 76
imp 1330 76
all 1331
imp 1332 76
imp 1309 468
imp 1334 76
imp 1335 76
imp 426 1336
imp 1337 76
imp 1338 76
all 1339
imp 1340 76
imp 1341 76
all 1342
imp 1343 76
imp 1344 96
imp 1333 1345
all 1346
all 1347
ind 656
= 17 1
= 1 5
imp 430 586
all 1352
all 1353
imp 1354 468
imp 1355 76
imp 1356 76
imp 426 1357
imp 1358 76
imp 1359 76
all 1360
imp 1361 76
imp 1362 76
all 1363
imp 1364 76
imp 1365 480
spec 482 17 683
spec 1366 1 1367
mp 1344 1368 683
refl 1
law 1370
subst 1351 1 409 1369 1371
spec 1366 5 1367
mp 1333 1373 683
subst 1350 409 1 1372 1374
intro 1375
intro 1376
gen 1377
gen 1378
mp 1348 1349 1379
* 1 119
= 17 1381
imp 1382 76
imp 1071 1383
imp 1384 76
imp 1385 76
all 1386
s 570
= 161 1388
imp 1389 76
all 1390
imp 1391 76
imp 1392 1017
all 1393
all 1394
s 513
* 1396 5
s 1397
= 455 1398
imp 1399 76
all 1400
imp 1401 76
* 1 1398
+ 1403 104
= 17 1404
imp 1405 76
all 1406
imp 1407 76
imp 1408 76
imp 1402 1409
imp 1410 76
imp 1411 76
imp 1395 1412
imp 1413 76
imp 1414 76
imp 426 1415
imp 1416 76
imp 1417 76
all 1418
imp 1419 76
imp 1420 76
all 1421
imp 1422 76
* 1 205
= 5 1424
imp 1425 76
imp 1149 1426
imp 1427 76
imp 1428 76
all 1429
imp 1430 76
imp 1423 1431
imp 517 1094
all 1433
all 1434
imp 1435 554
imp 1436 76
imp 1437 76
imp 426 1438
imp 1439 76
imp 1440 76
all 1441
imp 1442 76
imp 1443 76
all 1444
imp 1445 76
* 1 431
= 5 1447
imp 1448 76
imp 1194 1449
imp 1450 76
imp 1451 76
all 1452
imp 1453 76
imp 1446 1454
all 1455
spec 627 104 683
spec 1456 17 1457
spec 1432 5 1458
mp 1276 1459 683
= 17 1424
imp 1461 76
imp 1149 1462
imp 1463 76
imp 1464 76
all 1465
= 293 1398
imp 1467 76
all 1468
imp 1469 76
+ 1403 119
= 17 1471
imp 1472 76
all 1473
imp 1474 76
imp 1475 76
imp 1470 1476
imp 1477 76
imp 1478 76
imp 1395 1479
imp 1480 76
imp 1481 76
imp 426 1482
imp 1483 76
imp 1484 76
all 1485
imp 1486 76
imp 1487 76
all 1488
imp 1489 76
s 921
= 161 1491
imp 1492 76
all 1493
imp 1494 76
imp 1495 1094
all 1496
all 1497
s 1098
* 1499 5
s 1500
= 455 1501
imp 1502 76
all 1503
imp 1504 76
* 1 1501
+ 1506 104
= 17 1507
imp 1508 76
all 1509
imp 1510 76
imp 1511 76
imp 1505 1512
imp 1513 76
imp 1514 76
imp 1498 1515
imp 1516 76
imp 1517 76
imp 426 1518
imp 1519 76
imp 1520 76
all 1521
imp 1522 76
imp 1523 76
all 1524
imp 1525 76
= 161 1078
imp 1527 76
all 1528
imp 1529 76
imp 1530 1169
all 1531
all 1532
* 1388 5
s 1534
= 455 1535
imp 1536 76
all 1537
imp 1538 76
* 1 1535
+ 1540 104
= 17 1541
imp 1542 76
all 1543
imp 1544 76
imp 1545 76
imp 1539 1546
imp 1547 76
imp 1548 76
imp 1533 1549
imp 1550 76
imp 1551 76
imp 426 1552
imp 1553 76
imp 1554 76
all 1555
imp 1556 76
imp 1557 76
all 1558
imp 1559 76
imp 1560 1449
imp 1561 76
imp 1562 76
all 1563
imp 1564 76
imp 1526 1565
imp 517 1169
all 1567
all 1568
imp 1569 554
imp 1570 76
imp 1571 76
imp 426 1572
imp 1573 76
imp 1574 76
all 1575
imp 1576 76
imp 1577 76
all 1578
imp 1579 76
v n12
* 5 1581
s 1582
+ 1583 1
= 1584 437
imp 1585 76
all 1586
imp 1587 76
+ 442 1582
= 119 1589
imp 1590 76
all 1591
imp 1592 76
imp 1593 76
imp 1588 1594
imp 1595 76
imp 360 1596
imp 569 1597
all 1598
all 1599
imp 1600 605
imp 1601 76
imp 1602 76
imp 426 1603
imp 1604 76
imp 1605 76
all 1606
imp 1607 76
imp 1608 76
all 1609
imp 1610 76
* 1 518
= 5 1612
imp 1613 76
imp 1611 1614
imp 1615 76
imp 1616 76
all 1617
imp 1618 76
imp 1580 1619
all 1620
spec 627 119 683
spec 1621 104 1622
spec 1566 5 1623
mp 1490 1624 683
= 104 17
= 119 1
* 5 205
* 17 431
= 1629 1
= 1 104
mp 1461 683 683
intro 1632
intro 1633
mp 1463 683 1634
intro 1635
dne 1636
refl 17
law 1638
subst 1631 17 1424 1637 1639
= 1629 1447
+ 294 1
= 1642 1535
imp 1643 76
all 1644
imp 1645 76
+ 1540 205
= 17 1647
imp 1648 76
all 1649
imp 1650 76
imp 1651 76
imp 1646 1652
imp 1653 76
imp 1654 76
imp 1533 1655
imp 1656 76
imp 1657 76
imp 426 1658
imp 1659 76
imp 1660 76
all 1661
imp 1662 76
imp 1663 76
all 1664
imp 1665 76
imp 1560 1350
imp 1666 1667
= 161 1153
imp 1669 76
all 1670
imp 1671 76
imp 1672 1597
all 1673
all 1674
* 1491 5
s 1676
= 293 1677
imp 1678 76
all 1679
imp 1680 76
* 1 1677
+ 1682 119
= 17 1683
imp 1684 76
all 1685
imp 1686 76
imp 1687 76
imp 1681 1688
imp 1689 76
imp 1690 76
imp 1675 1691
imp 1692 76
imp 1693 76
imp 426 1694
imp 1695 76
imp 1696 76
all 1697
imp 1698 76
imp 1699 76
all 1700
imp 1701 76
= 455 1677
imp 1703 76
all 1704
imp 1705 76
+ 1682 104
= 17 1707
imp 1708 76
all 1709
imp 1710 76
imp 1711 76
imp 1706 1712
imp 1713 76
imp 1714 76
imp 1675 1715
imp 1716 76
imp 1717 76
imp 426 1718
imp 1719 76
imp 1720 76
all 1721
imp 1722 76
imp 1723 76
all 1724
imp 1725 76
imp 1726 96
imp 1702 1727
all 1728
spec 1729 5 683
spec 1668 1 1730
= 104 1628
imp 1732 76
imp 1125 1733
mp 1125 683 683
intro 1735
intro 1736
mp 1734 683 1737
intro 1738
dne 1739
mp 1125 1731 1740
mp 1149 683 683
intro 1742
intro 1743
mp 1463 683 1744
intro 1745
dne 1746
mp 1149 1741 1747
refl 1628
law 1749
subst 1641 5 1 1748 1750
subst 1630 1424 17 1640 1751
mp 1732 683 683
intro 1753
intro 1754
mp 1734 683 1755
intro 1756
dne 1757
subst 1627 1628 17 1752 1758
mp 1626 683 1759
intro 1760
gen 1761
mp 1466 1625 1762
intro 1763
dne 1764
mp 37 683 1765
intro 1766
gen 1767
mp 1387 1460 1768
intro 1769
dne 1770
intro 1771
intro 1772
gen 1773
gen 1774
intro 1775
gen 1776
mp 1306 1380 1777
gen 1778
mp 658 1241 1779
intro 1780
imp 1387 76
= 104 1424
imp 1783 76
imp 1149 1784
imp 1785 76
imp 1786 76
all 1787
imp 1788 76
* 294 17
s 1790
= 7 1791
imp 1792 76
all 1793
imp 1794 76
* 1 1791
+ 1796 5
= 104 1797
imp 1798 76
all 1799
imp 1800 76
imp 1801 76
imp 1795 1802
imp 1803 76
imp 1804 76
all 1805
= 205 353
imp 1807 76
all 1808
imp 1809 76
imp 1810 76
imp 351 1811
imp 1812 76
imp 1813 76
all 1814
imp 1815 76
all 1816
spec 511 5 683
spec 1817 1 1818
spec 509 104 1819
= 119 1447
imp 1821 76
imp 1560 1822
imp 1823 76
imp 1824 76
all 1825
imp 1826 76
spec 1825 1 683
= 119 419
imp 1829 76
all 1830
imp 1831 76
imp 1832 76
imp 417 1833
imp 1834 76
= 431 353
imp 1836 76
all 1837
imp 1838 76
imp 1839 76
imp 351 1840
imp 1841 76
= 431 1009
imp 1843 76
all 1844
imp 1845 76
imp 1846 76
imp 1008 1847
imp 1848 76
imp 1842 1849
imp 1001 1850
all 1851
all 1852
= 161 1022
imp 1854 76
all 1855
imp 1856 76
+ 1027 17
= 119 1858
imp 1859 76
all 1860
imp 1861 76
imp 1862 76
imp 1857 1863
imp 1864 76
imp 1865 76
imp 1853 1866
imp 1867 76
imp 1868 76
imp 1835 1869
imp 1870 76
imp 1871 76
all 1872
imp 1873 76
spec 1147 17 683
* 409 17
s 1876
= 411 1877
imp 1878 76
all 1879
imp 1880 76
* 1 1877
+ 1882 409
= 104 1883
imp 1884 76
all 1885
imp 1886 76
imp 1887 76
imp 1881 1888
imp 1889 76
* 160 119
s 1891
= 7 1892
imp 1893 76
all 1894
imp 1895 76
* 1 1892
+ 1897 5
= 205 1898
imp 1899 76
all 1900
imp 1901 76
imp 1902 76
imp 1896 1903
imp 1904 76
* 435 119
s 1906
= 573 1907
imp 1908 76
all 1909
imp 1910 76
* 1 1907
+ 1912 571
= 205 1913
imp 1914 76
all 1915
imp 1916 76
imp 1917 76
imp 1911 1918
imp 1919 76
imp 1905 1920
imp 569 1921
all 1922
all 1923
imp 1924 1805
imp 1925 76
imp 1926 76
imp 1890 1927
imp 1928 76
spec 1872 5 683
mp 1890 683 683
= 455 1388
imp 1932 76
all 1933
imp 1934 76
* 314 205
s 1936
= 7 1937
imp 1938 76
all 1939
imp 1940 76
* 1 1937
+ 1942 5
= 431 1943
imp 1944 76
all 1945
imp 1946 76
imp 1947 76
imp 1941 1948
imp 1949 76
s 314
* 1951 205
s 1952
= 1004 1953
imp 1954 76
all 1955
imp 1956 76
* 1 1953
+ 1958 1002
= 431 1959
imp 1960 76
all 1961
imp 1962 76
imp 1963 76
imp 1957 1964
imp 1965 76
imp 1950 1966
imp 1935 1967
* 160 431
s 1969
= 7 1970
imp 1971 76
all 1972
imp 1973 76
* 1 1970
+ 1975 5
= 518 1976
imp 1977 76
all 1978
imp 1979 76
imp 1980 76
imp 1974 1981
imp 1982 76
* 435 431
s 1984
= 1081 1985
imp 1986 76
all 1987
imp 1988 76
* 1 1985
+ 1990 1079
= 518 1991
imp 1992 76
all 1993
imp 1994 76
imp 1995 76
imp 1989 1996
imp 1997 76
imp 1983 1998
imp 1495 1999
all 2000
spec 2001 5 683
spec 1968 1 2002
+ 518 1
= 2004 1098
imp 2005 76
all 2006
imp 2007 76
= 455 570
imp 2009 76
all 2010
imp 2011 76
+ 570 1
= 2013 5
imp 2014 76
all 2015
imp 2016 76
= 455 5
imp 2018 76
all 2019
imp 2020 76
imp 2017 2021
imp 2012 2022
= 293 17
imp 2024 76
all 2025
imp 2026 76
= 293 5
imp 2028 76
all 2029
imp 2030 76
imp 100 2031
imp 2027 2032
all 2033
spec 117 6 683
spec 2034 431 2035
spec 2023 513 2036
mp 569 2037 683
spec 94 431 683
mp 2008 2038 2039
mp 1245 2003 2040
mp 1905 2041 683
intro 2042
intro 2043
gen 2044
gen 2045
mp 1924 683 2046
mp 1804 2047 683
intro 2048
mp 1926 1931 2049
intro 2050
mp 1929 1930 2051
intro 2052
mp 1874 1875 2053
intro 2054
mp 1149 683 2055
* 1249 17
s 2057
= 434 2058
imp 2059 76
all 2060
imp 2061 76
* 1 2058
+ 2063 432
= 104 2064
imp 2065 76
all 2066
imp 2067 76
imp 2068 76
imp 2062 2069
imp 2070 76
= 293 2058
imp 2072 76
all 2073
imp 2074 76
+ 2063 119
= 104 2076
imp 2077 76
all 2078
imp 2079 76
imp 2080 76
imp 2075 2081
imp 2082 76
* 1396 104
s 2084
= 1642 2085
imp 2086 76
all 2087
imp 2088 76
* 1 2085
+ 2090 205
= 119 2091
imp 2092 76
all 2093
imp 2094 76
imp 2095 76
imp 2089 2096
imp 2097 76
= 7 2085
imp 2099 76
all 2100
imp 2101 76
+ 2090 5
= 119 2103
imp 2104 76
all 2105
imp 2106 76
imp 2107 76
imp 2102 2108
imp 2109 76
imp 2110 1627
imp 2098 2111
* 1499 119
s 2113
= 161 2114
imp 2115 76
all 2116
imp 2117 76
* 1 2114
+ 2119 17
= 205 2120
imp 2121 76
all 2122
imp 2123 76
imp 2124 76
imp 2118 2125
imp 2126 76
= 7 2114
imp 2128 76
all 2129
imp 2130 76
+ 2119 5
= 205 2132
imp 2133 76
all 2134
imp 2135 76
imp 2136 76
imp 2131 2137
imp 2138 76
imp 2139 96
imp 2127 2140
all 2141
= 161 1937
imp 2143 76
all 2144
imp 2145 76
+ 1942 17
= 431 2147
imp 2148 76
all 2149
imp 2150 76
imp 2151 76
imp 2146 2152
imp 2153 76
imp 1950 96
imp 2154 2155
all 2156
all 2157
= 518 382
imp 2159 76
all 2160
imp 2161 76
imp 2162 76
imp 380 2163
imp 2164 76
= 518 394
imp 2166 76
all 2167
imp 2168 76
imp 2169 76
imp 393 2170
imp 2171 76
imp 2172 96
imp 2165 2173
all 2174
all 2175
all 2176
spec 407 17 683
spec 2177 5 2178
spec 2158 292 2179
spec 2142 104 2180
spec 2112 1424 2181
mp 2083 2182 683
= 1642 294
imp 2184 76
all 2185
imp 2186 76
+ 513 1
= 2188 513
imp 2189 76
all 2190
imp 2191 76
* 513 104
s 2193
= 7 2194
imp 2195 76
all 2196
imp 2197 76
* 1 2194
+ 2199 5
= 119 2200
imp 2201 76
all 2202
imp 2203 76
imp 2204 76
imp 2198 2205
imp 2206 76
= 521 2085
imp 2208 76
all 2209
imp 2210 76
+ 2090 519
= 119 2212
imp 2213 76
all 2214
imp 2215 76
imp 2216 76
imp 2211 2217
imp 2218 76
imp 2207 2219
imp 2192 2220
imp 1245 1921
all 2222
spec 2223 119 683
spec 2221 1 2224
spec 84 292 683
mp 2187 2225 2226
mp 1804 2227 683
mp 2071 2183 2228
mp 1783 2056 2229
intro 2230
mp 1786 1828 2231
intro 2232
mp 1827 683 2233
intro 2234
gen 2235
mp 1806 1820 2236
intro 2237
dne 2238
intro 2239
mp 553 683 683
intro 2241
intro 2242
mp 555 683 2243
intro 2244
dne 2245
mp 553 2240 2246
intro 2247
mp 537 683 683
intro 2249
intro 2250
mp 555 683 2251
intro 2252
dne 2253
mp 537 2248 2254
intro 2255
mp 556 683 683
intro 2257
intro 2258
mp 558 683 2259
intro 2260
dne 2261
mp 556 2256 2262
intro 2263
mp 426 683 683
intro 2265
intro 2266
mp 558 683 2267
intro 2268
dne 2269
mp 426 2264 2270
intro 2271
mp 559 2272 683
mp 1789 683 2273
intro 2274
gen 2275
mp 561 683 2276
intro 2277
dne 2278
mp 1782 683 2279
intro 2280
gen 2281
mp 564 683 2282
intro 2283
dne 2284
intro 2285
gen 2286
gen 2287
gen 2288
mp 628 1781 2289
intro 2290
imp 369 76
all 2292
* 376 1
+ 2294 5
= 2295 17
imp 2296 76
all 2297
imp 2298 76
imp 2299 76
imp 393 2300
imp 2301 76
imp 2302 76
all 2303
imp 2304 76
* 177 5
spec 500 2306 683
spec 2305 17 2307
imp 401 76
all 2309
imp 2310 76
spec 2309 1 683
= 2295 205
imp 2313 76
all 2314
imp 2315 76
imp 2316 76
imp 393 2317
imp 2318 76
imp 2319 401
* 160 205
s 2321
= 7 2322
imp 2323 76
all 2324
imp 2325 76
* 2322 1
+ 2327 5
= 2328 431
imp 2329 76
all 2330
imp 2331 76
imp 2332 76
imp 2326 2333
imp 2334 76
* 1 2322
+ 2336 5
= 431 2337
imp 2338 76
all 2339
imp 2340 76
imp 2341 76
imp 2326 2342
imp 2343 76
imp 2335 2344
all 2345
= 362 518
imp 2347 76
all 2348
imp 2349 76
imp 2350 76
imp 351 2351
imp 2352 76
= 518 353
imp 2354 76
all 2355
imp 2356 76
imp 2357 76
imp 351 2358
imp 2359 76
imp 2353 2360
all 2361
all 2362
spec 505 104 683
spec 2363 17 2364
spec 2346 5 2365
spec 2320 1 2366
mp 369 2367 683
mp 360 2312 2368
intro 2369
mp 2311 683 2370
intro 2371
gen 2372
mp 2293 2308 2373
intro 2374
dne 2375
gen 2376
gen 2377
gen 2378
mp 512 2291 2379
intro 2380
mp 351 683 683
intro 2382
intro 2383
mp 368 683 2384
intro 2385
dne 2386
mp 351 683 2387
mp 366 683 683
intro 2389
intro 2390
mp 368 683 2391
intro 2392
dne 2393
spec 384 1 683
= 205 1
* 376 5
+ 2397 17
= 2398 42
= 2294 381
spec 59 347 683
spec 2400 1 2401
refl 362
law 2403
subst 2399 361 352 2402 2404
= 1 2398
subst 2406 362 119 683 2404
subst 2396 362 353 2405 2407
mp 354 2395 2408
intro 2409
mp 386 683 2410
intro 2411
gen 2412
mp 365 2394 2413
intro 2414
dne 2415
mp 357 2388 2416
intro 2417
intro 2418
gen 2419
gen 2420
gen 2421
gen 2422
mp 506 2381 2423
intro 2424
= 332 160
imp 2426 76
all 2427
imp 2428 76
imp 2429 76
imp 331 2430
imp 2431 76
imp 2432 76
all 2433
imp 2434 76
imp 499 2435
all 2436
= 7 160
imp 2438 76
all 2439
imp 2440 76
* 160 1
+ 2442 5
= 2443 0
imp 2444 76
all 2445
imp 2446 76
imp 2447 76
imp 2441 2448
imp 2449 76
imp 2450 76
all 2451
imp 2452 76
ind 499
+ 51 0
= 2455 0
imp 2456 76
all 2457
imp 2458 76
imp 2459 76
imp 488 2460
imp 2461 76
spec 2451 0 683
spec 488 1 683
mp 488 683 2464
* 177 0
+ 2466 0
= 2467 0
spec 2457 0 683
* 6 0
+ 2470 0
= 2471 1
mul0 177
law 2473
add0 2466
law 2475
subst 2472 2466 0 2474 2476
mp 2468 2469 2477
intro 2478
mp 2459 2465 2479
intro 2480
mp 2462 2463 2481
intro 2482
mp 2453 2454 2483
= 7 292
imp 2485 76
all 2486
imp 2487 76
+ 302 5
= 2489 314
imp 2490 76
all 2491
imp 2492 76
imp 2493 76
imp 2488 2494
imp 2495 76
imp 2496 76
all 2497
imp 2498 76
mp 493 683 683
intro 2500
intro 2501
mp 495 683 2502
intro 2503
dne 2504
= 7 294
imp 2506 76
all 2507
imp 2508 76
* 294 1
+ 2510 5
= 2511 292
imp 2512 76
all 2513
imp 2514 76
imp 2515 76
imp 2509 2516
imp 2517 76
imp 2518 76
all 2519
imp 2520 76
= 6 314
imp 2522 76
+ 435 1
= 2524 292
imp 2525 76
all 2526
imp 2527 76
+ 302 160
= 2529 314
imp 2530 76
all 2531
imp 2532 76
imp 2533 76
imp 2528 2534
imp 2535 76
spec 2519 6 683
= 161 292
imp 2538 76
all 2539
imp 2540 76
= 160 1
imp 2542 76
+ 1951 1
= 2544 5
imp 2545 76
all 2546
imp 2547 76
imp 2543 2548
imp 2021 2549
spec 199 6 683
spec 2550 314 2551
mp 2541 2552 683
mp 2523 2553 683
mp 2528 683 2554
+ 319 6
= 2556 160
spec 2531 1 683
+ 299 160
= 2559 1
s 332
+ 299 17
s 2562
= 2563 177
refl 2561
law 2565
subst 2564 332 17 683 2566
addS 319 5
law 2568
subst 2560 2561 160 2567 2569
mp 2557 2558 2570
intro 2571
mp 2533 2555 2572
intro 2573
mp 2536 2537 2574
intro 2575
mp 2521 683 2576
intro 2577
= 484 292
imp 2579 76
all 2580
imp 2581 76
+ 302 0
= 2583 314
imp 2584 76
all 2585
imp 2586 76
imp 2587 76
imp 2582 2588
imp 2589 76
spec 2519 0 683
spec 488 104 683
mp 2582 683 2592
* 314 177
+ 2594 0
= 2595 160
spec 2585 177 683
* 292 6
+ 2598 0
= 2599 1
+ 319 314
+ 299 292
= 2602 1
+ 57 1
+ 57 160
= 2604 2605
= 1 292
= 1 160
refl 6
law 2609
subst 2608 6 314 683 2610
refl 314
law 2612
subst 2607 314 6 2611 2613
+ 51 6
refl 2615
law 2616
subst 2606 6 314 2614 2617
subst 2603 2556 160 2570 2618
mulS 314 1
law 2620
add0 2594
law 2622
subst 2600 2594 2601 2621 2623
subst 2600 2601 160 2619 2624
mp 2596 2597 2625
intro 2626
mp 2587 2593 2627
intro 2628
mp 2590 2591 2629
intro 2630
mp 2521 683 2631
intro 2632
mp 2523 2578 2633
intro 2634
dne 2635
mp 2521 683 2636
intro 2637
gen 2638
mp 492 2505 2639
intro 2640
dne 2641
intro 2642
mp 331 683 683
intro 2644
intro 2645
mp 495 683 2646
intro 2647
dne 2648
mp 331 2643 2649
mp 2499 683 2650
intro 2651
gen 2652
mp 498 683 2653
intro 2654
dne 2655
intro 2656
gen 2657
mp 2437 2484 2658
gen 2659
mp 501 2425 2660
intro 2661
imp 89 488
spec 167 0 683
spec 2663 1 2664
spec 89 1 683
mp 89 2665 2666
gen 2667
mp 489 2662 2668
intro 2669
= 5 409
= 17 409
= 293 1877
imp 2673 76
all 2674
imp 2675 76
+ 1882 119
= 104 2677
imp 2678 76
all 2679
imp 2680 76
imp 2681 76
imp 2676 2682
imp 2683 76
= 7 1877
imp 2685 76
all 2686
imp 2687 76
+ 1882 5
= 104 2689
imp 2690 76
all 2691
imp 2692 76
imp 2693 76
imp 2688 2694
imp 2695 76
= 104 1
imp 2696 2697
imp 2684 2698
* 409 104
s 2700
= 161 2701
imp 2702 76
all 2703
imp 2704 76
* 1 2701
+ 2706 17
= 119 2707
imp 2708 76
all 2709
imp 2710 76
imp 2711 76
imp 2705 2712
imp 2713 76
= 7 2701
imp 2715 76
all 2716
imp 2717 76
+ 2706 5
= 119 2719
imp 2720 76
all 2721
imp 2722 76
imp 2723 76
imp 2718 2724
imp 2725 76
imp 2726 96
imp 2714 2727
all 2728
= 431 382
imp 2730 76
all 2731
imp 2732 76
imp 2733 76
imp 380 2734
imp 2735 76
= 431 394
imp 2737 76
all 2738
imp 2739 76
imp 2740 76
imp 393 2741
imp 2742 76
imp 2743 96
imp 2736 2744
all 2745
all 2746
all 2747
spec 407 5 683
spec 2748 1 2749
spec 405 0 2750
spec 2729 17 2751
spec 2699 409 2752
mp 467 2753 683
mp 426 2754 683
intro 2755
mp 467 683 683
intro 2757
intro 2758
mp 469 683 2759
intro 2760
dne 2761
mp 467 2756 2762
intro 2763
mp 454 683 683
intro 2765
intro 2766
mp 469 683 2767
intro 2768
dne 2769
mp 454 2764 2770
intro 2771
mp 470 683 683
intro 2773
intro 2774
mp 472 683 2775
intro 2776
dne 2777
mp 470 2772 2778
intro 2779
mp 472 683 2267
intro 2781
dne 2782
mp 426 2780 2783
intro 2784
mp 473 2785 683
mp 2672 683 2786
intro 2787
gen 2788
mp 475 683 2789
intro 2790
dne 2791
mp 2671 683 2792
intro 2793
gen 2794
mp 478 683 2795
intro 2796
dne 2797
intro 2798
gen 2799
gen 2800
mp 483 2670 2801
intro 2802
+ 2294 17
= 2804 205
imp 2805 76
all 2806
imp 2807 76
imp 2808 76
imp 380 2809
imp 2810 76
* 292 205
s 2812
= 455 2813
imp 2814 76
all 2815
imp 2816 76
* 2813 1
+ 2818 104
= 2819 431
imp 2820 76
all 2821
imp 2822 76
imp 2823 76
imp 2817 2824
imp 2825 76
= 7 2813
imp 2827 76
all 2828
imp 2829 76
+ 2818 5
= 2831 431
imp 2832 76
all 2833
imp 2834 76
imp 2835 76
imp 2830 2836
imp 2837 76
imp 2838 1350
imp 2826 2839
* 294 431
s 2841
= 161 2842
imp 2843 76
all 2844
imp 2845 76
* 2842 1
+ 2847 17
= 2848 518
imp 2849 76
all 2850
imp 2851 76
imp 2852 76
imp 2846 2853
imp 2854 76
= 7 2842
imp 2856 76
all 2857
imp 2858 76
+ 2847 5
= 2860 518
imp 2861 76
all 2862
imp 2863 76
imp 2864 76
imp 2859 2865
imp 2866 76
imp 2867 96
imp 2855 2868
all 2869
= 320 570
imp 2871 76
all 2872
imp 2873 76
imp 2874 76
imp 318 2875
imp 2876 76
= 332 570
imp 2878 76
all 2879
imp 2880 76
imp 2881 76
imp 331 2882
imp 2883 76
imp 2884 96
imp 2877 2885
all 2886
all 2887
spec 344 119 683
spec 2888 346 2889
spec 2870 5 2890
spec 2840 1 2891
* 1 2813
+ 2893 5
= 431 2894
imp 2895 76
all 2896
imp 2897 76
imp 2898 76
imp 2830 2899
imp 2900 76
imp 2901 2838
* 1970 1
+ 2903 5
= 2904 518
imp 2905 76
all 2906
imp 2907 76
imp 2908 76
imp 1974 2909
imp 2910 76
imp 1983 2911
all 2912
= 570 353
imp 2914 76
all 2915
imp 2916 76
imp 2917 76
imp 351 2918
imp 2919 76
= 362 570
imp 2921 76
all 2922
imp 2923 76
imp 2924 76
imp 351 2925
imp 2926 76
imp 2920 2927
all 2928
all 2929
spec 373 119 683
spec 2930 104 2931
spec 2913 17 2932
spec 2902 5 2933
mp 389 2934 683
mp 2811 2892 2935
spec 2902 1 2933
mp 401 2937 683
mp 2319 2936 2938
intro 2939
intro 2940
gen 2941
gen 2942
gen 2943
gen 2944
gen 2945
mp 408 2803 2946
intro 2947
mp 359 683 2384
intro 2949
dne 2950
mp 351 683 2951
mp 357 683 683
intro 2953
intro 2954
mp 359 683 2955
intro 2956
dne 2957
spec 2806 1 683
= 2398 1
= 1 205
refl 119
law 2962
subst 2961 119 353 683 2963
subst 2960 353 119 2964 2405
mp 363 2959 2965
intro 2966
mp 2808 683 2967
intro 2968
gen 2969
mp 356 2958 2970
intro 2971
dne 2972
mp 366 2952 2973
intro 2974
intro 2975
gen 2976
gen 2977
gen 2978
gen 2979
mp 374 2948 2980
intro 2981
imp 304 76
all 2983
= 300 2562
+ 1 119
+ 1 104
= 2986 2987
= 119 104
imp 2988 2989
+ 1 205
= 2991 13
= 205 5
imp 2992 2993
all 2994
spec 46 104 683
spec 2995 17 2996
spec 2990 299 2997
+ 1790 119
= 2999 1
= 431 1
+ 2510 104
+ 1790 104
= 3002 3003
= 1 17
= 8 104
imp 3006 76
all 3007
imp 3008 76
imp 3009 1350
imp 113 3010
spec 203 5 683
spec 3011 1 3012
= 455 294
imp 3014 76
all 3015
imp 3016 76
= 293 513
imp 3018 76
all 3019
imp 3020 76
+ 590 104
= 3022 431
+ 2510 119
= 3024 431
imp 3025 188
imp 3023 3026
imp 3021 3027
= 1642 1098
imp 3029 76
all 3030
imp 3031 76
+ 1021 119
= 3033 518
* 513 1
+ 3035 205
= 3036 518
imp 3037 188
imp 3034 3038
imp 3032 3039
all 3040
= 2188 1388
imp 3042 76
all 3043
imp 3044 76
+ 1099 205
= 3046 570
* 1098 1
+ 3048 17
= 3049 570
imp 3050 188
imp 3047 3051
imp 3045 3052
all 3053
all 3054
= 293 1491
imp 3056 76
all 3057
imp 3058 76
+ 1534 104
= 3060 921
* 1388 1
+ 3062 17
= 3063 921
imp 3064 188
imp 3061 3065
imp 3059 3066
all 3067
all 3068
all 3069
= 300 1078
= 303 1078
imp 3072 188
imp 3071 3073
imp 298 3074
all 3075
all 3076
all 3077
all 3078
spec 312 205 683
spec 3079 119 3080
spec 3070 17 3081
spec 3055 104 3082
spec 3041 1 3083
spec 3028 5 3084
mp 3017 3085 683
mp 304 3086 683
mp 301 3087 683
mp 100 3013 3088
= 1642 513
imp 3090 76
all 3091
imp 3092 76
= 2999 431
= 3002 431
imp 3095 3009
imp 3094 3096
imp 3093 3097
= 2188 1098
imp 3099 76
all 3100
imp 3101 76
+ 1021 205
= 3103 518
+ 3035 119
= 3105 518
imp 3106 188
imp 3104 3107
imp 3102 3108
all 3109
+ 1098 1
= 3111 1388
imp 3112 76
all 3113
imp 3114 76
+ 1099 431
= 3116 570
imp 3117 3051
imp 3115 3118
all 3119
all 3120
spec 3070 104 3081
spec 3121 17 3122
spec 3110 5 3123
spec 3098 1 3124
mp 298 3125 683
mp 301 3126 683
mp 304 3127 683
mp 188 3089 3128
refl 5
law 3130
subst 3005 5 1 3129 3131
subst 1351 1 5 3132 1371
refl 2562
law 3134
subst 3004 5 1 3133 3135
= 1 3022
refl 303
law 3138
subst 3137 303 205 683 3139
subst 3001 303 2562 3136 3140
subst 3000 205 2562 3141 683
mp 2985 2998 3142
mp 1626 683 3143
intro 3144
gen 3145
mp 2984 683 3146
intro 3147
dne 3148
mp 37 683 3149
intro 3150
gen 3151
mp 323 683 3152
intro 3153
dne 3154
intro 3155
mp 336 683 683
intro 3157
intro 3158
mp 338 683 3159
intro 3160
dne 3161
mp 336 3156 3162
intro 3163
mp 338 683 2646
intro 3165
dne 3166
mp 331 3164 3167
intro 3168
mp 339 3169 683
intro 3170
mp 324 683 683
intro 3172
intro 3173
mp 326 683 3174
intro 3175
dne 3176
mp 324 3171 3177
intro 3178
mp 318 683 683
intro 3180
intro 3181
mp 326 683 3182
intro 3183
dne 3184
mp 318 3179 3185
intro 3186
mp 327 3187 683
intro 3188
intro 3189
gen 3190
gen 3191
gen 3192
gen 3193
mp 345 2982 3194
intro 3195
s 2999
+ 3197 1
= 3198 2999
imp 3199 76
all 3200
imp 3201 76
spec 173 300 683
+ 3022 1
= 3204 2999
imp 3205 76
all 3206
imp 3207 76
= 3198 3022
imp 3209 76
all 3210
imp 3211 76
+ 2193 205
s 3213
+ 3214 1
* 513 17
+ 3216 119
= 3215 3217
imp 3218 76
all 3219
imp 3220 76
+ 3217 1
= 3222 5
imp 3223 76
all 3224
imp 3225 76
= 3215 5
imp 3227 76
all 3228
imp 3229 76
imp 3226 3230
imp 3221 3231
* 1098 119
+ 3233 431
s 3234
+ 3235 1
= 3236 17
imp 3237 76
all 3238
imp 3239 76
= 3236 5
imp 3241 76
all 3242
imp 3243 76
imp 100 3244
imp 3240 3245
all 3246
s 300
spec 117 3248 683
spec 3247 303 3249
spec 3232 300 3250
+ 1790 294
+ 3252 1
= 3253 3022
imp 3254 76
all 3255
imp 3256 76
= 3198 3252
imp 3258 76
all 3259
imp 3260 76
+ 2193 513
= 3215 3262
imp 3263 76
all 3264
imp 3265 76
+ 3262 1
= 3267 5
imp 3268 76
all 3269
imp 3270 76
imp 3271 3230
imp 3266 3272
spec 3247 2602 3249
spec 3273 303 3274
+ 1790 292
+ 3276 1
= 3277 3252
imp 3278 76
all 3279
imp 3280 76
= 3198 3276
imp 3282 76
all 3283
imp 3284 76
+ 2193 294
= 3215 3286
imp 3287 76
all 3288
imp 3289 76
+ 3286 1
= 3291 5
imp 3292 76
all 3293
imp 3294 76
imp 3295 3230
imp 3290 3296
+ 299 314
spec 3247 3298 3249
spec 3297 2602 3299
= 3248 3298
= 3197 1
imp 3302 3230
spec 102 3248 683
spec 3303 3298 3304
= 1 3276
addS 299 104
law 3307
refl 3298
law 3309
subst 3306 3298 3248 3308 3310
mp 3301 3305 3311
mp 3285 3300 3312
+ 1790 1
= 3314 1790
imp 3315 76
all 3316
imp 3317 76
+ 2193 1
= 3319 2193
imp 3320 76
all 3321
imp 3322 76
= 1642 5
imp 3324 76
all 3325
imp 3326 76
+ 2193 5
= 3291 3328
imp 3329 76
all 3330
imp 3331 76
imp 3327 3332
imp 3323 3333
+ 3233 1
= 3335 3233
imp 3336 76
all 3337
imp 3338 76
+ 3233 17
+ 3340 1
+ 3233 5
= 3341 3342
imp 3343 76
all 3344
imp 3345 76
imp 100 3346
imp 3339 3347
all 3348
* 1388 205
+ 3350 1
= 3351 104
imp 3352 76
all 3353
imp 3354 76
+ 3350 17
+ 3356 1
= 3357 127
imp 3358 76
all 3359
imp 3360 76
imp 100 3361
imp 3355 3362
all 3363
all 3364
spec 136 299 683
spec 3365 299 3366
spec 3349 314 3367
spec 3334 292 3368
spec 84 299 683
mp 3318 3369 3370
mp 298 3371 683
mp 3281 3313 3372
mp 3261 3275 3373
+ 590 1
= 3375 3022
imp 3376 76
all 3377
imp 3378 76
= 3253 590
imp 3380 76
all 3381
imp 3382 76
= 3267 3216
imp 3384 76
all 3385
imp 3386 76
+ 3216 1
= 3388 5
imp 3389 76
all 3390
imp 3391 76
imp 3392 3271
imp 3387 3393
+ 3233 1098
+ 3395 1
= 3396 17
imp 3397 76
all 3398
imp 3399 76
= 3396 5
imp 3401 76
all 3402
imp 3403 76
imp 100 3404
imp 3400 3405
all 3406
spec 117 2602 683
spec 3407 302 3408
spec 3394 303 3409
* 294 160
+ 3411 1
= 3412 590
imp 3413 76
all 3414
imp 3415 76
= 3253 3411
imp 3417 76
all 3418
imp 3419 76
* 513 314
= 3267 3421
imp 3422 76
all 3423
imp 3424 76
+ 3421 1
= 3426 5
imp 3427 76
all 3428
imp 3429 76
imp 3430 3271
imp 3425 3431
spec 3407 2598 3408
spec 3432 302 3433
= 2602 2598
= 3252 1
imp 3436 3271
spec 102 2602 683
spec 3437 2598 3438
= 1 3411
mulS 292 5
law 3441
refl 2598
law 3443
subst 3440 2598 2602 3442 3444
mp 3435 3439 3445
mp 3420 3434 3446
= 3426 1021
imp 3448 76
all 3449
imp 3450 76
imp 2021 3451
imp 2192 3452
= 3111 1098
imp 3454 76
all 3455
imp 3456 76
* 1098 17
+ 3458 1
= 3459 1099
imp 3460 76
all 3461
imp 3462 76
imp 100 3463
imp 3457 3464
all 3465
+ 1388 1
= 3467 104
imp 3468 76
all 3469
imp 3470 76
* 1388 17
+ 3472 1
= 3473 140
imp 3474 76
all 3475
imp 3476 76
imp 100 3477
imp 3471 3478
all 3479
all 3480
spec 149 292 683
spec 3481 292 3482
spec 3466 6 3483
spec 3453 1 3484
mp 2187 3485 2226
mp 196 3486 683
mp 3416 3447 3487
mp 3383 3410 3488
= 303 303
spec 3377 17 683
mp 3490 3491 3139
intro 3492
mp 3379 3489 3493
mp 3257 3374 3494
mp 3212 3251 3495
= 303 300
= 3022 1
imp 3498 3226
spec 102 303 683
spec 3499 300 3500
= 1 2999
refl 300
law 3503
subst 3502 300 205 683 3504
subst 3498 205 300 3505 683
mp 3497 3501 3506
mp 3208 3496 3507
mp 3202 3203 3508
intro 3509
imp 188 76
spec 290 1 683
spec 289 5 3512
mp 3511 3513 683
mp 196 3510 3514
intro 3515
dne 3516
intro 3517
intro 3518
intro 3519
gen 3520
gen 3521
gen 3522
gen 3523
gen 3524
gen 3525
mp 313 3196 3526
intro 3527
imp 1351 76
spec 199 1 683
spec 198 5 3530
imp 113 76
imp 3532 3009
spec 190 5 683
spec 3533 1 3534
mp 184 3535 683
mp 188 3531 3536
imp 1350 113
spec 102 5 683
spec 3538 1 3539
subst 1351 1 5 683 1371
mp 96 3540 3541
mp 100 683 3542
intro 3543
mp 3529 3537 3544
intro 3545
gen 3546
gen 3547
mp 291 3528 3548
intro 3549
+ 205 659
+ 119 661
= 3551 3552
imp 3553 76
all 3554
imp 3555 76
imp 3556 76
all 3557
imp 3558 76
+ 431 786
+ 205 788
= 3560 3561
imp 3562 76
all 3563
imp 3564 76
imp 3565 76
all 3566
imp 3567 76
* 431 17
+ 205 3569
= 3570 3552
imp 3571 76
all 3572
imp 3573 76
spec 3566 5 683
spec 3572 1 683
+ 17 207
+ 17 209
= 3577 3578
+ 1 3570
+ 119 659
+ 1 3581
= 3580 3582
= 3570 3581
imp 3583 3584
* 518 104
+ 431 3586
+ 1 3587
= 3588 13
= 3587 5
imp 3589 3590
all 3591
spec 46 207 683
spec 3592 209 3593
spec 3585 17 3594
+ 104 3570
= 3596 1
+ 205 104
+ 3598 3569
= 3599 1
+ 119 104
+ 3601 659
= 3602 1
+ 17 104
+ 1424 3604
+ 104 3581
= 1 3606
= 3606 1
+ 1424 104
+ 17 3609
+ 432 1
+ 104 3611
+ 432 105
= 3612 3613
+ 119 8
+ 5 120
= 3615 3616
all 3617
spec 34 17 683
spec 3618 1424 3619
spec 3614 104 3620
= 3606 105
= 3581 1
+ 104 1424
= 120 2986
spec 15 104 683
spec 3625 1424 3626
= 3581 120
= 661 1447
spec 59 205 683
spec 3629 1 3630
refl 209
law 3632
subst 3628 208 1424 3631 3633
subst 3623 3624 3609 3627 3634
refl 3578
law 3636
subst 3622 209 3609 3635 3637
subst 3608 3610 3605 3621 3638
subst 3607 3578 3605 3639 3637
+ 3604 1424
+ 104 119
+ 3642 432
= 3643 1
+ 17 3624
+ 119 432
+ 104 3646
= 3647 105
refl 3645
law 3649
subst 3648 3624 3609 3627 3650
+ 3642 1
+ 104 120
= 3652 3653
+ 119 5
+ 3655 1
= 3656 3615
all 3657
spec 23 17 683
spec 3658 104 3659
spec 3654 1424 3660
subst 3644 3645 3610 3651 3661
subst 3644 3610 3605 3621 3662
+ 3604 208
+ 3642 659
= 3665 3652
refl 3664
law 3667
subst 3666 208 1424 3631 3668
+ 1 659
= 3602 3670
spec 3625 17 3626
refl 219
law 3673
subst 3671 218 3604 3672 3674
subst 3603 3664 3641 3669 3675
subst 3603 3641 3605 3663 3676
subst 3603 3605 3578 3640 3677
subst 3600 219 3578 3678 683
+ 17 119
+ 1628 3680
= 1 3599
+ 3680 1628
+ 104 205
+ 3684 1629
= 3685 1
+ 1628 119
+ 17 3687
+ 1629 1
+ 104 3689
+ 1629 105
= 3690 3691
spec 3618 1628 3619
spec 3692 119 3693
+ 119 1628
+ 17 3695
+ 205 1629
+ 104 3697
= 3698 105
+ 205 1
= 3700 2991
spec 15 119 683
spec 3701 1628 3702
refl 3696
law 3704
subst 3699 3695 3687 3703 3705
+ 3684 1
+ 104 3700
= 3707 3708
spec 3658 119 3659
spec 3709 1628 3710
subst 3686 3696 3688 3706 3711
subst 3686 3688 3681 3694 3712
+ 3680 206
+ 3684 3569
= 3715 3707
spec 3629 5 3630
refl 3714
law 3718
subst 3716 206 1628 3717 3719
+ 1 3569
= 3599 3721
spec 3701 17 3702
refl 217
law 3724
subst 3722 125 3680 3723 3725
subst 3600 3714 3683 3720 3726
subst 3600 3683 3681 3713 3727
subst 3682 217 3681 3728 3725
= 3596 105
= 3570 1
= 3570 3700
refl 207
law 3733
subst 3732 206 1628 3717 3734
subst 3731 3695 3687 3703 3735
refl 3577
law 3737
subst 3730 207 3687 3736 3738
subst 3597 3688 3681 3694 3739
subst 3597 3681 217 3729 3740
subst 3597 217 3578 3679 3741
mp 3579 3595 3742
mp 210 3576 3743
intro 3744
mp 3574 3575 3745
intro 3746
mp 3568 683 3747
intro 3748
gen 3749
mp 222 683 3750
intro 3751
dne 3752
mp 3559 683 3753
intro 3754
gen 3755
mp 225 683 3756
intro 3757
dne 3758
intro 3759
gen 3760
gen 3761
gen 3762
gen 3763
mp 284 3550 3764
intro 3765
= 676 104
imp 3767 76
all 3768
imp 3769 76
+ 104 138
= 676 3771
imp 3772 76
all 3773
imp 3774 76
= 676 138
imp 3776 76
all 3777
imp 3778 76
= 208 3655
imp 3780 76
all 3781
imp 3782 76
= 208 119
imp 3784 76
all 3785
imp 3786 76
imp 3783 3787
imp 838 3788
= 661 18
imp 3790 76
all 3791
imp 3792 76
= 661 17
imp 3794 76
all 3795
imp 3796 76
imp 3793 3797
imp 875 3798
all 3799
spec 275 104 683
spec 3800 17 3801
spec 3789 140 3802
= 140 140
spec 3777 5 683
refl 140
law 3806
mp 3804 3805 3807
intro 3808
mp 3779 3803 3809
= 237 236
spec 3773 1 683
* 119 5
= 3813 1
= 1 3771
refl 236
law 3816
subst 3815 236 238 683 3817
+ 0 3813
= 1 3819
= 3819 1
+ 0 617
spec 3 617 683
= 3819 2
= 676 1381
spec 59 104 683
spec 3825 1 3826
refl 238
law 3828
subst 3824 237 617 3827 3829
subst 3821 3822 617 3823 3830
subst 3820 238 617 3831 3829
subst 3814 617 238 3832 3827
subst 3814 238 236 3818 3833
mp 3811 3812 3834
intro 3835
mp 3775 3810 3836
mp 3770 683 3837
intro 3838
gen 3839
mp 241 683 3840
intro 3841
dne 3842
mp 258 683 3843
intro 3844
gen 3845
mp 244 683 3846
intro 3847
dne 3848
intro 3849
gen 3850
gen 3851
mp 279 3766 3852
intro 3853
+ 5 17
= 237 3855
imp 3856 76
all 3857
imp 3858 76
= 676 17
imp 3860 76
all 3861
imp 3862 76
= 676 18
imp 3864 76
all 3865
imp 3866 76
imp 3867 680
imp 3863 3868
= 208 18
imp 3870 76
all 3871
imp 3872 76
imp 3873 838
imp 862 3874
all 3875
spec 270 17 683
spec 3876 1 3877
spec 3869 5 3878
mp 266 3879 683
= 25 42
spec 15 5 683
spec 3881 1 3882
subst 680 8 13 3883 683
mp 3859 3880 3884
intro 3885
intro 3886
gen 3887
gen 3888
gen 3889
mp 276 3854 3890
intro 3891
= 676 218
imp 3893 76
all 3894
= 208 104
imp 3896 76
all 3897
imp 3898 76
+ 3601 1
= 3900 119
imp 3901 76
all 3902
imp 3903 76
= 17 0
subst 1631 17 0 683 1639
spec 79 119 683
subst 875 0 17 3906 3907
intro 3908
= 105 0
imp 3910 76
all 3911
imp 3912 76
spec 253 17 683
+ 0 119
= 3652 3915
imp 3916 76
all 3917
imp 3918 76
+ 0 5
= 3656 3920
imp 3921 76
all 3922
imp 3923 76
= 120 0
imp 3925 76
all 3926
imp 3927 76
imp 3924 3928
+ 205 5
+ 3930 1
= 3931 18
imp 3932 76
all 3933
imp 3934 76
= 3700 17
imp 3936 76
all 3937
imp 3938 76
imp 3935 3939
all 3940
spec 158 17 683
spec 3941 0 3942
spec 3929 104 3943
= 3900 3915
imp 3945 76
all 3946
imp 3947 76
= 3652 3601
imp 3949 76
all 3950
imp 3951 76
+ 119 205
+ 3953 1
+ 205 119
= 3954 3955
imp 3956 76
all 3957
imp 3958 76
+ 3955 1
= 3960 5
imp 3961 76
all 3962
imp 3963 76
= 3954 5
imp 3965 76
all 3966
imp 3967 76
imp 3964 3968
imp 3959 3969
+ 0 104
+ 205 431
+ 3972 1
= 3973 17
imp 3974 76
all 3975
imp 3976 76
= 3973 5
imp 3978 76
all 3979
imp 3980 76
imp 100 3981
imp 3977 3982
all 3983
spec 117 3604 683
spec 3984 218 3985
spec 3970 3971 3986
= 3604 218
= 3642 1
imp 3989 3968
spec 102 3604 683
spec 3990 218 3991
= 1 3601
refl 218
law 3994
subst 3993 218 3604 3672 3995
mp 3988 3992 3996
mp 3952 3987 3997
= 120 3915
imp 3999 76
all 4000
imp 4001 76
= 3960 205
imp 4003 76
all 4004
imp 4005 76
= 3700 5
imp 4007 76
all 4008
imp 4009 76
imp 4010 3964
imp 4006 4011
+ 431 205
+ 4013 1
= 4014 17
imp 4015 76
all 4016
imp 4017 76
= 4014 5
imp 4019 76
all 4020
imp 4021 76
imp 100 4022
imp 4018 4023
all 4024
spec 117 218 683
spec 4025 104 4026
spec 4012 3971 4027
mp 3904 4028 683
= 104 3971
imp 1627 4010
spec 102 104 683
spec 4031 3971 4032
= 1 3915
spec 3 104 683
refl 3971
law 4036
subst 4034 3971 104 4035 4037
mp 4030 4033 4038
mp 4002 4029 4039
mp 3948 3998 4040
mp 3919 3944 4041
mp 3913 3914 4042
mp 3905 3909 4043
intro 4044
+ 206 1
= 4046 119
imp 4047 76
all 4048
imp 4049 76
= 3900 206
imp 4051 76
all 4052
imp 4053 76
= 3960 3569
imp 4055 76
all 4056
imp 4057 76
+ 3569 1
= 4059 5
imp 4060 76
all 4061
imp 4062 76
imp 4063 3964
imp 4058 4064
spec 4025 676 4026
spec 4065 104 4066
= 218 676
= 3601 1
imp 4069 3964
spec 102 218 683
spec 4070 676 4071
= 1 206
refl 676
law 4074
subst 4073 676 218 683 4075
mp 4068 4072 4076
mp 4054 4067 4077
* 205 17
+ 4079 1
= 4080 119
imp 4081 76
all 4082
imp 4083 76
= 4046 4079
imp 4085 76
all 4086
imp 4087 76
* 431 104
= 4059 4089
imp 4090 76
all 4091
imp 4092 76
+ 4089 1
= 4094 5
imp 4095 76
all 4096
imp 4097 76
imp 4098 4063
imp 4093 4099
+ 3586 1
= 4101 17
imp 4102 76
all 4103
imp 4104 76
= 4101 5
imp 4106 76
all 4107
imp 4108 76
imp 100 4109
imp 4105 4110
all 4111
spec 117 676 683
spec 4112 3813 4113
spec 4100 104 4114
= 3700 205
imp 4116 76
all 4117
imp 4118 76
+ 431 1
= 4120 431
imp 4121 76
all 4122
imp 4123 76
= 4059 659
imp 4125 76
all 4126
imp 4127 76
imp 100 4128
imp 4124 4129
= 2004 518
imp 4131 76
all 4132
imp 4133 76
* 518 17
+ 4135 1
= 4136 786
imp 4137 76
all 4138
imp 4139 76
imp 100 4140
imp 4134 4141
all 4142
= 2013 104
imp 4144 76
all 4145
imp 4146 76
* 570 17
+ 4148 1
= 4149 140
imp 4150 76
all 4151
imp 4152 76
imp 100 4153
imp 4147 4154
all 4155
all 4156
spec 149 119 683
spec 4157 119 4158
spec 4143 1 4159
spec 4130 5 4160
spec 84 119 683
mp 4119 4161 4162
mp 188 4163 3536
mp 4088 4115 4164
= 3813 104
= 4079 1
imp 4167 4098
spec 102 3813 683
spec 4168 104 4169
mp 4166 4170 683
mp 4084 4165 4171
mp 4050 4078 4172
mp 3904 4045 4173
mp 3899 683 4174
intro 4175
= 661 119
imp 4177 76
all 4178
imp 4179 76
spec 4178 1 683
+ 119 208
= 4182 3601
= 3670 2986
= 659 119
imp 4184 4185
+ 1 4135
= 4187 13
= 4135 5
imp 4188 4189
all 4190
spec 46 208 683
spec 4191 104 4192
spec 4186 119 4193
= 3551 1
+ 4079 208
+ 4089 659
= 4197 1
* 205 25
* 431 127
= 4200 1
= 4200 661
refl 4199
law 4203
subst 4202 25 5 683 4204
subst 4201 206 3601 683 4205
= 1 4200
* 431 105
+ 4089 661
= 4208 4209
* 518 8
+ 786 788
= 4211 4212
all 4213
spec 67 205 683
spec 4214 17 4215
spec 4210 1 4216
subst 4207 4199 4196 4217 4204
subst 4198 4199 3601 4206 4218
= 3551 3670
= 1 4089
refl 4079
law 4222
subst 4221 4079 119 683 4223
refl 4182
law 4225
subst 4220 119 4079 4224 4226
subst 4195 4196 3601 4219 4227
mp 4183 4194 4228
mp 3896 4181 4229
intro 4230
mp 4180 683 4231
intro 4232
gen 4233
mp 99 683 4234
intro 4235
dne 4236
mp 3899 683 4237
intro 4238
mp 184 4176 4239
intro 4240
dne 4241
mp 3899 683 4242
intro 4243
gen 4244
mp 3895 683 4245
intro 4246
dne 4247
mp 3863 683 4248
intro 4249
gen 4250
mp 257 683 4251
intro 4252
dne 4253
intro 4254
intro 4255
gen 4256
gen 4257
gen 4258
mp 271 3892 4259
intro 4260
spec 203 1 683
spec 202 0 4262
mp 252 4263 683
mp 89 4264 2666
intro 4265
gen 4266
mp 254 4261 4267
intro 4268
+ 104 3813
+ 0 676
= 4270 4271
imp 4272 76
all 4273
imp 4274 76
imp 4275 76
all 4276
imp 4277 76
* 104 0
+ 17 4279
= 4280 238
imp 4281 76
all 4282
imp 4283 76
spec 4276 0 683
* 17 0
+ 5 4286
+ 0 63
= 4287 4288
spec 4282 1 683
= 4280 1
= 140 1
* 1 17
+ 0 140
= 1 4294
= 4294 1
+ 0 4293
spec 3 4293 683
= 4294 2
= 237 617
spec 59 17 683
spec 4300 1 4301
refl 4288
law 4303
subst 4299 63 4293 4302 4304
subst 4296 4297 4293 4298 4305
subst 4295 4288 4293 4306 4304
subst 4292 4293 4288 4307 4302
= 1 140
refl 63
law 4310
subst 4309 63 5 683 4311
subst 1350 63 4288 4308 4312
+ 5 0
add0 5
law 4315
= 4280 25
mul0 17
law 4318
refl 4287
law 4320
subst 4317 4286 0 4319 4321
subst 4291 4314 5 4316 4322
subst 4291 5 4288 4313 4323
mp 4289 4290 4324
intro 4325
mp 4284 4285 4326
intro 4327
mp 4278 683 4328
intro 4329
gen 4330
mp 234 683 4331
intro 4332
dne 4333
intro 4334
gen 4335
gen 4336
mp 248 4269 4337
intro 4338
+ 3598 659
+ 3601 661
= 4340 4341
imp 4342 76
all 4343
imp 4344 76
imp 4345 76
all 4346
imp 4347 76
+ 431 119
+ 4349 786
+ 3955 788
= 4350 4351
imp 4352 76
all 4353
imp 4354 76
imp 4355 76
all 4356
imp 4357 76
= 3599 4341
imp 4359 76
all 4360
imp 4361 76
spec 4356 5 683
spec 4360 1 683
+ 207 17
+ 3570 104
= 4366 1
+ 209 17
+ 3581 104
= 4369 1
= 1 3602
subst 4371 219 3605 3677 3674
+ 3609 17
+ 432 119
+ 4374 104
= 4375 1
+ 1424 218
+ 432 3601
= 4378 3611
refl 4377
law 4380
subst 4379 218 3604 3672 4381
+ 4374 1
+ 432 120
= 4383 4384
* 17 518
+ 4386 5
+ 4387 1
+ 4386 8
= 4388 4389
all 4390
spec 23 1424 683
spec 4391 104 4392
spec 4385 17 4393
subst 4376 4377 3605 4382 4394
= 4369 2987
refl 4368
law 4397
subst 4396 209 3609 3635 4398
subst 4370 4373 3605 4395 4399
subst 4370 3605 219 4372 4400
= 4366 2987
refl 4365
law 4403
subst 4402 207 209 683 4404
subst 4367 4368 219 4401 4405
= 1 4366
+ 3687 17
+ 1629 205
+ 4409 104
= 4410 1
+ 1628 125
+ 1629 3598
= 4413 3689
refl 4412
law 4415
subst 4414 125 3680 3723 4416
+ 4409 1
+ 1629 3700
= 4418 4419
* 104 518
+ 4421 5
+ 4422 1
+ 4421 8
= 4423 4424
all 4425
spec 23 1628 683
spec 4426 119 4427
spec 4420 17 4428
subst 4411 4412 3681 4417 4429
subst 4402 207 3687 3736 4404
subst 4367 4408 3681 4430 4431
subst 4407 4365 3681 4432 4404
subst 3600 3681 4365 4433 3728
subst 3600 4365 219 4406 4434
mp 220 4364 4435
intro 4436
mp 4362 4363 4437
intro 4438
mp 4358 683 4439
intro 4440
gen 4441
mp 212 683 4442
intro 4443
dne 4444
mp 4348 683 4445
intro 4446
gen 4447
mp 215 683 4448
intro 4449
dne 4450
intro 4451
gen 4452
gen 4453
gen 4454
gen 4455
mp 231 4339 4456
intro 4457
= 161 17
imp 4459 76
all 4460
imp 4461 76
spec 173 5 683
= 455 17
imp 4464 76
all 4465
imp 4466 76
imp 100 2021
imp 4467 4468
spec 2034 1 2035
spec 4469 5 4470
imp 1350 76
imp 4472 2021
imp 113 4473
spec 199 5 683
spec 4474 1 4475
mp 100 4476 683
mp 192 4477 683
mp 196 4471 4478
mp 188 4479 683
mp 4462 4463 4480
intro 4481
dne 4482
intro 4483
intro 4484
gen 4485
gen 4486
mp 204 4458 4487
intro 4488
spec 182 1 683
mp 176 4490 683
= 293 104
imp 4492 76
all 4493
imp 4494 76
spec 4493 1 683
+ 292 5
= 4497 1
= 1 125
refl 127
law 4500
subst 4499 127 17 683 4501
subst 1631 17 127 4502 1639
= 4497 120
subst 3005 5 177 683 3131
+ 409 2987
+ 104 177
+ 119 6
= 1 4508
= 4508 1
+ 104 484
+ 409 5
+ 119 4512
= 4513 1
+ 409 105
+ 409 3655
= 4516 484
spec 3625 1 3626
refl 4515
law 4519
subst 4517 105 2987 4518 4520
+ 119 484
+ 409 120
= 4522 4523
+ 205 8
+ 5 3700
= 4525 4526
all 4527
spec 34 104 683
spec 4528 409 4529
spec 4524 1 4530
subst 4514 4515 4506 4521 4531
= 4508 120
= 6 1
spec 15 1 683
spec 14 409 4535
= 1 971
= 971 1
+ 1 0
s 4539
s 4314
= 4541 177
add0 1
law 4543
refl 4540
law 4545
subst 4542 4539 1 4544 4546
addS 1 0
law 4548
subst 4538 4540 177 4547 4549
subst 4537 733 177 4550 756
subst 4534 733 484 4536 4551
refl 4507
law 4553
subst 4533 177 484 4552 4554
subst 4510 4511 4506 4532 4555
subst 4509 4507 4506 4556 4554
+ 409 104
+ 4558 1
+ 409 119
+ 4560 5
= 4561 1
+ 4560 1
= 4563 4523
+ 4512 1
+ 409 8
= 4565 4566
all 4567
spec 23 409 683
spec 4568 104 4569
spec 4564 1 4570
subst 4562 4515 4506 4521 4571
= 4497 13
= 292 1
spec 3625 409 3626
= 1 949
= 949 1
+ 104 0
s 4578
+ 119 0
s 4580
= 4581 177
add0 104
law 4583
refl 4579
law 4585
subst 4582 4578 104 4584 4586
addS 104 0
law 4588
subst 4577 4579 314 4587 4589
refl 691
law 4591
subst 4576 691 314 4590 4592
subst 4574 691 4558 4575 4593
refl 455
law 4595
subst 4573 314 4558 4594 4596
subst 4498 4559 4506 4572 4597
subst 4498 4506 4507 4557 4598
subst 4504 177 5 4505 4599
subst 4498 127 17 4503 4600
mp 4464 4496 4601
intro 4602
mp 4495 683 4603
intro 4604
gen 4605
mp 180 4491 4606
intro 4607
dne 4608
mp 4467 683 4609
intro 4610
= 104 105
subst 1351 1 0 683 1371
= 1 4578
+ 17 0
add0 17
law 4616
refl 4615
law 4618
subst 4614 4615 17 4617 4619
subst 4612 0 1 4613 4620
subst 2697 25 5 683 4621
mp 37 683 4622
intro 4623
dne 4624
mp 4467 683 4625
intro 4626
mp 176 4611 4627
intro 4628
dne 4629
mp 4467 683 4630
intro 4631
gen 4632
mp 99 683 4633
intro 4634
dne 4635
intro 4636
intro 4637
gen 4638
gen 4639
mp 200 4489 4640
intro 4641
imp 196 76
= 8 160
imp 4644 76
all 4645
imp 4646 76
imp 4643 4647
all 4648
imp 190 4649
all 4650
imp 89 76
imp 4652 252
all 4653
ind 190
mp 89 683 2666
intro 4656
dne 4657
intro 4658
gen 4659
mp 4654 4655 4660
= 25 314
imp 4662 76
all 4663
imp 4664 76
= 8 292
imp 4666 76
all 4667
imp 4668 76
spec 167 1 683
spec 166 17 4670
= 120 5
imp 4672 76
all 4673
imp 4674 76
imp 4675 76
= 8 119
imp 4677 76
all 4678
imp 4679 76
imp 4676 4680
spec 4681 1 683
= 293 6
imp 4683 76
all 4684
imp 4685 76
imp 4675 4686
spec 167 17 683
spec 4687 1 4688
mp 113 4689 683
subst 2031 177 5 4505 4690
mp 4467 683 4691
intro 4692
mp 3532 4682 4693
mp 3009 4671 4694
subst 4669 177 5 4505 4695
mp 4665 683 4696
intro 4697
gen 4698
mp 180 4491 4699
intro 4700
dne 4701
mp 4647 683 4702
intro 4703
= 8 314
imp 4705 76
all 4706
imp 4707 76
spec 89 6 683
subst 4708 0 1 4613 4709
mp 4647 683 4710
intro 4711
mp 176 4704 4712
intro 4713
dne 4714
intro 4715
gen 4716
intro 4717
gen 4718
mp 4651 4661 4719
mp 191 4642 4720
intro 4721
= 177 0
imp 4723 76
= 6 177
imp 4725 76
all 4726
imp 4727 76
imp 4724 4728
imp 182 4729
all 4730
= 0 0
imp 4732 76
= 0 177
imp 4734 76
all 4735
imp 4736 76
imp 4733 4737
ind 182
refl 0
law 4740
mp 4732 683 4741
intro 4742
dne 4743
intro 4744
mp 4738 4739 4745
= 177 177
spec 4726 1 683
refl 177
law 4749
mp 4747 4748 4750
intro 4751
intro 4752
intro 4753
gen 4754
mp 4731 4746 4755
mp 183 4722 4756
intro 4757
nz 1
law 4759
+ 5 177
= 4761 4314
+ 1 6
= 4763 4539
= 6 0
imp 4764 4765
+ 1 160
= 4767 13
= 160 5
imp 4768 4769
all 4770
spec 46 177 683
spec 4771 0 4772
spec 4766 5 4773
+ 17 6
= 4775 1
+ 160 5
= 4777 1
= 1 4615
refl 4314
law 4780
subst 4779 4314 5 4316 4781
subst 4778 5 4314 4782 683
+ 409 13
= 1 4777
+ 409 17
+ 4786 5
= 4787 1
+ 409 18
= 4789 484
refl 4566
law 4791
subst 4790 8 13 3883 4792
+ 4786 1
+ 409 25
= 4794 4795
spec 4568 5 4569
spec 4796 1 4797
subst 4788 4566 4784 4793 4798
= 4777 13
spec 3881 409 3882
= 1 720
= 720 1
s 4615
= 4804 177
refl 4541
law 4806
subst 4805 4314 5 4316 4807
addS 5 0
law 4809
subst 4803 4541 6 4808 4810
refl 971
law 4812
subst 4802 971 6 4811 4813
subst 2542 971 4512 4801 4814
refl 7
law 4816
subst 4800 6 4512 4815 4817
subst 4778 4565 4784 4799 4818
subst 4785 7 4784 4819 4817
+ 5 484
+ 17 4512
= 4822 1
+ 17 484
= 4824 4795
+ 104 8
+ 5 105
= 4826 4827
all 4828
spec 34 5 683
spec 4829 409 4830
spec 4825 1 4831
subst 4823 4566 4784 4793 4832
= 4775 25
refl 4761
law 4835
subst 4834 177 484 4552 4836
subst 4776 4821 4784 4833 4837
subst 4776 4784 7 4820 4838
subst 4776 7 4314 4783 4839
mp 4762 4774 4840
mp 4723 4760 4841
mp 76 683 4842
intro 4843
gen 4844
mp 171 683 4845
intro 4846
dne 4847
intro 4848
gen 4849
mp 174 4758 4850
intro 4851
= 455 160
imp 4853 76
all 4854
imp 4855 76
spec 4854 1 683
+ 314 5
= 4858 177
= 1 127
refl 25
law 4861
subst 4860 25 5 683 4862
subst 3005 5 25 4863 3131
= 4858 1
+ 409 42
s 25
s 127
= 1 4868
= 4868 1
+ 42 409
+ 5 104
+ 4872 409
= 4873 1
+ 1 4786
= 4821 4566
spec 34 1 683
spec 33 409 4877
spec 4876 17 4878
+ 1 720
+ 5 691
= 4881 8
= 105 2987
spec 15 17 683
spec 4883 409 4884
refl 4880
law 4886
subst 4882 720 4786 4885 4887
+ 4872 1
= 4889 4827
spec 23 1 683
spec 22 17 4891
spec 4890 409 4892
subst 4874 4880 4875 4888 4893
subst 4874 4875 4866 4879 4894
s 42
= 1 4873
+ 42 0
s 4898
+ 4872 0
s 4900
= 4901 177
add0 42
law 4903
refl 4899
law 4905
subst 4902 4898 42 4904 4906
addS 42 0
law 4908
subst 4874 4899 4896 4907 4909
refl 4871
law 4911
subst 4897 4871 4896 4910 4912
= 4868 177
spec 4883 1 4884
refl 4867
law 4916
subst 4914 25 42 4915 4917
subst 4870 4896 4871 4913 4918
subst 4870 4871 4866 4895 4919
subst 4869 4867 4866 4920 4917
+ 4558 5
= 4922 1
+ 409 127
= 4924 484
refl 4795
law 4926
subst 4925 25 42 4915 4927
= 4559 4515
spec 4568 17 4569
spec 4929 1 4930
subst 4923 4795 4866 4928 4931
= 4858 13
= 314 1
= 1 691
= 691 1
= 4579 177
refl 4804
law 4938
subst 4937 4615 17 4617 4939
addS 17 0
law 4941
subst 4936 4804 160 4940 4942
refl 720
law 4944
subst 4935 720 160 4943 4945
subst 4934 720 4786 4885 4946
refl 161
law 4948
subst 4933 160 4786 4947 4949
subst 4865 4794 4866 4932 4950
subst 4865 4866 4867 4921 4951
subst 4859 25 5 4864 4952
mp 162 4857 4953
intro 4954
mp 4856 683 4955
intro 4956
gen 4957
mp 99 683 4958
intro 4959
dne 4960
intro 4961
gen 4962
gen 4963
mp 168 4852 4964
intro 4965
spec 122 1 683
+ 105 5
= 4968 18
= 3656 105
= 3655 104
imp 4970 4971
+ 902 1
= 4973 8
= 902 5
imp 4974 4975
all 4976
spec 40 105 683
spec 4977 17 4978
spec 4972 5 4979
+ 3655 17
= 4981 1
+ 1 4872
+ 125 5
= 1 4984
= 4984 1
+ 3680 5
= 4987 1
+ 5 2987
spec 4829 1 4830
spec 32 104 4990
+ 17 3655
= 4992 25
refl 4827
law 4994
subst 4993 105 2987 4518 4995
+ 3680 1
+ 17 120
= 4997 4998
= 151 4826
all 5000
spec 23 5 683
spec 5001 104 5002
spec 4999 1 5003
subst 4988 4827 4989 4996 5004
subst 4988 4989 4983 4991 5005
= 4984 13
spec 3625 5 3626
refl 151
law 5009
subst 5007 127 4872 5008 5010
subst 4986 4889 4983 5006 5011
subst 4985 151 4983 5012 5010
+ 2987 5
+ 5 119
+ 5015 17
= 5016 1
+ 1 127
+ 5 125
= 5019 8
refl 5018
law 5021
subst 5020 127 4872 5008 5022
+ 5015 1
= 5024 3616
spec 22 104 4891
spec 5025 5 5026
subst 5017 5018 4983 5023 5027
= 4981 42
refl 4968
law 5030
subst 5029 105 2987 4518 5031
subst 4982 5014 4983 5028 5032
subst 4982 4983 151 5013 5033
subst 4982 151 18 683 5034
mp 4969 4980 5035
mp 106 4967 5036
intro 5037
mp 124 683 5038
intro 5039
gen 5040
mp 154 683 5041
intro 5042
dne 5043
intro 5044
gen 5045
gen 5046
gen 5047
mp 159 4966 5048
intro 5049
* 205 104
+ 5051 1
= 5052 138
imp 5053 76
all 5054
imp 5055 76
* 431 119
+ 5057 1
= 5058 5051
imp 5059 76
all 5060
imp 5061 76
* 5 104
+ 5063 676
+ 5051 5064
= 5065 138
spec 5060 5064 683
* 17 119
+ 5068 57
+ 5057 5069
= 5070 617
+ 431 17
= 1 5072
refl 3930
law 5074
subst 5073 3930 119 683 5075
subst 2961 119 3930 5076 2963
* 5072 5
+ 5068 5078
+ 5057 5079
* 5072 1
= 5080 5081
= 1 3655
refl 105
law 5084
subst 5083 105 17 683 5085
subst 1631 17 105 5086 1639
= 5080 1
* 104 205
+ 5063 5089
+ 1424 5090
+ 57 5091
* 3930 105
* 5072 3655
= 1 5094
= 5094 1
+ 5 205
* 5097 2987
+ 17 431
* 5099 5015
= 5100 1
+ 57 5063
+ 1424 5089
+ 5102 5103
* 5 17
+ 5105 5068
* 119 431
+ 432 5107
+ 5106 5108
= 5109 1
+ 5063 5103
+ 57 5111
+ 5068 5108
+ 5105 5113
+ 5105 1
= 5114 5115
+ 5068 3611
+ 5068 1
+ 432 5118
= 5117 5119
+ 5089 8
+ 5089 1
+ 5 5122
= 5121 5123
all 5124
spec 34 5063 683
spec 5125 1424 5126
spec 5120 5089 5127
refl 5112
law 5129
subst 5116 5111 5091 5128 5130
+ 5106 1
+ 5105 5118
= 5132 5133
* 17 104
+ 5135 5
+ 5136 1
+ 5135 8
= 5137 5138
all 5139
spec 23 57 683
spec 5140 5063 5141
spec 5134 5103 5142
subst 5110 5112 5092 5131 5143
* 5 2987
* 205 2987
+ 5145 5146
* 17 5015
* 431 5015
+ 5148 5149
= 5150 1
+ 5102 5146
+ 5106 5149
= 5153 5132
= 5149 1
+ 208 5051
+ 659 5057
= 5157 1
+ 1424 5051
+ 432 5057
= 5160 3611
spec 3629 104 3630
refl 5159
law 5163
subst 5161 5051 5089 5162 5164
+ 1 5057
= 5157 5166
refl 5156
law 5168
subst 5167 208 1424 3631 5169
subst 5158 5159 5103 5165 5170
* 431 8
+ 659 661
= 5172 5173
spec 4214 1 4215
spec 5174 104 5175
subst 5155 5156 5103 5171 5176
refl 5152
law 5178
subst 5154 5146 5103 5177 5179
+ 1 5149
= 5150 5181
= 5148 1
+ 52 5063
+ 62 5068
+ 1 5068
= 5185 5186
= 63 4293
spec 59 5 683
spec 5188 1 5189
refl 5184
law 5191
subst 5187 52 57 5190 5192
* 104 8
+ 140 237
= 5194 5195
all 5196
spec 67 5 683
spec 5197 1 5198
spec 65 104 5199
subst 5183 5184 5102 5193 5200
refl 5147
law 5202
subst 5182 5145 5102 5201 5203
subst 5151 5152 5104 5180 5204
* 5099 1
+ 63 661
= 5206 5207
* 127 1
+ 237 52
= 5209 5210
all 5211
spec 73 5 683
spec 5212 205 5213
spec 5208 2987 5214
subst 5101 5147 5104 5205 5215
subst 5101 5104 5092 5144 5216
* 5097 105
* 5099 3655
= 5219 5206
refl 5218
law 5221
subst 5220 105 2987 4518 5222
* 1 3655
= 5094 5224
+ 1 431
= 4120 5226
spec 15 205 683
spec 5227 5 5228
refl 5093
law 5230
subst 5225 3930 5097 5229 5231
subst 5096 5218 5098 5223 5232
subst 5096 5098 5092 5217 5233
subst 5095 5093 5092 5234 5231
+ 1424 5063
+ 57 5236
+ 5089 5237
+ 432 5068
+ 5105 5239
+ 5107 5240
= 5241 1
+ 5089 5236
+ 57 5243
+ 5107 5239
+ 5105 5245
= 5246 5115
= 5245 1
+ 5089 5063
+ 1424 5249
+ 5107 5068
+ 432 5251
= 5252 3611
+ 5107 1
+ 1 5107
= 5254 5255
spec 15 5089 683
spec 5256 5063 5257
refl 5250
law 5259
subst 5253 5249 5090 5258 5260
+ 5107 3611
+ 432 5254
= 5262 5263
* 205 518
+ 5265 8
+ 5265 1
+ 5 5267
= 5266 5268
all 5269
spec 34 5089 683
spec 5270 1424 5271
spec 5264 5063 5272
subst 5248 5250 5091 5261 5273
refl 5244
law 5275
subst 5247 5243 5091 5274 5276
+ 5107 5115
+ 5105 5254
= 5278 5279
spec 5270 57 5271
spec 5280 5236 5281
subst 5242 5244 5092 5277 5282
* 3930 1
+ 5063 5284
+ 5089 5285
+ 5107 5079
= 5287 5254
= 5079 1
+ 57 1424
+ 5063 5290
+ 5105 432
+ 5068 5292
= 5293 1
+ 5063 1424
+ 57 5295
+ 5068 432
+ 5105 5297
= 5298 5115
= 5118 5186
spec 15 5063 683
spec 5300 1424 5301
refl 5296
law 5303
subst 5299 5295 5236 5302 5304
+ 5068 5115
= 5306 5133
spec 5125 57 5126
spec 5307 1424 5308
subst 5294 5296 5237 5305 5309
= 5079 5118
= 5078 1
* 5097 1
* 5099 5
= 5314 1
+ 52 208
+ 62 659
= 5317 1
+ 57 208
+ 5105 659
= 5320 5115
refl 5319
law 5322
subst 5321 208 1424 3631 5323
= 5317 3670
refl 5316
law 5326
subst 5325 52 57 5190 5327
subst 5318 5319 5290 5324 5328
spec 5208 1 5214
subst 5315 5316 5290 5329 5330
= 5078 57
refl 5284
law 5333
subst 5332 3930 5097 5229 5334
subst 5312 5313 5290 5331 5335
refl 5285
law 5337
subst 5311 5284 5290 5336 5338
subst 5289 5291 5237 5310 5339
refl 5286
law 5341
subst 5288 5285 5237 5340 5342
+ 1 5079
= 5080 5344
+ 5051 5285
refl 5346
law 5347
subst 5345 5051 5089 5162 5348
subst 5088 5286 5238 5343 5349
subst 5088 5238 5092 5283 5350
subst 5088 5092 5093 5235 5351
subst 5082 105 17 5087 5352
subst 5071 3930 119 5077 5353
mp 5066 5067 5354
intro 5355
mp 5062 683 5356
intro 5357
gen 5358
mp 108 683 5359
intro 5360
dne 5361
mp 5056 683 5362
intro 5363
gen 5364
mp 123 683 5365
intro 5366
dne 5367
intro 5368
intro 5369
gen 5370
gen 5371
gen 5372
gen 5373
mp 150 5050 5374
intro 5375
+ 3598 1
= 5377 125
imp 5378 76
all 5379
imp 5380 76
+ 4349 1
= 5382 3598
imp 5383 76
all 5384
imp 5385 76
+ 3598 8
= 5387 125
spec 5384 8 683
+ 4349 18
= 5390 2987
+ 5072 1
= 5390 5392
= 5390 1
+ 5 3684
+ 1 5395
+ 3930 105
+ 5072 3655
= 1 5398
= 5398 1
+ 5097 2987
+ 5099 5015
= 5402 1
+ 1 3684
+ 5 5404
spec 32 3684 4990
+ 205 2987
+ 5 5407
+ 431 5015
+ 17 5409
= 5410 25
= 5409 1
+ 1 3598
+ 5 4349
= 5414 8
spec 5227 104 5228
refl 5413
law 5417
subst 5415 3598 3684 5416 5418
+ 431 8
+ 5 4120
= 5420 5421
+ 518 8
+ 5 2004
= 5423 5424
all 5425
spec 34 205 683
spec 5426 1 5427
spec 5422 104 5428
subst 5412 5413 5404 5419 5429
refl 5408
law 5431
subst 5411 5407 5404 5430 5432
+ 5099 1
+ 17 4120
= 5434 5435
spec 5001 205 5002
spec 5436 2987 5437
subst 5403 5408 5405 5433 5438
subst 5403 5405 5396 5406 5439
+ 5097 105
+ 5099 3655
= 5442 5434
refl 5441
law 5444
subst 5443 105 2987 4518 5445
+ 1 3655
= 5398 5447
refl 5397
law 5449
subst 5448 3930 5097 5229 5450
subst 5400 5441 5401 5446 5451
subst 5400 5401 5396 5440 5452
subst 5399 5397 5396 5453 5450
+ 3684 13
+ 119 431
+ 5456 3855
= 5457 1
+ 1 5097
+ 104 5459
+ 5 5099
+ 119 5461
= 5462 1
+ 104 5097
+ 1 5464
+ 119 5099
+ 5 5466
= 5467 8
+ 119 25
= 5469 4998
spec 4528 5 4529
spec 5470 205 5471
refl 5465
law 5473
subst 5468 5464 5395 5472 5474
spec 4528 1 4529
spec 3617 5097 5476
subst 5463 5465 5396 5475 5477
+ 205 13
+ 104 5479
+ 431 3855
+ 119 5481
= 5482 120
= 5481 1
+ 1 3930
+ 5 5072
= 5486 8
refl 5485
law 5488
subst 5487 3930 5097 5229 5489
spec 5422 5 5428
subst 5484 5485 5459 5490 5491
refl 5480
law 5493
subst 5483 5479 5459 5492 5494
+ 5456 1
+ 119 4120
= 5496 5497
= 3931 4525
all 5499
spec 23 104 683
spec 5500 205 5501
spec 5498 13 5502
subst 5458 5480 5460 5495 5503
subst 5458 5460 5396 5478 5504
+ 3684 8
+ 5456 18
= 5507 5496
refl 5506
law 5509
subst 5508 8 13 3883 5510
+ 1 18
= 5390 5512
refl 5387
law 5514
subst 5513 3598 3684 5416 5515
subst 5394 5506 5455 5511 5516
subst 5394 5455 5396 5505 5517
subst 5394 5396 5397 5454 5518
subst 5393 105 17 5087 5519
subst 5391 3930 119 5077 5520
mp 5388 5389 5521
intro 5522
mp 5386 683 5523
intro 5524
gen 5525
mp 108 683 5526
intro 5527
dne 5528
mp 5381 683 5529
intro 5530
gen 5531
mp 123 683 5532
intro 5533
dne 5534
intro 5535
intro 5536
gen 5537
gen 5538
gen 5539
gen 5540
mp 137 5376 5541
intro 5542
= 120 17
imp 5544 76
all 5545
imp 5546 76
= 3700 104
imp 5548 76
all 5549
imp 5550 76
= 3615 17
spec 5549 8 683
+ 205 18
= 5554 1
= 5554 13
= 1 119
= 1 902
refl 3655
law 5559
subst 5558 3655 104 683 5560
refl 104
law 5562
subst 5557 104 3655 5561 5563
+ 1 5015
+ 902 5
= 1 5566
= 5566 1
+ 17 205
+ 5569 5
= 5570 1
+ 5 2986
spec 32 119 4990
+ 17 3930
= 5574 25
spec 3701 1 3702
refl 3616
law 5577
subst 5575 120 2986 5576 5578
+ 5569 1
+ 17 3700
= 5580 5581
spec 5001 119 5002
spec 5582 1 5583
subst 5571 3616 5572 5579 5584
subst 5571 5572 5565 5573 5585
= 5566 13
spec 3701 5 3702
refl 3656
law 5589
subst 5587 3655 5015 5588 5590
subst 5568 5024 5565 5586 5591
subst 5567 3656 5565 5592 5590
+ 119 13
+ 205 3855
= 5595 1
+ 5 902
= 5597 8
refl 5447
law 5599
subst 5598 3655 5015 5588 5600
all 5422
spec 34 119 683
spec 5602 1 5603
spec 4527 5 5604
subst 5596 5447 5565 5601 5605
= 5554 3700
refl 3615
law 5608
subst 5607 8 13 3883 5609
subst 5555 5594 5565 5606 5610
subst 5555 5565 3656 5593 5611
subst 5556 3655 104 5564 5612
subst 5555 105 17 5087 5613
mp 5552 5553 5614
intro 5615
mp 5551 683 5616
intro 5617
gen 5618
mp 108 683 5619
intro 5620
dne 5621
mp 5547 683 5622
intro 5623
gen 5624
mp 108 683 5625
intro 5626
dne 5627
intro 5628
intro 5629
gen 5630
gen 5631
gen 5632
mp 118 5543 5633
intro 5634
= 4314 1
spec 98 0 683
= 4615 1
subst 5638 5 1 683 4316
mp 5636 5637 5639
intro 5640
intro 5641
gen 5642
gen 5643
mp 103 5635 5644
intro 5645
= 733 177
spec 92 409 683
= 1 6
subst 5649 177 484 4552 4750
subst 4538 484 177 5650 4536
mp 5647 5648 5651
intro 5652
gen 5653
mp 95 5646 5654
intro 5655
spec 87 1 683
spec 3 1 683
mp 3 5657 5658
intro 5659
gen 5660
mp 90 5656 5661
intro 5662
= 4539 1
spec 82 0 683
mp 5664 5665 4544
intro 5666
gen 5667
mp 85 5663 5668
intro 5669
* 1 0
= 5671 0
spec 77 0 683
mul0 1
law 5674
mp 5672 5673 5675
intro 5676
gen 5677
mp 80 5670 5678
intro 5679
* 218 5
= 5681 1
* 1 18
* 5 218
= 5684 1
+ 4293 57
+ 5063 5105
= 5687 1
+ 63 57
+ 140 5105
+ 140 1
= 5690 5691
spec 59 1 683
spec 58 5 5693
refl 5689
law 5695
subst 5692 57 52 5694 5696
+ 1 5105
= 5687 5698
spec 58 17 5693
refl 5686
law 5701
subst 5699 4293 63 5700 5702
subst 5688 5689 70 5697 5703
* 5 105
+ 5063 52
= 5705 5706
spec 67 1 683
spec 66 17 5708
spec 5707 5 5709
subst 5685 5686 70 5704 5710
* 218 1
* 1 218
= 5712 5713
spec 59 18 683
spec 5714 1 5715
subst 5682 5683 70 5711 5716
gen 5717
gen 5718
gen 5719
mp 74 5680 5720
intro 5721
* 17 4761
* 17 177
+ 62 5724
= 5723 5725
imp 65 5726
all 5727
* 5 4539
* 5 0
+ 52 5730
= 5729 5731
ind 65
* 17 4314
= 5734 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 5738 5739
= 1 4286
mul0 5
law 5742
refl 5730
law 5744
subst 5741 5730 0 5743 5745
refl 5737
law 5747
subst 5740 0 5730 5746 5748
= 1 5738
add0 52
law 5751
subst 5750 5737 52 5752 5748
subst 5736 5737 5731 5749 5753
= 5734 63
refl 5729
law 5756
subst 5755 4539 1 4544 5757
subst 5735 52 5731 5754 5758
mp 5732 5733 5759
* 104 4775
= 5761 1
* 17 9
s 18
* 104 5764
= 5765 1
+ 61 17
* 104 18
+ 5768 104
= 5769 1
+ 64 17
* 104 17
+ 5772 140
+ 5773 104
= 5774 1
+ 63 17
+ 62 5776
+ 140 104
+ 5772 5778
+ 5772 1
= 5779 5780
* 104 6
= 1 5782
mulS 17 1
law 5784
refl 5724
law 5786
subst 5783 5724 5776 5785 5787
refl 5777
law 5789
subst 5781 5776 5724 5788 5790
+ 5773 1
+ 5772 5691
= 5792 5793
* 119 104
+ 5795 5
+ 5796 1
+ 5795 8
= 5797 5798
all 5799
spec 23 62 683
spec 5800 63 5801
spec 5794 17 5802
subst 5775 5777 5725 5791 5803
= 5769 2987
refl 5767
law 5806
subst 5805 61 64 683 5807
subst 5770 5771 5725 5804 5808
mulS 17 8
law 5810
subst 5766 5767 5725 5809 5811
= 5761 237
addS 5 1
law 5814
refl 5723
law 5816
subst 5813 4761 9 5815 5817
subst 5762 5763 5725 5812 5818
intro 5819
gen 5820
mp 5728 5760 5821
gen 5822
gen 5823
mp 68 5722 5824
intro 5825
* 5 177
= 5827 2306
imp 58 5828
all 5829
= 5671 48
ind 58
= 5730 1
* 0 5
= 1 5834
spec 49 1 683
refl 48
law 5837
subst 5835 48 0 5836 5838
subst 5833 0 48 5839 5675
mp 5831 5832 5840
* 17 6
= 5842 1
+ 52 5
+ 62 17
= 5845 1
+ 57 5
* 6 17
= 1 5848
spec 55 1 683
spec 54 5 5850
refl 2306
law 5852
subst 5849 2306 5847 5851 5853
= 5845 42
refl 5844
law 5856
subst 5855 52 57 683 5857
subst 5846 5847 2306 5854 5858
mulS 5 1
law 5860
subst 5843 5844 2306 5859 5861
intro 5862
gen 5863
mp 5830 5841 5864
gen 5865
mp 60 5826 5866
intro 5867
* 6 177
+ 5827 177
= 5869 5870
imp 54 5871
all 5872
+ 5671 0
= 2466 5874
ind 54
= 2470 1
= 0 1
+ 5730 0
= 1 5879
add0 5671
law 5881
refl 5874
law 5883
subst 5880 5874 5671 5882 5884
= 1 5730
refl 5671
law 5887
subst 5886 5671 0 5675 5888
subst 5878 5671 5874 5885 5889
subst 5877 0 5874 5890 2474
mp 5875 5876 5891
* 160 6
= 5893 1
* 160 5
+ 5895 160
= 5896 1
+ 53 6
+ 62 5
+ 5899 160
= 5900 1
+ 53 5
s 5902
+ 5899 17
s 5904
= 5905 1
+ 5844 1
s 5907
+ 5845 5
s 5909
= 5910 1
+ 5844 177
+ 5845 6
= 5913 4763
= 1 5842
refl 5827
law 5916
subst 5915 5827 5844 5861 5917
refl 5912
law 5919
subst 5914 5844 5827 5918 5920
= 1 5913
addS 5844 1
law 5923
subst 5922 5912 5908 5924 5920
subst 5911 5912 5870 5921 5925
= 5905 177
+ 5899 1
+ 5739 5
= 5928 5929
+ 5772 5
+ 5931 1
+ 5780 5
= 5932 5933
all 5934
spec 29 52 683
spec 5935 1 5936
spec 5930 5 5937
refl 5903
law 5939
subst 5927 5902 5907 5938 5940
subst 5906 5908 5870 5926 5941
addS 53 5
law 5943
subst 5901 5903 5870 5942 5944
= 5896 4767
subst 5946 51 53 683 2617
subst 5897 5898 5870 5945 5947
mulS 6 1
law 5949
subst 5894 2615 5870 5948 5950
intro 5951
gen 5952
mp 5873 5892 5953
gen 5954
mp 56 5868 5955
intro 5956
* 0 177
= 5958 0
imp 49 5959
all 5960
* 0 0
= 5962 0
ind 49
mul0 0
law 5965
mp 5963 5964 5966
* 0 6
= 5968 1
+ 48 0
+ 5834 0
= 5971 1
add0 48
law 5973
subst 5972 48 0 683 5974
mulS 0 1
law 5976
subst 5969 5970 0 5975 5977
intro 5978
gen 5979
mp 5961 5967 5980
mp 50 5957 5981
intro 5982
= 105 25
imp 5984 1626
= 120 8
= 119 5
imp 5986 5987
all 5988
spec 40 17 683
spec 5989 5 5990
spec 5985 1 5991
= 127 1
= 4872 1
spec 14 5 4535
subst 5994 13 8 5995 683
subst 5993 42 8 5996 4915
mp 36 5992 5997
intro 5998
gen 5999
gen 6000
gen 6001
mp 47 5983 6002
intro 6003
+ 17 177
= 6005 4761
imp 6006 37
imp 38 6007
all 6008
= 4314 4539
imp 6010 96
ind 38
subst 5638 4539 1 4544 683
subst 1350 4314 1 6013 4782
intro 6014
mp 6011 6012 6015
= 4867 9
inj 25 8
law 6018
+ 104 6
= 6020 1
subst 6021 4761 9 5815 683
= 1 6020
addS 17 1
law 6024
refl 6005
law 6026
subst 6023 6005 4867 6025 6027
subst 4870 6005 9 6022 6028
mp 6017 6019 6029
mp 36 683 6030
intro 6031
intro 6032
gen 6033
mp 6009 6016 6034
gen 6035
gen 6036
mp 41 6004 6037
intro 6038
+ 104 18
= 6040 1
+ 218 5
= 6042 1
+ 3855 1
+ 3604 1
+ 17 105
= 6045 6046
spec 5001 17 5002
spec 6047 1 6048
= 6042 13
spec 4883 5 4884
refl 19
law 6052
subst 6050 18 3855 6051 6053
subst 6043 6044 31 6049 6054
= 1 6042
+ 218 1
+ 104 25
= 6057 6058
spec 3658 5 3659
spec 6059 1 6060
subst 6056 19 20 6061 6053
subst 6041 19 31 6055 6062
gen 6063
gen 6064
gen 6065
mp 35 6039 6066
intro 6067
+ 17 13
+ 127 17
= 1 6070
spec 3658 1 3659
spec 5000 5 6072
refl 26
law 6074
subst 6071 26 6069 6073 6075
= 6040 105
refl 20
law 6078
subst 6077 8 13 3883 6079
subst 6041 6069 26 6076 6080
subst 6043 20 26 6081 6061
gen 6082
gen 6083
gen 6084
mp 30 6068 6085
intro 6086
+ 18 177
+ 17 4761
= 6088 6089
imp 21 6090
all 6091
+ 8 0
+ 5 4539
= 6093 6094
ind 21
+ 18 0
= 6097 1
= 18 25
= 1 4314
refl 4539
law 6101
subst 6100 4539 1 4544 6102
refl 8
law 6104
subst 6099 1 4539 6103 6105
add0 8
law 6107
subst 6098 8 6094 6106 6108
mp 6095 6096 6109
+ 218 6
= 6111 1
s 19
s 6042
= 6114 1
s 20
s 6040
= 6117 1
+ 17 9
+ 104 5764
= 6120 105
= 1 4775
subst 6122 4761 9 5815 4836
refl 6119
law 6124
subst 6121 9 4761 6123 6125
= 1 6120
addS 17 8
law 6128
subst 6127 6119 6116 6129 6125
subst 6118 6119 6089 6126 6130
= 6114 177
refl 6113
law 6133
subst 6132 19 20 683 6134
subst 6115 6116 6089 6131 6135
addS 18 1
law 6137
subst 6112 6113 6089 6136 6138
intro 6139
gen 6140
mp 6092 6110 6141
gen 6142
gen 6143
mp 24 6087 6144
intro 6145
+ 177 5
= 4761 6147
imp 14 6148
all 6149
= 4539 2
ind 14
= 1 3920
refl 2
law 6154
subst 6153 2 1 5658 6155
subst 5636 1 2 6156 4544
mp 6151 6152 6157
= 5764 1
s 13
+ 6 17
= 1 6161
spec 11 1 683
spec 10 5 6163
refl 6147
law 6165
subst 6162 6147 6160 6164 6166
= 5764 177
refl 9
law 6169
subst 6168 8 13 683 6170
subst 6159 6160 6147 6167 6171
subst 4776 9 6147 6172 5815
intro 6173
gen 6174
mp 6150 6158 6175
gen 6176
mp 16 6146 6177
intro 6178
+ 6 177
s 4761
= 6180 6181
imp 10 6182
all 6183
+ 177 0
= 6185 4540
ind 10
+ 6 0
= 6188 1
subst 4725 1 4539 6103 4750
add0 177
law 6191
subst 6189 177 4540 6190 6192
mp 6186 6187 6193
+ 160 6
= 6195 1
s 7
s 4777
= 6198 1
s 9
s 5764
= 6201 177
refl 6200
law 6203
subst 6202 9 4761 6123 6204
= 6198 177
refl 6197
law 6207
subst 6206 7 9 683 6208
subst 6199 6200 6181 6205 6209
addS 6 1
law 6211
subst 6196 6197 6181 6210 6212
intro 6213
gen 6214
mp 6184 6194 6215
gen 6216
mp 12 6179 6217
intro 6218
+ 0 177
= 6220 177
imp 3 6221
all 6222
+ 0 0
= 6224 0
ind 3
add0 0
law 6227
mp 6225 6226 6228
+ 0 6
= 6230 1
s 2
s 3920
= 6233 177
refl 6232
law 6235
subst 6234 2 1 683 6236
addS 0 1
law 6238
subst 6231 6232 177 6237 6239
intro 6240
gen 6241
mp 6223 6229 6242
mp 4 6219 6243"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n3 + (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + (n3 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n3 + (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + (n3 + (Nat.succ 0)))))))))) → (((∃ n4 : Nat, ((n0 * n4) = n3)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n4 : Nat, ((n0 * n4) = n3))))))))) :=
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
