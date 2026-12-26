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
  peanis_table% "v n6
v n1
v n0
+ 1 2
* 3 3
+ 4 1
= 0 5
v n2
s 7
+ 8 2
v n13
s 10
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 1
+ 17 2
v n3
* 8 19
s 20
= 18 21
imp 22 13
all 23
imp 24 13
v n4
* 2 21
+ 27 1
= 26 28
imp 29 13
all 30
imp 31 13
imp 32 13
imp 25 33
imp 34 13
z
s 36
s 37
+ 38 2
* 37 1
s 40
= 39 41
imp 42 13
all 43
imp 44 13
* 2 41
+ 46 37
= 7 47
imp 48 13
all 49
imp 50 13
imp 51 13
imp 45 52
imp 53 13
v n8
= 9 55
imp 56 13
all 57
imp 58 13
v n20
* 1 60
s 61
+ 62 2
s 8
* 64 19
s 65
= 63 66
imp 67 13
all 68
imp 69 13
* 2 66
+ 71 61
= 26 72
imp 73 13
all 74
imp 75 13
imp 76 13
imp 70 77
imp 78 13
imp 35 79
imp 59 80
all 81
all 82
s 26
+ 84 2
s 0
* 86 1
s 87
= 85 88
imp 89 13
all 90
imp 91 13
* 2 88
+ 93 26
= 7 94
imp 95 13
all 96
imp 97 13
imp 98 13
imp 92 99
imp 100 13
imp 101 13
imp 83 102
imp 103 13
imp 104 13
imp 54 105
imp 106 13
imp 107 13
all 108
imp 109 13
imp 110 13
all 111
imp 112 13
+ 37 2
= 114 7
imp 115 13
all 116
imp 117 13
= 114 1
imp 118 119
+ 7 2
= 121 37
imp 122 13
all 123
imp 124 13
= 2 36
imp 125 126
imp 127 13
imp 120 128
imp 129 13
+ 37 36
* 131 131
+ 132 37
+ 36 133
* 134 134
+ 135 36
+ 19 136
* 137 137
+ 138 19
+ 37 139
* 140 140
+ 141 37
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
imp 35 158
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
v n5
s 172
+ 173 2
* 37 0
s 175
= 174 176
imp 177 13
all 178
imp 179 13
v n7
* 2 176
+ 182 172
= 181 183
imp 184 13
all 185
imp 186 13
imp 187 13
imp 180 188
imp 189 13
s 19
+ 191 2
v n11
= 192 193
imp 194 13
all 195
imp 196 13
v n9
* 191 198
s 199
= 9 200
imp 201 13
all 202
imp 203 13
v n10
* 2 200
+ 206 7
= 205 207
imp 208 13
all 209
imp 210 13
imp 211 13
imp 204 212
imp 213 13
s 191
* 215 198
s 216
= 18 217
imp 218 13
all 219
imp 220 13
* 2 217
+ 222 1
= 205 223
imp 224 13
all 225
imp 226 13
imp 227 13
imp 221 228
imp 229 13
+ 19 7
* 231 231
+ 232 19
= 172 233
= 26 5
v n18
s 236
= 9 237
imp 238 13
all 239
imp 240 13
s 198
= 39 242
imp 243 13
all 244
imp 245 13
* 1 2
s 205
= 247 248
imp 249 13
all 250
imp 251 13
= 2 37
imp 253 13
= 2 242
imp 254 255
imp 252 256
all 257
imp 258 13
imp 246 259
imp 260 13
* 242 2
= 262 236
imp 263 13
all 264
imp 265 13
= 262 7
imp 267 13
all 268
imp 269 13
imp 270 13
imp 266 271
imp 272 13
imp 273 13
imp 261 274
imp 275 13
v n21
s 277
v n12
* 278 279
v n14
= 280 281
+ 55 181
* 283 283
+ 284 55
+ 198 285
* 286 286
+ 287 198
+ 205 288
* 289 289
+ 290 205
+ 193 291
* 292 292
+ 293 193
+ 279 294
* 295 295
+ 296 279
s 297
+ 298 2
v n15
s 300
* 301 236
s 302
= 299 303
imp 304 13
all 305
imp 306 13
v n19
* 2 303
+ 309 297
= 308 310
imp 311 13
all 312
imp 313 13
imp 314 13
imp 307 315
imp 316 13
+ 7 1
* 318 318
+ 319 7
+ 19 320
* 321 321
+ 322 19
+ 26 323
* 324 324
+ 325 26
+ 172 326
* 327 327
+ 328 172
+ 0 329
* 330 330
+ 331 0
s 332
+ 333 2
* 11 236
s 335
= 334 336
imp 337 13
all 338
imp 339 13
* 2 336
+ 341 332
= 308 342
imp 343 13
all 344
imp 345 13
imp 346 13
imp 340 347
imp 348 13
* 193 26
* 205 172
+ 198 7
+ 55 19
+ 181 2
+ 0 1
+ 354 355
* 356 356
+ 357 354
+ 353 358
* 359 359
+ 360 353
+ 352 361
* 362 362
+ 363 352
+ 351 364
* 365 365
+ 366 351
+ 350 367
* 368 368
+ 369 350
= 10 370
imp 371 13
imp 349 372
imp 373 13
imp 374 13
imp 317 375
imp 376 13
imp 377 13
imp 282 378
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
imp 416 13
all 417
imp 418 13
imp 276 419
imp 276 13
* 8 172
s 422
= 18 423
imp 424 13
all 425
imp 426 13
* 2 423
+ 428 1
= 0 429
imp 430 13
all 431
imp 432 13
imp 433 13
imp 427 434
imp 435 13
+ 7 5
* 437 437
+ 438 7
+ 19 439
* 440 440
+ 441 19
+ 26 442
* 443 443
+ 444 26
+ 172 445
* 446 446
+ 447 172
= 0 448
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
all 465
imp 466 13
imp 467 13
imp 436 468
imp 469 13
imp 421 470
imp 471 13
imp 420 472
imp 473 13
imp 35 474
imp 241 475
all 476
all 477
imp 478 13
imp 235 479
imp 480 13
imp 481 13
imp 234 482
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
imp 493 13
all 494
imp 495 13
imp 230 496
imp 214 497
imp 197 498
all 499
all 500
all 501
s 55
* 503 0
s 504
= 85 505
imp 506 13
all 507
imp 508 13
* 2 505
+ 510 26
= 181 511
imp 512 13
all 513
imp 514 13
imp 515 13
imp 509 516
imp 517 13
= 172 5
imp 35 467
imp 16 520
all 521
all 522
imp 523 13
imp 519 524
imp 525 13
imp 526 13
all 527
imp 528 13
imp 529 13
all 530
imp 531 13
imp 532 13
imp 518 533
imp 534 13
imp 535 13
imp 502 536
imp 537 13
imp 538 13
imp 190 539
imp 540 13
imp 541 13
imp 171 542
imp 543 13
= 39 205
imp 545 13
all 546
imp 547 13
= 114 19
imp 549 13
all 550
imp 551 13
= 192 242
imp 553 13
all 554
imp 555 13
s 320
+ 557 2
* 37 198
s 559
= 558 560
imp 561 13
all 562
imp 563 13
* 2 560
+ 565 320
= 205 566
imp 567 13
all 568
imp 569 13
imp 570 13
imp 564 571
imp 572 13
+ 26 19
* 574 574
+ 575 26
+ 172 576
* 577 577
+ 578 172
s 579
+ 580 2
= 581 88
imp 582 13
all 583
imp 584 13
+ 93 579
= 7 586
imp 587 13
all 588
imp 589 13
imp 590 13
imp 585 591
imp 592 13
imp 593 13
imp 573 594
imp 595 13
imp 596 13
all 597
imp 598 13
imp 599 13
all 600
imp 601 13
imp 602 13
all 603
imp 604 13
= 9 181
imp 606 13
all 607
imp 608 13
* 1 281
s 610
+ 611 2
= 612 66
imp 613 13
all 614
imp 615 13
+ 71 610
= 26 617
imp 618 13
all 619
imp 620 13
imp 621 13
imp 616 622
imp 623 13
imp 35 624
imp 609 625
all 626
all 627
+ 26 37
s 629
+ 630 2
* 173 1
s 632
= 631 633
imp 634 13
all 635
imp 636 13
* 2 633
+ 638 629
= 7 639
imp 640 13
all 641
imp 642 13
imp 643 13
imp 637 644
imp 645 13
imp 646 13
imp 628 647
imp 648 13
imp 649 13
imp 54 650
imp 651 13
imp 652 13
all 653
imp 654 13
imp 655 13
all 656
imp 657 13
imp 118 254
imp 659 13
imp 660 13
imp 658 661
imp 662 13
imp 605 663
imp 556 664
imp 552 665
imp 548 666
imp 544 667
all 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
= 39 55
imp 679 13
all 680
imp 681 13
= 247 198
imp 683 13
all 684
imp 685 13
= 2 55
imp 254 687
imp 686 688
all 689
imp 690 13
imp 682 691
imp 692 13
= 114 0
imp 694 13
all 695
imp 696 13
= 9 193
imp 698 13
all 699
imp 700 13
* 1 279
s 702
+ 703 2
= 704 66
imp 705 13
all 706
imp 707 13
+ 71 702
= 26 709
imp 710 13
all 711
imp 712 13
imp 713 13
imp 708 714
imp 715 13
imp 35 716
imp 701 717
all 718
all 719
* 242 1
s 721
= 192 722
imp 723 13
all 724
imp 725 13
* 2 722
+ 727 19
= 7 728
imp 729 13
all 730
imp 731 13
imp 732 13
imp 726 733
imp 734 13
imp 735 13
imp 720 736
imp 737 13
imp 738 13
imp 54 739
imp 740 13
imp 741 13
all 742
imp 743 13
imp 744 13
all 745
imp 746 13
* 205 1
+ 7 748
* 205 2
+ 37 750
= 749 751
imp 752 13
all 753
imp 754 13
imp 755 13
all 756
imp 757 13
imp 758 13
imp 747 759
imp 760 13
imp 761 13
all 762
imp 763 13
imp 119 13
all 765
imp 766 13
= 18 181
imp 768 13
all 769
imp 770 13
= 9 0
imp 772 13
all 773
imp 774 13
* 1 10
s 776
+ 777 2
= 778 66
imp 779 13
all 780
imp 781 13
+ 71 776
= 26 783
imp 784 13
all 785
imp 786 13
imp 787 13
imp 782 788
imp 789 13
imp 35 790
imp 775 791
all 792
all 793
* 84 1
s 795
= 192 796
imp 797 13
all 798
imp 799 13
* 2 796
+ 801 19
= 7 802
imp 803 13
all 804
imp 805 13
imp 806 13
imp 800 807
imp 808 13
imp 809 13
imp 794 810
imp 811 13
imp 812 13
imp 54 813
imp 814 13
imp 815 13
all 816
imp 817 13
imp 818 13
all 819
imp 820 13
* 193 1
+ 7 822
* 193 2
+ 37 824
= 823 825
imp 826 13
all 827
imp 828 13
imp 829 13
all 830
imp 831 13
imp 832 13
imp 821 833
imp 834 13
imp 835 13
all 836
imp 837 13
imp 838 13
imp 771 839
imp 767 840
all 841
= 114 172
imp 843 13
all 844
imp 845 13
* 55 2
= 847 172
imp 848 13
all 849
imp 850 13
imp 851 13
* 26 7
= 19 853
* 0 2
= 855 26
imp 856 13
all 857
imp 858 13
* 0 172
* 860 2
= 861 26
imp 862 13
all 863
imp 864 13
imp 859 865
* 1 193
s 867
+ 868 2
= 869 66
imp 870 13
all 871
imp 872 13
+ 71 867
= 26 874
imp 875 13
all 876
imp 877 13
imp 878 13
imp 873 879
imp 880 13
imp 35 881
imp 59 882
all 883
all 884
= 631 88
imp 886 13
all 887
imp 888 13
+ 93 629
= 7 890
imp 891 13
all 892
imp 893 13
imp 894 13
imp 889 895
imp 896 13
imp 897 13
imp 885 898
imp 899 13
imp 900 13
imp 54 901
imp 902 13
imp 903 13
all 904
imp 905 13
imp 906 13
all 907
imp 908 13
imp 609 882
all 910
all 911
+ 19 37
s 913
+ 914 2
= 915 633
imp 916 13
all 917
imp 918 13
+ 638 913
= 7 920
imp 921 13
all 922
imp 923 13
imp 924 13
imp 919 925
imp 926 13
imp 927 13
imp 912 928
imp 929 13
imp 930 13
imp 54 931
imp 932 13
imp 933 13
all 934
imp 935 13
imp 936 13
all 937
imp 938 13
+ 193 2
= 940 37
imp 941 13
all 942
imp 943 13
= 7 36
imp 944 945
= 26 36
imp 947 945
v n16
* 1 949
s 950
+ 951 2
= 952 66
imp 953 13
all 954
imp 955 13
+ 71 950
= 26 957
imp 958 13
all 959
imp 960 13
imp 961 13
imp 956 962
imp 963 13
imp 35 964
imp 59 965
all 966
all 967
= 192 88
imp 969 13
all 970
imp 971 13
+ 93 19
= 7 973
imp 974 13
all 975
imp 976 13
imp 977 13
imp 972 978
imp 979 13
imp 980 13
imp 968 981
imp 982 13
imp 983 13
imp 54 984
imp 985 13
imp 986 13
all 987
imp 988 13
imp 989 13
all 990
imp 991 13
* 2 1
= 993 172
imp 994 13
imp 992 995
imp 996 13
imp 997 13
all 998
imp 999 13
= 39 193
imp 1001 13
all 1002
imp 1003 13
imp 947 13
= 824 1
imp 1006 13
all 1007
imp 1008 13
imp 1009 13
imp 1005 1010
imp 1004 1011
imp 1012 13
imp 1000 1013
imp 1014 13
imp 1015 13
imp 948 1016
imp 1017 13
imp 1018 13
imp 946 1019
imp 1020 13
imp 1021 13
all 1022
imp 1023 13
= 1 36
imp 944 1025
= 19 36
imp 1027 1025
imp 609 965
all 1029
all 1030
= 192 633
imp 1032 13
all 1033
imp 1034 13
+ 638 19
= 7 1036
imp 1037 13
all 1038
imp 1039 13
imp 1040 13
imp 1035 1041
imp 1042 13
imp 1043 13
imp 1031 1044
imp 1045 13
imp 1046 13
imp 54 1047
imp 1048 13
imp 1049 13
all 1050
imp 1051 13
imp 1052 13
all 1053
imp 1054 13
= 993 26
imp 1056 13
imp 1055 1057
imp 1058 13
imp 1059 13
all 1060
imp 1061 13
imp 1027 13
imp 1063 1010
imp 1004 1064
imp 1065 13
imp 1062 1066
imp 1067 13
imp 1068 13
imp 1028 1069
imp 1070 13
imp 1071 13
imp 1026 1072
imp 1073 13
imp 1074 13
all 1075
imp 1076 13
= 1 2
imp 1077 1078
imp 1024 1079
all 1080
all 1081
imp 767 1082
imp 118 1083
imp 939 1084
imp 909 1085
imp 866 1086
imp 854 1087
imp 852 1088
imp 846 1089
imp 842 1090
imp 764 1091
imp 697 1092
imp 693 1093
all 1094
all 1095
all 1096
all 1097
all 1098
all 1099
all 1100
all 1101
= 39 19
imp 1103 13
all 1104
imp 1105 13
= 247 26
imp 1107 13
all 1108
imp 1109 13
= 2 19
imp 254 1111
imp 1110 1112
all 1113
imp 1114 13
imp 1106 1115
imp 1116 13
* 1 300
s 1118
+ 1119 2
= 1120 66
imp 1121 13
all 1122
imp 1123 13
+ 71 1118
= 26 1125
imp 1126 13
all 1127
imp 1128 13
imp 1129 13
imp 1124 1130
imp 1131 13
imp 35 1132
imp 609 1133
all 1134
all 1135
imp 1136 1044
imp 1137 13
imp 1138 13
imp 54 1139
imp 1140 13
imp 1141 13
all 1142
imp 1143 13
imp 1144 13
all 1145
imp 1146 13
* 172 1
+ 7 1148
* 172 2
+ 37 1150
= 1149 1151
imp 1152 13
all 1153
imp 1154 13
imp 1155 13
all 1156
imp 1157 13
imp 1158 13
imp 1147 1159
imp 1160 13
imp 1161 13
all 1162
imp 1163 13
= 18 19
imp 1165 13
all 1166
imp 1167 13
imp 775 965
all 1169
all 1170
imp 1171 810
imp 1172 13
imp 1173 13
imp 54 1174
imp 1175 13
imp 1176 13
all 1177
imp 1178 13
imp 1179 13
all 1180
imp 1181 13
* 0 1
+ 7 1183
+ 37 855
= 1184 1185
imp 1186 13
all 1187
imp 1188 13
imp 1189 13
all 1190
imp 1191 13
imp 1192 13
imp 1182 1193
imp 1194 13
imp 1195 13
all 1196
imp 1197 13
imp 1198 13
imp 1168 1199
imp 767 1200
all 1201
= 39 1
imp 1203 13
all 1204
imp 1205 13
= 247 7
imp 1207 13
all 1208
imp 1209 13
= 2 1
imp 254 1211
imp 1210 1212
all 1213
imp 1214 13
imp 1206 1215
imp 1216 13
* 19 2
= 1218 1
imp 1219 13
all 1220
imp 1221 13
imp 1222 13
= 114 11
imp 1224 13
all 1225
imp 1226 13
s 860
+ 1228 2
s 281
= 1229 1230
imp 1231 13
all 1232
imp 1233 13
= 3 36
imp 1235 13
all 1236
imp 1237 13
= 247 300
imp 1239 13
all 1240
imp 1241 13
= 247 0
imp 1243 13
all 1244
imp 1245 13
imp 1242 1246
imp 1217 1247
imp 1238 1248
all 1249
* 181 2
= 1251 860
imp 1252 13
all 1253
imp 1254 13
* 181 0
* 1256 2
= 1257 860
imp 1258 13
all 1259
imp 1260 13
imp 1255 1261
* 37 281
s 1263
= 558 1264
imp 1265 13
all 1266
imp 1267 13
* 2 1264
+ 1269 320
= 300 1270
imp 1271 13
all 1272
imp 1273 13
imp 1274 13
imp 1268 1275
imp 1276 13
+ 0 19
* 1278 1278
+ 1279 0
+ 181 1280
* 1281 1281
+ 1282 181
s 1283
+ 1284 2
* 503 1
s 1286
= 1285 1287
imp 1288 13
all 1289
imp 1290 13
* 2 1287
+ 1292 1283
= 7 1293
imp 1294 13
all 1295
imp 1296 13
imp 1297 13
imp 1291 1298
imp 1299 13
imp 1300 13
imp 1277 1301
imp 1302 13
imp 1303 13
all 1304
imp 1305 13
imp 1306 13
all 1307
imp 1308 13
imp 1309 13
all 1310
imp 1311 13
* 198 55
s 1313
* 1314 1
s 1315
= 581 1316
imp 1317 13
all 1318
imp 1319 13
* 2 1316
+ 1321 579
= 7 1322
imp 1323 13
all 1324
imp 1325 13
imp 1326 13
imp 1320 1327
imp 1328 13
imp 1329 13
imp 1277 1330
imp 1331 13
imp 1332 13
all 1333
imp 1334 13
imp 1335 13
all 1336
imp 1337 13
imp 1338 13
all 1339
imp 1340 13
= 0 36
imp 1342 1025
= 993 181
imp 1344 13
imp 1055 1345
imp 1346 13
imp 1347 13
all 1348
imp 1349 13
imp 1342 13
imp 1351 1010
imp 1004 1352
imp 1353 13
imp 1350 1354
imp 1355 13
imp 1356 13
imp 1343 1357
imp 1358 13
imp 1359 13
imp 1026 1360
imp 1361 13
imp 1362 13
all 1363
imp 1364 13
imp 1365 1078
imp 1024 1366
all 1367
all 1368
imp 1027 945
imp 992 1057
imp 1371 13
imp 1372 13
all 1373
imp 1374 13
imp 1375 1066
imp 1376 13
imp 1377 13
imp 1370 1378
imp 1379 13
imp 1380 13
imp 946 1381
imp 1382 13
imp 1383 13
all 1384
imp 1385 13
= 172 36
imp 1387 1025
= 993 0
imp 1389 13
imp 1055 1390
imp 1391 13
imp 1392 13
all 1393
imp 1394 13
imp 1387 13
imp 1396 1010
imp 1004 1397
imp 1398 13
imp 1395 1399
imp 1400 13
imp 1401 13
imp 1388 1402
imp 1403 13
imp 1404 13
imp 1026 1405
imp 1406 13
imp 1407 13
all 1408
imp 1409 13
imp 1410 1078
imp 1386 1411
all 1412
all 1413
imp 1414 13
imp 1369 1415
imp 1416 13
imp 1341 1417
imp 1312 1418
imp 1262 1419
imp 1250 1420
imp 1234 1421
imp 846 1422
imp 697 1423
imp 1227 1424
all 1425
all 1426
all 1427
all 1428
all 1429
imp 1223 1430
imp 1217 1431
imp 1202 1432
imp 1164 1433
imp 118 1434
imp 1117 1435
imp 548 1436
imp 544 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
all 1445
all 1446
all 1447
imp 1102 1448
imp 678 1449"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
v n6
* 5 377
s 378
+ 379 1
s 168
* 381 112
s 382
= 380 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 378
= 127 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 307 396
imp 376 397
all 398
all 399
+ 261 1
= 401 359
imp 402 89
all 403
imp 404 89
+ 364 112
= 17 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 413 89
imp 400 414
imp 415 89
imp 416 89
imp 372 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 1 51
imp 425 426
all 427
all 428
+ 51 1
= 430 6
imp 431 89
all 432
imp 433 89
all 434
= 279 17
imp 436 89
all 437
imp 438 89
imp 439 89
imp 278 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
all 446
imp 316 307
all 448
all 449
all 450
all 451
imp 307 89
all 453
imp 454 89
all 455
all 456
all 457
s 377
= 169 459
imp 460 89
all 461
imp 462 89
v n7
* 5 464
s 465
+ 466 1
= 467 383
imp 468 89
all 469
imp 470 89
+ 388 465
= 127 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 471 477
imp 478 89
imp 307 479
imp 463 480
all 481
all 482
s 238
* 484 5
s 485
= 401 486
imp 487 89
all 488
imp 489 89
* 1 486
+ 491 112
= 17 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
imp 499 89
imp 483 500
imp 501 89
imp 502 89
imp 372 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
= 169 464
imp 512 89
all 513
imp 514 89
v n8
* 5 516
s 517
+ 518 1
= 519 383
imp 520 89
all 521
imp 522 89
+ 388 517
= 127 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 523 529
imp 530 89
imp 307 531
imp 515 532
all 533
all 534
* 241 5
s 536
= 401 537
imp 538 89
all 539
imp 540 89
* 1 537
+ 542 112
= 17 543
imp 544 89
all 545
imp 546 89
imp 547 89
imp 541 548
imp 549 89
imp 550 89
imp 535 551
imp 552 89
imp 553 89
imp 372 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 559 89
all 560
imp 561 89
* 1 112
= 5 563
imp 564 89
imp 562 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 511 570
all 571
all 572
all 573
= 239 537
imp 575 89
all 576
imp 577 89
+ 542 127
= 17 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 578 584
imp 585 89
imp 586 89
imp 535 587
imp 588 89
imp 589 89
imp 372 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
imp 562 104
imp 598 599
all 600
all 601
all 602
all 603
* 5 240
s 605
+ 606 1
= 607 383
imp 608 89
all 609
imp 610 89
+ 388 605
= 127 612
imp 613 89
all 614
imp 615 89
imp 616 89
imp 611 617
imp 618 89
imp 307 619
imp 376 620
all 621
all 622
imp 372 89
imp 623 624
imp 625 89
imp 626 89
imp 372 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 89
all 633
imp 634 89
all 635
= 430 17
imp 637 89
all 638
imp 639 89
= 430 5
imp 641 89
all 642
imp 643 89
= 430 69
imp 645 89
all 646
imp 647 89
imp 644 648
imp 640 649
all 650
all 651
* 112 1
= 653 17
imp 654 89
all 655
imp 656 89
= 653 69
imp 658 89
all 659
imp 660 89
imp 657 661
all 662
all 663
all 664
imp 173 108
all 666
all 667
= 25 69
imp 669 89
all 670
imp 671 89
imp 644 672
all 673
all 674
= 8 112
imp 676 89
all 677
imp 678 89
= 59 17
imp 680 89
all 681
imp 682 89
imp 679 683
imp 644 684
all 685
imp 121 89
imp 686 687
imp 688 89
imp 689 89
imp 644 690
imp 691 89
imp 692 89
all 693
imp 694 89
all 695
all 696
imp 644 197
all 698
* 5 5
* 5 700
s 701
= 58 702
imp 703 89
all 704
imp 705 89
imp 644 706
all 707
* 112 17
* 709 59
* 148 70
= 710 711
all 712
all 713
all 714
all 715
= 430 127
imp 717 89
all 718
imp 719 89
= 8 127
imp 721 89
all 722
imp 723 89
= 59 240
imp 725 89
all 726
imp 727 89
imp 724 728
imp 644 729
all 730
= 25 112
imp 732 89
all 733
imp 734 89
* 168 240
s 736
* 737 5
* 261 240
s 739
* 740 1
s 741
= 738 742
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 234 749
imp 735 750
imp 731 751
imp 720 752
all 753
all 754
all 755
all 756
s 70
* 5 758
+ 759 1
* 17 760
s 761
s 69
* 763 758
= 762 764
all 765
all 766
all 767
= 59 112
imp 769 89
all 770
imp 771 89
imp 204 772
imp 644 773
all 774
= 7 112
imp 776 89
all 777
imp 778 89
* 6 127
s 780
* 781 1
* 323 17
s 783
= 782 784
imp 785 89
all 786
imp 787 89
imp 779 788
all 789
imp 790 89
all 791
imp 792 89
imp 775 793
imp 640 794
all 795
all 796
s 266
+ 709 5
* 798 799
+ 17 800
* 1 799
+ 802 17
* 803 261
+ 804 5
= 801 805
all 806
all 807
all 808
all 809
* 323 1
= 811 5
imp 812 89
all 813
imp 814 89
+ 240 5
= 816 329
imp 817 89
all 818
imp 819 89
imp 820 89
imp 327 821
imp 822 89
imp 815 823
imp 336 824
all 825
all 826
all 827
all 828
all 829
= 430 112
imp 831 89
all 832
imp 833 89
= 59 127
imp 835 89
all 836
imp 837 89
imp 679 838
imp 644 839
all 840
= 5 329
imp 842 89
all 843
imp 844 89
imp 845 89
imp 327 846
imp 847 89
= 169 240
imp 849 89
all 850
imp 851 89
* 168 377
s 853
= 7 854
imp 855 89
all 856
imp 857 89
* 1 854
+ 859 5
= 464 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 858 865
imp 866 89
= 112 860
imp 868 89
all 869
imp 870 89
imp 871 89
imp 858 872
imp 873 89
imp 867 874
imp 852 875
all 876
all 877
imp 878 89
imp 848 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 679 884
imp 841 885
imp 834 886
all 887
all 888
all 889
all 890
imp 307 724
all 892
all 893
all 894
all 895
= 128 5
imp 897 89
all 898
imp 899 89
* 168 127
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 112 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 867 915
imp 852 916
all 917
all 918
imp 919 89
all 920
imp 921 89
imp 900 922
imp 686 923
imp 644 924
all 925
all 926
all 927
all 928
s 246
= 401 930
imp 931 89
all 932
imp 933 89
* 1 930
+ 935 112
= 17 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 934 941
imp 942 89
= 169 377
imp 944 89
all 945
imp 946 89
* 168 464
s 948
= 7 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 5
= 516 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 307
imp 947 963
all 964
all 965
imp 966 89
imp 943 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
all 975
all 976
all 977
all 978
* 168 516
s 980
= 7 981
imp 982 89
all 983
imp 984 89
v n9
* 1 981
+ 987 5
= 986 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 985 993
imp 994 89
imp 995 867
imp 852 996
all 997
all 998
= 169 112
imp 1000 89
all 1001
imp 1002 89
= 240 908
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 906 1008
imp 1009 89
imp 1010 867
imp 1003 1011
imp 999 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
imp 947 480
all 1021
all 1022
imp 943 89
imp 1023 1024
imp 1025 89
imp 1026 89
imp 372 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
* 112 240
s 1036
+ 1037 1
= 1038 486
imp 1039 89
all 1040
imp 1041 89
+ 491 1036
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 89
imp 483 1051
imp 1052 89
imp 1053 89
imp 372 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1035 1062
all 1063
all 1064
all 1065
imp 1035 89
all 1067
imp 1068 89
all 1069
all 1070
= 70 5
imp 1072 89
all 1073
imp 1074 89
= 653 5
imp 1076 89
all 1077
imp 1078 89
imp 1075 1079
imp 657 1080
all 1081
all 1082
all 1083
* 5 986
s 1085
+ 1086 1
= 1087 383
imp 1088 89
all 1089
imp 1090 89
+ 388 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 307 1099
imp 947 1100
all 1101
all 1102
imp 1103 1024
imp 1104 89
imp 1105 89
imp 372 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 516 377
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 240 112
s 1123
+ 1124 1
+ 377 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 372 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 1035 1157
all 1158
all 1159
all 1160
= 169 516
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 459 5
s 1169
= 239 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 372 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 515 1100
all 1196
all 1197
imp 1198 551
imp 1199 89
imp 1200 89
imp 372 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 1075
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 709 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 1075
imp 1219 1225
all 1226
all 1227
all 1228
= 357 240
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 383
imp 1238 89
all 1239
imp 1240 89
+ 388 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 307 1249
imp 515 1250
all 1251
all 1252
imp 1253 551
imp 1254 89
imp 1255 89
imp 372 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 240 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 986
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 464
* 1281 5
s 1282
= 401 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 372 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 838
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
* 8 8
+ 1329 5
= 377 1330
v n13
s 1332
= 169 1333
imp 1334 89
all 1335
imp 1336 89
v n20
* 5 1338
s 1339
+ 1340 1
= 1341 383
imp 1342 89
all 1343
imp 1344 89
+ 388 1339
= 127 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1345 1351
imp 1352 89
imp 307 1353
imp 1165 1354
all 1355
all 1356
imp 1357 1184
imp 1358 89
imp 1359 89
imp 372 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 640 641
= 25 51
imp 1370 89
all 1371
imp 1372 89
imp 1373 191
imp 1374 89
imp 1369 1375
imp 1376 89
+ 51 0
* 1378 1378
+ 1379 51
+ 0 1380
* 1381 1381
+ 1382 0
+ 112 1383
* 1384 1384
+ 1385 112
+ 51 1386
* 1387 1387
+ 1388 51
+ 1 1389
* 1390 1390
+ 1391 1
= 17 1392
imp 1393 89
imp 1377 1394
imp 1395 89
imp 1396 89
imp 1368 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 307 1405
imp 1337 1406
all 1407
all 1408
imp 1409 89
imp 1331 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
+ 241 1
* 51 377
s 1420
= 1419 1421
imp 1422 89
all 1423
imp 1424 89
* 1 1421
+ 1426 240
= 464 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1425 1432
imp 1433 89
v n11
= 401 1435
imp 1436 89
all 1437
imp 1438 89
* 261 986
s 1440
= 169 1441
imp 1442 89
all 1443
imp 1444 89
* 1 1441
+ 1446 17
= 1234 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
s 261
* 1455 986
s 1456
= 7 1457
imp 1458 89
all 1459
imp 1460 89
* 1 1457
+ 1462 5
= 1234 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1461 1468
imp 1469 89
+ 112 17
* 1471 1471
+ 1472 112
= 240 1473
= 127 1330
v n18
s 1476
= 169 1477
imp 1478 89
all 1479
imp 1480 89
s 986
= 357 1482
imp 1483 89
all 1484
imp 1485 89
s 1234
= 59 1487
imp 1488 89
all 1489
imp 1490 89
imp 426 89
= 1 1482
imp 1492 1493
imp 1491 1494
all 1495
imp 1496 89
imp 1486 1497
imp 1498 89
* 1482 1
= 1500 1476
imp 1501 89
all 1502
imp 1503 89
= 1500 17
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1504 1509
imp 1510 89
imp 1511 89
imp 1499 1512
imp 1513 89
v n21
s 1515
v n12
* 1516 1517
v n14
= 1518 1519
+ 516 464
* 1521 1521
+ 1522 516
+ 986 1523
* 1524 1524
+ 1525 986
+ 1234 1526
* 1527 1527
+ 1528 1234
+ 1435 1529
* 1530 1530
+ 1531 1435
+ 1517 1532
* 1533 1533
+ 1534 1517
s 1535
+ 1536 1
v n15
s 1538
* 1539 1476
s 1540
= 1537 1541
imp 1542 89
all 1543
imp 1544 89
v n19
* 1 1541
+ 1547 1535
= 1546 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1545 1553
imp 1554 89
* 18 18
+ 1556 17
+ 112 1557
* 1558 1558
+ 1559 112
+ 127 1560
* 1561 1561
+ 1562 127
+ 240 1563
* 1564 1564
+ 1565 240
+ 377 1566
* 1567 1567
+ 1568 377
s 1569
+ 1570 1
* 1333 1476
s 1572
= 1571 1573
imp 1574 89
all 1575
imp 1576 89
* 1 1573
+ 1578 1569
= 1546 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1577 1584
imp 1585 89
* 1435 127
* 1234 240
+ 986 17
+ 516 112
+ 464 1
+ 377 5
+ 1591 1592
* 1593 1593
+ 1594 1591
+ 1590 1595
* 1596 1596
+ 1597 1590
+ 1589 1598
* 1599 1599
+ 1600 1589
+ 1588 1601
* 1602 1602
+ 1603 1588
+ 1587 1604
* 1605 1605
+ 1606 1587
= 1332 1607
imp 1608 89
imp 1586 1609
imp 1610 89
imp 1611 89
imp 1555 1612
imp 1613 89
imp 1614 89
imp 1520 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1514 1656
imp 1514 89
= 7 737
imp 1659 89
all 1660
imp 1661 89
* 1 737
+ 1663 5
= 377 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1662 1669
imp 1670 89
+ 17 1330
* 1672 1672
+ 1673 17
+ 112 1674
* 1675 1675
+ 1676 112
+ 127 1677
* 1678 1678
+ 1679 127
+ 240 1680
* 1681 1681
+ 1682 240
= 377 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1671 1703
imp 1704 89
imp 1658 1705
imp 1706 89
imp 1657 1707
imp 1708 89
imp 307 1709
imp 1481 1710
all 1711
all 1712
imp 1713 89
imp 1475 1714
imp 1715 89
imp 1716 89
imp 1474 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1470 1731
imp 1454 1732
imp 1439 1733
all 1734
all 1735
all 1736
s 516
* 1738 377
s 1739
= 239 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 127
= 464 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
= 240 1330
imp 307 1702
imp 1337 1755
all 1756
all 1757
imp 1758 89
imp 1754 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
imp 1753 1768
imp 1769 89
imp 1770 89
imp 1737 1771
imp 1772 89
imp 1773 89
imp 1434 1774
imp 1775 89
imp 1776 89
imp 1418 1777
imp 1778 89
= 357 1234
imp 1780 89
all 1781
imp 1782 89
= 401 1482
imp 1784 89
all 1785
imp 1786 89
s 1557
+ 1788 1
* 51 986
s 1790
= 1789 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 1557
= 1234 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
+ 127 112
* 1805 1805
+ 1806 127
+ 240 1807
* 1808 1808
+ 1809 240
s 1810
+ 1811 1
= 1812 1170
imp 1813 89
all 1814
imp 1815 89
+ 1175 1810
= 17 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1816 1822
imp 1823 89
imp 1824 89
imp 1804 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
* 5 1519
s 1837
+ 1838 1
= 1839 383
imp 1840 89
all 1841
imp 1842 89
+ 388 1837
= 127 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
imp 307 1851
imp 515 1852
all 1853
all 1854
+ 127 51
s 1856
+ 1857 1
= 1858 537
imp 1859 89
all 1860
imp 1861 89
+ 542 1856
= 17 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1862 1868
imp 1869 89
imp 1870 89
imp 1855 1871
imp 1872 89
imp 1873 89
imp 372 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 640 1492
imp 1883 89
imp 1884 89
imp 1882 1885
imp 1886 89
imp 1836 1887
imp 1787 1888
imp 834 1889
imp 1783 1890
imp 1779 1891
all 1892
all 1893
all 1894
all 1895
all 1896
all 1897
all 1898
all 1899
all 1900
all 1901
imp 1902 1892
all 1903
all 1904
all 1905
all 1906
all 1907
all 1908
all 1909
all 1910
all 1911
all 1912
= 357 516
imp 1914 89
all 1915
imp 1916 89
= 59 986
imp 1918 89
all 1919
imp 1920 89
= 1 516
imp 1492 1922
imp 1921 1923
all 1924
imp 1925 89
imp 1917 1926
imp 1927 89
= 430 377
imp 1929 89
all 1930
imp 1931 89
= 169 1435
imp 1933 89
all 1934
imp 1935 89
* 5 1517
s 1937
+ 1938 1
= 1939 383
imp 1940 89
all 1941
imp 1942 89
+ 388 1937
= 127 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
imp 307 1951
imp 1936 1952
all 1953
all 1954
* 1482 5
s 1956
= 401 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 112
= 17 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
imp 1970 89
imp 1955 1971
imp 1972 89
imp 1973 89
imp 372 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
* 1234 5
+ 17 1983
* 1234 1
+ 51 1985
= 1984 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1982 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
= 7 464
imp 2000 89
all 2001
imp 2002 89
* 5 1332
s 2004
+ 2005 1
= 2006 383
imp 2007 89
all 2008
imp 2009 89
+ 388 2004
= 127 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2010 2016
imp 2017 89
imp 307 2018
imp 947 2019
all 2020
all 2021
imp 2022 1024
imp 2023 89
imp 2024 89
imp 372 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
* 1435 5
+ 17 2034
* 1435 1
+ 51 2036
= 2035 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2033 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2003 2051
imp 644 2052
all 2053
= 430 240
imp 2055 89
all 2056
imp 2057 89
* 516 1
= 2059 240
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
= 112 146
* 377 1
= 2066 127
imp 2067 89
all 2068
imp 2069 89
* 377 240
* 2071 1
= 2072 127
imp 2073 89
all 2074
imp 2075 89
imp 2070 2076
* 5 1435
s 2078
+ 2079 1
= 2080 383
imp 2081 89
all 2082
imp 2083 89
+ 388 2078
= 127 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 307 2092
imp 1165 2093
all 2094
all 2095
= 1858 1170
imp 2097 89
all 2098
imp 2099 89
+ 1175 1856
= 17 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2100 2106
imp 2107 89
imp 2108 89
imp 2096 2109
imp 2110 89
imp 2111 89
imp 372 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 515 2093
all 2121
all 2122
+ 112 51
s 2124
+ 2125 1
= 2126 537
imp 2127 89
all 2128
imp 2129 89
+ 542 2124
= 17 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2130 2136
imp 2137 89
imp 2138 89
imp 2123 2139
imp 2140 89
imp 2141 89
imp 372 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
+ 1435 1
= 2151 51
imp 2152 89
all 2153
imp 2154 89
imp 2155 1218
= 127 0
imp 2157 1218
v n16
* 5 2159
s 2160
+ 2161 1
= 2162 383
imp 2163 89
all 2164
imp 2165 89
+ 388 2160
= 127 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
imp 307 2174
imp 1165 2175
all 2176
all 2177
= 401 1170
imp 2179 89
all 2180
imp 2181 89
+ 1175 112
= 17 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2182 2188
imp 2189 89
imp 2190 89
imp 2178 2191
imp 2192 89
imp 2193 89
imp 372 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
= 64 240
imp 2203 89
imp 2202 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 357 1435
imp 2210 89
all 2211
imp 2212 89
imp 2157 89
= 2036 5
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2214 2219
imp 2213 2220
imp 2221 89
imp 2209 2222
imp 2223 89
imp 2224 89
imp 2158 2225
imp 2226 89
imp 2227 89
imp 2156 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
= 5 0
imp 2155 2234
= 112 0
imp 2236 2234
imp 515 2175
all 2238
all 2239
imp 2240 551
imp 2241 89
imp 2242 89
imp 372 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
= 64 127
imp 2252 89
imp 2251 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2236 89
imp 2259 2219
imp 2213 2260
imp 2261 89
imp 2258 2262
imp 2263 89
imp 2264 89
imp 2237 2265
imp 2266 89
imp 2267 89
imp 2235 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 104
imp 2233 2274
all 2275
all 2276
imp 644 2277
imp 640 2278
imp 2150 2279
imp 2120 2280
imp 2077 2281
imp 2065 2282
imp 2064 2283
imp 2058 2284
imp 2054 2285
imp 1999 2286
imp 1932 2287
imp 1928 2288
all 2289
all 2290
all 2291
all 2292
all 2293
all 2294
all 2295
all 2296
imp 2297 2289
all 2298
all 2299
all 2300
all 2301
all 2302
all 2303
all 2304
all 2305
+ 240 1
= 2307 51
imp 2308 89
all 2309
imp 2310 89
imp 2311 1218
imp 2236 1218
imp 1165 1250
all 2314
all 2315
imp 2316 2191
imp 2317 89
imp 2318 89
imp 372 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
* 1 17
= 2328 127
imp 2329 89
imp 2327 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
= 1268 17
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2259 2340
imp 1233 2341
imp 2342 89
imp 2335 2343
imp 2344 89
imp 2345 89
imp 2313 2346
imp 2347 89
imp 2348 89
imp 2312 2349
imp 2350 89
imp 1209 1265
imp 2351 2352
all 2353
all 2354
all 2355
all 2356
all 2357
= 128 51
imp 2359 89
all 2360
imp 2361 89
imp 2362 2234
imp 1218 2234
imp 1265 89
imp 1209 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
= 357 127
imp 2371 89
all 2372
imp 2373 89
* 127 1
= 2375 5
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 1219 2380
imp 2374 2381
imp 2382 89
imp 2370 2383
imp 2384 89
imp 2385 89
imp 2364 2386
imp 2387 89
imp 2388 89
imp 2363 2389
imp 2390 89
all 2352
imp 2391 2392
all 2393
all 2394
all 2395
all 2396
imp 2391 2382
all 2398
all 2399
all 2400
all 2401
imp 1209 838
all 2403
imp 2391 2404
all 2405
all 2406
all 2407
all 2408
= 113 51
imp 2410 89
all 2411
imp 2412 89
imp 2413 2234
= 0 0
imp 2415 2234
= 64 0
imp 2417 89
imp 562 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
= 357 112
imp 2424 89
all 2425
imp 2426 89
imp 2415 89
imp 1079 89
imp 2428 2429
imp 2427 2430
imp 2431 89
imp 2423 2432
imp 2433 89
imp 2434 89
imp 2416 2435
imp 2436 89
imp 2437 89
imp 2414 2438
imp 2439 89
imp 2440 2234
all 2441
all 2442
all 2443
imp 2391 2363
all 2445
all 2446
all 2447
all 2448
+ 377 1
= 2450 51
imp 2451 89
all 2452
imp 2453 89
imp 2454 2236
imp 2157 2236
imp 1277 2093
all 2457
all 2458
imp 2459 1297
imp 2460 89
imp 2461 89
imp 372 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
= 563 240
imp 2471 89
imp 2470 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
= 357 377
imp 2478 89
all 2479
imp 2480 89
= 2066 112
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2214 2486
imp 2481 2487
imp 2488 89
imp 2477 2489
imp 2490 89
imp 2491 89
imp 2456 2492
imp 2493 89
imp 2494 89
imp 2455 2495
imp 2496 89
imp 2454 2234
imp 2157 2234
imp 2123 551
imp 2500 89
imp 2501 89
imp 372 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 2204
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
= 2066 5
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2214 2520
imp 2481 2521
imp 2522 89
imp 2515 2523
imp 2524 89
imp 2525 89
imp 2499 2526
imp 2527 89
imp 2528 89
imp 2498 2529
imp 2530 89
= 112 5
imp 2531 2532
imp 2497 2533
all 2534
all 2535
all 2536
all 2537
all 2538
all 2539
imp 2327 2253
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2259 1273
imp 1233 2546
imp 2547 89
imp 2545 2548
imp 2549 89
imp 2550 89
imp 2313 2551
imp 2552 89
imp 2553 89
imp 2312 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2311 2234
imp 1264 2253
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 2548
imp 2566 89
imp 2567 89
imp 2237 2568
imp 2569 89
imp 2570 89
imp 2560 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 104
imp 2559 2577
all 2578
all 2579
all 2580
all 2581
= 1 112
imp 1492 2583
imp 838 2584
all 2585
imp 2586 89
imp 2427 2587
imp 2588 89
* 5 1538
s 2590
+ 2591 1
= 2592 383
imp 2593 89
all 2594
imp 2595 89
+ 388 2590
= 127 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 307 2604
imp 515 2605
all 2606
all 2607
imp 2608 551
imp 2609 89
imp 2610 89
imp 372 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
* 240 5
+ 17 2620
+ 51 1268
= 2621 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2619 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 947 2175
all 2636
all 2637
imp 2638 1024
imp 2639 89
imp 2640 89
imp 372 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
* 377 5
+ 17 2650
+ 51 2066
= 2651 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2649 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 779 2666
imp 644 2667
all 2668
= 357 5
imp 2670 89
all 2671
imp 2672 89
= 1 5
imp 1492 2674
imp 683 2675
all 2676
imp 2677 89
imp 2673 2678
imp 2679 89
= 430 1333
imp 2681 89
all 2682
imp 2683 89
s 2071
+ 2685 1
s 1519
= 2686 2687
imp 2688 89
all 2689
imp 2690 89
imp 216 89
all 2692
imp 2693 89
= 59 1538
imp 2695 89
all 2696
imp 2697 89
= 59 377
imp 2699 89
all 2700
imp 2701 89
imp 2698 2702
imp 2680 2703
imp 2694 2704
all 2705
* 464 1
= 2707 2071
imp 2708 89
all 2709
imp 2710 89
* 464 377
* 2712 1
= 2713 2071
imp 2714 89
all 2715
imp 2716 89
imp 2711 2717
* 51 1519
s 2719
= 1789 2720
imp 2721 89
all 2722
imp 2723 89
* 1 2720
+ 2725 1557
= 1538 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2724 2731
imp 2732 89
+ 377 112
* 2734 2734
+ 2735 377
+ 464 2736
* 2737 2737
+ 2738 464
s 2739
+ 2740 1
* 1738 5
s 2742
= 2741 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 2739
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
imp 2756 89
imp 2733 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
* 986 516
s 2769
* 2770 5
s 2771
= 1812 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 1810
= 17 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 2785 89
imp 2733 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
= 377 0
imp 2798 2234
= 64 464
imp 2800 89
imp 2251 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2798 89
imp 2807 2219
imp 2213 2808
imp 2809 89
imp 2806 2810
imp 2811 89
imp 2812 89
imp 2799 2813
imp 2814 89
imp 2815 89
imp 2235 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 104
imp 2233 2822
all 2823
all 2824
imp 2202 2253
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 2262
imp 2831 89
imp 2832 89
imp 2313 2833
imp 2834 89
imp 2835 89
imp 2156 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
= 240 0
imp 2842 2234
= 64 377
imp 2844 89
imp 2251 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2842 89
imp 2851 2219
imp 2213 2852
imp 2853 89
imp 2850 2854
imp 2855 89
imp 2856 89
imp 2843 2857
imp 2858 89
imp 2859 89
imp 2235 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 104
imp 2841 2866
all 2867
all 2868
imp 2869 89
imp 2825 2870
imp 2871 89
imp 2797 2872
imp 2768 2873
imp 2718 2874
imp 2706 2875
imp 2691 2876
imp 2058 2877
imp 1932 2878
imp 2684 2879
all 2880
all 2881
all 2882
all 2883
all 2884
imp 2429 2885
imp 2680 2886
imp 2669 2887
imp 2635 2888
imp 640 2889
imp 2589 2890
imp 1783 2891
imp 1779 2892
imp 2297 2893
imp 1902 2894
all 2895
all 2896
all 2897
all 2898
all 2899
all 2900
all 2901
all 2902
all 2903
all 2904
= 464 1330
= 169 2687
imp 2907 89
all 2908
imp 2909 89
* 5 1515
s 2911
+ 2912 1
= 2913 383
imp 2914 89
all 2915
imp 2916 89
+ 388 2911
= 127 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2917 2923
imp 2924 89
imp 307 2925
imp 1165 2926
all 2927
all 2928
imp 2929 1184
imp 2930 89
imp 2931 89
imp 372 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 1397
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 307 2948
imp 2910 2949
all 2950
all 2951
imp 2952 89
imp 2906 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
+ 459 1
* 51 464
s 2963
= 2962 2964
imp 2965 89
all 2966
imp 2967 89
* 1 2964
+ 2969 377
= 516 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2968 2975
imp 2976 89
= 401 1517
imp 2978 89
all 2979
imp 2980 89
* 261 1234
s 2982
= 169 2983
imp 2984 89
all 2985
imp 2986 89
* 1 2983
+ 2988 17
= 1435 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
imp 2987 2994
imp 2995 89
* 1455 1234
s 2997
= 7 2998
imp 2999 89
all 3000
imp 3001 89
* 1 2998
+ 3003 5
= 1435 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3002 3009
imp 3010 89
s 1546
= 169 3012
imp 3013 89
all 3014
imp 3015 89
= 1500 1546
imp 3017 89
all 3018
imp 3019 89
imp 3020 1509
imp 3021 89
imp 3022 89
imp 1499 3023
imp 3024 89
imp 3025 1656
imp 3025 89
imp 3027 1705
imp 3028 89
imp 3026 3029
imp 3030 89
imp 307 3031
imp 3016 3032
all 3033
all 3034
imp 3035 89
imp 1475 3036
imp 3037 89
imp 3038 89
imp 1474 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3011 3053
imp 2996 3054
imp 2981 3055
all 3056
all 3057
all 3058
* 1482 464
s 3060
= 1419 3061
imp 3062 89
all 3063
imp 3064 89
* 1 3061
+ 3066 240
= 516 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3065 3072
imp 3073 89
imp 2910 1755
all 3075
all 3076
imp 3077 89
imp 1331 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3074 3087
imp 3088 89
imp 3089 89
imp 3059 3090
imp 3091 89
imp 3092 89
imp 2977 3093
imp 3094 89
imp 3095 89
imp 2961 3096
imp 3097 89
= 1 127
imp 1492 3099
imp 728 3100
all 3101
imp 3102 89
imp 2374 3103
imp 3104 89
imp 2202 2660
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
= 7 127
imp 3111 89
all 3112
imp 3113 89
v n17
* 5 3115
s 3116
+ 3117 1
= 3118 383
imp 3119 89
all 3120
imp 3121 89
+ 388 3116
= 127 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3122 3128
imp 3129 89
imp 307 3130
imp 947 3131
all 3132
all 3133
imp 3134 1024
imp 3135 89
imp 3136 89
imp 372 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
* 464 5
+ 17 3146
+ 51 2707
= 3147 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3145 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3114 3162
imp 644 3163
all 3164
= 430 2687
imp 3166 89
all 3167
imp 3168 89
= 2686 1539
imp 3170 89
all 3171
imp 3172 89
= 59 2159
imp 3174 89
all 3175
imp 3176 89
imp 3177 2702
imp 2680 3178
imp 2694 3179
all 3180
= 2059 2071
imp 3182 89
all 3183
imp 3184 89
* 516 377
* 3186 1
= 3187 2071
imp 3188 89
all 3189
imp 3190 89
imp 3185 3191
* 51 1538
s 3193
= 1789 3194
imp 3195 89
all 3196
imp 3197 89
* 1 3194
+ 3199 1557
= 2159 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3198 3205
imp 3206 89
imp 3207 2757
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3207 2786
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
+ 1517 1
= 3230 51
imp 3231 89
all 3232
imp 3233 89
imp 3234 1218
imp 1165 3131
all 3236
all 3237
imp 3238 2191
imp 3239 89
imp 3240 89
imp 372 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 2204
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
= 357 1517
imp 3255 89
all 3256
imp 3257 89
* 1517 1
= 3259 5
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 2214 3264
imp 3258 3265
imp 3266 89
imp 3254 3267
imp 3268 89
imp 3269 89
imp 2158 3270
imp 3271 89
imp 3272 89
imp 3235 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3234 2234
imp 515 3131
all 3280
all 3281
imp 3282 551
imp 3283 89
imp 3284 89
imp 372 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 2801
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 2807 3264
imp 3258 3299
imp 3300 89
imp 3298 3301
imp 3302 89
imp 3303 89
imp 2799 3304
imp 3305 89
imp 3306 89
imp 3279 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 104
imp 3278 3313
all 3314
all 3315
imp 3249 2253
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 2259 3264
imp 3258 3322
imp 3323 89
imp 3321 3324
imp 3325 89
imp 3326 89
imp 2313 3327
imp 3328 89
imp 3329 89
imp 3235 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3293 2845
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 2851 3264
imp 3258 3341
imp 3342 89
imp 3340 3343
imp 3344 89
imp 3345 89
imp 2843 3346
imp 3347 89
imp 3348 89
imp 3279 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 104
imp 3335 3355
all 3356
all 3357
imp 3358 89
imp 3316 3359
imp 3360 89
imp 3229 3361
imp 3218 3362
imp 3192 3363
imp 3181 3364
imp 3173 3365
imp 2058 3366
imp 1932 3367
imp 3169 3368
all 3369
all 3370
all 3371
all 3372
all 3373
imp 2380 3374
imp 2680 3375
imp 3165 3376
imp 3110 3377
imp 834 3378
imp 3105 3379
imp 2213 3380
imp 3098 3381
imp 2297 3382
imp 1902 3383
= 516 1330
= 169 1539
imp 3386 89
all 3387
imp 3388 89
v n22
* 5 3390
s 3391
+ 3392 1
= 3393 383
imp 3394 89
all 3395
imp 3396 89
+ 388 3391
= 127 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3397 3403
imp 3404 89
imp 307 3405
imp 1165 3406
all 3407
all 3408
imp 3409 1184
imp 3410 89
imp 3411 89
imp 372 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 1397
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 307 3428
imp 3389 3429
all 3430
all 3431
imp 3432 89
imp 3385 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
+ 1281 1
* 51 516
s 3443
= 3442 3444
imp 3445 89
all 3446
imp 3447 89
* 1 3444
+ 3449 464
= 986 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3448 3455
imp 3456 89
= 401 1332
imp 3458 89
all 3459
imp 3460 89
* 261 1435
s 3462
= 169 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 17
= 1517 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
* 1455 1435
s 3477
= 7 3478
imp 3479 89
all 3480
imp 3481 89
* 1 3478
+ 3483 5
= 1517 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3482 3489
imp 3490 89
s 1338
= 169 3492
imp 3493 89
all 3494
imp 3495 89
= 1500 1338
imp 3497 89
all 3498
imp 3499 89
imp 3500 1509
imp 3501 89
imp 3502 89
imp 1499 3503
imp 3504 89
imp 3505 1656
imp 3505 89
imp 3507 1705
imp 3508 89
imp 3506 3509
imp 3510 89
imp 307 3511
imp 3496 3512
all 3513
all 3514
imp 3515 89
imp 1475 3516
imp 3517 89
imp 3518 89
imp 1474 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3491 3533
imp 3476 3534
imp 3461 3535
all 3536
all 3537
all 3538
* 1487 516
s 3540
= 2962 3541
imp 3542 89
all 3543
imp 3544 89
* 1 3541
+ 3546 377
= 986 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3545 3552
imp 3553 89
imp 3389 1755
all 3555
all 3556
imp 3557 89
imp 2906 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3554 3567
imp 3568 89
imp 3569 89
imp 3539 3570
imp 3571 89
imp 3572 89
imp 3457 3573
imp 3574 89
imp 3575 89
imp 3441 3576
imp 3577 89
= 1 240
imp 1492 3579
imp 2702 3580
all 3581
imp 3582 89
imp 1233 3583
imp 3584 89
imp 3293 3156
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
* 5 1476
s 3591
+ 3592 1
= 3593 383
imp 3594 89
all 3595
imp 3596 89
+ 388 3591
= 127 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3597 3603
imp 3604 89
imp 307 3605
imp 947 3606
all 3607
all 3608
imp 3609 1024
imp 3610 89
imp 3611 89
imp 372 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
* 516 5
+ 17 3621
+ 51 2059
= 3622 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3620 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 779 3637
imp 644 3638
all 3639
= 430 1539
imp 3641 89
all 3642
imp 3643 89
s 2159
= 2686 3645
imp 3646 89
all 3647
imp 3648 89
= 59 3115
imp 3650 89
all 3651
imp 3652 89
imp 3653 2702
imp 2680 3654
imp 2694 3655
all 3656
* 51 2159
s 3658
= 1789 3659
imp 3660 89
all 3661
imp 3662 89
* 1 3659
+ 3664 1557
= 3115 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3663 3670
imp 3671 89
imp 3672 2757
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3672 2786
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
+ 1332 1
= 3695 51
imp 3696 89
all 3697
imp 3698 89
imp 3699 1218
imp 1165 3606
all 3701
all 3702
imp 3703 2191
imp 3704 89
imp 3705 89
imp 372 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 2204
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
= 357 1332
imp 3720 89
all 3721
imp 3722 89
* 1332 1
= 3724 5
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 2214 3729
imp 3723 3730
imp 3731 89
imp 3719 3732
imp 3733 89
imp 3734 89
imp 2158 3735
imp 3736 89
imp 3737 89
imp 3700 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3699 2234
imp 515 3606
all 3745
all 3746
imp 3747 551
imp 3748 89
imp 3749 89
imp 372 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 2801
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 2807 3729
imp 3723 3764
imp 3765 89
imp 3763 3766
imp 3767 89
imp 3768 89
imp 2799 3769
imp 3770 89
imp 3771 89
imp 3744 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 104
imp 3743 3778
all 3779
all 3780
imp 3714 2253
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 2259 3729
imp 3723 3787
imp 3788 89
imp 3786 3789
imp 3790 89
imp 3791 89
imp 2313 3792
imp 3793 89
imp 3794 89
imp 3700 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3758 2845
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 2851 3729
imp 3723 3806
imp 3807 89
imp 3805 3808
imp 3809 89
imp 3810 89
imp 2843 3811
imp 3812 89
imp 3813 89
imp 3744 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 104
imp 3800 3820
all 3821
all 3822
imp 3823 89
imp 3781 3824
imp 3825 89
imp 3694 3826
imp 3683 3827
imp 2718 3828
imp 3657 3829
imp 3649 3830
imp 2058 3831
imp 1932 3832
imp 3644 3833
all 3834
all 3835
all 3836
all 3837
all 3838
imp 1273 3839
imp 2680 3840
imp 3640 3841
imp 3590 3842
imp 640 3843
imp 3585 3844
imp 3258 3845
imp 3578 3846
imp 2297 3847
imp 1902 3848
all 3849
= 986 1330
= 169 3645
imp 3852 89
all 3853
imp 3854 89
v n23
* 5 3856
s 3857
+ 3858 1
= 3859 383
imp 3860 89
all 3861
imp 3862 89
+ 388 3857
= 127 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
imp 307 3871
imp 1165 3872
all 3873
all 3874
imp 3875 1184
imp 3876 89
imp 3877 89
imp 372 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 1397
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 307 3894
imp 3855 3895
all 3896
all 3897
imp 3898 89
imp 3851 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
+ 1738 1
= 3908 1791
imp 3909 89
all 3910
imp 3911 89
+ 1796 516
= 1234 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
= 401 1519
imp 3921 89
all 3922
imp 3923 89
* 261 1517
s 3925
= 169 3926
imp 3927 89
all 3928
imp 3929 89
* 1 3926
+ 3931 17
= 1332 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3930 3937
imp 3938 89
* 1455 1517
s 3940
= 7 3941
imp 3942 89
all 3943
imp 3944 89
* 1 3941
+ 3946 5
= 1332 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3945 3952
imp 3953 89
= 169 1516
imp 3955 89
all 3956
imp 3957 89
= 1500 1515
imp 3959 89
all 3960
imp 3961 89
imp 3962 1509
imp 3963 89
imp 3964 89
imp 1499 3965
imp 3966 89
imp 3967 1656
imp 3967 89
imp 3969 1705
imp 3970 89
imp 3968 3971
imp 3972 89
imp 307 3973
imp 3958 3974
all 3975
all 3976
imp 3977 89
imp 1475 3978
imp 3979 89
imp 3980 89
imp 1474 3981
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
imp 3992 89
all 3993
imp 3994 89
imp 3954 3995
imp 3939 3996
imp 3924 3997
all 3998
all 3999
all 4000
s 1435
* 4002 986
s 4003
= 3442 4004
imp 4005 89
all 4006
imp 4007 89
* 1 4004
+ 4009 464
= 1234 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4008 4015
imp 4016 89
imp 3855 1755
all 4018
all 4019
imp 4020 89
imp 3385 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4017 4030
imp 4031 89
imp 4032 89
imp 4001 4033
imp 4034 89
imp 4035 89
imp 3920 4036
imp 4037 89
imp 4038 89
imp 3907 4039
imp 4040 89
imp 3758 2630
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
* 5 1546
s 4047
+ 4048 1
= 4049 383
imp 4050 89
all 4051
imp 4052 89
+ 388 4047
= 127 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 307 4061
imp 947 4062
all 4063
all 4064
imp 4065 1024
imp 4066 89
imp 4067 89
imp 372 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 2660
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 779 4082
imp 644 4083
all 4084
= 430 3645
imp 4086 89
all 4087
imp 4088 89
s 3115
= 2686 4090
imp 4091 89
all 4092
imp 4093 89
= 59 1476
imp 4095 89
all 4096
imp 4097 89
imp 4098 2702
imp 2680 4099
imp 2694 4100
all 4101
* 51 3115
s 4103
= 1789 4104
imp 4105 89
all 4106
imp 4107 89
* 1 4104
+ 4109 1557
= 1476 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4108 4115
imp 4116 89
imp 4117 2757
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4117 2786
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 2872
imp 4128 4140
imp 2718 4141
imp 4102 4142
imp 4094 4143
imp 2058 4144
imp 1932 4145
imp 4089 4146
all 4147
all 4148
all 4149
all 4150
all 4151
imp 2429 4152
imp 2680 4153
imp 4085 4154
imp 4046 4155
imp 640 4156
imp 2589 4157
imp 3723 4158
imp 4041 4159
imp 2297 4160
imp 1902 4161
all 4162
all 4163
= 1234 1330
= 169 4090
imp 4166 89
all 4167
imp 4168 89
v n24
* 5 4170
s 4171
+ 4172 1
= 4173 383
imp 4174 89
all 4175
imp 4176 89
+ 388 4171
= 127 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4177 4183
imp 4184 89
imp 307 4185
imp 1165 4186
all 4187
all 4188
imp 4189 1184
imp 4190 89
imp 4191 89
imp 372 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 1397
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 307 4208
imp 4169 4209
all 4210
all 4211
imp 4212 89
imp 4165 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
+ 1482 1
* 51 1234
s 4223
= 4222 4224
imp 4225 89
all 4226
imp 4227 89
* 1 4224
+ 4229 986
= 1435 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4228 4235
imp 4236 89
= 401 1538
imp 4238 89
all 4239
imp 4240 89
* 261 1332
s 4242
= 169 4243
imp 4244 89
all 4245
imp 4246 89
* 1 4243
+ 4248 17
= 1519 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4247 4254
imp 4255 89
* 1455 1332
s 4257
= 7 4258
imp 4259 89
all 4260
imp 4261 89
* 1 4258
+ 4263 5
= 1519 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 4262 4269
imp 4270 89
s 3390
= 169 4272
imp 4273 89
all 4274
imp 4275 89
= 1500 3390
imp 4277 89
all 4278
imp 4279 89
imp 4280 1509
imp 4281 89
imp 4282 89
imp 1499 4283
imp 4284 89
imp 4285 1656
imp 4285 89
imp 4287 1705
imp 4288 89
imp 4286 4289
imp 4290 89
imp 307 4291
imp 4276 4292
all 4293
all 4294
imp 4295 89
imp 1475 4296
imp 4297 89
imp 4298 89
imp 1474 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4271 4313
imp 4256 4314
imp 4241 4315
all 4316
all 4317
all 4318
s 1517
* 4320 1234
s 4321
= 239 4322
imp 4323 89
all 4324
imp 4325 89
* 1 4322
+ 4327 127
= 1435 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
imp 4169 1755
all 4336
all 4337
imp 4338 89
imp 1754 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4335 4348
imp 4349 89
imp 4350 89
imp 4319 4351
imp 4352 89
imp 4353 89
imp 4237 4354
imp 4355 89
imp 4356 89
imp 4221 4357
imp 4358 89
= 357 1519
imp 4360 89
all 4361
imp 4362 89
imp 515 4062
all 4364
all 4365
imp 4366 551
imp 4367 89
imp 4368 89
imp 372 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 2630
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 947 1354
all 4383
all 4384
imp 4385 1024
imp 4386 89
imp 4387 89
imp 372 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 2660
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 779 4402
imp 644 4403
all 4404
= 430 4090
imp 4406 89
all 4407
imp 4408 89
= 2686 1477
imp 4410 89
all 4411
imp 4412 89
= 59 1546
imp 4414 89
all 4415
imp 4416 89
imp 4417 2702
imp 2680 4418
imp 2694 4419
all 4420
* 51 1476
s 4422
= 1789 4423
imp 4424 89
all 4425
imp 4426 89
* 1 4423
+ 4428 1557
= 1546 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4427 4434
imp 4435 89
imp 4436 2757
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4436 2786
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 2872
imp 4447 4459
imp 2718 4460
imp 4421 4461
imp 4413 4462
imp 2058 4463
imp 1932 4464
imp 4409 4465
all 4466
all 4467
all 4468
all 4469
all 4470
imp 2429 4471
imp 2680 4472
imp 4405 4473
imp 4382 4474
imp 640 4475
imp 2589 4476
imp 4363 4477
imp 4359 4478
imp 2297 4479
imp 1902 4480
all 4481
all 4482
all 4483
v n25
* 5 4485
s 4486
+ 4487 1
= 4488 383
imp 4489 89
all 4490
imp 4491 89
+ 388 4486
= 127 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4492 4498
imp 4499 89
imp 307 4500
imp 1165 4501
all 4502
all 4503
imp 4504 1184
imp 4505 89
imp 4506 89
imp 372 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 1397
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 307 4523
imp 1481 4524
all 4525
all 4526
imp 4527 89
imp 1331 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
* 51 1435
s 4537
= 1419 4538
imp 4539 89
all 4540
imp 4541 89
* 1 4538
+ 4543 240
= 1517 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4542 4549
imp 4550 89
= 401 2159
imp 4552 89
all 4553
imp 4554 89
* 261 1519
s 4556
= 169 4557
imp 4558 89
all 4559
imp 4560 89
* 1 4557
+ 4562 17
= 1538 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4561 4568
imp 4569 89
* 1455 1519
s 4571
= 7 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 5
= 1538 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
s 3856
= 169 4586
imp 4587 89
all 4588
imp 4589 89
= 1500 3856
imp 4591 89
all 4592
imp 4593 89
imp 4594 1509
imp 4595 89
imp 4596 89
imp 1499 4597
imp 4598 89
imp 4599 1656
imp 4599 89
imp 4601 1705
imp 4602 89
imp 4600 4603
imp 4604 89
imp 307 4605
imp 4590 4606
all 4607
all 4608
imp 4609 89
imp 1475 4610
imp 4611 89
imp 4612 89
imp 1474 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4585 4627
imp 4570 4628
imp 4555 4629
all 4630
all 4631
all 4632
* 1333 1435
s 4634
= 239 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 127
= 1517 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 1481 1755
all 4649
all 4650
imp 4651 89
imp 1754 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4648 4661
imp 4662 89
imp 4663 89
imp 4633 4664
imp 4665 89
imp 4666 89
imp 4551 4667
imp 4668 89
imp 4669 89
imp 4536 4670
imp 4671 89
= 357 1538
imp 4673 89
all 4674
imp 4675 89
imp 515 1354
all 4677
all 4678
imp 4679 551
imp 4680 89
imp 4681 89
imp 372 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 2630
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 947 2926
all 4696
all 4697
imp 4698 1024
imp 4699 89
imp 4700 89
imp 372 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 2660
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 779 4715
imp 644 4716
all 4717
= 430 1477
imp 4719 89
all 4720
imp 4721 89
= 2686 3012
imp 4723 89
all 4724
imp 4725 89
= 59 1338
imp 4727 89
all 4728
imp 4729 89
imp 4730 2702
imp 2680 4731
imp 2694 4732
all 4733
* 51 1546
s 4735
= 1789 4736
imp 4737 89
all 4738
imp 4739 89
* 1 4736
+ 4741 1557
= 1338 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4740 4747
imp 4748 89
imp 4749 2757
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4749 2786
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 2872
imp 4760 4772
imp 2718 4773
imp 4734 4774
imp 4726 4775
imp 2058 4776
imp 1932 4777
imp 4722 4778
all 4779
all 4780
all 4781
all 4782
all 4783
imp 2429 4784
imp 2680 4785
imp 4718 4786
imp 4695 4787
imp 640 4788
imp 2589 4789
imp 4676 4790
imp 4672 4791
imp 2297 4792
imp 1902 4793
all 4794
all 4795
all 4796
all 4797
v n26
* 5 4799
s 4800
+ 4801 1
= 4802 383
imp 4803 89
all 4804
imp 4805 89
+ 388 4800
= 127 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4806 4812
imp 4813 89
imp 307 4814
imp 1165 4815
all 4816
all 4817
imp 4818 1184
imp 4819 89
imp 4820 89
imp 372 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 1397
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 307 4837
imp 3016 4838
all 4839
all 4840
imp 4841 89
imp 1331 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
= 1332 1427
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 1425 4855
imp 4856 89
= 401 3115
imp 4858 89
all 4859
imp 4860 89
= 2159 1447
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 1445 4866
imp 4867 89
= 2159 1463
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 1461 4873
imp 4874 89
s 4170
= 169 4876
imp 4877 89
all 4878
imp 4879 89
= 1500 4170
imp 4881 89
all 4882
imp 4883 89
imp 4884 1509
imp 4885 89
imp 4886 89
imp 1499 4887
imp 4888 89
imp 4889 1656
imp 4889 89
imp 4891 1705
imp 4892 89
imp 4890 4893
imp 4894 89
imp 307 4895
imp 4880 4896
all 4897
all 4898
imp 4899 89
imp 1475 4900
imp 4901 89
imp 4902 89
imp 1474 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4875 4917
imp 4868 4918
imp 4861 4919
all 4920
all 4921
all 4922
* 2687 377
s 4924
= 239 4925
imp 4926 89
all 4927
imp 4928 89
* 1 4925
+ 4930 127
= 1332 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4929 4936
imp 4937 89
imp 3016 1755
all 4939
all 4940
imp 4941 89
imp 1754 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4938 4951
imp 4952 89
imp 4953 89
imp 4923 4954
imp 4955 89
imp 4956 89
imp 4857 4957
imp 4958 89
imp 4959 89
imp 4850 4960
imp 4961 89
= 357 2159
imp 4963 89
all 4964
imp 4965 89
imp 515 2926
all 4967
all 4968
imp 4969 551
imp 4970 89
imp 4971 89
imp 372 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 2630
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 947 3406
all 4986
all 4987
imp 4988 1024
imp 4989 89
imp 4990 89
imp 372 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 2660
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 779 5005
imp 644 5006
all 5007
= 430 3012
imp 5009 89
all 5010
imp 5011 89
= 2686 3492
imp 5013 89
all 5014
imp 5015 89
= 59 1515
imp 5017 89
all 5018
imp 5019 89
imp 5020 2702
imp 2680 5021
imp 2694 5022
all 5023
= 1515 2726
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 2724 5029
imp 5030 89
imp 5031 2757
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5031 2786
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
imp 5053 2872
imp 5042 5054
imp 2718 5055
imp 5024 5056
imp 5016 5057
imp 2058 5058
imp 1932 5059
imp 5012 5060
all 5061
all 5062
all 5063
all 5064
all 5065
imp 2429 5066
imp 2680 5067
imp 5008 5068
imp 4985 5069
imp 640 5070
imp 2589 5071
imp 4966 5072
imp 4962 5073
imp 2297 5074
imp 1902 5075
all 5076
all 5077
all 5078
all 5079
all 5080
v n27
* 5 5082
s 5083
+ 5084 1
= 5085 383
imp 5086 89
all 5087
imp 5088 89
+ 388 5083
= 127 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5089 5095
imp 5096 89
imp 307 5097
imp 1165 5098
all 5099
all 5100
imp 5101 1184
imp 5102 89
imp 5103 89
imp 372 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 1397
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 307 5120
imp 3496 5121
all 5122
all 5123
imp 5124 89
imp 1331 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
= 401 1476
imp 5134 89
all 5135
imp 5136 89
s 4485
= 169 5138
imp 5139 89
all 5140
imp 5141 89
= 1500 4485
imp 5143 89
all 5144
imp 5145 89
imp 5146 1509
imp 5147 89
imp 5148 89
imp 1499 5149
imp 5150 89
imp 5151 1656
imp 5151 89
imp 5153 1705
imp 5154 89
imp 5152 5155
imp 5156 89
imp 307 5157
imp 5142 5158
all 5159
all 5160
imp 5161 89
imp 1475 5162
imp 5163 89
imp 5164 89
imp 1474 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 1470 5179
imp 1454 5180
imp 5137 5181
all 5182
all 5183
all 5184
* 1539 377
s 5186
= 239 5187
imp 5188 89
all 5189
imp 5190 89
* 1 5187
+ 5192 127
= 464 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5191 5198
imp 5199 89
imp 3496 1755
all 5201
all 5202
imp 5203 89
imp 1754 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5200 5213
imp 5214 89
imp 5215 89
imp 5185 5216
imp 5217 89
imp 5218 89
imp 1434 5219
imp 5220 89
imp 5221 89
imp 5133 5222
imp 5223 89
= 357 3115
imp 5225 89
all 5226
imp 5227 89
imp 515 3406
all 5229
all 5230
imp 5231 551
imp 5232 89
imp 5233 89
imp 372 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 2630
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 947 3872
all 5248
all 5249
imp 5250 1024
imp 5251 89
imp 5252 89
imp 372 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 2660
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 779 5267
imp 644 5268
all 5269
= 430 3492
imp 5271 89
all 5272
imp 5273 89
= 2686 1516
imp 5275 89
all 5276
imp 5277 89
= 59 3390
imp 5279 89
all 5280
imp 5281 89
imp 5282 2702
imp 2680 5283
imp 2694 5284
all 5285
imp 5286 2875
imp 5278 5287
imp 2058 5288
imp 1932 5289
imp 5274 5290
all 5291
all 5292
all 5293
all 5294
all 5295
imp 2429 5296
imp 2680 5297
imp 5270 5298
imp 5247 5299
imp 640 5300
imp 2589 5301
imp 5228 5302
imp 5224 5303
imp 2297 5304
imp 1902 5305
all 5306
all 5307
all 5308
all 5309
all 5310
all 5311
v n28
* 5 5313
s 5314
+ 5315 1
= 5316 383
imp 5317 89
all 5318
imp 5319 89
+ 388 5314
= 127 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5320 5326
imp 5327 89
imp 307 5328
imp 1165 5329
all 5330
all 5331
imp 5332 1184
imp 5333 89
imp 5334 89
imp 372 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 1397
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 307 5351
imp 3958 5352
all 5353
all 5354
imp 5355 89
imp 1331 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
s 4799
= 169 5365
imp 5366 89
all 5367
imp 5368 89
= 1500 4799
imp 5370 89
all 5371
imp 5372 89
imp 5373 1509
imp 5374 89
imp 5375 89
imp 1499 5376
imp 5377 89
imp 5378 1656
imp 5378 89
imp 5380 1705
imp 5381 89
imp 5379 5382
imp 5383 89
imp 307 5384
imp 5369 5385
all 5386
all 5387
imp 5388 89
imp 1475 5389
imp 5390 89
imp 5391 89
imp 1474 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 1470 5406
imp 1454 5407
imp 1439 5408
all 5409
all 5410
all 5411
imp 3958 1755
all 5413
all 5414
imp 5415 89
imp 1754 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 1753 5425
imp 5426 89
imp 5427 89
imp 5412 5428
imp 5429 89
imp 5430 89
imp 1434 5431
imp 5432 89
imp 5433 89
imp 5364 5434
imp 5435 89
= 357 1476
imp 5437 89
all 5438
imp 5439 89
imp 515 3872
all 5441
all 5442
imp 5443 551
imp 5444 89
imp 5445 89
imp 372 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 2630
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 947 4186
all 5460
all 5461
imp 5462 1024
imp 5463 89
imp 5464 89
imp 372 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 2660
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 779 5479
imp 644 5480
all 5481
= 2686 4272
imp 5483 89
all 5484
imp 5485 89
= 59 3856
imp 5487 89
all 5488
imp 5489 89
imp 5490 2702
imp 2680 5491
imp 2694 5492
all 5493
imp 5494 2875
imp 5486 5495
imp 2058 5496
imp 1932 5497
imp 2684 5498
all 5499
all 5500
all 5501
all 5502
all 5503
imp 2429 5504
imp 2680 5505
imp 5482 5506
imp 5459 5507
imp 640 5508
imp 2589 5509
imp 5440 5510
imp 5436 5511
imp 2297 5512
imp 1902 5513
all 5514
all 5515
all 5516
all 5517
all 5518
all 5519
all 5520
v n29
* 5 5522
s 5523
+ 5524 1
= 5525 383
imp 5526 89
all 5527
imp 5528 89
+ 388 5523
= 127 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 307 5537
imp 1165 5538
all 5539
all 5540
imp 5541 1184
imp 5542 89
imp 5543 89
imp 372 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 1397
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 307 5560
imp 1337 5561
all 5562
all 5563
imp 5564 89
imp 1331 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 1777
imp 5574 89
= 357 1546
imp 5576 89
all 5577
imp 5578 89
imp 515 4186
all 5580
all 5581
imp 5582 551
imp 5583 89
imp 5584 89
imp 372 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 2630
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 947 4501
all 5599
all 5600
imp 5601 1024
imp 5602 89
imp 5603 89
imp 372 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 2660
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 779 5618
imp 644 5619
all 5620
imp 5621 2887
imp 5598 5622
imp 640 5623
imp 2589 5624
imp 5579 5625
imp 5575 5626
imp 2297 5627
imp 1902 5628
all 5629
all 5630
all 5631
all 5632
all 5633
all 5634
all 5635
all 5636
hyp
spec 2904 986 5638
spec 5637 516 5639
spec 5521 464 5640
spec 5312 377 5641
spec 5081 240 5642
spec 4798 127 5643
spec 4484 112 5644
spec 4164 17 5645
spec 3850 5 5646
spec 3384 1 5647
mp 1902 5648 5638
mp 2297 5649 5638
gen 5650
gen 5651
gen 5652
gen 5653
gen 5654
gen 5655
gen 5656
gen 5657
gen 5658
gen 5659
intro 5660
intro 5661
intro 5662
imp 1277 4062
all 5664
all 5665
+ 377 51
s 5667
+ 5668 1
= 5669 1283
imp 5670 89
all 5671
imp 5672 89
+ 1288 5667
= 17 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
imp 5681 89
imp 5666 5682
imp 5683 89
imp 5684 89
imp 372 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
= 17 51
imp 5694 89
imp 720 5695
imp 5696 89
imp 5697 89
imp 5693 5698
imp 5699 89
* 1234 986
= 169 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 4062
all 5706
all 5707
* 516 464
s 5709
* 5710 5
s 5711
= 1858 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 1856
= 17 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
imp 5725 89
imp 5708 5726
imp 5727 89
imp 5728 89
imp 372 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 1885
imp 5738 89
* 240 127
= 5740 5740
= 2059 377
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
= 7 516
imp 5747 89
all 5748
imp 5749 89
imp 4709 2045
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5750 5756
imp 644 5757
all 5758
= 169 1517
imp 5760 89
all 5761
imp 5762 89
imp 5763 1354
all 5764
all 5765
* 1487 5
s 5767
= 401 5768
imp 5769 89
all 5770
imp 5771 89
* 1 5768
+ 5773 112
= 17 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5772 5779
imp 5780 89
imp 5781 89
imp 5766 5782
imp 5783 89
imp 5784 89
imp 372 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 1994
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
= 430 464
imp 5799 89
all 5800
imp 5801 89
= 357 986
imp 5803 89
all 5804
imp 5805 89
= 59 1234
imp 5807 89
all 5808
imp 5809 89
= 1 986
imp 1492 5811
imp 5810 5812
all 5813
imp 5814 89
imp 5806 5815
imp 5816 89
= 430 516
imp 5818 89
all 5819
imp 5820 89
= 169 1332
imp 5822 89
all 5823
imp 5824 89
imp 5825 2926
all 5826
all 5827
* 4002 5
s 5829
= 401 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 112
= 17 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
imp 5843 89
imp 5828 5844
imp 5845 89
imp 5846 89
imp 372 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 2045
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
= 7 986
imp 5861 89
all 5862
imp 5863 89
* 1517 5
+ 17 5865
+ 51 3259
= 5866 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 4999 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5864 5881
imp 644 5882
all 5883
* 986 1
= 5885 464
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
= 2071 2071
= 2059 2712
imp 5892 89
all 5893
imp 5894 89
* 5709 1
= 5896 2712
imp 5897 89
all 5898
imp 5899 89
imp 5895 5900
* 1435 1234
= 169 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 1354
all 5907
all 5908
+ 240 51
s 5910
+ 5911 1
= 5912 2772
imp 5913 89
all 5914
imp 5915 89
+ 2777 5910
= 17 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
imp 5924 89
imp 5909 5925
imp 5926 89
imp 5927 89
imp 372 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
= 169 1234
imp 5937 89
all 5938
imp 5939 89
imp 5940 1354
all 5941
all 5942
= 2126 2743
imp 5944 89
all 5945
imp 5946 89
+ 2748 2124
= 17 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5947 5953
imp 5954 89
imp 5955 89
imp 5943 5956
imp 5957 89
imp 5958 89
imp 372 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 2842 1218
imp 3249 2845
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 3343
imp 5974 89
imp 5975 89
imp 5968 5976
imp 5977 89
imp 5978 89
imp 3235 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 3293 2253
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 3324
imp 5990 89
imp 5991 89
imp 2237 5992
imp 5993 89
imp 5994 89
imp 3279 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 104
imp 5984 6001
all 6002
all 6003
imp 644 6004
imp 834 6005
imp 5967 6006
imp 5936 6007
imp 5901 6008
imp 5891 6009
imp 5890 6010
imp 5802 6011
imp 5884 6012
imp 5860 6013
imp 5821 6014
imp 5817 6015
imp 2297 6016
= 59 1435
imp 6018 89
all 6019
imp 6020 89
= 1 1234
imp 1492 6022
imp 6021 6023
all 6024
imp 6025 89
imp 1783 6026
imp 6027 89
= 430 986
imp 6029 89
all 6030
imp 6031 89
= 169 1519
imp 6033 89
all 6034
imp 6035 89
imp 6036 3406
all 6037
all 6038
* 4320 5
s 6040
= 401 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 112
= 17 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
imp 6054 89
imp 6039 6055
imp 6056 89
imp 6057 89
imp 372 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 5875
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
= 7 1234
imp 6072 89
all 6073
imp 6074 89
* 1332 5
+ 17 6076
+ 51 3724
= 6077 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 5261 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6075 6092
imp 644 6093
all 6094
= 1985 516
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
= 2712 2712
= 5885 5709
imp 6102 89
all 6103
imp 6104 89
* 2769 1
= 6106 5709
imp 6107 89
all 6108
imp 6109 89
imp 6105 6110
* 1517 1435
= 169 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 2926
all 6117
all 6118
s 5701
* 6120 5
s 6121
= 1858 6122
imp 6123 89
all 6124
imp 6125 89
* 1 6122
+ 6127 1856
= 17 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
imp 6135 89
imp 6119 6136
imp 6137 89
imp 6138 89
imp 372 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 1936 2926
all 6148
all 6149
= 2126 1957
imp 6151 89
all 6152
imp 6153 89
+ 1962 2124
= 17 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6154 6160
imp 6161 89
imp 6162 89
imp 6150 6163
imp 6164 89
imp 6165 89
imp 372 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 3758 2253
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 3789
imp 6180 89
imp 6181 89
imp 2237 6182
imp 6183 89
imp 6184 89
imp 3744 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 104
imp 3743 6191
all 6192
all 6193
imp 644 6194
imp 640 6195
imp 6174 6196
imp 6147 6197
imp 6111 6198
imp 6101 6199
imp 6100 6200
imp 5821 6201
imp 6095 6202
imp 6071 6203
imp 6032 6204
imp 6028 6205
imp 2297 6206
all 6207
= 59 1517
imp 6209 89
all 6210
imp 6211 89
= 1 1435
imp 1492 6213
imp 6212 6214
all 6215
imp 6216 89
imp 2213 6217
imp 6218 89
= 430 1234
imp 6220 89
all 6221
imp 6222 89
= 169 1538
imp 6224 89
all 6225
imp 6226 89
imp 6227 3872
all 6228
all 6229
* 1333 5
s 6231
= 401 6232
imp 6233 89
all 6234
imp 6235 89
* 1 6232
+ 6237 112
= 17 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6236 6243
imp 6244 89
imp 6245 89
imp 6230 6246
imp 6247 89
imp 6248 89
imp 372 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 6086
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
= 7 1435
imp 6263 89
all 6264
imp 6265 89
* 1519 5
+ 17 6267
* 1519 1
+ 51 6269
= 6268 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 5473 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6266 6284
imp 644 6285
all 6286
= 2036 986
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
* 516 17
= 5709 6293
= 1985 2769
imp 6295 89
all 6296
imp 6297 89
* 5701 1
= 6299 2769
imp 6300 89
all 6301
imp 6302 89
imp 6298 6303
* 1332 1517
= 169 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 3406
all 6310
all 6311
s 5902
* 6313 5
s 6314
= 1858 6315
imp 6316 89
all 6317
imp 6318 89
* 1 6315
+ 6320 1856
= 17 6321
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 6319 6326
imp 6327 89
imp 6328 89
imp 6312 6329
imp 6330 89
imp 6331 89
imp 372 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 5231 2139
imp 6341 89
imp 6342 89
imp 372 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
+ 1519 1
= 6352 51
imp 6353 89
all 6354
imp 6355 89
imp 6356 1218
imp 1165 4062
all 6358
all 6359
imp 6360 2191
imp 6361 89
imp 6362 89
imp 372 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 2204
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
= 6269 5
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 2214 6381
imp 4363 6382
imp 6383 89
imp 6376 6384
imp 6385 89
imp 6386 89
imp 2158 6387
imp 6388 89
imp 6389 89
imp 6357 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6356 2234
imp 4377 2253
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 2259 6381
imp 4363 6402
imp 6403 89
imp 6401 6404
imp 6405 89
imp 6406 89
imp 2237 6407
imp 6408 89
imp 6409 89
imp 6396 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 104
imp 6395 6416
all 6417
all 6418
imp 644 6419
imp 640 6420
imp 6351 6421
imp 6340 6422
imp 6304 6423
imp 6294 6424
imp 6292 6425
imp 6032 6426
imp 6287 6427
imp 6262 6428
imp 6223 6429
imp 6219 6430
imp 2297 6431
all 6432
all 6433
= 59 1332
imp 6435 89
all 6436
imp 6437 89
= 1 1517
imp 1492 6439
imp 6438 6440
all 6441
imp 6442 89
imp 3258 6443
imp 6444 89
= 430 1435
imp 6446 89
all 6447
imp 6448 89
= 169 2159
imp 6450 89
all 6451
imp 6452 89
imp 6453 4186
all 6454
all 6455
* 2687 5
s 6457
= 401 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 112
= 17 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
imp 6471 89
imp 6456 6472
imp 6473 89
imp 6474 89
imp 372 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 6278
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
= 7 1517
imp 6489 89
all 6490
imp 6491 89
* 1538 5
+ 17 6493
* 1538 1
+ 51 6495
= 6494 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 5612 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6492 6510
imp 644 6511
all 6512
= 3259 1234
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
* 986 17
= 112 6519
= 2036 127
imp 6521 89
all 6522
imp 6523 89
* 5902 1
= 6525 127
imp 6526 89
all 6527
imp 6528 89
imp 6524 6529
imp 3875 2109
imp 6531 89
imp 6532 89
imp 372 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 5443 2139
imp 6542 89
imp 6543 89
imp 372 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
+ 1538 1
= 6553 51
imp 6554 89
all 6555
imp 6556 89
imp 6557 1218
imp 1357 2191
imp 6559 89
imp 6560 89
imp 372 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 2204
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
= 6495 5
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 2214 6579
imp 4676 6580
imp 6581 89
imp 6574 6582
imp 6583 89
imp 6584 89
imp 2158 6585
imp 6586 89
imp 6587 89
imp 6558 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6557 2234
imp 4690 2253
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 2259 6579
imp 4676 6600
imp 6601 89
imp 6599 6602
imp 6603 89
imp 6604 89
imp 2237 6605
imp 6606 89
imp 6607 89
imp 6594 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 104
imp 6593 6614
all 6615
all 6616
imp 644 6617
imp 640 6618
imp 6552 6619
imp 6541 6620
imp 6530 6621
imp 6520 6622
imp 6518 6623
imp 6223 6624
imp 6513 6625
imp 6488 6626
imp 6449 6627
imp 6445 6628
imp 2297 6629
all 6630
all 6631
all 6632
= 59 1519
imp 6634 89
all 6635
imp 6636 89
= 1 1332
imp 1492 6638
imp 6637 6639
all 6640
imp 6641 89
imp 3723 6642
imp 6643 89
= 430 1517
imp 6645 89
all 6646
imp 6647 89
= 169 3115
imp 6649 89
all 6650
imp 6651 89
imp 6652 4501
all 6653
all 6654
* 1539 5
s 6656
= 401 6657
imp 6658 89
all 6659
imp 6660 89
* 1 6657
+ 6662 112
= 17 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6661 6668
imp 6669 89
imp 6670 89
imp 6655 6671
imp 6672 89
imp 6673 89
imp 372 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 6504
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
= 7 1332
imp 6688 89
all 6689
imp 6690 89
imp 947 4815
all 6692
all 6693
imp 6694 1024
imp 6695 89
imp 6696 89
imp 372 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
* 2159 5
+ 17 6706
* 2159 1
+ 51 6708
= 6707 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6705 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6691 6723
imp 644 6724
all 6725
= 3724 240
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
= 3259 127
imp 6732 89
all 6733
imp 6734 89
* 1517 240
* 6736 1
= 6737 127
imp 6738 89
all 6739
imp 6740 89
imp 6735 6741
imp 4189 2109
imp 6743 89
imp 6744 89
imp 372 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 5582 2139
imp 6754 89
imp 6755 89
imp 372 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
+ 2159 1
= 6765 51
imp 6766 89
all 6767
imp 6768 89
imp 6769 1218
imp 2929 2191
imp 6771 89
imp 6772 89
imp 372 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 2204
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
= 6708 5
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 2214 6791
imp 4966 6792
imp 6793 89
imp 6786 6794
imp 6795 89
imp 6796 89
imp 2158 6797
imp 6798 89
imp 6799 89
imp 6770 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6769 2234
imp 4980 2253
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 2259 6791
imp 4966 6812
imp 6813 89
imp 6811 6814
imp 6815 89
imp 6816 89
imp 2237 6817
imp 6818 89
imp 6819 89
imp 6806 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 104
imp 6805 6826
all 6827
all 6828
imp 644 6829
imp 640 6830
imp 6764 6831
imp 6753 6832
imp 6742 6833
imp 2065 6834
imp 6731 6835
imp 2058 6836
imp 6726 6837
imp 6687 6838
imp 6648 6839
imp 6644 6840
imp 2297 6841
all 6842
all 6843
all 6844
all 6845
= 1 1519
imp 1492 6847
imp 2698 6848
all 6849
imp 6850 89
imp 4363 6851
imp 6852 89
imp 1936 4815
all 6854
all 6855
imp 6856 1971
imp 6857 89
imp 6858 89
imp 372 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 6717
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 947 5098
all 6873
all 6874
imp 6875 1024
imp 6876 89
imp 6877 89
imp 372 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
* 3115 5
+ 17 6887
* 3115 1
+ 51 6889
= 6888 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6886 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 2003 6904
imp 644 6905
all 6906
= 6269 240
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 4504 2109
imp 6913 89
imp 6914 89
imp 372 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 515 4501
all 6924
all 6925
imp 6926 2139
imp 6927 89
imp 6928 89
imp 372 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
+ 3115 1
= 6938 51
imp 6939 89
all 6940
imp 6941 89
imp 6942 1218
imp 3409 2191
imp 6944 89
imp 6945 89
imp 372 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 2204
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
= 6889 5
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 2214 6964
imp 5228 6965
imp 6966 89
imp 6959 6967
imp 6968 89
imp 6969 89
imp 2158 6970
imp 6971 89
imp 6972 89
imp 6943 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6942 2234
imp 5242 2253
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 2259 6964
imp 5228 6985
imp 6986 89
imp 6984 6987
imp 6988 89
imp 6989 89
imp 2237 6990
imp 6991 89
imp 6992 89
imp 6979 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 104
imp 6978 6999
all 7000
all 7001
imp 644 7002
imp 640 7003
imp 6937 7004
imp 6923 7005
imp 2077 7006
imp 2065 7007
imp 6912 7008
imp 2058 7009
imp 6907 7010
imp 6872 7011
imp 1932 7012
imp 6853 7013
imp 2297 7014
all 7015
all 7016
all 7017
all 7018
all 7019
= 1 1538
imp 1492 7021
imp 3177 7022
all 7023
imp 7024 89
imp 4676 7025
imp 7026 89
imp 1982 6898
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
* 1476 5
+ 17 7033
* 1476 1
+ 51 7035
= 7034 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 2033 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 2003 7050
imp 644 7051
all 7052
= 6495 240
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
+ 1476 1
= 7059 51
imp 7060 89
all 7061
imp 7062 89
imp 7063 1218
imp 3875 2191
imp 7065 89
imp 7066 89
imp 372 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 2204
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
= 7035 5
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 2214 7085
imp 5440 7086
imp 7087 89
imp 7080 7088
imp 7089 89
imp 7090 89
imp 2158 7091
imp 7092 89
imp 7093 89
imp 7064 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7063 2234
imp 5454 2253
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 2259 7085
imp 5440 7106
imp 7107 89
imp 7105 7108
imp 7109 89
imp 7110 89
imp 2237 7111
imp 7112 89
imp 7113 89
imp 7100 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 104
imp 7099 7120
all 7121
all 7122
imp 644 7123
imp 640 7124
imp 2150 7125
imp 2120 7126
imp 2077 7127
imp 2065 7128
imp 7058 7129
imp 2058 7130
imp 7053 7131
imp 7032 7132
imp 1932 7133
imp 7027 7134
imp 2297 7135
all 7136
all 7137
all 7138
all 7139
all 7140
all 7141
spec 2305 464 5638
spec 7142 1519 7143
spec 7020 377 7144
spec 6846 240 7145
spec 6633 5740 7146
spec 6434 127 7147
spec 6208 5 7148
spec 6017 112 7149
mp 2297 7150 5638
mp 1928 7151 5638
mp 5802 7152 5638
mp 5798 7153 5638
mp 5759 7154 5638
= 430 356
imp 7156 89
all 7157
imp 7158 89
imp 2673 644
imp 7159 7160
imp 108 644
imp 640 7162
all 7163
spec 125 51 5638
spec 7164 356 7165
spec 7161 240 7166
spec 102 51 5638
mp 7159 7167 7168
= 59 464
imp 7170 89
all 7171
imp 7172 89
= 1 377
imp 1492 7174
imp 7173 7175
all 7176
imp 7177 89
imp 2481 7178
mp 2481 5638 5638
intro 7180
intro 7181
mp 7179 5638 7182
intro 7183
dne 7184
mp 2481 7169 7185
mp 1932 7155 7186
mp 5746 7187 5638
refl 5740
law 7189
mp 5741 7188 7190
mp 2718 7191 5638
mp 5737 7192 5638
mp 5693 7193 5638
mp 640 7194 5638
mp 720 7195 5638
mp 2825 5638 7196
imp 3335 3313
all 7198
all 7199
refl 1
law 7201
subst 2674 1 51 5638 7202
= 51 0
imp 7204 1218
= 64 51
imp 7206 89
imp 3249 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7204 89
imp 7213 3264
imp 3258 7214
imp 7215 89
imp 7212 7216
imp 7217 89
imp 7218 89
imp 7205 7219
imp 7220 89
imp 7221 89
imp 3235 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 6001
all 7228
all 7229
refl 17
law 7231
subst 2583 17 51 5638 7232
imp 3335 6001
all 7234
all 7235
spec 2581 464 5638
spec 7236 51 7237
subst 7230 51 17 7233 7238
subst 7200 51 1 7203 7239
mp 2869 7197 7240
intro 7241
intro 7242
mp 426 5638 5638
intro 7244
intro 7245
mp 1883 5638 7246
intro 7247
dne 7248
mp 426 7243 7249
intro 7250
mp 640 5638 5638
intro 7252
intro 7253
mp 1883 5638 7254
intro 7255
dne 7256
mp 640 7251 7257
intro 7258
mp 1884 5638 5638
intro 7260
intro 7261
mp 5738 5638 7262
intro 7263
dne 7264
mp 1884 7259 7265
intro 7266
mp 5737 5638 5638
intro 7268
intro 7269
mp 5738 5638 7270
intro 7271
dne 7272
mp 5737 7267 7273
intro 7274
= 430 2071
imp 7276 89
all 7277
imp 7278 89
= 1435 1330
imp 7280 4528
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
+ 1487 1
= 7289 4538
imp 7290 89
all 7291
imp 7292 89
+ 4543 1234
= 1517 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7293 7299
imp 7300 89
= 4222 4635
imp 7302 89
all 7303
imp 7304 89
+ 4640 986
= 1517 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
imp 4165 4652
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7313 7322
imp 7323 89
imp 7324 89
imp 4633 7325
imp 7326 89
imp 7327 89
imp 7301 7328
imp 7329 89
imp 7330 89
imp 7288 7331
imp 7332 89
= 1517 1330
imp 7334 4842
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
+ 4002 1
* 51 1517
s 7344
= 7343 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 1435
= 1332 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
* 261 1538
s 7359
= 169 7360
imp 7361 89
all 7362
imp 7363 89
* 1 7360
+ 7365 17
= 2159 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7364 7371
imp 7372 89
* 1455 1538
s 7374
= 7 7375
imp 7376 89
all 7377
imp 7378 89
* 1 7375
+ 7380 5
= 2159 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7379 7386
imp 7387 89
imp 7388 4917
imp 7373 7389
imp 4861 7390
all 7391
all 7392
all 7393
* 2687 1517
s 7395
= 7289 7396
imp 7397 89
all 7398
imp 7399 89
* 1 7396
+ 7401 1234
= 1332 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7400 7407
imp 7408 89
imp 7280 4942
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7409 7418
imp 7419 89
imp 7420 89
imp 7394 7421
imp 7422 89
imp 7423 89
imp 7358 7424
imp 7425 89
imp 7426 89
imp 7342 7427
imp 7428 89
= 430 2712
imp 7430 89
all 7431
imp 7432 89
s 2712
+ 7434 1
= 7435 1539
imp 7436 89
all 7437
imp 7438 89
+ 377 1807
* 7440 7440
+ 7441 377
s 7442
+ 7443 1
= 7444 6122
imp 7445 89
all 7446
imp 7447 89
+ 6127 7442
= 17 7449
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7448 7454
imp 7455 89
imp 7456 89
imp 3207 7457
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
imp 834 1492
imp 7469 89
imp 7470 89
imp 5936 7471
imp 7472 89
imp 7468 7473
imp 7439 7474
imp 7433 7475
imp 4966 7476
imp 7429 7477
imp 1902 7478
= 1332 1330
imp 7480 5125
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
+ 4320 1
* 51 1332
s 7490
= 7489 7491
imp 7492 89
all 7493
imp 7494 89
* 1 7491
+ 7496 1517
= 1519 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7495 7502
imp 7503 89
* 261 2159
s 7505
= 169 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 17
= 3115 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
* 1455 2159
s 7520
= 7 7521
imp 7522 89
all 7523
imp 7524 89
* 1 7521
+ 7526 5
= 3115 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7525 7532
imp 7533 89
imp 7534 5179
imp 7519 7535
imp 5137 7536
all 7537
all 7538
all 7539
* 1539 1332
s 7541
= 7343 7542
imp 7543 89
all 7544
imp 7545 89
* 1 7542
+ 7547 1435
= 1519 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7546 7553
imp 7554 89
imp 7334 5204
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7555 7564
imp 7565 89
imp 7566 89
imp 7540 7567
imp 7568 89
imp 7569 89
imp 7504 7570
imp 7571 89
imp 7572 89
imp 7488 7573
imp 7574 89
= 430 5709
imp 7576 89
all 7577
imp 7578 89
+ 5710 1
= 7580 3645
imp 7581 89
all 7582
imp 7583 89
= 1812 6315
imp 7585 89
all 7586
imp 7587 89
+ 6320 1810
= 17 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
imp 7596 89
imp 3672 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 6147 1885
imp 7609 89
imp 7608 7610
imp 7584 7611
imp 7579 7612
imp 5228 7613
imp 7575 7614
imp 1902 7615
all 7616
= 1519 1330
imp 7618 5356
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
+ 1333 1
= 7627 2720
imp 7628 89
all 7629
imp 7630 89
+ 2725 1332
= 1538 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7631 7637
imp 7638 89
= 401 1546
imp 7640 89
all 7641
imp 7642 89
* 261 3115
s 7644
= 169 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 17
= 1476 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
* 1455 3115
s 7659
= 7 7660
imp 7661 89
all 7662
imp 7663 89
* 1 7660
+ 7665 5
= 1476 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7664 7671
imp 7672 89
imp 7673 5406
imp 7658 7674
imp 7643 7675
all 7676
all 7677
all 7678
* 3645 1519
s 7680
= 7489 7681
imp 7682 89
all 7683
imp 7684 89
* 1 7681
+ 7686 1517
= 1538 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7685 7692
imp 7693 89
imp 7480 5416
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7694 7703
imp 7704 89
imp 7705 89
imp 7679 7706
imp 7707 89
imp 7708 89
imp 7639 7709
imp 7710 89
imp 7711 89
imp 7626 7712
imp 7713 89
= 401 4090
imp 7715 89
all 7716
imp 7717 89
imp 4117 1825
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 5231 1871
imp 7730 89
imp 7731 89
imp 372 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 1885
imp 7741 89
imp 7729 7742
imp 7718 7743
imp 834 7744
imp 5440 7745
imp 7714 7746
imp 1902 7747
all 7748
all 7749
= 1538 1330
imp 4276 5561
all 7752
all 7753
imp 7754 89
imp 7751 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
+ 2687 1
= 7764 3194
imp 7765 89
all 7766
imp 7767 89
+ 3199 1519
= 2159 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7768 7774
imp 7775 89
= 401 1338
imp 7777 89
all 7778
imp 7779 89
* 261 1476
s 7781
= 169 7782
imp 7783 89
all 7784
imp 7785 89
* 1 7782
+ 7787 17
= 1546 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7786 7793
imp 7794 89
* 1455 1476
s 7796
= 7 7797
imp 7798 89
all 7799
imp 7800 89
* 1 7797
+ 7802 5
= 1546 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7801 7808
imp 7809 89
s 5082
= 169 7811
imp 7812 89
all 7813
imp 7814 89
= 1500 5082
imp 7816 89
all 7817
imp 7818 89
imp 7819 1509
imp 7820 89
imp 7821 89
imp 1499 7822
imp 7823 89
imp 7824 1656
imp 7824 89
imp 7826 1705
imp 7827 89
imp 7825 7828
imp 7829 89
imp 307 7830
imp 7815 7831
all 7832
all 7833
imp 7834 89
imp 1475 7835
imp 7836 89
imp 7837 89
imp 1474 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7810 7852
imp 7795 7853
imp 7780 7854
all 7855
all 7856
all 7857
* 4090 1538
s 7859
= 239 7860
imp 7861 89
all 7862
imp 7863 89
* 1 7860
+ 7865 127
= 2159 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7864 7871
imp 7872 89
imp 4276 1755
all 7874
all 7875
imp 7876 89
imp 1754 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7873 7886
imp 7887 89
imp 7888 89
imp 7858 7889
imp 7890 89
imp 7891 89
imp 7776 7892
imp 7893 89
imp 7894 89
imp 7763 7895
imp 7896 89
= 401 1477
imp 7898 89
all 7899
imp 7900 89
imp 4436 1825
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 5443 1871
imp 7913 89
imp 7914 89
imp 372 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 1885
imp 7924 89
imp 7912 7925
imp 7901 7926
imp 834 7927
imp 5579 7928
imp 7897 7929
imp 1902 7930
all 7931
all 7932
all 7933
v n30
* 5 7935
s 7936
+ 7937 1
= 7938 383
imp 7939 89
all 7940
imp 7941 89
+ 388 7936
= 127 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7942 7948
imp 7949 89
imp 307 7950
imp 1165 7951
all 7952
all 7953
imp 7954 1184
imp 7955 89
imp 7956 89
imp 372 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 1397
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 307 7973
imp 4590 7974
all 7975
all 7976
imp 7977 89
imp 1331 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
= 1419 3659
imp 7987 89
all 7988
imp 7989 89
+ 3664 240
= 3115 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7990 7996
imp 7997 89
= 401 1515
imp 7999 89
all 8000
imp 8001 89
* 261 1546
s 8003
= 169 8004
imp 8005 89
all 8006
imp 8007 89
* 1 8004
+ 8009 17
= 1338 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8008 8015
imp 8016 89
* 1455 1546
s 8018
= 7 8019
imp 8020 89
all 8021
imp 8022 89
* 1 8019
+ 8024 5
= 1338 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8023 8030
imp 8031 89
s 5313
= 169 8033
imp 8034 89
all 8035
imp 8036 89
= 1500 5313
imp 8038 89
all 8039
imp 8040 89
imp 8041 1509
imp 8042 89
imp 8043 89
imp 1499 8044
imp 8045 89
imp 8046 1656
imp 8046 89
imp 8048 1705
imp 8049 89
imp 8047 8050
imp 8051 89
imp 307 8052
imp 8037 8053
all 8054
all 8055
imp 8056 89
imp 1475 8057
imp 8058 89
imp 8059 89
imp 1474 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8032 8074
imp 8017 8075
imp 8002 8076
all 8077
all 8078
all 8079
* 1477 2159
s 8081
= 239 8082
imp 8083 89
all 8084
imp 8085 89
* 1 8082
+ 8087 127
= 3115 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8086 8093
imp 8094 89
imp 4590 1755
all 8096
all 8097
imp 8098 89
imp 1754 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 8095 8108
imp 8109 89
imp 8110 89
imp 8080 8111
imp 8112 89
imp 8113 89
imp 7998 8114
imp 8115 89
imp 8116 89
imp 7986 8117
imp 8118 89
= 357 1338
imp 8120 89
all 8121
imp 8122 89
= 401 3012
imp 8124 89
all 8125
imp 8126 89
imp 4749 1825
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 5582 1871
imp 8139 89
imp 8140 89
imp 372 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 1885
imp 8150 89
imp 8138 8151
imp 8127 8152
imp 834 8153
imp 8123 8154
imp 8119 8155
imp 1902 8156
all 8157
all 8158
all 8159
all 8160
v n31
* 5 8162
s 8163
+ 8164 1
= 8165 383
imp 8166 89
all 8167
imp 8168 89
+ 388 8163
= 127 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8169 8175
imp 8176 89
imp 307 8177
imp 1165 8178
all 8179
all 8180
imp 8181 1184
imp 8182 89
imp 8183 89
imp 372 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 1397
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 307 8200
imp 4880 8201
all 8202
all 8203
imp 8204 89
imp 1331 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
= 1476 1427
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 1425 8218
imp 8219 89
= 401 3390
imp 8221 89
all 8222
imp 8223 89
= 1515 1447
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 1445 8229
imp 8230 89
= 1515 1463
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 1461 8236
imp 8237 89
s 5522
= 169 8239
imp 8240 89
all 8241
imp 8242 89
= 1500 5522
imp 8244 89
all 8245
imp 8246 89
imp 8247 1509
imp 8248 89
imp 8249 89
imp 1499 8250
imp 8251 89
imp 8252 1656
imp 8252 89
imp 8254 1705
imp 8255 89
imp 8253 8256
imp 8257 89
imp 307 8258
imp 8243 8259
all 8260
all 8261
imp 8262 89
imp 1475 8263
imp 8264 89
imp 8265 89
imp 1474 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8238 8280
imp 8231 8281
imp 8224 8282
all 8283
all 8284
all 8285
* 3012 377
s 8287
= 239 8288
imp 8289 89
all 8290
imp 8291 89
* 1 8288
+ 8293 127
= 1476 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 8292 8299
imp 8300 89
imp 4880 1755
all 8302
all 8303
imp 8304 89
imp 1754 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8301 8314
imp 8315 89
imp 8316 89
imp 8286 8317
imp 8318 89
imp 8319 89
imp 8220 8320
imp 8321 89
imp 8322 89
imp 8213 8323
imp 8324 89
= 357 1515
imp 8326 89
all 8327
imp 8328 89
= 401 3492
imp 8330 89
all 8331
imp 8332 89
= 1515 1797
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 1795 8338
imp 8339 89
imp 8340 1825
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 6926 1871
imp 8352 89
imp 8353 89
imp 372 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8362 1885
imp 8363 89
imp 8351 8364
imp 8333 8365
imp 834 8366
imp 8329 8367
imp 8325 8368
imp 1902 8369
all 8370
all 8371
all 8372
all 8373
all 8374
v n32
* 5 8376
s 8377
+ 8378 1
= 8379 383
imp 8380 89
all 8381
imp 8382 89
+ 388 8377
= 127 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8383 8389
imp 8390 89
imp 307 8391
imp 1165 8392
all 8393
all 8394
imp 8395 1184
imp 8396 89
imp 8397 89
imp 372 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8406 1397
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 307 8414
imp 5142 8415
all 8416
all 8417
imp 8418 89
imp 1331 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
= 401 3856
imp 8428 89
all 8429
imp 8430 89
s 7935
= 169 8432
imp 8433 89
all 8434
imp 8435 89
= 1500 7935
imp 8437 89
all 8438
imp 8439 89
imp 8440 1509
imp 8441 89
imp 8442 89
imp 1499 8443
imp 8444 89
imp 8445 1656
imp 8445 89
imp 8447 1705
imp 8448 89
imp 8446 8449
imp 8450 89
imp 307 8451
imp 8436 8452
all 8453
all 8454
imp 8455 89
imp 1475 8456
imp 8457 89
imp 8458 89
imp 1474 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 1470 8473
imp 1454 8474
imp 8431 8475
all 8476
all 8477
all 8478
* 3492 377
s 8480
= 239 8481
imp 8482 89
all 8483
imp 8484 89
* 1 8481
+ 8486 127
= 464 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8485 8492
imp 8493 89
imp 5142 1755
all 8495
all 8496
imp 8497 89
imp 1754 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8494 8507
imp 8508 89
imp 8509 89
imp 8479 8510
imp 8511 89
imp 8512 89
imp 1434 8513
imp 8514 89
imp 8515 89
imp 8427 8516
imp 8517 89
= 357 3390
imp 8519 89
all 8520
imp 8521 89
= 401 1516
imp 8523 89
all 8524
imp 8525 89
imp 515 4815
all 8527
all 8528
imp 8529 1871
imp 8530 89
imp 8531 89
imp 372 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 1885
imp 8541 89
imp 1836 8542
imp 8526 8543
imp 834 8544
imp 8522 8545
imp 8518 8546
imp 1902 8547
all 8548
all 8549
all 8550
all 8551
all 8552
all 8553
v n33
* 5 8555
s 8556
+ 8557 1
= 8558 383
imp 8559 89
all 8560
imp 8561 89
+ 388 8556
= 127 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8562 8568
imp 8569 89
imp 307 8570
imp 1165 8571
all 8572
all 8573
imp 8574 1184
imp 8575 89
imp 8576 89
imp 372 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 1397
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 307 8593
imp 5369 8594
all 8595
all 8596
imp 8597 89
imp 1331 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
s 8162
= 169 8607
imp 8608 89
all 8609
imp 8610 89
= 1500 8162
imp 8612 89
all 8613
imp 8614 89
imp 8615 1509
imp 8616 89
imp 8617 89
imp 1499 8618
imp 8619 89
imp 8620 1656
imp 8620 89
imp 8622 1705
imp 8623 89
imp 8621 8624
imp 8625 89
imp 307 8626
imp 8611 8627
all 8628
all 8629
imp 8630 89
imp 1475 8631
imp 8632 89
imp 8633 89
imp 1474 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 1470 8648
imp 1454 8649
imp 1439 8650
all 8651
all 8652
all 8653
imp 5369 1755
all 8655
all 8656
imp 8657 89
imp 1754 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 1753 8667
imp 8668 89
imp 8669 89
imp 8654 8670
imp 8671 89
imp 8672 89
imp 1434 8673
imp 8674 89
imp 8675 89
imp 8606 8676
imp 8677 89
= 357 3856
imp 8679 89
all 8680
imp 8681 89
= 401 4272
imp 8683 89
all 8684
imp 8685 89
imp 515 5098
all 8687
all 8688
imp 8689 1871
imp 8690 89
imp 8691 89
imp 372 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 1885
imp 8701 89
imp 1836 8702
imp 8686 8703
imp 834 8704
imp 8682 8705
imp 8678 8706
imp 1902 8707
all 8708
all 8709
all 8710
all 8711
all 8712
all 8713
all 8714
v n34
* 5 8716
s 8717
+ 8718 1
= 8719 383
imp 8720 89
all 8721
imp 8722 89
+ 388 8717
= 127 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 8723 8729
imp 8730 89
imp 307 8731
imp 1165 8732
all 8733
all 8734
imp 8735 1184
imp 8736 89
imp 8737 89
imp 372 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 1397
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 307 8754
imp 1337 8755
all 8756
all 8757
imp 8758 89
imp 1331 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 1777
imp 8768 89
= 357 4170
imp 8770 89
all 8771
imp 8772 89
imp 515 5329
all 8774
all 8775
imp 8776 1871
imp 8777 89
imp 8778 89
imp 372 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 1885
imp 8788 89
imp 1836 8789
imp 1787 8790
imp 834 8791
imp 8773 8792
imp 8769 8793
imp 1902 8794
all 8795
all 8796
all 8797
all 8798
all 8799
all 8800
all 8801
all 8802
spec 1912 1519 5638
spec 8803 1332 8804
spec 8715 1517 8805
spec 8554 1435 8806
spec 8375 1234 8807
spec 8161 986 8808
spec 7934 516 8809
spec 7750 5740 8810
spec 7617 5 8811
spec 7479 1 8812
mp 1902 8813 5638
mp 7333 8814 5638
mp 4676 8815 5638
= 430 3146
imp 8817 89
all 8818
imp 8819 89
imp 644 8820
imp 5802 8821
spec 651 240 5638
spec 8822 127 8823
mp 1932 8824 7186
mp 2058 8825 5638
mp 7279 8816 8826
mp 2691 8827 5638
mp 2797 8828 5638
mp 5739 7275 8829
intro 8830
mp 5694 5638 5638
intro 8832
intro 8833
mp 5696 5638 8834
intro 8835
dne 8836
mp 5694 8831 8837
intro 8838
mp 720 5638 5638
intro 8840
intro 8841
mp 5696 5638 8842
intro 8843
dne 8844
mp 720 8839 8845
intro 8846
mp 5697 5638 5638
intro 8848
intro 8849
mp 5699 5638 8850
intro 8851
dne 8852
mp 5697 8847 8853
intro 8854
mp 5693 5638 5638
intro 8856
intro 8857
mp 5699 5638 8858
intro 8859
dne 8860
mp 5693 8855 8861
intro 8862
= 1419 2687
imp 8864 89
all 8865
imp 8866 89
= 2962 1539
imp 8868 89
all 8869
imp 8870 89
+ 516 1807
* 8872 8872
+ 8873 516
s 8874
+ 8875 1
= 8876 1957
imp 8877 89
all 8878
imp 8879 89
+ 1962 8874
= 17 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8880 8886
imp 8887 89
imp 8888 89
imp 3207 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
+ 464 51
s 8901
+ 8902 1
= 8903 2743
imp 8904 89
all 8905
imp 8906 89
+ 2748 8901
= 17 8908
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 8907 8913
imp 8914 89
imp 8915 89
imp 5943 8916
imp 8917 89
imp 8918 89
imp 372 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 2058 1492
imp 8928 89
imp 8929 89
imp 8927 8930
imp 8931 89
imp 8900 8932
imp 8871 8933
imp 1932 8934
imp 4966 8935
imp 7429 8936
imp 1902 8937
= 3442 3645
imp 8939 89
all 8940
imp 8941 89
= 1812 5768
imp 8943 89
all 8944
imp 8945 89
+ 5773 1810
= 17 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8946 8952
imp 8953 89
imp 8954 89
imp 3672 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
= 1858 1957
imp 8967 89
all 8968
imp 8969 89
+ 1962 1856
= 17 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8970 8976
imp 8977 89
imp 8978 89
imp 6150 8979
imp 8980 89
imp 8981 89
imp 372 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 1885
imp 8991 89
imp 8966 8992
imp 8942 8993
imp 5802 8994
imp 5228 8995
imp 7575 8996
imp 1902 8997
all 8998
spec 7750 127 8810
spec 8999 112 9000
spec 8938 17 9001
mp 1902 9002 5638
mp 7333 9003 5638
mp 4676 9004 5638
mp 2058 9005 5638
= 1419 2685
imp 9007 89
all 9008
imp 9009 89
= 2962 7434
imp 9011 89
all 9012
imp 9013 89
= 7435 5
imp 9015 89
all 9016
imp 9017 89
= 2962 5
imp 9019 89
all 9020
imp 9021 89
imp 9018 9022
imp 9014 9023
= 3442 17
imp 9025 89
all 9026
imp 9027 89
= 3442 5
imp 9029 89
all 9030
imp 9031 89
imp 108 9032
imp 9028 9033
all 9034
s 5740
spec 125 238 5638
spec 9035 9036 9037
spec 9024 1333 9038
= 2307 2071
imp 9040 89
all 9041
imp 9042 89
= 2450 5
imp 9044 89
all 9045
imp 9046 89
= 2962 6
imp 9048 89
all 9049
imp 9050 89
imp 9047 9051
spec 175 127 5638
spec 9052 5740 9053
* 51 240
+ 9055 1
= 9056 2071
imp 9057 89
all 9058
imp 9059 89
= 2307 9055
imp 9061 89
all 9062
imp 9063 89
= 2450 1420
imp 9065 89
all 9066
imp 9067 89
+ 1420 1
= 9069 5
imp 9070 89
all 9071
imp 9072 89
imp 9073 9047
imp 9068 9074
= 1591 17
imp 9076 89
all 9077
imp 9078 89
= 1591 5
imp 9080 89
all 9081
imp 9082 89
imp 108 9083
imp 9079 9084
all 9085
* 51 127
spec 125 127 5638
spec 9086 9087 9088
spec 9075 5740 9089
= 127 9087
= 240 1
imp 9092 9047
spec 110 127 5638
spec 9093 9087 9094
= 1 9055
spec 56 127 5638
refl 9087
law 9098
subst 9096 9087 127 9097 9099
mp 9091 9095 9100
mp 9064 9090 9101
+ 2071 1
= 9103 2071
imp 9104 89
all 9105
imp 9106 89
= 9069 2712
imp 9108 89
all 9109
imp 9110 89
+ 2712 1
= 9112 5
imp 9113 89
all 9114
imp 9115 89
imp 9116 9073
imp 9111 9117
+ 2963 1
= 9119 17
imp 9120 89
all 9121
imp 9122 89
= 9119 5
imp 9124 89
all 9125
imp 9126 89
imp 108 9127
imp 9123 9128
all 9129
spec 125 9087 5638
spec 9130 5740 9131
spec 9118 5740 9132
= 2307 240
imp 9134 89
all 9135
imp 9136 89
= 9069 3146
imp 9138 89
all 9139
imp 9140 89
imp 9047 9141
imp 5802 9142
* 51 17
+ 9144 1
= 9145 3621
imp 9146 89
all 9147
imp 9148 89
imp 108 9149
imp 5821 9150
all 9151
= 9145 148
imp 9153 89
all 9154
imp 9155 89
imp 108 9156
imp 834 9157
all 9158
all 9159
spec 157 51 5638
spec 9160 240 9161
spec 9152 127 9162
spec 9143 127 9163
mp 1932 9164 7186
spec 92 127 5638
mp 9137 9165 9166
mp 9060 9133 9167
= 2071 1
imp 9169 9116
spec 110 5740 5638
spec 9170 5740 9171
mp 5741 9172 7190
mp 9107 9168 9173
mp 9060 9102 9174
mp 9043 9054 9175
mp 9010 9039 9176
mp 2691 9177 5638
mp 8867 9006 9178
mp 2768 9179 5638
mp 5700 8863 9180
intro 9181
intro 9182
intro 9183
intro 9184
intro 9185
intro 9186
intro 9187
intro 9188
gen 9189
gen 9190
gen 9191
gen 9192
gen 9193
intro 9194
intro 9195
intro 9196
intro 9197
intro 9198
intro 9199
intro 9200
intro 9201
intro 9202
intro 9203
gen 9204
gen 9205
gen 9206
gen 9207
gen 9208
gen 9209
gen 9210
gen 9211
gen 9212
gen 9213
mp 2905 5663 9214
intro 9215
imp 2470 2204
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 2523
imp 9222 89
imp 9223 89
imp 2456 9224
imp 9225 89
imp 9226 89
imp 2455 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 2531 89
all 9233
imp 9234 89
= 17 1
imp 9235 9236
imp 9232 9237
= 1591 51
imp 9239 89
all 9240
imp 9241 89
imp 9242 1218
imp 1165 1952
all 9244
all 9245
imp 9246 2191
imp 9247 89
imp 9248 89
imp 372 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 2845
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
= 357 464
imp 9263 89
all 9264
imp 9265 89
= 2707 5
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 2851 9271
imp 9266 9272
imp 9273 89
imp 9262 9274
imp 9275 89
imp 9276 89
imp 5968 9277
imp 9278 89
imp 9279 89
imp 9243 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9242 2234
imp 515 1952
all 9287
all 9288
imp 9289 551
imp 9290 89
imp 9291 89
imp 372 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 2845
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 9274
imp 9306 89
imp 9307 89
imp 2843 9308
imp 9309 89
imp 9310 89
imp 9286 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 104
imp 9285 9317
all 9318
+ 516 1
= 9320 51
imp 9321 89
all 9322
imp 9323 89
imp 9324 1218
imp 1165 2019
all 9326
all 9327
imp 9328 2191
imp 9329 89
imp 9330 89
imp 372 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 2253
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
= 2059 5
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 2259 9349
imp 1917 9350
imp 9351 89
imp 9344 9352
imp 9353 89
imp 9354 89
imp 2313 9355
imp 9356 89
imp 9357 89
imp 9325 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9324 2234
imp 515 2019
all 9365
all 9366
imp 9367 551
imp 9368 89
imp 9369 89
imp 372 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 2253
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 9352
imp 9384 89
imp 9385 89
imp 2237 9386
imp 9387 89
imp 9388 89
imp 9364 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 104
imp 9363 9395
all 9396
all 9397
spec 2581 112 5638
spec 9398 17 9399
spec 9319 5 9400
spec 9238 1 9401
mp 2559 9402 5638
mp 2576 9403 5638
intro 9404
intro 9405
gen 9406
gen 9407
gen 9408
gen 9409
mp 2582 9216 9410
intro 9411
imp 2454 1218
imp 2096 2191
imp 9414 89
imp 9415 89
imp 372 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 2204
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 2523
imp 9430 89
imp 9431 89
imp 2158 9432
imp 9433 89
imp 9434 89
imp 9413 9435
imp 9436 89
imp 9437 89
all 9438
= 112 17
= 2328 240
imp 9441 89
imp 2470 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
= 2066 17
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 2214 9452
imp 2481 9453
imp 9454 89
imp 9447 9455
imp 9456 89
imp 9457 89
imp 2456 9458
imp 9459 89
imp 9460 89
imp 2455 9461
imp 9462 89
imp 9242 2157
imp 2842 2157
imp 5940 1952
all 9466
all 9467
= 401 2743
imp 9469 89
all 9470
imp 9471 89
+ 2748 112
= 17 9473
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 9472 9478
imp 9479 89
imp 9480 89
imp 9468 9481
imp 9482 89
imp 9483 89
imp 372 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
= 563 377
imp 9493 89
imp 9492 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
= 2707 112
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 2851 9504
imp 9266 9505
imp 9506 89
imp 9499 9507
imp 9508 89
imp 9509 89
imp 9465 9510
imp 9511 89
imp 9512 89
imp 9464 9513
imp 9514 89
imp 9242 2236
imp 2842 2236
imp 1277 1952
all 9518
all 9519
imp 9520 1297
imp 9521 89
imp 9522 89
imp 372 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9531 2845
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 9274
imp 9537 89
imp 9538 89
imp 9517 9539
imp 9540 89
imp 9541 89
imp 9516 9542
imp 9543 89
= 127 112
imp 9544 9545
imp 9515 9546
imp 9324 2842
imp 2798 2842
imp 1936 2019
all 9550
all 9551
imp 9552 1971
imp 9553 89
imp 9554 89
imp 372 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
* 1 127
= 9564 464
imp 9565 89
imp 9563 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
= 2059 127
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 2807 9576
imp 1917 9577
imp 9578 89
imp 9571 9579
imp 9580 89
imp 9581 89
imp 9549 9582
imp 9583 89
imp 9584 89
imp 9548 9585
imp 9586 89
imp 9378 2801
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 2807 9349
imp 1917 9593
imp 9594 89
imp 9592 9595
imp 9596 89
imp 9597 89
imp 2799 9598
imp 9599 89
imp 9600 89
imp 9364 9601
imp 9602 89
= 240 5
imp 9603 9604
imp 9587 9605
all 9606
+ 986 1
= 9608 51
imp 9609 89
all 9610
imp 9611 89
imp 9612 2798
= 464 0
imp 9614 2798
imp 5763 1852
all 9616
all 9617
imp 9618 5782
imp 9619 89
imp 9620 89
imp 372 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
= 563 516
imp 9630 89
imp 9629 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9614 89
= 5885 112
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 9637 9642
imp 5806 9643
imp 9644 89
imp 9636 9645
imp 9646 89
imp 9647 89
imp 9615 9648
imp 9649 89
imp 9650 89
imp 9613 9651
imp 9652 89
imp 9612 2234
imp 9614 2234
imp 1855 551
imp 9656 89
imp 9657 89
imp 372 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
= 64 516
imp 9667 89
imp 9666 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
= 5885 5
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9637 9678
imp 5806 9679
imp 9680 89
imp 9673 9681
imp 9682 89
imp 9683 89
imp 9655 9684
imp 9685 89
imp 9686 89
imp 9654 9687
imp 9688 89
= 377 5
imp 9689 9690
imp 9653 9691
all 9692
all 9693
+ 1234 1
= 9695 51
imp 9696 89
all 9697
imp 9698 89
imp 9699 2236
= 516 0
imp 9701 2236
imp 1277 2605
all 9703
all 9704
imp 9705 1297
imp 9706 89
imp 9707 89
imp 372 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
= 563 986
imp 9717 89
imp 9716 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9701 89
= 1985 112
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9724 9729
imp 1783 9730
imp 9731 89
imp 9723 9732
imp 9733 89
imp 9734 89
imp 9702 9735
imp 9736 89
imp 9737 89
imp 9700 9738
imp 9739 89
imp 9699 2234
imp 9701 2234
= 64 986
imp 9743 89
imp 2619 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
= 1985 5
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9724 9754
imp 1783 9755
imp 9756 89
imp 9749 9757
imp 9758 89
imp 9759 89
imp 9742 9760
imp 9761 89
imp 9762 89
imp 9741 9763
imp 9764 89
imp 9765 2532
imp 9740 9766
all 9767
all 9768
all 9769
imp 2155 2236
imp 1277 2175
all 9772
all 9773
imp 9774 1297
imp 9775 89
imp 9776 89
imp 372 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 2472
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
= 2036 112
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 2214 9795
imp 2213 9796
imp 9797 89
imp 9790 9798
imp 9799 89
imp 9800 89
imp 2456 9801
imp 9802 89
imp 9803 89
imp 9771 9804
imp 9805 89
imp 2251 2204
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 2222
imp 9812 89
imp 9813 89
imp 2499 9814
imp 9815 89
imp 9816 89
imp 2235 9817
imp 9818 89
imp 9819 2532
imp 9806 9820
all 9821
all 9822
all 9823
all 9824
spec 2539 240 5638
spec 9825 127 9826
spec 9770 112 9827
spec 9694 5 9828
spec 9607 17 9829
spec 9547 1 9830
mp 9463 9831 5638
mp 9437 9832 5638
mp 9440 5638 9833
intro 9834
gen 9835
mp 9439 5638 9836
intro 9837
dne 9838
mp 37 5638 9839
intro 9840
gen 9841
mp 2558 5638 9842
intro 9843
dne 9844
intro 9845
intro 9846
gen 9847
gen 9848
gen 9849
gen 9850
mp 2582 9412 9851
intro 9852
imp 2454 89
= 25 127
imp 9855 89
all 9856
imp 9857 89
= 2307 5
imp 9859 89
all 9860
imp 9861 89
= 8 240
imp 9863 89
all 9864
imp 9865 89
= 127 1
imp 9866 9867
imp 9862 9868
spec 214 112 5638
spec 9869 5 9870
imp 2470 2702
all 9872
imp 9873 1314
imp 1314 9873
imp 9875 89
imp 9874 9876
imp 2510 2203
all 9878
imp 9257 2844
all 9880
imp 9492 7173
all 9882
= 2307 112
imp 9884 89
all 9885
imp 9886 89
imp 9883 9887
imp 9887 9883
imp 9889 89
imp 9888 9890
imp 9891 89
imp 9271 9892
imp 9881 9893
imp 2851 9894
imp 9266 9895
imp 9378 2800
all 9897
= 59 516
imp 9899 89
all 9900
imp 9901 89
imp 9563 9902
all 9903
= 2450 17
imp 9905 89
all 9906
imp 9907 89
imp 9904 9908
imp 9908 9904
imp 9910 89
imp 9909 9911
imp 9912 89
imp 9349 9913
imp 9898 9914
imp 2807 9915
imp 1917 9916
all 9917
imp 9666 1265
all 9919
imp 9629 838
all 9921
imp 9922 9079
imp 9079 9922
imp 9924 89
imp 9923 9925
imp 9926 89
imp 9678 9927
imp 9920 9928
imp 1219 9929
imp 5806 9930
all 9931
all 9932
imp 2619 1265
all 9934
imp 9716 838
all 9936
imp 9937 1314
imp 1314 9937
imp 9939 89
imp 9938 9940
imp 9941 89
imp 9754 9942
imp 9935 9943
imp 1219 9944
imp 1783 9945
all 9946
all 9947
all 9948
spec 1327 240 5638
spec 9949 112 9950
spec 9933 127 9951
spec 9918 5 9952
spec 9896 1 9953
imp 9083 89
imp 9955 2003
spec 236 240 5638
spec 9956 51 9957
mp 9854 9958 5638
mp 2481 9954 9959
mp 2214 9960 5638
imp 9282 9881
imp 9603 9898
all 9963
imp 9666 2365
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 1219 9678
imp 5806 9970
imp 9971 89
imp 9969 9972
imp 9973 89
imp 9974 89
imp 2364 9975
imp 9976 89
imp 9977 89
imp 9654 9978
imp 9979 89
imp 9980 9920
all 9981
all 9982
spec 2396 240 5638
spec 9983 127 9984
spec 9964 5 9985
spec 9962 1 9986
mp 2531 9987 5638
mp 9879 9961 9988
imp 9282 9273
imp 9603 9594
all 9991
imp 9980 9971
all 9993
all 9994
spec 2401 240 5638
spec 9995 127 9996
spec 9992 5 9997
spec 9990 1 9998
mp 2531 9999 5638
mp 2481 10000 9959
mp 2214 10001 5638
mp 2520 9989 10002
mp 9874 5638 5638
intro 10004
intro 10005
mp 9877 10003 10006
intro 10007
dne 10008
imp 9492 2845
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 10014 9274
imp 10015 89
imp 10016 89
imp 9465 10017
imp 10018 89
imp 10019 89
imp 9464 10020
imp 10021 89
imp 10022 9883
imp 9378 9902
all 10024
imp 9603 10025
all 10026
imp 9666 838
all 10028
imp 9980 10029
all 10030
all 10031
spec 2408 240 5638
spec 10032 127 10033
spec 10027 112 10034
spec 10023 17 10035
mp 2497 10036 5638
mp 9873 10009 10037
mp 1314 9871 10038
imp 2510 2702
all 10040
imp 10041 9858
imp 9858 10041
imp 10043 89
imp 10042 10044
imp 2470 2471
all 10046
imp 9492 2844
all 10048
imp 9257 7173
all 10050
= 113 240
imp 10052 89
all 10053
imp 10054 89
imp 10051 10055
imp 10055 10051
imp 10057 89
imp 10056 10058
imp 10059 89
imp 9271 10060
imp 10049 10061
imp 2851 10062
imp 9266 10063
imp 1277 2019
all 10065
all 10066
imp 10067 1297
imp 10068 89
imp 10069 89
imp 372 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 9902
all 10079
imp 10080 1314
imp 1314 10080
imp 10082 89
imp 10081 10083
imp 10084 89
imp 9349 10085
imp 9898 10086
imp 2807 10087
imp 1917 10088
all 10089
imp 5940 1852
all 10091
all 10092
imp 10093 9481
imp 10094 89
imp 10095 89
imp 372 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 838
all 10105
= 2307 17
imp 10107 89
all 10108
imp 10109 89
imp 10106 10110
imp 10110 10106
imp 10112 89
imp 10111 10113
imp 10114 89
imp 9678 10115
imp 9920 10116
imp 1219 10117
imp 5806 10118
all 10119
all 10120
spec 9949 5 9950
spec 10121 127 10122
spec 10090 112 10123
spec 10064 17 10124
mp 2481 10125 9959
mp 2214 10126 5638
imp 10022 10049
spec 9964 112 9985
spec 10128 17 10129
mp 2497 10130 5638
mp 10047 10127 10131
imp 10022 9273
spec 9992 112 9997
spec 10133 17 10134
mp 2497 10135 5638
mp 2481 10136 9959
mp 2214 10137 5638
mp 2486 10132 10138
mp 10042 5638 5638
intro 10140
intro 10141
mp 10045 10139 10142
intro 10143
dne 10144
imp 9282 10051
spec 10027 5 10034
spec 10146 1 10147
mp 2531 10148 5638
mp 10041 10145 10149
mp 9858 10039 10150
mp 2532 5638 10151
intro 10152
= 1 17
imp 2510 2418
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 2428 2520
imp 2481 10160
imp 10161 89
imp 10159 10162
imp 10163 89
imp 10164 89
imp 2416 10165
imp 10166 89
imp 10167 89
imp 2498 10168
imp 10169 89
imp 2415 1218
imp 9257 2418
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 2428 9271
imp 9266 10177
imp 10178 89
imp 10176 10179
imp 10180 89
imp 10181 89
imp 10171 10182
imp 10183 89
imp 10184 89
imp 9243 10185
imp 10186 89
imp 10187 1218
imp 9378 2418
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 2428 9349
imp 1917 10194
imp 10195 89
imp 10193 10196
imp 10197 89
imp 10198 89
imp 2416 10199
imp 10200 89
imp 10201 89
imp 9364 10202
imp 10203 89
imp 10204 2234
all 10205
spec 2443 240 5638
spec 10206 5 10207
spec 10188 1 10208
imp 191 1218
= 2328 5
imp 10211 89
imp 9257 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
= 2707 17
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 192 10222
imp 9266 10223
imp 10224 89
imp 10217 10225
imp 10226 89
imp 10227 89
imp 10210 10228
imp 10229 89
imp 10230 89
imp 9243 10231
imp 10232 89
subst 10233 127 0 5638 5638
mp 10170 10209 10234
refl 5
law 10236
subst 10154 5 0 10235 10237
imp 2415 2236
= 563 0
imp 10240 89
imp 2470 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 2428 2486
imp 2481 10247
imp 10248 89
imp 10246 10249
imp 10250 89
imp 10251 89
imp 10239 10252
imp 10253 89
imp 10254 89
imp 2455 10255
imp 10256 89
imp 2415 2157
imp 9492 2418
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 10179
imp 10264 89
imp 10265 89
imp 10258 10266
imp 10267 89
imp 10268 89
imp 9464 10269
imp 10270 89
imp 10271 2157
spec 10206 112 10207
spec 10272 17 10273
imp 191 2157
= 9564 5
imp 10276 89
imp 9492 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
= 2707 127
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 192 10287
imp 9266 10288
imp 10289 89
imp 10282 10290
imp 10291 89
imp 10292 89
imp 10275 10293
imp 10294 89
imp 10295 89
imp 9464 10296
imp 10297 89
subst 10298 127 0 5638 5638
mp 10257 10274 10299
subst 9867 0 5 10238 10300
mp 2532 5638 10301
intro 10302
mp 2214 10153 10303
intro 10304
dne 10305
mp 2532 5638 10306
intro 10307
imp 9282 9243
imp 9603 9364
all 10310
imp 9980 9654
all 10312
all 10313
spec 2448 240 5638
spec 10314 127 10315
spec 10311 5 10316
spec 10309 1 10317
mp 2531 10318 5638
mp 2454 10319 5638
subst 10154 5 0 10320 10237
imp 10022 9464
spec 10311 112 10316
spec 10322 17 10323
mp 2497 10324 5638
mp 2454 10325 5638
subst 9867 0 5 10321 10326
mp 2532 5638 10327
intro 10328
mp 9854 10308 10329
intro 10330
dne 10331
intro 10332
intro 10333
gen 10334
gen 10335
gen 10336
gen 10337
gen 10338
gen 10339
mp 2540 9853 10340
intro 10341
mp 2362 5638 5638
intro 10343
mp 2382 5638 5638
intro 10345
intro 10346
mp 2384 5638 10347
intro 10348
dne 10349
mp 2382 10344 10350
intro 10351
mp 2370 5638 5638
intro 10353
intro 10354
mp 2384 5638 10355
intro 10356
dne 10357
mp 2370 10352 10358
intro 10359
mp 2385 5638 5638
intro 10361
intro 10362
mp 2387 5638 10363
intro 10364
dne 10365
mp 2385 10360 10366
intro 10367
mp 2364 5638 5638
intro 10369
intro 10370
mp 2387 5638 10371
intro 10372
dne 10373
mp 2364 10368 10374
intro 10375
mp 2388 5638 5638
intro 10377
intro 10378
mp 2390 5638 10379
intro 10380
dne 10381
mp 2388 10376 10382
intro 10383
mp 2363 5638 5638
intro 10385
intro 10386
mp 2390 5638 10387
intro 10388
dne 10389
mp 2363 10384 10390
intro 10391
mp 2391 10392 5638
intro 10393
intro 10394
gen 10395
gen 10396
gen 10397
gen 10398
mp 2449 10342 10399
intro 10400
refl 0
law 10402
mp 2415 5638 10403
intro 10404
mp 2431 5638 5638
intro 10406
intro 10407
mp 2433 5638 10408
intro 10409
dne 10410
mp 2431 10405 10411
intro 10412
mp 2423 5638 5638
intro 10414
intro 10415
mp 2433 5638 10416
intro 10417
dne 10418
mp 2423 10413 10419
intro 10420
mp 2434 5638 5638
intro 10422
intro 10423
mp 2436 5638 10424
intro 10425
dne 10426
mp 2434 10421 10427
intro 10428
mp 2416 5638 5638
intro 10430
intro 10431
mp 2436 5638 10432
intro 10433
dne 10434
mp 2416 10429 10435
intro 10436
mp 2437 5638 5638
intro 10438
intro 10439
mp 2439 5638 10440
intro 10441
dne 10442
mp 2437 10437 10443
intro 10444
mp 2414 5638 5638
intro 10446
intro 10447
mp 2439 5638 10448
intro 10449
dne 10450
mp 2414 10445 10451
intro 10452
mp 2440 10453 5638
intro 10454
gen 10455
gen 10456
gen 10457
mp 2444 10401 10458
intro 10459
spec 836 5 5638
imp 2327 2329
imp 2497 10462
= 2328 377
imp 10464 89
imp 9492 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 2851 10222
imp 9266 10471
imp 10472 89
imp 10470 10473
imp 10474 89
imp 10475 89
imp 9465 10476
imp 10477 89
imp 10478 89
imp 9464 10479
imp 10480 89
imp 2470 2203
imp 10481 10482
all 10483
imp 2798 1218
= 2328 464
imp 10486 89
imp 9339 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
= 2059 17
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 2807 10497
imp 1917 10498
imp 10499 89
imp 10492 10500
imp 10501 89
imp 10502 89
imp 10485 10503
imp 10504 89
imp 10505 89
imp 9325 10506
imp 10507 89
imp 9300 2844
imp 10508 10509
all 10510
all 10511
imp 9612 1218
imp 1165 1852
all 10514
all 10515
imp 10516 2191
imp 10517 89
imp 10518 89
imp 372 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 2330
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
= 5885 17
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 2259 10537
imp 5806 10538
imp 10539 89
imp 10532 10540
imp 10541 89
imp 10542 89
imp 2313 10543
imp 10544 89
imp 10545 89
imp 10513 10546
imp 10547 89
imp 9378 1265
imp 10548 10549
all 10550
all 10551
all 10552
spec 2357 127 5638
spec 10553 112 10554
spec 10512 17 10555
spec 10484 5 10556
spec 10463 1 10557
mp 2351 10558 5638
mp 1209 10559 5638
mp 1265 10461 10560
intro 10561
intro 10562
gen 10563
intro 10564
gen 10565
gen 10566
gen 10567
gen 10568
mp 2409 10460 10569
intro 10570
mp 2374 5638 5638
mp 1219 10572 5638
intro 10573
mp 2382 10574 10350
intro 10575
mp 2370 10576 10358
intro 10577
mp 2385 10578 10366
intro 10579
mp 2364 10580 10374
intro 10581
mp 2388 10582 10382
intro 10583
mp 2363 10584 10390
intro 10585
mp 2391 10586 5638
intro 10587
intro 10588
intro 10589
gen 10590
gen 10591
gen 10592
gen 10593
mp 2402 10571 10594
intro 10595
intro 10560
gen 10597
intro 10598
gen 10599
gen 10600
gen 10601
gen 10602
mp 2397 10596 10603
intro 10604
* 5 17
= 10606 127
imp 2316 1184
imp 10608 89
imp 10609 89
imp 372 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
= 239 1283
imp 10619 89
all 10620
imp 10621 89
+ 1288 127
= 17 10623
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 10622 10628
imp 10629 89
imp 10630 89
imp 2459 10631
imp 10632 89
imp 10633 89
imp 372 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 2470 104
imp 10642 10643
= 239 2743
imp 10645 89
all 10646
imp 10647 89
+ 2748 127
= 17 10649
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 10648 10654
imp 10655 89
imp 10656 89
imp 9468 10657
imp 10658 89
imp 10659 89
imp 372 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 9492 104
imp 10668 10669
all 10670
imp 9367 587
imp 10672 89
imp 10673 89
imp 372 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 9378 104
imp 10682 10683
all 10684
all 10685
spec 603 240 5638
spec 10686 112 10687
spec 10671 1 10688
spec 10644 5 10689
mp 2327 10690 5638
mp 10618 10691 5638
subst 2471 1 5 10692 5638
intro 10693
mp 2329 5638 5638
intro 10695
intro 10696
mp 2331 5638 10697
intro 10698
dne 10699
mp 2329 10694 10700
intro 10701
mp 2327 5638 5638
intro 10703
intro 10704
mp 2331 5638 10705
intro 10706
dne 10707
mp 2327 10702 10708
intro 10709
mp 2332 10710 5638
mp 10607 5638 10711
intro 10712
gen 10713
mp 2334 5638 10714
intro 10715
dne 10716
intro 10717
mp 2342 5638 5638
intro 10719
intro 10720
mp 2344 5638 10721
intro 10722
dne 10723
mp 2342 10718 10724
intro 10725
mp 2335 5638 5638
intro 10727
intro 10728
mp 2344 5638 10729
intro 10730
dne 10731
mp 2335 10726 10732
intro 10733
mp 2345 5638 5638
intro 10735
intro 10736
mp 2347 5638 10737
intro 10738
dne 10739
mp 2345 10734 10740
intro 10741
mp 2313 5638 5638
intro 10743
intro 10744
mp 2347 5638 10745
intro 10746
dne 10747
mp 2313 10742 10748
intro 10749
mp 2348 5638 5638
intro 10751
intro 10752
mp 2350 5638 10753
intro 10754
dne 10755
mp 2348 10750 10756
intro 10757
mp 2312 5638 5638
intro 10759
intro 10760
mp 2350 5638 10761
intro 10762
dne 10763
mp 2312 10758 10764
intro 10765
mp 2351 10766 5638
intro 10767
intro 10768
gen 10769
gen 10770
gen 10771
gen 10772
gen 10773
mp 2358 10605 10774
intro 10775
imp 5763 2019
all 10777
all 10778
imp 10779 5782
imp 10780 89
imp 10781 89
imp 372 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 2045
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 947 1852
all 10796
all 10797
imp 10798 1024
imp 10799 89
imp 10800 89
imp 372 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 5875
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 5750 10815
imp 644 10816
all 10817
= 5885 377
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
= 127 1123
= 2707 240
imp 10825 89
all 10826
imp 10827 89
= 2713 240
imp 10829 89
all 10830
imp 10831 89
imp 10828 10832
= 5912 1283
imp 10834 89
all 10835
imp 10836 89
+ 1288 5910
= 17 10838
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10837 10843
imp 10844 89
imp 10845 89
imp 9520 10846
imp 10847 89
imp 10848 89
imp 372 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
= 2126 1170
imp 10858 89
all 10859
imp 10860 89
+ 1175 2124
= 17 10862
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 10861 10867
imp 10868 89
imp 10869 89
imp 9246 10870
imp 10871 89
imp 10872 89
imp 372 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 6006
imp 10857 10882
imp 10833 10883
imp 10824 10884
imp 10823 10885
imp 1932 10886
imp 10818 10887
imp 10795 10888
imp 5802 10889
imp 5817 10890
imp 5825 1852
all 10892
all 10893
imp 10894 5844
imp 10895 89
imp 10896 89
imp 372 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 5875
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 947 2605
all 10911
all 10912
imp 10913 1024
imp 10914 89
imp 10915 89
imp 372 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 6086
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
imp 5864 10930
imp 644 10931
all 10932
= 1985 464
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
* 377 127
= 240 10939
= 5896 377
imp 10941 89
all 10942
imp 10943 89
imp 5745 10944
imp 5940 2019
all 10946
all 10947
= 1858 2743
imp 10949 89
all 10950
imp 10951 89
+ 2748 1856
= 17 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10952 10958
imp 10959 89
imp 10960 89
imp 10948 10961
imp 10962 89
imp 10963 89
imp 372 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
= 2126 1283
imp 10973 89
all 10974
imp 10975 89
+ 1288 2124
= 17 10977
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
imp 10976 10982
imp 10983 89
imp 10984 89
imp 10067 10985
imp 10986 89
imp 10987 89
imp 372 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10996 6196
imp 10972 10997
imp 10945 10998
imp 10940 10999
imp 10938 11000
imp 5802 11001
imp 10933 11002
imp 10910 11003
imp 5821 11004
imp 6028 11005
all 11006
imp 6036 2605
all 11008
all 11009
imp 11010 6055
imp 11011 89
imp 11012 89
imp 372 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 6086
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 2649 6278
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 6075 11032
imp 644 11033
all 11034
= 2036 516
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
* 464 17
= 377 11041
= 6106 464
imp 11043 89
all 11044
imp 11045 89
imp 5889 11046
imp 1936 1852
all 11048
all 11049
imp 11050 8979
imp 11051 89
imp 11052 89
imp 372 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 1855 2139
imp 11062 89
imp 11063 89
imp 372 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 6421
imp 11061 11073
imp 11047 11074
imp 11042 11075
imp 11040 11076
imp 5821 11077
imp 11035 11078
imp 11026 11079
imp 6032 11080
imp 6219 11081
all 11082
all 11083
imp 6227 2175
all 11085
all 11086
imp 11087 6246
imp 11088 89
imp 11089 89
imp 372 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 6278
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 3145 6504
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 6266 11109
imp 644 11110
all 11111
= 3259 986
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
= 112 6293
= 1985 127
imp 11119 89
all 11120
imp 11121 89
= 6299 127
imp 11123 89
all 11124
imp 11125 89
imp 11122 11126
imp 1165 2605
all 11128
all 11129
imp 11130 2109
imp 11131 89
imp 11132 89
imp 372 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 2608 2139
imp 11142 89
imp 11143 89
imp 372 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 6619
imp 11141 11153
imp 11127 11154
imp 11118 11155
imp 11117 11156
imp 6032 11157
imp 11112 11158
imp 11103 11159
imp 6223 11160
imp 6445 11161
all 11162
all 11163
all 11164
imp 6453 3131
all 11166
all 11167
imp 11168 6472
imp 11169 89
imp 11170 89
imp 372 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 6504
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 3620 6717
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 6492 11190
imp 644 11191
all 11192
* 1435 240
* 11194 1
= 11195 127
imp 11196 89
all 11197
imp 11198 89
imp 6524 11199
imp 2178 2109
imp 11201 89
imp 11202 89
imp 372 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 2240 2139
imp 11212 89
imp 11213 89
imp 372 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 6831
imp 11211 11223
imp 11200 11224
imp 2065 11225
imp 6731 11226
imp 2058 11227
imp 11193 11228
imp 11184 11229
imp 6449 11230
imp 6644 11231
all 11232
all 11233
all 11234
all 11235
imp 1936 3606
all 11237
all 11238
imp 11239 1971
imp 11240 89
imp 11241 89
imp 372 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 6717
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 4076 6898
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
imp 2003 11261
imp 644 11262
all 11263
imp 3238 2109
imp 11265 89
imp 11266 89
imp 372 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 3282 2139
imp 11276 89
imp 11277 89
imp 372 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 7004
imp 11275 11287
imp 2077 11288
imp 2065 11289
imp 6912 11290
imp 2058 11291
imp 11264 11292
imp 11255 11293
imp 1932 11294
imp 6853 11295
all 11296
all 11297
all 11298
all 11299
all 11300
all 7135
all 11302
all 11303
all 11304
all 11305
all 11306
spec 2296 464 5638
spec 11307 377 11308
spec 11301 240 11309
spec 11236 127 11310
spec 11165 112 11311
spec 11084 17 11312
spec 11007 5 11313
spec 10891 1 11314
intro 11315
gen 11316
gen 11317
gen 11318
gen 11319
gen 11320
gen 11321
gen 11322
gen 11323
mp 2306 10776 11324
intro 11325
= 239 1487
imp 11327 89
all 11328
imp 11329 89
= 1789 4224
imp 11331 89
all 11332
imp 11333 89
+ 4229 1557
= 1435 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 11334 11340
imp 11341 89
= 7444 1283
imp 11343 89
all 11344
imp 11345 89
+ 1288 7442
= 17 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11346 11352
imp 11353 89
imp 11354 89
imp 11342 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
= 5912 1170
imp 11367 89
all 11368
imp 11369 89
+ 1175 5910
= 17 11371
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
imp 11370 11376
imp 11377 89
imp 11378 89
imp 11130 11379
imp 11380 89
imp 11381 89
imp 372 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 7471
imp 11391 89
imp 11366 11392
imp 11330 11393
imp 720 11394
imp 2213 11395
imp 3098 11396
= 1419 4002
imp 11398 89
all 11399
imp 11400 89
= 1789 4538
imp 11402 89
all 11403
imp 11404 89
+ 4543 1557
= 1517 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 11405 11411
imp 11412 89
= 1812 2743
imp 11414 89
all 11415
imp 11416 89
+ 2748 1810
= 17 11418
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 11417 11423
imp 11424 89
imp 11425 89
imp 11413 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
= 1858 1283
imp 11438 89
all 11439
imp 11440 89
+ 1288 1856
= 17 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11441 11447
imp 11448 89
imp 11449 89
imp 9774 11450
imp 11451 89
imp 11452 89
imp 372 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 1885
imp 11462 89
imp 11437 11463
imp 11401 11464
imp 2058 11465
imp 3258 11466
imp 3578 11467
all 11468
= 401 4320
imp 11470 89
all 11471
imp 11472 89
= 1789 7345
imp 11474 89
all 11475
imp 11476 89
+ 7350 1557
= 1332 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 11477 11483
imp 11484 89
imp 11485 1825
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 3282 1871
imp 11497 89
imp 11498 89
imp 372 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 1885
imp 11508 89
imp 11496 11509
imp 11473 11510
imp 834 11511
imp 3723 11512
imp 4041 11513
all 11514
all 11515
= 401 1333
imp 11517 89
all 11518
imp 11519 89
= 1789 7491
imp 11521 89
all 11522
imp 11523 89
+ 7496 1557
= 1519 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11524 11530
imp 11531 89
imp 11532 1825
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 3747 1871
imp 11544 89
imp 11545 89
imp 372 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11554 1885
imp 11555 89
imp 11543 11556
imp 11520 11557
imp 834 11558
imp 4363 11559
imp 4359 11560
all 11561
all 11562
all 11563
= 401 2687
imp 11565 89
all 11566
imp 11567 89
imp 2733 1825
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 4366 1871
imp 11580 89
imp 11581 89
imp 372 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 1885
imp 11591 89
imp 11579 11592
imp 11568 11593
imp 834 11594
imp 4676 11595
imp 4672 11596
all 11597
all 11598
all 11599
all 11600
= 401 1539
imp 11602 89
all 11603
imp 11604 89
= 2159 1797
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
imp 1795 11610
imp 11611 89
imp 11612 1825
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 4679 1871
imp 11624 89
imp 11625 89
imp 372 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 1885
imp 11635 89
imp 11623 11636
imp 11605 11637
imp 834 11638
imp 4966 11639
imp 4962 11640
all 11641
all 11642
all 11643
all 11644
all 11645
= 401 3645
imp 11647 89
all 11648
imp 11649 89
imp 4969 1871
imp 11651 89
imp 11652 89
imp 372 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 1885
imp 11662 89
imp 1836 11663
imp 11650 11664
imp 834 11665
imp 5228 11666
imp 5224 11667
all 11668
all 11669
all 11670
all 11671
all 11672
all 11673
imp 1836 7742
imp 7718 11675
imp 834 11676
imp 5440 11677
imp 5436 11678
all 11679
all 11680
all 11681
all 11682
all 11683
all 11684
all 11685
imp 1836 7925
imp 1787 11687
imp 834 11688
imp 5579 11689
imp 5575 11690
all 11691
all 11692
all 11693
all 11694
all 11695
all 11696
all 11697
all 11698
spec 1901 986 5638
spec 11699 516 11700
spec 11686 464 11701
spec 11674 377 11702
spec 11646 240 11703
spec 11601 127 11704
spec 11564 112 11705
spec 11516 17 11706
spec 11469 5 11707
spec 11397 1 11708
intro 11709
gen 11710
gen 11711
gen 11712
gen 11713
gen 11714
gen 11715
gen 11716
gen 11717
gen 11718
gen 11719
mp 1913 11326 11720
intro 11721
imp 1264 89
all 11723
imp 947 2093
all 11725
all 11726
imp 11727 1024
imp 11728 89
imp 11729 89
imp 372 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
spec 1070 127 5638
spec 11741 5 11742
imp 5940 2093
all 11744
all 11745
imp 11746 9481
imp 11747 89
imp 11748 89
imp 372 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 947 1952
all 11760
all 11761
imp 11762 1024
imp 11763 89
imp 11764 89
imp 372 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
spec 1070 240 5638
spec 11776 127 11777
* 17 464
* 11779 1
= 11780 240
imp 11781 89
all 11782
imp 11783 89
* 17 112
= 11780 11785
imp 11786 89
all 11787
imp 11788 89
imp 2234 89
* 112 516
* 11791 1
= 11792 148
imp 11793 89
all 11794
imp 11795 89
imp 11796 9348
imp 1219 11797
* 146 1
* 127 5
= 11799 11800
imp 11801 89
all 11802
imp 11803 89
imp 11804 1075
imp 2259 11805
all 11806
spec 1228 5 5638
spec 11807 377 11808
spec 11798 17 11809
subst 10154 5 0 5638 10237
spec 49 17 5638
subst 10240 0 5 11811 11812
= 1 11785
refl 10606
law 11815
subst 11814 10606 127 5638 11816
subst 9092 10606 0 11813 11817
mp 2157 5638 11818
intro 11819
mp 11790 11810 11820
= 11792 5
imp 11822 89
all 11823
imp 11824 89
subst 11825 127 10606 11817 5638
mp 11789 11821 11826
mp 9503 5638 11827
intro 11828
= 11780 5
imp 11830 89
all 11831
imp 11832 89
= 11792 17
imp 11834 89
all 11835
imp 11836 89
imp 1075 11825
imp 11837 11838
* 127 986
* 11840 1
= 11841 17
imp 11842 89
all 11843
imp 11844 89
= 11841 5
imp 11846 89
all 11847
imp 11848 89
imp 1075 11849
imp 11845 11850
all 11851
spec 1083 378 5638
spec 11852 1 11853
spec 11839 127 11854
= 169 1738
imp 11856 89
all 11857
imp 11858 89
imp 11859 2093
all 11860
all 11861
s 11840
+ 11863 1
s 459
* 11865 5
s 11866
= 11864 11867
imp 11868 89
all 11869
imp 11870 89
* 1 11867
+ 11872 11840
= 17 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11871 11878
imp 11879 89
imp 11880 89
imp 11862 11881
imp 11882 89
imp 11883 89
imp 372 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
= 239 377
imp 11893 89
all 11894
imp 11895 89
= 1419 464
imp 11897 89
all 11898
imp 11899 89
= 169 1482
imp 11901 89
all 11902
imp 11903 89
imp 11904 1952
all 11905
all 11906
* 240 1234
s 11908
+ 11909 1
s 1281
* 11911 5
s 11912
= 11910 11913
imp 11914 89
all 11915
imp 11916 89
* 1 11913
+ 11918 11908
= 17 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11917 11924
imp 11925 89
imp 11926 89
imp 11907 11927
imp 11928 89
imp 11929 89
imp 372 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 1982 11825
imp 11938 11939
imp 11900 11940
= 2962 516
imp 11942 89
all 11943
imp 11944 89
= 169 1487
imp 11946 89
all 11947
imp 11948 89
imp 11949 2019
all 11950
all 11951
s 1738
* 11953 5
s 11954
= 239 11955
imp 11956 89
all 11957
imp 11958 89
* 1 11955
+ 11960 127
= 17 11961
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 11959 11966
imp 11967 89
imp 11968 89
imp 11952 11969
imp 11970 89
imp 11971 89
imp 372 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 10790 1075
imp 11980 11981
imp 11945 11982
all 11983
= 3442 112
imp 11985 89
all 11986
imp 11987 89
= 169 4002
imp 11989 89
all 11990
imp 11991 89
imp 11992 1852
all 11993
all 11994
s 1482
* 11996 5
s 11997
= 239 11998
imp 11999 89
all 12000
imp 12001 89
* 1 11998
+ 12003 127
= 17 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12002 12009
imp 12010 89
imp 12011 89
imp 11995 12012
imp 12013 89
imp 12014 89
imp 372 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 9666 1075
imp 12023 12024
imp 11988 12025
all 12026
all 12027
imp 11130 1184
imp 12029 89
imp 12030 89
imp 372 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 2619 1075
imp 12039 12040
imp 132 12041
all 12042
all 12043
all 12044
spec 1216 377 5638
spec 12045 261 12046
spec 12028 240 12047
spec 11984 378 12048
spec 11941 1 12049
= 2450 127
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
spec 9956 112 9957
mp 12055 12056 5638
mp 11896 12050 12057
imp 2096 1184
imp 12059 89
imp 12060 89
imp 372 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
* 112 1234
s 12070
+ 12071 1
= 12072 11913
imp 12073 89
all 12074
imp 12075 89
+ 11918 12070
= 17 12077
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 12076 12082
imp 12083 89
imp 12084 89
imp 11907 12085
imp 12086 89
imp 12087 89
imp 372 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 9531 12096
imp 463 2019
all 12098
all 12099
* 112 1435
s 12101
+ 12102 1
= 12103 486
imp 12104 89
all 12105
imp 12106 89
+ 491 12101
= 17 12108
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
imp 12107 12113
imp 12114 89
imp 12115 89
imp 12100 12116
imp 12117 89
imp 12118 89
imp 372 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 2033 12127
all 12128
spec 1065 377 5638
spec 12129 112 12130
spec 12097 5 12131
mp 12069 12132 5638
mp 11892 12058 12133
mp 11757 12134 5638
mp 11833 11855 12135
imp 1982 2702
spec 12137 1 5638
mp 11757 12138 5638
mp 728 12136 12139
mp 11784 11829 12140
intro 12141
imp 9531 2471
spec 12143 5 5638
mp 12069 12144 5638
mp 10607 12142 12145
mp 89 5638 12146
intro 12147
gen 12148
mp 11759 11778 12149
intro 12150
dne 12151
mp 89 5638 12152
intro 12153
gen 12154
mp 11724 11743 12155
intro 12156
dne 12157
intro 12158
dne 12159
intro 12160
mp 1315 5638 12161
imp 9424 89
all 12163
spec 11776 17 11777
= 70 240
imp 12166 89
all 12167
imp 12168 89
= 2375 17
imp 12170 89
all 12171
imp 12172 89
imp 1075 2379
imp 12173 12174
all 12175
spec 1083 5 5638
spec 12176 1 12177
spec 1081 127 12178
imp 11746 10657
imp 12180 89
imp 12181 89
imp 372 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
= 1591 240
imp 12191 89
all 12192
imp 12193 89
= 1419 1957
imp 12195 89
all 12196
imp 12197 89
+ 1962 240
= 17 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12198 12204
imp 12205 89
imp 12206 89
imp 1955 12207
imp 12208 89
imp 12209 89
imp 372 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 9531 1079
imp 12218 12219
imp 12194 12220
= 9320 377
imp 12222 89
all 12223
imp 12224 89
= 239 5768
imp 12226 89
all 12227
imp 12228 89
+ 5773 127
= 17 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12229 12235
imp 12236 89
imp 12237 89
imp 10779 12238
imp 12239 89
imp 12240 89
imp 372 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 10948 9481
imp 12250 89
imp 12251 89
imp 372 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 12260 1075
imp 12249 12261
imp 12225 12262
all 12263
= 9608 112
imp 12265 89
all 12266
imp 12267 89
= 239 5830
imp 12269 89
all 12270
imp 12271 89
+ 5835 127
= 17 12273
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
imp 12272 12278
imp 12279 89
imp 12280 89
imp 10894 12281
imp 12282 89
imp 12283 89
imp 372 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 12024
imp 12268 12293
all 12294
all 12295
spec 12045 240 12046
spec 12296 112 12297
spec 12264 5 12298
spec 12221 1 12299
mp 12054 12300 5638
mp 12190 12301 5638
mp 9424 12302 5638
mp 1075 12179 12303
spec 726 17 5638
spec 12143 1 5638
mp 9424 12306 5638
mp 2329 12305 12307
intro 12308
mp 728 12304 12309
mp 12169 5638 12310
intro 12311
gen 12312
mp 12164 12165 12313
intro 12314
dne 12315
intro 12316
gen 12317
intro 12318
mp 1316 12162 12319
intro 12320
intro 12321
intro 12322
intro 12323
intro 12324
gen 12325
gen 12326
gen 12327
gen 12328
gen 12329
mp 1328 11722 12330
intro 12331
spec 655 1 5638
= 127 193
imp 12334 89
all 12335
spec 198 112 5638
mp 2259 12337 5638
= 148 17
* 148 193
= 12340 220
* 146 193
* 112 193
= 12342 12343
= 146 112
imp 12344 12345
* 1123 193
= 12347 221
= 1123 5
imp 12348 12349
all 12350
spec 229 148 5638
spec 12351 17 12352
spec 12346 1 12353
= 11799 653
* 146 240
= 12356 1
* 127 112
* 12358 5
* 17 127
* 5740 17
= 12361 1
* 1 240
= 1268 12363
spec 66 127 5638
spec 12364 17 12365
subst 12362 146 12360 12366 5638
* 112 127
* 5 12368
= 1 12361
* 12368 5
* 127 240
* 12372 17
= 12373 1
* 5 127
* 112 12375
* 17 240
* 127 12377
= 12378 1
* 5 112
* 12380 127
* 12360 1
* 17 2375
= 12382 12383
* 148 1
* 112 59
= 12385 12386
all 12387
spec 86 5 5638
spec 12388 112 12389
spec 12384 127 12390
* 148 127
= 12356 12363
= 2375 9564
spec 66 112 5638
spec 12394 5 12395
refl 12392
law 12397
subst 12393 148 12380 12396 12398
= 1 12356
* 127 70
= 11799 12401
* 2620 1
* 240 59
= 12403 12404
all 12405
spec 86 112 5638
spec 12406 5 12407
spec 12402 127 12408
subst 12400 12392 12376 12409 12398
subst 12379 12392 12381 12399 12410
subst 12379 12381 12369 12391 12411
* 112 11800
* 240 17
* 127 12414
= 12415 2375
spec 12364 5 12365
refl 12413
law 12418
subst 12416 11800 12375 12417 12419
* 12372 1
* 127 1268
= 12421 12422
spec 12406 127 12407
spec 12423 5 12424
subst 12374 12413 12376 12420 12425
subst 12374 12376 12369 12412 12426
= 12361 2328
spec 12364 112 12365
refl 12359
law 12430
subst 12428 12358 12368 12429 12431
subst 12362 12371 12369 12427 12432
subst 12370 12359 12369 12433 12431
subst 12357 12381 12369 12391 12399
subst 12357 12369 12359 12434 12435
subst 12357 12359 12360 12367 12436
subst 12355 127 193 5638 12437
mp 12341 12354 12438
mp 12339 5638 12439
intro 12440
gen 12441
mp 12336 12338 12442
intro 12443
dne 12444
mp 1072 12333 12445
intro 12446
mp 657 5638 12447
intro 12448
gen 12449
mp 1223 5638 12450
intro 12451
dne 12452
intro 12453
intro 12454
gen 12455
gen 12456
gen 12457
mp 1229 12332 12458
intro 12459
spec 11776 1 11777
= 2375 112
imp 12462 89
all 12463
imp 12464 89
= 1419 1283
imp 12466 89
all 12467
imp 12468 89
+ 1288 240
= 17 12470
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 12469 12475
imp 12476 89
imp 12477 89
imp 2459 12478
imp 12479 89
imp 12480 89
imp 372 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
* 377 112
s 12490
+ 12491 1
= 12492 1283
imp 12493 89
all 12494
imp 12495 89
+ 1288 12490
= 17 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12496 12502
imp 12503 89
imp 12504 89
imp 2459 12505
imp 12506 89
imp 12507 89
imp 372 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
* 464 127
s 12517
+ 12518 1
= 12519 2743
imp 12520 89
all 12521
imp 12522 89
+ 2748 12517
= 17 12524
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 12523 12529
imp 12530 89
imp 12531 89
imp 9468 12532
imp 12533 89
imp 12534 89
imp 372 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
= 11800 1
imp 9492 12544
imp 12543 12545
= 239 1957
imp 12547 89
all 12548
imp 12549 89
+ 1962 127
= 17 12551
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 12550 12556
imp 12557 89
imp 12558 89
imp 9552 12559
imp 12560 89
imp 12561 89
imp 372 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 9563 104
imp 12570 12571
all 12572
imp 1855 587
imp 12574 89
imp 12575 89
imp 372 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 9666 104
imp 12584 12585
all 12586
all 12587
spec 603 377 5638
spec 12588 127 12589
spec 12573 653 12590
spec 12546 17 12591
imp 852 1952
all 12593
all 12594
* 261 5
s 12596
= 12519 12597
imp 12598 89
all 12599
imp 12600 89
* 1 12597
+ 12602 12517
= 17 12603
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 12601 12608
imp 12609 89
imp 12610 89
imp 12595 12611
imp 12612 89
imp 12613 89
imp 372 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
+ 1435 464
= 169 12623
imp 12624 89
all 12625
imp 12626 89
imp 12627 1952
all 12628
all 12629
* 464 112
s 12631
+ 12632 1
+ 986 240
s 12634
* 12635 5
s 12636
= 12633 12637
imp 12638 89
all 12639
imp 12640 89
* 1 12637
+ 12642 12631
= 17 12643
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
imp 12641 12648
imp 12649 89
imp 12650 89
imp 12630 12651
imp 12652 89
imp 12653 89
imp 372 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 9300 12662
+ 1517 377
= 169 12664
imp 12665 89
all 12666
imp 12667 89
imp 12668 2019
all 12669
all 12670
* 516 112
s 12672
+ 12673 1
+ 1234 127
s 12675
* 12676 5
s 12677
= 12674 12678
imp 12679 89
all 12680
imp 12681 89
* 1 12678
+ 12683 12672
= 17 12684
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
imp 12682 12689
imp 12690 89
imp 12691 89
imp 12671 12692
imp 12693 89
imp 12694 89
imp 372 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 2033 12703
all 12704
= 2962 2743
imp 12706 89
all 12707
imp 12708 89
+ 2748 377
= 17 12710
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 12709 12715
imp 12716 89
imp 12717 89
imp 11746 12718
imp 12719 89
imp 12720 89
imp 372 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
+ 1332 377
= 169 12730
imp 12731 89
all 12732
imp 12733 89
imp 12734 1852
all 12735
all 12736
+ 1435 127
s 12738
* 12739 5
s 12740
= 1125 12741
imp 12742 89
all 12743
imp 12744 89
* 1 12741
+ 12746 1123
= 17 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12745 12752
imp 12753 89
imp 12754 89
imp 12737 12755
imp 12756 89
imp 12757 89
imp 372 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 10809 12766
all 12767
all 12768
imp 1982 12769
imp 1119 2605
all 12771
all 12772
imp 12773 1143
imp 12774 89
imp 12775 89
imp 372 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 10924 12784
all 12785
all 12786
imp 2033 12787
all 12788
spec 1160 377 5638
spec 12789 240 12790
spec 12770 112 12791
mp 12729 12792 5638
spec 12705 5 12793
spec 12663 1 12794
mp 11738 12795 5638
subst 12622 816 127 5638 12796
mp 12516 12592 12797
mp 12489 12798 5638
= 653 653
= 2375 11800
imp 12801 89
spec 12802 1 5638
refl 653
law 12804
mp 12800 12803 12805
intro 12806
subst 1272 653 17 12799 12807
mp 12465 5638 12808
intro 12809
gen 12810
mp 11740 12461 12811
intro 12812
dne 12813
mp 657 5638 12814
intro 12815
gen 12816
mp 131 5638 12817
intro 12818
dne 12819
intro 12820
intro 12821
intro 12822
gen 12823
gen 12824
gen 12825
gen 12826
gen 12827
mp 1217 12460 12828
intro 12829
imp 463 1100
all 12831
all 12832
imp 12833 500
imp 12834 89
imp 12835 89
imp 372 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
+ 516 459
= 169 12845
imp 12846 89
all 12847
imp 12848 89
imp 12849 1100
all 12850
all 12851
+ 377 238
s 12853
* 12854 5
s 12855
= 1125 12856
imp 12857 89
all 12858
imp 12859 89
* 1 12856
+ 12861 1123
= 17 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 12860 12867
imp 12868 89
imp 12869 89
imp 12852 12870
imp 12871 89
imp 12872 89
imp 372 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12844 12881
all 12882
imp 1156 12883
all 12884
imp 376 532
all 12886
all 12887
imp 12888 414
imp 12889 89
imp 12890 89
imp 372 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
+ 464 0
= 169 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 532
all 12905
all 12906
s 12358
+ 12908 1
+ 240 0
s 12910
* 12911 5
s 12912
= 12909 12913
imp 12914 89
all 12915
imp 12916 89
* 1 12913
+ 12918 12358
= 17 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 12917 12924
imp 12925 89
imp 12926 89
imp 12907 12927
imp 12928 89
imp 12929 89
imp 372 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12899 12938
all 12939
ind 1156
+ 516 0
= 169 12942
imp 12943 89
all 12944
imp 12945 89
imp 12946 1100
all 12947
all 12948
+ 377 0
s 12950
* 12951 5
s 12952
= 401 12953
imp 12954 89
all 12955
imp 12956 89
* 1 12953
+ 12958 112
= 17 12959
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 12957 12964
imp 12965 89
imp 12966 89
imp 12949 12967
imp 12968 89
imp 12969 89
imp 372 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
= 1 69
= 70 17
imp 376 1100
all 12981
all 12982
imp 12983 414
imp 12984 89
imp 12985 89
imp 372 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 426
spec 428 112 5638
spec 12995 1 12996
mp 12899 12997 5638
subst 2674 1 51 12998 7202
spec 53 5 5638
subst 12980 51 1 12999 13000
refl 59
law 13002
subst 12979 59 5 13001 13003
imp 852 1100
all 13005
all 13006
= 1419 12597
imp 13008 89
all 13009
imp 13010 89
+ 12602 240
= 17 13012
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 13011 13017
imp 13018 89
imp 13019 89
imp 13007 13020
imp 13021 89
imp 13022 89
imp 372 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
+ 17 0
+ 112 0
= 1 13033
add0 17
law 13035
refl 13032
law 13037
subst 13034 13032 17 13036 13038
subst 13031 17 13032 13039 5638
subst 12978 5 59 13004 13040
intro 13041
gen 13042
mp 12940 12941 13043
= 5 12363
imp 13045 89
imp 1264 13046
imp 13047 89
imp 13048 89
all 13049
= 169 1281
imp 13051 89
all 13052
imp 13053 89
imp 13054 1250
all 13055
all 13056
s 241
* 13058 5
s 13059
= 401 13060
imp 13061 89
all 13062
imp 13063 89
* 1 13060
+ 13065 112
= 17 13066
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13064 13071
imp 13072 89
imp 13073 89
imp 13057 13074
imp 13075 89
imp 13076 89
imp 372 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
* 1 377
= 5 13086
imp 13087 89
imp 9424 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13085 13093
imp 463 2093
all 13095
all 13096
imp 13097 500
imp 13098 89
imp 13099 89
imp 372 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
* 1 464
= 5 13109
imp 13110 89
imp 9300 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13108 13116
all 13117
spec 573 127 5638
spec 13118 5 13119
spec 13094 1 13120
mp 12844 13121 5638
+ 986 1281
= 169 13123
imp 13124 89
all 13125
imp 13126 89
imp 13127 1250
all 13128
all 13129
s 10939
+ 13131 1
+ 464 241
s 13133
* 13134 5
s 13135
= 13132 13136
imp 13137 89
all 13138
imp 13139 89
* 1 13136
+ 13141 10939
= 17 13142
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 13140 13147
imp 13148 89
imp 13149 89
imp 13130 13150
imp 13151 89
imp 13152 89
imp 372 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
+ 1234 1738
= 169 13162
imp 13163 89
all 13164
imp 13165 89
imp 13166 2093
all 13167
all 13168
s 12845
* 13170 5
s 13171
= 401 13172
imp 13173 89
all 13174
imp 13175 89
* 1 13172
+ 13177 112
= 17 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13176 13183
imp 13184 89
imp 13185 89
imp 13169 13186
imp 13187 89
imp 13188 89
imp 372 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
* 653 240
* 11800 377
= 13199 1
* 112 12363
* 127 378
= 13202 2375
subst 10154 5 12363 5638 10237
refl 13201
law 13205
subst 13203 12363 5 13204 13206
* 1 1036
= 1 13202
= 13202 1
* 563 240
* 12375 1
* 5 2375
= 13212 13213
spec 86 1 5638
spec 85 112 13215
spec 13214 240 13216
= 13199 13086
spec 12394 1 12395
refl 13198
law 13220
subst 13218 653 563 13219 13221
= 1 13199
* 11800 1
* 127 59
= 13224 13225
spec 12406 1 12407
spec 13226 240 13227
subst 13223 13198 13201 13228 13221
subst 13210 13198 13211 13222 13229
subst 13210 13211 13208 13217 13230
subst 13209 13201 13208 13231 13206
subst 13200 13211 13208 13217 13222
subst 13200 13208 13201 13232 13233
subst 13200 13201 148 13207 13234
imp 852 2093
all 13236
all 13237
* 12517 986
s 13239
+ 13240 1
= 13241 12597
imp 13242 89
all 13243
imp 13244 89
+ 12602 13239
= 17 13246
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
imp 13245 13251
imp 13252 89
imp 13253 89
imp 13238 13254
imp 13255 89
imp 13256 89
imp 372 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
s 133
+ 127 168
+ 240 112
s 13268
= 13269 1
+ 17 127
+ 51 13271
+ 240 261
= 1 13273
= 13273 1
+ 51 17
+ 127 13276
+ 51 112
+ 240 13278
= 13279 1
+ 51 133
+ 51 13268
= 13282 430
+ 1 240
= 2307 13284
spec 15 127 5638
spec 13285 17 13286
refl 13281
law 13288
subst 13283 133 13271 13287 13289
+ 240 430
+ 51 2307
= 13291 13292
+ 377 8
+ 5 2450
= 13294 13295
all 13296
spec 34 127 5638
spec 13297 51 13298
spec 13293 17 13299
subst 13280 13281 13272 13290 13300
= 13273 2307
= 261 1
+ 17 51
+ 1 112
= 113 13305
spec 15 17 5638
spec 13306 51 13307
= 1 2124
= 2124 1
s 13032
s 13033
= 13312 193
refl 13311
law 13314
subst 13313 13032 17 13036 13315
addS 17 0
law 13317
subst 13310 13311 168 13316 13318
refl 13304
law 13320
subst 13309 13304 168 13319 13321
subst 13303 13304 13276 13308 13322
refl 13267
law 13324
subst 13302 168 13276 13323 13325
subst 13275 13277 13272 13301 13326
subst 13274 13267 13272 13327 13325
+ 13271 51
+ 112 240
+ 13330 51
= 13331 1
+ 51 127
+ 17 13333
+ 112 430
+ 51 113
= 13335 13336
+ 127 8
+ 5 128
= 13338 13339
all 13340
spec 34 17 5638
spec 13341 51 13342
spec 13337 127 13343
+ 17 1856
+ 112 5910
= 13346 113
spec 13285 51 13286
refl 13345
law 13349
subst 13347 1856 13333 13348 13350
+ 13330 1
+ 112 2307
= 13352 13353
+ 127 5
+ 13355 1
= 13356 13338
all 13357
spec 23 17 5638
spec 13358 127 13359
spec 13354 51 13360
subst 13332 13345 13334 13351 13361
subst 13332 13334 13272 13344 13362
s 13271
= 1 13331
+ 13271 0
s 13366
+ 13330 0
s 13368
= 13369 193
add0 13271
law 13371
refl 13367
law 13373
subst 13370 13366 13271 13372 13374
addS 13271 0
law 13376
subst 13332 13367 13364 13375 13377
refl 13329
law 13379
subst 13365 13329 13364 13378 13380
= 13269 193
refl 13266
law 13383
subst 13382 133 13271 13287 13384
subst 13270 13364 13329 13381 13385
subst 13270 13329 13272 13363 13386
subst 13270 13272 13267 13328 13387
+ 986 464
= 169 13389
imp 13390 89
all 13391
imp 13392 89
imp 13393 1250
all 13394
all 13395
+ 464 240
s 13397
* 13398 5
s 13399
= 12492 13400
imp 13401 89
all 13402
imp 13403 89
* 1 13400
+ 13405 12490
= 17 13406
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
imp 13404 13411
imp 13412 89
imp 13413 89
imp 13396 13414
imp 13415 89
imp 13416 89
imp 372 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
+ 1234 516
= 169 13426
imp 13427 89
all 13428
imp 13429 89
imp 13430 2093
all 13431
all 13432
s 1115
* 13434 5
s 13435
= 401 13436
imp 13437 89
all 13438
imp 13439 89
* 1 13436
+ 13441 112
= 17 13442
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
imp 13440 13447
imp 13448 89
imp 13449 89
imp 13433 13450
imp 13451 89
imp 13452 89
imp 372 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
s 13426
= 169 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 2093
all 13467
all 13468
* 112 986
s 13470
+ 13471 1
s 13434
* 13473 5
s 13474
= 13472 13475
imp 13476 89
all 13477
imp 13478 89
* 1 13475
+ 13480 13470
= 17 13481
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 13479 13486
imp 13487 89
imp 13488 89
imp 13469 13489
imp 13490 89
imp 13491 89
imp 372 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
imp 13461 13500
imp 463 1952
all 13502
all 13503
= 12072 486
imp 13505 89
all 13506
imp 13507 89
+ 491 12070
= 17 13509
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 13508 13514
imp 13515 89
imp 13516 89
imp 13504 13517
imp 13518 89
imp 13519 89
imp 372 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 11773 13528
all 13529
spec 1065 240 5638
spec 13530 133 13531
spec 13501 653 13532
= 12633 13436
imp 13534 89
all 13535
imp 13536 89
+ 13441 12631
= 17 13538
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13537 13543
imp 13544 89
imp 13545 89
imp 13433 13546
imp 13547 89
imp 13548 89
imp 372 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
imp 9424 13557
spec 13558 1 5638
mp 1264 13559 5638
mp 13425 13533 13560
subst 13265 13266 13267 13388 13561
subst 13197 13198 148 13235 13562
intro 13563
mp 13045 5638 5638
intro 13565
intro 13566
mp 13047 5638 13567
intro 13568
dne 13569
mp 13045 13564 13570
intro 13571
mp 1264 5638 5638
intro 13573
intro 13574
mp 13047 5638 13575
intro 13576
dne 13577
mp 1264 13572 13578
intro 13579
mp 13048 13580 5638
mp 13161 5638 13581
intro 13582
gen 13583
mp 13050 13122 13584
intro 13585
dne 13586
intro 13587
gen 13588
intro 13589
gen 13590
mp 12885 13044 13591
intro 13592
gen 13593
gen 13594
gen 13595
mp 1161 12830 13596
intro 13597
= 1268 112
imp 13599 89
all 13600
imp 13601 89
= 13225 17
spec 13600 59 5638
* 240 69
= 13605 1
* 12414 5
= 13607 1
= 13607 64
refl 13224
law 13610
subst 13609 11800 112 5638 13611
subst 13608 653 17 5638 13612
= 1 13607
* 12414 1
* 240 70
= 13615 13616
* 2650 1
* 377 59
= 13618 13619
all 13620
spec 86 127 5638
spec 13621 5 13622
spec 13617 1 13623
subst 13614 13224 13225 13624 13611
subst 13606 13224 17 13613 13625
mp 13603 13604 13626
intro 13627
mp 13602 5638 13628
intro 13629
gen 13630
mp 656 5638 13631
intro 13632
dne 13633
mp 12173 5638 13634
intro 13635
gen 13636
mp 656 5638 13637
intro 13638
dne 13639
intro 13640
intro 13641
gen 13642
gen 13643
gen 13644
mp 1084 13598 13645
intro 13646
imp 511 89
all 13648
imp 13649 89
imp 1069 13650
all 13651
imp 425 89
all 13653
imp 13654 89
ind 1069
spec 13653 51 5638
spec 635 1 5638
mp 635 13657 13658
intro 13659
mp 13655 13656 13660
imp 13054 532
all 13662
all 13663
imp 13664 13074
imp 13665 89
imp 13666 89
imp 372 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
spec 13676 2328 5638
* 112 377
s 13680
+ 13681 1
= 13682 13060
imp 13683 89
all 13684
imp 13685 89
+ 13065 13680
= 17 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13686 13692
imp 13693 89
imp 13694 89
imp 13664 13695
imp 13696 89
imp 13697 89
imp 372 13698
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
imp 562 13706
* 112 464
s 13708
+ 13709 1
= 13710 486
imp 13711 89
all 13712
imp 13713 89
+ 491 13708
= 17 13715
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 13714 13720
imp 13721 89
imp 13722 89
imp 12833 13723
imp 13724 89
imp 13725 89
imp 372 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 1114 13734
all 13735
spec 1065 17 5638
spec 13736 5 13737
spec 13707 1 13738
mp 1035 13739 5638
mp 1062 13679 13740
intro 13741
mp 13678 5638 13742
intro 13743
gen 13744
mp 1068 5638 13745
intro 13746
dne 13747
intro 13748
gen 13749
mp 13652 13661 13750
gen 13751
mp 1071 13647 13752
intro 13753
* 127 377
s 13755
+ 13756 1
= 13757 13060
imp 13758 89
all 13759
imp 13760 89
+ 13065 13755
= 17 13762
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 13761 13767
imp 13768 89
imp 13769 89
imp 13664 13770
imp 13771 89
imp 13772 89
imp 372 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
imp 11859 1100
all 13782
all 13783
* 240 464
s 13785
+ 13786 1
= 13787 11867
imp 13788 89
all 13789
imp 13790 89
+ 11872 13785
= 17 13792
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 13791 13797
imp 13798 89
imp 13799 89
imp 13784 13800
imp 13801 89
imp 13802 89
imp 372 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 1671 307
imp 11859 13812
all 13813
all 13814
imp 13815 89
imp 13799 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
= 401 11913
imp 13824 89
all 13825
imp 13826 89
+ 11918 112
= 17 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 13827 13833
imp 13834 89
imp 867 307
imp 11904 13836
all 13837
all 13838
imp 13839 89
imp 13835 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
= 986 955
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
imp 953 13853
imp 13854 89
imp 13855 307
imp 947 13856
all 13857
all 13858
imp 13859 89
imp 943 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
all 13868
all 13869
spec 978 5 5638
spec 13870 1 13871
spec 976 261 13872
spec 13848 12360 13873
imp 11904 1250
all 13875
all 13876
* 377 516
s 13878
+ 13879 1
= 13880 11913
imp 13881 89
all 13882
imp 13883 89
+ 11918 13878
= 17 13885
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13884 13890
imp 13891 89
imp 13892 89
imp 13877 13893
imp 13894 89
imp 13895 89
imp 372 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
imp 11949 2093
all 13905
all 13906
* 464 986
s 13908
+ 13909 1
= 13910 11955
imp 13911 89
all 13912
imp 13913 89
+ 11960 13908
= 17 13915
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 13914 13920
imp 13921 89
imp 13922 89
imp 13907 13923
imp 13924 89
imp 13925 89
imp 372 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
= 112 365
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 363 13939
imp 13940 89
= 240 300
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
imp 298 13946
imp 13947 89
= 240 1242
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 1241 13953
imp 13954 89
imp 13948 13955
imp 11904 13956
all 13957
all 13958
= 112 13885
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 13884 13964
imp 13965 89
imp 13966 89
imp 13959 13967
imp 13968 89
imp 13969 89
imp 13941 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
spec 13932 5 5638
spec 13973 1 5638
* 51 112
s 13978
= 357 13979
imp 13980 89
all 13981
imp 13982 89
* 1 13979
+ 13984 51
= 127 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13983 13990
imp 13991 89
= 430 459
imp 13993 89
all 13994
imp 13995 89
= 430 1281
imp 13997 89
all 13998
imp 13999 89
s 9087
= 7 14001
imp 14002 89
all 14003
imp 14004 89
* 1 14001
+ 14006 5
= 240 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 14005 14012
imp 14013 89
s 9144
= 7 14015
imp 14016 89
all 14017
imp 14018 89
* 1 14015
+ 14020 5
= 112 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14019 14026
imp 14027 89
imp 14014 14028
imp 14000 14029
spec 13814 0 5638
spec 14030 51 14031
spec 434 240 5638
mp 13996 14032 14033
mp 13992 14034 5638
mp 372 5638 14035
= 5 464
imp 14037 89
* 381 240
s 14039
= 1087 14040
imp 14041 89
all 14042
imp 14043 89
* 1 14040
+ 14045 1085
= 377 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 14044 14051
imp 14052 89
+ 381 1
= 14054 1738
imp 14055 89
all 14056
imp 14057 89
+ 1455 1
= 14059 1482
imp 14060 89
all 14061
imp 14062 89
* 1455 377
s 14064
= 7 14065
imp 14066 89
all 14067
imp 14068 89
* 1 14065
+ 14070 5
= 464 14071
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14069 14076
imp 14077 89
* 1455 127
s 14079
= 7 14080
imp 14081 89
all 14082
imp 14083 89
* 1 14080
+ 14085 5
= 240 14086
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
imp 14084 14091
imp 14092 89
imp 14078 14093
imp 14063 14094
* 1 516
imp 962 1671
imp 11949 14097
all 14098
spec 14099 6 5638
spec 14095 14096 14100
= 401 5
imp 14102 89
all 14103
imp 14104 89
= 14059 6
imp 14106 89
all 14107
imp 14108 89
imp 14105 14109
spec 175 6 5638
spec 14110 464 14111
mp 1165 14112 5638
mp 14058 14101 14113
= 401 986
imp 14115 89
all 14116
imp 14117 89
* 261 377
s 14119
= 7 14120
imp 14121 89
all 14122
imp 14123 89
* 1 14120
+ 14125 5
= 464 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14124 14131
imp 14132 89
= 1237 14065
imp 14134 89
all 14135
imp 14136 89
+ 14070 1235
= 464 14138
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
imp 14137 14143
imp 14144 89
imp 14133 14145
imp 14118 14146
* 381 464
s 14148
= 2080 14149
imp 14150 89
all 14151
imp 14152 89
* 1 14149
+ 14154 2078
= 516 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14153 14160
imp 14161 89
imp 962 14162
imp 5940 14163
all 14164
spec 14165 5 5638
spec 14147 1 14166
mp 1165 14167 5638
all 14099
imp 11992 996
all 14170
all 14171
imp 348 14133
imp 1787 14173
imp 14172 14174
= 169 4320
imp 14176 89
all 14177
imp 14178 89
* 168 986
s 14180
= 7 14181
imp 14182 89
all 14183
imp 14184 89
* 1 14181
+ 14186 5
= 1234 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
imp 14185 14192
imp 14193 89
imp 14194 962
imp 14179 14195
all 14196
all 14197
imp 1671 962
imp 11949 14199
imp 14198 14200
all 14201
* 168 1234
s 14203
= 7 14204
imp 14205 89
all 14206
imp 14207 89
* 1 14204
+ 14209 5
= 1435 14210
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 14208 14215
imp 14216 89
imp 14217 995
imp 852 14218
all 14219
all 14220
imp 867 995
imp 1003 14222
imp 14221 14223
all 14224
all 14225
* 168 1435
s 14227
= 7 14228
imp 14229 89
all 14230
imp 14231 89
* 1 14228
+ 14233 5
= 1517 14234
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 14232 14239
imp 14240 89
= 1234 860
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 858 14246
imp 14247 89
imp 14241 14248
imp 852 14249
all 14250
all 14251
= 516 908
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 906 14257
imp 14258 89
imp 14259 14194
imp 1003 14260
imp 14252 14261
all 14262
all 14263
all 14264
* 168 1517
s 14266
= 7 14267
imp 14268 89
all 14269
imp 14270 89
* 1 14267
+ 14272 5
= 1332 14273
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14271 14278
imp 14279 89
imp 14280 867
imp 852 14281
all 14282
all 14283
imp 1010 14217
imp 1003 14285
imp 14284 14286
all 14287
all 14288
all 14289
all 14290
= 1519 988
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 985 14296
imp 14297 89
imp 14298 867
imp 852 14299
all 14300
all 14301
= 1517 860
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 858 14307
imp 14308 89
imp 1010 14309
imp 1003 14310
imp 14302 14311
all 14312
all 14313
all 14314
all 14315
all 14316
spec 1019 240 5638
spec 14317 127 14318
spec 14291 112 14319
spec 14265 17 14320
spec 14226 1281 14321
spec 14202 5 14322
spec 14175 1 14323
mp 14169 14324 5638
mp 11859 14325 5638
mp 307 14326 5638
mp 1671 14168 14327
mp 14053 14114 14328
intro 14329
= 25 516
imp 14331 89
all 14332
imp 14333 89
imp 9236 89
imp 14335 14105
imp 121 14336
spec 210 5 5638
spec 14337 464 14338
= 401 6
imp 14340 89
all 14341
imp 14342 89
imp 14343 121
spec 667 5 5638
spec 14344 464 14345
mp 11859 14346 5638
mp 14334 14339 14347
mp 14038 14348 5638
mp 1165 14330 14349
mp 1099 5638 14350
intro 14351
* 17 1234
s 14353
+ 14354 1
s 6
* 14356 127
s 14357
= 14355 14358
imp 14359 89
all 14360
imp 14361 89
* 1 14358
+ 14363 14353
= 240 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14362 14369
imp 14370 89
subst 10154 5 464 5638 10237
* 11996 127
s 14373
= 1237 14374
imp 14375 89
all 14376
imp 14377 89
* 1 14374
+ 14379 1235
= 240 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14378 14385
imp 14386 89
* 1738 112
s 14388
= 7 14389
imp 14390 89
all 14391
imp 14392 89
* 1 14389
+ 14394 5
= 127 14395
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 14393 14400
imp 14401 89
= 3442 14389
imp 14403 89
all 14404
imp 14405 89
+ 14394 464
= 127 14407
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
imp 14406 14412
imp 14413 89
* 1482 127
s 14415
= 3908 14416
imp 14417 89
all 14418
imp 14419 89
* 1 14416
+ 14421 516
= 240 14422
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
imp 14420 14427
imp 14428 89
= 7 14416
imp 14430 89
all 14431
imp 14432 89
+ 14421 5
= 240 14434
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
imp 14433 14439
imp 14440 89
= 464 1
imp 14441 14442
imp 14429 14443
* 1487 240
s 14445
= 169 14446
imp 14447 89
all 14448
imp 14449 89
* 1 14446
+ 14451 17
= 377 14452
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 14450 14457
imp 14458 89
= 7 14446
imp 14460 89
all 14461
imp 14462 89
+ 14451 5
= 377 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 14463 14469
imp 14470 89
imp 14471 104
imp 14459 14472
all 14473
= 169 14120
imp 14475 89
all 14476
imp 14477 89
+ 14125 17
= 464 14479
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
imp 14478 14484
imp 14485 89
imp 14133 104
imp 14486 14487
all 14488
all 14489
= 516 329
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 327 14495
imp 14496 89
= 516 341
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 340 14502
imp 14503 89
imp 14504 104
imp 14497 14505
all 14506
all 14507
all 14508
spec 354 112 5638
spec 14509 17 14510
spec 14490 464 14511
spec 14474 377 14512
spec 14444 1 14513
* 1738 240
s 14515
= 3442 14516
imp 14517 89
all 14518
imp 14519 89
* 1 14516
+ 14521 464
= 377 14522
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
imp 14520 14527
imp 14528 89
= 3908 1738
imp 14530 89
all 14531
imp 14532 89
= 4222 1482
imp 14534 89
all 14535
imp 14536 89
* 1482 377
s 14538
= 7 14539
imp 14540 89
all 14541
imp 14542 89
* 1 14539
+ 14544 5
= 464 14545
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
imp 14543 14550
imp 14551 89
imp 14552 14441
imp 14537 14553
spec 14099 464 5638
spec 14554 377 14555
spec 92 1281 5638
mp 14533 14556 14557
mp 14529 14558 5638
mp 14414 14514 14559
= 169 781
imp 14561 89
all 14562
imp 14563 89
* 1 781
+ 14565 17
= 240 14566
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 14564 14571
imp 14572 89
subst 14573 5 464 5638 5638
mp 14402 14560 14574
subst 14387 377 1 14575 5638
subst 14371 464 5 14372 14576
mp 1099 5638 14577
intro 14578
mp 14038 14352 14579
intro 14580
dne 14581
intro 14582
intro 14583
gen 14584
gen 14585
mp 13784 5638 14586
mp 13799 14587 5638
intro 14588
mp 13802 14036 14589
intro 14590
mp 13805 13977 14591
intro 14592
mp 13975 13976 14593
intro 14594
intro 14595
mp 13815 5638 5638
intro 14597
intro 14598
mp 13817 5638 14599
intro 14600
dne 14601
mp 13815 14596 14602
intro 14603
mp 13799 5638 5638
intro 14605
intro 14606
mp 13817 5638 14607
intro 14608
dne 14609
mp 13799 14604 14610
intro 14611
mp 13818 14612 5638
mp 13934 5638 14613
intro 14614
gen 14615
mp 13820 5638 14616
intro 14617
dne 14618
mp 13904 5638 14619
intro 14620
gen 14621
mp 13823 13874 14622
intro 14623
dne 14624
intro 14625
mp 943 5638 5638
intro 14627
intro 14628
mp 1025 5638 14629
intro 14630
dne 14631
mp 943 14626 14632
intro 14633
mp 1023 5638 5638
intro 14635
intro 14636
mp 1025 5638 14637
intro 14638
dne 14639
mp 1023 14634 14640
intro 14641
mp 1026 5638 5638
intro 14643
intro 14644
mp 1028 5638 14645
intro 14646
dne 14647
mp 1026 14642 14648
intro 14649
mp 372 5638 5638
intro 14651
intro 14652
mp 1028 5638 14653
intro 14654
dne 14655
mp 372 14650 14656
intro 14657
mp 1029 14658 5638
mp 13811 5638 14659
intro 14660
gen 14661
mp 1031 5638 14662
intro 14663
dne 14664
mp 13781 5638 14665
intro 14666
gen 14667
mp 1034 5638 14668
intro 14669
dne 14670
intro 14671
gen 14672
gen 14673
gen 14674
mp 1066 13754 14675
intro 14676
* 261 464
s 14678
= 7 14679
imp 14680 89
all 14681
imp 14682 89
* 1 14679
+ 14684 5
= 516 14685
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 14683 14690
imp 14691 89
imp 14692 89
all 14693
imp 995 89
all 14695
imp 14696 89
= 1234 300
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 298 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
all 14707
spec 457 377 5638
spec 14708 240 14709
spec 14697 5 14710
= 169 14679
imp 14712 89
all 14713
imp 14714 89
+ 14684 17
= 516 14716
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
imp 14715 14721
imp 14722 89
* 238 516
s 14724
= 7 14725
imp 14726 89
all 14727
imp 14728 89
* 1 14725
+ 14730 5
= 986 14731
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 14729 14736
imp 14737 89
= 169 740
imp 14739 89
all 14740
imp 14741 89
* 1 740
+ 14743 17
= 377 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14742 14749
imp 14750 89
= 7 740
imp 14752 89
all 14753
imp 14754 89
+ 14743 5
= 377 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14755 14761
imp 14762 89
* 238 377
s 14764
= 169 14765
imp 14766 89
all 14767
imp 14768 89
* 1 14765
+ 14770 17
= 464 14771
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 14769 14776
imp 14777 89
= 7 14765
imp 14779 89
all 14780
imp 14781 89
+ 14770 5
= 464 14783
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 14782 14788
imp 14789 89
imp 14790 104
imp 14778 14791
* 241 464
s 14793
= 169 14794
imp 14795 89
all 14796
imp 14797 89
* 1 14794
+ 14799 17
= 516 14800
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 14798 14805
imp 14806 89
= 7 14794
imp 14808 89
all 14809
imp 14810 89
+ 14799 5
= 516 14812
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
imp 14811 14817
imp 14818 89
imp 14819 104
imp 14807 14820
all 14821
* 261 516
s 14823
= 169 14824
imp 14825 89
all 14826
imp 14827 89
* 1 14824
+ 14829 17
= 986 14830
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
imp 14828 14835
imp 14836 89
= 7 14824
imp 14838 89
all 14839
imp 14840 89
+ 14829 5
= 986 14842
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 14841 14847
imp 14848 89
imp 14849 104
imp 14837 14850
all 14851
all 14852
= 1234 329
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
imp 327 14858
imp 14859 89
= 1234 341
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 340 14865
imp 14866 89
imp 14867 104
imp 14860 14868
all 14869
all 14870
all 14871
spec 354 240 5638
spec 14872 127 14873
spec 14853 17 14874
spec 14822 1 14875
spec 14792 5 14876
= 401 127
imp 14878 89
all 14879
imp 14880 89
= 239 240
imp 14882 89
all 14883
imp 14884 89
imp 14738 14790
imp 14885 14886
imp 947 14195
all 14888
spec 14889 17 5638
spec 14887 1 14890
mp 14881 14891 5638
mp 14692 14892 5638
mp 14763 14877 14893
mp 14751 14894 5638
subst 14738 1 5 14895 5638
mp 14723 5638 14896
intro 14897
gen 14898
mp 14694 14711 14899
intro 14900
dne 14901
intro 14902
intro 14903
intro 14904
gen 14905
gen 14906
gen 14907
gen 14908
gen 14909
gen 14910
gen 14911
mp 1020 14677 14912
intro 14913
imp 724 683
imp 644 14915
all 14916
+ 240 17
+ 14918 1
= 14919 5
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 14917 14924
imp 14925 89
imp 14926 89
imp 644 14927
imp 14928 89
imp 14929 89
all 14930
+ 2734 1
= 14932 5
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 686 14937
imp 14938 89
imp 14939 89
imp 644 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
spec 696 113 5638
spec 14945 5 14946
imp 995 307
imp 515 14948
all 14949
all 14950
imp 14951 89
imp 586 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 962 915
imp 947 14961
all 14962
all 14963
imp 14964 89
all 14965
imp 9866 683
imp 644 14967
all 14968
imp 995 915
imp 515 14970
all 14971
all 14972
imp 14973 89
all 14974
imp 14975 89
imp 9047 14976
imp 14969 14977
imp 644 14978
imp 14194 915
imp 852 14980
all 14981
all 14982
imp 14983 89
all 14984
imp 14985 89
imp 9083 14986
imp 686 14987
imp 644 14988
all 14989
= 9320 5
imp 14991 89
all 14992
imp 14993 89
= 1435 860
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
imp 858 14999
imp 15000 89
imp 15001 915
imp 852 15002
all 15003
all 15004
imp 15005 89
all 15006
imp 15007 89
imp 14994 15008
imp 686 15009
imp 644 15010
all 15011
all 15012
spec 928 127 5638
spec 15013 112 15014
spec 14990 17 15015
spec 14979 1 15016
mp 644 15017 5638
mp 14917 15018 5638
= 2307 14918
imp 15020 89
all 15021
imp 15022 89
= 2450 2734
imp 15024 89
all 15025
imp 15026 89
imp 14936 9047
imp 15027 15028
spec 9086 13355 9088
spec 15029 1 15030
= 13355 13355
spec 15021 5 5638
refl 13355
law 15034
mp 15032 15033 15035
intro 15036
mp 15023 15031 15037
mp 14923 15038 5638
mp 9862 15019 15039
= 1419 1170
imp 15041 89
all 15042
imp 15043 89
+ 1175 240
= 17 15045
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
imp 15044 15050
imp 15051 89
imp 14194 307
imp 1165 15053
all 15054
all 15055
imp 15056 89
imp 15052 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
* 241 112
s 15066
= 239 15067
imp 15068 89
all 15069
imp 15070 89
* 1 15067
+ 15072 127
= 5 15073
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 15071 15078
imp 15079 89
= 127 1664
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
imp 1662 15085
imp 15086 89
= 112 1664
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 1662 15092
imp 15093 89
imp 15087 15094
imp 515 15095
all 15096
all 15097
imp 15098 89
imp 15080 15099
imp 15100 89
imp 15101 89
all 15102
imp 9866 772
imp 644 15104
all 15105
= 8 377
imp 15107 89
all 15108
imp 15109 89
imp 15110 838
imp 644 15111
all 15112
* 459 127
s 15114
= 169 15115
imp 15116 89
all 15117
imp 15118 89
* 1 15115
+ 15120 17
= 5 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 15119 15126
imp 15127 89
= 240 860
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
imp 858 15133
imp 15134 89
imp 15135 874
imp 1165 15136
all 15137
all 15138
imp 15139 89
imp 15128 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 679 15145
imp 15113 15146
imp 834 15147
imp 679 728
imp 644 15149
all 15150
= 5 14744
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 14742 15156
imp 15157 89
= 377 955
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 953 15163
imp 15164 89
= 112 955
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
imp 953 15170
imp 15171 89
imp 15165 15172
imp 852 15173
all 15174
all 15175
imp 15176 89
imp 15158 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 724 15182
imp 15151 15183
imp 720 15184
all 15185
spec 890 1 5638
spec 889 5 15187
spec 15186 112 15188
spec 15148 17 15189
mp 640 15190 5638
mp 15106 15191 5638
= 14932 17
imp 15193 89
all 15194
imp 15195 89
= 113 2734
imp 15197 89
all 15198
imp 15199 89
+ 464 127
= 128 15201
imp 15202 89
all 15203
imp 15204 89
+ 15201 1
= 15206 5
imp 15207 89
all 15208
imp 15209 89
imp 15210 900
imp 15205 15211
imp 108 9862
imp 10110 15213
all 15214
spec 125 17 5638
spec 15215 14918 15216
spec 15212 5 15217
+ 17 240
= 15219 14918
spec 15198 240 5638
spec 13306 240 13307
mp 15220 15221 15222
intro 15223
mp 15200 15218 15224
mp 15196 15225 5638
mp 117 15192 15226
= 2962 1283
imp 15228 89
all 15229
imp 15230 89
+ 1288 377
= 17 15232
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15231 15237
imp 15238 89
imp 14217 307
imp 1277 15240
all 15241
all 15242
imp 15243 89
imp 15239 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
spec 15250 1 5638
imp 995 15094
imp 515 15254
all 15255
all 15256
imp 15257 89
imp 15080 15258
imp 15259 89
spec 15060 17 5638
mp 15080 5638 5638
= 401 516
imp 15263 89
all 15264
imp 15265 89
= 240 14126
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
imp 14124 15271
imp 15272 89
= 127 14126
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
imp 14124 15278
imp 15279 89
imp 15273 15280
imp 15266 15281
= 240 955
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
imp 953 15287
imp 15288 89
imp 15165 15289
imp 1277 15290
all 15291
spec 15292 5 5638
spec 15282 1 15293
mp 515 15294 5638
= 7 1441
imp 15296 89
all 15297
imp 15298 89
+ 1446 5
= 1234 15300
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
imp 15299 15305
imp 15306 89
imp 15307 15273
imp 15266 15308
imp 14217 15165
imp 1277 15310
all 15311
spec 15312 5 5638
spec 15309 1 15313
mp 515 15314 5638
mp 995 15315 5638
mp 15087 15295 15316
intro 15317
intro 15318
gen 15319
gen 15320
mp 15257 15262 15321
intro 15322
mp 15260 15261 15323
intro 15324
mp 15062 15253 15325
intro 15326
intro 15327
mp 15098 5638 5638
intro 15329
intro 15330
mp 15100 5638 15331
intro 15332
dne 15333
mp 15098 15328 15334
intro 15335
intro 15262
intro 15337
mp 15100 5638 15338
intro 15339
dne 15340
mp 15080 15336 15341
intro 15342
mp 15101 15343 5638
mp 15252 5638 15344
intro 15345
gen 15346
mp 15103 15227 15347
intro 15348
dne 15349
mp 15065 5638 15350
intro 15351
gen 15352
mp 14966 15040 15353
intro 15354
dne 15355
intro 15356
mp 14923 5638 5638
intro 15358
intro 15359
mp 14925 5638 15360
intro 15361
dne 15362
mp 14923 15357 15363
intro 15364
mp 14917 5638 5638
intro 15366
intro 15367
mp 14925 5638 15368
intro 15369
dne 15370
mp 14917 15365 15371
intro 15372
mp 14926 5638 5638
intro 15374
intro 15375
mp 14928 5638 15376
intro 15377
dne 15378
mp 14926 15373 15379
intro 15380
mp 644 5638 5638
intro 15382
intro 15383
mp 14928 5638 15384
intro 15385
dne 15386
mp 644 15381 15387
intro 15388
mp 14929 15389 5638
mp 14960 5638 15390
intro 15391
gen 15392
mp 14931 14947 15393
intro 15394
dne 15395
gen 15396
gen 15397
gen 15398
gen 15399
mp 979 14914 15400
intro 15401
= 169 127
imp 15403 89
all 15404
imp 15405 89
imp 962 15094
imp 15406 15407
all 15408
all 15409
imp 15410 89
all 15411
imp 15412 89
imp 679 15413
all 15414
= 25 17
imp 15416 89
all 15417
imp 15418 89
spec 15414 5 5638
spec 92 5 5638
mp 15419 15420 15421
intro 15422
= 169 238
imp 15424 89
all 15425
imp 15426 89
imp 15427 15407
all 15428
all 15429
imp 15430 89
all 15431
imp 15432 89
imp 779 15433
imp 15414 15434
all 15435
= 2 17
imp 15437 89
all 15438
imp 15439 89
imp 376 916
all 15441
all 15442
imp 15443 89
all 15444
imp 15445 89
imp 15440 15446
ind 15414
= 0 300
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 298 15453
imp 15454 89
imp 1671 15455
imp 376 15456
all 15457
all 15458
spec 15444 0 5638
= 169 17
imp 15461 89
all 15462
imp 15463 89
spec 181 5 5638
= 401 0
imp 15466 89
all 15467
imp 15468 89
imp 97 14105
imp 15469 15470
= 239 17
imp 15472 89
all 15473
imp 15474 89
= 239 5
imp 15476 89
all 15477
imp 15478 89
imp 108 15479
imp 15475 15480
all 15481
spec 125 6 5638
spec 15482 0 15483
spec 15471 5 15484
mp 376 15485 5638
spec 97 5 5638
mp 15440 15486 15487
mp 15464 15465 15488
intro 15489
dne 15490
intro 15491
intro 15492
gen 15493
gen 15494
mp 15459 15460 15495
intro 15496
intro 15497
mp 15447 15448 15498
mp 679 5638 5638
= 169 241
imp 15501 89
all 15502
imp 15503 89
imp 995 874
imp 15504 15505
all 15506
all 15507
imp 15508 89
all 15509
imp 15510 89
imp 14133 89
all 15512
imp 962 89
all 15514
imp 15515 89
= 986 300
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 298 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
all 15526
spec 457 240 5638
spec 15527 127 15528
spec 15516 5 15529
imp 14194 15172
imp 463 15531
all 15532
all 15533
imp 15534 89
all 15535
imp 15536 89
* 238 240
s 15538
= 169 15539
imp 15540 89
all 15541
imp 15542 89
* 1 15539
+ 15544 17
= 5 15545
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
imp 15543 15550
imp 15551 89
imp 15289 15172
imp 947 15553
all 15554
all 15555
imp 15556 89
imp 15552 15557
imp 15558 89
imp 15559 89
all 15560
imp 9866 2702
imp 644 15562
all 15563
* 241 377
s 15565
= 169 15566
imp 15567 89
all 15568
imp 15569 89
* 1 15566
+ 15571 17
= 5 15572
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
imp 15570 15577
imp 15578 89
= 377 988
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
imp 985 15584
imp 15585 89
= 112 988
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 985 15591
imp 15592 89
imp 15586 15593
imp 515 15594
all 15595
all 15596
imp 15597 89
imp 15579 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 9866 15603
imp 15564 15604
imp 2058 15605
imp 679 7173
imp 644 15607
all 15608
= 5 14716
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 14715 15614
imp 15615 89
= 464 14187
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 14185 15621
imp 15622 89
= 112 14187
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
imp 14185 15628
imp 15629 89
imp 15623 15630
imp 852 15631
all 15632
all 15633
imp 15634 89
imp 15616 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15110 15640
imp 15609 15641
imp 1932 15642
all 15643
= 516 860
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 858 15649
imp 15650 89
imp 15651 874
imp 852 15652
all 15653
all 15654
imp 15655 89
imp 848 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 679 15661
imp 841 15662
imp 834 15663
all 15664
all 15665
spec 890 5 5638
spec 15666 112 15667
spec 15644 17 15668
spec 15606 1 15669
mp 720 15670 5638
= 8 464
imp 15672 89
all 15673
imp 15674 89
imp 15675 2702
imp 644 15676
spec 15677 1 5638
mp 644 15678 5638
= 128 377
imp 15680 89
all 15681
imp 15682 89
= 25 240
imp 15684 89
all 15685
imp 15686 89
imp 9862 108
imp 15687 15688
spec 125 1 5638
spec 124 112 15690
spec 15689 240 15691
mp 724 15692 5638
mp 15683 15693 5638
mp 15110 15679 15694
intro 15695
intro 15696
gen 15697
mp 731 15671 15698
= 1591 127
imp 15700 89
all 15701
imp 15702 89
imp 14994 108
imp 14334 15704
spec 124 377 15690
spec 15705 112 15706
* 238 464
s 15708
= 7 15709
imp 15710 89
all 15711
imp 15712 89
* 1 15709
+ 15714 5
= 516 15715
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 15713 15720
imp 15721 89
= 8 516
imp 15723 89
all 15724
imp 15725 89
imp 15722 15726
= 8 986
imp 15728 89
all 15729
imp 15730 89
imp 995 15731
all 15732
= 8 1234
imp 15734 89
all 15735
imp 15736 89
imp 14704 15737
all 15738
all 15739
spec 895 377 5638
spec 15740 240 15741
spec 15733 17 15742
spec 15727 1 15743
mp 14133 15744 5638
mp 15675 15707 15745
mp 15703 15746 5638
mp 724 15699 15747
imp 14217 15593
imp 13054 15749
all 15750
all 15751
imp 15752 89
all 15753
imp 15754 89
spec 15753 1 5638
= 5 240
imp 15757 89
= 401 464
imp 15759 89
all 15760
imp 15761 89
= 377 14842
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
imp 14841 15767
imp 15768 89
= 127 14842
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
imp 14841 15774
imp 15775 89
imp 15769 15776
imp 15762 15777
= 240 14187
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 14185 15783
imp 15784 89
imp 15623 15785
imp 1165 15786
all 15787
spec 15788 5 5638
spec 15778 1 15789
mp 947 15790 5638
= 7 2983
imp 15792 89
all 15793
imp 15794 89
+ 2988 5
= 1435 15796
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
imp 15795 15801
imp 15802 89
imp 15803 15769
imp 15762 15804
imp 14241 15623
imp 1165 15806
all 15807
spec 15808 5 5638
spec 15805 1 15809
mp 947 15810 5638
mp 14194 15811 5638
mp 15289 15791 15812
intro 15813
= 25 377
imp 15815 89
all 15816
imp 15817 89
spec 14337 240 14338
spec 14344 240 14345
mp 463 15820 5638
mp 15818 15819 15821
mp 15758 15822 5638
mp 947 15814 15823
mp 15172 5638 15824
intro 15825
* 6 516
s 15827
= 169 15828
imp 15829 89
all 15830
imp 15831 89
* 1 15828
+ 15833 17
= 127 15834
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 15832 15839
imp 15840 89
subst 10154 5 240 5638 10237
* 459 986
s 15843
= 7 15844
imp 15845 89
all 15846
imp 15847 89
* 1 15844
+ 15849 5
= 1234 15850
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
imp 15848 15855
imp 15856 89
* 1281 516
s 15858
= 7 15859
imp 15860 89
all 15861
imp 15862 89
* 1 15859
+ 15864 5
= 127 15865
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 15863 15870
imp 15871 89
= 239 15844
imp 15873 89
all 15874
imp 15875 89
+ 15849 127
= 1234 15877
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 15876 15882
imp 15883 89
* 1281 1234
s 15885
= 1419 15886
imp 15887 89
all 15888
imp 15889 89
* 1 15886
+ 15891 240
= 1435 15892
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
imp 15890 15897
imp 15898 89
= 7 15886
imp 15900 89
all 15901
imp 15902 89
+ 15891 5
= 1435 15904
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
imp 15903 15909
imp 15910 89
imp 15911 9867
imp 15899 15912
* 1738 1435
s 15914
= 169 15915
imp 15916 89
all 15917
imp 15918 89
* 1 15915
+ 15920 17
= 1517 15921
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
imp 15919 15926
imp 15927 89
= 7 15915
imp 15929 89
all 15930
imp 15931 89
+ 15920 5
= 1517 15933
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
imp 15932 15938
imp 15939 89
imp 15940 104
imp 15928 15941
all 15942
= 7 3926
imp 15944 89
all 15945
imp 15946 89
+ 3931 5
= 1332 15948
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
imp 15947 15953
imp 15954 89
imp 15955 104
imp 3939 15956
all 15957
all 15958
= 1519 329
imp 15960 89
all 15961
imp 15962 89
imp 15963 89
imp 327 15964
imp 15965 89
= 1519 341
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
imp 340 15971
imp 15972 89
imp 15973 104
imp 15966 15974
all 15975
all 15976
all 15977
spec 354 986 5638
spec 15978 516 15979
spec 15959 240 15980
spec 15943 112 15981
spec 15913 1 15982
mp 15884 15983 5638
mp 15857 15984 5638
subst 15872 112 1 15985 5638
intro 15986
* 6 1234
s 15988
= 169 15989
imp 15990 89
all 15991
imp 15992 89
* 1 15989
+ 15994 17
= 1435 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15993 16000
imp 16001 89
refl 240
law 16003
subst 7174 240 5 15842 16004
subst 16002 5 240 16005 5638
mp 15857 15987 16006
subst 15841 240 5 15842 16007
mp 15172 5638 16008
intro 16009
mp 15758 15826 16010
intro 16011
dne 16012
intro 16013
intro 16014
gen 16015
gen 16016
mp 15534 15756 16017
intro 16018
intro 16019
mp 15556 5638 5638
intro 16021
intro 16022
mp 15558 5638 16023
intro 16024
dne 16025
mp 15556 16020 16026
intro 16027
mp 15552 5638 5638
intro 16029
intro 16030
mp 15558 5638 16031
intro 16032
dne 16033
mp 15552 16028 16034
intro 16035
mp 15559 16036 5638
mp 15755 5638 16037
intro 16038
gen 16039
mp 15561 15748 16040
intro 16041
dne 16042
mp 15537 5638 16043
intro 16044
gen 16045
mp 15513 15530 16046
intro 16047
dne 16048
mp 15511 5638 16049
intro 16050
gen 16051
mp 15412 15500 16052
intro 16053
dne 16054
intro 16055
= 25 168
imp 16057 89
all 16058
imp 16059 89
imp 186 108
imp 16060 16061
spec 124 193 15690
spec 16062 17 16063
spec 102 1 5638
mp 102 16064 16065
mp 779 16066 5638
mp 679 16056 16067
intro 16068
intro 16069
gen 16070
mp 15436 15499 16071
mp 15415 15423 16072
intro 16073
intro 16074
intro 16075
gen 16076
gen 16077
gen 16078
gen 16079
mp 929 15402 16080
intro 16081
mp 304 5638 5638
intro 16083
intro 16084
mp 306 5638 16085
intro 16086
dne 16087
+ 5 299
= 16089 127
spec 15685 299 5638
* 5 323
+ 17 16092
= 16093 1
refl 127
law 16095
subst 3579 127 300 5638 16096
= 25 42
spec 15 5 5638
spec 16098 299 16099
subst 16094 300 127 16097 16100
mp 16090 16091 16101
intro 16102
mp 15687 5638 16103
intro 16104
gen 16105
mp 303 16088 16106
intro 16107
dne 16108
intro 16109
gen 16110
gen 16111
gen 16112
gen 16113
mp 896 16082 16114
intro 16115
* 6 240
s 16117
* 16118 1
* 15539 17
s 16120
= 16119 16121
imp 16122 89
all 16123
imp 16124 89
imp 3114 16125
all 16126
imp 16127 89
all 16128
imp 204 728
imp 644 16130
all 16131
* 6 377
s 16133
* 16134 1
* 14120 17
s 16136
= 16135 16137
imp 16138 89
all 16139
imp 16140 89
imp 779 16141
all 16142
imp 16143 89
all 16144
imp 16145 89
imp 16132 16146
imp 720 16147
spec 796 17 5638
spec 16148 5 16149
mp 834 16150 5638
mp 841 16151 5638
= 401 15539
imp 16153 89
all 16154
imp 16155 89
+ 15544 112
= 5 16157
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 16156 16162
imp 16163 89
imp 962 15172
imp 947 16165
all 16166
all 16167
imp 16168 89
imp 16164 16169
imp 16170 89
imp 16171 89
all 16172
imp 16173 89
* 323 5
s 16175
* 322 240
+ 16177 17
* 16176 16178
+ 240 16179
= 16180 329
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
imp 327 16185
imp 16186 89
* 15566 112
s 16188
* 15565 464
+ 16190 127
* 16189 16191
+ 464 16192
= 16193 860
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 858 16198
imp 16199 89
imp 867 16200
imp 852 16201
all 16202
all 16203
imp 16204 89
imp 16187 16205
imp 16206 89
s 308
* 293 127
+ 16209 5
* 16208 16210
+ 127 16211
spec 16172 16212 5638
= 25 322
imp 16214 89
all 16215
imp 16216 89
imp 121 14343
spec 175 5 5638
spec 16218 293 16219
= 128 322
imp 16221 89
all 16222
imp 16223 89
imp 9862 121
imp 10055 16225
imp 108 900
imp 1314 16227
all 16228
spec 125 5 5638
spec 16229 112 16230
spec 16226 293 16231
mp 9858 16232 5638
+ 9087 1
= 16234 322
imp 16235 89
all 16236
imp 16237 89
= 128 9087
imp 16239 89
all 16240
imp 16241 89
= 9056 5
imp 16243 89
all 16244
imp 16245 89
imp 16246 9862
imp 9064 16247
imp 108 9047
imp 9908 16249
all 16250
spec 125 112 5638
spec 16251 13978 16252
spec 16248 293 16253
= 112 13978
imp 9867 9862
spec 110 112 5638
spec 16256 13978 16257
= 1 9087
spec 56 112 5638
refl 13978
law 16261
subst 16259 13978 112 16260 16262
mp 16255 16258 16263
mp 16242 16254 16264
= 128 127
imp 16266 89
all 16267
imp 16268 89
= 430 261
imp 16270 89
all 16271
imp 16272 89
= 430 238
imp 16274 89
all 16275
imp 16276 89
= 9056 246
imp 16278 89
all 16279
imp 16280 89
imp 9862 16281
imp 16277 16282
= 430 241
imp 16284 89
all 16285
imp 16286 89
= 9145 536
imp 16288 89
all 16289
imp 16290 89
imp 108 16291
imp 16287 16292
all 16293
spec 9160 168 9161
spec 16294 112 16295
spec 16283 112 16296
spec 434 17 5638
mp 16273 16297 16298
spec 92 112 5638
mp 16269 16299 16300
mp 16238 16265 16301
mp 16224 16233 16302
mp 16217 16220 16303
mp 327 5638 16304
* 1 16210
+ 16306 127
* 16307 294
+ 16308 5
= 16212 16309
spec 16182 16307 5638
s 811
* 16312 16178
+ 240 16313
* 1 16178
+ 16315 240
* 16316 323
+ 16317 17
= 16314 16318
* 15539 1
s 16320
* 15538 377
+ 16322 5
* 16321 16323
+ 377 16324
* 1 16323
+ 16326 377
* 16327 15539
+ 16328 5
= 16325 16329
all 16330
* 15566 1
s 16332
* 15565 17
+ 16334 5
* 16333 16335
+ 17 16336
* 1 16335
+ 16338 17
* 16339 15566
+ 16340 5
= 16337 16341
all 16342
all 16343
spec 809 293 5638
spec 16344 127 16345
spec 16331 5 16346
spec 16319 1 16347
mp 16310 16311 16348
intro 16349
mp 16184 16305 16350
intro 16351
mp 16187 5638 16352
* 854 1
= 16354 16192
imp 16355 89
all 16356
imp 16357 89
* 14679 1
= 16359 5
imp 16360 89
all 16361
imp 16362 89
+ 516 5
= 16364 14716
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 14715 16369
imp 16370 89
imp 16363 16371
imp 14723 16372
+ 16322 112
* 16121 16374
= 169 14725
imp 16376 89
all 16377
imp 16378 89
+ 14730 17
= 986 16380
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
imp 16379 16385
imp 16386 89
* 14725 1
= 16388 5
imp 16389 89
all 16390
imp 16391 89
+ 986 5
= 16393 16380
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16379 16398
imp 16399 89
imp 16392 16400
imp 16387 16401
all 16402
* 1441 1
= 16404 5
imp 16405 89
all 16406
imp 16407 89
+ 1234 5
= 16409 1447
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
imp 1445 16414
imp 16415 89
imp 16408 16416
imp 1454 16417
all 16418
all 16419
= 1435 329
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
imp 327 16425
imp 16426 89
+ 1435 5
= 16428 329
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 327 16433
imp 16434 89
imp 815 16435
imp 16427 16436
all 16437
all 16438
all 16439
spec 829 377 5638
spec 16440 240 16441
spec 16420 5 16442
spec 16403 1 16443
spec 16373 16375 16444
mp 867 16445 5638
= 16354 16189
imp 16447 89
all 16448
imp 16449 89
* 459 464
s 16451
* 16452 127
s 16453
= 16359 16454
imp 16455 89
all 16456
imp 16457 89
* 16454 5
= 16359 16459
imp 16460 89
all 16461
imp 16462 89
imp 16458 16463
= 16388 17
imp 16465 89
all 16466
imp 16467 89
= 16388 69
imp 16469 89
all 16470
imp 16471 89
imp 16468 16472
all 16473
spec 664 16118 5638
spec 16474 16121 16475
spec 16464 16374 16476
= 7 377
imp 16478 89
all 16479
imp 16480 89
* 6 464
s 16482
* 16483 1
= 16484 16454
imp 16485 89
all 16486
imp 16487 89
imp 16481 16488
spec 16489 5 5638
mp 852 16490 5638
mp 16450 16477 16491
mp 16358 16446 16492
intro 16493
intro 16494
gen 16495
gen 16496
mp 16204 16353 16497
intro 16498
mp 16207 16213 16499
intro 16500
mp 16174 5638 16501
intro 16502
gen 16503
mp 16129 16152 16504
intro 16505
dne 16506
intro 16507
intro 16508
intro 16509
gen 16510
gen 16511
gen 16512
gen 16513
mp 891 16116 16514
intro 16515
mp 327 5638 5638
intro 16517
intro 16518
mp 335 5638 16519
intro 16520
dne 16521
mp 327 5638 16522
mp 333 5638 5638
intro 16524
intro 16525
mp 335 5638 16526
intro 16527
dne 16528
+ 377 17
= 16530 16157
imp 16531 89
all 16532
imp 16533 89
= 16320 17
imp 16535 89
all 16536
+ 464 112
+ 15571 127
= 16538 16539
imp 16540 89
all 16541
imp 16542 89
* 8 15539
+ 16544 112
= 16530 16545
spec 16541 8 5638
* 18 15566
+ 16548 127
= 13305 16549
* 5 15539
+ 16551 112
= 1 464
refl 377
law 16554
subst 16553 377 16552 5638 16555
* 17 15566
+ 16557 127
+ 16558 1
= 16559 16549
* 15566 5
= 1 16561
refl 16320
law 16563
subst 16562 16320 17 5638 16564
subst 2583 17 16320 16565 7232
+ 16558 16561
= 16567 1
* 1 12372
* 5 12372
+ 605 112
+ 16570 16571
+ 5 16572
+ 12363 16573
+ 16569 16574
+ 1 16575
= 1 16549
= 16549 1
+ 16570 605
+ 5 16579
+ 12363 16580
+ 16569 16581
+ 1 16582
+ 16583 112
* 240 377
* 5 16585
* 17 16585
* 17 377
+ 16587 16588
+ 17 16589
+ 378 16590
+ 16586 16591
+ 5 16592
+ 16593 127
= 16594 1
+ 16582 112
+ 1 16596
+ 16592 127
+ 5 16598
= 16599 8
= 16598 1
+ 16581 112
+ 16569 16602
+ 16591 127
+ 16586 16604
+ 16586 1
= 16605 16606
= 16604 1
+ 16580 112
+ 12363 16609
+ 16590 127
+ 378 16611
+ 378 1
= 16612 16613
= 16611 1
+ 16579 112
+ 5 16616
+ 16589 127
+ 17 16618
= 16619 25
+ 16589 1
+ 16588 1
+ 16587 16622
= 16621 16623
* 377 464
* 112 16625
+ 16626 5
+ 16627 1
+ 16626 8
= 16628 16629
all 16630
spec 23 16570 5638
spec 16631 605 16632
spec 16624 112 16633
refl 16617
law 16635
subst 16620 16616 16572 16634 16636
+ 16590 1
+ 17 16621
= 16638 16639
+ 112 8
= 159 16641
all 16642
spec 23 5 5638
spec 16643 16579 16644
spec 16640 112 16645
subst 16615 16617 16573 16637 16646
refl 16610
law 16648
subst 16614 16609 16573 16647 16649
+ 16591 1
+ 378 16638
= 16651 16652
+ 11779 5
+ 16654 1
+ 11779 8
= 16655 16656
all 16657
spec 23 12363 5638
spec 16658 16580 16659
spec 16653 112 16660
subst 16608 16610 16574 16650 16661
refl 16603
law 16663
subst 16607 16602 16574 16662 16664
+ 16592 1
+ 16586 16651
= 16666 16667
* 17 16625
+ 16669 5
+ 16670 1
+ 16669 8
= 16671 16672
all 16673
spec 23 16569 5638
spec 16674 16581 16675
spec 16668 112 16676
subst 16601 16603 16575 16665 16677
refl 16597
law 16679
subst 16600 16596 16575 16678 16680
+ 16593 1
+ 5 16666
= 16682 16683
spec 23 1 5638
spec 22 16582 16685
spec 16684 112 16686
subst 16595 16597 16576 16681 16687
+ 1 127
= 16549 16689
= 16548 1
+ 12372 240
+ 51 16692
* 13 16693
+ 5 17
+ 16585 377
+ 51 16696
* 16695 16697
= 16698 1
+ 16569 12363
+ 1 16700
+ 16701 16580
+ 16586 378
+ 5 16703
+ 16704 16590
= 16705 1
+ 16700 16580
+ 1 16707
+ 16703 16590
+ 5 16709
= 16710 8
+ 16703 1
+ 16586 16613
= 16712 16713
spec 16674 12363 16675
spec 16714 16580 16715
refl 16708
law 16717
subst 16711 16707 16582 16716 16718
+ 16704 1
+ 5 16712
= 16720 16721
spec 22 16700 16685
spec 16722 16580 16723
subst 16706 16708 16583 16719 16724
* 1 16693
* 5 16693
+ 16726 16727
* 5 16697
* 17 16697
+ 16729 16730
= 16731 1
+ 16701 16727
+ 16704 16730
= 16734 16720
= 16730 1
* 5 51
* 5 16692
+ 16737 16738
* 17 51
* 17 16696
+ 16740 16741
= 16742 1
+ 5 16738
+ 17 16741
= 16745 25
+ 16585 1
* 17 16747
+ 16587 70
= 16748 16749
* 112 8
+ 148 653
= 16751 16752
all 16753
spec 74 5 5638
spec 16754 12372 16755
spec 16750 240 16756
refl 16744
law 16758
subst 16746 16738 16579 16757 16759
+ 1 16741
= 16742 16761
refl 16739
law 16763
subst 16762 16737 5 13000 16764
subst 16743 16744 16580 16760 16765
* 17 430
+ 16740 70
= 16767 16768
spec 16754 51 16755
spec 16769 16692 16770
subst 16736 16739 16580 16766 16771
refl 16733
law 16773
subst 16735 16727 16580 16772 16774
+ 1 16730
= 16731 16776
= 16729 1
* 1 16692
+ 52 16779
* 5 16696
+ 16737 16781
= 16782 1
+ 1 16779
+ 5 16781
= 16785 8
* 5 16747
+ 16586 59
= 16787 16788
spec 74 1 5638
spec 73 12372 16790
spec 16789 240 16791
refl 16784
law 16793
subst 16786 16779 16700 16792 16794
+ 1 16781
= 16782 16796
spec 53 1 5638
refl 16780
law 16799
subst 16797 52 1 16798 16800
subst 16783 16784 16701 16795 16801
* 5 430
+ 16737 59
= 16803 16804
spec 73 51 16790
spec 16805 16692 16806
subst 16778 16780 16701 16802 16807
refl 16728
law 16809
subst 16777 16726 16701 16808 16810
subst 16732 16733 16702 16775 16811
* 16695 1
+ 59 70
= 16813 16814
spec 80 1 5638
spec 79 5 16816
spec 16815 16693 16817
subst 16699 16728 16702 16812 16818
subst 16699 16702 16583 16725 16819
* 13 15539
* 16695 15566
= 16822 16813
= 15566 1
+ 16692 51
+ 16696 51
= 16826 1
+ 51 240
+ 12372 16828
+ 16585 430
+ 51 16747
= 16830 16831
+ 16625 8
+ 16625 1
+ 5 16834
= 16833 16835
all 16836
spec 34 12372 5638
spec 16837 51 16838
spec 16832 240 16839
+ 12372 5910
+ 16585 5667
= 16842 16747
+ 1 377
= 2450 16844
spec 15 240 5638
spec 16845 51 16846
refl 16841
law 16848
subst 16843 5910 16828 16847 16849
+ 16696 1
+ 16585 2450
= 16851 16852
+ 16625 5
+ 16854 1
= 16855 16833
all 16856
spec 23 12372 5638
spec 16857 240 16858
spec 16853 51 16859
subst 16827 16841 16829 16850 16860
subst 16827 16829 16693 16840 16861
s 16692
= 1 16826
+ 16692 0
s 16865
+ 16696 0
s 16867
= 16868 193
add0 16692
law 16870
refl 16866
law 16872
subst 16869 16865 16692 16871 16873
addS 16692 0
law 16875
subst 16827 16866 16863 16874 16876
refl 16825
law 16878
subst 16864 16825 16863 16877 16879
= 15566 193
= 15565 1
* 13333 240
* 16828 377
= 16884 1
+ 240 12372
spec 16845 12372 16846
+ 9055 12372
+ 1420 16585
+ 1 16585
= 16889 16890
spec 56 240 5638
refl 16888
law 16893
subst 16891 9055 240 16892 16894
* 16828 1
+ 55 1268
= 16896 16897
+ 51 5
* 16899 1
+ 55 59
= 16900 16901
all 16902
spec 80 51 5638
spec 16903 127 16904
spec 16898 240 16905
subst 16885 16888 16886 16895 16906
subst 16885 16886 16692 16887 16907
= 15565 13086
= 241 1
= 1 5910
= 5910 1
+ 127 0
s 16913
= 12911 193
add0 127
law 16916
refl 16914
law 16918
subst 16915 16913 127 16917 16919
addS 127 0
law 16921
subst 16912 16914 238 16920 16922
refl 1856
law 16924
subst 16911 1856 238 16923 16925
subst 16910 1856 13333 13348 16926
refl 15538
law 16928
subst 16909 238 13333 16927 16929
subst 16882 16883 16692 16908 16930
refl 15539
law 16932
subst 16881 15538 16692 16931 16933
subst 16824 16863 16825 16880 16934
subst 16824 16825 16693 16862 16935
refl 16821
law 16937
subst 16823 15539 16693 16936 16938
= 16548 15571
spec 16098 1 16099
refl 16544
law 16942
subst 16940 8 13 16941 16943
subst 16691 16821 16694 16939 16944
subst 16691 16694 16583 16820 16945
refl 16545
law 16947
subst 16690 16544 16583 16946 16948
subst 16578 16584 16576 16688 16949
subst 16577 16545 16576 16950 16948
+ 16573 16701
+ 16588 127
+ 16587 16953
+ 17 16954
+ 16955 16704
= 16956 1
+ 12363 16572
+ 16569 16958
+ 1 16959
+ 5 16960
+ 378 16954
+ 16586 16962
+ 5 16963
+ 17 16964
= 16965 1
+ 5 16959
+ 1 16967
+ 17 16963
+ 5 16969
= 16970 8
= 16969 1
+ 5 16958
+ 16569 16973
+ 17 16962
+ 16586 16975
= 16976 16606
+ 17 16613
+ 378 25
= 16978 16979
+ 5 113
= 16641 16981
all 16982
spec 34 5 5638
spec 16983 12363 16984
spec 16980 16572 16985
refl 16974
law 16987
subst 16977 16973 16574 16986 16988
+ 17 16606
+ 16586 25
= 16990 16991
spec 16983 16569 16984
spec 16992 16958 16993
subst 16972 16974 16575 16989 16994
refl 16968
law 16996
subst 16971 16967 16575 16995 16997
spec 16983 1 16984
spec 32 16959 16999
subst 16966 16968 16576 16998 17000
+ 16572 16701
+ 5 17002
+ 16954 16704
+ 17 17004
= 17005 25
= 17004 1
+ 12363 16571
+ 16569 17008
+ 1 17009
+ 16570 17010
+ 378 16953
+ 16586 17012
+ 5 17013
+ 16587 17014
= 17015 1
+ 16570 17009
+ 1 17017
+ 16587 17013
+ 5 17019
= 17020 8
= 17019 1
+ 16570 17008
+ 16569 17023
+ 16587 17012
+ 16586 17025
= 17026 16606
+ 16587 16613
+ 16587 1
+ 378 17029
= 17028 17030
+ 16626 1
+ 5 17032
= 16629 17033
all 17034
spec 34 16570 5638
spec 17035 12363 17036
spec 17031 16571 17037
refl 17024
law 17039
subst 17027 17023 16958 17038 17040
+ 16587 16606
+ 16586 17029
= 17042 17043
spec 17035 16569 17036
spec 17044 17008 17045
subst 17022 17024 16959 17041 17046
refl 17018
law 17048
subst 17021 17017 16959 17047 17049
+ 16587 8
+ 5 17029
= 17051 17052
spec 17035 1 17036
spec 17053 17009 17054
subst 17016 17018 16960 17050 17055
+ 16571 16701
+ 16570 17057
+ 16953 16704
+ 16587 17059
= 17060 17029
= 17059 1
+ 12363 112
+ 16569 17063
+ 1 17064
+ 605 17065
+ 378 127
+ 16586 17067
+ 5 17068
+ 16588 17069
= 17070 1
+ 605 17064
+ 1 17072
+ 16588 17068
+ 5 17074
= 17075 8
= 17074 1
+ 605 17063
+ 16569 17078
+ 16588 17067
+ 16586 17080
= 17081 16606
+ 16588 16613
+ 378 16622
= 17083 17084
+ 13708 8
+ 13708 1
+ 5 17087
= 17086 17088
all 17089
spec 34 605 5638
spec 17090 12363 17091
spec 17085 112 17092
refl 17079
law 17094
subst 17082 17078 17008 17093 17095
+ 16588 16606
+ 16586 16622
= 17097 17098
spec 17090 16569 17091
spec 17099 17063 17100
subst 17077 17079 17009 17096 17101
refl 17073
law 17103
subst 17076 17072 17009 17102 17104
+ 16588 8
+ 5 16622
= 17106 17107
spec 17090 1 17091
spec 17108 17064 17109
subst 17071 17073 17010 17105 17110
+ 112 16701
+ 605 17112
+ 127 16704
+ 16588 17114
= 17115 16622
= 17114 1
+ 112 16700
+ 1 17118
+ 127 16703
+ 5 17120
= 17121 8
= 17120 1
+ 112 12363
+ 16569 17124
+ 127 378
+ 16586 17126
= 17127 16606
= 128 16689
spec 15 112 5638
spec 17129 12363 17130
refl 17125
law 17132
subst 17128 17124 17063 17131 17133
+ 127 16606
+ 16586 128
= 17135 17136
+ 240 8
+ 5 2307
= 17138 17139
all 17140
spec 34 112 5638
spec 17141 16569 17142
spec 17137 12363 17143
subst 17123 17125 17064 17134 17144
refl 17119
law 17146
subst 17122 17118 17064 17145 17147
spec 17141 1 17142
spec 13340 16700 17149
subst 17117 17119 17065 17148 17150
refl 17113
law 17152
subst 17116 17112 17065 17151 17153
+ 16953 1
+ 16588 128
= 17155 17156
+ 13708 5
+ 17158 1
= 17159 17086
all 17160
spec 23 605 5638
spec 17161 112 17162
spec 17157 16701 17163
subst 17062 17113 17066 17154 17164
subst 17062 17066 17010 17111 17165
refl 17058
law 17167
subst 17061 17057 17010 17166 17168
+ 16954 1
+ 16587 17155
= 17170 17171
spec 16631 16571 16632
spec 17172 16701 17173
subst 17007 17058 17011 17169 17174
subst 17007 17011 16960 17056 17175
refl 17003
law 17177
subst 17006 17002 16960 17176 17178
+ 16955 1
+ 17 17170
= 17180 17181
spec 16643 16572 16644
spec 17182 16701 17183
subst 16957 17003 16961 17179 17184
subst 16957 16961 16576 17001 17185
+ 16573 16320
+ 16955 16561
= 17188 17180
= 16561 1
* 16693 1
* 16697 5
= 17192 1
* 16692 1
+ 55 17194
* 16696 5
+ 358 17196
= 17197 1
+ 1 17194
+ 5 17196
= 17200 8
= 17196 1
+ 12421 1268
* 16585 5
+ 17204 2650
= 17205 1
+ 16569 1268
+ 16586 2650
= 17208 16606
= 2066 13086
spec 66 240 5638
spec 17210 1 17211
refl 17207
law 17213
subst 17209 1268 12363 17212 17214
+ 1 2650
= 17205 17216
= 17204 1
* 127 12363
* 240 378
= 17220 1
* 9564 240
* 605 1
* 5 1268
= 17223 17224
spec 85 127 13215
spec 17225 240 17226
* 2375 240
* 2620 377
= 17229 13086
spec 12364 1 12365
refl 17228
law 17232
subst 17230 2375 9564 17231 17233
= 1 17229
spec 13621 1 13622
spec 12405 240 17236
subst 17235 17228 17219 17237 17233
subst 17221 17228 17222 17234 17238
subst 17221 17222 16569 17227 17239
* 240 2650
= 17241 1268
refl 12422
law 17243
subst 17242 1268 12363 17212 17244
* 16585 1
* 240 2066
= 17246 17247
spec 13621 240 13622
spec 17248 1 17249
subst 17218 12422 17219 17245 17250
subst 17218 17219 16569 17240 17251
refl 17203
law 17253
subst 17217 12421 16569 17252 17254
subst 17206 17207 16700 17215 17255
* 16696 1
+ 17246 2066
= 17257 17258
* 16854 1
* 16625 1
+ 17261 59
= 17260 17262
all 17263
spec 80 12372 5638
spec 17264 240 17265
spec 17259 1 17266
subst 17202 17203 16700 17256 17267
refl 17199
law 17269
subst 17201 17194 16700 17268 17270
+ 1 17196
= 17197 17272
spec 56 1 5638
refl 17195
law 17275
subst 17273 55 1 17274 17276
subst 17198 17199 16701 17271 17277
* 16697 1
+ 55 17257
= 17279 17280
spec 16903 16692 16904
spec 17281 1 17282
subst 17193 17195 16701 17278 17283
= 16561 64
subst 17285 15539 16693 16936 16564
subst 17190 17191 16701 17284 17286
refl 17187
law 17288
subst 17189 16320 16701 17287 17289
+ 1 16561
= 16567 17291
= 16558 1
= 16558 16689
= 16557 1
= 16557 70
refl 16551
law 17297
subst 17296 15539 16693 16936 17298
subst 17295 16727 16580 16772 17299
refl 16552
law 17301
subst 17294 16551 16580 17300 17302
subst 17293 16609 16573 16647 17303
+ 16552 16320
refl 17305
law 17306
subst 17292 16552 16573 17304 17307
subst 16568 17187 16952 17290 17308
subst 16568 16952 16576 17186 17309
subst 16568 16576 16545 16951 17310
subst 16560 16320 17 16566 17311
subst 16550 16552 377 16556 17312
mp 16546 16547 17313
intro 17314
mp 16543 5638 17315
intro 17316
gen 17317
mp 16537 5638 17318
intro 17319
dne 17320
mp 16534 5638 17321
intro 17322
gen 17323
mp 332 16529 17324
intro 17325
dne 17326
mp 820 16523 17327
intro 17328
intro 17329
intro 17330
gen 17331
gen 17332
gen 17333
gen 17334
gen 17335
mp 830 16516 17336
intro 17337
+ 12358 17
* 930 17339
+ 112 17340
= 17341 1
* 1 12380
* 1 11785
* 112 112
* 17 17345
* 1 17346
+ 17 11785
+ 5 17348
+ 17347 17349
+ 17344 17350
+ 17343 17351
+ 64 17352
* 5 17339
+ 17354 112
* 17355 238
+ 17356 17
= 1 17357
= 17357 1
+ 17347 17348
+ 17344 17360
+ 17343 17361
+ 64 17362
+ 17363 5
* 5 12360
* 127 127
* 112 17366
* 5 17367
+ 112 12368
+ 17368 17369
+ 12369 17370
+ 17365 17371
+ 10606 17372
+ 17373 17
= 17374 1
+ 17362 5
+ 64 17376
+ 17372 17
+ 10606 17378
+ 10606 1
= 17379 17380
= 17378 1
+ 17361 5
+ 17343 17383
+ 17371 17
+ 17365 17385
+ 17365 1
= 17386 17387
= 17385 1
+ 17360 5
+ 17344 17390
+ 17370 17
+ 12369 17392
+ 12369 1
= 17393 17394
= 17392 1
+ 17348 5
+ 17347 17397
+ 17369 17
+ 17368 17399
+ 17368 1
= 17400 17401
= 17399 1
+ 5 11785
+ 17 17404
+ 112 25
+ 17 113
= 17406 17407
spec 13341 5 13342
spec 17408 11785 17409
+ 11785 5
+ 17 17411
+ 12368 17
+ 112 17413
= 17414 113
+ 12368 1
+ 1 12368
= 17416 17417
spec 15 11785 5638
spec 17418 5 17419
refl 17412
law 17421
subst 17415 17411 17404 17420 17422
+ 17369 1
+ 112 17416
= 17424 17425
spec 13358 11785 13359
spec 17426 5 17427
subst 17403 17412 17405 17423 17428
subst 17403 17405 17349 17410 17429
refl 17398
law 17431
subst 17402 17397 17349 17430 17432
+ 17370 1
+ 17368 17424
= 17434 17435
* 240 240
* 127 17437
* 17 17438
+ 17439 5
+ 17440 1
+ 17439 8
= 17441 17442
all 17443
spec 23 17347 5638
spec 17444 17348 17445
spec 17436 5 17446
subst 17396 17398 17350 17433 17447
refl 17391
law 17449
subst 17395 17390 17350 17448 17450
+ 17371 1
+ 12369 17434
= 17452 17453
* 17 12372
+ 17455 5
+ 17456 1
+ 17455 8
= 17457 17458
all 17459
spec 23 17344 5638
spec 17460 17360 17461
spec 17454 5 17462
subst 17389 17391 17351 17451 17463
refl 17384
law 17465
subst 17388 17383 17351 17464 17466
+ 17372 1
+ 17365 17452
= 17468 17469
* 17 1036
+ 17471 5
+ 17472 1
+ 17471 8
= 17473 17474
all 17475
spec 23 17343 5638
spec 17476 17361 17477
spec 17470 5 17478
subst 17382 17384 17352 17467 17479
refl 17377
law 17481
subst 17381 17376 17352 17480 17482
+ 17373 1
+ 10606 17468
= 17484 17485
+ 17411 1
+ 11785 8
= 17487 17488
all 17489
spec 23 64 5638
spec 17490 17362 17491
spec 17486 5 17492
subst 17375 17377 17353 17483 17493
= 17357 42
= 17356 1
+ 17344 17
+ 64 17497
* 17498 13278
+ 12369 112
+ 10606 17500
* 17501 13333
= 17502 1
+ 64 17343
+ 17504 17361
+ 10606 17365
+ 17506 1
+ 10606 17387
= 17507 17508
spec 17490 17343 17491
spec 17509 17361 17510
* 64 13278
* 17497 13278
+ 17512 17513
* 10606 13333
* 17500 13333
+ 17515 17516
= 17517 1
+ 17504 17513
+ 17506 17516
= 17520 17507
= 17516 1
+ 17344 17347
+ 17523 17348
+ 12369 17368
+ 17525 1
+ 12369 17401
= 17526 17527
spec 17460 17347 17461
spec 17528 17348 17529
* 17344 13278
* 17 13278
+ 17531 17532
* 12369 13333
* 112 13333
+ 17534 17535
= 17536 1
+ 17523 17532
+ 17525 17535
= 17539 17526
= 17535 1
+ 16740 11785
* 112 51
+ 17543 12368
= 17544 17417
spec 53 17 5638
refl 17542
law 17547
subst 17545 16740 17 17546 17548
* 112 430
+ 17543 653
= 17550 17551
* 127 8
+ 11800 2375
= 17553 17554
all 17555
spec 74 17 5638
spec 17556 51 17557
spec 17552 112 17558
subst 17541 17542 17348 17549 17559
refl 17538
law 17561
subst 17540 17532 17348 17560 17562
+ 1 17535
= 17536 17564
= 17534 1
* 17344 51
* 17344 112
+ 17567 17568
* 12369 51
* 12369 127
+ 17570 17571
= 17572 1
+ 17344 17568
+ 12369 17571
= 17575 17394
= 17571 1
* 11785 112
* 1 17578
* 12368 127
* 5 17580
= 17581 59
* 12368 1
* 112 2375
= 17583 17584
all 13226
spec 86 17 5638
spec 17586 112 17587
spec 17585 112 17588
refl 17579
law 17590
subst 17582 17578 17346 17589 17591
* 12369 1
* 5 17583
= 17593 17594
spec 85 11785 13215
spec 17595 112 17596
subst 17577 17579 17347 17592 17597
refl 17574
law 17599
subst 17576 17568 17347 17598 17600
+ 1 17571
= 17572 17602
spec 53 17344 5638
refl 17569
law 17605
subst 17603 17567 17344 17604 17606
subst 17573 17574 17523 17601 17607
* 12369 430
+ 17570 17593
= 17609 17610
* 17455 8
* 17455 5
* 17455 1
+ 17613 17614
= 17612 17615
all 17616
spec 74 17344 5638
spec 17617 51 17618
spec 17611 112 17619
subst 17566 17569 17523 17608 17620
refl 17533
law 17622
subst 17565 17531 17523 17621 17623
subst 17537 17538 17524 17563 17624
* 17500 1
+ 17593 653
= 17626 17627
* 17456 1
+ 17614 59
= 17629 17630
all 17631
spec 80 17344 5638
spec 17632 17 17633
spec 17628 13278 17634
subst 17522 17533 17524 17625 17635
subst 17522 17524 17361 17530 17636
refl 17519
law 17638
subst 17521 17513 17361 17637 17639
+ 1 17516
= 17517 17641
= 17515 1
* 64 51
* 64 112
+ 17644 17645
* 10606 51
* 10606 127
+ 17647 17648
= 17649 1
+ 64 17645
+ 10606 17648
= 17652 17380
* 10606 1
* 5 70
= 17654 17655
spec 85 5 13215
spec 17656 112 17657
refl 17651
law 17659
subst 17653 17645 17343 17658 17660
+ 1 17648
= 17649 17662
spec 53 64 5638
refl 17646
law 17665
subst 17663 17644 64 17664 17666
subst 17650 17651 17504 17661 17667
* 10606 430
+ 17647 17654
= 17669 17670
* 11785 8
* 11785 5
* 11785 1
+ 17673 17674
= 17672 17675
all 17676
spec 74 64 5638
spec 17677 51 17678
spec 17671 112 17679
subst 17643 17646 17504 17668 17680
refl 17514
law 17682
subst 17642 17512 17504 17681 17683
subst 17518 17519 17505 17640 17684
* 17501 1
+ 17654 17626
= 17686 17687
* 17411 1
+ 17674 59
= 17689 17690
all 17691
spec 80 64 5638
spec 17692 17497 17693
spec 17688 13278 17694
subst 17503 17514 17505 17685 17695
subst 17503 17505 17363 17511 17696
* 17498 261
* 17501 238
= 17699 17686
= 238 1
spec 17129 51 17130
= 1 1856
= 1856 1
= 16914 193
add0 112
law 17706
refl 13312
law 17708
subst 17705 13033 112 17707 17709
addS 112 0
law 17711
subst 17704 13312 261 17710 17712
refl 2124
law 17714
subst 17703 2124 261 17713 17715
subst 17701 2124 13278 17702 17716
refl 17698
law 17718
subst 17700 261 13278 17717 17719
* 1 238
= 17356 17721
= 17355 1
+ 64 17344
+ 17724 17
+ 10606 12369
+ 17726 1
+ 10606 17394
= 17727 17728
spec 17490 17344 17491
spec 17729 17 17730
= 17355 13305
= 17354 1
* 1 17404
* 5 25
+ 10606 59
= 17735 17736
spec 73 5 16790
spec 17737 11785 17738
= 17354 59
= 17339 1
= 17339 42
spec 12394 17 12395
refl 799
law 17744
subst 17742 709 11785 17743 17745
subst 17741 17411 17404 17420 17746
refl 802
law 17748
subst 17740 799 17404 17747 17749
subst 17733 17734 17724 17739 17750
refl 803
law 17752
subst 17732 802 17724 17751 17753
subst 17723 17725 17498 17731 17754
refl 804
law 17756
subst 17722 803 17498 17755 17757
subst 17496 17698 17499 17720 17758
subst 17496 17499 17363 17697 17759
refl 805
law 17761
subst 17495 804 17363 17760 17762
subst 17359 17364 17353 17494 17763
subst 17358 805 17353 17764 17762
+ 17347 17404
+ 17344 17766
+ 17343 17767
+ 64 17768
+ 17 17769
+ 17 12368
+ 17368 17771
+ 12369 17772
+ 17365 17773
+ 10606 17774
+ 112 17775
= 17776 1
+ 17 17768
+ 64 17778
+ 112 17774
+ 10606 17780
= 17781 17380
= 17780 1
+ 17 17767
+ 17343 17784
+ 112 17773
+ 17365 17786
= 17787 17387
= 17786 1
+ 17 17766
+ 17344 17790
+ 112 17772
+ 12369 17792
= 17793 17394
= 17792 1
+ 17347 17405
+ 112 17771
+ 17368 17797
= 17798 17401
refl 17796
law 17800
subst 17799 17405 17349 17410 17801
+ 112 17401
+ 17368 113
= 17803 17804
spec 13341 17347 13342
spec 17805 17404 17806
subst 17795 17796 17350 17802 17807
refl 17791
law 17809
subst 17794 17790 17350 17808 17810
+ 112 17394
+ 12369 113
= 17812 17813
spec 13341 17344 13342
spec 17814 17766 17815
subst 17789 17791 17351 17811 17816
refl 17785
law 17818
subst 17788 17784 17351 17817 17819
+ 112 17387
+ 17365 113
= 17821 17822
spec 13341 17343 13342
spec 17823 17767 17824
subst 17783 17785 17352 17820 17825
refl 17779
law 17827
subst 17782 17778 17352 17826 17828
+ 112 17380
+ 10606 113
= 17830 17831
spec 13341 64 13342
spec 17832 17768 17833
subst 17777 17779 17353 17829 17834
= 17341 113
= 17340 1
+ 1 563
+ 51 17838
* 17839 17404
+ 5 12375
+ 51 17841
* 17842 17771
= 17843 1
+ 17343 17523
+ 64 17845
+ 17404 17846
+ 17365 17525
+ 10606 17848
+ 17771 17849
= 17850 1
+ 17347 11785
+ 17344 17852
+ 17343 17853
+ 64 17854
+ 5 17855
+ 17368 12368
+ 12369 17857
+ 17365 17858
+ 10606 17859
+ 17 17860
= 17861 1
+ 5 17854
+ 64 17863
+ 17 17859
+ 10606 17865
= 17866 17380
= 17865 1
+ 5 17853
+ 17343 17869
+ 17 17858
+ 17365 17871
= 17872 17387
= 17871 1
+ 5 17852
+ 17344 17875
+ 17 17857
+ 12369 17877
= 17878 17394
+ 17 17401
+ 17368 25
= 17880 17881
spec 16983 17347 16984
spec 17882 11785 17883
refl 17876
law 17885
subst 17879 17875 17766 17884 17886
+ 17 17394
+ 12369 25
= 17888 17889
spec 16983 17344 16984
spec 17890 17852 17891
subst 17874 17876 17767 17887 17892
refl 17870
law 17894
subst 17873 17869 17767 17893 17895
+ 17 17387
+ 17365 25
= 17897 17898
spec 16983 17343 16984
spec 17899 17853 17900
subst 17868 17870 17768 17896 17901
refl 17864
law 17903
subst 17867 17863 17768 17902 17904
+ 17 17380
+ 10606 25
= 17906 17907
spec 16983 64 16984
spec 17908 17854 17909
subst 17862 17864 17769 17905 17910
+ 11785 17846
+ 5 17912
+ 12368 17849
+ 17 17914
= 17915 25
= 17914 1
+ 11785 17845
+ 64 17918
+ 12368 17848
+ 10606 17920
= 17921 17380
= 17920 1
+ 11785 17523
+ 17343 17924
+ 12368 17525
+ 17365 17926
= 17927 17387
= 17926 1
+ 11785 17347
+ 17344 17930
+ 12368 17368
+ 12369 17932
= 17933 17394
spec 17418 17347 17419
refl 17931
law 17936
subst 17934 17930 17852 17935 17937
+ 12368 17394
+ 12369 17416
= 17939 17940
+ 12372 8
+ 12372 1
+ 5 17943
= 17942 17944
all 17945
spec 34 11785 5638
spec 17946 17344 17947
spec 17941 17347 17948
subst 17929 17931 17853 17938 17949
refl 17925
law 17951
subst 17928 17924 17853 17950 17952
+ 12368 17387
+ 17365 17416
= 17954 17955
spec 17946 17343 17947
spec 17956 17523 17957
subst 17923 17925 17854 17953 17958
refl 17919
law 17960
subst 17922 17918 17854 17959 17961
+ 12368 17380
+ 10606 17416
= 17963 17964
spec 17946 64 17947
spec 17965 17845 17966
subst 17917 17919 17855 17962 17967
refl 17913
law 17969
subst 17916 17912 17855 17968 17970
+ 17771 1
+ 17 17416
= 17972 17973
spec 16643 11785 16644
spec 17974 17846 17975
subst 17851 17913 17856 17971 17976
subst 17851 17856 17769 17911 17977
* 51 17404
* 17838 17404
+ 17979 17980
* 51 17771
* 17841 17771
+ 17982 17983
= 17984 1
+ 17404 17980
+ 17771 17983
= 17987 17972
= 17983 1
+ 17343 17347
+ 17724 17990
+ 17365 17368
+ 17726 17992
= 17993 1
+ 17344 17990
+ 64 17995
+ 12369 17992
+ 10606 17997
= 17998 17380
+ 12369 17387
+ 17365 17394
= 18000 18001
+ 17455 1
+ 5 18003
= 17458 18004
all 18005
spec 34 17344 5638
spec 18006 17343 18007
spec 18002 17347 18008
refl 17996
law 18010
subst 17999 17995 17845 18009 18011
spec 17729 17990 17730
subst 17994 17996 17846 18012 18013
* 563 17404
+ 17734 18015
* 5 17771
* 12375 17771
+ 18017 18018
= 18019 1
+ 17724 18015
+ 17726 18018
= 18022 17727
= 18018 1
* 563 5
* 563 11785
+ 18025 18026
* 12375 17
* 12375 12368
+ 18028 18029
= 18030 1
+ 17343 18026
+ 17365 18029
= 18033 17387
= 18029 1
* 112 11785
* 1 18036
* 127 12368
* 5 18038
= 18039 59
= 18038 1
* 709 112
* 12358 127
= 18043 9564
refl 18042
law 18045
subst 18044 709 11785 17743 18046
= 1 18043
* 12358 1
* 127 653
= 18049 18050
spec 12406 17 12407
spec 18051 112 18052
subst 18048 18042 18036 18053 18046
subst 18041 18042 17578 18047 18054
subst 18041 17578 17346 17589 18055
refl 18037
law 18057
subst 18040 18036 17346 18056 18058
spec 13214 11785 13216
subst 18035 18037 17347 18059 18060
refl 18032
law 18062
subst 18034 18026 17347 18061 18063
+ 1 18029
= 18030 18065
= 18028 1
* 1 148
* 5 146
= 18069 59
refl 18068
law 18071
subst 18070 148 12380 12396 18072
spec 13214 5 13216
subst 18067 18068 17343 18073 18074
refl 18027
law 18076
subst 18066 18025 17343 18075 18077
subst 18031 18032 17990 18064 18078
* 12375 25
+ 18028 13212
= 18080 18081
* 12377 8
* 12377 5
* 12377 1
+ 18084 18085
= 18083 18086
all 18087
spec 74 563 5638
spec 18088 5 18089
spec 18082 11785 18090
subst 18024 18027 17990 18079 18091
refl 18021
law 18093
subst 18023 18015 17990 18092 18094
+ 1 18018
= 18019 18096
refl 18016
law 18098
subst 18097 17734 17724 17739 18099
subst 18020 18021 17991 18095 18100
* 17841 1
+ 59 13212
= 18102 18103
spec 79 563 16816
spec 18104 17404 18105
subst 17989 18016 17991 18101 18106
subst 17989 17991 17846 18014 18107
refl 17986
law 18109
subst 17988 17980 17846 18108 18110
+ 1 17983
= 17984 18112
= 17982 1
* 51 11785
+ 358 18115
* 51 12368
+ 9144 18117
= 18118 1
+ 5 18115
+ 17 18117
= 18121 25
spec 56 11785 5638
refl 18120
law 18124
subst 18122 18115 11785 18123 18125
+ 1 18117
= 18118 18127
spec 56 5 5638
refl 18116
law 18130
subst 18128 358 5 18129 18131
subst 18119 18120 17404 18126 18132
* 51 25
+ 9144 55
= 18134 18135
* 51 8
+ 358 55
= 18137 18138
all 18139
spec 74 51 5638
spec 18140 5 18141
spec 18136 11785 18142
subst 18114 18116 17404 18133 18143
refl 17981
law 18145
subst 18113 17979 17404 18144 18146
subst 17985 17986 17847 18111 18147
* 17842 1
+ 55 18102
= 18149 18150
spec 16903 17838 16904
spec 18151 17404 18152
subst 17844 17981 17847 18148 18153
subst 17844 17847 17769 17978 18154
* 17839 799
* 17842 17339
= 18157 18149
refl 18156
law 18159
subst 18158 799 17404 17747 18160
* 1 17339
= 17340 18162
= 930 1
+ 17838 51
+ 17841 51
= 18166 1
+ 51 563
+ 1 18168
+ 5 430
+ 51 8
= 18170 18171
spec 34 1 5638
spec 33 51 18173
spec 18172 563 18174
+ 563 51
+ 1 18176
+ 12375 51
+ 5 18178
= 18179 8
+ 12375 1
+ 1 12375
= 18181 18182
spec 15 563 5638
spec 18183 51 18184
refl 18177
law 18186
subst 18180 18176 18168 18185 18187
+ 17841 1
+ 5 18181
= 18189 18190
spec 22 563 16685
spec 18191 51 18192
subst 18167 18177 18169 18188 18193
subst 18167 18169 17839 18175 18194
s 17838
= 1 18166
+ 17838 0
s 18198
+ 17841 0
s 18200
= 18201 193
add0 17838
law 18203
refl 18199
law 18205
subst 18202 18198 17838 18204 18206
addS 17838 0
law 18208
subst 18167 18199 18196 18207 18209
refl 18165
law 18211
subst 18197 18165 18196 18210 18212
= 930 193
= 246 1
* 13278 1
* 13333 5
= 18217 1
+ 55 653
+ 358 11800
= 18220 1
+ 1 653
+ 5 11800
= 18223 8
refl 18222
law 18225
subst 18224 653 563 13219 18226
+ 1 11800
= 18220 18228
refl 18219
law 18230
subst 18229 55 1 17274 18231
subst 18221 18222 17838 18227 18232
* 13333 1
+ 55 2375
= 18234 18235
spec 16903 112 16904
spec 18236 1 18237
subst 18218 18219 17838 18233 18238
= 246 64
refl 266
law 18241
subst 18240 261 13278 17717 18242
subst 18215 18216 17838 18239 18243
refl 798
law 18245
subst 18214 266 17838 18244 18246
subst 18164 18196 18165 18213 18247
subst 18164 18165 17839 18195 18248
refl 800
law 18250
subst 18163 798 17839 18249 18251
subst 17837 18156 17840 18161 18252
subst 17837 17840 17769 18155 18253
refl 801
law 18255
subst 17836 800 17769 18254 18256
subst 17342 17770 17353 17835 18257
subst 17342 17353 805 17765 18258
gen 18259
gen 18260
gen 18261
gen 18262
mp 810 17338 18263
intro 18264
imp 779 16125
all 18266
imp 18267 89
all 18268
imp 18269 89
imp 204 18270
all 18271
spec 18271 1 5638
spec 92 1 5638
mp 92 18273 18274
intro 18275
imp 278 16125
all 18277
imp 18278 89
all 18279
imp 18280 89
imp 234 18281
imp 18271 18282
all 18283
= 7 0
imp 18285 89
all 18286
imp 18287 89
imp 18288 788
all 18289
imp 18290 89
all 18291
imp 18292 89
imp 97 18293
ind 18271
* 6 112
s 18296
* 18297 1
* 294 0
s 18299
= 18298 18300
imp 18301 89
all 18302
imp 18303 89
imp 18288 18304
all 18305
spec 18291 0 5638
spec 181 1 5638
imp 97 186
imp 376 18309
= 401 17
imp 18311 89
all 18312
imp 18313 89
imp 108 14105
imp 18314 18315
all 18316
spec 125 193 5638
spec 18317 0 18318
spec 18310 1 18319
mp 18288 18320 5638
spec 97 1 5638
mp 97 18321 18322
mp 180 18308 18323
intro 18324
dne 18325
intro 18326
gen 18327
mp 18306 18307 18328
intro 18329
intro 18330
mp 18294 18295 18331
spec 16062 5 16063
mp 102 18333 16065
mp 234 18334 5638
mp 204 5638 18335
= 7 238
imp 18337 89
all 18338
imp 18339 89
* 15566 17
s 18341
= 16135 18342
imp 18343 89
all 18344
imp 18345 89
imp 18340 18346
all 18347
imp 18348 89
all 18349
imp 18350 89
* 740 5
= 18352 16321
imp 18353 89
all 18354
imp 18355 89
imp 18356 89
all 18357
= 113 112
imp 18359 89
all 18360
imp 18361 89
* 854 5
= 18363 16333
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 3114 18370
imp 16269 18371
imp 15564 18372
imp 2058 18373
imp 15110 7173
imp 644 18375
all 18376
* 949 5
s 16359
= 18378 18379
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 234 18386
imp 15687 18387
imp 18377 18388
imp 1932 18389
all 18390
imp 724 9902
imp 644 18392
all 18393
* 981 5
* 14824 1
s 18396
= 18395 18397
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
all 18402
imp 18403 89
imp 234 18404
imp 735 18405
imp 18394 18406
imp 5802 18407
all 18408
all 18409
spec 756 112 5638
spec 18410 17 18411
spec 18391 17 18412
spec 18374 5 18413
mp 720 18414 5638
mp 731 18415 5638
spec 92 17 5638
mp 18362 18416 18417
mp 1003 18418 5638
= 7 241
imp 18420 89
all 18421
imp 18422 89
* 16452 17
s 18424
= 16484 18425
imp 18426 89
all 18427
imp 18428 89
imp 18423 18429
all 18430
imp 18431 89
all 18432
imp 18433 89
= 7 459
imp 18435 89
all 18436
imp 18437 89
* 15828 1
* 15859 17
s 18440
= 18439 18441
imp 18442 89
all 18443
imp 18444 89
imp 18438 18445
all 18446
imp 18447 89
all 18448
imp 18449 89
* 127 18425
+ 18451 17
* 16452 18452
s 18453
= 16484 18454
imp 18455 89
all 18456
imp 18457 89
imp 18423 18458
all 18459
* 17 16321
+ 18461 1
spec 18448 18462 5638
* 981 1
= 18464 5
imp 18465 89
all 18466
imp 18467 89
s 16561
* 16189 18469
* 112 18469
+ 18471 5
* 15566 18472
s 18473
= 1 18454
* 16452 1
s 18476
* 127 18477
+ 18478 1
* 16452 18479
s 18480
* 16454 18477
= 18481 18482
* 15859 1
s 18484
* 5 18485
+ 18486 1
* 15859 18487
s 18488
* 15859 5
s 18490
* 18491 18485
= 18489 18492
all 18493
spec 767 15566 5638
spec 18494 112 18495
spec 18483 5 18496
refl 18474
law 18498
subst 18475 18474 18470 18497 18499
imp 3099 89
* 16454 18425
= 16484 18502
imp 18503 89
all 18504
imp 18505 89
* 15859 240
s 18507
= 18464 18508
imp 18509 89
all 18510
imp 18511 89
* 18508 5
= 18464 18513
imp 18514 89
all 18515
imp 18516 89
imp 18512 18517
= 16404 17
imp 18519 89
all 18520
imp 18521 89
= 16404 69
imp 18523 89
all 18524
imp 18525 89
imp 18522 18526
all 18527
* 193 377
s 18529
spec 664 18530 5638
spec 18528 16189 18531
spec 18518 18469 18532
= 7 240
imp 18534 89
all 18535
imp 18536 89
= 18439 18508
imp 18538 89
all 18539
imp 18540 89
imp 16481 18541
spec 18542 1 5638
spec 210 1 5638
spec 209 127 18544
spec 667 1 5638
spec 666 127 18546
mp 18423 18547 5638
mp 9866 18545 18548
mp 18501 18549 5638
mp 18537 18543 18550
mp 16488 18533 18551
mp 18506 5638 18552
intro 18553
* 15859 112
s 18555
* 18508 18556
= 18439 18557
imp 18558 89
all 18559
imp 18560 89
subst 2674 1 127 5638 7202
* 459 516
s 18563
* 18564 1
= 18565 5
imp 18566 89
all 18567
imp 18568 89
* 18469 16189
= 1 18502
* 16454 1
* 1 16454
= 18572 18573
spec 66 16189 5638
spec 18574 18469 18575
refl 18470
law 18577
subst 18571 18470 18570 18576 18578
* 14794 1
= 18580 18425
imp 18581 89
all 18582
imp 18583 89
= 18565 18556
imp 18585 89
all 18586
imp 18587 89
* 18556 5
= 18565 18589
imp 18590 89
all 18591
imp 18592 89
imp 18588 18593
* 1281 986
s 18595
* 18596 1
= 18597 17
imp 18598 89
all 18599
imp 18600 89
= 18597 69
imp 18602 89
all 18603
imp 18604 89
imp 18601 18605
all 18606
spec 664 14765 5638
spec 18607 18469 18608
spec 18594 16189 18609
* 14765 17
= 18611 18469
spec 18582 17 5638
mp 18612 18613 5638
intro 18614
mp 18584 18610 18615
subst 18569 18570 18470 18579 18616
subst 18561 127 1 18562 18617
mp 18506 5638 18618
intro 18619
mp 18501 18554 18620
intro 18621
dne 18622
subst 18468 18470 18474 18500 18623
intro 18624
gen 18625
mp 18460 18463 18626
intro 18627
mp 18450 5638 18628
intro 18629
gen 18630
mp 18355 5638 18631
intro 18632
dne 18633
mp 18434 5638 18634
intro 18635
gen 18636
mp 18358 18419 18637
intro 18638
dne 18639
mp 18351 5638 18640
intro 18641
gen 18642
mp 18269 18336 18643
intro 18644
dne 18645
intro 18646
intro 18647
gen 18648
mp 18284 18332 18649
mp 18272 18276 18650
intro 18651
intro 18652
gen 18653
gen 18654
mp 797 18265 18655
intro 18656
s 148
* 17 18658
+ 18659 5
* 112 18660
s 18661
= 18662 1
* 17 17
* 5 18664
* 1 18665
+ 2328 10606
+ 18666 18667
+ 51 18668
s 709
* 18670 18658
= 1 18671
= 18671 1
+ 51 10606
+ 51 2328
* 18674 18675
+ 51 11785
+ 51 12380
* 18677 18678
= 18679 1
+ 18666 10606
+ 18675 18681
* 5 17346
+ 18683 11785
+ 18678 18684
= 18685 1
+ 2328 18681
+ 51 18687
+ 12380 18684
+ 51 18689
= 18690 430
+ 18683 1
+ 12380 18692
+ 12380 1
+ 18683 18694
= 18693 18695
+ 12360 8
+ 12360 1
+ 5 18698
= 18697 18699
all 18700
spec 34 2328 5638
spec 18701 18666 18702
spec 18696 10606 18703
refl 18688
law 18705
subst 18691 18687 18668 18704 18706
+ 18678 1
+ 51 18694
= 18708 18709
+ 16899 1
= 18711 18171
all 18712
spec 23 51 5638
spec 18713 2328 18714
spec 18710 18681 18715
subst 18686 18688 18669 18707 18716
* 51 18675
* 10606 18675
+ 18718 18719
* 51 18678
* 11785 18678
+ 18721 18722
= 18723 1
+ 18675 18719
+ 18678 18722
= 18726 18708
= 18722 1
+ 10606 18666
+ 11785 1
+ 1 11785
= 18730 18731
spec 15 10606 5638
spec 18732 18666 18733
* 10606 2328
+ 17647 18735
* 11785 51
* 11785 12380
+ 18737 18738
= 18739 1
+ 10606 18735
+ 11785 18738
= 18742 18730
= 18738 1
* 1 18664
* 5 18745
* 5 17345
* 17 18747
= 18748 1
* 64 18664
spec 17656 18664 17657
* 59 18664
* 69 17345
* 1 17345
= 18753 18754
= 70 2328
spec 66 5 5638
spec 18756 1 18757
refl 18752
law 18759
subst 18755 59 64 18758 18760
= 1 18753
spec 12388 1 12389
spec 84 18664 18763
subst 18762 18752 18746 18764 18760
subst 18749 18752 18750 18761 18765
subst 18749 18750 18666 18751 18766
* 17 2328
* 5 18768
* 112 12380
* 17 18770
= 18771 70
= 18770 1
* 2328 17
* 12380 1
* 5 653
= 18775 18776
spec 85 17 13215
spec 18777 17 18778
* 70 17
* 148 112
= 18781 563
= 653 563
spec 66 17 5638
spec 18783 1 18784
refl 18780
law 18786
subst 18782 70 2328 18785 18787
= 1 18781
spec 17586 1 17587
spec 12387 17 18790
subst 18789 18780 18768 18791 18787
subst 18773 18780 18774 18788 18792
subst 18773 18774 18745 18779 18793
refl 18769
law 18795
subst 18772 18768 18745 18794 18796
* 17 653
= 17674 18798
spec 12388 17 12389
spec 18799 2328 18800
subst 18744 18769 18746 18797 18801
subst 18744 18746 18666 18767 18802
refl 18741
law 18804
subst 18743 18735 18666 18803 18805
+ 1 18738
= 18739 18807
spec 53 10606 5638
refl 18736
law 18810
subst 18808 17647 10606 18809 18811
subst 18740 18741 18729 18806 18812
* 11785 430
+ 18737 17674
= 18814 18815
* 12368 8
+ 12371 17583
= 18817 18818
all 18819
spec 74 10606 5638
spec 18820 51 18821
spec 18816 2328 18822
subst 18728 18736 18729 18813 18823
subst 18728 18729 18681 18734 18824
refl 18725
law 18826
subst 18727 18719 18681 18825 18827
+ 1 18722
= 18723 18829
= 18721 1
* 51 51
* 51 2328
+ 18832 18833
* 51 12380
+ 18832 18835
= 18836 1
+ 51 18833
+ 51 18835
= 18839 430
spec 56 2328 5638
refl 18838
law 18842
subst 18840 18833 2328 18841 18843
+ 1 18835
= 18836 18845
spec 56 51 5638
refl 18834
law 18848
subst 18846 18832 51 18847 18849
subst 18837 18838 18675 18844 18850
* 51 430
+ 18832 55
= 18852 18853
spec 18140 51 18141
spec 18854 2328 18855
subst 18831 18834 18675 18851 18856
refl 18720
law 18858
subst 18830 18718 18675 18857 18859
subst 18724 18725 18682 18828 18860
* 18677 1
+ 55 17674
= 18862 18863
spec 16903 10606 16904
spec 18864 18675 18865
subst 18680 18720 18682 18861 18866
subst 18680 18682 18669 18717 18867
* 18674 758
* 18677 18658
= 18870 18862
= 18658 1
+ 2328 51
+ 1 12380
= 18694 18874
spec 15 2328 5638
spec 18875 51 18876
s 2328
+ 12380 51
= 1 18879
= 18879 1
+ 2328 0
s 18882
+ 12380 0
s 18884
= 18885 193
add0 2328
law 18887
refl 18883
law 18889
subst 18886 18882 2328 18888 18890
addS 2328 0
law 18892
subst 18881 18883 18878 18891 18893
refl 18873
law 18895
subst 18880 18873 18878 18894 18896
= 18658 193
refl 758
law 18899
subst 18898 70 2328 18785 18900
subst 18872 18878 18873 18897 18901
subst 18872 18873 18675 18877 18902
refl 18869
law 18904
subst 18871 758 18675 18903 18905
* 1 18658
= 18671 18907
= 18670 1
+ 10606 51
spec 18732 51 18733
s 10606
+ 11785 51
= 1 18913
= 18913 1
+ 10606 0
s 18916
+ 11785 0
s 18918
= 18919 193
add0 10606
law 18921
refl 18917
law 18923
subst 18920 18916 10606 18922 18924
addS 10606 0
law 18926
subst 18915 18917 18912 18925 18927
refl 18910
law 18929
subst 18914 18910 18912 18928 18930
= 18670 193
spec 18783 5 18784
refl 763
law 18934
subst 18932 69 10606 18933 18935
subst 18909 18912 18910 18931 18936
subst 18909 18910 18674 18911 18937
refl 764
law 18939
subst 18908 763 18674 18938 18940
subst 18673 18869 18676 18906 18941
subst 18673 18676 18669 18868 18942
subst 18672 764 18669 18943 18940
+ 18668 51
+ 12380 11785
+ 18683 18946
+ 18947 51
= 18948 1
+ 51 18667
+ 18666 18950
+ 18683 430
+ 51 18692
= 18952 18953
* 17 17367
+ 18955 8
+ 18955 1
+ 5 18957
= 18956 18958
all 18959
spec 34 18666 5638
spec 18960 51 18961
spec 18954 18667 18962
+ 18667 51
+ 18666 18964
+ 18946 51
+ 18683 18966
= 18967 18692
= 18966 1
+ 2328 18674
+ 12380 430
= 18971 18709
spec 18701 51 18702
spec 18972 10606 18973
+ 2328 18910
+ 12380 18913
= 18976 18694
refl 18975
law 18978
subst 18977 18910 18674 18911 18979
+ 18946 1
+ 12380 18730
= 18981 18982
+ 12360 5
+ 18984 1
= 18985 18697
all 18986
spec 23 2328 5638
spec 18987 10606 18988
spec 18983 51 18989
subst 18969 18975 18970 18980 18990
subst 18969 18970 18950 18974 18991
refl 18965
law 18993
subst 18968 18964 18950 18992 18994
+ 18947 1
+ 18683 18981
= 18996 18997
+ 18955 5
+ 18999 1
= 19000 18956
all 19001
spec 23 18666 5638
spec 19002 18667 19003
spec 18998 51 19004
subst 18949 18965 18951 18995 19005
subst 18949 18951 18669 18963 19006
s 18668
= 1 18948
+ 18668 0
s 19010
+ 18947 0
s 19012
= 19013 193
add0 18668
law 19015
refl 19011
law 19017
subst 19014 19010 18668 19016 19018
addS 18668 0
law 19020
subst 18949 19011 19008 19019 19021
refl 18945
law 19023
subst 19009 18945 19008 19022 19024
= 18662 193
= 18661 1
* 1 10606
+ 19028 5
+ 1 19029
* 17 19030
* 5 11785
+ 19032 17
+ 5 19033
* 112 19034
= 19035 1
* 17 19029
+ 70 19037
* 112 19033
+ 148 19039
= 19040 1
+ 2328 19037
+ 12380 19039
= 19043 18694
= 19039 1
* 17 19028
+ 19046 69
* 112 19032
+ 19048 709
= 19049 1
+ 18666 69
+ 18683 709
= 19052 18692
refl 19051
law 19054
subst 19053 69 10606 18933 19055
+ 1 709
= 19049 19057
= 19048 1
* 17 10606
* 1 19060
* 5 18036
= 19062 59
= 18036 1
* 10606 17
spec 18799 17 18800
* 69 17
= 18042 563
refl 19067
law 19069
subst 19068 69 10606 18933 19070
= 1 18042
* 112 70
= 1220 19073
spec 17586 5 17587
spec 19074 17 19075
subst 19072 19067 19060 19076 19070
subst 19064 19067 19065 19071 19077
subst 19064 19065 18665 19066 19078
refl 19061
law 19080
subst 19063 19060 18665 19079 19081
* 2328 10606
spec 18777 10606 18778
* 70 10606
* 148 11785
= 19086 17344
refl 19085
law 19088
subst 19087 70 2328 18785 19089
= 1 19086
spec 12387 10606 18790
subst 19091 19085 19046 19092 19089
subst 19059 19085 19083 19090 19093
subst 19059 19083 19061 19084 19094
subst 19059 19061 18666 19082 19095
refl 19047
law 19097
subst 19058 19046 18666 19096 19098
subst 19050 19051 18681 19056 19099
+ 19032 1
* 112 19101
+ 19048 653
= 19102 19103
spec 17556 19028 17557
spec 19104 5 19105
subst 19045 19047 18681 19100 19106
refl 19042
law 19108
subst 19044 19037 18681 19107 19109
+ 1 19039
= 19040 19111
refl 19038
law 19113
subst 19112 70 2328 18785 19114
subst 19041 19042 18687 19110 19115
spec 17556 1 17557
spec 16753 19029 19117
subst 19036 19038 18687 19116 19118
subst 19036 18687 18668 18704 19119
= 18661 653
= 18660 1
+ 19029 1
+ 19033 5
= 19124 1
+ 19028 13
+ 19032 8
+ 5 19101
= 19127 19128
* 17 12368
+ 19130 8
+ 19130 1
+ 5 19132
= 19131 19133
all 19134
spec 34 19028 5638
spec 19135 1 19136
spec 19129 5 19137
+ 19028 8
+ 19032 18
= 19140 19101
refl 19139
law 19142
subst 19141 8 13 16941 19143
+ 19033 1
+ 19032 25
= 19145 19146
+ 19130 5
+ 19148 1
= 19149 19131
all 19150
spec 23 19028 5638
spec 19151 5 19152
spec 19147 1 19153
subst 19125 19139 19126 19144 19154
subst 19125 19126 19030 19138 19155
= 18660 13
= 18659 1
* 5 18675
* 17 18678
= 19160 1
+ 5 19028
spec 16098 19028 16099
* 5 2328
+ 16737 19164
* 17 12380
+ 16740 19166
= 19167 1
+ 5 19164
+ 17 19166
= 19170 25
= 19166 1
* 64 17
spec 17656 17 17657
* 59 17
* 69 112
= 19176 563
refl 19175
law 19178
subst 19177 59 64 18758 19179
= 1 19176
spec 84 17 18763
subst 19181 19175 19164 19182 19179
subst 19172 19175 19173 19180 19183
subst 19172 19173 19028 19174 19184
refl 19169
law 19186
subst 19171 19164 19028 19185 19187
+ 1 19166
= 19167 19189
refl 19165
law 19191
subst 19190 16737 5 13000 19192
subst 19168 19169 19162 19188 19193
spec 16769 2328 16770
subst 19161 19165 19162 19194 19195
subst 19161 19162 19029 19163 19196
= 18659 70
refl 759
law 19199
subst 19198 758 18675 18903 19200
subst 19158 19159 19029 19197 19201
refl 760
law 19203
subst 19157 759 19029 19202 19204
subst 19122 19123 19030 19156 19205
refl 761
law 19207
subst 19121 760 19030 19206 19208
subst 19027 19031 18668 19120 19209
refl 762
law 19211
subst 19026 761 18668 19210 19212
subst 18663 19008 18945 19025 19213
subst 18663 18945 18669 19007 19214
subst 18663 18669 764 18944 19215
gen 19216
gen 19217
gen 19218
mp 768 18657 19219
intro 19220
* 14120 5
* 14765 1
s 19223
= 19222 19224
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
= 58 240
imp 19232 89
all 19233
spec 15563 193 5638
spec 434 1 5638
mp 434 19235 19236
= 113 127
imp 19238 89
all 19239
imp 19240 89
imp 900 186
imp 15406 19242
spec 18317 17 18318
spec 19243 112 19244
+ 193 5
= 19246 17
spec 777 5 5638
+ 6 17
= 19249 1
+ 51 13
+ 168 5
= 1 19252
= 19252 1
+ 13276 5
= 19255 1
+ 51 18
= 19257 430
refl 18171
law 19259
subst 19258 8 13 16941 19260
+ 13276 1
+ 51 25
= 19262 19263
spec 18713 5 18714
spec 19264 1 19265
subst 19256 18171 19251 19261 19266
= 19252 13
= 168 1
+ 5 51
spec 16098 51 16099
= 1 13304
= 13304 1
+ 5 0
s 19274
= 13311 193
add0 5
law 19277
refl 19275
law 19279
subst 19276 19274 5 19278 19280
addS 5 0
law 19282
subst 19273 19275 6 19281 19283
refl 19270
law 19285
subst 19272 19270 6 19284 19286
subst 19269 19270 16899 19271 19287
refl 7
law 19289
subst 19268 6 16899 19288 19290
subst 19254 18711 19251 19267 19291
subst 19253 7 19251 19292 19290
+ 430 5
spec 18713 1 18714
spec 18712 5 19295
= 19249 42
= 6 1
+ 1 51
spec 15 1 5638
spec 14 51 19300
= 1 19270
= 19270 1
+ 1 0
s 19304
= 19275 193
add0 1
law 19307
refl 19305
law 19309
subst 19306 19304 1 19308 19310
addS 1 0
law 19312
subst 19303 19305 193 19311 19313
refl 19299
law 19315
subst 19302 19299 193 19314 19316
subst 19298 19299 430 19301 19317
refl 19246
law 19319
subst 19297 193 430 19318 19320
subst 19250 19294 19251 19296 19321
subst 19250 19251 7 19293 19322
subst 19250 7 17 5638 19323
mp 19247 19248 19324
intro 19325
mp 779 19245 19326
mp 19241 19327 5638
mp 3114 19237 19328
* 15709 5
s 18580
= 19330 19331
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
* 14120 1
* 14119 14119
* 14119 19340
s 19341
= 19339 19342
imp 19343 89
all 19344
= 430 14119
imp 19346 89
all 19347
imp 19348 89
spec 707 736 5638
= 430 246
imp 19351 89
all 19352
imp 19353 89
imp 644 19354
imp 16277 19355
spec 651 168 5638
spec 19356 240 19357
mp 16273 19358 16298
mp 1932 19359 5638
mp 19349 19350 19360
* 241 516
s 19362
* 19363 5
s 18565
= 19364 19365
imp 19366 89
all 19367
imp 19368 89
imp 19369 89
all 19370
imp 19371 89
* 238 17
* 238 15708
* 19373 19374
+ 19375 5
* 15709 19376
= 19377 19331
imp 19378 89
all 19379
imp 19380 89
* 261 14119
* 12596 19382
+ 19383 1
spec 19370 19384 5638
* 14120 19384
* 14765 19383
s 19387
= 19386 19388
spec 19379 19383 5638
= 19377 1
* 14120 19383
+ 19392 19339
* 15709 19375
+ 19394 19330
= 19395 1
+ 19392 19342
* 15708 15708
* 15708 19398
s 19399
+ 19394 19400
= 19401 1
* 853 19383
s 19403
+ 19392 19404
* 14678 19375
s 19406
+ 19394 19407
= 19408 1
+ 14120 853
* 19410 19383
s 19411
+ 15709 14678
* 19413 19375
s 19414
* 1 19375
s 19416
= 19415 19417
= 1 14794
= 14794 1
+ 261 168
* 19421 377
s 19422
+ 238 261
* 19424 464
s 19425
= 19426 1
+ 14119 853
s 19428
= 1 19413
+ 15709 1
+ 15708 1
s 19432
= 19431 19433
spec 11 14119 5638
spec 19434 853 19435
refl 19410
law 19437
subst 19430 19410 19429 19436 19438
= 19426 193
* 19424 1
+ 249 266
= 19441 19442
+ 241 5
* 19444 1
* 241 1
+ 19446 59
= 19445 19447
all 19448
spec 80 261 5638
spec 19449 168 19450
spec 19443 377 19451
refl 19423
law 19453
subst 19440 19422 19428 19452 19454
subst 19427 19429 19410 19439 19455
s 13109
= 14794 19457
+ 261 17
s 19459
= 1 19424
addS 261 17
law 19462
refl 19421
law 19464
subst 19461 19421 19460 19463 19465
= 241 193
+ 238 112
= 1 19468
refl 19459
law 19470
subst 19469 19459 127 5638 19471
refl 238
law 19473
subst 19467 127 19459 19472 19474
subst 16910 19460 19421 19466 19475
refl 14765
law 19477
subst 19458 238 19421 19476 19478
subst 19420 19423 19410 19456 19479
subst 19419 14765 19410 19480 19478
refl 19412
law 19482
subst 19418 19410 14765 19481 19483
+ 19392 19403
s 19485
+ 19394 19406
s 19487
= 19488 193
= 1 19414
* 19413 1
* 15709 1
* 14678 1
+ 19492 19493
= 19491 19494
+ 19363 5
* 19496 1
* 19363 1
+ 19498 59
= 19497 19499
all 19500
spec 80 14120 5638
spec 19501 853 19502
spec 19495 19383 19503
refl 19411
law 19505
subst 19490 19411 19485 19504 19506
refl 19486
law 19508
subst 19489 19485 19411 19507 19509
addS 19392 19403
law 19511
subst 19409 19486 19412 19510 19512
subst 19409 19412 19388 19484 19513
+ 19394 193
= 19401 19515
= 1 19406
= 19406 1
* 168 12596
* 377 19382
* 19519 19520
* 464 19374
* 1 19522
= 19523 19399
* 261 19373
= 1 19525
= 19525 1
* 168 5
* 261 19528
* 261 17
* 238 19530
= 19531 249
refl 19529
law 19533
subst 19532 19528 377 5638 19534
+ 19032 12380
+ 10606 19536
+ 5 19537
= 1 19531
= 19531 1
+ 5 10606
* 13278 19541
* 13333 17348
= 19543 1
+ 19541 19536
+ 17348 1
+ 17 18730
= 19546 19547
spec 16643 10606 16644
spec 19548 19536 19549
* 51 19541
* 112 19541
+ 19551 19552
* 51 17348
* 127 17348
+ 19554 19555
= 19556 1
+ 19541 19552
+ 17348 19555
= 19559 19546
= 19555 1
+ 12380 19032
+ 1 12360
= 18698 19563
spec 15 12380 5638
spec 19564 19032 19565
* 112 10606
+ 148 19567
* 127 11785
+ 146 19569
= 19570 1
+ 12380 19567
+ 12360 19569
= 19573 18698
= 19569 1
* 5 709
* 17 12358
= 19577 70
refl 19576
law 19579
subst 19578 709 11785 17743 19580
* 12380 17
spec 12384 17 12390
* 148 17
* 146 112
= 19585 563
refl 19584
law 19587
subst 19586 148 12380 12396 19588
= 1 19585
spec 12402 17 12408
subst 19590 19584 19567 19591 19588
subst 19575 19584 19582 19589 19592
subst 19575 19582 19576 19583 19593
subst 19575 19576 19032 19581 19594
refl 19572
law 19596
subst 19574 19567 19032 19595 19597
+ 1 19569
= 19570 19599
refl 19568
law 19601
subst 19600 148 12380 12396 19602
subst 19571 19572 19562 19598 19603
* 127 25
+ 146 2375
= 19605 19606
* 240 8
+ 2620 1268
= 19608 19609
all 19610
spec 74 112 5638
spec 19611 5 19612
spec 19607 10606 19613
subst 19561 19568 19562 19604 19614
subst 19561 19562 19536 19566 19615
refl 19558
law 19617
subst 19560 19552 19536 19616 19618
+ 1 19555
= 19556 19620
= 19554 1
* 51 10606
+ 358 19623
+ 9144 18115
= 19625 1
+ 5 19623
+ 17 18115
= 19628 25
spec 56 10606 5638
refl 19627
law 19631
subst 19629 19623 10606 19630 19632
+ 1 18115
= 19625 19634
refl 19624
law 19636
subst 19635 358 5 18129 19637
subst 19626 19627 19541 19633 19638
spec 18136 10606 18142
subst 19622 19624 19541 19639 19640
refl 19553
law 19642
subst 19621 19551 19541 19641 19643
subst 19557 19558 19545 19619 19644
spec 18236 19541 18237
subst 19544 19553 19545 19645 19646
subst 19544 19545 19538 19550 19647
* 13278 19528
* 13333 19530
= 19650 18234
= 19530 1
* 13276 5
* 13278 17
= 19654 1
+ 358 69
+ 9144 709
= 19657 1
+ 5 69
+ 17 709
= 19660 25
refl 19659
law 19662
subst 19661 69 10606 18933 19663
= 19657 19057
refl 19656
law 19666
subst 19665 358 5 18129 19667
subst 19658 19659 19541 19664 19668
= 18216 18219
spec 16903 17 16904
spec 19670 5 19671
subst 19655 19656 19541 19669 19672
= 19530 2328
refl 19528
law 19675
subst 19674 168 13276 13323 19676
subst 19652 19653 19541 19673 19677
refl 19649
law 19679
subst 19651 19528 19541 19678 19680
* 1 19530
= 19531 19682
subst 19683 261 13278 17717 19534
subst 19540 19649 19542 19681 19684
subst 19540 19542 19538 19648 19685
subst 19539 19529 19538 19686 19534
+ 5 12380
* 13276 19688
+ 17 12360
* 13278 19690
= 19691 1
+ 10606 19032
+ 19688 19693
+ 11785 19130
+ 19690 19695
= 19696 1
+ 12380 19693
+ 5 19698
+ 12360 19695
+ 17 19700
= 19701 25
= 19700 1
+ 10606 19562
+ 12360 19130
+ 11785 19705
= 19706 18730
refl 19704
law 19708
subst 19707 19562 19536 19566 19709
+ 12360 18730
+ 11785 18698
= 19711 19712
+ 1036 8
+ 1036 1
+ 5 19715
= 19714 19716
all 19717
spec 34 12380 5638
spec 19718 10606 19719
spec 19713 19032 19720
subst 19703 19704 19537 19710 19721
refl 19699
law 19723
subst 19702 19698 19537 19722 19724
+ 19690 1
+ 17 18698
= 19726 19727
spec 16643 12380 16644
spec 19728 19693 19729
subst 19697 19699 19538 19725 19730
* 51 19688
* 17 19688
+ 19732 19733
* 51 19690
* 112 19690
+ 19735 19736
= 19737 1
+ 19688 19733
+ 19690 19736
= 19740 19726
= 19736 1
+ 69 19166
* 112 12360
+ 709 19744
= 19745 1
+ 10606 19166
+ 11785 19744
= 19748 18730
= 19744 1
* 10606 112
spec 18799 112 18800
* 709 127
= 19753 9564
refl 19176
law 19755
subst 19754 69 10606 18933 19756
= 1 19753
spec 19074 112 19075
subst 19758 19176 19166 19759 19756
subst 19750 19176 19751 19757 19760
subst 19750 19751 19032 19752 19761
refl 19747
law 19763
subst 19749 19166 19032 19762 19764
+ 1 19744
= 19745 19766
refl 19743
law 19768
subst 19767 69 10606 18933 19769
subst 19746 19747 19693 19765 19770
* 112 25
+ 709 653
= 19772 19773
spec 17556 5 17557
spec 19774 12380 19775
subst 19742 19743 19693 19771 19776
refl 19739
law 19778
subst 19741 19733 19693 19777 19779
+ 1 19736
= 19737 19781
= 19735 1
+ 358 18835
* 51 12360
+ 9144 19785
= 19786 1
+ 5 18835
+ 17 19785
= 19789 25
spec 56 12380 5638
refl 19788
law 19792
subst 19790 18835 12380 19791 19793
+ 1 19785
= 19786 19795
refl 19784
law 19797
subst 19796 358 5 18129 19798
subst 19787 19788 19688 19794 19799
spec 18136 12380 18142
subst 19783 19784 19688 19800 19801
refl 19734
law 19803
subst 19782 19732 19688 19802 19804
subst 19738 19739 19694 19780 19805
spec 19670 19688 19671
subst 19692 19734 19694 19806 19807
subst 19692 19694 19538 19731 19808
* 13276 12596
* 13278 19373
= 19811 18216
= 19373 1
* 13278 5
* 13333 17
= 19815 1
+ 358 148
+ 9144 146
= 19818 1
+ 5 148
+ 17 146
= 19821 25
refl 19820
law 19823
subst 19822 148 12380 12396 19824
+ 1 146
= 19818 19826
refl 19817
law 19828
subst 19827 358 5 18129 19829
subst 19819 19820 19688 19825 19830
spec 18236 5 18237
subst 19816 19817 19688 19831 19832
= 19373 2328
refl 12596
law 19835
subst 19834 261 13278 17717 19836
subst 19813 19814 19688 19833 19837
refl 19810
law 19839
subst 19812 12596 19688 19838 19840
* 1 19373
= 19525 19842
refl 19519
law 19844
subst 19843 168 13276 13323 19845
subst 19527 19810 19689 19841 19846
subst 19527 19689 19538 19809 19847
subst 19527 19538 19529 19687 19848
subst 19527 19529 14119 19535 19849
subst 19526 19519 14119 19850 19845
* 15708 1
= 19852 19399
= 1 19522
= 19522 1
* 377 261
* 19856 14119
* 464 238
* 19858 15708
* 1 15708
= 19859 19860
= 2707 13109
spec 66 377 5638
spec 19862 261 19863
refl 19857
law 19865
subst 19861 19856 14119 19864 19866
= 1 19859
* 19858 1
* 464 249
= 19869 19870
* 3621 1
* 516 59
= 19872 19873
all 19874
spec 86 377 5638
spec 19875 261 19876
spec 19871 14119 19877
subst 19868 19857 19520 19878 19866
subst 19855 19857 19340 19867 19879
refl 19520
law 19881
subst 19854 19520 19340 19880 19882
refl 19341
law 19884
subst 19853 19340 19520 19883 19885
subst 19524 14119 19519 19851 19886
* 19373 1
* 14678 19888
* 19525 2707
= 19889 19890
* 14724 59
* 246 2059
= 19892 19893
all 19894
* 241 17
* 19896 59
* 536 70
= 19897 19898
all 19899
all 19900
spec 715 168 5638
spec 19901 377 19902
spec 19895 12596 19903
spec 19891 19382 19904
subst 19518 19521 19341 19887 19905
refl 19403
law 19907
subst 19517 19403 19341 19906 19908
refl 19397
law 19910
subst 19516 19341 19403 19909 19911
subst 19402 19405 19388 19514 19912
+ 19394 1
= 19395 19914
refl 19393
law 19916
subst 19915 19339 19342 5638 19917
subst 19396 19397 19388 19913 19918
+ 19375 1
* 15709 19920
+ 19394 19492
= 19921 19922
* 19363 8
+ 19364 19498
= 19924 19925
all 19926
spec 74 14120 5638
spec 19927 19383 19928
spec 19923 1 19929
subst 19391 19393 19388 19919 19930
mp 19389 19390 19931
intro 19932
mp 19381 19385 19933
intro 19934
mp 19372 5638 19935
intro 19936
gen 19937
mp 19345 19361 19938
intro 19939
dne 19940
mp 19338 5638 19941
intro 19942
gen 19943
mp 19234 19329 19944
intro 19945
dne 19946
mp 19231 5638 19947
intro 19948
gen 19949
mp 233 5638 19950
intro 19951
dne 19952
intro 19953
intro 19954
intro 19955
intro 19956
gen 19957
gen 19958
gen 19959
gen 19960
mp 757 19221 19961
intro 19962
* 12358 69
= 19964 1
* 112 83
* 112 69
* 127 19967
= 19968 1
* 112 17655
* 146 148
= 1 19971
spec 12402 70 12408
refl 711
law 19974
subst 19972 711 19970 19973 19975
= 19968 2375
= 19967 1
* 17 148
= 1 19979
= 19979 1
= 19979 70
refl 17655
law 19983
subst 19982 70 2328 18785 19984
subst 19981 19164 19028 19185 19985
subst 19980 17655 19028 19986 19984
* 17 64
= 19567 1
* 1 69
= 19576 59
refl 19990
law 19992
subst 19991 69 10606 18933 19993
* 2328 5
spec 18777 5 18778
* 70 5
= 19584 2328
refl 19997
law 19999
subst 19998 70 2328 18785 20000
= 1 19584
spec 12387 5 18790
subst 20002 19997 19988 20003 20000
subst 19989 19997 19995 20001 20004
subst 19989 19995 19990 19996 20005
subst 19989 19990 19028 19994 20006
= 19967 653
refl 83
law 20009
subst 20008 59 64 18758 20010
subst 19978 19988 19028 20007 20011
subst 19978 19028 17655 19987 20012
refl 19966
law 20014
subst 19977 83 17655 20013 20015
subst 19969 19970 711 19976 20016
spec 18051 59 18052
subst 19965 19966 711 20017 20018
gen 20019
gen 20020
gen 20021
gen 20022
mp 716 19963 20023
intro 20024
spec 698 1 5638
mp 644 20026 5638
* 168 1
* 17 18664
s 20029
= 20028 20030
imp 20031 89
all 20032
imp 20033 89
s 59
* 6 20035
= 20036 702
spec 20032 20035 5638
s 64
* 193 20039
* 1 1
* 1 20041
s 20042
= 20040 20043
subst 10154 5 193 5638 10237
* 6 5
s 20046
* 14356 20047
= 20048 1
+ 20041 20042
+ 20041 20050
+ 20041 20051
+ 1 20052
+ 1 20053
+ 1 20054
+ 51 20055
+ 51 20056
* 193 193
* 193 20058
s 20059
* 6 6
* 6 20061
s 20062
= 1 20063
= 20063 1
+ 20056 51
+ 700 701
+ 700 20067
+ 700 20068
+ 5 20069
+ 5 20070
+ 5 20071
+ 51 20072
+ 20073 51
= 20074 1
+ 20055 51
+ 51 20076
+ 20072 51
+ 51 20078
= 20079 430
= 20078 1
+ 51 20054
+ 1 20082
spec 18172 20054 18174
+ 20054 51
+ 1 20085
+ 20071 51
+ 5 20087
= 20088 8
= 20087 1
+ 51 20053
+ 1 20091
spec 18172 20053 18174
+ 20053 51
+ 1 20094
+ 20070 51
+ 5 20096
= 20097 8
= 20096 1
+ 51 20052
+ 1 20100
spec 18172 20052 18174
+ 20052 51
+ 1 20103
+ 20069 51
+ 5 20105
= 20106 8
= 20105 1
+ 51 20051
+ 20041 20109
+ 700 430
+ 700 1
+ 51 20112
= 20111 20113
+ 18664 8
+ 18664 1
+ 5 20116
= 20115 20117
all 20118
spec 34 20041 5638
spec 20119 51 20120
spec 20114 20051 20121
+ 20051 51
+ 20041 20123
+ 20068 51
+ 700 20125
= 20126 20112
= 20125 1
+ 51 20050
+ 20041 20129
spec 20114 20050 20121
+ 20050 51
+ 20041 20132
+ 20067 51
+ 700 20134
= 20135 20112
= 20134 1
+ 51 20042
+ 20041 20138
spec 20114 20042 20121
+ 20042 51
+ 20041 20141
+ 701 51
+ 700 20143
= 20144 20112
+ 701 1
+ 1 701
= 20146 20147
spec 15 20042 5638
spec 20148 51 20149
refl 20142
law 20151
subst 20145 20141 20138 20150 20152
+ 20067 1
+ 700 20146
= 20154 20155
+ 18664 5
+ 20157 1
= 20158 20115
all 20159
spec 23 20041 5638
spec 20160 20042 20161
spec 20156 51 20162
subst 20137 20142 20139 20153 20163
subst 20137 20139 20129 20140 20164
refl 20133
law 20166
subst 20136 20132 20129 20165 20167
+ 20068 1
+ 700 20154
= 20169 20170
spec 20160 20050 20161
spec 20171 51 20172
subst 20128 20133 20130 20168 20173
subst 20128 20130 20109 20131 20174
refl 20124
law 20176
subst 20127 20123 20109 20175 20177
+ 20069 1
+ 700 20169
= 20179 20180
spec 20160 20051 20161
spec 20181 51 20182
subst 20108 20124 20110 20178 20183
subst 20108 20110 20100 20122 20184
refl 20104
law 20186
subst 20107 20103 20100 20185 20187
+ 20070 1
+ 5 20179
= 20189 20190
spec 22 20052 16685
spec 20191 51 20192
subst 20099 20104 20101 20188 20193
subst 20099 20101 20091 20102 20194
refl 20095
law 20196
subst 20098 20094 20091 20195 20197
+ 20071 1
+ 5 20189
= 20199 20200
spec 22 20053 16685
spec 20201 51 20202
subst 20090 20095 20092 20198 20203
subst 20090 20092 20082 20093 20204
refl 20086
law 20206
subst 20089 20085 20082 20205 20207
+ 20072 1
+ 5 20199
= 20209 20210
spec 22 20054 16685
spec 20211 51 20212
subst 20081 20086 20083 20208 20213
subst 20081 20083 20056 20084 20214
refl 20077
law 20216
subst 20080 20076 20056 20215 20217
+ 20073 1
+ 51 20209
= 20219 20220
spec 18713 20055 18714
spec 20221 51 20222
subst 20075 20077 20057 20218 20223
s 20056
= 1 20074
+ 20056 0
s 20227
+ 20073 0
s 20229
= 20230 193
add0 20056
law 20232
refl 20228
law 20234
subst 20231 20227 20056 20233 20235
addS 20056 0
law 20237
subst 20075 20228 20225 20236 20238
refl 20066
law 20240
subst 20226 20066 20225 20239 20241
= 20063 193
= 20062 1
+ 1 20041
+ 1 20245
+ 51 20246
* 430 20247
+ 5 700
+ 5 20249
+ 51 20250
* 16899 20251
= 20252 1
+ 1 20051
+ 20247 20254
+ 5 20068
+ 20251 20256
= 20257 1
+ 20246 20254
+ 51 20259
+ 20250 20256
+ 51 20261
= 20262 430
= 20261 1
+ 20245 20254
+ 1 20265
+ 20249 20256
+ 5 20267
= 20268 8
= 20267 1
+ 20041 20254
+ 1 20271
+ 700 20256
+ 5 20273
= 20274 8
+ 700 8
+ 5 20112
= 20276 20277
spec 20119 1 20120
spec 20278 20051 20279
refl 20272
law 20281
subst 20275 20271 20053 20280 20282
+ 20249 1
= 20284 20277
spec 22 20041 16685
spec 20285 20254 20286
subst 20270 20272 20054 20283 20287
refl 20266
law 20289
subst 20269 20265 20054 20288 20290
+ 20250 1
+ 5 20284
= 20292 20293
spec 22 20245 16685
spec 20294 20254 20295
subst 20264 20266 20055 20291 20296
refl 20260
law 20298
subst 20263 20259 20055 20297 20299
+ 20251 1
+ 51 20292
= 20301 20302
spec 18713 20246 18714
spec 20303 20254 20304
subst 20258 20260 20056 20300 20305
* 51 20247
* 1 20247
+ 20307 20308
* 51 20251
* 5 20251
+ 20310 20311
= 20312 1
+ 20247 20308
+ 20251 20311
= 20315 20301
= 20311 1
* 1 20246
+ 52 20318
* 5 20250
+ 16737 20320
= 20321 1
+ 1 20318
+ 5 20320
= 20324 8
= 20320 1
* 1 20245
+ 20041 20327
* 5 20249
+ 700 20329
= 20330 20112
* 5 8
+ 700 59
= 20332 20333
spec 73 1 16790
spec 20334 20041 20335
refl 20328
law 20337
subst 20331 20327 20050 20336 20338
spec 20334 20245 20335
subst 20326 20328 20051 20339 20340
refl 20323
law 20342
subst 20325 20318 20051 20341 20343
+ 1 20320
= 20321 20345
refl 20319
law 20347
subst 20346 52 1 16798 20348
subst 20322 20323 20254 20344 20349
spec 16805 20246 16806
subst 20317 20319 20254 20350 20351
refl 20314
law 20353
subst 20316 20308 20254 20352 20354
+ 1 20311
= 20312 20356
= 20310 1
* 51 20246
+ 18832 20359
* 51 20250
+ 18832 20361
= 20362 1
+ 51 20359
+ 51 20361
= 20365 430
= 20361 1
* 51 20245
+ 55 20368
* 51 20249
+ 358 20370
= 20371 1
+ 1 20368
+ 5 20370
= 20374 8
= 20370 1
* 51 20041
+ 55 20377
* 51 700
+ 358 20379
= 20380 1
+ 1 20377
+ 5 20379
= 20383 8
spec 56 20041 5638
refl 20382
law 20386
subst 20384 20377 20041 20385 20387
+ 1 20379
= 20380 20389
refl 20378
law 20391
subst 20390 55 1 17274 20392
subst 20381 20382 20245 20388 20393
spec 18140 1 18141
spec 18139 20041 20395
subst 20376 20378 20245 20394 20396
refl 20373
law 20398
subst 20375 20368 20245 20397 20399
+ 1 20370
= 20371 20401
refl 20369
law 20403
subst 20402 55 1 17274 20404
subst 20372 20373 20246 20400 20405
spec 18139 20245 20395
subst 20367 20369 20246 20406 20407
refl 20364
law 20409
subst 20366 20359 20246 20408 20410
+ 1 20361
= 20362 20412
refl 20360
law 20414
subst 20413 18832 51 18847 20415
subst 20363 20364 20247 20411 20416
spec 18854 20246 18855
subst 20358 20360 20247 20417 20418
refl 20309
law 20420
subst 20357 20307 20247 20419 20421
subst 20313 20314 20255 20355 20422
spec 16903 1 16904
spec 16902 20247 20424
subst 20253 20309 20255 20423 20425
subst 20253 20255 20056 20306 20426
* 430 20058
* 16899 20061
= 20429 16900
= 20061 1
* 430 430
* 16899 16899
= 20433 1
+ 430 20245
spec 18712 20245 19295
* 1 430
+ 18852 20437
* 51 16899
* 5 16899
+ 20439 20440
= 20441 1
+ 430 20437
+ 16899 20440
= 20444 18711
= 20440 1
+ 52 20041
+ 16737 700
+ 1 700
= 20448 20449
refl 20447
law 20451
subst 20450 52 1 16798 20452
spec 16805 1 16806
subst 20446 20447 20245 20453 20454
refl 20443
law 20456
subst 20445 20437 20245 20455 20457
+ 1 20440
= 20441 20459
= 20439 1
+ 18832 358
= 20462 1
+ 51 55
+ 51 358
= 20465 430
refl 20464
law 20467
subst 20466 55 1 17274 20468
+ 1 358
= 20462 20470
refl 18853
law 20472
subst 20471 18832 51 18847 20473
subst 20463 20464 430 20469 20474
spec 18854 1 18855
subst 20461 18853 430 20475 20476
refl 20438
law 20478
subst 20460 18852 430 20477 20479
subst 20442 20443 20435 20458 20480
spec 16902 430 20424
subst 20434 20438 20435 20481 20482
subst 20434 20435 20247 20436 20483
* 430 193
* 16899 6
= 20486 16900
refl 20485
law 20488
subst 20487 193 430 19318 20489
* 1 6
= 20061 20491
refl 20058
law 20493
subst 20492 193 430 19318 20494
subst 20431 20485 20432 20490 20495
subst 20431 20432 20247 20484 20496
refl 20428
law 20498
subst 20430 20058 20247 20497 20499
* 1 20061
= 20062 20501
refl 20059
law 20503
subst 20502 193 430 19318 20504
subst 20244 20428 20248 20500 20505
subst 20244 20248 20056 20427 20506
refl 20060
law 20508
subst 20243 20059 20056 20507 20509
subst 20065 20225 20066 20242 20510
subst 20065 20066 20057 20224 20511
subst 20064 20060 20057 20512 20509
+ 51 430
+ 51 20245
* 20514 20515
+ 51 16899
+ 51 20249
* 20517 20518
= 20519 1
+ 1 20254
+ 51 20521
+ 20515 20522
+ 5 20256
+ 51 20524
+ 20518 20525
= 20526 1
+ 20245 20522
+ 51 20528
+ 20249 20525
+ 51 20530
= 20531 430
= 20530 1
+ 20041 20522
+ 1 20534
+ 700 20525
+ 5 20536
= 20537 8
= 20536 1
+ 20041 20521
+ 51 20540
+ 700 20524
+ 51 20542
= 20543 430
= 20542 1
spec 20278 20254 20279
subst 20545 20272 20054 20283 20546
refl 20541
law 20548
subst 20544 20540 20054 20547 20549
spec 20114 20521 20121
subst 20539 20541 20082 20550 20551
refl 20535
law 20553
subst 20538 20534 20082 20552 20554
spec 20285 20522 20286
subst 20533 20535 20083 20555 20556
subst 20533 20083 20056 20084 20557
refl 20529
law 20559
subst 20532 20528 20056 20558 20560
+ 20518 1
+ 51 20284
= 20562 20563
spec 18713 20245 18714
spec 20564 20522 20565
subst 20527 20529 20057 20561 20566
* 51 20515
* 430 20515
+ 20568 20569
* 51 20518
* 16899 20518
+ 20571 20572
= 20573 1
+ 20515 20569
+ 20518 20572
= 20576 20562
= 20572 1
+ 1 20050
+ 20515 20579
+ 5 20067
+ 20518 20581
= 20582 1
+ 20245 20579
+ 51 20584
+ 20249 20581
+ 51 20586
= 20587 430
= 20586 1
+ 20041 20579
+ 1 20590
+ 700 20581
+ 5 20592
= 20593 8
spec 20278 20050 20279
refl 20591
law 20596
subst 20594 20590 20254 20595 20597
spec 20285 20579 20286
subst 20589 20591 20521 20598 20599
refl 20585
law 20601
subst 20588 20584 20521 20600 20602
spec 20564 20579 20565
subst 20583 20585 20522 20603 20604
* 1 20515
+ 20568 20606
* 5 20518
+ 20571 20608
= 20609 1
+ 20515 20606
+ 20518 20608
= 20612 20562
= 20608 1
+ 52 20327
+ 16737 20329
= 20616 1
+ 1 20327
+ 5 20329
= 20619 8
refl 20618
law 20621
subst 20620 20327 20050 20336 20622
+ 1 20329
= 20616 20624
refl 20615
law 20626
subst 20625 52 1 16798 20627
subst 20617 20618 20579 20623 20628
spec 16805 20245 16806
subst 20614 20615 20579 20629 20630
refl 20611
law 20632
subst 20613 20606 20579 20631 20633
+ 1 20608
= 20609 20635
= 20571 1
+ 18832 20368
+ 18832 20370
= 20639 1
+ 51 20368
+ 51 20370
= 20642 430
refl 20641
law 20644
subst 20643 20368 20245 20397 20645
= 20639 20401
refl 20638
law 20648
subst 20647 18832 51 18847 20649
subst 20640 20641 20515 20646 20650
spec 18854 20245 18855
subst 20637 20638 20515 20651 20652
refl 20607
law 20654
subst 20636 20568 20515 20653 20655
subst 20610 20611 20580 20634 20656
spec 16902 20515 20424
subst 20578 20607 20580 20657 20658
subst 20578 20580 20522 20605 20659
refl 20575
law 20661
subst 20577 20569 20522 20660 20662
+ 1 20572
= 20573 20664
refl 20570
law 20666
subst 20665 20568 20515 20653 20667
subst 20574 20575 20523 20663 20668
* 20517 1
+ 55 16900
= 20670 20671
spec 16903 430 16904
spec 20672 20515 20673
subst 20520 20570 20523 20669 20674
subst 20520 20523 20057 20567 20675
* 193 1
s 20677
* 20514 20678
* 20517 20047
= 20680 20670
= 20047 1
+ 20245 51
+ 20249 51
= 20684 1
+ 51 20041
+ 1 20686
spec 18172 20041 18174
+ 20041 51
+ 1 20689
+ 700 51
+ 5 20691
= 20692 8
= 20112 20449
spec 15 20041 5638
spec 20694 51 20695
refl 20690
law 20697
subst 20693 20689 20686 20696 20698
spec 20285 51 20286
subst 20685 20690 20687 20699 20700
subst 20685 20687 20515 20688 20701
s 20245
= 1 20684
+ 20245 0
s 20705
+ 20249 0
s 20707
= 20708 193
add0 20245
law 20710
refl 20706
law 20712
subst 20709 20705 20245 20711 20713
addS 20245 0
law 20715
subst 20685 20706 20703 20714 20716
refl 20683
law 20718
subst 20704 20683 20703 20717 20719
= 20047 193
= 20046 1
* 430 1
* 16899 5
= 20724 1
+ 55 20041
+ 358 700
= 20727 20449
refl 20726
law 20729
subst 20728 55 1 17274 20730
spec 16902 1 20424
subst 20725 20726 20245 20731 20732
= 20046 64
refl 20677
law 20735
subst 20734 193 430 19318 20736
subst 20722 20723 20245 20733 20737
refl 20678
law 20739
subst 20721 20677 20245 20738 20740
subst 20682 20703 20683 20720 20741
subst 20682 20683 20515 20702 20742
refl 20679
law 20744
subst 20681 20678 20515 20743 20745
* 1 20047
= 20048 20747
s 193
= 14356 1
+ 430 51
+ 16899 51
= 20752 1
+ 51 19299
+ 51 19270
= 20755 430
refl 20754
law 20757
subst 20756 19299 430 19301 20758
spec 18712 51 19295
subst 20753 20754 20514 20759 20760
s 430
= 1 20752
+ 430 0
s 20764
+ 16899 0
s 20766
= 20767 193
add0 430
law 20769
refl 20765
law 20771
subst 20768 20764 430 20770 20772
addS 430 0
law 20774
subst 20753 20765 20762 20773 20775
refl 20751
law 20777
subst 20763 20751 20762 20776 20778
= 14356 193
refl 20749
law 20781
subst 20780 193 430 19318 20782
subst 20750 20762 20751 20779 20783
subst 20750 20751 20514 20761 20784
* 20749 20678
refl 20786
law 20787
subst 20748 20749 20514 20785 20788
subst 20049 20679 20516 20746 20789
subst 20049 20516 20057 20676 20790
subst 20049 20057 20060 20513 20791
subst 20044 193 5 20045 20792
mp 20037 20038 20793
intro 20794
mp 20034 5638 20795
intro 20796
gen 20797
mp 196 20027 20798
intro 20799
dne 20800
intro 20801
gen 20802
mp 708 20025 20803
intro 20804
spec 198 1 5638
= 0 1
imp 20807 89
imp 644 20808
spec 189 0 5638
spec 20809 1 20810
mp 644 20811 5638
subst 2674 1 0 5638 7202
mp 20807 20812 20813
intro 20814
mp 192 20806 20815
intro 20816
gen 20817
mp 699 20805 20818
intro 20819
= 8 261
imp 20821 89
all 20822
imp 20823 89
imp 20824 683
imp 644 20825
all 20826
imp 20827 687
imp 20828 89
imp 20829 89
imp 644 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
imp 695 20835
all 20836
imp 2694 683
imp 644 20838
all 20839
imp 20840 200
imp 20841 89
imp 20842 89
imp 644 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
ind 695
= 59 168
imp 20850 89
all 20851
imp 20852 89
imp 2694 20853
imp 644 20854
all 20855
imp 102 89
imp 20856 20857
imp 20858 89
imp 20859 89
imp 434 20860
imp 20861 89
spec 20846 193 5638
mp 434 5638 19236
= 430 0
imp 20865 89
all 20866
imp 20867 89
spec 181 0 5638
spec 7164 1 7165
spec 7163 0 20870
mp 644 20871 5638
mp 2694 20872 5638
mp 20868 20869 20873
intro 20874
dne 20875
intro 20876
intro 20877
gen 20878
mp 20856 5638 20879
mp 102 20880 16065
intro 20881
mp 20859 20864 20882
intro 20883
mp 20862 20863 20884
intro 20885
mp 20848 20849 20886
= 8 238
imp 20888 89
all 20889
imp 20890 89
imp 20891 683
imp 644 20892
all 20893
imp 900 89
imp 20894 20895
imp 20896 89
imp 20897 89
imp 644 20898
imp 20899 89
imp 20900 89
all 20901
imp 20902 89
* 5 168
= 430 20904
imp 20905 89
all 20906
imp 20907 89
* 17 261
= 59 20909
imp 20910 89
all 20911
imp 20912 89
imp 20824 20913
imp 644 20914
all 20915
= 113 20904
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
imp 20916 20921
imp 20922 89
imp 20923 89
imp 20908 20924
imp 20925 89
spec 20901 20491 5638
= 430 168
imp 20928 89
all 20929
imp 20930 89
spec 651 1 5638
spec 650 6 20932
mp 644 20933 5638
spec 434 5 5638
mp 20931 20934 20935
mp 20908 5638 20936
= 1 168
imp 20938 89
= 70 112
imp 20940 89
all 20941
imp 20942 89
= 70 148
imp 20944 89
all 20945
imp 20946 89
imp 20943 20947
spec 664 1 5638
spec 663 5 20949
spec 20948 168 20950
imp 724 772
imp 644 20952
spec 20953 1 5638
mp 644 20954 5638
spec 666 17 18546
spec 209 168 18544
mp 20824 20957 5638
mp 20939 20958 5638
mp 278 20956 20959
mp 679 20955 20960
mp 683 20951 20961
mp 20913 5638 20962
intro 20963
= 64 20904
spec 20911 5 5638
= 2328 20909
subst 2674 1 168 5638 7202
* 1 261
= 266 20969
spec 66 168 5638
spec 20970 5 20971
subst 20967 168 1 20968 20972
mp 20965 20966 20973
intro 20974
mp 20913 5638 20975
intro 20976
mp 20939 20964 20977
intro 20978
dne 20979
intro 20980
intro 20981
gen 20982
mp 20916 5638 20983
= 8 20904
imp 20985 89
all 20986
imp 20987 89
spec 15215 1 15216
spec 16228 20491 20989
mp 121 20990 5638
spec 674 1 5638
spec 673 6 20992
mp 20931 20993 20935
mp 20988 20991 20994
mp 20920 20984 20995
intro 20996
mp 20923 20937 20997
intro 20998
mp 20926 20927 20999
intro 21000
intro 21001
mp 121 5638 5638
intro 21003
intro 21004
mp 688 5638 21005
intro 21006
dne 21007
mp 121 21002 21008
intro 21009
mp 686 5638 5638
intro 21011
intro 21012
mp 688 5638 21013
intro 21014
dne 21015
mp 686 21010 21016
intro 21017
mp 689 5638 5638
intro 21019
intro 21020
mp 691 5638 21021
intro 21022
dne 21023
mp 689 21018 21024
intro 21025
mp 691 5638 15384
intro 21027
dne 21028
mp 644 21026 21029
intro 21030
mp 692 21031 5638
mp 20903 5638 21032
intro 21033
gen 21034
mp 694 5638 21035
intro 21036
dne 21037
intro 21038
gen 21039
mp 20837 20887 21040
gen 21041
mp 697 20820 21042
intro 21043
+ 16740 1
= 21045 69
imp 21046 89
all 21047
imp 21048 89
= 25 16740
imp 21050 89
all 21051
imp 21052 89
= 113 17543
imp 21054 89
all 21055
imp 21056 89
+ 17543 1
= 21058 5
imp 21059 89
all 21060
imp 21061 89
imp 21062 121
imp 21057 21063
spec 16229 16737 16230
spec 21064 59 21065
= 5 16737
imp 9236 121
spec 110 5 5638
spec 21068 16737 21069
= 1 16740
refl 16737
law 21072
subst 21071 16737 5 13000 21073
mp 21067 21070 21074
mp 21053 21066 21075
= 21058 148
imp 21077 89
all 21078
imp 21079 89
imp 644 21080
imp 18362 21081
= 147 11800
imp 21083 89
all 21084
imp 21085 89
imp 108 21086
imp 16269 21087
all 21088
+ 12414 1
= 21090 148
imp 21091 89
all 21092
imp 21093 89
imp 108 21094
imp 9887 21095
all 21096
all 21097
spec 157 5 5638
spec 21098 5 21099
spec 21089 51 21100
spec 21082 1 21101
mp 15419 21102 15421
mp 644 21103 5638
mp 21049 21076 21104
intro 21105
gen 21106
gen 21107
mp 675 21044 21108
intro 21109
+ 13304 1
= 21111 19270
imp 21112 89
all 21113
imp 21114 89
= 13356 18
imp 21116 89
all 21117
imp 21118 89
imp 21119 1314
all 21120
spec 166 5 5638
spec 21121 1 21122
spec 164 51 21123
= 169 19270
imp 21125 89
all 21126
imp 21127 89
= 21111 168
imp 21129 89
all 21130
imp 21131 89
+ 2124 1
= 21133 261
imp 21134 89
all 21135
imp 21136 89
= 21133 5
imp 21138 89
all 21139
imp 21140 89
imp 14105 21141
imp 21137 21142
+ 1856 1
= 21144 17
imp 21145 89
all 21146
imp 21147 89
= 21144 5
imp 21149 89
all 21150
imp 21151 89
imp 108 21152
imp 21148 21153
all 21154
spec 125 19270 5638
spec 21155 6 21156
spec 21143 19299 21157
= 19270 6
imp 19273 21141
spec 110 19270 5638
spec 21160 6 21161
refl 6
law 21163
subst 20938 6 16899 19288 21164
subst 19273 16899 6 21165 19271
mp 21159 21162 21166
mp 21132 21158 21167
= 7 19270
imp 21169 89
all 21170
imp 21171 89
= 401 168
imp 21173 89
all 21174
imp 21175 89
imp 186 14105
imp 21176 21177
spec 15482 193 15483
spec 21178 19299 21179
mp 173 21180 5638
= 193 19299
imp 19298 186
spec 110 193 5638
spec 21183 19299 21184
subst 19302 19299 430 19301 19316
subst 19298 430 19299 21186 19318
mp 21182 21185 21187
mp 21172 21181 21188
mp 21128 21168 21189
mp 21115 21124 21190
intro 21191
gen 21192
gen 21193
mp 668 21110 21194
intro 21195
= 2375 709
imp 21197 89
all 21198
imp 21199 89
* 112 64
= 21201 69
spec 21198 64 5638
* 127 10606
= 21204 1
* 653 5
* 11800 17
= 21207 2328
refl 21206
law 21209
subst 21208 653 17 5638 21210
= 1 21207
spec 13226 5 13227
subst 21212 21206 21201 21213 21210
subst 21205 21206 69 21211 21214
mp 21202 21203 21215
intro 21216
mp 21200 5638 21217
intro 21218
gen 21219
mp 656 5638 21220
intro 21221
dne 21222
intro 21223
gen 21224
gen 21225
gen 21226
mp 665 21196 21227
intro 21228
+ 18832 1
= 21230 69
imp 21231 89
all 21232
imp 21233 89
= 430 18832
imp 21235 89
all 21236
imp 21237 89
= 21230 5
imp 21239 89
all 21240
imp 21241 89
imp 21242 644
imp 21238 21243
spec 7164 18832 7165
spec 21244 59 21245
= 51 18832
= 51 1
imp 21248 644
spec 110 51 5638
spec 21249 18832 21250
= 1 18832
refl 18832
law 21253
subst 21252 18832 51 18847 21254
mp 21247 21251 21255
mp 21238 21246 21256
= 21230 148
imp 21258 89
all 21259
imp 21260 89
imp 644 21261
imp 834 21262
= 9145 11800
imp 21264 89
all 21265
imp 21266 89
imp 108 21267
imp 720 21268
all 21269
spec 9160 5 9161
spec 21270 51 21271
spec 21263 1 21272
mp 640 21273 5638
mp 644 21274 5638
mp 21234 21257 21275
intro 21276
intro 21277
gen 21278
gen 21279
mp 652 21229 21280
intro 21281
= 51 365
imp 21283 89
all 21284
imp 21285 89
imp 21286 89
imp 363 21287
imp 21288 89
= 51 300
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
imp 298 21294
imp 21295 89
s 12375
+ 21297 1
= 21298 383
imp 21299 89
all 21300
imp 21301 89
+ 388 12375
= 51 21303
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
imp 21302 21308
imp 21309 89
imp 21296 21310
imp 376 21311
all 21312
all 21313
imp 21289 89
imp 21314 21315
imp 21316 89
imp 21317 89
imp 21289 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
spec 633 51 5638
s 18832
= 357 21325
imp 21326 89
all 21327
imp 21328 89
* 1 21325
+ 21330 51
= 51 21331
imp 21332 89
all 21333
imp 21334 89
imp 21335 89
imp 21329 21336
imp 21337 89
* 168 51
s 21339
= 7 21340
imp 21341 89
all 21342
imp 21343 89
* 1 21340
+ 21345 5
= 51 21346
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
imp 21344 21351
imp 21352 89
s 12380
+ 21354 1
* 381 51
s 21356
= 21355 21357
imp 21358 89
all 21359
imp 21360 89
* 1 21357
+ 21362 12380
= 51 21363
imp 21364 89
all 21365
imp 21366 89
imp 21367 89
imp 21361 21368
imp 21369 89
imp 21353 21370
imp 376 21371
all 21372
all 21373
imp 21338 89
imp 21374 21375
imp 21376 89
imp 21377 89
imp 21338 21378
imp 21379 89
spec 21321 51 5638
+ 356 0
= 21382 21325
spec 21327 0 5638
= 21382 1
+ 51 51
= 1 21325
= 21325 1
= 1 21386
= 21386 1
s 1378
= 21391 193
add0 51
law 21393
refl 21391
law 21395
subst 21392 1378 51 21394 21396
addS 51 0
law 21398
subst 21390 21391 356 21397 21399
refl 21386
law 21401
subst 21389 21386 356 21400 21402
= 21325 193
refl 21325
law 21405
subst 21404 18832 51 18847 21406
subst 21388 356 21386 21403 21407
subst 21387 21325 21386 21408 21406
+ 21386 0
add0 21386
law 21411
= 21382 19304
refl 21382
law 21414
subst 21413 356 21386 21403 21415
subst 21385 21410 21386 21412 21416
subst 21385 21386 21325 21409 21417
mp 21383 21384 21418
intro 21419
mp 21329 5638 21420
* 0 21325
+ 21422 51
= 51 21423
spec 21333 0 5638
= 1 21423
= 21423 1
+ 0 51
spec 3 51 5638
= 21423 19299
= 21422 1
* 0 21386
spec 49 21386 5638
= 21422 48
refl 21422
law 21435
subst 21434 21325 21386 21408 21436
subst 21431 21432 0 21433 21437
refl 21423
law 21439
subst 21430 21422 0 21438 21440
subst 21427 21428 51 21429 21441
subst 21426 21423 51 21442 21440
mp 21424 21425 21443
intro 21444
mp 21335 21421 21445
intro 21446
mp 21338 5638 21447
mp 21374 5638 15495
mp 21338 21449 21447
intro 21450
mp 21377 21448 21451
intro 21452
mp 21380 21381 21453
intro 21454
mp 21323 21324 21455
intro 21456
gen 21457
mp 636 21282 21458
intro 21459
= 239 13060
imp 21461 89
all 21462
imp 21463 89
+ 13065 127
= 17 21465
imp 21466 89
all 21467
imp 21468 89
imp 21469 89
imp 21464 21470
imp 21471 89
imp 21472 89
imp 13664 21473
imp 21474 89
imp 21475 89
imp 372 21476
imp 21477 89
imp 21478 89
all 21479
imp 21480 89
imp 21481 89
all 21482
imp 21483 89
imp 13675 104
imp 21484 21485
all 21486
all 21487
imp 602 21488
all 21489
imp 376 480
all 21491
all 21492
= 239 359
imp 21494 89
all 21495
imp 21496 89
+ 364 127
= 17 21498
imp 21499 89
all 21500
imp 21501 89
imp 21502 89
imp 21497 21503
imp 21504 89
imp 21505 89
imp 21493 21506
imp 21507 89
imp 21508 89
imp 372 21509
imp 21510 89
imp 21511 89
all 21512
imp 21513 89
imp 21514 89
all 21515
imp 21516 89
imp 21493 414
imp 21518 89
imp 21519 89
imp 372 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 21528 104
imp 21517 21529
all 21530
all 21531
ind 602
imp 12899 426
spec 428 17 5638
spec 21534 1 21535
mp 21528 21536 5638
subst 2674 1 51 21537 7202
spec 21534 5 21535
mp 21517 21539 5638
subst 9236 51 1 21538 21540
intro 21541
intro 21542
gen 21543
gen 21544
mp 21532 21533 21545
imp 1168 2191
imp 21547 89
imp 21548 89
imp 372 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
all 21555
imp 21556 89
= 17 9564
imp 21558 89
imp 21557 21559
imp 21560 89
imp 21561 89
all 21562
= 401 11867
imp 21564 89
all 21565
imp 21566 89
+ 11872 112
= 17 21568
imp 21569 89
all 21570
imp 21571 89
imp 21572 89
imp 21567 21573
imp 21574 89
imp 21575 89
imp 13784 21576
imp 21577 89
imp 21578 89
imp 372 21579
imp 21580 89
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
all 21585
imp 21586 89
imp 1308 13046
imp 21588 89
imp 21589 89
all 21590
imp 21591 89
imp 21587 21592
imp 463 1250
all 21594
all 21595
imp 21596 500
imp 21597 89
imp 21598 89
imp 372 21599
imp 21600 89
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
all 21605
imp 21606 89
imp 2510 13088
imp 21608 89
imp 21609 89
all 21610
imp 21611 89
imp 21607 21612
all 21613
spec 573 112 5638
spec 21614 17 21615
spec 21593 5 21616
mp 21484 21617 5638
= 17 12363
imp 21619 89
imp 1308 21620
imp 21621 89
imp 21622 89
all 21623
= 239 11867
imp 21625 89
all 21626
imp 21627 89
+ 11872 127
= 17 21629
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
imp 21628 21634
imp 21635 89
imp 21636 89
imp 13784 21637
imp 21638 89
imp 21639 89
imp 372 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
imp 13835 89
imp 13877 21649
imp 21650 89
imp 21651 89
imp 372 21652
imp 21653 89
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
all 21658
imp 21659 89
imp 11757 13088
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
imp 21660 21665
spec 13118 112 13119
spec 21666 5 21667
mp 21648 21668 5638
= 16588 1
mp 21619 5638 5638
intro 21671
intro 21672
mp 21621 5638 21673
intro 21674
dne 21675
subst 2583 17 12363 21676 7232
= 16588 13086
imp 1280 10631
imp 21679 89
imp 21680 89
imp 372 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
imp 21686 89
all 21687
imp 21688 89
= 1419 2743
imp 21690 89
all 21691
imp 21692 89
+ 2748 240
= 17 21694
imp 21695 89
all 21696
imp 21697 89
imp 21698 89
imp 21693 21699
imp 21700 89
imp 21701 89
imp 11746 21702
imp 21703 89
imp 21704 89
imp 372 21705
imp 21706 89
imp 21707 89
all 21708
imp 21709 89
imp 21710 89
all 21711
imp 21712 89
imp 11757 9236
imp 21713 21714
imp 1955 12559
imp 21716 89
imp 21717 89
imp 372 21718
imp 21719 89
imp 21720 89
all 21721
imp 21722 89
imp 21723 89
all 21724
imp 21725 89
imp 1982 104
imp 21726 21727
all 21728
spec 21729 5 5638
spec 21715 1 21730
= 112 605
imp 21732 89
imp 21689 21733
mp 21689 5638 5638
intro 21735
intro 21736
mp 21734 5638 21737
intro 21738
dne 21739
mp 21689 21731 21740
mp 1308 5638 5638
intro 21742
intro 21743
mp 21621 5638 21744
intro 21745
dne 21746
mp 1308 21741 21747
refl 605
law 21749
subst 21678 5 1 21748 21750
subst 21670 12363 17 21677 21751
mp 21732 5638 5638
intro 21753
intro 21754
mp 21734 5638 21755
intro 21756
dne 21757
subst 9867 605 17 21752 21758
mp 9440 5638 21759
intro 21760
gen 21761
mp 21624 21669 21762
intro 21763
dne 21764
mp 37 5638 21765
intro 21766
gen 21767
mp 21563 21618 21768
intro 21769
dne 21770
intro 21771
intro 21772
gen 21773
gen 21774
intro 21775
gen 21776
mp 21490 21546 21777
gen 21778
mp 604 21460 21779
intro 21780
imp 21563 89
= 112 12363
imp 21783 89
imp 1308 21784
imp 21785 89
imp 21786 89
all 21787
imp 21788 89
s 19896
= 7 21790
imp 21791 89
all 21792
imp 21793 89
* 1 21790
+ 21795 5
= 112 21796
imp 21797 89
all 21798
imp 21799 89
imp 21800 89
imp 21794 21801
imp 21802 89
imp 21803 89
all 21804
imp 13948 89
all 21806
imp 21807 89
all 21808
spec 457 5 5638
spec 21809 1 21810
spec 455 112 21811
= 127 13086
imp 21813 89
imp 11757 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
spec 21817 1 5638
= 127 365
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
imp 363 21825
imp 21826 89
= 377 300
imp 21828 89
all 21829
imp 21830 89
imp 21831 89
imp 298 21832
imp 21833 89
= 377 1092
imp 21835 89
all 21836
imp 21837 89
imp 21838 89
imp 1091 21839
imp 21840 89
imp 21834 21841
imp 1165 21842
all 21843
all 21844
= 169 1170
imp 21846 89
all 21847
imp 21848 89
+ 1175 17
= 127 21850
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
imp 21849 21855
imp 21856 89
imp 21857 89
imp 21845 21858
imp 21859 89
imp 21860 89
imp 21827 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
spec 1306 17 5638
= 357 14015
imp 21868 89
all 21869
imp 21870 89
+ 14020 51
= 112 21872
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
imp 21871 21877
imp 21878 89
* 381 127
s 21880
= 519 21881
imp 21882 89
all 21883
imp 21884 89
* 1 21881
+ 21886 517
= 240 21887
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
imp 21885 21892
imp 21893 89
imp 1010 21894
imp 515 21895
all 21896
all 21897
imp 21898 21804
imp 21899 89
imp 21900 89
imp 21879 21901
imp 21902 89
spec 21864 5 5638
mp 21879 5638 5638
= 401 1738
imp 21906 89
all 21907
imp 21908 89
* 1455 240
s 21910
= 1087 21911
imp 21912 89
all 21913
imp 21914 89
* 1 21911
+ 21916 1085
= 377 21917
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
imp 21915 21922
imp 21923 89
imp 14763 21924
imp 21909 21925
* 381 377
s 21927
= 1237 21928
imp 21929 89
all 21930
imp 21931 89
* 1 21928
+ 21933 1235
= 464 21934
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
imp 21932 21939
imp 21940 89
imp 867 21941
imp 11904 21942
all 21943
spec 21944 5 5638
spec 21926 1 21945
= 1591 1281
imp 21947 89
all 21948
imp 21949 89
imp 14994 14105
imp 15266 21951
spec 15482 377 15483
spec 21952 459 21953
mp 515 21954 5638
spec 102 377 5638
mp 21950 21955 21956
mp 13054 21946 21957
mp 1010 21958 5638
intro 21959
intro 21960
gen 21961
gen 21962
mp 21898 5638 21963
mp 21803 21964 5638
intro 21965
mp 21900 21905 21966
intro 21967
mp 21903 21904 21968
intro 21969
mp 21866 21867 21970
intro 21971
mp 1308 5638 21972
* 13058 17
s 21974
= 380 21975
imp 21976 89
all 21977
imp 21978 89
* 1 21975
+ 21980 378
= 112 21981
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
imp 21979 21986
imp 21987 89
= 239 21975
imp 21989 89
all 21990
imp 21991 89
+ 21980 127
= 112 21993
imp 21994 89
all 21995
imp 21996 89
imp 21997 89
imp 21992 21998
imp 21999 89
* 11865 112
s 22001
= 1419 22002
imp 22003 89
all 22004
imp 22005 89
* 1 22002
+ 22007 240
= 127 22008
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
imp 22006 22013
imp 22014 89
= 7 22002
imp 22016 89
all 22017
imp 22018 89
+ 22007 5
= 127 22020
imp 22021 89
all 22022
imp 22023 89
imp 22024 89
imp 22019 22025
imp 22026 89
imp 22027 9867
imp 22015 22028
* 11911 127
s 22030
= 169 22031
imp 22032 89
all 22033
imp 22034 89
* 1 22031
+ 22036 17
= 240 22037
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
imp 22035 22042
imp 22043 89
= 7 22031
imp 22045 89
all 22046
imp 22047 89
+ 22036 5
= 240 22049
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
imp 22048 22054
imp 22055 89
imp 22056 104
imp 22044 22057
all 22058
imp 14763 104
imp 14751 22060
all 22061
all 22062
= 464 329
imp 22064 89
all 22065
imp 22066 89
imp 22067 89
imp 327 22068
imp 22069 89
= 464 341
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
imp 340 22075
imp 22076 89
imp 22077 104
imp 22070 22078
all 22079
all 22080
all 22081
spec 354 17 5638
spec 22082 5 22083
spec 22063 238 22084
spec 22059 112 22085
spec 22029 12363 22086
mp 22000 22087 5638
= 1419 241
imp 22089 89
all 22090
imp 22091 89
= 2962 459
imp 22093 89
all 22094
imp 22095 89
* 459 112
s 22097
= 7 22098
imp 22099 89
all 22100
imp 22101 89
* 1 22098
+ 22103 5
= 127 22104
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
imp 22102 22109
imp 22110 89
= 467 22002
imp 22112 89
all 22113
imp 22114 89
+ 22007 465
= 127 22116
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
imp 22115 22121
imp 22122 89
imp 22111 22123
imp 22096 22124
imp 13054 21895
all 22126
spec 22127 127 5638
spec 22125 1 22128
spec 92 238 5638
mp 22092 22129 22130
mp 21803 22131 5638
mp 21988 22088 22132
mp 21783 21973 22133
intro 22134
mp 21786 21820 22135
intro 22136
mp 21819 5638 22137
intro 22138
gen 22139
mp 21805 21812 22140
intro 22141
dne 22142
intro 22143
mp 499 5638 5638
intro 22145
intro 22146
mp 501 5638 22147
intro 22148
dne 22149
mp 499 22144 22150
intro 22151
mp 483 5638 5638
intro 22153
intro 22154
mp 501 5638 22155
intro 22156
dne 22157
mp 483 22152 22158
intro 22159
mp 502 5638 5638
intro 22161
intro 22162
mp 504 5638 22163
intro 22164
dne 22165
mp 502 22160 22166
intro 22167
mp 504 5638 14653
intro 22169
dne 22170
mp 372 22168 22171
intro 22172
mp 505 22173 5638
mp 21789 5638 22174
intro 22175
gen 22176
mp 507 5638 22177
intro 22178
dne 22179
mp 21782 5638 22180
intro 22181
gen 22182
mp 510 5638 22183
intro 22184
dne 22185
intro 22186
gen 22187
gen 22188
gen 22189
mp 574 21781 22190
intro 22191
imp 316 89
all 22193
+ 811 5
= 22195 17
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
imp 340 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
* 193 5
spec 446 22206 5638
spec 22205 17 22207
imp 348 89
all 22209
imp 22210 89
spec 22209 1 5638
= 22195 240
imp 22213 89
all 22214
imp 22215 89
imp 22216 89
imp 340 22217
imp 22218 89
imp 22219 348
* 737 1
+ 22221 5
= 22222 377
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
imp 1662 22227
imp 22228 89
imp 22229 1671
all 22230
= 309 464
imp 22232 89
all 22233
imp 22234 89
imp 22235 89
imp 298 22236
imp 22237 89
= 464 300
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 298 22243
imp 22244 89
imp 22238 22245
all 22246
all 22247
spec 451 112 5638
spec 22248 17 22249
spec 22231 5 22250
spec 22220 1 22251
mp 316 22252 5638
mp 307 22212 22253
intro 22254
mp 22211 5638 22255
intro 22256
gen 22257
mp 22194 22208 22258
intro 22259
dne 22260
gen 22261
gen 22262
gen 22263
mp 458 22192 22264
intro 22265
mp 298 5638 5638
intro 22267
intro 22268
mp 315 5638 22269
intro 22270
dne 22271
mp 298 5638 22272
mp 313 5638 5638
intro 22274
intro 22275
mp 315 5638 22276
intro 22277
dne 22278
spec 331 1 5638
+ 16175 17
= 22281 42
= 811 328
spec 66 294 5638
spec 22283 1 22284
refl 309
law 22286
subst 22282 308 299 22285 22287
= 1 22281
subst 22289 309 127 5638 22287
subst 9092 309 300 22288 22290
mp 301 22280 22291
intro 22292
mp 333 5638 22293
intro 22294
gen 22295
mp 312 22279 22296
intro 22297
dne 22298
mp 304 22273 22299
intro 22300
intro 22301
gen 22302
gen 22303
gen 22304
gen 22305
mp 452 22266 22306
intro 22307
= 279 168
imp 22309 89
all 22310
imp 22311 89
imp 22312 89
imp 278 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 445 22318
all 22319
= 7 168
imp 22321 89
all 22322
imp 22323 89
+ 20028 5
= 22325 0
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
imp 22324 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
ind 445
+ 58 0
= 22337 0
imp 22338 89
all 22339
imp 22340 89
imp 22341 89
imp 434 22342
imp 22343 89
spec 22333 0 5638
* 193 0
+ 22346 0
= 22347 0
spec 22339 0 5638
* 6 0
+ 22350 0
= 22351 1
mul0 193
law 22353
add0 22346
law 22355
subst 22352 22346 0 22354 22356
mp 22348 22349 22357
intro 22358
mp 22341 20864 22359
intro 22360
mp 22344 22345 22361
intro 22362
mp 22335 22336 22363
+ 249 5
= 22365 261
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
imp 18340 22370
imp 22371 89
imp 22372 89
all 22373
imp 22374 89
mp 439 5638 5638
intro 22376
intro 22377
mp 441 5638 22378
intro 22379
dne 22380
+ 19446 5
= 22382 238
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
imp 18423 22387
imp 22388 89
imp 22389 89
all 22390
imp 22391 89
= 6 261
imp 22393 89
= 14054 238
imp 22395 89
all 22396
imp 22397 89
+ 249 168
= 22399 261
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
imp 22398 22404
imp 22405 89
spec 22390 6 5638
imp 19269 89
= 14059 5
imp 22409 89
all 22410
imp 22411 89
imp 22408 22412
imp 14105 22413
spec 210 6 5638
spec 22414 261 22415
mp 15427 22416 5638
mp 22394 22417 5638
mp 22398 5638 22418
+ 266 6
= 22420 168
spec 22401 1 5638
+ 246 168
= 22423 1
s 279
+ 246 17
s 22426
= 22427 193
refl 22425
law 22429
subst 22428 279 17 5638 22430
addS 266 5
law 22432
subst 22424 22425 168 22431 22433
mp 22421 22422 22434
intro 22435
mp 22403 22419 22436
intro 22437
mp 22406 22407 22438
intro 22439
mp 22392 5638 22440
intro 22441
+ 249 0
= 22443 261
imp 22444 89
all 22445
imp 22446 89
imp 22447 89
imp 16277 22448
imp 22449 89
spec 22390 0 5638
spec 434 112 5638
mp 16277 5638 22452
* 261 193
+ 22454 0
= 22455 168
spec 22445 193 5638
* 238 6
+ 22458 0
= 22459 1
+ 266 261
+ 246 238
= 22462 1
+ 64 1
+ 64 168
= 22464 22465
= 1 238
subst 20938 6 261 5638 21164
refl 261
law 22469
subst 22467 261 6 22468 22470
+ 58 6
refl 22472
law 22473
subst 22466 6 261 22471 22474
subst 22463 22420 168 22434 22475
mulS 261 1
law 22477
add0 22454
law 22479
subst 22460 22454 22461 22478 22480
subst 22460 22461 168 22476 22481
mp 22456 22457 22482
intro 22483
mp 22447 22453 22484
intro 22485
mp 22450 22451 22486
intro 22487
mp 22392 5638 22488
intro 22489
mp 22394 22442 22490
intro 22491
dne 22492
mp 22392 5638 22493
intro 22494
gen 22495
mp 438 22381 22496
intro 22497
dne 22498
intro 22499
mp 278 5638 5638
intro 22501
intro 22502
mp 441 5638 22503
intro 22504
dne 22505
mp 278 22500 22506
mp 22375 5638 22507
intro 22508
gen 22509
mp 444 5638 22510
intro 22511
dne 22512
intro 22513
gen 22514
mp 22320 22364 22515
gen 22516
mp 447 22308 22517
intro 22518
imp 97 434
spec 175 0 5638
spec 22520 1 22521
mp 97 22522 18322
gen 22523
mp 435 22519 22524
intro 22525
= 5 51
= 239 14015
imp 22528 89
all 22529
imp 22530 89
+ 14020 127
= 112 22532
imp 22533 89
all 22534
imp 22535 89
imp 22536 89
imp 22531 22537
imp 22538 89
= 112 1
imp 14028 22540
imp 22539 22541
= 169 13979
imp 22543 89
all 22544
imp 22545 89
+ 13984 17
= 127 22547
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
imp 22546 22552
imp 22553 89
= 7 13979
imp 22555 89
all 22556
imp 22557 89
+ 13984 5
= 127 22559
imp 22560 89
all 22561
imp 22562 89
imp 22563 89
imp 22558 22564
imp 22565 89
imp 22566 104
imp 22554 22567
all 22568
= 377 329
imp 22570 89
all 22571
imp 22572 89
imp 22573 89
imp 327 22574
imp 22575 89
= 377 341
imp 22577 89
all 22578
imp 22579 89
imp 22580 89
imp 340 22581
imp 22582 89
imp 22583 104
imp 22576 22584
all 22585
all 22586
all 22587
spec 354 5 5638
spec 22588 1 22589
spec 352 0 22590
spec 22569 17 22591
spec 22542 51 22592
mp 413 22593 5638
mp 372 22594 5638
intro 22595
mp 413 5638 5638
intro 22597
intro 22598
mp 415 5638 22599
intro 22600
dne 22601
mp 413 22596 22602
intro 22603
mp 400 5638 5638
intro 22605
intro 22606
mp 415 5638 22607
intro 22608
dne 22609
mp 400 22604 22610
intro 22611
mp 416 5638 5638
intro 22613
intro 22614
mp 418 5638 22615
intro 22616
dne 22617
mp 416 22612 22618
intro 22619
mp 418 5638 14653
intro 22621
dne 22622
mp 372 22620 22623
intro 22624
mp 419 22625 5638
mp 5694 5638 22626
intro 22627
gen 22628
mp 421 5638 22629
intro 22630
dne 22631
mp 22527 5638 22632
intro 22633
gen 22634
mp 424 5638 22635
intro 22636
dne 22637
intro 22638
gen 22639
gen 22640
mp 429 22526 22641
intro 22642
+ 811 17
= 22644 240
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
imp 327 22649
imp 22650 89
+ 16320 112
= 22652 377
imp 22653 89
all 22654
imp 22655 89
imp 22656 89
imp 16156 22657
imp 22658 89
= 7 15539
imp 22660 89
all 22661
imp 22662 89
+ 16320 5
= 22664 377
imp 22665 89
all 22666
imp 22667 89
imp 22668 89
imp 22663 22669
imp 22670 89
imp 22671 9236
imp 22659 22672
+ 16332 17
= 22674 464
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
imp 15570 22679
imp 22680 89
= 7 15566
imp 22682 89
all 22683
imp 22684 89
+ 16332 5
= 22686 464
imp 22687 89
all 22688
imp 22689 89
imp 22690 89
imp 22685 22691
imp 22692 89
imp 22693 104
imp 22681 22694
all 22695
= 267 516
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 265 22701
imp 22702 89
= 279 516
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
imp 278 22708
imp 22709 89
imp 22710 104
imp 22703 22711
all 22712
all 22713
spec 291 127 5638
spec 22714 293 22715
spec 22696 5 22716
spec 22673 1 22717
+ 15544 5
= 377 22719
imp 22720 89
all 22721
imp 22722 89
imp 22723 89
imp 22663 22724
imp 22725 89
imp 22726 22671
+ 16354 5
= 22728 464
imp 22729 89
all 22730
imp 22731 89
imp 22732 89
imp 858 22733
imp 22734 89
imp 867 22735
all 22736
= 516 300
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
imp 298 22742
imp 22743 89
= 309 516
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
imp 298 22749
imp 22750 89
imp 22744 22751
all 22752
all 22753
spec 320 127 5638
spec 22754 112 22755
spec 22737 17 22756
spec 22727 5 22757
mp 336 22758 5638
mp 22651 22718 22759
spec 22727 1 22757
mp 348 22761 5638
mp 22219 22760 22762
intro 22763
intro 22764
gen 22765
gen 22766
gen 22767
gen 22768
gen 22769
mp 355 22643 22770
intro 22771
mp 306 5638 22269
intro 22773
dne 22774
mp 298 5638 22775
spec 22646 1 5638
= 22281 1
subst 22778 300 127 16097 22288
mp 310 22777 22779
intro 22780
mp 22648 5638 22781
intro 22782
gen 22783
mp 303 16088 22784
intro 22785
dne 22786
mp 313 22776 22787
intro 22788
intro 22789
gen 22790
gen 22791
gen 22792
gen 22793
mp 321 22772 22794
intro 22795
imp 251 89
all 22797
= 247 22426
= 16689 13305
imp 22800 9545
= 13284 13
imp 22802 9604
all 22803
spec 46 112 5638
spec 22804 17 22805
spec 22801 246 22806
+ 19896 127
= 22808 1
= 377 1
+ 19446 112
+ 19896 112
= 22811 22812
imp 679 9236
imp 121 22814
spec 214 5 5638
spec 22815 1 22816
= 401 241
imp 22818 89
all 22819
imp 22820 89
= 239 459
imp 22822 89
all 22823
imp 22824 89
+ 536 112
= 22826 377
+ 19446 127
= 22828 377
imp 22829 204
imp 22827 22830
imp 22825 22831
= 1419 1281
imp 22833 89
all 22834
imp 22835 89
+ 1169 127
= 22837 464
* 459 1
+ 22839 240
= 22840 464
imp 22841 204
imp 22838 22842
imp 22836 22843
all 22844
= 2962 1738
imp 22846 89
all 22847
imp 22848 89
+ 1282 240
= 22850 516
* 1281 1
+ 22852 17
= 22853 516
imp 22854 204
imp 22851 22855
imp 22849 22856
all 22857
all 22858
= 239 1482
imp 22860 89
all 22861
imp 22862 89
+ 2742 112
= 22864 986
* 1738 1
+ 22866 17
= 22867 986
imp 22868 204
imp 22865 22869
imp 22863 22870
all 22871
all 22872
all 22873
= 247 1234
= 250 1234
imp 22876 204
imp 22875 22877
imp 245 22878
all 22879
all 22880
all 22881
all 22882
spec 259 240 5638
spec 22883 127 22884
spec 22874 17 22885
spec 22859 112 22886
spec 22845 1 22887
spec 22832 5 22888
mp 22821 22889 5638
mp 251 22890 5638
mp 248 22891 5638
mp 108 22817 22892
= 1419 459
imp 22894 89
all 22895
imp 22896 89
= 22808 377
= 22811 377
imp 22899 679
imp 22898 22900
imp 22897 22901
= 2962 1281
imp 22903 89
all 22904
imp 22905 89
+ 1169 240
= 22907 464
+ 22839 127
= 22909 464
imp 22910 204
imp 22908 22911
imp 22906 22912
all 22913
= 3442 1738
imp 22915 89
all 22916
imp 22917 89
+ 1282 377
= 22919 516
imp 22920 22855
imp 22918 22921
all 22922
all 22923
spec 22874 112 22885
spec 22924 17 22925
spec 22914 5 22926
spec 22902 1 22927
mp 245 22928 5638
mp 248 22929 5638
mp 251 22930 5638
mp 204 22893 22931
subst 10154 5 1 22932 10237
subst 2674 1 5 22933 7202
refl 22426
law 22935
subst 22813 5 1 22934 22936
= 1 22826
refl 250
law 22939
subst 22938 250 240 5638 22940
subst 22810 250 22426 22937 22941
subst 22809 240 22426 22942 5638
mp 22799 22807 22943
mp 9440 5638 22944
intro 22945
gen 22946
mp 22798 5638 22947
intro 22948
dne 22949
mp 37 5638 22950
intro 22951
gen 22952
mp 270 5638 22953
intro 22954
dne 22955
intro 22956
mp 283 5638 5638
intro 22958
intro 22959
mp 285 5638 22960
intro 22961
dne 22962
mp 283 22957 22963
intro 22964
mp 285 5638 22503
intro 22966
dne 22967
mp 278 22965 22968
intro 22969
mp 286 22970 5638
intro 22971
mp 271 5638 5638
intro 22973
intro 22974
mp 273 5638 22975
intro 22976
dne 22977
mp 271 22972 22978
intro 22979
mp 265 5638 5638
intro 22981
intro 22982
mp 273 5638 22983
intro 22984
dne 22985
mp 265 22980 22986
intro 22987
mp 274 22988 5638
intro 22989
intro 22990
gen 22991
gen 22992
gen 22993
gen 22994
mp 292 22796 22995
intro 22996
s 22808
+ 22998 1
= 22999 22808
imp 23000 89
all 23001
imp 23002 89
spec 181 247 5638
+ 22826 1
= 23005 22808
imp 23006 89
all 23007
imp 23008 89
= 22999 22826
imp 23010 89
all 23011
imp 23012 89
+ 22097 240
s 23014
+ 23015 1
* 459 17
+ 23017 127
= 23016 23018
imp 23019 89
all 23020
imp 23021 89
+ 23018 1
= 23023 5
imp 23024 89
all 23025
imp 23026 89
= 23016 5
imp 23028 89
all 23029
imp 23030 89
imp 23027 23031
imp 23022 23032
* 1281 127
+ 23034 377
s 23035
+ 23036 1
= 23037 17
imp 23038 89
all 23039
imp 23040 89
= 23037 5
imp 23042 89
all 23043
imp 23044 89
imp 108 23045
imp 23041 23046
all 23047
s 247
spec 125 23049 5638
spec 23048 250 23050
spec 23033 247 23051
+ 19896 241
+ 23053 1
= 23054 22826
imp 23055 89
all 23056
imp 23057 89
= 22999 23053
imp 23059 89
all 23060
imp 23061 89
+ 22097 459
= 23016 23063
imp 23064 89
all 23065
imp 23066 89
+ 23063 1
= 23068 5
imp 23069 89
all 23070
imp 23071 89
imp 23072 23031
imp 23067 23073
spec 23048 22462 23050
spec 23074 250 23075
+ 19896 238
+ 23077 1
= 23078 23053
imp 23079 89
all 23080
imp 23081 89
= 22999 23077
imp 23083 89
all 23084
imp 23085 89
+ 22097 241
= 23016 23087
imp 23088 89
all 23089
imp 23090 89
+ 23087 1
= 23092 5
imp 23093 89
all 23094
imp 23095 89
imp 23096 23031
imp 23091 23097
+ 246 261
spec 23048 23099 23050
spec 23098 22462 23100
= 23049 23099
= 22998 1
imp 23103 23031
spec 110 23049 5638
spec 23104 23099 23105
= 1 23077
addS 246 112
law 23108
refl 23099
law 23110
subst 23107 23099 23049 23109 23111
mp 23102 23106 23112
mp 23086 23101 23113
+ 19896 1
= 23115 19896
imp 23116 89
all 23117
imp 23118 89
+ 22097 1
= 23120 22097
imp 23121 89
all 23122
imp 23123 89
= 1419 5
imp 23125 89
all 23126
imp 23127 89
+ 22097 5
= 23092 23129
imp 23130 89
all 23131
imp 23132 89
imp 23128 23133
imp 23124 23134
+ 23034 1
= 23136 23034
imp 23137 89
all 23138
imp 23139 89
+ 23034 17
+ 23141 1
+ 23034 5
= 23142 23143
imp 23144 89
all 23145
imp 23146 89
imp 108 23147
imp 23140 23148
all 23149
+ 14515 1
= 23151 112
imp 23152 89
all 23153
imp 23154 89
+ 14515 17
+ 23156 1
= 23157 135
imp 23158 89
all 23159
imp 23160 89
imp 108 23161
imp 23155 23162
all 23163
all 23164
spec 144 246 5638
spec 23165 246 23166
spec 23150 261 23167
spec 23135 238 23168
spec 92 246 5638
mp 23119 23169 23170
mp 245 23171 5638
mp 23082 23114 23172
mp 23062 23076 23173
+ 536 1
= 23175 22826
imp 23176 89
all 23177
imp 23178 89
= 23054 536
imp 23180 89
all 23181
imp 23182 89
= 23068 23017
imp 23184 89
all 23185
imp 23186 89
+ 23017 1
= 23188 5
imp 23189 89
all 23190
imp 23191 89
imp 23192 23072
imp 23187 23193
+ 23034 1281
+ 23195 1
= 23196 17
imp 23197 89
all 23198
imp 23199 89
= 23196 5
imp 23201 89
all 23202
imp 23203 89
imp 108 23204
imp 23200 23205
all 23206
spec 125 22462 5638
spec 23207 249 23208
spec 23194 250 23209
* 241 168
+ 23211 1
= 23212 536
imp 23213 89
all 23214
imp 23215 89
= 23054 23211
imp 23217 89
all 23218
imp 23219 89
* 459 261
= 23068 23221
imp 23222 89
all 23223
imp 23224 89
+ 23221 1
= 23226 5
imp 23227 89
all 23228
imp 23229 89
imp 23230 23072
imp 23225 23231
spec 23207 22458 23208
spec 23232 249 23233
= 22462 22458
= 23053 1
imp 23236 23072
spec 110 22462 5638
spec 23237 22458 23238
= 1 23211
mulS 238 5
law 23241
refl 22458
law 23243
subst 23240 22458 22462 23242 23244
mp 23235 23239 23245
mp 23220 23234 23246
= 23226 1169
imp 23248 89
all 23249
imp 23250 89
imp 14105 23251
imp 22096 23252
= 3442 1281
imp 23254 89
all 23255
imp 23256 89
* 1281 17
+ 23258 1
= 23259 1282
imp 23260 89
all 23261
imp 23262 89
imp 108 23263
imp 23257 23264
all 23265
= 3908 112
imp 23267 89
all 23268
imp 23269 89
* 1738 17
+ 23271 1
= 23272 148
imp 23273 89
all 23274
imp 23275 89
imp 108 23276
imp 23270 23277
all 23278
all 23279
spec 157 238 5638
spec 23280 238 23281
spec 23266 6 23282
spec 23253 1 23283
mp 22092 23284 22130
mp 186 23285 5638
mp 23216 23247 23286
mp 23183 23210 23287
= 250 250
spec 23177 17 5638
mp 23289 23290 22940
intro 23291
mp 23179 23288 23292
mp 23058 23174 23293
mp 23013 23052 23294
= 250 247
= 22826 1
imp 23297 23027
spec 110 250 5638
spec 23298 247 23299
= 1 22808
refl 247
law 23302
subst 23301 247 240 5638 23303
subst 23297 240 247 23304 5638
mp 23296 23300 23305
mp 23009 23295 23306
mp 23003 23004 23307
intro 23308
imp 204 89
spec 236 1 5638
spec 235 5 23311
mp 23310 23312 5638
mp 186 23309 23313
intro 23314
dne 23315
intro 23316
intro 23317
intro 23318
gen 23319
gen 23320
gen 23321
gen 23322
gen 23323
gen 23324
mp 260 22997 23325
intro 23326
imp 2674 89
spec 209 5 18544
imp 687 679
spec 206 5 5638
spec 23330 1 23331
mp 200 23332 5638
mp 204 23329 23333
spec 21068 1 21069
subst 2674 1 5 5638 7202
mp 104 23335 23336
mp 108 5638 23337
intro 23338
mp 23328 23334 23339
intro 23340
gen 23341
gen 23342
mp 237 23327 23343
intro 23344
imp 117 89
= 221 220
= 220 12343
= 17 112
imp 23348 23349
imp 19241 23350
= 12343 221
imp 23352 2532
imp 1314 23353
all 23354
spec 226 5 5638
spec 23355 17 23356
spec 23351 1 23357
imp 20895 724
spec 206 17 5638
spec 23359 5 23360
mp 23346 23361 5638
mp 735 23358 23362
* 112 6
= 1 23364
refl 220
law 23366
subst 23365 220 221 5638 23367
mp 23347 23363 23368
subst 10154 5 17 23369 10237
mp 37 5638 23370
intro 23371
= 12343 220
imp 23373 9440
imp 132 23374
* 127 193
= 23376 221
= 127 5
imp 23377 23378
imp 10110 23379
all 23380
spec 226 17 5638
spec 23381 5 23382
spec 23375 1 23383
mp 117 23384 5638
mp 222 23385 5638
mp 37 5638 23386
intro 23387
mp 23346 23372 23388
intro 23389
dne 23390
intro 23391
gen 23392
gen 23393
gen 23394
mp 230 23345 23395
intro 23396
= 20491 0
= 127 128
= 1 16913
refl 13033
law 23401
subst 23400 13033 112 17707 23402
subst 23399 0 1 20813 23403
subst 9867 113 17 5638 23404
intro 23405
= 22464 0
= 17380 0
imp 23408 191
spec 218 64 5638
spec 23409 1 23410
+ 10606 5
= 23412 1
= 1 20904
mulS 1 5
law 23415
refl 20491
law 23417
subst 23414 20491 22464 23416 23418
subst 23413 20491 0 5638 23419
mp 23407 23411 23420
mp 191 23406 23421
intro 23422
+ 23364 20491
+ 23364 0
= 23424 23425
+ 1 20904
= 23427 19304
= 20904 0
imp 23428 23429
+ 1 20909
= 23431 13
= 20909 5
imp 23432 23433
all 23434
spec 46 20491 5638
spec 23435 0 23436
spec 23430 23364 23437
* 127 168
+ 23439 20904
= 23440 1
* 113 6
* 13355 168
= 23443 1
* 17 6
* 112 168
= 23446 1
+ 23439 0
= 1 23448
add0 23364
law 23450
refl 23425
law 23452
subst 23449 23425 23364 23451 23453
= 1 23439
refl 23364
law 23456
subst 23455 23364 23445 5638 23457
subst 23447 23364 23425 23454 23458
* 1 168
= 23443 23460
refl 23442
law 23462
subst 23461 113 17 5638 23463
subst 23444 23445 23425 23459 23464
+ 12380 112
+ 64 23466
+ 1 23467
= 1 23443
* 13305 16899
+ 5 127
* 23471 13276
= 23472 1
+ 1 64
+ 23474 23466
+ 19541 1
+ 5 17380
= 23476 23477
spec 22 64 16685
spec 23478 23466 23479
* 1 16899
* 112 16899
+ 23481 23482
* 5 13276
* 127 13276
+ 23484 23485
= 23486 1
+ 23474 23482
+ 19541 23485
= 23489 23476
= 23485 1
+ 112 12380
spec 17129 12380 17130
+ 17543 148
* 127 51
+ 23495 146
= 23496 1
+ 112 148
+ 127 146
= 23499 128
refl 23498
law 23501
subst 23500 148 12380 12396 23502
= 23496 19826
spec 53 112 5638
refl 23494
law 23506
subst 23504 17543 112 23505 23507
subst 23497 23498 23492 23503 23508
* 127 430
+ 23495 2375
= 23510 23511
spec 19611 51 19612
spec 23512 5 23513
subst 23491 23494 23492 23509 23514
subst 23491 23492 23466 23493 23515
refl 23488
law 23517
subst 23490 23482 23466 23516 23518
+ 1 23485
= 23486 23520
= 23484 1
+ 52 64
+ 16737 10606
+ 1 10606
= 23524 23525
refl 23523
law 23527
subst 23526 52 1 16798 23528
spec 16805 5 16806
subst 23522 23523 23474 23529 23530
refl 23483
law 23532
subst 23521 23481 23474 23531 23533
subst 23487 23488 23475 23519 23534
* 23471 1
+ 59 2375
= 23536 23537
spec 79 112 16816
spec 23538 16899 23539
subst 23473 23483 23475 23535 23540
subst 23473 23475 23468 23480 23541
* 13305 6
* 23471 168
= 23544 23536
refl 23543
law 23546
subst 23545 6 16899 19288 23547
spec 17129 1 17130
subst 23461 113 13305 23549 23463
subst 23444 23543 23470 23548 23550
subst 23444 23470 23468 23542 23551
subst 23469 23442 23468 23552 23463
+ 23466 23474
+ 12360 127
+ 23555 19541
= 23556 1
+ 64 112
+ 1 23558
+ 12380 23559
+ 10606 127
+ 5 23561
+ 12360 23562
= 23563 1
+ 12380 23558
+ 1 23565
+ 12360 23561
+ 5 23567
= 23568 8
+ 12360 17380
+ 10606 18698
= 23570 23571
spec 19718 64 19719
spec 23572 112 23573
refl 23566
law 23575
subst 23569 23565 23467 23574 23576
spec 19718 1 19719
spec 18700 23558 23578
subst 23564 23566 23468 23577 23579
+ 112 23474
+ 12380 23581
+ 127 19541
+ 12360 23583
= 23584 18698
= 23583 1
+ 112 64
+ 1 23587
+ 127 10606
+ 5 23589
= 23590 8
spec 17129 64 17130
refl 23588
law 23593
subst 23591 23587 23558 23592 23594
spec 13340 64 17149
subst 23586 23588 23559 23595 23596
refl 23582
law 23598
subst 23585 23581 23559 23597 23599
+ 23555 1
+ 12360 128
= 23601 23602
+ 1036 5
+ 23604 1
= 23605 19714
all 23606
spec 23 12380 5638
spec 23607 112 23608
spec 23603 23474 23609
subst 23557 23582 23560 23600 23610
subst 23557 23560 23468 23580 23611
+ 23466 20491
+ 23555 20904
= 23614 23601
= 20904 1
= 20904 59
subst 23617 6 16899 19288 23418
subst 23616 23481 23474 23531 23618
refl 23613
law 23620
subst 23615 20491 23474 23619 23621
= 23440 23427
= 23439 1
= 23439 2375
subst 23625 6 16899 19288 23457
subst 23624 23482 23466 23516 23626
refl 23424
law 23628
subst 23623 23364 23466 23627 23629
subst 23441 23613 23554 23622 23630
subst 23441 23554 23468 23612 23631
subst 23441 23468 23442 23553 23632
subst 23441 23442 23425 23465 23633
mp 23426 23438 23634
mp 23398 23423 23635
mp 9440 5638 23636
intro 23637
gen 23638
mp 116 5638 23639
intro 23640
dne 23641
intro 23642
intro 23643
gen 23644
gen 23645
gen 23646
mp 227 23397 23647
intro 23648
+ 5 193
= 23650 0
= 193 0
imp 23651 23652
imp 217 23653
all 23654
= 19304 0
imp 23656 2415
ind 217
intro 10403
mp 23657 23658 23659
= 9 0
nz 8
law 23662
s 18
= 23664 1
+ 17 6
= 1 23666
addS 5 1
law 23668
refl 23650
law 23670
subst 23667 23650 9 23669 23671
subst 23665 23650 0 5638 23672
mp 23661 23663 23673
intro 23674
dne 23675
intro 23676
intro 23677
gen 23678
mp 23655 23660 23679
gen 23680
mp 219 23649 23681
intro 23682
spec 15482 1 15483
spec 18316 5 23684
spec 14337 1 14338
mp 108 23686 5638
mp 187 23687 5638
mp 186 23685 23688
mp 204 23689 5638
mp 15464 15465 23690
intro 23691
dne 23692
intro 23693
intro 23694
gen 23695
gen 23696
mp 215 23683 23697
intro 23698
mp 192 20806 5638
= 239 112
imp 23701 89
all 23702
imp 23703 89
spec 23702 1 5638
+ 238 5
= 23706 1
= 1 133
refl 135
law 23709
subst 23708 135 17 5638 23710
subst 2583 17 135 23711 7232
= 23706 128
+ 51 13305
+ 112 193
+ 127 6
= 1 23716
= 23716 1
+ 127 16899
= 23719 1
+ 51 13355
= 23721 430
refl 13336
law 23723
subst 23722 113 13305 23549 23724
+ 127 430
+ 51 128
= 23726 23727
spec 17141 51 17142
spec 23728 1 23729
subst 23720 13336 23714 23725 23730
= 23716 128
refl 23715
law 23733
subst 23732 193 430 19318 23734
subst 23718 13335 23714 23731 23735
subst 23717 23715 23714 23736 23734
+ 13278 1
+ 13333 5
= 23739 1
+ 13333 1
= 23741 23727
spec 18713 112 18714
spec 23742 1 23743
subst 23740 13336 23714 23725 23744
= 23706 13
refl 401
law 23747
subst 23746 261 13278 17717 23748
subst 23707 23738 23714 23745 23749
subst 23707 23714 23715 23737 23750
subst 23713 193 5 20045 23751
subst 23707 135 17 23712 23752
mp 18311 23705 23753
intro 23754
mp 23704 5638 23755
intro 23756
gen 23757
mp 196 23700 23758
intro 23759
dne 23760
mp 18314 5638 23761
intro 23762
= 112 113
subst 23764 0 1 20813 13039
subst 22540 25 5 5638 23765
mp 37 5638 23766
intro 23767
dne 23768
mp 18314 5638 23769
intro 23770
mp 192 23763 23771
intro 23772
dne 23773
mp 18314 5638 23774
intro 23775
gen 23776
mp 107 5638 23777
intro 23778
dne 23779
intro 23780
intro 23781
gen 23782
gen 23783
mp 211 23699 23784
intro 23785
imp 186 89
= 8 168
imp 23788 89
all 23789
imp 23790 89
imp 23787 23791
all 23792
imp 206 23793
all 23794
imp 97 89
imp 23796 2694
all 23797
ind 206
mp 97 5638 18322
intro 23800
dne 23801
intro 23802
gen 23803
mp 23798 23799 23804
= 25 261
imp 23806 89
all 23807
imp 23808 89
spec 175 1 5638
spec 174 17 23810
spec 23359 1 5638
= 239 6
imp 23813 89
all 23814
imp 23815 89
imp 900 23816
spec 175 17 5638
spec 23817 1 23818
mp 121 23819 5638
subst 15479 193 5 20045 23820
mp 18314 5638 23821
intro 23822
mp 687 23812 23823
mp 679 23811 23824
subst 20891 193 5 20045 23825
mp 23809 5638 23826
intro 23827
gen 23828
mp 196 23700 23829
intro 23830
dne 23831
mp 23791 5638 23832
intro 23833
spec 97 6 5638
subst 20824 0 1 20813 23835
mp 23791 5638 23836
intro 23837
mp 192 23834 23838
intro 23839
dne 23840
intro 23841
gen 23842
intro 23843
gen 23844
mp 23795 23805 23845
mp 207 23786 23846
intro 23847
imp 23652 89
= 6 193
imp 23850 89
all 23851
imp 23852 89
imp 23849 23853
imp 198 23854
all 23855
= 0 193
imp 23857 89
all 23858
imp 23859 89
imp 2428 23860
ind 198
dne 10405
intro 23863
mp 23861 23862 23864
= 193 193
spec 23851 1 5638
refl 193
law 23868
mp 23866 23867 23869
intro 23870
intro 23871
intro 23872
gen 23873
mp 23856 23865 23874
mp 199 23848 23875
intro 23876
mp 186 23685 5638
spec 110 1 5638
spec 109 5 23879
subst 10154 5 1 5638 10237
mp 2674 23880 23881
mp 204 23878 23882
mp 15464 15465 23883
intro 23884
intro 23885
gen 23886
gen 23887
mp 190 23877 23888
intro 23889
nz 1
law 23891
= 23650 19274
+ 1 6
= 23894 19304
= 6 0
imp 23895 23896
+ 1 168
= 23898 13
= 168 5
imp 23899 23900
all 23901
spec 46 193 5638
spec 23902 0 23903
spec 23897 5 23904
= 23666 1
= 1 13032
refl 19274
law 23908
subst 23907 19274 5 19278 23909
subst 19254 5 19274 23910 5638
+ 17 16899
= 23912 1
+ 17 430
= 23914 19263
spec 16983 51 16984
spec 23915 1 23916
subst 23913 18171 19251 19261 23917
= 23666 25
subst 23919 193 430 19318 23671
subst 23906 18170 19251 23918 23920
subst 23906 19251 7 19293 23921
subst 23906 7 19274 23911 23922
mp 23893 23905 23923
mp 23652 23892 23924
mp 89 5638 23925
intro 23926
gen 23927
mp 179 5638 23928
intro 23929
dne 23930
intro 23931
gen 23932
mp 182 23890 23933
intro 23934
spec 21174 1 5638
+ 261 5
= 23937 193
= 1 135
refl 25
law 23940
subst 23939 25 5 5638 23941
subst 10154 5 25 23942 10237
= 23937 1
+ 51 42
s 25
s 135
= 1 23947
= 23947 1
+ 42 51
+ 5 112
+ 23951 51
= 23952 1
+ 1 13276
spec 18172 17 18174
+ 1 13304
+ 5 2124
= 23957 8
refl 23956
law 23959
subst 23958 13304 13276 13308 23960
+ 23951 1
= 23962 16981
spec 22 17 16685
spec 23963 51 23964
subst 23953 23956 23954 23961 23965
subst 23953 23954 23945 23955 23966
s 42
= 1 23952
+ 42 0
s 23970
+ 23951 0
s 23972
= 23973 193
add0 42
law 23975
refl 23971
law 23977
subst 23974 23970 42 23976 23978
addS 42 0
law 23980
subst 23953 23971 23968 23979 23981
refl 23950
law 23983
subst 23969 23950 23968 23982 23984
= 23947 193
spec 13306 1 13307
refl 23946
law 23988
subst 23986 25 42 23987 23989
subst 23949 23968 23950 23985 23990
subst 23949 23950 23945 23967 23991
subst 23948 23946 23945 23992 23989
+ 13278 5
= 23994 1
+ 51 135
= 23996 430
refl 19263
law 23998
subst 23997 25 42 23987 23999
= 23738 13336
spec 18713 17 18714
spec 24001 1 24002
subst 23995 19263 23945 24000 24003
= 23937 13
refl 169
law 24006
subst 24005 168 13276 13323 24007
subst 23944 19262 23945 24004 24008
subst 23944 23945 23946 23993 24009
subst 23938 25 5 23943 24010
mp 170 23936 24011
intro 24012
mp 21176 5638 24013
intro 24014
gen 24015
mp 107 5638 24016
intro 24017
dne 24018
intro 24019
gen 24020
gen 24021
mp 176 23935 24022
intro 24023
spec 130 1 5638
+ 113 5
= 24026 18
= 13356 113
= 13355 112
imp 24028 24029
= 14919 8
= 14918 5
imp 24031 24032
all 24033
spec 40 113 5638
spec 24034 17 24035
spec 24030 5 24036
+ 13355 17
= 24038 1
+ 1 23951
+ 133 5
= 1 24041
= 24041 1
+ 13271 5
= 24044 1
+ 5 13305
spec 32 112 16999
+ 17 13355
= 24048 25
refl 16981
law 24050
subst 24049 113 13305 23549 24051
+ 13271 1
+ 17 128
= 24053 24054
spec 16643 112 16644
spec 24055 1 24056
subst 24045 16981 24046 24052 24057
subst 24045 24046 24040 24047 24058
= 24041 13
spec 17129 5 17130
refl 159
law 24062
subst 24060 135 23951 24061 24063
subst 24043 23962 24040 24059 24064
subst 24042 159 24040 24065 24063
+ 13305 5
+ 23471 17
= 24068 1
+ 1 135
+ 5 133
= 24071 8
refl 24070
law 24073
subst 24072 135 23951 24061 24074
+ 23471 1
= 24076 13339
spec 22 112 16685
spec 24077 5 24078
subst 24069 24070 24040 24075 24079
= 24038 42
refl 24026
law 24082
subst 24081 113 13305 23549 24083
subst 24039 24067 24040 24080 24084
subst 24039 24040 159 24066 24085
subst 24039 159 18 5638 24086
mp 24027 24037 24087
mp 114 24025 24088
intro 24089
mp 132 5638 24090
intro 24091
gen 24092
mp 162 5638 24093
intro 24094
dne 24095
intro 24096
gen 24097
gen 24098
gen 24099
mp 167 24024 24100
intro 24101
+ 1123 1
= 24103 146
imp 24104 89
all 24105
imp 24106 89
+ 10939 1
= 24108 1123
imp 24109 89
all 24110
imp 24111 89
+ 12380 2375
+ 1123 24113
= 24114 146
spec 24110 24113 5638
+ 12360 64
+ 10939 24117
= 24118 563
= 1 16530
refl 816
law 24121
subst 24120 816 127 5638 24122
subst 3579 127 816 24123 16096
* 16530 5
+ 12360 24125
+ 10939 24126
* 16530 1
= 24127 24128
= 1 13355
refl 113
law 24131
subst 24130 113 17 5638 24132
subst 2583 17 113 24133 7232
= 24127 1
+ 12380 1036
+ 12363 24136
+ 64 24137
* 816 113
* 16530 13355
= 1 24140
= 24140 1
+ 5 240
* 24143 13305
+ 17 377
* 24145 23471
= 24146 1
+ 64 12380
+ 12363 1036
+ 24148 24149
+ 10606 12360
+ 378 13755
+ 24151 24152
= 24153 1
+ 12380 24149
+ 64 24155
+ 12360 24152
+ 10606 24157
= 24158 17380
+ 12360 16613
+ 378 18698
= 24160 24161
spec 19718 12363 19719
spec 24162 1036 24163
refl 24156
law 24165
subst 24159 24155 24137 24164 24166
+ 24151 1
= 24168 23571
spec 17490 12380 17491
spec 24169 24149 24170
subst 24154 24156 24138 24167 24171
* 5 13305
* 240 13305
+ 24173 24174
* 17 23471
* 377 23471
+ 24176 24177
= 24178 1
+ 24148 24174
+ 24151 24177
= 24181 24168
= 24177 1
+ 1268 1123
+ 2650 10939
= 24185 1
+ 12363 1123
+ 378 10939
= 24188 16613
spec 17210 112 17211
refl 24187
law 24191
subst 24189 1123 1036 24190 24192
+ 1 10939
= 24185 24194
refl 24184
law 24196
subst 24195 1268 12363 17212 24197
subst 24186 24187 24149 24193 24198
* 377 8
+ 2650 2066
= 24200 24201
* 464 8
+ 3146 2707
= 24203 24204
all 24205
spec 74 240 5638
spec 24206 1 24207
spec 24202 112 24208
subst 24183 24184 24149 24199 24209
refl 24180
law 24211
subst 24182 24174 24149 24210 24212
+ 1 24177
= 24178 24214
= 24176 1
+ 59 12380
+ 69 12360
= 24218 19563
refl 24217
law 24220
subst 24219 59 64 18758 24221
spec 16754 1 16755
spec 72 112 24223
subst 24216 24217 24148 24222 24224
refl 24175
law 24226
subst 24215 24173 24148 24225 24227
subst 24179 24180 24150 24213 24228
* 24145 1
+ 70 2066
= 24230 24231
* 135 1
+ 653 59
= 24233 24234
all 24235
spec 80 5 5638
spec 24236 240 24237
spec 24232 13305 24238
subst 24147 24175 24150 24229 24239
subst 24147 24150 24138 24172 24240
* 24143 113
* 24145 13355
= 24243 24230
refl 24242
law 24245
subst 24244 113 13305 23549 24246
* 1 13355
= 24140 24248
spec 16845 5 16846
refl 24139
law 24251
subst 24249 816 24143 24250 24252
subst 24142 24242 24144 24247 24253
subst 24142 24144 24138 24241 24254
subst 24141 24139 24138 24255 24252
+ 12363 12380
+ 64 24257
+ 1036 24258
+ 378 12360
+ 10606 24260
+ 13755 24261
= 24262 1
+ 1036 24257
+ 64 24264
+ 13755 24260
+ 10606 24266
= 24267 17380
= 24266 1
+ 1036 12380
+ 12363 24270
+ 13755 12360
+ 378 24272
= 24273 16613
+ 13755 1
+ 1 13755
= 24275 24276
spec 15 1036 5638
spec 24277 12380 24278
refl 24271
law 24280
subst 24274 24270 24136 24279 24281
+ 13755 16613
+ 378 24275
= 24283 24284
+ 13785 8
+ 13785 1
+ 5 24287
= 24286 24288
all 24289
spec 34 1036 5638
spec 24290 12363 24291
spec 24285 12380 24292
subst 24269 24271 24137 24282 24293
refl 24265
law 24295
subst 24268 24264 24137 24294 24296
+ 13755 17380
+ 10606 24275
= 24298 24299
spec 24290 64 24291
spec 24300 24257 24301
subst 24263 24265 24138 24297 24302
* 816 1
+ 12380 24304
+ 1036 24305
+ 13755 24126
= 24307 24275
= 24126 1
+ 64 12363
+ 12380 24310
+ 10606 378
+ 12360 24312
= 24313 1
+ 12380 12363
+ 64 24315
+ 12360 378
+ 10606 24317
= 24318 17380
spec 19564 12363 19565
refl 24316
law 24321
subst 24319 24315 24257 24320 24322
spec 23572 12363 23573
subst 24314 24316 24258 24323 24324
= 24126 18698
= 24125 1
* 24143 1
* 24145 5
= 24329 1
+ 59 1268
+ 69 2650
= 24332 1
+ 64 1268
+ 10606 2650
= 24335 17380
refl 24334
law 24337
subst 24336 1268 12363 17212 24338
= 24332 17216
refl 24331
law 24341
subst 24340 59 64 18758 24342
subst 24333 24334 24310 24339 24343
spec 24232 1 24238
subst 24330 24331 24310 24344 24345
= 24125 64
refl 24304
law 24348
subst 24347 816 24143 24250 24349
subst 24327 24328 24310 24346 24350
refl 24305
law 24352
subst 24326 24304 24310 24351 24353
subst 24309 24311 24258 24325 24354
refl 24306
law 24356
subst 24308 24305 24258 24355 24357
+ 1 24126
= 24127 24359
+ 1123 24305
refl 24361
law 24362
subst 24360 1123 1036 24190 24363
subst 24135 24306 24259 24358 24364
subst 24135 24259 24138 24303 24365
subst 24135 24138 24139 24256 24366
subst 24129 113 17 24134 24367
subst 24119 816 127 24124 24368
mp 24115 24116 24369
intro 24370
mp 24112 5638 24371
intro 24372
gen 24373
mp 116 5638 24374
intro 24375
dne 24376
mp 24107 5638 24377
intro 24378
gen 24379
mp 131 5638 24380
intro 24381
dne 24382
intro 24383
intro 24384
gen 24385
gen 24386
gen 24387
gen 24388
mp 158 24102 24389
intro 24390
+ 13268 1
= 24392 133
imp 24393 89
all 24394
imp 24395 89
+ 1126 1
= 24397 13268
imp 24398 89
all 24399
imp 24400 89
+ 13268 8
= 24402 133
spec 24399 8 5638
+ 1126 18
= 24405 13305
+ 16530 1
= 24405 24407
= 24405 1
+ 5 13330
+ 1 24410
+ 816 113
+ 16530 13355
= 1 24413
= 24413 1
+ 24143 13305
+ 24145 23471
= 24417 1
+ 1 13330
+ 5 24419
spec 32 13330 16999
+ 240 13305
+ 5 24422
+ 377 23471
+ 17 24424
= 24425 25
= 24424 1
+ 1 13268
+ 5 1126
= 24429 8
spec 16845 112 16846
refl 24428
law 24432
subst 24430 13268 13330 24431 24433
+ 464 8
+ 5 1591
= 24435 24436
all 24437
spec 34 240 5638
spec 24438 1 24439
spec 13296 112 24440
subst 24427 24428 24419 24434 24441
refl 24423
law 24443
subst 24426 24422 24419 24442 24444
+ 24145 1
+ 17 2450
= 24446 24447
spec 16643 240 16644
spec 24448 13305 24449
subst 24418 24423 24420 24445 24450
subst 24418 24420 24411 24421 24451
+ 24143 113
+ 24145 13355
= 24454 24446
refl 24453
law 24456
subst 24455 113 13305 23549 24457
+ 1 13355
= 24413 24459
refl 24412
law 24461
subst 24460 816 24143 24250 24462
subst 24415 24453 24416 24458 24463
subst 24415 24416 24411 24452 24464
subst 24414 24412 24411 24465 24462
+ 13330 13
+ 127 377
+ 24468 16695
= 24469 1
+ 1 24143
+ 112 24471
+ 5 24145
+ 127 24473
= 24474 1
+ 112 24143
+ 1 24476
+ 127 24145
+ 5 24478
= 24479 8
+ 127 25
= 24481 24054
spec 17141 5 17142
spec 24482 240 24483
refl 24477
law 24485
subst 24480 24476 24410 24484 24486
spec 13340 24143 17149
subst 24475 24477 24411 24487 24488
+ 240 13
+ 112 24490
+ 377 16695
+ 127 24492
= 24493 128
= 24492 1
+ 1 816
+ 5 16530
= 24497 8
refl 24496
law 24499
subst 24498 816 24143 24250 24500
spec 13296 5 24440
subst 24495 24496 24471 24501 24502
refl 24491
law 24504
subst 24494 24490 24471 24503 24505
+ 24468 1
+ 127 2450
= 24507 24508
+ 816 1
= 24510 17138
all 24511
spec 23 112 5638
spec 24512 240 24513
spec 24509 13 24514
subst 24470 24491 24472 24506 24515
subst 24470 24472 24411 24489 24516
+ 13330 8
+ 24468 18
= 24519 24507
refl 24518
law 24521
subst 24520 8 13 16941 24522
+ 1 18
= 24405 24524
refl 24402
law 24526
subst 24525 13268 13330 24431 24527
subst 24409 24518 24467 24523 24528
subst 24409 24467 24411 24517 24529
subst 24409 24411 24412 24466 24530
subst 24408 113 17 24134 24531
subst 24406 816 127 24124 24532
mp 24403 24404 24533
intro 24534
mp 24401 5638 24535
intro 24536
gen 24537
mp 116 5638 24538
intro 24539
dne 24540
mp 24396 5638 24541
intro 24542
gen 24543
mp 131 5638 24544
intro 24545
dne 24546
intro 24547
intro 24548
gen 24549
gen 24550
gen 24551
gen 24552
mp 145 24391 24553
intro 24554
= 13338 17
spec 9885 8 5638
+ 240 18
= 24558 1
= 24558 13
= 1 14918
subst 24561 13355 112 5638 15035
refl 112
law 24563
subst 3099 112 13355 24562 24564
+ 1 23471
+ 14918 5
= 1 24567
= 24567 1
+ 15219 5
= 24570 1
+ 5 16689
spec 32 127 16999
+ 17 816
= 24574 25
spec 13285 1 13286
refl 13339
law 24577
subst 24575 128 16689 24576 24578
+ 15219 1
+ 17 2307
= 24580 24581
spec 16643 127 16644
spec 24582 1 24583
subst 24571 13339 24572 24579 24584
subst 24571 24572 24566 24573 24585
= 24567 13
spec 13285 5 13286
refl 13356
law 24589
subst 24587 13355 23471 24588 24590
subst 24569 24076 24566 24586 24591
subst 24568 13356 24566 24592 24590
+ 127 13
+ 240 16695
= 24595 1
+ 5 14918
= 24597 8
refl 24459
law 24599
subst 24598 13355 23471 24588 24600
spec 13297 1 13298
spec 17140 5 24602
subst 24596 24459 24566 24601 24603
= 24558 2307
refl 13338
law 24606
subst 24605 8 13 16941 24607
subst 24559 24594 24566 24604 24608
subst 24559 24566 13356 24593 24609
subst 24560 13355 112 24565 24610
subst 24559 113 17 24134 24611
mp 24556 24557 24612
intro 24613
mp 9887 5638 24614
intro 24615
gen 24616
mp 116 5638 24617
intro 24618
dne 24619
mp 1314 5638 24620
intro 24621
gen 24622
mp 116 5638 24623
intro 24624
dne 24625
intro 24626
intro 24627
gen 24628
gen 24629
gen 24630
mp 126 24555 24631
intro 24632
= 19274 1
spec 106 0 5638
= 13032 1
subst 24636 5 1 5638 19278
mp 24634 24635 24637
intro 24638
intro 24639
gen 24640
gen 24641
mp 111 24633 24642
intro 24643
= 19299 193
spec 100 51 5638
= 1 6
subst 24647 193 430 19318 23869
subst 19303 430 193 24648 19301
mp 24645 24646 24649
intro 24650
gen 24651
mp 103 24644 24652
intro 24653
spec 95 1 5638
spec 3 1 5638
mp 3 24655 24656
intro 24657
gen 24658
mp 98 24654 24659
intro 24660
= 19304 1
spec 90 0 5638
mp 24662 24663 19308
intro 24664
gen 24665
mp 93 24661 24666
intro 24667
* 69 193
* 17 221
= 24669 24670
imp 84 24671
all 24672
* 59 0
* 1 0
* 5 24675
= 24674 24676
ind 84
* 69 0
= 24679 1
* 5 0
* 17 0
= 24682 70
= 1 24681
mul0 1
law 24685
refl 24675
law 24687
subst 24684 24675 0 24686 24688
refl 24681
law 24690
subst 24683 0 24675 24689 24691
= 1 24682
mul0 5
law 24694
subst 24693 24681 0 24695 24691
subst 20807 24681 24676 24692 24696
mul0 59
law 24698
subst 24680 0 24676 24697 24699
mp 24677 24678 24700
* 709 6
= 24702 1
+ 82 69
* 709 5
+ 24705 709
= 24706 1
+ 83 69
+ 19967 709
= 24709 1
+ 59 5
* 17 24711
+ 69 17
* 112 24713
= 24714 653
= 1 23445
mulS 5 1
law 24717
refl 221
law 24719
subst 24716 221 24711 24718 24720
refl 24712
law 24722
subst 24715 24711 221 24721 24723
= 1 24714
+ 69 1
* 112 24726
+ 19967 653
= 24727 24728
spec 17556 59 17557
spec 24729 5 24730
subst 24725 24712 24708 24731 24723
subst 24710 24712 24670 24724 24732
= 24706 19057
refl 24704
law 24735
subst 24734 82 83 5638 24736
subst 24707 24708 24670 24733 24737
mulS 69 1
law 24739
subst 24703 24704 24670 24738 24740
intro 24741
gen 24742
mp 24673 24701 24743
gen 24744
gen 24745
mp 87 24668 24746
intro 24747
* 1471 5
= 24749 1
* 1 18
* 5 1471
= 24752 1
+ 2328 64
+ 12380 10606
= 24755 1
+ 70 64
+ 148 10606
+ 148 1
= 24758 24759
spec 66 1 5638
spec 65 5 24761
refl 24757
law 24763
subst 24760 64 59 24762 24764
= 24755 23525
spec 65 17 24761
refl 24754
law 24768
subst 24766 2328 70 24767 24769
subst 24756 24757 77 24765 24770
* 5 113
+ 12380 59
= 24772 24773
spec 73 17 16790
spec 24774 5 24775
subst 24753 24754 77 24771 24776
* 1471 1
* 1 1471
= 24778 24779
spec 66 18 5638
spec 24780 1 24781
subst 24750 24751 77 24777 24782
gen 24783
gen 24784
gen 24785
mp 81 24748 24786
intro 24787
* 17 23650
+ 69 220
= 24789 24790
imp 72 24791
all 24792
* 5 19304
+ 59 24681
= 24794 24795
ind 72
* 17 19274
= 24798 1
= 69 1
+ 59 0
+ 69 0
= 24802 24726
refl 24801
law 24804
subst 24803 0 24681 24696 24805
= 1 24802
add0 59
law 24808
subst 24807 24801 59 24809 24805
subst 24800 24801 24795 24806 24810
= 24798 70
refl 24794
law 24813
subst 24812 19304 1 19308 24814
subst 24799 59 24795 24811 24815
mp 24796 24797 24816
* 112 23666
= 24818 1
* 17 9
* 112 23664
= 24821 1
+ 68 17
* 112 18
+ 24824 112
= 24825 1
+ 71 17
+ 709 148
+ 24828 112
= 24829 1
+ 70 17
+ 69 24831
+ 148 112
+ 709 24833
+ 709 1
= 24834 24835
mulS 17 1
law 24837
subst 23365 220 24831 24838 23367
refl 24832
law 24840
subst 24836 24831 220 24839 24841
+ 24828 1
+ 709 24759
= 24843 24844
+ 12358 5
+ 24846 1
+ 12358 8
= 24847 24848
all 24849
spec 23 69 5638
spec 24850 70 24851
spec 24845 17 24852
subst 24830 24832 24790 24842 24853
= 24825 13305
refl 24823
law 24856
subst 24855 68 71 5638 24857
subst 24826 24827 24790 24854 24858
mulS 17 8
law 24860
subst 24822 24823 24790 24859 24861
= 24818 653
refl 24789
law 24864
subst 24863 23650 9 23669 24865
subst 24819 24820 24790 24862 24866
intro 24867
gen 24868
mp 24793 24817 24869
gen 24870
gen 24871
mp 75 24788 24872
intro 24873
= 221 22206
imp 65 24875
all 24876
= 24675 48
ind 65
= 24681 1
* 0 5
= 1 24881
spec 49 1 5638
refl 48
law 24884
subst 24882 48 0 24883 24885
subst 24880 0 48 24886 24686
mp 24878 24879 24887
= 23445 1
= 24713 1
+ 64 5
* 6 17
= 1 24892
spec 62 1 5638
spec 61 5 24894
refl 22206
law 24896
subst 24893 22206 24891 24895 24897
= 24713 42
refl 24711
law 24900
subst 24899 59 64 5638 24901
subst 24890 24891 22206 24898 24902
subst 24889 24711 22206 24903 24718
intro 24904
gen 24905
mp 24877 24888 24906
gen 24907
mp 67 24874 24908
intro 24909
* 6 193
+ 221 193
= 24911 24912
imp 61 24913
all 24914
+ 24675 0
= 22346 24916
ind 61
= 22350 1
+ 24681 0
= 1 24920
add0 24675
law 24922
refl 24916
law 24924
subst 24921 24916 24675 24923 24925
subst 20807 24675 24916 24926 24689
subst 24919 0 24916 24927 22354
mp 24917 24918 24928
* 168 6
= 24930 1
+ 19528 168
= 24932 1
+ 60 6
+ 69 5
+ 24935 168
= 24936 1
+ 60 5
s 24938
+ 24935 17
s 24940
= 24941 1
+ 24711 1
s 24943
+ 24713 5
s 24945
= 24946 1
+ 24711 193
+ 24713 6
= 24949 23894
refl 24948
law 24951
subst 24950 24711 221 24721 24952
= 1 24949
addS 24711 1
law 24955
subst 24954 24948 24944 24956 24952
subst 24947 24948 24912 24953 24957
= 24941 193
+ 24935 1
+ 24726 5
= 24960 24961
+ 799 1
+ 24835 5
= 24963 24964
all 24965
spec 29 59 5638
spec 24966 1 24967
spec 24962 5 24968
refl 24939
law 24970
subst 24959 24938 24943 24969 24971
subst 24942 24944 24912 24958 24972
addS 60 5
law 24974
subst 24937 24939 24912 24973 24975
= 24932 23898
subst 24977 58 60 5638 22474
subst 24933 24934 24912 24976 24978
mulS 6 1
law 24980
subst 24931 22472 24912 24979 24981
intro 24982
gen 24983
mp 24915 24929 24984
gen 24985
mp 63 24910 24986
intro 24987
* 51 193
= 24989 193
imp 56 24990
all 24991
* 51 0
= 24993 0
ind 56
mul0 51
law 24996
mp 24994 24995 24997
* 51 6
= 24999 1
+ 55 51
+ 358 51
= 25002 1
+ 55 0
s 25004
+ 358 0
s 25006
= 25007 1
s 55
= 359 193
refl 25009
law 25011
subst 25010 55 1 5638 25012
= 25007 193
add0 55
law 25015
refl 25005
law 25017
subst 25014 25004 55 25016 25018
subst 25008 25009 193 25013 25019
addS 55 0
law 25021
subst 25003 25005 193 25020 25022
mulS 51 1
law 25024
subst 25000 25001 193 25023 25025
intro 25026
gen 25027
mp 24992 24998 25028
mp 57 24988 25029
intro 25030
= 16737 1
+ 24675 1
+ 24681 5
= 25034 1
= 25034 13
refl 25033
law 25037
subst 25036 24675 0 24686 25038
subst 25035 2 1 24656 25039
mulS 1 0
law 25041
subst 25032 25033 1 25040 25042
gen 25043
mp 54 25031 25044
intro 25045
* 0 193
= 25047 0
imp 49 25048
all 25049
* 0 0
= 25051 0
ind 49
mul0 0
law 25054
mp 25052 25053 25055
* 0 6
= 25057 1
+ 48 0
+ 24881 0
= 25060 1
add0 48
law 25062
subst 25061 48 0 5638 25063
mulS 0 1
law 25065
subst 25058 25059 0 25064 25066
intro 25067
gen 25068
mp 25050 25056 25069
mp 50 25046 25070
intro 25071
= 113 25
imp 25073 9440
= 128 8
imp 25075 23378
all 25076
spec 40 17 5638
spec 25077 5 25078
spec 25074 1 25079
= 135 1
= 23951 1
spec 14 5 19300
subst 25082 13 8 25083 5638
subst 25081 42 8 25084 23987
mp 36 25080 25085
intro 25086
gen 25087
gen 25088
gen 25089
mp 47 25072 25090
intro 25091
+ 17 193
= 25093 23650
imp 25094 37
imp 38 25095
all 25096
= 19274 19304
imp 25098 104
ind 38
subst 24636 19304 1 19308 5638
subst 9236 19274 1 25101 23910
intro 25102
mp 25099 25100 25103
= 23946 9
inj 25 8
law 25106
+ 112 6
= 25108 1
subst 25109 23650 9 23669 5638
= 1 25108
addS 17 1
law 25112
refl 25093
law 25114
subst 25111 25093 23946 25113 25115
subst 23949 25093 9 25110 25116
mp 25105 25107 25117
mp 36 5638 25118
intro 25119
intro 25120
gen 25121
mp 25097 25104 25122
gen 25123
gen 25124
mp 41 25092 25125
intro 25126
+ 112 18
= 25128 1
+ 1471 5
= 25130 1
+ 16695 1
+ 17 112
+ 25133 1
= 25134 17407
spec 16643 17 16644
spec 25135 1 25136
= 25130 13
spec 13306 5 13307
refl 19
law 25140
subst 25138 18 16695 25139 25141
subst 25131 25132 31 25137 25142
= 1 25130
+ 1471 1
= 25145 17406
spec 13358 5 13359
spec 25146 1 25147
subst 25144 19 20 25148 25141
subst 25129 19 31 25143 25149
gen 25150
gen 25151
gen 25152
mp 35 25127 25153
intro 25154
+ 17 13
+ 135 17
= 1 25157
spec 13358 1 13359
spec 16642 5 25159
refl 26
law 25161
subst 25158 26 25156 25160 25162
= 25128 113
refl 20
law 25165
subst 25164 8 13 16941 25166
subst 25129 25156 26 25163 25167
subst 25131 20 26 25168 25148
gen 25169
gen 25170
gen 25171
mp 30 25155 25172
intro 25173
+ 18 193
+ 17 23650
= 25175 25176
imp 21 25177
all 25178
+ 8 0
+ 5 19304
= 25180 25181
ind 21
+ 18 0
= 25184 1
= 18 25
= 1 19274
refl 19304
law 25188
subst 25187 19304 1 19308 25189
refl 8
law 25191
subst 25186 1 19304 25190 25192
add0 8
law 25194
subst 25185 8 25181 25193 25195
mp 25182 25183 25196
+ 1471 6
= 25198 1
s 19
s 25130
= 25201 1
s 20
s 25128
= 25204 1
+ 17 9
+ 112 23664
= 25207 113
refl 25206
law 25209
subst 25208 9 23650 23672 25210
= 1 25207
addS 17 8
law 25213
subst 25212 25206 25203 25214 25210
subst 25205 25206 25176 25211 25215
= 25201 193
refl 25200
law 25218
subst 25217 19 20 5638 25219
subst 25202 25203 25176 25216 25220
addS 18 1
law 25222
subst 25199 25200 25176 25221 25223
intro 25224
gen 25225
mp 25179 25197 25226
gen 25227
gen 25228
mp 24 25174 25229
intro 25230
= 23650 19246
imp 14 25232
all 25233
= 19304 2
ind 14
+ 0 5
= 1 25237
refl 2
law 25239
subst 25238 2 1 24656 25240
subst 24634 1 2 25241 19308
mp 25235 25236 25242
s 13
= 1 19249
spec 11 1 5638
spec 10 5 25246
subst 25245 19246 25244 25247 19320
= 23664 193
refl 9
law 25250
subst 25249 8 13 5638 25251
subst 23665 25244 19246 25248 25252
subst 23906 9 19246 25253 23669
intro 25254
gen 25255
mp 25234 25243 25256
gen 25257
mp 16 25231 25258
intro 25259
+ 6 193
s 23650
= 25261 25262
imp 10 25263
all 25264
+ 193 0
= 25266 19305
ind 10
+ 6 0
= 25269 1
subst 23850 1 19304 25190 23869
add0 193
law 25272
subst 25270 193 19305 25271 25273
mp 25267 25268 25274
+ 168 6
= 25276 1
s 7
s 19252
= 25279 1
s 9
s 23664
= 25282 193
refl 25281
law 25284
subst 25283 9 23650 23672 25285
= 25279 193
refl 25278
law 25288
subst 25287 7 9 5638 25289
subst 25280 25281 25262 25286 25290
addS 6 1
law 25292
subst 25277 25278 25262 25291 25293
intro 25294
gen 25295
mp 25265 25275 25296
gen 25297
mp 12 25260 25298
intro 25299
+ 0 193
= 25301 193
imp 3 25302
all 25303
+ 0 0
= 25305 0
ind 3
add0 0
law 25308
mp 25306 25307 25309
+ 0 6
= 25311 1
s 2
s 25237
= 25314 193
refl 25313
law 25316
subst 25315 2 1 5638 25317
addS 0 1
law 25319
subst 25312 25313 193 25318 25320
intro 25321
gen 25322
mp 25304 25310 25323
mp 4 25300 25324"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 6 result10 bodyOk)))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, ((((n5 = (((n10 + n11) * (n10 + n11)) + n10)) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * n0)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n14) → False)) → False) → (((Nat.succ 0) + n15) = n14)) → ((((∀ n16 : Nat, (((n14 + n16) = (Nat.succ 0)) → False)) → False) → (n15 = 0)) → False)) → False) → ((n13 = (((n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0))) * (n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0)))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n5)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 = (((n13 + n14) * (n13 + n14)) + n13)) → ((((n12 = (((n15 + n16) * (n15 + n16)) + n15)) → ((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n1)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = (Nat.succ n10)) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10))))) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n1) → False)) → False) → (((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n17) → False)) → False) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((Nat.succ n10) * n19) = n17) → (((((((∀ n32 : Nat, ((((Nat.succ (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20)) + n32) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n32 : Nat, ((n13 = ((n32 * (Nat.succ ((Nat.succ n17) * n14))) + (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20))) → False)) → False) → False)) → False) → (((((((∀ n32 : Nat, ((((Nat.succ (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) + n32) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n32 : Nat, ((n13 = ((n32 * (Nat.succ ((Nat.succ n19) * n14))) + (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))) → False)) → False) → False)) → False) → ((n18 = ((((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26))) * ((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26)))) + (n20 * n27))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = (Nat.succ n10)) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10))))) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n1) → False)) → False) → (((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n17) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((n18 = (((n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n6)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n6 = (((n10 + n11) * (n10 + n11)) + n10)) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((n13 = (((n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15)) * (n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ n1)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((n11 + n12) * (n11 + n12)) + n11)) + n13) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ 0) * n4))) + (((n11 + n12) * (n11 + n12)) + n11))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (((n8 + (((n9 + n10) * (n9 + n10)) + n9)) * (n8 + (((n9 + n10) * (n9 + n10)) + n9))) + n8)) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + (((n8 + (((n9 + n10) * (n9 + n10)) + n9)) * (n8 + (((n9 + n10) * (n9 + n10)) + n9))) + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n7) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ (n8 + (Nat.succ 0))) + n12) = (Nat.succ ((Nat.succ n7) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + (n8 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n8) → False)) → False) → ((n9 = (Nat.succ 0)) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0)))) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n8) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n1)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n9 + (n0 * n10)) = ((Nat.succ 0) + (n0 * n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n3) → False)) → False) → ((((∀ n8 : Nat, (((n0 * n8) = n3) → False)) → False) → False) → ((n4 = (n3 * n5)) → ((((∀ n8 : Nat, (((n2 * n8) = n4) → False)) → False) → ((∀ n8 : Nat, ((((n2 * n3) * n8) = n4) → False)) → False)) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ (n6 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + (n6 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ (n7 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + (n7 + (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n7) → False)) → False) → (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n0 + n11) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n6 = 0) → (n8 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n6) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → (((n6 = 0) → False) → (((∀ n11 : Nat, (((n0 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n0 + n11) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → (((((n7 = 0) → (n9 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n9) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n7) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → (((n7 = 0) → False) → (((∀ n11 : Nat, (((n0 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n8 = n9))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, ((((n5 = (((n10 + n11) * (n10 + n11)) + n10)) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * n0)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n14) → False)) → False) → (((Nat.succ 0) + n15) = n14)) → ((((∀ n16 : Nat, (((n14 + n16) = (Nat.succ 0)) → False)) → False) → (n15 = 0)) → False)) → False) → ((n13 = (((n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0))) * (n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0)))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n5)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) → False)) → False) → (((∀ n13 : Nat, ((n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 = (((n13 + n14) * (n13 + n14)) + n13)) → ((((n12 = (((n15 + n16) * (n15 + n16)) + n15)) → ((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n1)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = (Nat.succ n10)) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10))))) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n1) → False)) → False) → (((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n17) → False)) → False) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, ((((((Nat.succ n10) * n19) = n17) → (((((((∀ n32 : Nat, ((((Nat.succ (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20)) + n32) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n32 : Nat, ((n13 = ((n32 * (Nat.succ ((Nat.succ n17) * n14))) + (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20))) → False)) → False) → False)) → False) → (((((((∀ n32 : Nat, ((((Nat.succ (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) + n32) = (Nat.succ ((Nat.succ n19) * n14))) → False)) → False) → (((∀ n32 : Nat, ((n13 = ((n32 * (Nat.succ ((Nat.succ n19) * n14))) + (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))) → False)) → False) → False)) → False) → ((n18 = ((((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26))) * ((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26)))) + (n20 * n27))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((n19 * n20) = (Nat.succ n10)) → False)) → False) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10))))) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n1) → False)) → False) → (((∀ n19 : Nat, ((((Nat.succ n10) * n19) = n17) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n19 : Nat, ((n13 = ((n19 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, ((n18 = (((n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n10 : Nat, ((n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n6)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, ((((n6 = (((n10 + n11) * (n10 + n11)) + n10)) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, ((n13 = (((n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15)) * (n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n7) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n7) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n7)))) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n8) → False)) → False) → (((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n10 + (n7 * n11)) = ((Nat.succ 0) + (n7 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n10) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n8) → False)) → False) → (((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((n11 + (n7 * n12)) = ((Nat.succ 0) + (n7 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n9) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9)))) → False)) → False) → ((((∀ n10 : Nat, (((n7 * n10) = n9) → False)) → False) → False) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ n2)) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n9) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n10) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ (n9 * n10)) + n15) = (Nat.succ n1)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 + n16) = 0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n15) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((n16 * n17) = n15) → False)) → False) → (((n16 = (Nat.succ 0)) → False) → (n16 = n15)))) → False)) → False) → (((∀ n16 : Nat, (((n15 * n16) = n1) → False)) → False) → ((∀ n16 : Nat, (((n15 * n16) = n10) → False)) → False))))) → ((((∀ n15 : Nat, (((n8 * n15) = (n9 * n10)) → False)) → False) → ((∀ n15 : Nat, ((((n8 * n9) * n15) = (n9 * n10)) → False)) → False)) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((n16 + n17) * (n16 + n17)) + n16)) + n18) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n18 : Nat, ((n3 = ((n18 * (Nat.succ ((Nat.succ 0) * n4))) + (((n16 + n17) * (n16 + n17)) + n16))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (((n11 + (((n12 + n15) * (n12 + n15)) + n12)) * (n11 + (((n12 + n15) * (n12 + n15)) + n12))) + n11)) + n18) = (Nat.succ ((Nat.succ n10) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + (((n11 + (((n12 + n15) * (n12 + n15)) + n12)) * (n11 + (((n12 + n15) * (n12 + n15)) + n12))) + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((n16 + n17) * (n16 + n17)) + n16)) + n18) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n18 : Nat, ((n3 = ((n18 * (Nat.succ ((Nat.succ 0) * n4))) + (((n16 + n17) * (n16 + n17)) + n16))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (((n13 + (((n14 + n15) * (n14 + n15)) + n14)) * (n13 + (((n14 + n15) * (n14 + n15)) + n14))) + n13)) + n18) = (Nat.succ ((Nat.succ (n9 * n10)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (n9 * n10)) * n17))) + (((n13 + (((n14 + n15) * (n14 + n15)) + n14)) * (n13 + (((n14 + n15) * (n14 + n15)) + n14))) + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((((∀ n18 : Nat, (((n7 + n18) = (Nat.succ 0)) → False)) → False) → (n15 = 0)) → (((((n13 = 0) → (n15 = 0)) → (((((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n7)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n18 * n17) = n13) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n7) → False)) → False) → (((n13 = 0) → False) → (((∀ n18 : Nat, (((n7 * n18) = n17) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, ((((((∀ n18 : Nat, (((n7 + n18) = (Nat.succ 0)) → False)) → False) → (n16 = 0)) → (((((n11 = 0) → (n16 = 0)) → (((((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n16) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n7)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n16) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n16) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n18 * n17) = n11) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n7) → False)) → False) → (((n11 = 0) → False) → (((∀ n18 : Nat, (((n7 * n18) = n17) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n15 = n16))))) → ((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((((∀ n18 : Nat, (((n7 + n18) = (Nat.succ 0)) → False)) → False) → (n15 = 0)) → (((((n14 = 0) → (n15 = 0)) → (((((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n7)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n18 * n17) = n14) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n7) → False)) → False) → (((n14 = 0) → False) → (((∀ n18 : Nat, (((n7 * n18) = n17) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, ((((((∀ n18 : Nat, (((n7 + n18) = (Nat.succ 0)) → False)) → False) → (n16 = 0)) → (((((n12 = 0) → (n16 = 0)) → (((((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n16) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n7)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n7))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n16) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n16) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n18 * n17) = n12) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = n7) → False)) → False) → (((n12 = 0) → False) → (((∀ n18 : Nat, (((n7 * n18) = n17) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n15 = n16))))) → False)) → False)))))))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (∃ n11 : Nat, ((n5 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * n0)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n0))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n14)))))))) ∧ ((((∃ n16 : Nat, (((Nat.succ 0) + n16) = n14)) → (((Nat.succ 0) + n15) = n14)) ∧ ((∃ n16 : Nat, ((n14 + n16) = (Nat.succ 0))) → (n15 = 0))) ∧ (n13 = (((n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0))) * (n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0)))) + n15))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n5)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((n11 = (((n13 + n14) * (n13 + n14)) + n13)) ∧ ((n12 = (((n15 + n16) * (n15 + n16)) + n15)) ∧ (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n1))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = (Nat.succ n10))) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10)))))) ∧ ((∃ n19 : Nat, (((Nat.succ n10) * n19) = n1)) ∧ (∃ n19 : Nat, (((Nat.succ n10) * n19) = n17)))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, ((((Nat.succ n10) * n19) = n17) ∧ (((∃ n32 : Nat, (((Nat.succ (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20)) + n32) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n32 : Nat, (n13 = ((n32 * (Nat.succ ((Nat.succ n17) * n14))) + (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20))))) ∧ (((∃ n32 : Nat, (((Nat.succ (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) + n32) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n32 : Nat, (n13 = ((n32 * (Nat.succ ((Nat.succ n19) * n14))) + (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))))) ∧ (n18 = ((((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26))) * ((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26)))) + (n20 * n27)))))))))))))))))))) ∧ (((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = (Nat.succ n10))) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10)))))) ∧ ((∃ n19 : Nat, (((Nat.succ n10) * n19) = n1)) ∧ (∃ n19 : Nat, (((Nat.succ n10) * n19) = n17)))) → False) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) ∧ (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (n18 = (((n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20))) + n19))))))))))))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n6)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n6 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (n13 = (((n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15)) * (n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15))) + n14))))))))))))))))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ n1))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((n11 + n12) * (n11 + n12)) + n11)) + n13) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ 0) * n4))) + (((n11 + n12) * (n11 + n12)) + n11))))) ∧ ((∃ n13 : Nat, (((Nat.succ (((n8 + (((n9 + n10) * (n9 + n10)) + n9)) * (n8 + (((n9 + n10) * (n9 + n10)) + n9))) + n8)) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + (((n8 + (((n9 + n10) * (n9 + n10)) + n9)) * (n8 + (((n9 + n10) * (n9 + n10)) + n9))) + n8))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n7)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n8 + (Nat.succ 0))) + n12) = (Nat.succ ((Nat.succ n7) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + (n8 + (Nat.succ 0)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n8)) ∧ (n9 = (Nat.succ 0))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n0))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n8)))))))) ∧ (∃ n9 : Nat, (∃ n10 : Nat, ((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))))))) → ((∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n8)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n1)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n1))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)))))))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n9 + (n0 * n10)) = ((Nat.succ 0) + (n0 * n11))))))) → False)))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n3)) → (((∃ n8 : Nat, ((n0 * n8) = n3)) → False) → ((n4 = (n3 * n5)) → (((∃ n8 : Nat, ((n2 * n8) = n4)) → (∃ n8 : Nat, (((n2 * n3) * n8) = n4))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n6 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + (n6 + (Nat.succ 0)))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n7 + (Nat.succ 0))) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + (n7 + (Nat.succ 0)))))))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n7)) → (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((∃ n11 : Nat, ((n0 + n11) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n6 = 0) → (n8 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ ((n11 * n10) = n6))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) → (((n6 = 0) → False) → ((∃ n11 : Nat, ((n0 * n11) = n10)) → False))))))) → ((∃ n10 : Nat, (((∃ n11 : Nat, ((n0 + n11) = (Nat.succ 0))) → (n9 = 0)) ∧ (((n7 = 0) → (n9 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n9)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n9) * n13))) + n11)))))))) ∧ ((n11 * n10) = n7))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) → (((n7 = 0) → False) → ((∃ n11 : Nat, ((n0 * n11) = n10)) → False))))))) → (n8 = n9))))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (∃ n11 : Nat, ((n5 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * n0)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * n0))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n14)))))))) ∧ ((((∃ n16 : Nat, (((Nat.succ 0) + n16) = n14)) → (((Nat.succ 0) + n15) = n14)) ∧ ((∃ n16 : Nat, ((n14 + n16) = (Nat.succ 0))) → (n15 = 0))) ∧ (n13 = (((n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0))) * (n15 + ((((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12)) * ((Nat.succ 0) + (((n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0)) * (n12 + (((0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))) * (0 + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + 0))) + n12))) + (Nat.succ 0)))) + n15))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ 0) * n4))) + n5)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ n10) * n4))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n4)))) ∧ (∃ n13 : Nat, (n3 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n4))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, ((n11 = (((n13 + n14) * (n13 + n14)) + n13)) ∧ ((n12 = (((n15 + n16) * (n15 + n16)) + n15)) ∧ (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n1))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → (((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = (Nat.succ n10))) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10)))))) ∧ ((∃ n19 : Nat, (((Nat.succ n10) * n19) = n1)) ∧ (∃ n19 : Nat, (((Nat.succ n10) * n19) = n17)))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, ((((Nat.succ n10) * n19) = n17) ∧ (((∃ n32 : Nat, (((Nat.succ (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20)) + n32) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n32 : Nat, (n13 = ((n32 * (Nat.succ ((Nat.succ n17) * n14))) + (((n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22)) * (n21 + (((n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23)) * (n22 + (((n23 + (((n24 + n25) * (n24 + n25)) + n24)) * (n23 + (((n24 + n25) * (n24 + n25)) + n24))) + n23))) + n22))) + n21))) + n20))))) ∧ (((∃ n32 : Nat, (((Nat.succ (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26)) + n32) = (Nat.succ ((Nat.succ n19) * n14)))) ∧ (∃ n32 : Nat, (n13 = ((n32 * (Nat.succ ((Nat.succ n19) * n14))) + (((n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27)) * (n26 + (((n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28)) * (n27 + (((n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29)) * (n28 + (((n29 + (((n30 + n31) * (n30 + n31)) + n30)) * (n29 + (((n30 + n31) * (n30 + n31)) + n30))) + n29))) + n28))) + n27))) + n26))))) ∧ (n18 = ((((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26))) * ((n20 * n27) + ((((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29))) * ((n21 * n26) + ((((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28))) * ((n22 + n29) + ((((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31))) * ((n23 + n28) + ((((n24 + n31) + (n25 + n30)) * ((n24 + n31) + (n25 + n30))) + (n24 + n31)))) + (n23 + n28)))) + (n22 + n29)))) + (n21 * n26)))) + (n20 * n27)))))))))))))))))))) ∧ (((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ n10))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, ((n19 * n20) = (Nat.succ n10))) → (((n19 = (Nat.succ 0)) → False) → (n19 = (Nat.succ n10)))))) ∧ ((∃ n19 : Nat, (((Nat.succ n10) * n19) = n1)) ∧ (∃ n19 : Nat, (((Nat.succ n10) * n19) = n17)))) → False) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n19 : Nat, (n13 = ((n19 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) ∧ (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (n18 = (((n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20)) * (n19 + (((n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21)) * (n20 + (((n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22)) * (n21 + (((n22 + (((n23 + n24) * (n23 + n24)) + n23)) * (n22 + (((n23 + n24) * (n23 + n24)) + n23))) + n22))) + n21))) + n20))) + n19))))))))))))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n10 : Nat, (n3 = ((n10 * (Nat.succ ((Nat.succ n2) * n4))) + n6)))) ∧ (∃ n10 : Nat, (∃ n11 : Nat, ((n6 = (((n10 + n11) * (n10 + n11)) + n10)) ∧ (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (n13 = (((n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15)) * (n14 + (((n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16)) * (n15 + (((n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17)) * (n16 + (((n17 + (((n18 + n19) * (n18 + n19)) + n18)) * (n17 + (((n18 + n19) * (n18 + n19)) + n18))) + n17))) + n16))) + n15))) + n14))))))))))))))))))) → ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n7)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n7)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n7))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n8)) → ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n0)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n0))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)))))))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, ((n10 + (n7 * n11)) = ((Nat.succ 0) + (n7 * n12))))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n10)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n8)) → ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n0)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n0))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n10) * n13))) + n11)))))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, ((n11 + (n7 * n12)) = ((Nat.succ 0) + (n7 * n13))))))) → False)))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n9)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n9)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n9))))) → (((∃ n10 : Nat, ((n7 * n10) = n9)) → False) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ n2))) → ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n9)) → ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n10)) → ((∃ n15 : Nat, (((Nat.succ (n9 * n10)) + n15) = (Nat.succ n1))) → ((∀ n15 : Nat, ((∃ n16 : Nat, ((n15 + n16) = 0)) → (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n15)) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, ((n16 * n17) = n15)) → (((n16 = (Nat.succ 0)) → False) → (n16 = n15))))) → ((∃ n16 : Nat, ((n15 * n16) = n1)) → (∃ n16 : Nat, ((n15 * n16) = n10)))))) → (((∃ n15 : Nat, ((n8 * n15) = (n9 * n10))) → (∃ n15 : Nat, (((n8 * n9) * n15) = (n9 * n10)))) → ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((n16 + n17) * (n16 + n17)) + n16)) + n18) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n18 : Nat, (n3 = ((n18 * (Nat.succ ((Nat.succ 0) * n4))) + (((n16 + n17) * (n16 + n17)) + n16))))) ∧ ((∃ n18 : Nat, (((Nat.succ (((n11 + (((n12 + n15) * (n12 + n15)) + n12)) * (n11 + (((n12 + n15) * (n12 + n15)) + n12))) + n11)) + n18) = (Nat.succ ((Nat.succ n10) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n10) * n17))) + (((n11 + (((n12 + n15) * (n12 + n15)) + n12)) * (n11 + (((n12 + n15) * (n12 + n15)) + n12))) + n11))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((n16 + n17) * (n16 + n17)) + n16)) + n18) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n18 : Nat, (n3 = ((n18 * (Nat.succ ((Nat.succ 0) * n4))) + (((n16 + n17) * (n16 + n17)) + n16))))) ∧ ((∃ n18 : Nat, (((Nat.succ (((n13 + (((n14 + n15) * (n14 + n15)) + n14)) * (n13 + (((n14 + n15) * (n14 + n15)) + n14))) + n13)) + n18) = (Nat.succ ((Nat.succ (n9 * n10)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (n9 * n10)) * n17))) + (((n13 + (((n14 + n15) * (n14 + n15)) + n14)) * (n13 + (((n14 + n15) * (n14 + n15)) + n14))) + n13))))))))) → ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((∃ n18 : Nat, ((n7 + n18) = (Nat.succ 0))) → (n15 = 0)) ∧ (((n13 = 0) → (n15 = 0)) ∧ ((∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n7)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n7))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ ((n18 * n17) = n13))) ∧ ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n7)) → (((n13 = 0) → False) → ((∃ n18 : Nat, ((n7 * n18) = n17)) → False))))))) → ((∃ n17 : Nat, (((∃ n18 : Nat, ((n7 + n18) = (Nat.succ 0))) → (n16 = 0)) ∧ (((n11 = 0) → (n16 = 0)) ∧ ((∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n16)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n7)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n7))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n16) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n16) * n20))) + n18)))))))) ∧ ((n18 * n17) = n11))) ∧ ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n7)) → (((n11 = 0) → False) → ((∃ n18 : Nat, ((n7 * n18) = n17)) → False))))))) → (n15 = n16))))) ∧ (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((∃ n18 : Nat, ((n7 + n18) = (Nat.succ 0))) → (n15 = 0)) ∧ (((n14 = 0) → (n15 = 0)) ∧ ((∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n7)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n7))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ ((n18 * n17) = n14))) ∧ ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n7)) → (((n14 = 0) → False) → ((∃ n18 : Nat, ((n7 * n18) = n17)) → False))))))) → ((∃ n17 : Nat, (((∃ n18 : Nat, ((n7 + n18) = (Nat.succ 0))) → (n16 = 0)) ∧ (((n12 = 0) → (n16 = 0)) ∧ ((∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n16)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n7)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n7))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n16) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n16) * n20))) + n18)))))))) ∧ ((n18 * n17) = n12))) ∧ ((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = n7)) → (((n12 = 0) → False) → ((∃ n18 : Nat, ((n7 * n18) = n17)) → False))))))) → (n15 = n16))))))))))))))))))))))))))))))))))))))) :=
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
