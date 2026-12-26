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
s 0
v n0
+ 1 2
v n3
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
z
= 1 11
v n1
s 13
= 2 14
imp 12 15
s 11
+ 17 2
= 18 5
imp 19 7
all 20
imp 21 7
+ 14 2
= 23 5
imp 24 7
all 25
imp 26 7
* 5 2
+ 28 13
= 29 1
imp 30 7
all 31
imp 32 7
imp 33 7
imp 27 34
imp 35 7
imp 22 36
imp 37 7
imp 16 38
imp 39 7
imp 10 40
+ 5 2
= 42 0
imp 43 7
all 44
imp 45 7
= 2 13
imp 46 47
imp 48 7
imp 41 49
imp 50 7
imp 51 48
all 52
all 53
all 54
= 3 4
imp 56 7
all 57
imp 58 7
imp 59 15
imp 51 60
all 61
all 62
all 63
= 3 1
imp 65 7
all 66
imp 67 7
= 14 11
imp 69 15
= 18 1
imp 71 7
all 72
imp 73 7
= 23 1
imp 75 7
all 76
imp 77 7
* 1 2
+ 79 13
= 80 1
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 74 87
imp 88 7
imp 70 89
imp 90 7
imp 68 91
= 3 0
imp 93 7
all 94
imp 95 7
imp 96 47
imp 97 7
imp 92 98
imp 99 7
= 2 11
imp 100 101
all 102
all 103
s 5
+ 105 2
v n4
= 106 107
imp 108 7
all 109
imp 110 7
= 4 11
= 13 17
imp 112 113
= 18 107
imp 115 7
all 116
imp 117 7
= 3 107
imp 119 7
all 120
imp 121 7
* 107 2
+ 123 0
= 124 17
imp 125 7
all 126
imp 127 7
imp 128 7
imp 122 129
imp 130 7
imp 118 131
imp 132 7
imp 114 133
imp 134 7
+ 0 13
= 2 136
imp 112 137
= 23 107
imp 139 7
all 140
imp 141 7
+ 123 13
+ 4 0
= 143 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 142 149
imp 150 7
imp 118 151
imp 152 7
imp 138 153
imp 154 7
= 2 1
imp 155 156
imp 135 157
imp 111 158
all 159
all 160
all 161
all 162
= 13 11
imp 164 101
= 18 0
imp 166 7
all 167
imp 168 7
= 23 0
imp 170 7
all 171
imp 172 7
* 0 2
+ 174 13
= 175 11
imp 176 7
all 177
imp 178 7
imp 179 7
imp 173 180
imp 181 7
imp 169 182
imp 183 7
imp 165 184
imp 185 7
imp 186 101
all 187
all 188
s 107
= 3 190
imp 191 7
all 192
imp 193 7
= 5 11
imp 195 15
= 18 190
imp 197 7
all 198
imp 199 7
= 23 190
imp 201 7
all 202
imp 203 7
* 190 2
+ 205 13
= 206 1
imp 207 7
all 208
imp 209 7
imp 210 7
imp 204 211
imp 212 7
imp 200 213
imp 214 7
imp 196 215
imp 216 7
imp 194 217
+ 190 2
= 219 0
imp 220 7
all 221
imp 222 7
imp 223 47
imp 224 7
imp 218 225
imp 226 7
= 42 107
imp 228 7
all 229
imp 230 7
= 13 0
imp 231 232
+ 107 2
= 234 4
imp 235 7
all 236
imp 237 7
= 13 1
imp 238 239
imp 240 7
imp 233 241
imp 242 7
imp 243 156
imp 227 244
all 245
all 246
all 247
all 248
imp 249 7
imp 189 250
imp 251 7
imp 252 7
imp 163 253
imp 254 7
imp 255 7
imp 104 256
imp 257 7
imp 258 7
imp 64 259
imp 260 7
imp 261 7
imp 55 262
imp 263 7"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 154 5
imp 168 83
all 169
imp 170 83
imp 98 83
imp 171 172
all 173
all 174
= 1 0
imp 176 83
s 1
= 5 178
imp 179 83
all 180
imp 181 83
imp 177 182
all 183
imp 102 83
= 8 17
imp 186 83
all 187
imp 188 83
imp 185 189
all 190
all 191
imp 172 171
imp 102 193
all 194
all 195
imp 189 98
imp 102 197
all 198
all 199
+ 51 1
= 201 5
imp 202 83
all 203
imp 204 83
imp 205 182
all 206
= 7 17
imp 208 83
all 209
imp 210 83
imp 185 211
all 212
all 213
s 121
+ 215 1
v n5
s 217
= 216 218
imp 219 83
all 220
imp 221 83
* 215 5
+ 223 106
= 224 217
* 215 1
+ 226 17
= 227 217
imp 228 189
imp 225 229
imp 222 230
all 231
all 232
all 233
all 234
all 235
all 236
s 106
+ 238 1
= 239 217
imp 240 83
all 241
imp 242 83
* 121 106
+ 244 17
= 245 217
imp 246 83
imp 243 247
imp 248 83
= 7 217
imp 250 83
all 251
imp 252 83
* 121 5
+ 254 1
= 255 217
imp 256 83
imp 253 257
imp 258 83
= 106 5
= 17 1
imp 261 83
imp 260 262
imp 263 83
imp 259 264
imp 249 265
all 266
all 267
all 268
all 269
all 270
all 271
= 17 0
= 5 106
imp 273 274
= 201 106
imp 276 83
all 277
imp 278 83
= 154 106
imp 280 83
all 281
imp 282 83
* 106 1
+ 284 17
= 285 121
imp 286 83
all 287
imp 288 83
imp 289 83
imp 283 290
imp 291 83
imp 279 292
imp 293 83
imp 275 294
imp 295 83
= 1 106
imp 273 297
= 7 106
imp 299 83
all 300
imp 301 83
+ 284 5
= 303 121
imp 304 83
all 305
imp 306 83
imp 307 83
imp 302 308
imp 309 83
imp 279 310
imp 311 83
imp 298 312
imp 313 83
imp 314 98
imp 296 315
all 316
all 317
all 318
all 319
= 5 0
imp 321 176
= 201 17
imp 323 83
all 324
imp 325 83
+ 70 5
= 327 0
imp 328 83
all 329
imp 330 83
imp 331 83
imp 211 332
imp 333 83
imp 326 334
imp 335 83
imp 322 336
imp 337 83
imp 338 176
all 339
all 340
imp 171 83
imp 342 189
all 343
all 344
= 154 238
imp 346 83
all 347
imp 348 83
= 153 0
= 1 6
imp 350 351
= 201 238
imp 353 83
all 354
imp 355 83
= 7 238
imp 357 83
all 358
imp 359 83
* 238 1
+ 361 5
= 362 153
imp 363 83
all 364
imp 365 83
imp 366 83
imp 360 367
imp 368 83
imp 356 369
imp 370 83
imp 352 371
imp 372 83
imp 349 373
= 239 17
imp 375 83
all 376
imp 377 83
= 1 5
imp 378 379
imp 380 83
imp 374 381
imp 382 83
imp 383 380
all 384
all 385
all 386
imp 283 351
imp 383 388
all 389
all 390
all 391
= 154 153
imp 393 83
all 394
imp 395 83
= 6 0
imp 397 351
= 201 153
imp 399 83
all 400
imp 401 83
= 7 153
imp 403 83
all 404
imp 405 83
* 153 1
+ 407 5
= 408 153
imp 409 83
all 410
imp 411 83
imp 412 83
imp 406 413
imp 414 83
imp 402 415
imp 416 83
imp 398 417
imp 418 83
imp 396 419
= 154 17
imp 421 83
all 422
imp 423 83
imp 424 379
imp 425 83
imp 420 426
imp 427 83
imp 428 176
all 429
all 430
s 238
+ 432 1
= 433 121
imp 434 83
all 435
imp 436 83
= 106 0
= 5 51
imp 438 439
= 201 121
imp 441 83
all 442
imp 443 83
= 154 121
imp 445 83
all 446
imp 447 83
* 121 1
+ 449 17
= 450 51
imp 451 83
all 452
imp 453 83
imp 454 83
imp 448 455
imp 456 83
imp 444 457
imp 458 83
imp 440 459
imp 460 83
= 1 18
imp 438 462
= 7 121
imp 464 83
all 465
imp 466 83
+ 449 5
+ 106 17
= 468 469
imp 470 83
all 471
imp 472 83
imp 473 83
imp 467 474
imp 475 83
imp 444 476
imp 477 83
imp 463 478
imp 479 83
= 1 153
imp 480 481
imp 461 482
imp 437 483
all 484
all 485
all 486
all 487
= 154 215
imp 489 83
all 490
imp 491 83
= 238 0
imp 493 351
= 201 215
imp 495 83
all 496
imp 497 83
= 7 215
imp 499 83
all 500
imp 501 83
+ 226 5
= 503 153
imp 504 83
all 505
imp 506 83
imp 507 83
imp 502 508
imp 509 83
imp 498 510
imp 511 83
imp 494 512
imp 513 83
imp 492 514
= 216 17
imp 516 83
all 517
imp 518 83
imp 519 379
imp 520 83
imp 515 521
imp 522 83
= 239 121
imp 524 83
all 525
imp 526 83
= 5 17
imp 527 528
= 5 153
imp 126 530
imp 531 83
imp 529 532
imp 533 83
imp 534 481
imp 523 535
all 536
all 537
all 538
all 539
imp 540 83
imp 341 541
imp 542 83
imp 543 83
imp 488 544
imp 545 83
imp 546 83
imp 431 547
imp 548 83
imp 549 83
imp 392 550
imp 551 83
hyp
mp 387 553 553
mp 392 553 553
mp 431 553 553
mp 488 553 553
mp 341 553 553
mp 540 558 553
intro 559
mp 543 557 560
intro 561
mp 546 556 562
intro 563
mp 549 555 564
intro 565
mp 552 554 566
intro 567
intro 568
imp 527 83
= 239 218
imp 571 83
all 572
imp 573 83
= 215 0
imp 575 481
= 201 218
imp 577 83
all 578
imp 579 83
= 7 218
imp 581 83
all 582
imp 583 83
* 218 1
+ 585 5
= 586 238
imp 587 83
all 588
imp 589 83
imp 590 83
imp 584 591
imp 592 83
imp 580 593
imp 594 83
imp 576 595
imp 596 83
imp 574 597
+ 218 1
= 599 106
imp 600 83
all 601
imp 602 83
= 1 17
imp 603 604
imp 605 83
imp 598 606
imp 607 83
imp 608 605
v n6
s 610
= 154 611
imp 612 83
all 613
imp 614 83
= 218 0
imp 616 351
= 201 611
imp 618 83
all 619
imp 620 83
= 7 611
imp 622 83
all 623
imp 624 83
* 611 1
+ 626 5
= 627 153
imp 628 83
all 629
imp 630 83
imp 631 83
imp 625 632
imp 633 83
imp 621 634
imp 635 83
imp 617 636
imp 637 83
imp 615 638
+ 611 1
= 640 17
imp 641 83
all 642
imp 643 83
imp 644 379
imp 645 83
imp 639 646
imp 647 83
imp 648 645
all 649
spec 386 106 553
spec 650 5 651
spec 609 1 652
mp 523 653 553
= 599 5
imp 655 83
all 656
imp 657 83
refl 5
law 659
subst 604 5 153 553 660
+ 217 1
= 662 5
imp 663 83
all 664
imp 665 83
= 599 6
imp 667 83
all 668
imp 669 83
imp 666 670
spec 160 106 553
spec 671 17 672
mp 126 673 553
subst 658 153 5 661 674
mp 519 654 675
subst 98 5 153 553 676
intro 677
mp 531 553 553
intro 679
intro 680
mp 533 553 681
intro 682
dne 683
mp 126 684 553
mp 530 678 685
intro 686
= 216 5
imp 688 83
all 689
imp 690 83
imp 691 83
= 8 121
imp 693 83
all 694
imp 695 83
imp 692 696
spec 344 17 553
spec 697 106 698
mp 570 699 553
mp 126 687 700
mp 481 553 701
intro 702
= 239 215
imp 704 83
all 705
imp 706 83
imp 493 481
= 503 238
imp 709 83
all 710
imp 711 83
imp 712 83
imp 502 713
imp 714 83
imp 498 715
imp 716 83
imp 708 717
imp 718 83
imp 707 719
= 216 106
imp 721 83
all 722
imp 723 83
imp 724 604
imp 725 83
imp 720 726
imp 727 83
= 1 238
imp 575 729
= 586 215
imp 731 83
all 732
imp 733 83
imp 734 83
imp 584 735
imp 736 83
imp 580 737
imp 738 83
imp 730 739
imp 740 83
imp 222 741
= 599 121
imp 743 83
all 744
imp 745 83
imp 746 297
imp 747 83
imp 742 748
imp 749 83
= 216 217
imp 751 83
all 752
imp 753 83
imp 754 729
imp 750 755
= 154 610
imp 757 83
all 758
imp 759 83
imp 760 351
imp 648 761
all 762
spec 391 106 553
spec 763 17 764
spec 756 1 765
imp 575 179
= 154 218
imp 768 83
all 769
imp 770 83
+ 585 17
= 772 6
imp 773 83
all 774
imp 775 83
imp 776 83
imp 771 777
imp 778 83
imp 580 779
imp 780 83
imp 767 781
imp 782 83
imp 584 783
imp 658 98
imp 785 83
imp 784 786
imp 787 83
subst 788 5 17 553 553
mp 728 766 789
mp 527 790 553
intro 791
mp 529 553 553
intro 793
intro 794
mp 533 553 795
intro 796
dne 797
mp 527 798 553
mp 528 792 799
mp 481 553 800
intro 801
mp 570 703 802
intro 803
dne 804
intro 805
intro 806
gen 807
gen 808
gen 809
gen 810
mp 540 569 811
intro 812
imp 273 176
= 303 0
imp 815 83
all 816
imp 817 83
imp 818 83
imp 302 819
imp 820 83
imp 279 821
imp 822 83
imp 814 823
imp 824 83
imp 825 176
spec 340 5 553
spec 826 1 827
mp 338 828 553
intro 829
gen 830
gen 831
mp 341 813 832
intro 833
= 153 153
imp 438 835
+ 449 238
= 837 238
imp 838 83
all 839
imp 840 83
imp 841 83
imp 437 842
imp 843 83
imp 444 844
imp 845 83
imp 836 846
imp 847 83
imp 438 481
= 468 238
imp 850 83
all 851
imp 852 83
imp 853 83
imp 467 854
imp 855 83
imp 444 856
imp 857 83
imp 849 858
imp 859 83
= 121 0
= 5 238
imp 861 862
= 201 217
imp 864 83
all 865
imp 866 83
= 154 217
imp 868 83
all 869
imp 870 83
* 217 1
+ 872 17
= 873 215
imp 874 83
all 875
imp 876 83
imp 877 83
imp 871 878
imp 879 83
imp 867 880
imp 881 83
imp 863 882
imp 883 83
imp 861 729
+ 872 5
= 886 215
imp 887 83
all 888
imp 889 83
imp 890 83
imp 253 891
imp 892 83
imp 867 893
imp 894 83
imp 885 895
imp 896 83
imp 897 98
imp 884 898
= 217 0
= 5 215
imp 900 901
= 201 610
imp 903 83
all 904
imp 905 83
* 610 1
+ 907 17
= 908 218
imp 909 83
all 910
imp 911 83
imp 912 83
imp 760 913
imp 914 83
imp 906 915
imp 916 83
imp 902 917
imp 918 83
= 1 215
imp 900 920
= 7 610
imp 922 83
all 923
imp 924 83
+ 907 5
= 926 218
imp 927 83
all 928
imp 929 83
imp 930 83
imp 925 931
imp 932 83
imp 906 933
imp 934 83
imp 921 935
imp 936 83
imp 937 98
imp 919 938
all 939
= 5 218
imp 273 941
= 285 611
imp 943 83
all 944
imp 945 83
imp 946 83
imp 283 947
imp 948 83
imp 279 949
imp 950 83
imp 942 951
imp 952 83
= 1 218
imp 273 954
= 303 611
imp 956 83
all 957
imp 958 83
imp 959 83
imp 302 960
imp 961 83
imp 279 962
imp 963 83
imp 955 964
imp 965 83
imp 966 98
imp 953 967
all 968
all 969
spec 319 153 553
spec 970 106 971
spec 940 1 972
spec 899 153 973
imp 861 98
= 873 5
imp 976 83
all 977
imp 978 83
imp 979 83
imp 871 980
imp 981 83
imp 867 982
imp 983 83
imp 975 984
imp 985 83
= 469 1
+ 17 51
+ 106 51
= 989 1
+ 51 17
= 238 1
+ 1 106
= 107 993
spec 15 17 553
spec 994 51 995
= 1 989
+ 17 0
s 998
+ 106 0
s 1000
= 1001 178
add0 17
law 1003
refl 999
law 1005
subst 1002 998 17 1004 1006
addS 17 0
law 1008
subst 990 999 153 1007 1009
refl 988
law 1011
subst 997 988 153 1010 1012
subst 992 988 991 996 1013
refl 153
law 1015
subst 729 153 991 1014 1016
subst 990 991 153 1017 996
= 107 989
subst 604 5 51 553 660
subst 1019 51 5 1020 1012
subst 987 988 153 1018 1021
subst 986 18 153 1022 553
mp 860 974 1023
intro 1016
mp 836 553 1025
mp 437 553 553
* 106 0
+ 1028 153
= 1029 153
spec 839 0 553
* 121 0
+ 1032 238
= 1033 1
+ 0 991
spec 3 991 553
+ 0 153
+ 0 238
= 1038 2
refl 1037
law 1040
subst 1039 153 991 1014 1041
+ 1 238
= 1033 1043
mul0 106
law 1045
refl 1029
law 1047
subst 1044 1028 0 1046 1048
subst 1034 1037 1035 1042 1049
subst 1034 1035 991 1036 1050
subst 1034 991 153 1017 1051
mp 1030 1031 1052
intro 1053
mp 841 1027 1054
intro 1055
intro 1056
mp 845 1026 1057
intro 1058
mp 848 1024 1059
intro 1060
= 51 51
imp 438 1062
s 51
+ 1064 1
= 1065 121
imp 1066 83
all 1067
imp 1068 83
+ 449 51
= 1070 51
imp 1071 83
all 1072
imp 1073 83
imp 1074 83
imp 1069 1075
imp 1076 83
imp 444 1077
imp 1078 83
imp 1063 1079
imp 1080 83
= 17 51
imp 861 1082
+ 872 106
= 1084 51
imp 1085 83
all 1086
imp 1087 83
imp 1088 83
imp 243 1089
imp 1090 83
imp 867 1091
imp 1092 83
imp 1083 1093
imp 1094 83
= 1 51
imp 861 1096
= 886 51
imp 1098 83
all 1099
imp 1100 83
imp 1101 83
imp 253 1102
imp 1103 83
imp 867 1104
imp 1105 83
imp 1097 1106
imp 1107 83
imp 1108 261
imp 1095 1109
imp 900 439
= 908 51
imp 1112 83
all 1113
imp 1114 83
imp 1115 83
imp 760 1116
imp 1117 83
imp 906 1118
imp 1119 83
imp 1111 1120
imp 1121 83
imp 900 1096
= 926 51
imp 1124 83
all 1125
imp 1126 83
imp 1127 83
imp 925 1128
imp 1129 83
imp 906 1130
imp 1131 83
imp 1123 1132
imp 1133 83
imp 1134 98
imp 1122 1135
all 1136
imp 273 439
= 285 51
imp 1139 83
all 1140
imp 1141 83
imp 1142 83
imp 283 1143
imp 1144 83
imp 279 1145
imp 1146 83
imp 1138 1147
imp 1148 83
imp 273 1096
= 303 51
imp 1151 83
all 1152
imp 1153 83
imp 1154 83
imp 302 1155
imp 1156 83
imp 279 1157
imp 1158 83
imp 1150 1159
imp 1160 83
imp 1161 98
imp 1149 1162
all 1163
all 1164
spec 319 51 553
spec 1165 106 1166
spec 1137 5 1167
spec 1110 51 1168
mp 461 1169 553
refl 51
law 1171
intro 1172
mp 1063 553 1173
= 1065 432
imp 1175 83
all 1176
imp 1177 83
s 215
= 1065 1179
imp 1180 83
all 1181
imp 1182 83
+ 1179 1
= 1184 5
imp 1185 83
all 1186
imp 1187 83
= 1065 5
imp 1189 83
all 1190
imp 1191 83
imp 1188 1192
imp 1183 1193
= 1065 17
imp 1195 83
all 1196
imp 1197 83
imp 102 1192
imp 1198 1199
all 1200
s 153
spec 119 1064 553
spec 1201 1202 1203
spec 1194 106 1204
= 1065 6
imp 1206 83
all 1207
imp 1208 83
imp 205 1209
spec 160 51 553
spec 1210 153 1211
= 2 106
imp 1213 83
all 1214
imp 1215 83
= 201 6
imp 1217 83
all 1218
imp 1219 83
imp 91 1220
spec 160 0 553
spec 1221 17 1222
spec 91 17 553
mp 1216 1223 1224
mp 356 1212 1225
mp 1178 1205 1226
mp 437 1227 553
mp 1069 553 1228
+ 1028 51
= 1230 51
spec 1072 0 553
+ 1032 51
= 1233 1
+ 0 51
spec 3 51 553
+ 1 51
= 1233 1237
refl 1230
law 1239
subst 1238 1028 0 1046 1240
subst 1234 1235 51 1236 1241
mp 1231 1232 1242
intro 1243
mp 1074 1229 1244
intro 1245
intro 1246
mp 1078 1174 1247
intro 1248
mp 1081 1170 1249
mp 439 1061 1250
intro 1251
intro 1252
intro 1253
gen 1254
gen 1255
gen 1256
gen 1257
mp 488 834 1258
intro 1259
= 0 6
imp 397 1261
+ 407 0
= 1263 153
imp 1264 83
all 1265
imp 1266 83
imp 1267 83
imp 402 1268
imp 1269 83
imp 402 1270
imp 1271 83
imp 1262 1272
imp 1273 83
imp 350 530
+ 361 17
= 1276 238
imp 1277 83
all 1278
imp 1279 83
imp 1280 83
imp 349 1281
imp 1282 83
imp 356 1283
imp 1284 83
imp 1275 1285
imp 1286 83
imp 350 481
= 362 238
imp 1289 83
all 1290
imp 1291 83
imp 1292 83
imp 360 1293
imp 1294 83
imp 356 1295
imp 1296 83
imp 1288 1297
imp 1298 83
imp 1299 98
imp 1287 1300
imp 493 862
= 227 215
imp 1303 83
all 1304
imp 1305 83
imp 1306 83
imp 492 1307
imp 1308 83
imp 498 1309
imp 1310 83
imp 1302 1311
imp 1312 83
imp 493 729
= 503 215
imp 1315 83
all 1316
imp 1317 83
imp 1318 83
imp 502 1319
imp 1320 83
imp 498 1321
imp 1322 83
imp 1314 1323
imp 1324 83
imp 1325 98
imp 1313 1326
all 1327
imp 273 901
= 285 218
imp 1330 83
all 1331
imp 1332 83
imp 1333 83
imp 283 1334
imp 1335 83
imp 279 1336
imp 1337 83
imp 1329 1338
imp 1339 83
imp 273 920
= 303 218
imp 1342 83
all 1343
imp 1344 83
imp 1345 83
imp 302 1346
imp 1347 83
imp 279 1348
imp 1349 83
imp 1341 1350
imp 1351 83
imp 1352 98
imp 1340 1353
all 1354
all 1355
spec 319 6 553
spec 1356 6 1357
spec 1328 1 1358
spec 1301 0 1359
mp 420 553 553
intro 1361
intro 1362
mp 427 553 1363
intro 1364
dne 1365
spec 86 6 553
mp 396 1366 1367
mp 419 1360 1368
refl 6
law 1370
subst 481 6 0 553 1371
intro 1372
mp 1262 553 1373
mp 402 553 553
* 6 51
+ 1376 0
= 1377 6
spec 1265 51 553
* 153 51
+ 1380 0
= 1381 1
+ 51 5
= 153 1
+ 5 51
= 25 42
spec 15 5 553
spec 1386 51 1387
= 1 988
= 988 1
+ 5 0
s 1391
= 999 178
add0 5
law 1394
refl 1392
law 1396
subst 1393 1391 5 1395 1397
addS 5 0
law 1399
subst 1390 1392 6 1398 1400
refl 1385
law 1402
subst 1389 1385 6 1401 1403
subst 1384 1385 1383 1388 1404
subst 481 6 1383 1405 1371
+ 1383 0
add0 1383
law 1408
+ 1 0
= 1381 1410
= 1380 1
* 1383 51
* 991 51
= 1414 1
* 51 51
* 5 51
+ 1416 1417
* 17 51
+ 1416 1419
= 1420 1
+ 51 1417
+ 51 1419
= 1423 201
spec 53 5 553
refl 1422
law 1426
subst 1424 1417 5 1425 1427
+ 1 1419
= 1420 1429
spec 56 51 553
refl 1418
law 1432
subst 1430 1416 51 1431 1433
subst 1421 1422 1383 1428 1434
* 991 1
+ 55 70
= 1436 1437
* 1383 1
+ 55 59
= 1439 1440
all 1441
spec 80 51 553
spec 1442 5 1443
spec 1438 51 1444
subst 1415 1418 1383 1435 1445
= 1380 52
refl 1376
law 1448
subst 1447 6 1383 1405 1449
subst 1412 1413 1383 1446 1450
refl 1377
law 1452
subst 1411 1376 1383 1451 1453
subst 1382 1407 1383 1409 1454
subst 1382 1383 6 1406 1455
mp 1378 1379 1456
intro 1457
mp 1267 1375 1458
intro 1459
intro 1460
mp 1271 1374 1461
intro 1462
mp 1274 1369 1463
intro 1464
gen 1465
gen 1466
mp 431 1260 1467
intro 1468
= 6 6
imp 350 1470
+ 1202 1
= 1472 238
imp 1473 83
all 1474
imp 1475 83
+ 361 153
= 1477 153
imp 1478 83
all 1479
imp 1480 83
imp 1481 83
imp 1476 1482
imp 1483 83
imp 356 1484
imp 1485 83
imp 1471 1486
imp 1487 83
imp 493 530
= 227 238
imp 1490 83
all 1491
imp 1492 83
imp 1493 83
imp 492 1494
imp 1495 83
imp 498 1496
imp 1497 83
imp 1489 1498
imp 1499 83
imp 719 98
imp 1500 1501
imp 575 862
= 772 215
imp 1504 83
all 1505
imp 1506 83
imp 1507 83
imp 771 1508
imp 1509 83
imp 580 1510
imp 1511 83
imp 1503 1512
imp 1513 83
imp 741 98
imp 1514 1515
all 1516
spec 1356 153 1357
spec 1517 1 1518
spec 1502 6 1519
mp 374 553 553
intro 1521
intro 1522
mp 382 553 1523
intro 1524
dne 1525
= 107 238
imp 1527 83
all 1528
imp 1529 83
= 122 5
imp 1531 83
all 1532
imp 1533 83
= 239 5
imp 1535 83
all 1536
imp 1537 83
imp 1534 1538
imp 527 1539
imp 102 691
imp 519 1541
all 1542
spec 119 6 553
spec 1543 17 1544
spec 1540 153 1545
mp 283 1546 553
spec 96 17 553
mp 1530 1547 1548
mp 349 1526 1549
mp 373 1520 1550
intro 1371
mp 1471 553 1552
= 433 6
imp 1554 83
all 1555
imp 1556 83
imp 1538 1557
spec 160 6 553
spec 1558 17 1559
mp 283 1560 553
mp 1476 553 1561
* 153 0
+ 1563 6
= 1564 6
spec 1479 0 553
* 238 0
+ 1567 153
= 1568 1
+ 0 1383
spec 3 1383 553
+ 0 6
= 1037 2
refl 1572
law 1574
subst 1573 6 1383 1405 1575
+ 1 153
= 1568 1577
= 1567 1
* 991 0
mul0 991
law 1581
* 1 0
= 1567 1583
refl 1563
law 1585
subst 1584 153 991 1014 1586
subst 1579 1580 0 1582 1587
refl 1564
law 1589
subst 1578 1563 0 1588 1590
subst 1569 1572 1570 1576 1591
subst 1569 1570 1383 1571 1592
subst 1569 1383 6 1406 1593
mp 1565 1566 1594
intro 1595
mp 1481 1562 1596
intro 1597
intro 1598
mp 1485 1553 1599
intro 1600
mp 1488 1551 1601
intro 1602
intro 1603
gen 1604
gen 1605
gen 1606
mp 392 1469 1607
intro 1608
mp 380 553 553
intro 1610
intro 1611
mp 382 553 1612
intro 1613
dne 1614
mp 378 1615 553
intro 1616
intro 1617
gen 1618
gen 1619
gen 1620
mp 387 1609 1621
intro 1622
imp 189 83
spec 213 1 553
spec 212 5 1625
mp 1624 1626 553
mp 171 553 1627
intro 1628
dne 1629
intro 1630
gen 1631
gen 1632
mp 345 1623 1633
intro 1634
= 0 0
imp 321 1636
+ 70 0
= 1638 0
imp 1639 83
all 1640
imp 1641 83
imp 1642 83
imp 326 1643
imp 1644 83
imp 326 1645
imp 1646 83
imp 1637 1647
imp 1648 83
imp 273 321
= 285 0
imp 1651 83
all 1652
imp 1653 83
imp 1654 83
imp 283 1655
imp 1656 83
imp 279 1657
imp 1658 83
imp 1650 1659
imp 1660 83
imp 825 98
imp 1661 1662
imp 438 321
= 450 0
imp 1665 83
all 1666
imp 1667 83
imp 1668 83
imp 448 1669
imp 1670 83
imp 444 1671
imp 1672 83
imp 1664 1673
imp 1674 83
imp 438 176
= 468 0
imp 1677 83
all 1678
imp 1679 83
imp 1680 83
imp 467 1681
imp 1682 83
imp 444 1683
imp 1684 83
imp 1676 1685
imp 1686 83
imp 1687 98
imp 1675 1688
all 1689
all 1663
all 1691
spec 319 0 553
spec 1692 5 1693
spec 1690 1 1694
spec 1663 0 1695
mp 338 1696 553
refl 0
law 1698
intro 1699
mp 1637 553 1700
mp 326 553 553
* 5 0
+ 1703 0
= 1704 0
spec 1640 0 553
* 17 0
+ 1707 0
= 1708 1
+ 0 0
add0 0
law 1711
= 1708 1410
mul0 5
law 1714
refl 1704
law 1716
subst 1713 1703 0 1715 1717
subst 1709 1710 0 1712 1718
mp 1705 1706 1719
intro 1720
mp 1642 1702 1721
intro 1722
intro 1723
mp 1646 1701 1724
intro 1725
mp 1649 1697 1726
intro 1727
gen 1728
gen 1729
mp 341 1635 1730
intro 1731
imp 273 83
imp 527 287
imp 1734 83
= 450 217
imp 1736 83
all 1737
imp 1738 83
imp 1739 83
imp 448 1740
imp 1741 83
= 106 17
imp 243 1737
imp 1744 83
imp 1743 83
imp 98 1746
+ 254 106
= 1748 217
imp 1749 83
imp 754 1750
imp 1751 83
= 599 610
imp 1753 83
all 1754
imp 1755 83
* 217 17
+ 1757 121
= 1758 610
imp 1759 83
imp 1756 1760
imp 1761 83
* 217 5
+ 1763 1
= 1764 610
imp 1765 83
imp 925 1766
imp 1767 83
= 121 1
imp 1769 83
imp 37 1770
imp 1771 83
imp 1768 1772
imp 1762 1773
v n7
= 640 1775
imp 1776 83
all 1777
imp 1778 83
* 610 106
+ 1780 217
= 1781 1775
imp 1782 83
imp 1779 1783
imp 1784 83
= 7 1775
imp 1786 83
all 1787
imp 1788 83
* 610 5
+ 1790 1
= 1791 1775
imp 1792 83
imp 1789 1793
imp 1794 83
= 217 1
imp 1796 83
imp 260 1797
imp 1798 83
imp 1795 1799
imp 1785 1800
all 1801
v n8
= 239 1803
imp 1804 83
all 1805
imp 1806 83
* 1775 121
+ 1808 17
= 1809 1803
imp 1810 83
imp 1807 1811
imp 1812 83
= 7 1803
imp 1814 83
all 1815
imp 1816 83
* 1775 5
+ 1818 1
= 1819 1803
imp 1820 83
imp 1817 1821
imp 1822 83
= 121 5
imp 1824 262
imp 1825 83
imp 1823 1826
imp 1813 1827
all 1828
all 1829
v n9
= 239 1831
imp 1832 83
all 1833
imp 1834 83
* 1803 106
+ 1836 17
= 1837 1831
imp 1838 83
imp 1835 1839
imp 1840 83
= 7 1831
imp 1842 83
all 1843
imp 1844 83
* 1803 5
+ 1846 1
= 1847 1831
imp 1848 83
imp 1845 1849
imp 1850 83
imp 1851 264
imp 1841 1852
all 1853
all 1854
all 1855
v n10
= 245 1857
imp 1858 83
imp 243 1859
imp 1860 83
= 255 1857
imp 1862 83
imp 253 1863
imp 1864 83
imp 1865 264
imp 1861 1866
all 1867
all 1868
all 1869
all 1870
spec 271 217 553
spec 1871 121 1872
spec 1856 5 1873
spec 1830 106 1874
spec 1802 1 1875
spec 1774 17 1876
mp 1752 1877 553
mp 1745 1878 553
mp 1743 553 553
intro 1880
intro 1881
mp 1747 1879 1882
intro 1883
dne 1884
intro 1885
mp 243 553 553
mp 1736 1887 553
intro 1888
mp 1745 1886 1889
mp 1743 553 1890
intro 1891
gen 1892
mp 1738 553 1893
intro 1894
dne 1895
intro 1896
mp 1739 553 553
intro 1898
intro 1899
mp 1741 553 1900
intro 1901
dne 1902
mp 1739 1897 1903
intro 1904
mp 448 553 553
intro 1906
intro 1907
mp 1741 553 1908
intro 1909
dne 1910
mp 448 1905 1911
intro 1912
= 5 121
imp 438 1914
imp 444 1742
imp 1916 83
imp 1915 1917
mp 1916 553 553
intro 1919
intro 1920
mp 1918 553 1921
intro 1922
dne 1923
= 0 106
imp 1925 83
= 2 121
imp 1927 83
all 1928
imp 1929 83
= 0 1
imp 1931 83
imp 1932 205
imp 91 1933
spec 195 0 553
spec 1934 106 1935
spec 91 106 553
mp 1930 1936 1937
subst 176 0 106 553 1699
mp 438 553 1939
intro 1940
mp 1926 1938 1941
mp 444 1924 1942
mp 1742 1913 1943
intro 1944
mp 527 553 553
mp 286 1946 553
intro 1947
mp 1735 1945 1948
mp 37 553 1949
intro 1950
gen 1951
mp 288 553 1952
intro 1953
dne 1954
intro 1955
mp 289 553 553
intro 1957
intro 1958
mp 291 553 1959
intro 1960
dne 1961
mp 289 1956 1962
intro 1963
mp 283 553 553
intro 1965
intro 1966
mp 291 553 1967
intro 1968
dne 1969
mp 283 1964 1970
intro 1971
mp 293 553 553
intro 1973
intro 1974
mp 295 553 1975
intro 1976
dne 1977
= 0 17
imp 1979 83
spec 1934 17 1935
mp 1216 1981 1224
subst 176 0 17 553 1699
mp 273 553 1983
intro 1984
mp 1980 1982 1985
mp 279 1978 1986
mp 292 1972 1987
mp 98 553 1988
intro 1989
mp 298 553 553
intro 1991
intro 1992
mp 313 553 1993
intro 1994
dne 1995
mp 273 1996 553
refl 1
law 1998
subst 379 1 106 1997 1999
mp 275 553 553
intro 2001
intro 2002
mp 295 553 2003
intro 2004
dne 2005
mp 273 2006 553
subst 261 106 1 2000 2007
mp 98 553 2008
intro 2009
mp 1733 1990 2010
intro 2011
dne 2012
intro 2013
intro 2014
gen 2015
gen 2016
gen 2017
gen 2018
mp 320 1732 2019
intro 2020
= 217 178
imp 2022 83
all 2023
spec 206 121 553
imp 691 205
imp 498 2026
imp 102 205
imp 326 2028
all 2029
spec 119 51 553
spec 2030 153 2031
spec 2027 121 2032
mp 356 2033 1225
intro 1887
intro 2035
mp 248 553 2036
intro 2037
dne 2038
mp 243 2034 2039
mp 867 2025 2040
= 121 17
imp 260 83
imp 2042 2043
imp 2044 83
= 216 6
imp 2046 83
all 2047
imp 2048 83
* 178 121
+ 2050 106
= 2051 610
imp 2052 83
imp 2049 2053
imp 2054 83
* 178 17
+ 2056 5
= 2057 610
imp 2058 83
imp 158 2059
imp 2060 83
= 107 217
imp 2062 83
all 2063
imp 2064 83
= 662 106
imp 2066 83
all 2067
imp 2068 83
+ 610 1
= 2070 5
imp 2071 83
all 2072
imp 2073 83
= 8 610
imp 2075 83
all 2076
imp 2077 83
imp 2078 1796
imp 2074 2079
spec 199 121 553
spec 2080 17 2081
= 239 153
imp 2083 83
all 2084
imp 2085 83
* 6 106
+ 2087 17
= 2088 1775
+ 58 121
= 2090 1775
imp 2091 696
imp 2089 2092
imp 2086 2093
= 216 238
imp 2095 83
all 2096
imp 2097 83
* 153 5
+ 2099 106
= 2100 1803
+ 407 217
= 2102 1803
imp 2103 189
imp 2101 2104
imp 2098 2105
all 2106
= 599 215
imp 2108 83
all 2109
imp 2110 83
* 238 5
+ 2112 121
= 2113 1831
= 1276 1831
imp 2115 189
imp 2114 2116
imp 2111 2117
all 2118
all 2119
= 224 1857
= 227 1857
imp 2122 189
imp 2121 2123
imp 222 2124
all 2125
all 2126
all 2127
v n11
= 224 2129
= 227 2129
imp 2131 189
imp 2130 2132
imp 222 2133
all 2134
all 2135
all 2136
all 2137
spec 236 610 553
spec 2138 1 2139
spec 2128 5 2140
spec 2120 106 2141
spec 2107 17 2142
spec 2094 121 2143
mp 158 2144 553
mp 2058 2145 553
mp 2052 2146 553
mp 2069 2082 2147
= 599 153
imp 2149 83
all 2150
imp 2151 83
* 6 217
+ 2153 121
= 2154 1775
+ 58 17
= 2156 1775
imp 2157 2078
imp 2155 2158
imp 2152 2159
= 640 238
imp 2161 83
all 2162
imp 2163 83
+ 2099 217
= 2165 1803
+ 407 106
= 2167 1803
imp 2168 189
imp 2166 2169
imp 2164 2170
all 2171
s 1775
+ 2173 1
= 2174 215
imp 2175 83
all 2176
imp 2177 83
+ 2112 610
= 2179 1831
imp 2180 2116
imp 2178 2181
all 2182
all 2183
spec 2128 106 2140
spec 2184 5 2185
spec 2172 121 2186
spec 2160 17 2187
mp 2049 2188 553
mp 2052 2189 553
mp 2058 2190 553
mp 2065 2148 2191
mp 2042 553 2192
+ 2050 5
= 2051 2194
+ 1 121
= 2196 42
imp 2197 2042
+ 1 217
= 2199 13
= 217 5
imp 2200 2201
all 2202
spec 46 106 553
spec 2203 5 2204
spec 2198 2050 2205
= 2154 1
= 1775 1
= 2088 2156
= 1 217
refl 121
law 2211
subst 2210 121 17 2192 2212
refl 2057
law 2214
subst 2209 17 121 2213 2215
= 1 2088
subst 2217 2057 610 553 2215
subst 2208 2057 2194 2216 2218
subst 2207 610 2194 2219 553
mp 2195 2206 2220
mp 260 2193 2221
intro 2222
intro 2223
mp 2058 553 553
intro 2225
intro 2226
mp 2060 553 2227
intro 2228
dne 2229
mp 2058 2224 2230
intro 2231
mp 158 553 553
intro 2233
intro 2234
mp 2060 553 2235
intro 2236
dne 2237
mp 158 2232 2238
intro 2239
* 1 106
+ 2241 17
= 2242 1775
imp 2243 83
imp 1538 2244
imp 2245 83
subst 2246 217 178 553 553
mp 2061 2240 2247
intro 2248
mp 2052 553 553
intro 2250
intro 2251
mp 2054 553 2252
intro 2253
dne 2254
mp 2052 2249 2255
intro 2256
mp 2049 553 553
intro 2258
intro 2259
mp 2054 553 2260
intro 2261
dne 2262
mp 2049 2257 2263
intro 2264
* 1 217
+ 2266 121
= 2267 1775
imp 2268 83
imp 658 2269
imp 2270 83
subst 2271 217 178 553 553
mp 2055 2265 2272
mp 2045 553 2273
intro 2274
gen 2275
mp 2024 2041 2276
intro 2277
dne 2278
intro 2279
intro 2280
gen 2281
gen 2282
gen 2283
gen 2284
gen 2285
gen 2286
mp 272 2021 2287
intro 2288
* 218 17
+ 2290 121
s 2291
+ 2292 1
= 2293 2291
imp 2294 83
all 2295
imp 2296 83
spec 166 224 553
* 218 5
+ 2299 106
+ 2300 1
= 2301 2291
imp 2302 83
all 2303
imp 2304 83
= 2293 2300
imp 2306 83
all 2307
imp 2308 83
* 611 106
+ 2310 217
s 2311
+ 2312 1
* 611 17
+ 2314 121
= 2313 2315
imp 2316 83
all 2317
imp 2318 83
+ 2315 1
= 2320 5
imp 2321 83
all 2322
imp 2323 83
= 2313 5
imp 2325 83
all 2326
imp 2327 83
imp 2324 2328
imp 2319 2329
* 2173 121
+ 2331 610
s 2332
+ 2333 1
= 2334 17
imp 2335 83
all 2336
imp 2337 83
= 2334 5
imp 2339 83
all 2340
imp 2341 83
imp 102 2342
imp 2338 2343
all 2344
s 224
spec 119 2346 553
spec 2345 227 2347
spec 2330 224 2348
+ 2290 218
+ 2350 1
= 2351 2300
imp 2352 83
all 2353
imp 2354 83
= 2293 2350
imp 2356 83
all 2357
imp 2358 83
+ 2310 611
= 2313 2360
imp 2361 83
all 2362
imp 2363 83
+ 2360 1
= 2365 5
imp 2366 83
all 2367
imp 2368 83
imp 2369 2328
imp 2364 2370
+ 223 215
spec 2345 2372 2347
spec 2371 227 2373
+ 2290 215
+ 2375 1
= 2376 2350
imp 2377 83
all 2378
imp 2379 83
= 2293 2375
imp 2381 83
all 2382
imp 2383 83
+ 2310 218
= 2313 2385
imp 2386 83
all 2387
imp 2388 83
+ 2385 1
= 2390 5
imp 2391 83
all 2392
imp 2393 83
imp 2394 2328
imp 2389 2395
+ 223 238
spec 2345 2397 2347
spec 2396 2372 2398
= 2346 2397
= 2292 1
imp 2401 2328
spec 104 2346 553
spec 2402 2397 2403
= 1 2375
addS 223 106
law 2406
refl 2397
law 2408
subst 2405 2397 2346 2407 2409
mp 2400 2404 2410
mp 2384 2399 2411
+ 2290 1
= 2413 2290
imp 2414 83
all 2415
imp 2416 83
+ 2310 1
= 2418 2310
imp 2419 83
all 2420
imp 2421 83
+ 2310 5
= 2390 2423
imp 2424 83
all 2425
imp 2426 83
imp 658 2427
imp 2422 2428
+ 2331 1
= 2430 2331
imp 2431 83
all 2432
imp 2433 83
+ 2331 17
+ 2435 1
+ 2331 5
= 2436 2437
imp 2438 83
all 2439
imp 2440 83
imp 102 2441
imp 2434 2442
all 2443
s 1803
* 2445 217
+ 2446 1
= 2447 106
imp 2448 83
all 2449
imp 2450 83
+ 2446 17
+ 2452 1
= 2453 129
imp 2454 83
all 2455
imp 2456 83
imp 102 2457
imp 2451 2458
all 2459
all 2460
spec 138 223 553
spec 2461 223 2462
spec 2444 238 2463
spec 2429 215 2464
spec 86 223 553
mp 2417 2465 2466
mp 222 2467 553
mp 2380 2412 2468
mp 2359 2374 2469
+ 2299 1
= 2471 2300
imp 2472 83
all 2473
imp 2474 83
= 2351 2299
imp 2476 83
all 2477
imp 2478 83
= 2365 2314
imp 2480 83
all 2481
imp 2482 83
+ 2314 1
= 2484 5
imp 2485 83
all 2486
imp 2487 83
imp 2488 2369
imp 2483 2489
+ 2331 2173
+ 2491 1
= 2492 17
imp 2493 83
all 2494
imp 2495 83
= 2492 5
imp 2497 83
all 2498
imp 2499 83
imp 102 2500
imp 2496 2501
all 2502
spec 119 2372 553
spec 2503 226 2504
spec 2490 227 2505
* 218 153
+ 2507 1
= 2508 2299
imp 2509 83
all 2510
imp 2511 83
= 2351 2507
imp 2513 83
all 2514
imp 2515 83
* 611 238
= 2365 2517
imp 2518 83
all 2519
imp 2520 83
+ 2517 1
= 2522 5
imp 2523 83
all 2524
imp 2525 83
imp 2526 2369
imp 2521 2527
* 215 6
spec 2503 2529 2504
spec 2528 226 2530
= 2372 2529
= 2350 1
imp 2533 2369
spec 104 2372 553
spec 2534 2529 2535
= 1 2507
mulS 215 5
law 2538
refl 2529
law 2540
subst 2537 2529 2372 2539 2541
mp 2532 2536 2542
mp 2516 2531 2543
= 599 218
imp 2545 83
all 2546
imp 2547 83
= 640 611
imp 2549 83
all 2550
imp 2551 83
* 611 5
= 2522 2553
imp 2554 83
all 2555
imp 2556 83
imp 1538 2557
imp 2552 2558
= 2174 2173
imp 2560 83
all 2561
imp 2562 83
* 2173 17
+ 2564 1
* 2173 5
= 2565 2566
imp 2567 83
all 2568
imp 2569 83
imp 102 2570
imp 2563 2571
all 2572
+ 2445 1
= 2574 106
imp 2575 83
all 2576
imp 2577 83
* 2445 17
+ 2579 1
= 2580 142
imp 2581 83
all 2582
imp 2583 83
imp 102 2584
imp 2578 2585
all 2586
all 2587
spec 151 215 553
spec 2588 215 2589
spec 2573 6 2590
spec 2559 1 2591
spec 86 215 553
mp 2548 2592 2593
mp 171 2594 553
mp 2512 2544 2595
mp 2479 2506 2596
= 227 227
spec 2473 17 553
refl 227
law 2600
mp 2598 2599 2601
intro 2602
mp 2475 2597 2603
mp 2355 2470 2604
mp 2309 2349 2605
= 227 224
= 2300 1
imp 2608 2324
spec 104 227 553
spec 2609 224 2610
= 1 2291
refl 224
law 2613
subst 2612 224 217 553 2614
subst 2608 217 224 2615 553
mp 2607 2611 2616
mp 2305 2606 2617
mp 2297 2298 2618
intro 2619
mp 171 2620 1627
intro 2621
dne 2622
intro 2623
intro 2624
intro 2625
gen 2626
gen 2627
gen 2628
gen 2629
gen 2630
gen 2631
mp 237 2289 2632
intro 2633
imp 379 83
spec 195 1 553
spec 194 5 2636
imp 115 83
= 8 106
imp 2639 83
all 2640
imp 2641 83
imp 2638 2642
spec 191 5 553
spec 2643 1 2644
mp 185 2645 553
mp 189 2637 2646
imp 261 115
spec 104 5 553
spec 2648 1 2649
subst 379 1 5 553 1999
mp 98 2650 2651
mp 102 553 2652
intro 2653
mp 2635 2647 2654
intro 2655
gen 2656
gen 2657
mp 214 2634 2658
intro 2659
spec 183 1 553
imp 205 1932
spec 174 0 553
spec 2662 1 2663
mp 205 2664 553
subst 379 1 0 553 1999
mp 1931 2665 2666
intro 2667
mp 177 2661 2668
intro 2669
gen 2670
mp 207 2660 2671
intro 2672
spec 166 5 553
imp 102 1538
imp 378 2675
spec 1543 1 1544
spec 2676 5 2677
imp 262 1538
imp 115 2679
spec 195 5 553
spec 2680 1 2681
mp 102 2682 553
mp 172 2683 553
mp 171 2678 2684
mp 189 2685 553
mp 424 2674 2686
intro 2687
dne 2688
intro 2689
intro 2690
gen 2691
gen 2692
mp 200 2673 2693
intro 2694
mp 177 2661 553
spec 722 1 553
+ 215 5
= 2698 1
= 1 127
refl 129
law 2701
subst 2700 129 17 553 2702
refl 17
law 2704
subst 297 17 129 2703 2705
= 2698 122
subst 604 5 178 553 660
+ 51 993
+ 106 178
+ 121 6
= 1 2711
= 2711 1
+ 106 201
+ 121 1383
= 2715 1
+ 51 107
+ 121 5
+ 51 2718
= 2719 201
= 122 2196
spec 15 106 553
spec 2721 1 2722
refl 2717
law 2724
subst 2720 107 993 2723 2725
+ 121 201
+ 51 122
= 2727 2728
+ 217 8
+ 5 662
= 2730 2731
all 2732
spec 34 106 553
spec 2733 51 2734
spec 2729 1 2735
subst 2716 2717 2709 2726 2736
= 2711 122
= 6 1
spec 15 1 553
spec 14 51 2740
= 1 1385
= 1385 1
s 1410
= 1392 178
add0 1
law 2746
refl 2744
law 2748
subst 2745 1410 1 2747 2749
addS 1 0
law 2751
subst 2743 2744 178 2750 2752
refl 1237
law 2754
subst 2742 1237 178 2753 2755
subst 2739 1237 201 2741 2756
refl 2710
law 2758
subst 2738 178 201 2757 2759
subst 2713 2714 2709 2737 2760
subst 2712 2710 2709 2761 2759
+ 51 106
+ 2763 1
+ 51 121
+ 2765 5
= 2766 1
+ 2765 1
= 2768 2728
+ 1383 1
+ 51 8
= 2770 2771
all 2772
spec 23 51 553
spec 2773 106 2774
spec 2769 1 2775
subst 2767 2717 2709 2726 2776
= 2698 13
= 215 1
spec 2721 51 2722
+ 121 51
= 1 2781
= 2781 1
+ 121 0
s 2784
= 2785 178
add0 106
law 2787
refl 1001
law 2789
subst 2786 1000 106 2788 2790
addS 106 0
law 2792
subst 2783 1001 238 2791 2793
refl 989
law 2795
subst 2782 989 238 2794 2796
subst 2779 989 2763 2780 2797
refl 239
law 2799
subst 2778 238 2763 2798 2800
subst 2699 2764 2709 2777 2801
subst 2699 2709 2710 2762 2802
subst 2707 178 5 2708 2803
subst 2699 129 17 2706 2804
mp 375 2697 2805
intro 2806
mp 724 553 2807
intro 2808
gen 2809
mp 181 2696 2810
intro 2811
dne 2812
mp 378 553 2813
intro 2814
= 106 1
= 106 107
= 1 1000
refl 998
law 2819
subst 2818 998 17 1004 2820
subst 2817 0 1 2666 2821
subst 2816 25 5 553 2822
mp 37 553 2823
intro 2824
dne 2825
mp 378 553 2826
intro 2827
mp 177 2815 2828
intro 2829
dne 2830
mp 378 553 2831
intro 2832
gen 2833
mp 101 553 2834
intro 2835
dne 2836
intro 2837
intro 2838
gen 2839
gen 2840
mp 196 2695 2841
intro 2842
= 8 153
imp 2844 83
all 2845
imp 2846 83
imp 342 2847
all 2848
imp 191 2849
all 2850
imp 91 83
= 8 0
imp 2853 83
all 2854
imp 2855 83
imp 2852 2856
all 2857
ind 191
spec 91 1 553
mp 91 553 2860
intro 2861
dne 2862
intro 2863
gen 2864
mp 2858 2859 2865
= 25 238
imp 2867 83
all 2868
imp 2869 83
= 8 215
imp 2871 83
all 2872
imp 2873 83
spec 160 1 553
spec 159 17 2875
imp 1534 83
imp 2877 696
spec 2878 1 553
imp 1534 2049
spec 160 17 553
spec 2880 1 2881
mp 115 2882 553
subst 691 178 5 2708 2883
mp 378 553 2884
intro 2885
mp 2638 2879 2886
mp 2642 2876 2887
subst 2874 178 5 2708 2888
mp 2870 553 2889
intro 2890
gen 2891
mp 181 2696 2892
intro 2893
dne 2894
mp 2847 553 2895
intro 2896
= 8 238
imp 2898 83
all 2899
imp 2900 83
spec 91 6 553
subst 2901 0 1 2666 2902
mp 2847 553 2903
intro 2904
mp 177 2897 2905
intro 2906
dne 2907
intro 2908
gen 2909
intro 2910
gen 2911
mp 2851 2866 2912
mp 192 2843 2913
intro 2914
= 178 0
imp 2916 83
= 6 178
imp 2918 83
all 2919
imp 2920 83
imp 2917 2921
imp 183 2922
all 2923
imp 1636 83
= 0 178
imp 2926 83
all 2927
imp 2928 83
imp 2925 2929
ind 183
mp 1636 553 1699
intro 2932
dne 2933
intro 2934
mp 2930 2931 2935
= 178 178
spec 2919 1 553
refl 178
law 2939
mp 2937 2938 2940
intro 2941
intro 2942
intro 2943
gen 2944
mp 2924 2936 2945
mp 184 2915 2946
intro 2947
mp 171 2678 553
spec 104 1 553
spec 103 5 2950
subst 604 5 1 553 660
mp 379 2951 2952
mp 189 2949 2953
mp 424 2674 2954
intro 2955
intro 2956
gen 2957
gen 2958
mp 175 2948 2959
intro 2960
nz 1
law 2962
+ 5 178
= 2964 1391
+ 1 6
= 2966 1410
imp 2967 397
= 1577 13
= 153 5
imp 2969 2970
all 2971
spec 46 178 553
spec 2972 0 2973
spec 2968 5 2974
+ 17 6
= 2976 1
+ 153 5
= 2978 1
= 1 998
refl 1391
law 2981
subst 2980 1391 5 1395 2982
subst 2979 5 1391 2983 553
+ 51 13
= 1 2978
+ 991 5
= 2987 1
+ 51 18
= 2989 201
spec 1386 1 1387
refl 2771
law 2992
subst 2990 8 13 2991 2993
+ 991 1
+ 51 25
= 2995 2996
spec 2773 5 2774
spec 2997 1 2998
subst 2988 2771 2985 2994 2999
= 2978 13
refl 7
law 3002
subst 3001 6 1383 1405 3003
subst 2979 2770 2985 3000 3004
subst 2986 7 2985 3005 3003
+ 5 201
+ 17 1383
= 3008 1
+ 17 201
= 3010 2996
+ 106 8
+ 5 107
= 3012 3013
all 3014
spec 34 5 553
spec 3015 51 3016
spec 3011 1 3017
subst 3009 2771 2985 2994 3018
= 2976 25
refl 2964
law 3021
subst 3020 178 201 2757 3022
subst 2977 3007 2985 3019 3023
subst 2977 2985 7 3006 3024
subst 2977 7 1391 2984 3025
mp 2965 2975 3026
mp 2916 2963 3027
mp 83 553 3028
intro 3029
gen 3030
mp 164 553 3031
intro 3032
dne 3033
intro 3034
gen 3035
mp 167 2961 3036
intro 3037
spec 2084 1 553
+ 238 5
= 3040 178
= 1 129
refl 25
law 3043
subst 3042 25 5 553 3044
subst 604 5 25 3045 660
= 3040 1
+ 51 42
s 25
s 129
= 1 3050
= 3050 1
+ 42 51
+ 5 106
+ 3054 51
= 3055 1
+ 1 991
= 3007 2771
spec 34 1 553
spec 33 51 3059
spec 3058 17 3060
+ 1 988
+ 5 989
= 3063 8
refl 3062
law 3065
subst 3064 988 991 996 3066
+ 3054 1
= 3068 3013
spec 23 1 553
spec 22 17 3070
spec 3069 51 3071
subst 3056 3062 3057 3067 3072
subst 3056 3057 3048 3061 3073
s 42
= 1 3055
+ 42 0
s 3077
+ 3054 0
s 3079
= 3080 178
add0 42
law 3082
refl 3078
law 3084
subst 3081 3077 42 3083 3085
addS 42 0
law 3087
subst 3056 3078 3075 3086 3088
refl 3053
law 3090
subst 3076 3053 3075 3089 3091
= 3050 178
spec 994 1 995
refl 3049
law 3095
subst 3093 25 42 3094 3096
subst 3052 3075 3053 3092 3097
subst 3052 3053 3048 3074 3098
subst 3051 3049 3048 3099 3096
+ 2763 5
= 3101 1
+ 51 129
= 3103 201
refl 2996
law 3105
subst 3104 25 42 3094 3106
= 2764 2717
spec 2773 17 2774
spec 3108 1 3109
subst 3102 2996 3048 3107 3110
= 3040 13
refl 154
law 3113
subst 3112 153 991 1014 3114
subst 3047 2995 3048 3111 3115
subst 3047 3048 3049 3100 3116
subst 3041 25 5 3046 3117
mp 155 3039 3118
intro 3119
mp 2086 553 3120
intro 3121
gen 3122
mp 101 553 3123
intro 3124
dne 3125
intro 3126
gen 3127
gen 3128
mp 161 3038 3129
intro 3130
* 217 106
+ 3132 1
= 3133 140
imp 3134 83
all 3135
imp 3136 83
* 610 121
+ 3138 1
= 3139 3132
imp 3140 83
all 3141
imp 3142 83
* 5 106
+ 3144 449
+ 3132 3145
= 3146 140
spec 3141 3145 553
* 17 121
+ 3149 64
+ 3138 3150
= 3151 2241
+ 217 5
+ 610 17
= 1 3154
refl 3153
law 3156
subst 3155 3153 121 553 3157
subst 2210 121 3153 3158 2212
* 3154 5
+ 3149 3160
+ 3138 3161
* 3154 1
= 3162 3163
= 1 2718
refl 107
law 3166
subst 3165 107 17 553 3167
subst 297 17 107 3168 2705
= 3162 1
* 106 217
+ 3144 3171
+ 2266 3172
+ 64 3173
* 3153 107
* 3154 2718
= 1 3176
= 3176 1
+ 5 217
* 3179 993
+ 17 610
+ 5 121
* 3181 3182
= 3183 1
+ 64 3144
+ 2266 3171
+ 3185 3186
* 5 17
+ 3188 3149
* 5 610
* 121 610
+ 3190 3191
+ 3189 3192
= 3193 1
+ 3144 3186
+ 64 3195
+ 3149 3192
+ 3188 3197
+ 3188 1
= 3198 3199
+ 3190 1
+ 3149 3201
+ 3149 1
+ 3190 3203
= 3202 3204
+ 3171 8
+ 3171 1
+ 5 3207
= 3206 3208
all 3209
spec 34 3144 553
spec 3210 2266 3211
spec 3205 3171 3212
refl 3196
law 3214
subst 3200 3195 3173 3213 3215
+ 3189 1
+ 3188 3203
= 3217 3218
* 17 106
+ 3220 5
+ 3221 1
+ 3220 8
= 3222 3223
all 3224
spec 23 64 553
spec 3225 3144 3226
spec 3219 3186 3227
subst 3194 3196 3174 3216 3228
* 5 993
* 217 993
+ 3230 3231
* 17 3182
* 610 3182
+ 3233 3234
= 3235 1
+ 3185 3231
+ 3189 3234
= 3238 3217
= 3234 1
+ 872 3132
+ 1790 3138
= 3242 1
+ 2266 3132
+ 3190 3138
= 3245 3201
* 1 610
= 907 3247
spec 66 217 553
spec 3248 106 3249
refl 3244
law 3251
subst 3246 3132 3171 3250 3252
+ 1 3138
= 3242 3254
spec 3248 1 3249
refl 3241
law 3257
subst 3255 872 2266 3256 3258
subst 3243 3244 3186 3253 3259
* 610 8
+ 1790 907
= 3261 3262
* 1775 8
* 1775 1
+ 1818 3265
= 3264 3266
all 3267
spec 74 217 553
spec 3268 1 3269
spec 3263 106 3270
subst 3240 3241 3186 3260 3271
refl 3237
law 3273
subst 3239 3231 3186 3272 3274
+ 1 3234
= 3235 3276
= 3233 1
+ 59 3144
+ 69 3149
+ 1 3149
= 3280 3281
* 1 17
= 70 3283
spec 66 5 553
spec 3284 1 3285
refl 3279
law 3287
subst 3282 59 64 3286 3288
* 106 8
+ 142 284
= 3290 3291
all 3292
spec 74 5 553
spec 3293 1 3294
spec 72 106 3295
subst 3278 3279 3185 3289 3296
refl 3232
law 3298
subst 3277 3230 3185 3297 3299
subst 3236 3237 3187 3275 3300
* 3181 1
+ 70 907
= 3302 3303
* 129 1
+ 284 59
= 3305 3306
all 3307
spec 80 5 553
spec 3308 217 3309
spec 3304 993 3310
subst 3184 3232 3187 3301 3311
subst 3184 3187 3174 3229 3312
* 3179 107
* 3181 2718
= 3315 3302
refl 3314
law 3317
subst 3316 107 993 2723 3318
* 1 2718
= 3176 3320
+ 1 610
= 2070 3322
spec 15 217 553
spec 3323 5 3324
refl 3175
law 3326
subst 3321 3153 3179 3325 3327
subst 3178 3314 3180 3319 3328
subst 3178 3180 3174 3313 3329
subst 3177 3175 3174 3330 3327
+ 2266 3144
+ 64 3332
+ 3171 3333
+ 3190 3149
+ 3188 3335
+ 3191 3336
= 3337 1
+ 3171 3332
+ 64 3339
+ 3191 3335
+ 3188 3341
= 3342 3199
= 3341 1
+ 3171 3144
+ 2266 3345
+ 3191 3149
+ 3190 3347
= 3348 3201
+ 3191 1
+ 1 3191
= 3350 3351
spec 15 3171 553
spec 3352 3144 3353
refl 3346
law 3355
subst 3349 3345 3172 3354 3356
+ 3191 3201
+ 3190 3350
= 3358 3359
* 217 1775
+ 3361 8
+ 3361 1
+ 5 3363
= 3362 3364
all 3365
spec 34 3171 553
spec 3366 2266 3367
spec 3360 3144 3368
subst 3344 3346 3173 3357 3369
refl 3340
law 3371
subst 3343 3339 3173 3370 3372
+ 3191 3199
+ 3188 3350
= 3374 3375
spec 3366 64 3367
spec 3376 3332 3377
subst 3338 3340 3174 3373 3378
* 3153 1
+ 3144 3380
+ 3171 3381
+ 3191 3161
= 3383 3350
= 3161 1
+ 64 2266
+ 3144 3386
+ 3188 3190
+ 3149 3388
= 3389 1
+ 3144 2266
+ 64 3391
+ 3149 3190
+ 3188 3393
= 3394 3199
= 3203 3281
spec 15 3144 553
spec 3396 2266 3397
refl 3392
law 3399
subst 3395 3391 3332 3398 3400
+ 3149 3199
= 3402 3218
spec 3210 64 3211
spec 3403 2266 3404
subst 3390 3392 3333 3401 3405
= 3161 3203
= 3160 1
* 3179 1
* 3181 5
= 3410 1
+ 59 872
+ 69 1790
= 3413 1
+ 64 872
+ 3188 1790
= 3416 3199
refl 3415
law 3418
subst 3417 872 2266 3256 3419
+ 1 1790
= 3413 3421
refl 3412
law 3423
subst 3422 59 64 3286 3424
subst 3414 3415 3386 3420 3425
spec 3304 1 3310
subst 3411 3412 3386 3426 3427
= 3160 64
refl 3380
law 3430
subst 3429 3153 3179 3325 3431
subst 3408 3409 3386 3428 3432
refl 3381
law 3434
subst 3407 3380 3386 3433 3435
subst 3385 3387 3333 3406 3436
refl 3382
law 3438
subst 3384 3381 3333 3437 3439
+ 1 3161
= 3162 3441
+ 3132 3381
refl 3443
law 3444
subst 3442 3132 3171 3250 3445
subst 3170 3382 3334 3440 3446
subst 3170 3334 3174 3379 3447
subst 3170 3174 3175 3331 3448
subst 3164 107 17 3169 3449
subst 3152 3153 121 3159 3450
mp 3147 3148 3451
intro 3452
mp 3143 553 3453
intro 3454
gen 3455
mp 110 553 3456
intro 3457
dne 3458
mp 3137 553 3459
intro 3460
gen 3461
mp 125 553 3462
intro 3463
dne 3464
intro 3465
intro 3466
gen 3467
gen 3468
gen 3469
gen 3470
mp 152 3131 3471
intro 3472
+ 217 106
+ 3474 1
= 3475 127
imp 3476 83
all 3477
imp 3478 83
+ 610 121
+ 3480 1
= 3481 3474
imp 3482 83
all 3483
imp 3484 83
+ 3474 8
= 3486 127
spec 3483 8 553
+ 3480 18
= 3489 993
+ 3154 1
= 3489 3491
= 3489 1
+ 106 217
+ 5 3494
+ 1 3495
+ 3153 107
+ 3154 2718
= 1 3498
= 3498 1
+ 3179 993
+ 3181 3182
= 3502 1
+ 1 3494
+ 5 3504
spec 3015 1 3016
spec 32 3494 3506
+ 217 993
+ 5 3508
+ 610 3182
+ 17 3510
= 3511 25
= 3510 1
+ 1 3474
+ 5 3480
= 3515 8
spec 3323 106 3324
refl 3514
law 3518
subst 3516 3474 3494 3517 3519
+ 610 8
+ 5 2070
= 3521 3522
+ 1775 8
+ 1775 1
+ 5 3525
= 3524 3526
all 3527
spec 34 217 553
spec 3528 1 3529
spec 3523 106 3530
subst 3513 3514 3504 3520 3531
refl 3509
law 3533
subst 3512 3508 3504 3532 3534
+ 3181 1
+ 17 2070
= 3536 3537
+ 129 1
= 3539 3012
all 3540
spec 23 5 553
spec 3541 217 3542
spec 3538 993 3543
subst 3503 3509 3505 3535 3544
subst 3503 3505 3496 3507 3545
+ 3179 107
+ 3181 2718
= 3548 3536
refl 3547
law 3550
subst 3549 107 993 2723 3551
+ 1 2718
= 3498 3553
refl 3497
law 3555
subst 3554 3153 3179 3325 3556
subst 3500 3547 3501 3552 3557
subst 3500 3501 3496 3546 3558
subst 3499 3497 3496 3559 3556
+ 3494 13
+ 121 610
+ 5 17
+ 3562 3563
= 3564 1
+ 1 3179
+ 106 3566
+ 5 3181
+ 121 3568
= 3569 1
+ 106 3179
+ 1 3571
+ 121 3181
+ 5 3573
= 3574 8
+ 121 25
+ 17 122
= 3576 3577
spec 2733 5 2734
spec 3578 217 3579
refl 3572
law 3581
subst 3575 3571 3495 3580 3582
+ 121 8
+ 5 122
= 3584 3585
spec 2733 1 2734
spec 3586 3179 3587
subst 3570 3572 3496 3583 3588
+ 217 13
+ 106 3590
+ 610 3563
+ 121 3592
= 3593 122
= 3592 1
+ 1 3153
+ 5 3154
= 3597 8
refl 3596
law 3599
subst 3598 3153 3179 3325 3600
spec 3523 5 3530
subst 3595 3596 3566 3601 3602
refl 3591
law 3604
subst 3594 3590 3566 3603 3605
+ 3562 1
+ 121 2070
= 3607 3608
+ 3153 1
= 3610 2730
all 3611
spec 23 106 553
spec 3612 217 3613
spec 3609 13 3614
subst 3565 3591 3567 3606 3615
subst 3565 3567 3496 3589 3616
+ 3494 8
+ 3562 18
= 3619 3607
refl 3618
law 3621
subst 3620 8 13 2991 3622
+ 1 18
= 3489 3624
refl 3486
law 3626
subst 3625 3474 3494 3517 3627
subst 3493 3618 3561 3623 3628
subst 3493 3561 3496 3617 3629
subst 3493 3496 3497 3560 3630
subst 3492 107 17 3169 3631
subst 3490 3153 121 3159 3632
mp 3487 3488 3633
intro 3634
mp 3485 553 3635
intro 3636
gen 3637
mp 110 553 3638
intro 3639
dne 3640
mp 3479 553 3641
intro 3642
gen 3643
mp 125 553 3644
intro 3645
dne 3646
intro 3647
intro 3648
gen 3649
gen 3650
gen 3651
gen 3652
mp 139 3473 3653
intro 3654
= 122 17
imp 3656 83
all 3657
imp 3658 83
= 3584 17
spec 2067 8 553
+ 217 18
= 3662 1
= 3662 13
= 1 121
+ 217 17
= 1 3666
refl 2718
law 3668
subst 3667 2718 106 553 3669
refl 106
law 3671
subst 3665 106 2718 3670 3672
+ 1 3182
+ 2718 1
+ 3666 5
= 1 3676
= 3676 1
+ 3182 1
+ 17 217
+ 3680 5
= 3681 1
+ 5 2196
spec 32 121 3506
+ 17 3153
= 3685 25
= 662 2199
spec 15 121 553
spec 3687 1 3688
refl 3585
law 3690
subst 3686 122 2196 3689 3691
+ 3680 1
+ 17 662
= 3693 3694
spec 3541 121 3542
spec 3695 1 3696
subst 3682 3585 3683 3692 3697
subst 3682 3683 3674 3684 3698
= 3676 13
spec 3687 5 3688
refl 3675
law 3702
subst 3700 2718 3182 3701 3703
subst 3678 3679 3674 3699 3704
subst 3677 3675 3674 3705 3703
+ 121 13
+ 217 3563
= 3708 1
+ 5 3666
= 3710 8
refl 3553
law 3712
subst 3711 2718 3182 3701 3713
all 3523
spec 34 121 553
spec 3715 1 3716
spec 2732 5 3717
subst 3709 3553 3674 3714 3718
= 3662 662
refl 3584
law 3721
subst 3720 8 13 2991 3722
subst 3663 3707 3674 3719 3723
subst 3663 3674 3675 3706 3724
subst 3664 2718 106 3673 3725
subst 3663 107 17 3169 3726
mp 3660 3661 3727
intro 3728
mp 2069 553 3729
intro 3730
gen 3731
mp 110 553 3732
intro 3733
dne 3734
mp 3659 553 3735
intro 3736
gen 3737
mp 110 553 3738
intro 3739
dne 3740
intro 3741
intro 3742
gen 3743
gen 3744
gen 3745
mp 120 3655 3746
intro 3747
= 1391 1
spec 100 0 553
= 998 1
subst 3751 5 1 553 1395
mp 3749 3750 3752
intro 3753
intro 3754
gen 3755
gen 3756
mp 105 3748 3757
intro 3758
= 1237 178
spec 94 51 553
subst 351 178 201 2757 2940
subst 2743 201 178 3762 2741
mp 3760 3761 3763
intro 3764
gen 3765
mp 97 3759 3766
intro 3767
spec 89 1 553
spec 3 1 553
mp 3 3769 3770
intro 3771
gen 3772
mp 92 3768 3773
intro 3774
= 1410 1
spec 84 0 553
mp 3776 3777 2747
intro 3778
gen 3779
mp 87 3775 3780
intro 3781
* 469 5
= 3783 1
* 1 18
* 5 469
= 3786 1
+ 3283 64
+ 3144 3188
= 3789 1
+ 70 64
+ 142 3188
+ 142 1
= 3792 3793
spec 66 1 553
spec 65 5 3795
refl 3791
law 3797
subst 3794 64 59 3796 3798
+ 1 3188
= 3789 3800
spec 65 17 3795
refl 3788
law 3803
subst 3801 3283 70 3802 3804
subst 3790 3791 77 3799 3805
* 5 107
+ 3144 59
= 3807 3808
spec 74 1 553
spec 73 17 3810
spec 3809 5 3811
subst 3787 3788 77 3806 3812
* 469 1
* 1 469
= 3814 3815
spec 66 18 553
spec 3816 1 3817
subst 3784 3785 77 3813 3818
gen 3819
gen 3820
gen 3821
mp 81 3782 3822
intro 3823
* 17 2964
* 17 178
+ 69 3826
= 3825 3827
imp 72 3828
all 3829
* 5 1410
+ 59 1703
= 3831 3832
ind 72
* 17 1391
= 3835 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3839 3840
= 1 1707
refl 1703
law 3843
subst 3842 1703 0 1715 3844
refl 3838
law 3846
subst 3841 0 1703 3845 3847
= 1 3839
add0 59
law 3850
subst 3849 3838 59 3851 3847
subst 3837 3838 3832 3848 3852
= 3835 70
refl 3831
law 3855
subst 3854 1410 1 2747 3856
subst 3836 59 3832 3853 3857
mp 3833 3834 3858
* 106 2976
= 3860 1
* 17 9
s 18
* 106 3863
= 3864 1
+ 68 17
* 106 18
+ 3867 106
= 3868 1
+ 71 17
* 106 17
+ 3871 142
+ 3872 106
= 3873 1
+ 70 17
+ 69 3875
+ 142 106
+ 3871 3877
+ 3871 1
= 3878 3879
* 106 6
= 1 3881
mulS 17 1
law 3883
refl 3826
law 3885
subst 3882 3826 3875 3884 3886
refl 3876
law 3888
subst 3880 3875 3826 3887 3889
+ 3872 1
+ 3871 3793
= 3891 3892
+ 244 5
+ 3894 1
+ 244 8
= 3895 3896
all 3897
spec 23 69 553
spec 3898 70 3899
spec 3893 17 3900
subst 3874 3876 3827 3890 3901
= 3868 993
refl 3866
law 3904
subst 3903 68 71 553 3905
subst 3869 3870 3827 3902 3906
mulS 17 8
law 3908
subst 3865 3866 3827 3907 3909
= 3860 284
addS 5 1
law 3912
refl 3825
law 3914
subst 3911 2964 9 3913 3915
subst 3861 3862 3827 3910 3916
intro 3917
gen 3918
mp 3830 3859 3919
gen 3920
gen 3921
mp 75 3824 3922
intro 3923
* 5 178
* 178 5
= 3925 3926
imp 65 3927
all 3928
= 1583 48
ind 65
= 1703 1
* 0 5
= 1 3933
spec 49 1 553
refl 48
law 3936
subst 3934 48 0 3935 3937
mul0 1
law 3939
subst 3932 0 48 3938 3940
mp 3930 3931 3941
* 17 6
= 3943 1
+ 59 5
+ 69 17
= 3946 1
+ 64 5
* 6 17
= 1 3949
spec 62 1 553
spec 61 5 3951
refl 3926
law 3953
subst 3950 3926 3948 3952 3954
= 3946 42
refl 3945
law 3957
subst 3956 59 64 553 3958
subst 3947 3948 3926 3955 3959
mulS 5 1
law 3961
subst 3944 3945 3926 3960 3962
intro 3963
gen 3964
mp 3929 3942 3965
gen 3966
mp 67 3924 3967
intro 3968
* 6 178
+ 3925 178
= 3970 3971
imp 61 3972
all 3973
* 178 0
+ 1583 0
= 3975 3976
ind 61
* 6 0
= 3979 1
= 1 1704
add0 1583
law 3982
refl 3976
law 3984
subst 3981 3976 1583 3983 3985
= 1 1703
refl 1583
law 3988
subst 3987 1583 0 3940 3989
subst 1931 1583 3976 3986 3990
mul0 178
law 3992
subst 3980 0 3976 3991 3993
mp 3977 3978 3994
* 153 6
= 3996 1
+ 58 6
+ 2099 153
= 3999 1
+ 60 6
+ 69 5
+ 4002 153
= 4003 1
+ 60 5
s 4005
+ 4002 17
s 4007
= 4008 1
+ 3945 1
s 4010
+ 3946 5
s 4012
= 4013 1
+ 3945 178
+ 3946 6
= 4016 2966
= 1 3943
refl 3925
law 4019
subst 4018 3925 3945 3962 4020
refl 4015
law 4022
subst 4017 3945 3925 4021 4023
= 1 4016
addS 3945 1
law 4026
subst 4025 4015 4011 4027 4023
subst 4014 4015 3971 4024 4028
= 4008 178
+ 4002 1
+ 3840 5
= 4031 4032
+ 3871 5
+ 4034 1
+ 3879 5
= 4035 4036
all 4037
spec 29 59 553
spec 4038 1 4039
spec 4033 5 4040
refl 4006
law 4042
subst 4030 4005 4010 4041 4043
subst 4009 4011 3971 4029 4044
addS 60 5
law 4046
subst 4004 4006 3971 4045 4047
= 3999 1577
refl 3998
law 4050
subst 4049 58 60 553 4051
subst 4000 4001 3971 4048 4052
mulS 6 1
law 4054
subst 3997 3998 3971 4053 4055
intro 4056
gen 4057
mp 3974 3995 4058
gen 4059
mp 63 3969 4060
intro 4061
* 51 178
= 4063 178
imp 56 4064
all 4065
* 51 0
= 4067 0
ind 56
mul0 51
law 4070
mp 4068 4069 4071
* 51 6
= 4073 1
+ 55 51
* 51 5
+ 4076 51
= 4077 1
+ 55 0
s 4079
+ 4076 0
s 4081
= 4082 1
s 55
s 4076
= 4085 178
refl 4084
law 4087
subst 4086 55 1 553 4088
= 4082 178
add0 55
law 4091
refl 4080
law 4093
subst 4090 4079 55 4092 4094
subst 4083 4084 178 4089 4095
addS 55 0
law 4097
subst 4078 4080 178 4096 4098
mulS 51 1
law 4100
subst 4074 4075 178 4099 4101
intro 4102
gen 4103
mp 4066 4072 4104
mp 57 4062 4105
intro 4106
= 1417 1
+ 1583 1
+ 1703 5
= 4110 1
= 4110 13
refl 4109
law 4113
subst 4112 1583 0 3940 4114
subst 4111 2 1 3770 4115
mulS 1 0
law 4117
subst 4108 4109 1 4116 4118
gen 4119
mp 54 4107 4120
intro 4121
* 0 178
= 4123 0
imp 49 4124
all 4125
* 0 0
= 4127 0
ind 49
mul0 0
law 4130
mp 4128 4129 4131
* 0 6
= 4133 1
+ 48 0
+ 3933 0
= 4136 1
add0 48
law 4138
subst 4137 48 0 553 4139
mulS 0 1
law 4141
subst 4134 4135 0 4140 4142
intro 4143
gen 4144
mp 4126 4132 4145
mp 50 4122 4146
intro 4147
= 107 25
imp 4149 1743
= 122 8
imp 4151 1824
all 4152
spec 40 17 553
spec 4153 5 4154
spec 4150 1 4155
= 129 1
= 3054 1
spec 14 5 2740
subst 4158 13 8 4159 553
subst 4157 42 8 4160 3094
mp 36 4156 4161
intro 4162
gen 4163
gen 4164
gen 4165
mp 47 4148 4166
intro 4167
+ 17 178
= 4169 2964
imp 4170 37
imp 38 4171
all 4172
= 1391 1410
imp 4174 98
ind 38
subst 3751 1410 1 2747 553
subst 261 1391 1 4177 2983
intro 4178
mp 4175 4176 4179
= 3049 9
inj 25 8
law 4182
+ 106 6
= 4184 1
subst 4185 2964 9 3913 553
= 1 4184
addS 17 1
law 4188
refl 4169
law 4190
subst 4187 4169 3049 4189 4191
subst 3052 4169 9 4186 4192
mp 4181 4183 4193
mp 36 553 4194
intro 4195
intro 4196
gen 4197
mp 4173 4180 4198
gen 4199
gen 4200
mp 41 4168 4201
intro 4202
+ 106 18
= 4204 1
+ 469 5
= 4206 1
+ 3563 1
+ 17 106
+ 4209 1
+ 17 107
= 4210 4211
spec 3541 17 3542
spec 4212 1 4213
= 4206 13
spec 994 5 995
refl 19
law 4217
subst 4215 18 3563 4216 4218
subst 4207 4208 31 4214 4219
= 1 4206
+ 469 1
+ 106 25
= 4222 4223
= 3675 3584
all 4225
spec 23 17 553
spec 4226 5 4227
spec 4224 1 4228
subst 4221 19 20 4229 4218
subst 4205 19 31 4220 4230
gen 4231
gen 4232
gen 4233
mp 35 4203 4234
intro 4235
+ 17 13
+ 129 17
= 1 4238
spec 4226 1 4227
spec 3540 5 4240
refl 26
law 4242
subst 4239 26 4237 4241 4243
= 4204 107
refl 20
law 4246
subst 4245 8 13 2991 4247
subst 4205 4237 26 4244 4248
subst 4207 20 26 4249 4229
gen 4250
gen 4251
gen 4252
mp 30 4236 4253
intro 4254
+ 18 178
+ 17 2964
= 4256 4257
imp 21 4258
all 4259
+ 8 0
+ 5 1410
= 4261 4262
ind 21
+ 18 0
= 4265 1
= 18 25
= 1 1391
refl 1410
law 4269
subst 4268 1410 1 2747 4270
refl 8
law 4272
subst 4267 1 1410 4271 4273
add0 8
law 4275
subst 4266 8 4262 4274 4276
mp 4263 4264 4277
+ 469 6
= 4279 1
s 19
s 4206
= 4282 1
s 20
s 4204
= 4285 1
+ 17 9
+ 106 3863
= 4288 107
= 1 2976
subst 4290 2964 9 3913 3022
refl 4287
law 4292
subst 4289 9 2964 4291 4293
= 1 4288
addS 17 8
law 4296
subst 4295 4287 4284 4297 4293
subst 4286 4287 4257 4294 4298
= 4282 178
refl 4281
law 4301
subst 4300 19 20 553 4302
subst 4283 4284 4257 4299 4303
addS 18 1
law 4305
subst 4280 4281 4257 4304 4306
intro 4307
gen 4308
mp 4260 4278 4309
gen 4310
gen 4311
mp 24 4255 4312
intro 4313
+ 178 5
= 2964 4315
imp 14 4316
all 4317
= 1410 2
ind 14
+ 0 5
= 1 4321
refl 2
law 4323
subst 4322 2 1 3770 4324
subst 3749 1 2 4325 2747
mp 4319 4320 4326
= 3863 1
s 13
+ 6 17
= 1 4330
spec 11 1 553
spec 10 5 4332
refl 4315
law 4334
subst 4331 4315 4329 4333 4335
= 3863 178
refl 9
law 4338
subst 4337 8 13 553 4339
subst 4328 4329 4315 4336 4340
subst 2977 9 4315 4341 3913
intro 4342
gen 4343
mp 4318 4327 4344
gen 4345
mp 16 4314 4346
intro 4347
+ 6 178
s 2964
= 4349 4350
imp 10 4351
all 4352
+ 178 0
= 4354 2744
ind 10
+ 6 0
= 4357 1
subst 2918 1 1410 4271 2940
add0 178
law 4360
subst 4358 178 2744 4359 4361
mp 4355 4356 4362
+ 153 6
= 4364 1
s 7
s 2978
= 4367 1
s 9
s 3863
= 4370 178
refl 4369
law 4372
subst 4371 9 2964 4291 4373
= 4367 178
refl 4366
law 4376
subst 4375 7 9 553 4377
subst 4368 4369 4350 4374 4378
addS 6 1
law 4380
subst 4365 4366 4350 4379 4381
intro 4382
gen 4383
mp 4353 4363 4384
gen 4385
mp 12 4348 4386
intro 4387
+ 0 178
= 4389 178
imp 3 4390
all 4391
= 1710 0
ind 3
mp 4393 4394 1712
= 1572 1
s 2
s 4321
= 4398 178
refl 4397
law 4400
subst 4399 2 1 553 4401
addS 0 1
law 4403
subst 4396 4397 178 4402 4404
intro 4405
gen 4406
mp 4392 4395 4407
mp 4 4388 4408"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = (Nat.succ n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ n0)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ n0) * n2) + n1) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = n0)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ n1))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n0) * n4) + n3) = (Nat.succ n2)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = n2)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (n3 = (Nat.succ n1)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = (Nat.succ n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ n0))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) ∧ (∃ n2 : Nat, ((((Nat.succ n0) * n2) + n1) = (Nat.succ n0))))))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = n0))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = n0)) → ((((n0 = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = (Nat.succ 0)))))) → ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n1 + n2)))))) → (n3 = (Nat.succ n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = 0))))) → (n1 = 0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0))) ∧ (∃ n4 : Nat, ((((Nat.succ n0) * n4) + n3) = (Nat.succ n2))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = n2))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → (n3 = (Nat.succ n1))))))))))))) :=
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
