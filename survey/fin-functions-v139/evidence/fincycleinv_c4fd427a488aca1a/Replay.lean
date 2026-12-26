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
imp 263 7
= 42 190
imp 265 7
all 266
imp 267 7
imp 195 156
= 206 5
imp 270 7
all 271
imp 272 7
imp 273 7
imp 204 274
imp 275 7
imp 200 276
imp 277 7
imp 269 278
imp 279 7
imp 268 280
= 219 4
imp 282 7
all 283
imp 284 7
= 2 0
imp 285 286
imp 287 7
imp 281 288
imp 289 7
= 0 13
imp 227 291
imp 290 292
all 293
all 294
all 295
all 296
s 2
= 11 298
imp 69 299
+ 79 11
= 301 14
imp 302 7
all 303
imp 304 7
imp 305 7
imp 74 306
imp 307 7
imp 74 308
imp 309 7
imp 300 310
imp 311 7
imp 78 312
= 3 13
imp 314 7
all 315
imp 316 7
= 11 2
imp 317 318
imp 319 7
imp 313 320
imp 321 7
imp 322 47
all 323
all 324
imp 195 239
+ 205 0
= 327 5
imp 328 7
all 329
imp 330 7
imp 331 7
imp 194 332
imp 333 7
imp 200 334
imp 335 7
imp 326 336
imp 337 7
imp 268 338
imp 285 232
imp 340 7
imp 339 341
imp 342 7
imp 194 47
imp 223 15
imp 345 7
imp 344 346
imp 347 7
= 4 0
imp 349 101
imp 349 7
imp 351 156
imp 352 7
imp 350 353
imp 354 7
imp 348 355
imp 343 356
all 357
all 358
all 359
all 360
imp 361 7
imp 325 362
imp 363 7
imp 364 7
imp 297 365
imp 366 7
imp 367 7
imp 264 368
imp 369 7"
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
+ 129 1
= 153 18
imp 154 83
all 155
imp 156 83
imp 157 111
all 158
all 159
all 160
s 17
+ 162 1
= 163 6
imp 164 83
all 165
imp 166 83
imp 102 167
all 168
all 169
= 7 5
imp 171 83
all 172
imp 173 83
imp 174 83
all 175
= 163 5
imp 177 83
all 178
imp 179 83
imp 98 83
imp 180 181
all 182
all 183
= 1 0
imp 185 83
s 1
= 5 187
imp 188 83
all 189
imp 190 83
imp 186 191
all 192
imp 102 83
= 8 17
imp 195 83
all 196
imp 197 83
imp 194 198
all 199
all 200
imp 181 180
imp 102 202
all 203
all 204
imp 198 98
imp 102 206
all 207
all 208
+ 51 1
= 210 5
imp 211 83
all 212
imp 213 83
imp 214 191
all 215
= 7 17
imp 217 83
all 218
imp 219 83
imp 194 220
all 221
all 222
s 121
+ 224 1
v n5
s 226
= 225 227
imp 228 83
all 229
imp 230 83
* 224 5
+ 232 106
= 233 226
* 224 1
+ 235 17
= 236 226
imp 237 198
imp 234 238
imp 231 239
all 240
all 241
all 242
all 243
all 244
all 245
s 106
+ 247 1
= 248 226
imp 249 83
all 250
imp 251 83
* 121 106
+ 253 17
= 254 226
imp 255 83
imp 252 256
imp 257 83
= 7 226
imp 259 83
all 260
imp 261 83
* 121 5
+ 263 1
= 264 226
imp 265 83
imp 262 266
imp 267 83
= 106 5
= 17 1
imp 270 83
imp 269 271
imp 272 83
imp 268 273
imp 258 274
all 275
all 276
all 277
all 278
all 279
all 280
= 17 0
= 5 106
imp 282 283
= 210 106
imp 285 83
all 286
imp 287 83
= 163 106
imp 289 83
all 290
imp 291 83
* 106 1
+ 293 17
= 294 121
imp 295 83
all 296
imp 297 83
imp 298 83
imp 292 299
imp 300 83
imp 288 301
imp 302 83
imp 284 303
imp 304 83
= 1 106
imp 282 306
= 7 106
imp 308 83
all 309
imp 310 83
+ 293 5
= 312 121
imp 313 83
all 314
imp 315 83
imp 316 83
imp 311 317
imp 318 83
imp 288 319
imp 320 83
imp 307 321
imp 322 83
imp 323 98
imp 305 324
all 325
all 326
all 327
all 328
= 5 0
imp 330 185
= 210 17
imp 332 83
all 333
imp 334 83
+ 70 5
= 336 0
imp 337 83
all 338
imp 339 83
imp 340 83
imp 220 341
imp 342 83
imp 335 343
imp 344 83
imp 331 345
imp 346 83
imp 347 185
all 348
all 349
imp 180 83
imp 351 198
all 352
all 353
= 210 6
imp 355 83
all 356
imp 357 83
all 358
imp 167 102
all 360
all 361
= 163 247
imp 363 83
all 364
imp 365 83
= 162 0
= 1 6
imp 367 368
= 210 247
imp 370 83
all 371
imp 372 83
= 7 247
imp 374 83
all 375
imp 376 83
* 247 1
+ 378 5
= 379 162
imp 380 83
all 381
imp 382 83
imp 383 83
imp 377 384
imp 385 83
imp 373 386
imp 387 83
imp 369 388
imp 389 83
imp 366 390
= 248 17
imp 392 83
all 393
imp 394 83
= 1 5
imp 395 396
imp 397 83
imp 391 398
imp 399 83
imp 400 397
all 401
all 402
all 403
imp 292 368
imp 400 405
all 406
all 407
all 408
= 163 162
imp 410 83
all 411
imp 412 83
= 6 0
imp 414 368
= 210 162
imp 416 83
all 417
imp 418 83
= 7 162
imp 420 83
all 421
imp 422 83
* 162 1
+ 424 5
= 425 162
imp 426 83
all 427
imp 428 83
imp 429 83
imp 423 430
imp 431 83
imp 419 432
imp 433 83
imp 415 434
imp 435 83
imp 413 436
= 163 17
imp 438 83
all 439
imp 440 83
imp 441 396
imp 442 83
imp 437 443
imp 444 83
imp 445 185
all 446
all 447
s 247
+ 449 1
= 450 121
imp 451 83
all 452
imp 453 83
= 106 0
= 5 51
imp 455 456
= 210 121
imp 458 83
all 459
imp 460 83
= 163 121
imp 462 83
all 463
imp 464 83
* 121 1
+ 466 17
= 467 51
imp 468 83
all 469
imp 470 83
imp 471 83
imp 465 472
imp 473 83
imp 461 474
imp 475 83
imp 457 476
imp 477 83
= 1 18
imp 455 479
= 7 121
imp 481 83
all 482
imp 483 83
+ 466 5
+ 106 17
= 485 486
imp 487 83
all 488
imp 489 83
imp 490 83
imp 484 491
imp 492 83
imp 461 493
imp 494 83
imp 480 495
imp 496 83
= 1 162
imp 497 498
imp 478 499
imp 454 500
all 501
all 502
all 503
all 504
= 163 224
imp 506 83
all 507
imp 508 83
= 247 0
imp 510 368
= 210 224
imp 512 83
all 513
imp 514 83
= 7 224
imp 516 83
all 517
imp 518 83
+ 235 5
= 520 162
imp 521 83
all 522
imp 523 83
imp 524 83
imp 519 525
imp 526 83
imp 515 527
imp 528 83
imp 511 529
imp 530 83
imp 509 531
= 225 17
imp 533 83
all 534
imp 535 83
imp 536 396
imp 537 83
imp 532 538
imp 539 83
= 248 121
imp 541 83
all 542
imp 543 83
= 5 17
imp 544 545
= 5 162
imp 126 547
imp 548 83
imp 546 549
imp 550 83
imp 551 498
imp 540 552
all 553
all 554
all 555
all 556
= 248 224
imp 558 83
all 559
imp 560 83
imp 510 498
= 520 247
imp 563 83
all 564
imp 565 83
imp 566 83
imp 519 567
imp 568 83
imp 515 569
imp 570 83
imp 562 571
imp 572 83
imp 561 573
= 225 106
imp 575 83
all 576
imp 577 83
= 1 17
imp 578 579
imp 580 83
imp 574 581
imp 582 83
imp 540 37
imp 583 584
all 585
all 586
all 587
all 588
= 0 187
imp 414 590
+ 424 0
= 592 6
imp 593 83
all 594
imp 595 83
imp 596 83
imp 419 597
imp 598 83
imp 419 599
imp 600 83
imp 591 601
imp 602 83
imp 423 603
= 0 1
imp 180 605
imp 606 83
imp 604 607
imp 608 83
imp 609 396
all 610
all 611
imp 510 547
= 236 247
imp 614 83
all 615
imp 616 83
imp 617 83
imp 509 618
imp 619 83
imp 515 620
imp 621 83
imp 613 622
imp 623 83
imp 561 624
imp 578 545
imp 626 83
imp 625 627
imp 628 83
imp 509 396
imp 536 368
imp 631 83
imp 630 632
imp 633 83
= 106 17
imp 635 185
imp 635 83
imp 637 498
imp 638 83
imp 636 639
imp 640 83
imp 634 641
imp 629 642
all 643
all 644
all 645
all 646
imp 647 83
imp 612 648
imp 649 83
imp 650 83
imp 589 651
imp 652 83
imp 557 83
imp 350 654
imp 655 83
imp 656 83
imp 505 657
imp 658 83
imp 659 83
imp 448 660
imp 661 83
imp 662 83
imp 409 663
imp 664 83
imp 665 83
imp 404 666
imp 667 83
hyp
mp 404 669 669
mp 409 669 669
mp 448 669 669
mp 505 669 669
mp 350 669 669
mp 557 674 669
intro 675
mp 656 673 676
intro 677
mp 659 672 678
intro 679
mp 662 671 680
intro 681
mp 665 670 682
intro 683
mp 668 669 684
mp 589 669 669
mp 612 669 669
mp 647 687 669
intro 688
mp 650 686 689
intro 690
mp 653 685 691
intro 692
intro 693
mp 630 669 669
intro 695
intro 696
mp 633 669 697
intro 698
dne 699
= 7 227
imp 701 83
all 702
imp 703 83
refl 5
law 705
subst 579 5 0 669 706
spec 358 106 669
subst 704 0 5 707 708
mp 509 700 709
subst 98 5 0 669 710
intro 711
= 225 224
imp 713 83
all 714
imp 715 83
= 5 247
imp 510 717
= 236 224
imp 719 83
all 720
imp 721 83
imp 722 83
imp 509 723
imp 724 83
imp 515 725
imp 726 83
imp 718 727
imp 728 83
imp 716 729
= 225 121
imp 731 83
all 732
imp 733 83
imp 734 283
imp 735 83
imp 730 736
imp 737 83
+ 227 1
= 739 227
imp 740 83
all 741
imp 742 83
= 224 0
= 1 224
imp 744 745
= 210 227
imp 747 83
all 748
imp 749 83
* 227 1
+ 751 5
= 752 227
imp 753 83
all 754
imp 755 83
imp 756 83
imp 704 757
imp 758 83
imp 750 759
imp 760 83
imp 746 761
imp 762 83
imp 743 763
= 739 226
imp 765 83
all 766
imp 767 83
= 1 121
imp 768 769
imp 770 83
imp 764 771
imp 772 83
imp 773 185
spec 447 106 669
spec 774 5 775
= 17 187
imp 744 777
= 248 227
imp 779 83
all 780
imp 781 83
+ 751 106
= 783 6
imp 784 83
all 785
imp 786 83
imp 787 83
imp 782 788
imp 789 83
imp 750 790
imp 791 83
imp 778 792
imp 793 83
imp 704 794
= 739 5
imp 796 83
all 797
imp 798 83
imp 799 270
imp 800 83
imp 795 801
imp 802 83
refl 106
law 804
subst 769 106 17 669 805
subst 803 17 106 806 669
mp 738 776 807
mp 330 712 808
intro 809
mp 636 669 810
imp 544 83
= 187 247
subst 579 5 17 669 706
refl 162
law 815
subst 813 17 5 814 816
mp 631 669 669
intro 818
intro 819
mp 633 669 820
intro 821
dne 822
subst 799 17 5 814 669
mp 536 823 824
subst 98 6 162 817 825
intro 826
= 1 247
imp 744 828
= 752 224
imp 830 83
all 831
imp 832 83
imp 833 83
imp 704 834
imp 835 83
imp 750 836
imp 837 83
imp 829 838
imp 839 83
imp 231 840
= 739 121
imp 842 83
all 843
imp 844 83
imp 845 306
imp 846 83
imp 841 847
imp 848 83
imp 849 846
v n6
s 851
= 163 852
imp 853 83
all 854
imp 855 83
= 227 0
imp 857 368
= 210 852
imp 859 83
all 860
imp 861 83
= 7 852
imp 863 83
all 864
imp 865 83
* 852 1
+ 867 5
= 868 162
imp 869 83
all 870
imp 871 83
imp 872 83
imp 866 873
imp 874 83
imp 862 875
imp 876 83
imp 858 877
imp 878 83
imp 856 879
+ 852 1
= 881 17
imp 882 83
all 883
imp 884 83
imp 885 396
imp 886 83
imp 880 887
imp 888 83
imp 889 886
all 890
spec 403 106 669
spec 891 17 892
spec 850 5 893
mp 629 894 669
mp 578 895 669
mp 545 827 896
intro 897
+ 226 1
= 899 5
imp 900 83
all 901
imp 902 83
= 121 1
imp 904 83
imp 905 799
imp 903 906
spec 204 106 669
spec 907 17 908
= 225 5
imp 910 83
all 911
imp 912 83
imp 913 83
= 8 121
imp 915 83
all 916
imp 917 83
imp 914 918
spec 353 17 669
spec 919 106 920
mp 812 921 669
mp 126 909 922
mp 637 923 669
mp 578 898 924
mp 498 669 925
intro 926
subst 579 5 162 669 706
s 224
+ 929 1
= 930 6
imp 931 83
all 932
imp 933 83
imp 913 934
spec 169 162 669
spec 935 106 936
mp 544 937 669
subst 704 162 5 928 938
mp 509 700 939
subst 98 5 162 669 940
intro 941
= 225 226
imp 943 83
all 944
imp 945 83
imp 946 828
imp 849 947
= 163 851
imp 949 83
all 950
imp 951 83
imp 952 368
imp 889 953
all 954
spec 408 106 669
spec 955 17 956
spec 948 5 957
mp 629 958 669
mp 544 959 669
mp 547 942 960
mp 498 669 961
intro 962
mp 812 927 963
intro 964
dne 965
intro 966
mp 638 811 967
intro 968
intro 969
intro 970
gen 971
gen 972
gen 973
gen 974
mp 647 694 975
intro 976
= 0 6
imp 414 978
= 592 162
imp 980 83
all 981
imp 982 83
imp 983 83
imp 419 984
imp 985 83
imp 419 986
imp 987 83
imp 979 988
imp 989 83
imp 413 990
= 0 5
imp 441 992
imp 993 83
imp 991 994
imp 995 83
= 248 247
imp 997 83
all 998
imp 999 83
imp 367 498
= 379 247
imp 1002 83
all 1003
imp 1004 83
imp 1005 83
imp 377 1006
imp 1007 83
imp 373 1008
imp 1009 83
imp 1001 1010
imp 1011 83
imp 1000 1012
= 248 106
imp 1014 83
all 1015
imp 1016 83
imp 1017 579
imp 1018 83
imp 1013 1019
imp 1020 83
imp 1021 545
imp 400 1022
imp 744 498
= 752 247
imp 1025 83
all 1026
imp 1027 83
imp 1028 83
imp 704 1029
imp 1030 83
imp 750 1031
imp 1032 83
imp 1024 1033
imp 1034 83
imp 782 1035
= 739 106
imp 1037 83
all 1038
imp 1039 83
imp 1040 579
imp 1041 83
imp 1036 1042
imp 1043 83
= 163 227
imp 1045 83
all 1046
imp 1047 83
imp 744 368
= 752 162
imp 1050 83
all 1051
imp 1052 83
imp 1053 83
imp 704 1054
imp 1055 83
imp 750 1056
imp 1057 83
imp 1049 1058
imp 1059 83
imp 1048 1060
= 739 17
imp 1062 83
all 1063
imp 1064 83
imp 1065 396
imp 1066 83
imp 1061 1067
imp 1068 83
imp 1069 37
imp 1044 1070
all 1071
all 1072
spec 588 5 669
spec 1073 1 1074
spec 586 5 1075
spec 1023 0 1076
mp 609 1077 669
refl 6
law 1079
subst 498 6 0 669 1080
intro 1081
mp 979 669 1082
mp 419 669 669
* 6 51
+ 1085 0
= 1086 6
spec 981 51 669
* 162 51
+ 1089 0
= 1090 1
+ 51 5
= 162 1
+ 5 51
= 25 42
spec 15 5 669
spec 1095 51 1096
+ 17 51
= 1 1098
= 1098 1
+ 5 0
s 1101
+ 17 0
s 1103
= 1104 187
add0 5
law 1106
refl 1102
law 1108
subst 1105 1101 5 1107 1109
addS 5 0
law 1111
subst 1100 1102 6 1110 1112
refl 1094
law 1114
subst 1099 1094 6 1113 1115
subst 1093 1094 1092 1097 1116
subst 498 6 1092 1117 1080
+ 1092 0
add0 1092
law 1120
+ 1 0
= 1090 1122
= 1089 1
* 1092 51
+ 51 17
* 1126 51
= 1127 1
* 51 51
* 5 51
+ 1129 1130
* 17 51
+ 1129 1132
= 1133 1
+ 51 1130
+ 51 1132
= 1136 210
spec 53 5 669
refl 1135
law 1139
subst 1137 1130 5 1138 1140
+ 1 1132
= 1133 1142
spec 56 51 669
refl 1131
law 1145
subst 1143 1129 51 1144 1146
subst 1134 1135 1092 1141 1147
* 1126 1
+ 55 70
= 1149 1150
* 1092 1
+ 55 59
= 1152 1153
all 1154
spec 80 51 669
spec 1155 5 1156
spec 1151 51 1157
subst 1128 1131 1092 1148 1158
= 1089 52
refl 1085
law 1161
subst 1160 6 1092 1117 1162
subst 1124 1125 1092 1159 1163
refl 1086
law 1165
subst 1123 1085 1092 1164 1166
subst 1091 1119 1092 1121 1167
subst 1091 1092 6 1118 1168
mp 1087 1088 1169
intro 1170
mp 983 1084 1171
intro 1172
intro 1173
mp 987 1083 1174
intro 1175
intro 1176
mp 991 669 1177
spec 175 5 669
mp 441 1179 669
intro 1180
dne 1181
intro 1182
mp 993 1178 1183
intro 1184
mp 996 1078 1185
intro 1186
gen 1187
gen 1188
mp 612 977 1189
intro 1190
= 17 106
imp 1192 83
imp 465 83
imp 283 83
= 106 1
imp 1044 1041
spec 891 5 892
spec 1197 1 1198
mp 540 1199 669
mp 536 1200 669
spec 850 1 893
mp 583 1202 669
mp 578 1203 669
refl 1
law 1205
subst 396 1 17 1204 1206
subst 1196 1 5 1201 1207
intro 1208
imp 269 83
= 122 17
imp 1211 83
all 1212
imp 1213 83
spec 907 5 908
= 248 5
imp 1216 83
all 1217
imp 1218 83
imp 1219 83
= 8 106
imp 1221 83
all 1222
imp 1223 83
imp 1220 1224
spec 353 5 669
spec 1225 106 1226
mp 1194 1227 669
mp 1214 1215 1228
subst 769 106 5 669 805
mp 283 669 1230
intro 1231
mp 1210 1229 1232
mp 536 1209 1233
mp 37 669 1234
intro 1235
= 0 17
imp 605 83
imp 214 1238
spec 183 0 669
spec 1239 17 1240
imp 799 214
imp 750 1242
imp 102 214
imp 335 1244
all 1245
spec 119 51 669
spec 1246 247 1247
spec 1243 17 1248
= 2 121
imp 1250 83
all 1251
imp 1252 83
imp 91 358
spec 169 0 669
spec 1254 106 1255
spec 91 106 669
mp 1253 1256 1257
mp 515 1249 1258
mp 578 1259 669
mp 288 1241 1260
imp 510 828
= 520 224
imp 1263 83
all 1264
imp 1265 83
imp 1266 83
imp 519 1267
imp 1268 83
imp 515 1269
imp 1270 83
imp 1262 1271
imp 1272 83
imp 716 1273
imp 734 306
imp 1275 83
imp 1274 1276
imp 1277 83
spec 774 1 775
imp 744 188
+ 751 17
= 1281 6
imp 1282 83
all 1283
imp 1284 83
imp 1285 83
imp 1048 1286
imp 1287 83
imp 750 1288
imp 1289 83
imp 1280 1290
imp 1291 83
imp 704 1292
imp 799 98
imp 1294 83
imp 1293 1295
imp 1296 83
subst 1297 5 106 669 669
mp 1278 1279 1298
subst 396 1 0 1299 1206
subst 605 1 17 1204 1300
mp 1237 1261 1301
intro 1302
dne 1303
mp 37 669 1304
intro 1305
mp 1195 1236 1306
intro 1307
dne 1308
mp 37 669 1309
intro 1310
spec 175 106 669
= 107 121
imp 1313 83
all 1314
imp 1315 83
= 122 5
imp 1317 83
all 1318
imp 1319 83
imp 1320 799
imp 845 1321
= 881 5
imp 1323 83
all 1324
imp 1325 83
imp 102 1326
imp 885 1327
all 1328
spec 119 247 669
spec 1329 17 1330
spec 1322 106 1331
mp 578 1332 669
= 8 226
imp 1334 83
all 1335
imp 1336 83
imp 252 498
imp 1044 1338
spec 955 5 956
spec 1339 1 1340
mp 540 1341 669
mp 465 1342 669
subst 396 1 6 1343 1206
subst 1093 1 17 1204 1344
subst 1337 6 17 1345 669
mp 1316 1333 1346
mp 734 1312 1347
intro 1348
dne 1349
mp 37 669 1350
intro 1351
mp 1194 1311 1352
intro 1353
dne 1354
intro 1355
mp 1192 669 806
intro 1357
mp 637 923 1358
mp 578 1356 1359
mp 37 669 1360
intro 1361
spec 1239 5 1240
spec 1243 5 1248
mp 515 1364 1258
mp 536 1365 669
mp 335 1363 1366
subst 1297 17 106 669 669
mp 1278 1279 1368
subst 396 1 0 1369 1206
subst 605 1 5 1201 1370
mp 992 1367 1371
intro 1372
dne 1373
intro 1374
mp 536 1375 1233
mp 37 669 1376
intro 1377
subst 579 5 106 669 706
subst 1196 106 5 1379 669
mp 37 669 1380
intro 1381
mp 1195 1378 1382
intro 1383
dne 1384
mp 37 669 1385
intro 1386
spec 1239 6 1240
spec 358 5 669
mp 419 1388 1389
subst 605 1 6 1343 1370
mp 978 1390 1391
intro 1392
dne 1393
mp 37 669 1394
intro 1395
mp 1194 1387 1396
intro 1397
dne 1398
mp 37 669 1399
intro 1400
mp 1193 1362 1401
intro 1402
dne 1403
mp 37 669 1404
intro 1405
= 25 121
imp 1407 83
all 1408
imp 1409 83
imp 115 799
imp 1040 1411
spec 1329 5 1330
spec 1412 106 1413
mp 536 1414 669
= 247 1
spec 948 1 957
mp 583 1417 669
mp 544 1418 669
subst 396 1 162 1419 1206
subst 1416 1 5 1201 1420
subst 1337 162 5 1421 669
mp 1410 1415 1422
mp 734 1312 1423
intro 1424
dne 1425
intro 1426
mp 536 1427 1233
mp 37 669 1428
intro 1429
= 0 162
spec 1239 162 1240
spec 358 17 669
mp 373 1432 1433
subst 605 1 162 1419 1300
mp 1431 1434 1435
intro 1436
dne 1437
mp 37 669 1438
intro 1439
mp 1195 1430 1440
intro 1441
dne 1442
mp 37 669 1443
intro 1444
= 25 106
imp 1446 83
all 1447
imp 1448 83
imp 918 1196
imp 1320 1450
spec 208 17 669
spec 1451 5 1452
= 248 162
imp 1454 83
all 1455
imp 1456 83
= 225 6
imp 1458 83
all 1459
imp 1460 83
imp 1461 1320
spec 361 17 669
spec 1462 5 1463
= 162 6
imp 1416 913
spec 104 162 669
spec 1466 6 1467
subst 1416 1 6 1343 1420
mp 1465 1468 1469
mp 1457 1464 1470
mp 111 1453 1471
= 248 6
imp 1473 83
all 1474
imp 1475 83
imp 1476 115
spec 361 5 669
spec 1477 17 1478
= 6 162
imp 1093 1219
spec 104 6 669
spec 1481 162 1482
subst 828 162 6 1469 816
mp 1480 1483 1484
mp 366 1479 1485
mp 1449 1472 1486
mp 37 669 1487
intro 1488
mp 1194 1445 1489
intro 1490
dne 1491
mp 37 669 1492
intro 1493
mp 812 1406 1494
intro 1495
dne 1496
intro 1497
intro 1498
gen 1499
gen 1500
gen 1501
gen 1502
mp 589 1191 1503
intro 1504
= 739 6
imp 1506 83
all 1507
imp 1508 83
imp 903 1509
spec 169 106 669
spec 1510 17 1511
mp 126 1512 669
subst 799 162 5 928 1513
mp 536 1200 1514
subst 98 5 162 669 1515
intro 1516
mp 548 669 669
intro 1518
intro 1519
mp 550 669 1520
intro 1521
dne 1522
mp 126 1523 669
mp 547 1517 1524
intro 1525
mp 126 1526 922
mp 498 669 1527
intro 1528
subst 1297 5 17 669 669
mp 583 1417 1530
mp 544 1531 669
intro 1532
mp 546 669 669
intro 1534
intro 1535
mp 550 669 1536
intro 1537
dne 1538
mp 544 1539 669
mp 545 1533 1540
mp 498 669 1541
intro 1542
mp 812 1529 1543
intro 1544
dne 1545
intro 1546
intro 1547
gen 1548
gen 1549
gen 1550
gen 1551
mp 557 1505 1552
intro 1553
imp 282 185
= 312 0
imp 1556 83
all 1557
imp 1558 83
imp 1559 83
imp 311 1560
imp 1561 83
imp 288 1562
imp 1563 83
imp 1555 1564
imp 1565 83
imp 1566 185
spec 349 5 669
spec 1567 1 1568
mp 347 1569 669
intro 1570
gen 1571
gen 1572
mp 350 1554 1573
intro 1574
= 162 162
imp 455 1576
+ 466 247
= 1578 247
imp 1579 83
all 1580
imp 1581 83
imp 1582 83
imp 454 1583
imp 1584 83
imp 461 1585
imp 1586 83
imp 1577 1587
imp 1588 83
imp 455 498
= 485 247
imp 1591 83
all 1592
imp 1593 83
imp 1594 83
imp 484 1595
imp 1596 83
imp 461 1597
imp 1598 83
imp 1590 1599
imp 1600 83
= 121 0
imp 1602 717
= 210 226
imp 1604 83
all 1605
imp 1606 83
= 163 226
imp 1608 83
all 1609
imp 1610 83
* 226 1
+ 1612 17
= 1613 224
imp 1614 83
all 1615
imp 1616 83
imp 1617 83
imp 1611 1618
imp 1619 83
imp 1607 1620
imp 1621 83
imp 1603 1622
imp 1623 83
imp 1602 828
+ 1612 5
= 1626 224
imp 1627 83
all 1628
imp 1629 83
imp 1630 83
imp 262 1631
imp 1632 83
imp 1607 1633
imp 1634 83
imp 1625 1635
imp 1636 83
imp 1637 98
imp 1624 1638
= 226 0
= 5 224
imp 1640 1641
= 210 851
imp 1643 83
all 1644
imp 1645 83
* 851 1
+ 1647 17
= 1648 227
imp 1649 83
all 1650
imp 1651 83
imp 1652 83
imp 952 1653
imp 1654 83
imp 1646 1655
imp 1656 83
imp 1642 1657
imp 1658 83
imp 1640 745
= 7 851
imp 1661 83
all 1662
imp 1663 83
+ 1647 5
= 1665 227
imp 1666 83
all 1667
imp 1668 83
imp 1669 83
imp 1664 1670
imp 1671 83
imp 1646 1672
imp 1673 83
imp 1660 1674
imp 1675 83
imp 1676 98
imp 1659 1677
all 1678
= 5 227
imp 282 1680
= 294 852
imp 1682 83
all 1683
imp 1684 83
imp 1685 83
imp 292 1686
imp 1687 83
imp 288 1688
imp 1689 83
imp 1681 1690
imp 1691 83
= 1 227
imp 282 1693
= 312 852
imp 1695 83
all 1696
imp 1697 83
imp 1698 83
imp 311 1699
imp 1700 83
imp 288 1701
imp 1702 83
imp 1694 1703
imp 1704 83
imp 1705 98
imp 1692 1706
all 1707
all 1708
spec 328 162 669
spec 1709 106 1710
spec 1679 1 1711
spec 1639 162 1712
imp 1602 98
= 1613 5
imp 1715 83
all 1716
imp 1717 83
imp 1718 83
imp 1611 1719
imp 1720 83
imp 1607 1721
imp 1722 83
imp 1714 1723
imp 1724 83
= 486 1
+ 106 51
= 1727 1
+ 1 106
= 107 1729
spec 15 17 669
spec 1730 51 1731
= 1 1727
+ 106 0
s 1734
= 1735 187
add0 17
law 1737
refl 1104
law 1739
subst 1736 1103 17 1738 1740
addS 17 0
law 1742
subst 1728 1104 162 1741 1743
refl 1098
law 1745
subst 1733 1098 162 1744 1746
subst 1416 1098 1126 1732 1747
subst 828 162 1126 1748 816
subst 1728 1126 162 1749 1732
= 107 1727
subst 579 5 51 669 706
subst 1751 51 5 1752 1746
subst 1726 1098 162 1750 1753
subst 1725 18 162 1754 669
mp 1601 1713 1755
intro 816
mp 1577 669 1757
mp 454 669 669
* 106 0
+ 1760 162
= 1761 162
spec 1580 0 669
* 121 0
+ 1764 247
= 1765 1
+ 0 1126
spec 3 1126 669
+ 0 162
+ 0 247
= 1770 2
refl 1769
law 1772
subst 1771 162 1126 1748 1773
+ 1 247
= 1765 1775
mul0 106
law 1777
refl 1761
law 1779
subst 1776 1760 0 1778 1780
subst 1766 1769 1767 1774 1781
subst 1766 1767 1126 1768 1782
subst 1766 1126 162 1749 1783
mp 1762 1763 1784
intro 1785
mp 1582 1759 1786
intro 1787
intro 1788
mp 1586 1758 1789
intro 1790
mp 1589 1756 1791
intro 1792
= 51 51
imp 455 1794
s 51
+ 1796 1
= 1797 121
imp 1798 83
all 1799
imp 1800 83
+ 466 51
= 1802 51
imp 1803 83
all 1804
imp 1805 83
imp 1806 83
imp 1801 1807
imp 1808 83
imp 461 1809
imp 1810 83
imp 1795 1811
imp 1812 83
= 17 51
imp 1602 1814
+ 1612 106
= 1816 51
imp 1817 83
all 1818
imp 1819 83
imp 1820 83
imp 252 1821
imp 1822 83
imp 1607 1823
imp 1824 83
imp 1815 1825
imp 1826 83
= 1 51
imp 1602 1828
= 1626 51
imp 1830 83
all 1831
imp 1832 83
imp 1833 83
imp 262 1834
imp 1835 83
imp 1607 1836
imp 1837 83
imp 1829 1838
imp 1839 83
imp 1840 270
imp 1827 1841
imp 1640 456
= 1648 51
imp 1844 83
all 1845
imp 1846 83
imp 1847 83
imp 952 1848
imp 1849 83
imp 1646 1850
imp 1851 83
imp 1843 1852
imp 1853 83
imp 1640 1828
= 1665 51
imp 1856 83
all 1857
imp 1858 83
imp 1859 83
imp 1664 1860
imp 1861 83
imp 1646 1862
imp 1863 83
imp 1855 1864
imp 1865 83
imp 1866 98
imp 1854 1867
all 1868
imp 282 456
= 294 51
imp 1871 83
all 1872
imp 1873 83
imp 1874 83
imp 292 1875
imp 1876 83
imp 288 1877
imp 1878 83
imp 1870 1879
imp 1880 83
imp 282 1828
= 312 51
imp 1883 83
all 1884
imp 1885 83
imp 1886 83
imp 311 1887
imp 1888 83
imp 288 1889
imp 1890 83
imp 1882 1891
imp 1892 83
imp 1893 98
imp 1881 1894
all 1895
all 1896
spec 328 51 669
spec 1897 106 1898
spec 1869 5 1899
spec 1842 51 1900
mp 478 1901 669
refl 51
law 1903
intro 1904
mp 1795 669 1905
= 1797 449
imp 1907 83
all 1908
imp 1909 83
= 1797 929
imp 1911 83
all 1912
imp 1913 83
= 930 5
imp 1915 83
all 1916
imp 1917 83
= 1797 5
imp 1919 83
all 1920
imp 1921 83
imp 1918 1922
imp 1914 1923
= 1797 17
imp 1925 83
all 1926
imp 1927 83
imp 102 1922
imp 1928 1929
all 1930
s 162
spec 119 1796 669
spec 1931 1932 1933
spec 1924 106 1934
= 1797 6
imp 1936 83
all 1937
imp 1938 83
imp 214 1939
spec 169 51 669
spec 1940 162 1941
= 2 106
imp 1943 83
all 1944
imp 1945 83
spec 1254 17 1255
spec 91 17 669
mp 1946 1947 1948
mp 373 1942 1949
mp 1910 1935 1950
mp 454 1951 669
mp 1801 669 1952
+ 1760 51
= 1954 51
spec 1804 0 669
+ 1764 51
= 1957 1
+ 0 51
spec 3 51 669
+ 1 51
= 1957 1961
refl 1954
law 1963
subst 1962 1760 0 1778 1964
subst 1958 1959 51 1960 1965
mp 1955 1956 1966
intro 1967
mp 1806 1953 1968
intro 1969
intro 1970
mp 1810 1906 1971
intro 1972
mp 1813 1902 1973
mp 456 1793 1974
intro 1975
intro 1976
intro 1977
gen 1978
gen 1979
gen 1980
gen 1981
mp 505 1575 1982
intro 1983
imp 367 547
+ 378 17
= 1986 247
imp 1987 83
all 1988
imp 1989 83
imp 1990 83
imp 366 1991
imp 1992 83
imp 373 1993
imp 1994 83
imp 1985 1995
imp 1996 83
imp 1012 98
imp 1997 1998
imp 1273 98
imp 729 2000
all 2001
imp 282 1641
= 294 227
imp 2004 83
all 2005
imp 2006 83
imp 2007 83
imp 292 2008
imp 2009 83
imp 288 2010
imp 2011 83
imp 2003 2012
imp 2013 83
imp 282 745
= 312 227
imp 2016 83
all 2017
imp 2018 83
imp 2019 83
imp 311 2020
imp 2021 83
imp 288 2022
imp 2023 83
imp 2015 2024
imp 2025 83
imp 2026 98
imp 2014 2027
all 2028
all 2029
spec 328 6 669
spec 2030 6 2031
spec 2002 1 2032
spec 1999 0 2033
mp 437 669 669
intro 2035
intro 2036
mp 444 669 2037
intro 2038
dne 2039
spec 86 6 669
mp 413 2040 2041
mp 436 2034 2042
mp 990 2043 1176
intro 2044
gen 2045
gen 2046
mp 448 1984 2047
intro 2048
= 6 6
imp 367 2050
+ 1932 1
= 2052 247
imp 2053 83
all 2054
imp 2055 83
+ 378 162
= 2057 162
imp 2058 83
all 2059
imp 2060 83
imp 2061 83
imp 2056 2062
imp 2063 83
imp 373 2064
imp 2065 83
imp 2051 2066
imp 2067 83
imp 573 98
imp 624 2069
imp 744 717
= 1281 224
imp 2072 83
all 2073
imp 2074 83
imp 2075 83
imp 1048 2076
imp 2077 83
imp 750 2078
imp 2079 83
imp 2071 2080
imp 2081 83
imp 840 98
imp 2082 2083
all 2084
spec 2030 162 2031
spec 2085 1 2086
spec 2070 6 2087
mp 391 669 669
intro 2089
intro 2090
mp 399 669 2091
intro 2092
dne 2093
= 107 247
imp 2095 83
all 2096
imp 2097 83
imp 1320 1219
imp 544 2099
imp 102 913
imp 536 2101
all 2102
spec 119 6 669
spec 2103 17 2104
spec 2100 162 2105
mp 292 2106 669
spec 96 17 669
mp 2098 2107 2108
mp 366 2094 2109
mp 390 2088 2110
intro 1080
mp 2051 669 2112
= 450 6
imp 2114 83
all 2115
imp 2116 83
imp 1219 2117
spec 169 6 669
spec 2118 17 2119
mp 292 2120 669
mp 2056 669 2121
* 162 0
+ 2123 6
= 2124 6
spec 2059 0 669
* 247 0
+ 2127 162
= 2128 1
+ 0 1092
spec 3 1092 669
+ 0 6
= 1769 2
refl 2132
law 2134
subst 2133 6 1092 1117 2135
+ 1 162
= 2128 2137
= 2127 1
* 1126 0
mul0 1126
law 2141
* 1 0
= 2127 2143
refl 2123
law 2145
subst 2144 162 1126 1748 2146
subst 2139 2140 0 2142 2147
refl 2124
law 2149
subst 2138 2123 0 2148 2150
subst 2129 2132 2130 2136 2151
subst 2129 2130 1092 2131 2152
subst 2129 1092 6 1118 2153
mp 2125 2126 2154
intro 2155
mp 2061 2122 2156
intro 2157
intro 2158
mp 2065 2113 2159
intro 2160
mp 2068 2111 2161
intro 2162
intro 2163
gen 2164
gen 2165
gen 2166
mp 409 2049 2167
intro 2168
mp 397 669 669
intro 2170
intro 2171
mp 399 669 2172
intro 2173
dne 2174
mp 395 2175 669
intro 2176
intro 2177
gen 2178
gen 2179
gen 2180
mp 404 2169 2181
intro 2182
+ 1098 1
= 2184 1094
imp 2185 83
all 2186
imp 2187 83
+ 121 5
+ 2189 1
= 2190 18
imp 2191 83
all 2192
imp 2193 83
imp 2194 1214
all 2195
spec 160 5 669
spec 2196 1 2197
spec 158 51 2198
= 163 1094
imp 2200 83
all 2201
imp 2202 83
= 2184 162
imp 2204 83
all 2205
imp 2206 83
+ 1727 1
= 2208 247
imp 2209 83
all 2210
imp 2211 83
= 2208 5
imp 2213 83
all 2214
imp 2215 83
imp 1219 2216
imp 2212 2217
+ 121 51
+ 2219 1
= 2220 17
imp 2221 83
all 2222
imp 2223 83
= 2220 5
imp 2225 83
all 2226
imp 2227 83
imp 102 2228
imp 2224 2229
all 2230
spec 119 1094 669
spec 2231 6 2232
spec 2218 1961 2233
= 1094 6
imp 1100 2216
spec 104 1094 669
spec 2236 6 2237
subst 1100 1092 6 1118 1097
mp 2235 2238 2239
mp 2207 2234 2240
= 7 1094
imp 2242 83
all 2243
imp 2244 83
imp 180 1219
imp 1457 2246
spec 2103 187 2104
spec 2247 1961 2248
mp 167 2249 669
= 187 1961
= 6 1
imp 2252 180
spec 104 187 669
spec 2253 1961 2254
= 1 1094
spec 15 1 669
spec 14 51 2257
refl 1961
law 2259
subst 2256 1961 210 2258 2260
= 1094 1
s 1122
= 1102 187
add0 1
law 2265
refl 2263
law 2267
subst 2264 1122 1 2266 2268
addS 1 0
law 2270
subst 2262 2263 187 2269 2271
subst 2256 1961 187 2272 2260
subst 2252 1961 210 2258 2273
subst 2252 210 1961 2261 2274
mp 2251 2255 2275
mp 2245 2250 2276
mp 2203 2241 2277
mp 2188 2199 2278
intro 2279
gen 2280
gen 2281
mp 362 2183 2282
intro 2283
spec 1254 1 1255
spec 91 1 669
mp 91 2285 2286
gen 2287
mp 359 2284 2288
intro 2289
imp 198 83
spec 222 1 669
spec 221 5 2292
mp 2291 2293 669
mp 180 669 2294
intro 2295
dne 2296
intro 2297
gen 2298
gen 2299
mp 354 2290 2300
intro 2301
= 0 0
imp 330 2303
+ 70 0
= 2305 0
imp 2306 83
all 2307
imp 2308 83
imp 2309 83
imp 335 2310
imp 2311 83
imp 335 2312
imp 2313 83
imp 2304 2314
imp 2315 83
imp 282 330
= 294 0
imp 2318 83
all 2319
imp 2320 83
imp 2321 83
imp 292 2322
imp 2323 83
imp 288 2324
imp 2325 83
imp 2317 2326
imp 2327 83
imp 1566 98
imp 2328 2329
imp 455 330
= 467 0
imp 2332 83
all 2333
imp 2334 83
imp 2335 83
imp 465 2336
imp 2337 83
imp 461 2338
imp 2339 83
imp 2331 2340
imp 2341 83
imp 455 185
= 485 0
imp 2344 83
all 2345
imp 2346 83
imp 2347 83
imp 484 2348
imp 2349 83
imp 461 2350
imp 2351 83
imp 2343 2352
imp 2353 83
imp 2354 98
imp 2342 2355
all 2356
all 2330
all 2358
spec 328 0 669
spec 2359 5 2360
spec 2357 1 2361
spec 2330 0 2362
mp 347 2363 669
refl 0
law 2365
intro 2366
mp 2304 669 2367
mp 335 669 669
* 5 0
+ 2370 0
= 2371 0
spec 2307 0 669
* 17 0
+ 2374 0
= 2375 1
+ 0 0
add0 0
law 2378
= 2375 1122
mul0 5
law 2381
refl 2371
law 2383
subst 2380 2370 0 2382 2384
subst 2376 2377 0 2379 2385
mp 2372 2373 2386
intro 2387
mp 2309 2369 2388
intro 2389
intro 2390
mp 2313 2368 2391
intro 2392
mp 2316 2364 2393
intro 2394
gen 2395
gen 2396
mp 350 2302 2397
intro 2398
imp 282 83
imp 544 296
imp 2401 83
= 467 226
imp 2403 83
all 2404
imp 2405 83
imp 2406 83
imp 465 2407
imp 2408 83
imp 252 2404
imp 2410 83
imp 98 637
+ 263 106
= 2413 226
imp 2414 83
imp 946 2415
imp 2416 83
= 739 851
imp 2418 83
all 2419
imp 2420 83
* 226 17
+ 2422 121
= 2423 851
imp 2424 83
imp 2421 2425
imp 2426 83
* 226 5
+ 2428 1
= 2429 851
imp 2430 83
imp 1664 2431
imp 2432 83
imp 37 905
imp 2434 83
imp 2433 2435
imp 2427 2436
v n7
= 881 2438
imp 2439 83
all 2440
imp 2441 83
* 851 106
+ 2443 226
= 2444 2438
imp 2445 83
imp 2442 2446
imp 2447 83
= 7 2438
imp 2449 83
all 2450
imp 2451 83
* 851 5
+ 2453 1
= 2454 2438
imp 2455 83
imp 2452 2456
imp 2457 83
= 226 1
imp 2459 83
imp 269 2460
imp 2461 83
imp 2458 2462
imp 2448 2463
all 2464
v n8
= 248 2466
imp 2467 83
all 2468
imp 2469 83
* 2438 121
+ 2471 17
= 2472 2466
imp 2473 83
imp 2470 2474
imp 2475 83
= 7 2466
imp 2477 83
all 2478
imp 2479 83
* 2438 5
+ 2481 1
= 2482 2466
imp 2483 83
imp 2480 2484
imp 2485 83
= 121 5
imp 2487 271
imp 2488 83
imp 2486 2489
imp 2476 2490
all 2491
all 2492
v n9
= 248 2494
imp 2495 83
all 2496
imp 2497 83
* 2466 106
+ 2499 17
= 2500 2494
imp 2501 83
imp 2498 2502
imp 2503 83
= 7 2494
imp 2505 83
all 2506
imp 2507 83
* 2466 5
+ 2509 1
= 2510 2494
imp 2511 83
imp 2508 2512
imp 2513 83
imp 2514 273
imp 2504 2515
all 2516
all 2517
all 2518
v n10
= 254 2520
imp 2521 83
imp 252 2522
imp 2523 83
= 264 2520
imp 2525 83
imp 262 2526
imp 2527 83
imp 2528 273
imp 2524 2529
all 2530
all 2531
all 2532
all 2533
spec 280 226 669
spec 2534 121 2535
spec 2519 5 2536
spec 2493 106 2537
spec 2465 1 2538
spec 2437 17 2539
mp 2417 2540 669
mp 2411 2541 669
mp 635 669 669
intro 2543
intro 2544
mp 2412 2542 2545
intro 2546
dne 2547
intro 2548
mp 252 669 669
mp 2403 2550 669
intro 2551
mp 2411 2549 2552
mp 635 669 2553
intro 2554
gen 2555
mp 2405 669 2556
intro 2557
dne 2558
intro 2559
mp 2406 669 669
intro 2561
intro 2562
mp 2408 669 2563
intro 2564
dne 2565
mp 2406 2560 2566
intro 2567
mp 465 669 669
intro 2569
intro 2570
mp 2408 669 2571
intro 2572
dne 2573
mp 465 2568 2574
intro 2575
= 5 121
imp 455 2577
imp 461 2409
imp 2579 83
imp 2578 2580
mp 2579 669 669
intro 2582
intro 2583
mp 2581 669 2584
intro 2585
dne 2586
= 0 106
imp 2588 83
imp 1238 214
imp 91 2590
spec 204 0 669
spec 2591 106 2592
mp 1253 2593 1257
subst 185 0 106 669 2366
mp 455 669 2595
intro 2596
mp 2589 2594 2597
mp 461 2587 2598
mp 2409 2576 2599
intro 2600
mp 544 669 669
mp 295 2602 669
intro 2603
mp 2402 2601 2604
mp 37 669 2605
intro 2606
gen 2607
mp 297 669 2608
intro 2609
dne 2610
intro 2611
mp 298 669 669
intro 2613
intro 2614
mp 300 669 2615
intro 2616
dne 2617
mp 298 2612 2618
intro 2619
mp 292 669 669
intro 2621
intro 2622
mp 300 669 2623
intro 2624
dne 2625
mp 292 2620 2626
intro 2627
mp 302 669 669
intro 2629
intro 2630
mp 304 669 2631
intro 2632
dne 2633
imp 1237 83
spec 2591 17 2592
mp 1946 2636 1948
subst 185 0 17 669 2366
mp 282 669 2638
intro 2639
mp 2635 2637 2640
mp 288 2634 2641
mp 301 2628 2642
mp 98 669 2643
intro 2644
mp 307 669 669
intro 2646
intro 2647
mp 322 669 2648
intro 2649
dne 2650
mp 282 2651 669
subst 396 1 106 2652 1206
mp 284 669 669
intro 2654
intro 2655
mp 304 669 2656
intro 2657
dne 2658
mp 282 2659 669
subst 270 106 1 2653 2660
mp 98 669 2661
intro 2662
mp 2400 2645 2663
intro 2664
dne 2665
intro 2666
intro 2667
gen 2668
gen 2669
gen 2670
gen 2671
mp 329 2399 2672
intro 2673
= 226 187
imp 2675 83
all 2676
spec 215 121 669
imp 913 214
imp 515 2679
spec 1246 162 1247
spec 2680 121 2681
mp 373 2682 1949
intro 2550
intro 2684
mp 257 669 2685
intro 2686
dne 2687
mp 252 2683 2688
mp 1607 2678 2689
= 121 17
imp 2691 1210
imp 2692 83
* 187 121
+ 2694 106
= 2695 851
imp 2696 83
imp 1461 2697
imp 2698 83
* 187 17
+ 2700 5
= 2701 851
imp 2702 83
imp 167 2703
imp 2704 83
= 107 226
imp 2706 83
all 2707
imp 2708 83
= 899 106
imp 2710 83
all 2711
imp 2712 83
+ 851 1
= 2714 5
imp 2715 83
all 2716
imp 2717 83
= 8 851
imp 2719 83
all 2720
imp 2721 83
imp 2722 2459
imp 2718 2723
spec 208 121 669
spec 2724 17 2725
* 6 106
+ 2727 17
= 2728 2438
+ 58 121
= 2730 2438
imp 2731 918
imp 2729 2732
imp 1457 2733
= 225 247
imp 2735 83
all 2736
imp 2737 83
* 162 5
+ 2739 106
= 2740 2466
+ 424 226
= 2742 2466
imp 2743 198
imp 2741 2744
imp 2738 2745
all 2746
= 739 224
imp 2748 83
all 2749
imp 2750 83
* 247 5
+ 2752 121
= 2753 2494
= 1986 2494
imp 2755 198
imp 2754 2756
imp 2751 2757
all 2758
all 2759
= 233 2520
= 236 2520
imp 2762 198
imp 2761 2763
imp 231 2764
all 2765
all 2766
all 2767
v n11
= 233 2769
= 236 2769
imp 2771 198
imp 2770 2772
imp 231 2773
all 2774
all 2775
all 2776
all 2777
spec 245 851 669
spec 2778 1 2779
spec 2768 5 2780
spec 2760 106 2781
spec 2747 17 2782
spec 2734 121 2783
mp 167 2784 669
mp 2702 2785 669
mp 2696 2786 669
mp 2713 2726 2787
= 739 162
imp 2789 83
all 2790
imp 2791 83
* 6 226
+ 2793 121
= 2794 2438
+ 58 17
= 2796 2438
imp 2797 2722
imp 2795 2798
imp 2792 2799
= 881 247
imp 2801 83
all 2802
imp 2803 83
+ 2739 226
= 2805 2466
+ 424 106
= 2807 2466
imp 2808 198
imp 2806 2809
imp 2804 2810
all 2811
s 2438
+ 2813 1
= 2814 224
imp 2815 83
all 2816
imp 2817 83
+ 2752 851
= 2819 2494
imp 2820 2756
imp 2818 2821
all 2822
all 2823
spec 2768 106 2780
spec 2824 5 2825
spec 2812 121 2826
spec 2800 17 2827
mp 1461 2828 669
mp 2696 2829 669
mp 2702 2830 669
mp 2709 2788 2831
mp 2691 669 2832
+ 2694 5
= 2695 2834
+ 1 121
= 2836 42
imp 2837 2691
+ 1 226
= 2839 13
= 226 5
imp 2840 2841
all 2842
spec 46 106 669
spec 2843 5 2844
spec 2838 2694 2845
= 2794 1
= 2438 1
= 2728 2796
= 1 226
refl 121
law 2851
subst 2850 121 17 2832 2852
refl 2701
law 2854
subst 2849 17 121 2853 2855
= 1 2728
subst 2857 2701 851 669 2855
subst 2848 2701 2834 2856 2858
subst 2847 851 2834 2859 669
mp 2835 2846 2860
mp 269 2833 2861
intro 2862
intro 2863
mp 2702 669 669
intro 2865
intro 2866
mp 2704 669 2867
intro 2868
dne 2869
mp 2702 2864 2870
intro 2871
mp 167 669 669
intro 2873
intro 2874
mp 2704 669 2875
intro 2876
dne 2877
mp 167 2872 2878
intro 2879
* 1 106
+ 2881 17
= 2882 2438
imp 2883 83
imp 1219 2884
imp 2885 83
subst 2886 226 187 669 669
mp 2705 2880 2887
intro 2888
mp 2696 669 669
intro 2890
intro 2891
mp 2698 669 2892
intro 2893
dne 2894
mp 2696 2889 2895
intro 2896
mp 1461 669 669
intro 2898
intro 2899
mp 2698 669 2900
intro 2901
dne 2902
mp 1461 2897 2903
intro 2904
* 1 226
+ 2906 121
= 2907 2438
imp 2908 83
imp 799 2909
imp 2910 83
subst 2911 226 187 669 669
mp 2699 2905 2912
mp 2693 669 2913
intro 2914
gen 2915
mp 2677 2690 2916
intro 2917
dne 2918
intro 2919
intro 2920
gen 2921
gen 2922
gen 2923
gen 2924
gen 2925
gen 2926
mp 281 2674 2927
intro 2928
* 227 17
+ 2930 121
s 2931
+ 2932 1
= 2933 2931
imp 2934 83
all 2935
imp 2936 83
spec 175 233 669
* 227 5
+ 2939 106
+ 2940 1
= 2941 2931
imp 2942 83
all 2943
imp 2944 83
= 2933 2940
imp 2946 83
all 2947
imp 2948 83
* 852 106
+ 2950 226
s 2951
+ 2952 1
* 852 17
+ 2954 121
= 2953 2955
imp 2956 83
all 2957
imp 2958 83
+ 2955 1
= 2960 5
imp 2961 83
all 2962
imp 2963 83
= 2953 5
imp 2965 83
all 2966
imp 2967 83
imp 2964 2968
imp 2959 2969
* 2813 121
+ 2971 851
s 2972
+ 2973 1
= 2974 17
imp 2975 83
all 2976
imp 2977 83
= 2974 5
imp 2979 83
all 2980
imp 2981 83
imp 102 2982
imp 2978 2983
all 2984
s 233
spec 119 2986 669
spec 2985 236 2987
spec 2970 233 2988
+ 2930 227
+ 2990 1
= 2991 2940
imp 2992 83
all 2993
imp 2994 83
= 2933 2990
imp 2996 83
all 2997
imp 2998 83
+ 2950 852
= 2953 3000
imp 3001 83
all 3002
imp 3003 83
+ 3000 1
= 3005 5
imp 3006 83
all 3007
imp 3008 83
imp 3009 2968
imp 3004 3010
+ 232 224
spec 2985 3012 2987
spec 3011 236 3013
+ 2930 224
+ 3015 1
= 3016 2990
imp 3017 83
all 3018
imp 3019 83
= 2933 3015
imp 3021 83
all 3022
imp 3023 83
+ 2950 227
= 2953 3025
imp 3026 83
all 3027
imp 3028 83
+ 3025 1
= 3030 5
imp 3031 83
all 3032
imp 3033 83
imp 3034 2968
imp 3029 3035
+ 232 247
spec 2985 3037 2987
spec 3036 3012 3038
= 2986 3037
= 2932 1
imp 3041 2968
spec 104 2986 669
spec 3042 3037 3043
= 1 3015
addS 232 106
law 3046
refl 3037
law 3048
subst 3045 3037 2986 3047 3049
mp 3040 3044 3050
mp 3024 3039 3051
+ 2930 1
= 3053 2930
imp 3054 83
all 3055
imp 3056 83
+ 2950 1
= 3058 2950
imp 3059 83
all 3060
imp 3061 83
+ 2950 5
= 3030 3063
imp 3064 83
all 3065
imp 3066 83
imp 799 3067
imp 3062 3068
+ 2971 1
= 3070 2971
imp 3071 83
all 3072
imp 3073 83
+ 2971 17
+ 3075 1
+ 2971 5
= 3076 3077
imp 3078 83
all 3079
imp 3080 83
imp 102 3081
imp 3074 3082
all 3083
s 2466
* 3085 226
+ 3086 1
= 3087 106
imp 3088 83
all 3089
imp 3090 83
+ 3086 17
+ 3092 1
= 3093 129
imp 3094 83
all 3095
imp 3096 83
imp 102 3097
imp 3091 3098
all 3099
all 3100
spec 138 232 669
spec 3101 232 3102
spec 3084 247 3103
spec 3069 224 3104
spec 86 232 669
mp 3057 3105 3106
mp 231 3107 669
mp 3020 3052 3108
mp 2999 3014 3109
+ 2939 1
= 3111 2940
imp 3112 83
all 3113
imp 3114 83
= 2991 2939
imp 3116 83
all 3117
imp 3118 83
= 3005 2954
imp 3120 83
all 3121
imp 3122 83
+ 2954 1
= 3124 5
imp 3125 83
all 3126
imp 3127 83
imp 3128 3009
imp 3123 3129
+ 2971 2813
+ 3131 1
= 3132 17
imp 3133 83
all 3134
imp 3135 83
= 3132 5
imp 3137 83
all 3138
imp 3139 83
imp 102 3140
imp 3136 3141
all 3142
spec 119 3012 669
spec 3143 235 3144
spec 3130 236 3145
* 227 162
+ 3147 1
= 3148 2939
imp 3149 83
all 3150
imp 3151 83
= 2991 3147
imp 3153 83
all 3154
imp 3155 83
* 852 247
= 3005 3157
imp 3158 83
all 3159
imp 3160 83
+ 3157 1
= 3162 5
imp 3163 83
all 3164
imp 3165 83
imp 3166 3009
imp 3161 3167
* 224 6
spec 3143 3169 3144
spec 3168 235 3170
= 3012 3169
= 2990 1
imp 3173 3009
spec 104 3012 669
spec 3174 3169 3175
= 1 3147
mulS 224 5
law 3178
refl 3169
law 3180
subst 3177 3169 3012 3179 3181
mp 3172 3176 3182
mp 3156 3171 3183
= 881 852
imp 3185 83
all 3186
imp 3187 83
* 852 5
= 3162 3189
imp 3190 83
all 3191
imp 3192 83
imp 1219 3193
imp 3188 3194
= 2814 2813
imp 3196 83
all 3197
imp 3198 83
* 2813 17
+ 3200 1
* 2813 5
= 3201 3202
imp 3203 83
all 3204
imp 3205 83
imp 102 3206
imp 3199 3207
all 3208
+ 3085 1
= 3210 106
imp 3211 83
all 3212
imp 3213 83
* 3085 17
+ 3215 1
= 3216 142
imp 3217 83
all 3218
imp 3219 83
imp 102 3220
imp 3214 3221
all 3222
all 3223
spec 151 224 669
spec 3224 224 3225
spec 3209 6 3226
spec 3195 1 3227
spec 86 224 669
mp 743 3228 3229
mp 180 3230 669
mp 3152 3184 3231
mp 3119 3146 3232
= 236 236
spec 3113 17 669
refl 236
law 3236
mp 3234 3235 3237
intro 3238
mp 3115 3233 3239
mp 2995 3110 3240
mp 2949 2989 3241
= 236 233
= 2940 1
imp 3244 2964
spec 104 236 669
spec 3245 233 3246
= 1 2931
refl 233
law 3249
subst 3248 233 226 669 3250
subst 3244 226 233 3251 669
mp 3243 3247 3252
mp 2945 3242 3253
mp 2937 2938 3254
intro 3255
mp 180 3256 2294
intro 3257
dne 3258
intro 3259
intro 3260
intro 3261
gen 3262
gen 3263
gen 3264
gen 3265
gen 3266
gen 3267
mp 246 2929 3268
intro 3269
imp 396 83
spec 204 1 669
spec 203 5 3272
imp 115 83
imp 3274 1224
spec 200 5 669
spec 3275 1 3276
mp 194 3277 669
mp 198 3273 3278
imp 270 115
spec 104 5 669
spec 3280 1 3281
subst 396 1 5 669 1206
mp 98 3282 3283
mp 102 669 3284
intro 3285
mp 3271 3279 3286
intro 3287
gen 3288
gen 3289
mp 223 3270 3290
intro 3291
spec 192 1 669
spec 1239 1 1240
mp 214 3294 669
subst 396 1 0 669 1206
mp 605 3295 3296
intro 3297
mp 186 3293 3298
intro 3299
gen 3300
mp 216 3292 3301
intro 3302
imp 102 1219
imp 395 3304
spec 2103 1 2104
spec 3305 5 3306
imp 271 1219
imp 115 3308
spec 204 5 669
spec 3309 1 3310
mp 102 3311 669
mp 181 3312 669
mp 180 3307 3313
mp 198 3314 669
mp 441 1179 3315
intro 3316
dne 3317
intro 3318
intro 3319
gen 3320
gen 3321
mp 209 3303 3322
intro 3323
mp 186 3293 669
spec 576 1 669
+ 224 5
= 3327 1
= 1 127
refl 129
law 3330
subst 3329 129 17 669 3331
refl 17
law 3333
subst 306 17 129 3332 3334
= 3327 122
subst 579 5 187 669 706
+ 51 1729
+ 106 187
+ 121 6
= 1 3340
= 3340 1
+ 106 210
+ 121 1092
= 3344 1
+ 51 107
+ 51 2189
= 3347 210
= 122 2836
spec 15 106 669
spec 3349 1 3350
refl 3346
law 3352
subst 3348 107 1729 3351 3353
+ 121 210
+ 51 122
= 3355 3356
+ 226 8
+ 5 899
= 3358 3359
all 3360
spec 34 106 669
spec 3361 51 3362
spec 3357 1 3363
subst 3345 3346 3338 3354 3364
= 3340 122
refl 3339
law 3367
subst 3366 187 210 2274 3368
subst 3342 3343 3338 3365 3369
subst 3341 3339 3338 3370 3368
+ 51 106
+ 3372 1
+ 51 121
+ 3374 5
= 3375 1
+ 3374 1
= 3377 3356
+ 1092 1
+ 51 8
= 3379 3380
all 3381
spec 23 51 669
spec 3382 106 3383
spec 3378 1 3384
subst 3376 3346 3338 3354 3385
= 3327 13
= 224 1
spec 3349 51 3350
= 1 2219
= 2219 1
+ 121 0
s 3392
= 3393 187
add0 106
law 3395
refl 1735
law 3397
subst 3394 1734 106 3396 3398
addS 106 0
law 3400
subst 3391 1735 247 3399 3401
refl 1727
law 3403
subst 3390 1727 247 3402 3404
subst 3388 1727 3372 3389 3405
refl 248
law 3407
subst 3387 247 3372 3406 3408
subst 3328 3373 3338 3386 3409
subst 3328 3338 3339 3371 3410
subst 3336 187 5 3337 3411
subst 3328 129 17 3335 3412
mp 392 3326 3413
intro 3414
mp 578 669 3415
intro 3416
gen 3417
mp 190 3325 3418
intro 3419
dne 3420
mp 395 669 3421
intro 3422
= 106 107
= 1 1734
refl 1103
law 3426
subst 3425 1103 17 1738 3427
subst 3424 0 1 3296 3428
subst 1196 25 5 669 3429
mp 37 669 3430
intro 3431
dne 3432
mp 395 669 3433
intro 3434
mp 186 3423 3435
intro 3436
dne 3437
mp 395 669 3438
intro 3439
gen 3440
mp 101 669 3441
intro 3442
dne 3443
intro 3444
intro 3445
gen 3446
gen 3447
mp 205 3324 3448
intro 3449
= 8 162
imp 3451 83
all 3452
imp 3453 83
imp 351 3454
all 3455
imp 200 3456
all 3457
imp 91 83
= 8 0
imp 3460 83
all 3461
imp 3462 83
imp 3459 3463
all 3464
ind 200
mp 91 669 2286
intro 3467
dne 3468
intro 3469
gen 3470
mp 3465 3466 3471
= 25 247
imp 3473 83
all 3474
imp 3475 83
= 8 224
imp 3477 83
all 3478
imp 3479 83
spec 169 1 669
spec 168 17 3481
imp 1320 83
imp 3483 918
spec 3484 1 669
imp 1320 1461
spec 169 17 669
spec 3486 1 3487
mp 115 3488 669
subst 913 187 5 3337 3489
mp 395 669 3490
intro 3491
mp 3274 3485 3492
mp 1224 3482 3493
subst 3480 187 5 3337 3494
mp 3476 669 3495
intro 3496
gen 3497
mp 190 3325 3498
intro 3499
dne 3500
mp 3454 669 3501
intro 3502
= 8 247
imp 3504 83
all 3505
imp 3506 83
spec 91 6 669
subst 3507 0 1 3296 3508
mp 3454 669 3509
intro 3510
mp 186 3503 3511
intro 3512
dne 3513
intro 3514
gen 3515
intro 3516
gen 3517
mp 3458 3472 3518
mp 201 3450 3519
intro 3520
= 187 0
imp 3522 83
= 6 187
imp 3524 83
all 3525
imp 3526 83
imp 3523 3527
imp 192 3528
all 3529
imp 2303 83
imp 590 83
all 3532
imp 3533 83
imp 3531 3534
ind 192
mp 2303 669 2366
intro 3537
dne 3538
intro 3539
mp 3535 3536 3540
= 187 187
spec 3525 1 669
refl 187
law 3544
mp 3542 3543 3545
intro 3546
intro 3547
intro 3548
gen 3549
mp 3530 3541 3550
mp 193 3521 3551
intro 3552
mp 180 3307 669
spec 104 1 669
spec 103 5 3555
subst 579 5 1 669 706
mp 396 3556 3557
mp 198 3554 3558
mp 441 1179 3559
intro 3560
intro 3561
gen 3562
gen 3563
mp 184 3553 3564
intro 3565
nz 1
law 3567
+ 5 187
= 3569 1101
+ 1 6
= 3571 1122
imp 3572 414
= 2137 13
= 162 5
imp 3574 3575
all 3576
spec 46 187 669
spec 3577 0 3578
spec 3573 5 3579
+ 17 6
= 3581 1
+ 162 5
= 3583 1
= 1 1103
refl 1101
law 3586
subst 3585 1101 5 1107 3587
subst 3584 5 1101 3588 669
+ 51 13
= 1 3583
+ 1126 5
= 3592 1
+ 51 18
= 3594 210
spec 1095 1 1096
refl 3380
law 3597
subst 3595 8 13 3596 3598
+ 1126 1
+ 51 25
= 3600 3601
spec 3382 5 3383
spec 3602 1 3603
subst 3593 3380 3590 3599 3604
= 3583 13
refl 7
law 3607
subst 3606 6 1092 1117 3608
subst 3584 3379 3590 3605 3609
subst 3591 7 3590 3610 3608
+ 5 210
+ 17 1092
= 3613 1
+ 17 210
= 3615 3601
+ 106 8
+ 5 107
= 3617 3618
all 3619
spec 34 5 669
spec 3620 51 3621
spec 3616 1 3622
subst 3614 3380 3590 3599 3623
= 3581 25
refl 3569
law 3626
subst 3625 187 210 2274 3627
subst 3582 3612 3590 3624 3628
subst 3582 3590 7 3611 3629
subst 3582 7 1101 3589 3630
mp 3570 3580 3631
mp 3522 3568 3632
mp 83 669 3633
intro 3634
gen 3635
mp 173 669 3636
intro 3637
dne 3638
intro 3639
gen 3640
mp 176 3566 3641
intro 3642
spec 1455 1 669
+ 247 5
= 3645 187
= 1 129
refl 25
law 3648
subst 3647 25 5 669 3649
subst 579 5 25 3650 706
= 3645 1
+ 51 42
s 25
s 129
= 1 3655
= 3655 1
+ 42 51
+ 5 106
+ 3659 51
= 3660 1
+ 1 1126
= 3612 3380
spec 34 1 669
spec 33 51 3664
spec 3663 17 3665
+ 1 1098
+ 5 1727
= 3668 8
refl 3667
law 3670
subst 3669 1098 1126 1732 3671
+ 3659 1
= 3673 3618
spec 23 1 669
spec 22 17 3675
spec 3674 51 3676
subst 3661 3667 3662 3672 3677
subst 3661 3662 3653 3666 3678
s 42
= 1 3660
+ 42 0
s 3682
+ 3659 0
s 3684
= 3685 187
add0 42
law 3687
refl 3683
law 3689
subst 3686 3682 42 3688 3690
addS 42 0
law 3692
subst 3661 3683 3680 3691 3693
refl 3658
law 3695
subst 3681 3658 3680 3694 3696
= 3655 187
spec 1730 1 1731
refl 3654
law 3700
subst 3698 25 42 3699 3701
subst 3657 3680 3658 3697 3702
subst 3657 3658 3653 3679 3703
subst 3656 3654 3653 3704 3701
+ 3372 5
= 3706 1
+ 51 129
= 3708 210
refl 3601
law 3710
subst 3709 25 42 3699 3711
= 3373 3346
spec 3382 17 3383
spec 3713 1 3714
subst 3707 3601 3653 3712 3715
= 3645 13
refl 163
law 3718
subst 3717 162 1126 1748 3719
subst 3652 3600 3653 3716 3720
subst 3652 3653 3654 3705 3721
subst 3646 25 5 3651 3722
mp 164 3644 3723
intro 3724
mp 1457 669 3725
intro 3726
gen 3727
mp 101 669 3728
intro 3729
dne 3730
intro 3731
gen 3732
gen 3733
mp 170 3643 3734
intro 3735
spec 124 1 669
+ 107 5
= 3738 18
= 2190 107
= 2189 106
imp 3740 3741
+ 226 17
+ 3743 1
= 3744 8
= 3743 5
imp 3745 3746
all 3747
spec 40 107 669
spec 3748 17 3749
spec 3742 5 3750
+ 2189 17
= 3752 1
+ 1 3659
+ 127 5
= 1 3755
= 3755 1
+ 17 121
+ 3758 5
= 3759 1
+ 5 1729
spec 3620 1 3621
spec 32 106 3762
+ 17 2189
= 3764 25
refl 3618
law 3766
subst 3765 107 1729 3351 3767
+ 3758 1
+ 17 122
= 3769 3770
= 153 3617
all 3772
spec 23 5 669
spec 3773 106 3774
spec 3771 1 3775
subst 3760 3618 3761 3768 3776
subst 3760 3761 3754 3763 3777
= 3755 13
spec 3349 5 3350
refl 153
law 3781
subst 3779 129 3659 3780 3782
subst 3757 3673 3754 3778 3783
subst 3756 153 3754 3784 3782
+ 1729 5
+ 5 121
+ 3787 17
= 3788 1
+ 1 129
+ 5 127
= 3791 8
refl 3790
law 3793
subst 3792 129 3659 3780 3794
+ 3787 1
+ 5 122
= 3796 3797
spec 22 106 3675
spec 3798 5 3799
subst 3789 3790 3754 3795 3800
= 3752 42
refl 3738
law 3803
subst 3802 107 1729 3351 3804
subst 3753 3786 3754 3801 3805
subst 3753 3754 153 3785 3806
subst 3753 153 18 669 3807
mp 3739 3751 3808
mp 108 3737 3809
intro 3810
mp 126 669 3811
intro 3812
gen 3813
mp 156 669 3814
intro 3815
dne 3816
intro 3817
gen 3818
gen 3819
gen 3820
mp 161 3736 3821
intro 3822
* 226 106
+ 3824 1
= 3825 140
imp 3826 83
all 3827
imp 3828 83
* 851 121
+ 3830 1
= 3831 3824
imp 3832 83
all 3833
imp 3834 83
* 5 106
+ 3836 466
+ 3824 3837
= 3838 140
spec 3833 3837 669
* 17 121
+ 3841 64
+ 3830 3842
= 3843 2881
+ 226 5
+ 851 17
= 1 3846
refl 3845
law 3848
subst 3847 3845 121 669 3849
subst 2850 121 3845 3850 2852
* 3846 5
+ 3841 3852
+ 3830 3853
* 3846 1
= 3854 3855
= 1 2189
refl 107
law 3858
subst 3857 107 17 669 3859
subst 306 17 107 3860 3334
= 3854 1
* 106 226
+ 3836 3863
+ 2906 3864
+ 64 3865
* 3845 107
* 3846 2189
= 1 3868
= 3868 1
+ 5 226
* 3871 1729
+ 17 851
* 3873 3787
= 3874 1
+ 64 3836
+ 2906 3863
+ 3876 3877
* 5 17
+ 3879 3841
* 5 851
* 121 851
+ 3881 3882
+ 3880 3883
= 3884 1
+ 3836 3877
+ 64 3886
+ 3841 3883
+ 3879 3888
+ 3879 1
= 3889 3890
+ 3881 1
+ 3841 3892
+ 3841 1
+ 3881 3894
= 3893 3895
+ 3863 8
+ 3863 1
+ 5 3898
= 3897 3899
all 3900
spec 34 3836 669
spec 3901 2906 3902
spec 3896 3863 3903
refl 3887
law 3905
subst 3891 3886 3865 3904 3906
+ 3880 1
+ 3879 3894
= 3908 3909
* 17 106
+ 3911 5
+ 3912 1
+ 3911 8
= 3913 3914
all 3915
spec 23 64 669
spec 3916 3836 3917
spec 3910 3877 3918
subst 3885 3887 3866 3907 3919
* 5 1729
* 226 1729
+ 3921 3922
* 17 3787
* 851 3787
+ 3924 3925
= 3926 1
+ 3876 3922
+ 3880 3925
= 3929 3908
= 3925 1
+ 1612 3824
+ 2453 3830
= 3933 1
+ 2906 3824
+ 3881 3830
= 3936 3892
* 1 851
= 1647 3938
spec 66 226 669
spec 3939 106 3940
refl 3935
law 3942
subst 3937 3824 3863 3941 3943
+ 1 3830
= 3933 3945
spec 3939 1 3940
refl 3932
law 3948
subst 3946 1612 2906 3947 3949
subst 3934 3935 3877 3944 3950
* 851 8
+ 2453 1647
= 3952 3953
* 2438 8
* 2438 1
+ 2481 3956
= 3955 3957
all 3958
spec 74 226 669
spec 3959 1 3960
spec 3954 106 3961
subst 3931 3932 3877 3951 3962
refl 3928
law 3964
subst 3930 3922 3877 3963 3965
+ 1 3925
= 3926 3967
= 3924 1
+ 59 3836
+ 69 3841
+ 1 3841
= 3971 3972
* 1 17
= 70 3974
spec 66 5 669
spec 3975 1 3976
refl 3970
law 3978
subst 3973 59 64 3977 3979
* 106 8
+ 142 293
= 3981 3982
all 3983
spec 74 5 669
spec 3984 1 3985
spec 72 106 3986
subst 3969 3970 3876 3980 3987
refl 3923
law 3989
subst 3968 3921 3876 3988 3990
subst 3927 3928 3878 3966 3991
* 3873 1
+ 70 1647
= 3993 3994
* 129 1
+ 293 59
= 3996 3997
all 3998
spec 80 5 669
spec 3999 226 4000
spec 3995 1729 4001
subst 3875 3923 3878 3992 4002
subst 3875 3878 3866 3920 4003
* 3871 107
* 3873 2189
= 4006 3993
refl 4005
law 4008
subst 4007 107 1729 3351 4009
* 1 2189
= 3868 4011
+ 1 851
= 2714 4013
spec 15 226 669
spec 4014 5 4015
refl 3867
law 4017
subst 4012 3845 3871 4016 4018
subst 3870 4005 3872 4010 4019
subst 3870 3872 3866 4004 4020
subst 3869 3867 3866 4021 4018
+ 2906 3836
+ 64 4023
+ 3863 4024
+ 3881 3841
+ 3879 4026
+ 3882 4027
= 4028 1
+ 3863 4023
+ 64 4030
+ 3882 4026
+ 3879 4032
= 4033 3890
= 4032 1
+ 3863 3836
+ 2906 4036
+ 3882 3841
+ 3881 4038
= 4039 3892
+ 3882 1
+ 1 3882
= 4041 4042
spec 15 3863 669
spec 4043 3836 4044
refl 4037
law 4046
subst 4040 4036 3864 4045 4047
+ 3882 3892
+ 3881 4041
= 4049 4050
* 226 2438
+ 4052 8
+ 4052 1
+ 5 4054
= 4053 4055
all 4056
spec 34 3863 669
spec 4057 2906 4058
spec 4051 3836 4059
subst 4035 4037 3865 4048 4060
refl 4031
law 4062
subst 4034 4030 3865 4061 4063
+ 3882 3890
+ 3879 4041
= 4065 4066
spec 4057 64 4058
spec 4067 4023 4068
subst 4029 4031 3866 4064 4069
* 3845 1
+ 3836 4071
+ 3863 4072
+ 3882 3853
= 4074 4041
= 3853 1
+ 64 2906
+ 3836 4077
+ 3879 3881
+ 3841 4079
= 4080 1
+ 3836 2906
+ 64 4082
+ 3841 3881
+ 3879 4084
= 4085 3890
= 3894 3972
spec 15 3836 669
spec 4087 2906 4088
refl 4083
law 4090
subst 4086 4082 4023 4089 4091
+ 3841 3890
= 4093 3909
spec 3901 64 3902
spec 4094 2906 4095
subst 4081 4083 4024 4092 4096
= 3853 3894
= 3852 1
* 3871 1
* 3873 5
= 4101 1
+ 59 1612
+ 69 2453
= 4104 1
+ 64 1612
+ 3879 2453
= 4107 3890
refl 4106
law 4109
subst 4108 1612 2906 3947 4110
+ 1 2453
= 4104 4112
refl 4103
law 4114
subst 4113 59 64 3977 4115
subst 4105 4106 4077 4111 4116
spec 3995 1 4001
subst 4102 4103 4077 4117 4118
= 3852 64
refl 4071
law 4121
subst 4120 3845 3871 4016 4122
subst 4099 4100 4077 4119 4123
refl 4072
law 4125
subst 4098 4071 4077 4124 4126
subst 4076 4078 4024 4097 4127
refl 4073
law 4129
subst 4075 4072 4024 4128 4130
+ 1 3853
= 3854 4132
+ 3824 4072
refl 4134
law 4135
subst 4133 3824 3863 3941 4136
subst 3862 4073 4025 4131 4137
subst 3862 4025 3866 4070 4138
subst 3862 3866 3867 4022 4139
subst 3856 107 17 3861 4140
subst 3844 3845 121 3851 4141
mp 3839 3840 4142
intro 4143
mp 3835 669 4144
intro 4145
gen 4146
mp 110 669 4147
intro 4148
dne 4149
mp 3829 669 4150
intro 4151
gen 4152
mp 125 669 4153
intro 4154
dne 4155
intro 4156
intro 4157
gen 4158
gen 4159
gen 4160
gen 4161
mp 152 3823 4162
intro 4163
+ 226 106
+ 4165 1
= 4166 127
imp 4167 83
all 4168
imp 4169 83
+ 851 121
+ 4171 1
= 4172 4165
imp 4173 83
all 4174
imp 4175 83
+ 4165 8
= 4177 127
spec 4174 8 669
+ 4171 18
= 4180 1729
+ 3846 1
= 4180 4182
= 4180 1
+ 106 226
+ 5 4185
+ 1 4186
+ 3845 107
+ 3846 2189
= 1 4189
= 4189 1
+ 3871 1729
+ 3873 3787
= 4193 1
+ 1 4185
+ 5 4195
spec 32 4185 3762
+ 226 1729
+ 5 4198
+ 851 3787
+ 17 4200
= 4201 25
= 4200 1
+ 1 4165
+ 5 4171
= 4205 8
spec 4014 106 4015
refl 4204
law 4208
subst 4206 4165 4185 4207 4209
+ 851 8
+ 5 2714
= 4211 4212
+ 2438 8
+ 2438 1
+ 5 4215
= 4214 4216
all 4217
spec 34 226 669
spec 4218 1 4219
spec 4213 106 4220
subst 4203 4204 4195 4210 4221
refl 4199
law 4223
subst 4202 4198 4195 4222 4224
+ 3873 1
+ 17 2714
= 4226 4227
spec 3773 226 3774
spec 4228 1729 4229
subst 4194 4199 4196 4225 4230
subst 4194 4196 4187 4197 4231
+ 3871 107
+ 3873 2189
= 4234 4226
refl 4233
law 4236
subst 4235 107 1729 3351 4237
+ 1 2189
= 4189 4239
refl 4188
law 4241
subst 4240 3845 3871 4016 4242
subst 4191 4233 4192 4238 4243
subst 4191 4192 4187 4232 4244
subst 4190 4188 4187 4245 4242
+ 4185 13
+ 121 851
+ 5 17
+ 4248 4249
= 4250 1
+ 1 3871
+ 106 4252
+ 5 3873
+ 121 4254
= 4255 1
+ 106 3871
+ 1 4257
+ 121 3873
+ 5 4259
= 4260 8
+ 121 25
= 4262 3770
spec 3361 5 3362
spec 4263 226 4264
refl 4258
law 4266
subst 4261 4257 4186 4265 4267
+ 121 8
= 4269 3797
spec 3361 1 3362
spec 4270 3871 4271
subst 4256 4258 4187 4268 4272
+ 226 13
+ 106 4274
+ 851 4249
+ 121 4276
= 4277 122
= 4276 1
+ 1 3845
+ 5 3846
= 4281 8
refl 4280
law 4283
subst 4282 3845 3871 4016 4284
spec 4213 5 4220
subst 4279 4280 4252 4285 4286
refl 4275
law 4288
subst 4278 4274 4252 4287 4289
+ 4248 1
+ 121 2714
= 4291 4292
+ 3845 1
= 4294 3358
all 4295
spec 23 106 669
spec 4296 226 4297
spec 4293 13 4298
subst 4251 4275 4253 4290 4299
subst 4251 4253 4187 4273 4300
+ 4185 8
+ 4248 18
= 4303 4291
refl 4302
law 4305
subst 4304 8 13 3596 4306
+ 1 18
= 4180 4308
refl 4177
law 4310
subst 4309 4165 4185 4207 4311
subst 4184 4302 4247 4307 4312
subst 4184 4247 4187 4301 4313
subst 4184 4187 4188 4246 4314
subst 4183 107 17 3861 4315
subst 4181 3845 121 3851 4316
mp 4178 4179 4317
intro 4318
mp 4176 669 4319
intro 4320
gen 4321
mp 110 669 4322
intro 4323
dne 4324
mp 4170 669 4325
intro 4326
gen 4327
mp 125 669 4328
intro 4329
dne 4330
intro 4331
intro 4332
gen 4333
gen 4334
gen 4335
gen 4336
mp 139 4164 4337
intro 4338
= 4269 17
spec 2711 8 669
+ 226 18
= 4342 1
= 4342 13
= 1 3743
refl 2189
law 4346
subst 4345 2189 106 669 4347
subst 769 106 2189 4348 805
+ 1 3787
+ 3743 5
= 1 4351
= 4351 1
+ 17 226
+ 4354 5
= 4355 1
+ 5 2836
spec 32 121 3762
+ 17 3845
= 4359 25
= 899 2839
spec 15 121 669
spec 4361 1 4362
refl 3797
law 4364
subst 4360 122 2836 4363 4365
+ 4354 1
+ 17 899
= 4367 4368
spec 3773 121 3774
spec 4369 1 4370
subst 4356 3797 4357 4366 4371
subst 4356 4357 4350 4358 4372
= 4351 13
spec 4361 5 4362
refl 2190
law 4376
subst 4374 2189 3787 4375 4377
subst 4353 3796 4350 4373 4378
subst 4352 2190 4350 4379 4377
+ 121 13
+ 226 4249
= 4382 1
+ 5 3743
= 4384 8
refl 4239
law 4386
subst 4385 2189 3787 4375 4387
all 4213
spec 34 121 669
spec 4389 1 4390
spec 3360 5 4391
subst 4383 4239 4350 4388 4392
= 4342 899
refl 4269
law 4395
subst 4394 8 13 3596 4396
subst 4343 4381 4350 4393 4397
subst 4343 4350 2190 4380 4398
subst 4344 2189 106 4349 4399
subst 4343 107 17 3861 4400
mp 4340 4341 4401
intro 4402
mp 2713 669 4403
intro 4404
gen 4405
mp 110 669 4406
intro 4407
dne 4408
mp 1214 669 4409
intro 4410
gen 4411
mp 110 669 4412
intro 4413
dne 4414
intro 4415
intro 4416
gen 4417
gen 4418
gen 4419
mp 120 4339 4420
intro 4421
= 1101 1
spec 100 0 669
= 1103 1
subst 4425 5 1 669 1107
mp 4423 4424 4426
intro 4427
intro 4428
gen 4429
gen 4430
mp 105 4422 4431
intro 4432
= 1961 187
spec 94 51 669
subst 368 187 210 2274 3545
subst 2262 210 187 4436 2258
mp 4434 4435 4437
intro 4438
gen 4439
mp 97 4433 4440
intro 4441
spec 89 1 669
spec 3 1 669
mp 3 4443 4444
intro 4445
gen 4446
mp 92 4442 4447
intro 4448
= 1122 1
spec 84 0 669
mp 4450 4451 2266
intro 4452
gen 4453
mp 87 4449 4454
intro 4455
* 486 5
= 4457 1
* 1 18
* 5 486
= 4460 1
+ 3974 64
+ 3836 3879
= 4463 1
+ 70 64
+ 142 3879
+ 142 1
= 4466 4467
spec 66 1 669
spec 65 5 4469
refl 4465
law 4471
subst 4468 64 59 4470 4472
+ 1 3879
= 4463 4474
spec 65 17 4469
refl 4462
law 4477
subst 4475 3974 70 4476 4478
subst 4464 4465 77 4473 4479
* 5 107
+ 3836 59
= 4481 4482
spec 74 1 669
spec 73 17 4484
spec 4483 5 4485
subst 4461 4462 77 4480 4486
* 486 1
* 1 486
= 4488 4489
spec 66 18 669
spec 4490 1 4491
subst 4458 4459 77 4487 4492
gen 4493
gen 4494
gen 4495
mp 81 4456 4496
intro 4497
* 17 3569
* 17 187
+ 69 4500
= 4499 4501
imp 72 4502
all 4503
* 5 1122
+ 59 2370
= 4505 4506
ind 72
* 17 1101
= 4509 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4513 4514
= 1 2374
refl 2370
law 4517
subst 4516 2370 0 2382 4518
refl 4512
law 4520
subst 4515 0 2370 4519 4521
= 1 4513
add0 59
law 4524
subst 4523 4512 59 4525 4521
subst 4511 4512 4506 4522 4526
= 4509 70
refl 4505
law 4529
subst 4528 1122 1 2266 4530
subst 4510 59 4506 4527 4531
mp 4507 4508 4532
* 106 3581
= 4534 1
* 17 9
s 18
* 106 4537
= 4538 1
+ 68 17
* 106 18
+ 4541 106
= 4542 1
+ 71 17
* 106 17
+ 4545 142
+ 4546 106
= 4547 1
+ 70 17
+ 69 4549
+ 142 106
+ 4545 4551
+ 4545 1
= 4552 4553
* 106 6
= 1 4555
mulS 17 1
law 4557
refl 4500
law 4559
subst 4556 4500 4549 4558 4560
refl 4550
law 4562
subst 4554 4549 4500 4561 4563
+ 4546 1
+ 4545 4467
= 4565 4566
+ 253 5
+ 4568 1
+ 253 8
= 4569 4570
all 4571
spec 23 69 669
spec 4572 70 4573
spec 4567 17 4574
subst 4548 4550 4501 4564 4575
= 4542 1729
refl 4540
law 4578
subst 4577 68 71 669 4579
subst 4543 4544 4501 4576 4580
mulS 17 8
law 4582
subst 4539 4540 4501 4581 4583
= 4534 293
addS 5 1
law 4586
refl 4499
law 4588
subst 4585 3569 9 4587 4589
subst 4535 4536 4501 4584 4590
intro 4591
gen 4592
mp 4504 4533 4593
gen 4594
gen 4595
mp 75 4498 4596
intro 4597
* 5 187
* 187 5
= 4599 4600
imp 65 4601
all 4602
= 2143 48
ind 65
= 2370 1
* 0 5
= 1 4607
spec 49 1 669
refl 48
law 4610
subst 4608 48 0 4609 4611
mul0 1
law 4613
subst 4606 0 48 4612 4614
mp 4604 4605 4615
* 17 6
= 4617 1
+ 59 5
+ 69 17
= 4620 1
+ 64 5
* 6 17
= 1 4623
spec 62 1 669
spec 61 5 4625
refl 4600
law 4627
subst 4624 4600 4622 4626 4628
= 4620 42
refl 4619
law 4631
subst 4630 59 64 669 4632
subst 4621 4622 4600 4629 4633
mulS 5 1
law 4635
subst 4618 4619 4600 4634 4636
intro 4637
gen 4638
mp 4603 4616 4639
gen 4640
mp 67 4598 4641
intro 4642
* 6 187
+ 4599 187
= 4644 4645
imp 61 4646
all 4647
* 187 0
+ 2143 0
= 4649 4650
ind 61
* 6 0
= 4653 1
= 1 2371
add0 2143
law 4656
refl 4650
law 4658
subst 4655 4650 2143 4657 4659
= 1 2370
refl 2143
law 4662
subst 4661 2143 0 4614 4663
subst 605 2143 4650 4660 4664
mul0 187
law 4666
subst 4654 0 4650 4665 4667
mp 4651 4652 4668
* 162 6
= 4670 1
+ 58 6
+ 2739 162
= 4673 1
+ 60 6
+ 69 5
+ 4676 162
= 4677 1
+ 60 5
s 4679
+ 4676 17
s 4681
= 4682 1
+ 4619 1
s 4684
+ 4620 5
s 4686
= 4687 1
+ 4619 187
+ 4620 6
= 4690 3571
= 1 4617
refl 4599
law 4693
subst 4692 4599 4619 4636 4694
refl 4689
law 4696
subst 4691 4619 4599 4695 4697
= 1 4690
addS 4619 1
law 4700
subst 4699 4689 4685 4701 4697
subst 4688 4689 4645 4698 4702
= 4682 187
+ 4676 1
+ 4514 5
= 4705 4706
+ 4545 5
+ 4708 1
+ 4553 5
= 4709 4710
all 4711
spec 29 59 669
spec 4712 1 4713
spec 4707 5 4714
refl 4680
law 4716
subst 4704 4679 4684 4715 4717
subst 4683 4685 4645 4703 4718
addS 60 5
law 4720
subst 4678 4680 4645 4719 4721
= 4673 2137
refl 4672
law 4724
subst 4723 58 60 669 4725
subst 4674 4675 4645 4722 4726
mulS 6 1
law 4728
subst 4671 4672 4645 4727 4729
intro 4730
gen 4731
mp 4648 4669 4732
gen 4733
mp 63 4643 4734
intro 4735
* 51 187
= 4737 187
imp 56 4738
all 4739
* 51 0
= 4741 0
ind 56
mul0 51
law 4744
mp 4742 4743 4745
* 51 6
= 4747 1
+ 55 51
* 51 5
+ 4750 51
= 4751 1
+ 55 0
s 4753
+ 4750 0
s 4755
= 4756 1
s 55
s 4750
= 4759 187
refl 4758
law 4761
subst 4760 55 1 669 4762
= 4756 187
add0 55
law 4765
refl 4754
law 4767
subst 4764 4753 55 4766 4768
subst 4757 4758 187 4763 4769
addS 55 0
law 4771
subst 4752 4754 187 4770 4772
mulS 51 1
law 4774
subst 4748 4749 187 4773 4775
intro 4776
gen 4777
mp 4740 4746 4778
mp 57 4736 4779
intro 4780
= 1130 1
+ 2143 1
+ 2370 5
= 4784 1
= 4784 13
refl 4783
law 4787
subst 4786 2143 0 4614 4788
subst 4785 2 1 4444 4789
mulS 1 0
law 4791
subst 4782 4783 1 4790 4792
gen 4793
mp 54 4781 4794
intro 4795
* 0 187
= 4797 0
imp 49 4798
all 4799
* 0 0
= 4801 0
ind 49
mul0 0
law 4804
mp 4802 4803 4805
* 0 6
= 4807 1
+ 48 0
+ 4607 0
= 4810 1
add0 48
law 4812
subst 4811 48 0 669 4813
mulS 0 1
law 4815
subst 4808 4809 0 4814 4816
intro 4817
gen 4818
mp 4800 4806 4819
mp 50 4796 4820
intro 4821
= 107 25
imp 4823 635
= 122 8
imp 4825 2487
all 4826
spec 40 17 669
spec 4827 5 4828
spec 4824 1 4829
= 129 1
= 3659 1
spec 14 5 2257
subst 4832 13 8 4833 669
subst 4831 42 8 4834 3699
mp 36 4830 4835
intro 4836
gen 4837
gen 4838
gen 4839
mp 47 4822 4840
intro 4841
+ 17 187
= 4843 3569
imp 4844 37
imp 38 4845
all 4846
= 1101 1122
imp 4848 98
ind 38
subst 4425 1122 1 2266 669
subst 270 1101 1 4851 3588
intro 4852
mp 4849 4850 4853
= 3654 9
inj 25 8
law 4856
+ 106 6
= 4858 1
subst 4859 3569 9 4587 669
= 1 4858
addS 17 1
law 4862
refl 4843
law 4864
subst 4861 4843 3654 4863 4865
subst 3657 4843 9 4860 4866
mp 4855 4857 4867
mp 36 669 4868
intro 4869
intro 4870
gen 4871
mp 4847 4854 4872
gen 4873
gen 4874
mp 41 4842 4875
intro 4876
+ 106 18
= 4878 1
+ 486 5
= 4880 1
+ 4249 1
+ 17 106
+ 4883 1
+ 17 107
= 4884 4885
spec 3773 17 3774
spec 4886 1 4887
= 4880 13
spec 1730 5 1731
refl 19
law 4891
subst 4889 18 4249 4890 4892
subst 4881 4882 31 4888 4893
= 1 4880
+ 486 1
+ 106 25
= 4896 4897
= 2190 4269
all 4899
spec 23 17 669
spec 4900 5 4901
spec 4898 1 4902
subst 4895 19 20 4903 4892
subst 4879 19 31 4894 4904
gen 4905
gen 4906
gen 4907
mp 35 4877 4908
intro 4909
+ 17 13
+ 129 17
= 1 4912
spec 4900 1 4901
spec 3772 5 4914
refl 26
law 4916
subst 4913 26 4911 4915 4917
= 4878 107
refl 20
law 4920
subst 4919 8 13 3596 4921
subst 4879 4911 26 4918 4922
subst 4881 20 26 4923 4903
gen 4924
gen 4925
gen 4926
mp 30 4910 4927
intro 4928
+ 18 187
+ 17 3569
= 4930 4931
imp 21 4932
all 4933
+ 8 0
+ 5 1122
= 4935 4936
ind 21
+ 18 0
= 4939 1
= 18 25
= 1 1101
refl 1122
law 4943
subst 4942 1122 1 2266 4944
refl 8
law 4946
subst 4941 1 1122 4945 4947
add0 8
law 4949
subst 4940 8 4936 4948 4950
mp 4937 4938 4951
+ 486 6
= 4953 1
s 19
s 4880
= 4956 1
s 20
s 4878
= 4959 1
+ 17 9
+ 106 4537
= 4962 107
= 1 3581
subst 4964 3569 9 4587 3627
refl 4961
law 4966
subst 4963 9 3569 4965 4967
= 1 4962
addS 17 8
law 4970
subst 4969 4961 4958 4971 4967
subst 4960 4961 4931 4968 4972
= 4956 187
refl 4955
law 4975
subst 4974 19 20 669 4976
subst 4957 4958 4931 4973 4977
addS 18 1
law 4979
subst 4954 4955 4931 4978 4980
intro 4981
gen 4982
mp 4934 4952 4983
gen 4984
gen 4985
mp 24 4929 4986
intro 4987
+ 187 5
= 3569 4989
imp 14 4990
all 4991
= 1122 2
ind 14
+ 0 5
= 1 4995
refl 2
law 4997
subst 4996 2 1 4444 4998
subst 4423 1 2 4999 2266
mp 4993 4994 5000
= 4537 1
s 13
+ 6 17
= 1 5004
spec 11 1 669
spec 10 5 5006
refl 4989
law 5008
subst 5005 4989 5003 5007 5009
= 4537 187
refl 9
law 5012
subst 5011 8 13 669 5013
subst 5002 5003 4989 5010 5014
subst 3582 9 4989 5015 4587
intro 5016
gen 5017
mp 4992 5001 5018
gen 5019
mp 16 4988 5020
intro 5021
+ 6 187
s 3569
= 5023 5024
imp 10 5025
all 5026
+ 187 0
= 5028 2263
ind 10
+ 6 0
= 5031 1
subst 3524 1 1122 4945 3545
add0 187
law 5034
subst 5032 187 2263 5033 5035
mp 5029 5030 5036
+ 162 6
= 5038 1
s 7
s 3583
= 5041 1
s 9
s 4537
= 5044 187
refl 5043
law 5046
subst 5045 9 3569 4965 5047
= 5041 187
refl 5040
law 5050
subst 5049 7 9 669 5051
subst 5042 5043 5024 5048 5052
addS 6 1
law 5054
subst 5039 5040 5024 5053 5055
intro 5056
gen 5057
mp 5027 5037 5058
gen 5059
mp 12 5022 5060
intro 5061
+ 0 187
= 5063 187
imp 3 5064
all 5065
= 2377 0
ind 3
mp 5067 5068 2379
= 2132 1
s 2
s 4995
= 5072 187
refl 5071
law 5074
subst 5073 2 1 669 5075
addS 0 1
law 5077
subst 5070 5071 187 5076 5078
intro 5079
gen 5080
mp 5066 5069 5081
mp 4 5062 5082"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = (Nat.succ n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ n0)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ n0) * n2) + n1) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = n0)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ n1))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n0) * n4) + n3) = (Nat.succ n2)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = n2)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (n3 = (Nat.succ n1)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n3 = (Nat.succ n1))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n0) * n4) + n3) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = n1)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n0) * n4) + n3) = (Nat.succ n2)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = n2)) → False)) → False) → (n1 = n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (0 = (Nat.succ n1))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ n0)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ n0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ n0) * n2) + 0) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (0 = n1)) → False)) → False) → (n1 = n0)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n0) * n4) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = (Nat.succ n2))) → False)) → False) → ((((n0 = n1) → (n3 = 0)) → ((((n0 = n1) → False) → (n3 = (Nat.succ n1))) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = (Nat.succ n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ n0))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) ∧ (∃ n2 : Nat, ((((Nat.succ n0) * n2) + n1) = (Nat.succ n0))))))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = n0))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = n0)) → ((((n0 = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = (Nat.succ 0)))))) → ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n1 + n2)))))) → (n3 = (Nat.succ n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = 0))))) → (n1 = 0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0))) ∧ (∃ n4 : Nat, ((((Nat.succ n0) * n4) + n3) = (Nat.succ n2))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = n2))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → (n3 = (Nat.succ n1))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n3 = (Nat.succ n1))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0))) ∧ (∃ n4 : Nat, ((((Nat.succ n0) * n4) + n3) = (Nat.succ n1))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = n1))) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0))) ∧ (∃ n4 : Nat, ((((Nat.succ n0) * n4) + n3) = (Nat.succ n2))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = n2))) → (n1 = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (0 = (Nat.succ n1))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ n0))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ n0))) ∧ (∃ n2 : Nat, ((((Nat.succ n0) * n2) + 0) = (Nat.succ n1))))))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (0 = n1))) → (n1 = n0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) ∧ (∃ n4 : Nat, ((((Nat.succ n0) * n4) + n2) = (Nat.succ n1))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = n1))) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = (Nat.succ n2)))) → (((n0 = n1) → (n3 = 0)) ∧ (((n0 = n1) → False) → (n3 = (Nat.succ n1))))))))))))) :=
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
