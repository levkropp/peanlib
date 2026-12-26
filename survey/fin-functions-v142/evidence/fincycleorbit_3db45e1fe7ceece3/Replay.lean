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
= 136 2
+ 4 2
= 266 13
imp 267 7
all 268
imp 269 7
imp 265 270
all 271
all 272
all 273
= 3 13
imp 275 7
all 276
imp 277 7
+ 13 2
= 279 0
imp 280 7
all 281
imp 282 7
imp 283 7
imp 278 284
all 285
all 286
v n6
+ 288 4
v n5
= 289 290
+ 288 0
= 292 107
+ 288 13
= 294 2
= 42 190
imp 296 7
all 297
imp 298 7
imp 195 239
+ 205 0
= 301 5
imp 302 7
all 303
imp 304 7
imp 305 7
imp 194 306
imp 307 7
imp 200 308
imp 309 7
imp 300 310
imp 311 7
imp 299 312
= 219 4
imp 314 7
all 315
imp 316 7
imp 317 232
imp 318 7
imp 313 319
imp 320 7
s 288
+ 322 2
= 323 290
imp 324 7
all 325
imp 326 7
= 2 107
imp 327 328
imp 321 329
imp 295 330
imp 293 331
imp 291 332
all 333
all 334
all 335
all 336
all 337
all 338
all 339
= 107 290
= 2 288
imp 341 342
imp 321 343
imp 295 344
imp 293 345
imp 291 346
all 347
all 348
all 349
all 350
all 351
all 352
all 353
s 290
+ 355 2
= 356 288
imp 357 7
all 358
imp 359 7
= 2 190
imp 360 361
imp 321 362
imp 295 363
imp 293 364
imp 291 365
all 366
all 367
all 368
all 369
all 370
all 371
all 372
imp 373 7
imp 354 374
imp 375 7
imp 376 7
imp 340 377
imp 378 7
imp 379 7
imp 287 380
imp 381 7
imp 382 7
imp 274 383
imp 384 7
imp 385 7
imp 264 386
imp 387 7
* 190 13
s 389
= 42 390
imp 391 7
all 392
imp 393 7
* 2 390
+ 395 4
= 0 396
imp 397 7
all 398
imp 399 7
imp 400 7
imp 394 401
imp 402 7
= 3 288
imp 404 7
all 405
imp 406 7
v n7
* 1 408
s 409
= 23 410
imp 411 7
all 412
imp 413 7
v n8
* 2 410
+ 416 13
= 415 417
imp 418 7
all 419
imp 420 7
imp 421 7
imp 414 422
imp 423 7
* 1 4
s 425
= 23 426
imp 427 7
all 428
imp 429 7
* 2 426
+ 431 13
= 107 432
imp 433 7
all 434
imp 435 7
imp 436 7
imp 430 437
imp 438 7
imp 424 439
imp 407 440
all 441
all 442
imp 443 7
imp 403 444
imp 445 7
imp 446 7
all 447
imp 448 7
imp 449 7
all 450
imp 451 7
all 452
all 453
all 454
all 455
* 17 13
s 457
= 356 458
imp 459 7
all 460
imp 461 7
* 2 458
+ 463 290
= 0 464
imp 465 7
all 466
imp 467 7
imp 468 7
imp 462 469
imp 470 7
= 3 290
imp 472 7
all 473
imp 474 7
+ 408 2
= 476 13
imp 477 7
all 478
imp 479 7
= 23 288
imp 481 7
all 482
imp 483 7
s 14
+ 485 2
s 1
* 487 4
s 488
= 486 489
imp 490 7
all 491
imp 492 7
* 2 489
+ 494 14
= 107 495
imp 496 7
all 497
imp 498 7
imp 499 7
imp 493 500
imp 501 7
imp 484 502
imp 480 503
imp 439 504
imp 475 505
all 506
all 507
+ 290 4
+ 509 2
= 510 107
imp 511 7
all 512
imp 513 7
s 509
+ 515 2
* 5 13
s 517
= 516 518
imp 519 7
all 520
imp 521 7
* 2 518
+ 523 509
= 0 524
imp 525 7
all 526
imp 527 7
imp 528 7
imp 522 529
imp 530 7
imp 514 531
imp 508 532
imp 471 533
all 534
all 535
all 536
all 537
all 538
imp 539 7
imp 456 540
imp 541 7
imp 542 7
imp 388 543
imp 544 7"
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
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
= 7 17
imp 223 89
all 224
imp 225 89
imp 200 226
all 227
all 228
s 127
+ 230 1
v n5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 230 5
+ 238 112
= 239 232
* 230 1
+ 241 17
= 242 232
imp 243 204
imp 240 244
imp 237 245
all 246
all 247
all 248
all 249
all 250
all 251
s 112
+ 253 1
= 254 232
imp 255 89
all 256
imp 257 89
* 127 112
+ 259 17
= 260 232
imp 261 89
imp 258 262
imp 263 89
= 7 232
imp 265 89
all 266
imp 267 89
* 127 5
+ 269 1
= 270 232
imp 271 89
imp 268 272
imp 273 89
= 112 5
= 17 1
imp 276 89
imp 275 277
imp 278 89
imp 274 279
imp 264 280
all 281
all 282
all 283
all 284
all 285
all 286
= 17 0
= 5 112
imp 288 289
= 216 112
imp 291 89
all 292
imp 293 89
= 169 112
imp 295 89
all 296
imp 297 89
* 112 1
+ 299 17
= 300 127
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
imp 294 307
imp 308 89
imp 290 309
imp 310 89
= 1 112
imp 288 312
= 7 112
imp 314 89
all 315
imp 316 89
+ 299 5
= 318 127
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 294 325
imp 326 89
imp 313 327
imp 328 89
imp 329 104
imp 311 330
all 331
all 332
all 333
all 334
= 5 0
imp 336 191
= 216 17
imp 338 89
all 339
imp 340 89
+ 70 5
= 342 0
imp 343 89
all 344
imp 345 89
imp 346 89
imp 226 347
imp 348 89
imp 341 349
imp 350 89
imp 337 351
imp 352 89
imp 353 191
all 354
all 355
imp 186 89
imp 357 204
all 358
all 359
s 135
+ 361 1
= 362 18
imp 363 89
all 364
imp 365 89
= 254 17
imp 367 89
all 368
imp 369 89
imp 366 370
all 371
all 372
all 373
= 216 6
imp 375 89
all 376
imp 377 89
all 378
= 216 69
imp 380 89
all 381
imp 382 89
imp 220 383
imp 341 384
all 385
all 386
= 299 17
imp 388 89
all 389
imp 390 89
= 299 69
imp 392 89
all 393
imp 394 89
imp 391 395
all 396
all 397
all 398
imp 173 108
all 400
all 401
= 25 69
imp 403 89
all 404
imp 405 89
imp 220 406
all 407
all 408
= 8 112
imp 410 89
all 411
imp 412 89
= 59 17
imp 414 89
all 415
imp 416 89
imp 413 417
imp 220 418
all 419
imp 121 89
imp 420 421
imp 422 89
imp 423 89
imp 220 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
all 430
= 7 253
imp 432 89
all 433
imp 434 89
* 253 1
+ 436 5
= 437 17
imp 438 89
all 439
imp 440 89
imp 441 89
imp 435 442
imp 443 89
imp 444 89
all 445
imp 446 89
all 447
all 448
* 168 112
s 450
= 7 451
imp 452 89
all 453
imp 454 89
* 451 1
+ 456 5
= 457 127
imp 458 89
all 459
imp 460 89
imp 461 89
imp 455 462
imp 463 89
* 1 451
+ 465 5
= 127 466
imp 467 89
all 468
imp 469 89
imp 470 89
imp 455 471
imp 472 89
imp 464 473
all 474
all 475
all 476
all 477
imp 473 89
all 479
imp 480 89
all 481
all 482
all 483
* 5 5
* 5 485
s 486
= 58 487
imp 488 89
all 489
imp 490 89
imp 220 491
all 492
* 112 17
* 494 59
* 148 70
= 495 496
all 497
all 498
all 499
all 500
= 216 127
imp 502 89
all 503
imp 504 89
= 8 127
imp 506 89
all 507
imp 508 89
= 59 232
imp 510 89
all 511
imp 512 89
imp 509 513
imp 220 514
all 515
= 25 112
imp 517 89
all 518
imp 519 89
* 168 232
s 521
* 522 5
* 253 232
s 524
* 525 1
s 526
= 523 527
imp 528 89
all 529
imp 530 89
imp 531 89
all 532
imp 533 89
imp 226 534
imp 520 535
imp 516 536
imp 505 537
all 538
all 539
all 540
all 541
s 70
* 5 543
+ 544 1
* 17 545
s 546
s 69
* 548 543
= 547 549
all 550
all 551
all 552
= 59 112
imp 554 89
all 555
imp 556 89
imp 204 557
imp 220 558
all 559
* 6 127
s 561
* 562 1
* 253 127
s 564
* 565 17
s 566
= 563 567
imp 568 89
all 569
imp 570 89
imp 317 571
all 572
imp 573 89
all 574
imp 575 89
imp 560 576
imp 341 577
all 578
all 579
s 436
+ 494 5
* 581 582
+ 17 583
* 1 582
+ 585 17
* 586 253
+ 587 5
= 584 588
all 589
all 590
all 591
all 592
= 169 565
imp 594 89
all 595
imp 596 89
* 1 565
+ 598 17
= 232 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 597 604
imp 605 89
* 565 1
= 607 5
imp 608 89
all 609
imp 610 89
+ 232 5
= 612 599
imp 613 89
all 614
imp 615 89
imp 616 89
imp 597 617
imp 618 89
imp 611 619
imp 606 620
all 621
all 622
all 623
all 624
all 625
= 59 127
imp 627 89
all 628
imp 629 89
imp 413 630
imp 220 631
all 632
= 5 599
imp 634 89
all 635
imp 636 89
imp 637 89
imp 597 638
imp 639 89
= 169 232
imp 641 89
all 642
imp 643 89
v n6
* 168 645
s 646
= 7 647
imp 648 89
all 649
imp 650 89
v n7
* 1 647
+ 653 5
= 652 654
imp 655 89
all 656
imp 657 89
imp 658 89
imp 651 659
imp 660 89
= 112 654
imp 662 89
all 663
imp 664 89
imp 665 89
imp 651 666
imp 667 89
imp 661 668
imp 644 669
all 670
all 671
imp 672 89
imp 640 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 413 678
imp 633 679
imp 294 680
all 681
all 682
all 683
all 684
imp 473 509
all 686
all 687
all 688
all 689
= 169 253
imp 691 89
all 692
imp 693 89
+ 436 17
= 695 127
imp 696 89
all 697
imp 698 89
imp 699 89
imp 694 700
imp 701 89
= 437 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 435 707
imp 708 89
imp 709 104
imp 702 710
all 711
all 712
all 713
all 714
imp 473 464
all 716
all 717
all 718
all 719
= 7 565
imp 721 89
all 722
imp 723 89
+ 598 5
= 232 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 724 730
imp 731 89
imp 732 104
imp 606 733
all 734
all 735
all 736
all 737
all 738
= 128 5
imp 740 89
all 741
imp 742 89
* 168 127
s 744
= 7 745
imp 746 89
all 747
imp 748 89
* 1 745
+ 750 5
= 112 751
imp 752 89
all 753
imp 754 89
imp 755 89
imp 749 756
imp 757 89
imp 661 758
imp 644 759
all 760
all 761
imp 762 89
all 763
imp 764 89
imp 743 765
imp 420 766
imp 220 767
all 768
all 769
all 770
all 771
s 238
= 254 773
imp 774 89
all 775
imp 776 89
* 1 773
+ 778 112
= 17 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 777 784
imp 785 89
= 169 645
imp 787 89
all 788
imp 789 89
* 168 652
s 791
= 7 792
imp 793 89
all 794
imp 795 89
v n8
* 1 792
+ 798 5
= 797 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 796 804
imp 805 89
imp 806 473
imp 790 807
all 808
all 809
imp 810 89
imp 786 811
imp 812 89
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
all 819
all 820
all 821
all 822
= 168 0
= 1 6
imp 824 825
= 216 253
imp 827 89
all 828
imp 829 89
= 437 168
imp 831 89
all 832
imp 833 89
imp 834 89
imp 435 835
imp 836 89
imp 830 837
imp 838 89
imp 826 839
imp 840 89
imp 694 841
= 1 5
imp 370 843
imp 844 89
imp 842 845
imp 846 89
imp 847 844
all 848
all 849
all 850
imp 298 825
imp 847 852
all 853
all 854
all 855
= 169 168
imp 857 89
all 858
imp 859 89
= 6 0
imp 861 825
= 216 168
imp 863 89
all 864
imp 865 89
= 7 168
imp 867 89
all 868
imp 869 89
* 168 1
+ 871 5
= 872 168
imp 873 89
all 874
imp 875 89
imp 876 89
imp 870 877
imp 878 89
imp 866 879
imp 880 89
imp 862 881
imp 882 89
imp 860 883
= 169 17
imp 885 89
all 886
imp 887 89
imp 888 843
imp 889 89
imp 884 890
imp 891 89
imp 892 191
all 893
all 894
s 253
+ 896 1
= 897 127
imp 898 89
all 899
imp 900 89
= 112 0
= 5 51
imp 902 903
= 169 127
imp 905 89
all 906
imp 907 89
* 127 1
+ 909 17
= 910 51
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
imp 505 917
imp 918 89
imp 904 919
imp 920 89
= 1 18
imp 902 922
= 7 127
imp 924 89
all 925
imp 926 89
+ 909 5
+ 112 17
= 928 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 505 936
imp 937 89
imp 923 938
imp 939 89
= 1 168
imp 940 941
imp 921 942
imp 901 943
all 944
all 945
all 946
all 947
= 169 230
imp 949 89
all 950
imp 951 89
= 253 0
imp 953 825
= 216 230
imp 955 89
all 956
imp 957 89
= 7 230
imp 959 89
all 960
imp 961 89
+ 241 5
= 963 168
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 958 970
imp 971 89
imp 954 972
imp 973 89
imp 952 974
= 231 17
imp 976 89
all 977
imp 978 89
imp 979 843
imp 980 89
imp 975 981
imp 982 89
= 254 127
imp 984 89
all 985
imp 986 89
= 5 17
imp 987 988
= 5 168
imp 132 990
imp 991 89
imp 989 992
imp 993 89
imp 994 941
imp 983 995
all 996
all 997
all 998
all 999
= 18 1
imp 1001 121
all 1002
all 1003
all 1004
imp 204 89
imp 186 1006
all 1007
all 1008
+ 645 112
= 1010 232
+ 645 17
= 1012 127
+ 645 5
= 1014 1
= 254 230
imp 1016 89
all 1017
imp 1018 89
imp 953 990
= 242 253
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 952 1025
imp 1026 89
imp 958 1027
imp 1028 89
imp 1020 1029
imp 1030 89
imp 1019 1031
= 231 112
imp 1033 89
all 1034
imp 1035 89
imp 1036 988
imp 1037 89
imp 1032 1038
imp 1039 89
s 645
+ 1041 1
= 1042 232
imp 1043 89
all 1044
imp 1045 89
= 1 127
imp 1046 1047
imp 1040 1048
imp 1015 1049
imp 1013 1050
imp 1011 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
= 127 232
= 1 645
imp 1060 1061
imp 1040 1062
imp 1015 1063
imp 1013 1064
imp 1011 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
+ 233 1
= 1074 645
imp 1075 89
all 1076
imp 1077 89
= 1 230
imp 1078 1079
imp 1040 1080
imp 1015 1081
imp 1013 1082
imp 1011 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
* 51 5
s 1092
= 1074 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 232
= 17 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
+ 652 1
= 1107 5
imp 1108 89
all 1109
imp 1110 89
= 7 645
imp 1112 89
all 1113
imp 1114 89
s 6
+ 1116 1
s 168
* 1118 112
s 1119
= 1117 1120
imp 1121 89
all 1122
imp 1123 89
* 1 1120
+ 1125 6
= 127 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1124 1131
imp 1132 89
imp 1115 1133
imp 1111 1134
imp 473 1135
imp 644 1136
all 1137
all 1138
+ 1014 1
= 1140 232
imp 1141 89
all 1142
imp 1143 89
s 1014
+ 1145 1
* 6 17
s 1147
= 1146 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 1014
= 112 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1144 1161
imp 509 1162
all 1163
imp 1139 1164
imp 1106 1165
all 1166
all 1167
all 1168
all 1169
all 1170
+ 232 112
+ 1172 1
= 1173 127
imp 1174 89
all 1175
imp 1176 89
s 1172
+ 1178 1
* 253 5
s 1180
= 1179 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 1172
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
imp 1177 1194
imp 1139 1195
imp 1106 1196
all 1197
all 1198
all 1199
all 1200
all 1201
imp 1202 89
imp 823 1203
imp 1204 89
imp 1000 89
imp 356 1206
imp 1207 89
imp 1208 89
imp 948 1209
imp 1210 89
imp 1211 89
imp 895 1212
imp 1213 89
imp 1214 89
imp 856 1215
imp 1216 89
imp 1217 89
imp 851 1218
imp 1219 89
imp 1091 89
imp 1073 1221
imp 1222 89
imp 1223 89
imp 1059 1224
imp 1225 89
imp 1226 89
imp 1009 1227
imp 1228 89
imp 1229 89
imp 1005 1230
imp 1231 89
imp 1232 89
imp 1220 1233
imp 1234 89
hyp
mp 851 1236 1236
mp 856 1236 1236
mp 895 1236 1236
mp 948 1236 1236
mp 356 1236 1236
mp 1000 1241 1236
intro 1242
mp 1208 1240 1243
intro 1244
mp 1211 1239 1245
intro 1246
mp 1214 1238 1247
intro 1248
mp 1217 1237 1249
intro 1250
mp 1220 1236 1251
mp 1005 1236 1236
mp 1009 1236 1236
mp 1059 1236 1236
mp 1073 1236 1236
mp 1091 1256 1236
intro 1257
mp 1223 1255 1258
intro 1259
mp 1226 1254 1260
intro 1261
mp 1229 1253 1262
intro 1263
mp 1232 1252 1264
intro 1265
mp 1235 1236 1266
mp 823 1236 1236
mp 1202 1268 1236
intro 1269
mp 1205 1267 1270
intro 1271
intro 1272
= 113 112
imp 1274 89
all 1275
imp 1276 89
= 1042 1093
imp 1278 89
all 1279
imp 1280 89
+ 1098 645
= 112 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1281 1287
imp 1288 89
= 232 466
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 455 1294
imp 1295 89
+ 797 1
= 1297 5
imp 1298 89
all 1299
imp 1300 89
= 7 652
imp 1302 89
all 1303
imp 1304 89
= 232 1126
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1124 1310
imp 1311 89
imp 1305 1312
imp 1301 1313
imp 1296 1314
imp 790 1315
all 1316
all 1317
= 8 232
imp 1319 89
all 1320
imp 1321 89
+ 652 5
+ 1323 1
= 1324 645
imp 1325 89
all 1326
imp 1327 89
s 1323
+ 1329 1
= 1330 1148
imp 1331 89
all 1332
imp 1333 89
+ 1153 1323
= 127 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 1328 1342
imp 1322 1343
all 1344
imp 1318 1345
imp 1289 1346
s 652
+ 1348 1
= 1349 1093
imp 1350 89
all 1351
imp 1352 89
+ 1098 652
= 17 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1353 1359
imp 1360 89
= 169 652
imp 1362 89
all 1363
imp 1364 89
v n9
+ 1366 1
= 1367 5
imp 1368 89
all 1369
imp 1370 89
= 7 797
imp 1372 89
all 1373
imp 1374 89
imp 1375 1133
imp 1371 1376
imp 473 1377
imp 1365 1378
all 1379
all 1380
= 8 645
imp 1382 89
all 1383
imp 1384 89
+ 797 5
+ 1386 1
= 1387 652
imp 1388 89
all 1389
imp 1390 89
s 1386
+ 1392 1
= 1393 1148
imp 1394 89
all 1395
imp 1396 89
+ 1153 1386
= 112 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1397 1403
imp 1404 89
imp 1391 1405
imp 1385 1406
all 1407
imp 1381 1408
imp 1361 1409
all 1410
s 797
+ 1412 1
= 1413 1093
imp 1414 89
all 1415
imp 1416 89
+ 1098 797
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
v n10
+ 1426 1
= 1427 5
imp 1428 89
all 1429
imp 1430 89
= 7 1366
imp 1432 89
all 1433
imp 1434 89
imp 1435 1133
imp 1431 1436
imp 473 1437
imp 644 1438
all 1439
all 1440
+ 1366 5
+ 1442 1
= 1443 797
imp 1444 89
all 1445
imp 1446 89
s 1442
+ 1448 1
= 1449 1148
imp 1450 89
all 1451
imp 1452 89
+ 1153 1442
= 112 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
imp 1447 1461
imp 509 1462
all 1463
imp 1441 1464
imp 1425 1465
all 1466
all 1467
s 1366
+ 1469 1
= 1470 1093
imp 1471 89
all 1472
imp 1473 89
+ 1098 1366
= 17 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
v n11
+ 1483 1
= 1484 5
imp 1485 89
all 1486
imp 1487 89
imp 1488 1134
imp 473 1489
imp 644 1490
all 1491
all 1492
+ 1426 5
+ 1494 1
= 1495 232
imp 1496 89
all 1497
imp 1498 89
s 1494
+ 1500 1
= 1501 1148
imp 1502 89
all 1503
imp 1504 89
+ 1153 1494
= 112 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1505 1511
imp 1512 89
imp 1499 1513
imp 509 1514
all 1515
imp 1493 1516
imp 1482 1517
all 1518
all 1519
all 1520
spec 1170 127 1236
spec 1521 112 1522
spec 1468 17 1523
spec 1411 5 1524
spec 1347 1 1525
mp 1106 1526 1236
mp 1139 1527 1236
spec 1163 17 1528
spec 92 17 1236
mp 1277 1529 1530
mp 1177 1531 1236
intro 1532
intro 1533
intro 1534
gen 1535
gen 1536
gen 1537
gen 1538
gen 1539
mp 1202 1273 1540
intro 1541
+ 645 6
+ 1543 1
= 1544 232
imp 1545 89
all 1546
imp 1547 89
s 1543
+ 1549 1
* 1116 17
s 1551
= 1550 1552
imp 1553 89
all 1554
imp 1555 89
* 1 1552
+ 1557 1543
= 112 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1548 1565
imp 927 1566
imp 1163 1567
all 1568
= 2 112
imp 1570 89
all 1571
imp 1572 89
+ 232 0
+ 1574 1
= 1575 127
imp 1576 89
all 1577
imp 1578 89
s 1574
+ 1580 1
= 1581 1093
imp 1582 89
all 1583
imp 1584 89
+ 1098 1574
= 17 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1585 1591
imp 1592 89
imp 1579 1593
imp 1573 1594
ind 1163
* 51 17
s 1597
= 7 1598
imp 1599 89
all 1600
imp 1601 89
* 1 1598
+ 1603 5
= 112 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1602 1609
imp 1610 89
+ 127 0
= 1 1574
add0 127
law 1614
refl 1612
law 1616
subst 1613 1612 127 1615 1617
subst 1611 127 1612 1618 1236
intro 1619
intro 1620
mp 1595 1596 1621
= 1146 232
imp 1623 89
all 1624
imp 1625 89
= 7 1120
imp 1627 89
all 1628
imp 1629 89
+ 1125 5
= 127 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1630 1636
imp 1637 89
+ 232 1
s 1639
+ 232 193
= 1145 1
+ 1 232
+ 51 1643
= 1 1543
= 1543 1
+ 232 216
+ 51 5
+ 645 1648
= 1649 1
+ 51 1639
+ 51 1014
= 1652 216
+ 645 1
+ 1 645
= 1654 1655
spec 15 232 1236
spec 1656 1 1657
refl 1651
law 1659
subst 1653 1639 1643 1658 1660
+ 645 216
+ 51 1654
= 1662 1663
+ 652 8
+ 5 1107
= 1665 1666
all 1667
spec 34 232 1236
spec 1668 51 1669
spec 1664 1 1670
subst 1650 1651 1644 1661 1671
= 1543 1654
= 6 1
+ 1 51
spec 15 1 1236
spec 14 51 1676
+ 5 51
= 1 1678
= 1678 1
+ 1 0
s 1681
+ 5 0
s 1683
= 1684 193
add0 1
law 1686
refl 1682
law 1688
subst 1685 1681 1 1687 1689
addS 1 0
law 1691
subst 1680 1682 193 1690 1692
refl 1675
law 1694
subst 1679 1675 193 1693 1695
subst 1674 1675 216 1677 1696
refl 1641
law 1698
subst 1673 193 216 1697 1699
subst 1646 1647 1644 1672 1700
subst 1645 1641 1644 1701 1699
+ 1643 51
+ 5 645
+ 1704 51
= 1705 1
+ 51 232
+ 1 1707
+ 5 216
+ 51 8
= 1709 1710
spec 34 1 1236
spec 33 51 1712
spec 1711 232 1713
+ 232 51
+ 1 1715
+ 645 51
+ 5 1717
= 1718 8
spec 1656 51 1657
refl 1716
law 1721
subst 1719 1715 1707 1720 1722
+ 1704 1
+ 5 1654
= 1724 1725
spec 23 1 1236
spec 22 232 1727
spec 1726 51 1728
subst 1706 1716 1708 1723 1729
subst 1706 1708 1644 1714 1730
s 1643
= 1 1705
+ 1643 0
s 1734
+ 1704 0
s 1736
= 1737 193
add0 1643
law 1739
refl 1735
law 1741
subst 1738 1734 1643 1740 1742
addS 1643 0
law 1744
subst 1706 1735 1732 1743 1745
refl 1703
law 1747
subst 1733 1703 1732 1746 1748
= 1145 193
refl 1640
law 1751
subst 1750 1639 1643 1658 1752
subst 1642 1732 1703 1749 1753
subst 1642 1703 1644 1731 1754
subst 1642 1644 1641 1702 1755
= 1654 1014
imp 1757 89
all 1758
imp 1759 89
= 232 751
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 749 1765
imp 1766 89
* 1118 127
s 1768
= 1117 1769
imp 1770 89
all 1771
imp 1772 89
* 1 1769
+ 1774 6
= 232 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1773 1780
imp 1781 89
imp 1305 1782
imp 1301 1783
imp 1767 1784
imp 790 1785
all 1786
spec 1787 1 1236
spec 1137 1639 1788
mp 927 1789 1236
= 25 168
imp 1791 89
all 1792
imp 1793 89
imp 186 108
imp 1794 1795
spec 125 1 1236
spec 124 193 1797
spec 1796 112 1798
spec 102 1 1236
mp 102 1799 1800
mp 927 1801 1236
mp 509 1236 1802
= 1140 1145
imp 1804 89
all 1805
imp 1806 89
+ 652 17
+ 1808 1
s 1808
= 1809 1810
imp 1811 89
all 1812
imp 1813 89
+ 1810 1
= 1815 5
imp 1816 89
all 1817
imp 1818 89
= 1809 5
imp 1820 89
all 1821
imp 1822 89
imp 1819 1823
imp 1814 1824
+ 797 112
+ 1826 1
= 1827 17
imp 1828 89
all 1829
imp 1830 89
= 1827 5
imp 1832 89
all 1833
imp 1834 89
imp 108 1835
imp 1831 1836
all 1837
spec 125 1639 1236
spec 1838 1640 1839
spec 1825 127 1840
spec 102 1639 1236
mp 1807 1841 1842
mp 1626 1843 1236
mp 1144 1803 1844
mp 1161 1790 1845
+ 645 0
+ 1847 1
= 1848 1014
imp 1849 89
all 1850
imp 1851 89
= 1654 1847
imp 1853 89
all 1854
imp 1855 89
+ 652 0
= 1107 1857
imp 1858 89
all 1859
imp 1860 89
+ 1857 1
= 1862 5
imp 1863 89
all 1864
imp 1865 89
imp 1866 1111
imp 1861 1867
= 1297 17
imp 1869 89
all 1870
imp 1871 89
imp 108 1301
imp 1872 1873
all 1874
spec 125 232 1236
spec 1875 1574 1876
spec 1868 1639 1877
= 232 1574
= 645 1
imp 1880 1111
spec 110 232 1236
spec 1881 1574 1882
= 1 1847
add0 232
law 1885
refl 1574
law 1887
subst 1884 1574 232 1886 1888
mp 1879 1883 1889
mp 1856 1878 1890
= 1140 1014
imp 1892 89
all 1893
imp 1894 89
= 1862 1808
imp 1896 89
all 1897
imp 1898 89
imp 1823 1866
imp 1899 1900
+ 797 0
+ 1902 1
= 1903 17
imp 1904 89
all 1905
imp 1906 89
= 1903 5
imp 1908 89
all 1909
imp 1910 89
imp 108 1911
imp 1907 1912
all 1913
spec 125 1574 1236
spec 1914 1639 1915
spec 1901 1639 1916
= 1654 645
imp 1918 89
all 1919
imp 1920 89
= 1107 652
imp 1922 89
all 1923
imp 1924 89
= 1862 1323
imp 1926 89
all 1927
imp 1928 89
imp 97 1929
imp 1925 1930
= 1297 797
imp 1932 89
all 1933
imp 1934 89
+ 797 17
+ 1936 1
= 1937 1386
imp 1938 89
all 1939
imp 1940 89
imp 108 1941
imp 1935 1942
all 1943
= 1367 112
imp 1945 89
all 1946
imp 1947 89
+ 1366 17
+ 1949 1
= 1950 135
imp 1951 89
all 1952
imp 1953 89
imp 108 1954
imp 1948 1955
all 1956
all 1957
spec 144 232 1236
spec 1958 232 1959
spec 1944 0 1960
spec 1931 1 1961
spec 92 232 1236
mp 1921 1962 1963
spec 97 1 1236
mp 97 1964 1965
mp 1852 1917 1966
= 1639 1639
imp 1015 1823
spec 110 1639 1236
spec 1969 1639 1970
refl 1639
law 1972
mp 1968 1971 1973
mp 1895 1967 1974
mp 1852 1891 1975
mp 1760 1846 1976
mp 1626 1977 1236
subst 1638 1640 1641 1756 1978
intro 1979
= 1 1145
subst 1981 1640 1644 1755 1752
subst 1646 1644 1640 1982 1701
subst 1385 1641 1640 1983 1236
mp 1626 1980 1984
intro 1985
mp 927 1986 1236
intro 1987
intro 1988
intro 1989
gen 1990
mp 1569 1622 1991
intro 1992
intro 1993
gen 1994
gen 1995
gen 1996
gen 1997
gen 1998
mp 1171 1542 1999
intro 2000
= 1808 1
+ 645 168
+ 652 253
= 2004 193
= 2004 1
+ 17 645
+ 51 2007
s 1012
+ 652 112
s 2010
= 1 2011
= 2011 1
+ 2007 51
+ 112 652
+ 2015 51
= 2016 1
+ 51 645
+ 17 2018
+ 112 216
+ 51 113
= 2020 2021
+ 127 8
+ 5 128
= 2023 2024
all 2025
spec 34 17 1236
spec 2026 51 2027
spec 2022 645 2028
+ 17 1717
+ 652 51
+ 112 2031
= 2032 113
+ 1 652
= 1107 2034
spec 15 645 1236
spec 2035 51 2036
refl 2030
law 2038
subst 2033 1717 2018 2037 2039
+ 2015 1
+ 112 1107
= 2041 2042
+ 127 5
+ 2044 1
= 2045 2023
all 2046
spec 23 17 1236
spec 2047 645 2048
spec 2043 51 2049
subst 2017 2030 2019 2040 2050
subst 2017 2019 2008 2029 2051
s 2007
= 1 2016
+ 2007 0
s 2055
+ 2015 0
s 2057
= 2058 193
add0 2007
law 2060
refl 2056
law 2062
subst 2059 2055 2007 2061 2063
addS 2007 0
law 2065
subst 2017 2056 2053 2064 2066
refl 2014
law 2068
subst 2054 2014 2053 2067 2069
= 2011 193
spec 2035 17 2036
refl 2009
law 2073
subst 2071 1012 2007 2072 2074
subst 2013 2053 2014 2070 2075
subst 2013 2014 2008 2052 2076
subst 2012 2009 2008 2077 2074
+ 51 17
+ 645 2079
+ 51 112
+ 652 2081
= 2082 1
+ 51 1012
+ 51 2010
= 2085 216
refl 2084
law 2087
subst 2086 1012 2007 2072 2088
+ 652 216
+ 51 1107
= 2090 2091
+ 797 8
+ 5 1297
= 2093 2094
all 2095
spec 34 645 1236
spec 2096 51 2097
spec 2092 17 2098
subst 2083 2084 2008 2089 2099
= 2004 1107
= 253 1
+ 17 51
+ 1 112
= 113 2104
spec 15 17 1236
spec 2105 51 2106
+ 112 51
= 1 2108
= 2108 1
+ 17 0
s 2111
+ 112 0
s 2113
= 2114 193
add0 17
law 2116
refl 2112
law 2118
subst 2115 2111 17 2117 2119
addS 17 0
law 2121
subst 2110 2112 168 2120 2122
refl 2103
law 2124
subst 2109 2103 168 2123 2125
subst 2102 2103 2079 2107 2126
refl 2003
law 2128
subst 2101 168 2079 2127 2129
subst 2006 2080 2008 2100 2130
subst 2006 2008 2009 2078 2131
subst 2005 1012 127 1236 2132
= 1107 2004
= 1 17
refl 5
law 2136
subst 2135 5 168 1236 2137
subst 2134 168 5 2138 2129
subst 2002 2003 230 2133 2139
= 1 1808
refl 1014
law 2142
subst 2141 1014 1 1236 2143
subst 104 1014 230 2140 2144
intro 2145
= 230 0
= 1 253
imp 2147 2148
= 216 233
imp 2150 89
all 2151
imp 2152 89
= 7 233
imp 2154 89
all 2155
imp 2156 89
* 233 1
+ 2158 5
= 2159 230
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
imp 2153 2166
imp 2167 89
imp 2149 2168
imp 2169 89
imp 237 2170
= 1074 127
imp 2172 89
all 2173
imp 2174 89
imp 2175 312
imp 2176 89
imp 2171 2177
imp 2178 89
= 231 232
imp 2180 89
all 2181
imp 2182 89
imp 2183 2148
imp 2179 2184
= 169 1041
imp 2186 89
all 2187
imp 2188 89
= 233 0
imp 2190 825
= 216 1041
imp 2192 89
all 2193
imp 2194 89
= 7 1041
imp 2196 89
all 2197
imp 2198 89
* 1041 1
+ 2200 5
= 2201 168
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2199 2206
imp 2207 89
imp 2195 2208
imp 2209 89
imp 2191 2210
imp 2211 89
imp 2189 2212
= 1042 17
imp 2214 89
all 2215
imp 2216 89
imp 2217 843
imp 2218 89
imp 2213 2219
imp 2220 89
imp 790 825
imp 2221 2222
all 2223
spec 855 112 1236
spec 2224 17 2225
spec 2185 5 2226
mp 1040 2227 1236
mp 987 2228 1236
mp 990 2146 2229
intro 2230
s 2015
+ 2232 1
+ 127 652
= 2233 2234
imp 2235 89
all 2236
imp 2237 89
s 2044
+ 2239 1
= 2240 612
imp 2241 89
all 2242
imp 2243 89
imp 2244 2183
s 612
+ 2246 1
= 2247 18
imp 2248 89
all 2249
imp 2250 89
= 1074 17
imp 2252 89
all 2253
imp 2254 89
imp 2251 2255
all 2256
spec 373 17 1236
spec 2257 112 2258
spec 2245 645 2259
+ 127 797
s 2261
+ 2262 1
= 2263 5
imp 2264 89
all 2265
imp 2266 89
+ 112 645
spec 2035 112 2036
+ 797 232
= 7 2270
imp 2271 89
all 2272
imp 2273 89
+ 797 127
s 2275
+ 2276 1
= 2277 5
imp 2278 89
all 2279
imp 2280 89
+ 652 127
= 1 2282
refl 1010
law 2284
subst 2283 1010 232 1236 2285
= 1 2010
refl 1012
law 2288
subst 2287 1012 127 1236 2289
subst 1305 127 1012 2290 1236
subst 2281 232 1010 2286 2291
subst 2274 1012 2007 2072 2292
subst 2267 1010 2268 2269 2293
mp 2238 2260 2294
mp 987 2231 2295
intro 2296
intro 2297
intro 2298
intro 2299
intro 2300
gen 2301
gen 2302
gen 2303
gen 2304
gen 2305
gen 2306
gen 2307
mp 1091 2001 2308
intro 2309
= 112 17
subst 2135 5 0 1236 2137
add0 645
law 2313
subst 1922 0 5 2312 2314
subst 104 1014 645 2315 2144
intro 2316
= 231 230
imp 2318 89
all 2319
imp 2320 89
= 5 253
imp 953 2322
= 242 230
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 952 2328
imp 2329 89
imp 958 2330
imp 2331 89
imp 2323 2332
imp 2333 89
imp 2321 2334
= 231 127
imp 2336 89
all 2337
imp 2338 89
imp 2339 289
imp 2340 89
imp 2335 2341
imp 2342 89
= 1074 233
imp 2344 89
all 2345
imp 2346 89
imp 2147 1079
= 2159 233
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2157 2353
imp 2354 89
imp 2153 2355
imp 2356 89
imp 2348 2357
imp 2358 89
imp 2347 2359
= 1074 232
imp 2361 89
all 2362
imp 2363 89
imp 2364 1047
imp 2365 89
imp 2360 2366
imp 2367 89
imp 2368 191
spec 894 112 1236
spec 2369 5 2370
= 17 193
imp 2147 2372
= 254 233
imp 2374 89
all 2375
imp 2376 89
+ 2158 112
= 2378 6
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2153 2385
imp 2386 89
imp 2373 2387
imp 2388 89
imp 2157 2389
= 1074 5
imp 2391 89
all 2392
imp 2393 89
imp 2394 276
imp 2395 89
imp 2390 2396
imp 2397 89
refl 112
law 2399
subst 1047 112 17 1236 2400
subst 2398 17 112 2401 1236
mp 2343 2371 2402
mp 336 2317 2403
intro 2404
= 1010 1012
+ 1 127
= 2407 2104
= 127 112
imp 2408 2409
= 1643 13
= 232 5
imp 2411 2412
all 2413
spec 46 112 1236
spec 2414 17 2415
spec 2410 645 2416
= 2282 1
= 1 232
refl 127
law 2420
subst 2419 127 232 1236 2421
subst 1880 127 1012 2290 2422
subst 2418 232 1012 2423 1236
mp 2406 2417 2424
mp 2311 2405 2425
intro 2426
intro 2427
intro 2428
intro 2429
intro 2430
gen 2431
gen 2432
gen 2433
gen 2434
gen 2435
gen 2436
gen 2437
mp 1073 2310 2438
intro 2439
= 1107 2010
imp 2179 2176
imp 2221 2218
all 2443
spec 850 112 1236
spec 2444 17 2445
spec 2442 5 2446
mp 1040 2447 1236
mp 1036 2448 1236
subst 2135 5 17 2449 2137
subst 2441 17 5 2450 2289
subst 2002 1012 127 1236 2451
subst 104 1014 127 2452 2144
intro 2453
s 2234
+ 2455 1
= 2456 2015
imp 2457 89
all 2458
imp 2459 89
= 2247 2044
imp 2461 89
all 2462
imp 2463 89
imp 2464 2175
= 1146 18
imp 2466 89
all 2467
imp 2468 89
imp 2469 2217
all 2470
spec 373 112 1236
spec 2471 17 2472
spec 2465 645 2473
+ 232 797
s 2475
+ 2476 1
= 2477 5
imp 2478 89
all 2479
imp 2480 89
= 7 2275
imp 2482 89
all 2483
imp 2484 89
s 2270
+ 2486 1
= 2487 5
imp 2488 89
all 2489
imp 2490 89
subst 1115 232 1010 2286 1236
subst 2491 127 1012 2290 2492
subst 2485 1010 2268 2269 2493
subst 2481 1012 2007 2072 2494
mp 2460 2474 2495
mp 1036 2454 2496
intro 2497
intro 2498
intro 2499
intro 2500
intro 2501
gen 2502
gen 2503
gen 2504
gen 2505
gen 2506
gen 2507
gen 2508
mp 1059 2440 2509
intro 2510
spec 181 5 1236
= 254 5
imp 2513 89
all 2514
imp 2515 89
imp 108 2516
imp 370 2517
= 231 5
imp 2519 89
all 2520
imp 2521 89
imp 108 2522
imp 979 2523
all 2524
spec 125 6 1236
spec 2525 1 2526
spec 2518 5 2527
mp 186 2528 1236
mp 204 2529 1236
mp 888 2512 2530
intro 2531
intro 2532
gen 2533
gen 2534
mp 1009 2511 2535
intro 2536
+ 2113 1
= 2538 929
imp 2539 89
all 2540
imp 2541 89
= 113 2113
imp 2543 89
all 2544
imp 2545 89
= 128 1612
imp 2547 89
all 2548
imp 2549 89
+ 1612 1
= 2551 5
imp 2552 89
all 2553
imp 2554 89
imp 2555 743
imp 2550 2556
= 1639 17
imp 2558 89
all 2559
imp 2560 89
= 1639 5
imp 2562 89
all 2563
imp 2564 89
imp 108 2565
imp 2561 2566
all 2567
spec 125 17 1236
spec 2568 2111 2569
spec 2557 18 2570
= 17 2111
= 112 1
imp 2573 743
spec 110 17 1236
spec 2574 2111 2575
= 1 2113
refl 2111
law 2578
subst 2577 2111 17 2117 2579
mp 2572 2576 2580
mp 2546 2571 2581
+ 929 1
= 2583 929
imp 2584 89
all 2585
imp 2586 89
+ 127 112
= 2551 2588
imp 2589 89
all 2590
imp 2591 89
+ 2588 1
= 2593 5
imp 2594 89
all 2595
imp 2596 89
imp 2597 2555
imp 2592 2598
= 1575 17
imp 2600 89
all 2601
imp 2602 89
= 1575 5
imp 2604 89
all 2605
imp 2606 89
imp 108 2607
imp 2603 2608
all 2609
spec 125 2111 1236
spec 2610 18 2611
spec 2599 18 2612
= 2 17
imp 2614 89
all 2615
imp 2616 89
= 128 127
imp 2618 89
all 2619
imp 2620 89
= 2551 2044
imp 2622 89
all 2623
imp 2624 89
imp 97 2625
imp 2621 2626
= 1639 232
imp 2628 89
all 2629
imp 2630 89
+ 232 17
+ 2632 1
= 2633 612
imp 2634 89
all 2635
imp 2636 89
imp 108 2637
imp 2631 2638
all 2639
= 1654 112
imp 2641 89
all 2642
imp 2643 89
+ 1012 1
= 2645 135
imp 2646 89
all 2647
imp 2648 89
imp 108 2649
imp 2644 2650
all 2651
all 2652
spec 144 17 1236
spec 2653 17 2654
spec 2640 0 2655
spec 2627 5 2656
mp 1277 2657 1530
spec 97 5 1236
mp 2617 2658 2659
mp 2542 2613 2660
= 18 18
= 929 1
imp 2663 2597
spec 110 18 1236
spec 2664 18 2665
refl 18
law 2667
mp 2662 2666 2668
mp 2587 2661 2669
mp 2542 2582 2670
subst 743 18 1 1236 2671
intro 2672
gen 2673
gen 2674
gen 2675
mp 1005 2537 2676
intro 2677
imp 987 89
imp 2147 941
= 2159 253
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2157 2685
imp 2686 89
imp 2153 2687
imp 2688 89
imp 2680 2689
imp 2690 89
imp 2377 2691
= 1074 112
imp 2693 89
all 2694
imp 2695 89
imp 2696 2135
imp 2697 89
imp 2692 2698
imp 2699 89
imp 2700 2697
spec 2444 5 2445
spec 2701 1 2702
mp 983 2703 1236
= 1074 6
imp 2705 89
all 2706
imp 2707 89
imp 2565 2708
spec 175 112 1236
spec 2709 17 2710
mp 132 2711 1236
subst 2394 168 5 2138 2712
mp 979 2704 2713
subst 104 5 168 1236 2714
intro 2715
mp 991 1236 1236
intro 2717
intro 2718
mp 993 1236 2719
intro 2720
dne 2721
mp 132 2722 1236
mp 990 2716 2723
intro 2724
imp 2522 89
imp 2726 509
spec 359 17 1236
spec 2727 112 2728
mp 2679 2729 1236
mp 132 2725 2730
mp 941 1236 2731
intro 2732
imp 953 941
= 963 253
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 962 2739
imp 2740 89
imp 958 2741
imp 2742 89
imp 2734 2743
imp 2744 89
imp 1019 2745
imp 1036 2135
imp 2747 89
imp 2746 2748
imp 2749 89
spec 2185 1 2226
imp 2147 194
= 169 233
imp 2753 89
all 2754
imp 2755 89
+ 2158 17
= 2757 6
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2756 2762
imp 2763 89
imp 2153 2764
imp 2765 89
imp 2752 2766
imp 2767 89
imp 2157 2768
imp 2394 104
imp 2770 89
imp 2769 2771
imp 2772 89
subst 2773 5 17 1236 1236
mp 2750 2751 2774
mp 987 2775 1236
intro 2776
mp 989 1236 1236
intro 2778
intro 2779
mp 993 1236 2780
intro 2781
dne 2782
mp 987 2783 1236
mp 988 2777 2784
mp 941 1236 2785
intro 2786
mp 2679 2733 2787
intro 2788
dne 2789
intro 2790
intro 2791
gen 2792
gen 2793
gen 2794
gen 2795
mp 1000 2678 2796
intro 2797
imp 288 191
= 318 0
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 317 2804
imp 2805 89
imp 294 2806
imp 2807 89
imp 2799 2808
imp 2809 89
imp 2810 191
spec 355 5 1236
spec 2811 1 2812
mp 353 2813 1236
intro 2814
gen 2815
gen 2816
mp 356 2798 2817
intro 2818
= 168 168
imp 902 2820
+ 909 253
= 2822 253
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 901 2827
imp 2828 89
imp 505 2829
imp 2830 89
imp 2821 2831
imp 2832 89
imp 902 941
= 928 253
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 927 2839
imp 2840 89
imp 505 2841
imp 2842 89
imp 2834 2843
imp 2844 89
= 127 0
imp 2846 2322
= 216 232
imp 2848 89
all 2849
imp 2850 89
* 232 1
+ 2852 17
= 2853 230
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 644 2858
imp 2859 89
imp 2851 2860
imp 2861 89
imp 2847 2862
imp 2863 89
imp 2846 2148
+ 2852 5
= 2866 230
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 268 2871
imp 2872 89
imp 2851 2873
imp 2874 89
imp 2865 2875
imp 2876 89
imp 2877 104
imp 2864 2878
= 232 0
= 5 230
imp 2880 2881
= 216 645
imp 2883 89
all 2884
imp 2885 89
* 645 1
+ 2887 17
= 2888 233
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 790 2893
imp 2894 89
imp 2886 2895
imp 2896 89
imp 2882 2897
imp 2898 89
imp 2880 1079
+ 2887 5
= 2901 233
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 1115 2906
imp 2907 89
imp 2886 2908
imp 2909 89
imp 2900 2910
imp 2911 89
imp 2912 104
imp 2899 2913
all 2914
= 5 233
imp 288 2916
= 300 1041
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 298 2922
imp 2923 89
imp 294 2924
imp 2925 89
imp 2917 2926
imp 2927 89
= 1 233
imp 288 2929
= 318 1041
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 317 2935
imp 2936 89
imp 294 2937
imp 2938 89
imp 2930 2939
imp 2940 89
imp 2941 104
imp 2928 2942
all 2943
all 2944
spec 334 168 1236
spec 2945 112 2946
spec 2915 1 2947
spec 2879 168 2948
imp 2846 104
= 2853 5
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 644 2955
imp 2956 89
imp 2851 2957
imp 2958 89
imp 2950 2959
imp 2960 89
refl 168
law 2962
subst 2148 168 2079 2127 2963
subst 2110 2079 168 2964 2107
= 113 2108
subst 2135 5 51 1236 2137
subst 2966 51 5 2967 2125
subst 2663 2103 168 2965 2968
subst 2961 18 168 2969 1236
mp 2845 2949 2970
intro 2963
mp 2821 1236 2972
mp 901 1236 1236
* 112 0
+ 2975 168
= 2976 168
spec 2824 0 1236
* 127 0
+ 2979 253
= 2980 1
+ 0 2079
spec 3 2079 1236
+ 0 168
+ 0 253
= 2985 2
refl 2984
law 2987
subst 2986 168 2079 2127 2988
+ 1 253
= 2980 2990
mul0 112
law 2992
refl 2976
law 2994
subst 2991 2975 0 2993 2995
subst 2981 2984 2982 2989 2996
subst 2981 2982 2079 2983 2997
subst 2981 2079 168 2964 2998
mp 2977 2978 2999
intro 3000
mp 2826 2974 3001
intro 3002
intro 3003
mp 2830 2973 3004
intro 3005
mp 2833 2971 3006
intro 3007
= 51 51
imp 902 3009
s 51
+ 3011 1
= 3012 127
imp 3013 89
all 3014
imp 3015 89
+ 909 51
= 3017 51
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3016 3022
imp 3023 89
imp 505 3024
imp 3025 89
imp 3010 3026
imp 3027 89
= 17 51
imp 2846 3029
+ 2852 112
= 3031 51
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 258 3036
imp 3037 89
imp 2851 3038
imp 3039 89
imp 3030 3040
imp 3041 89
= 1 51
imp 2846 3043
= 2866 51
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 268 3049
imp 3050 89
imp 2851 3051
imp 3052 89
imp 3044 3053
imp 3054 89
imp 3055 276
imp 3042 3056
imp 2880 903
= 2888 51
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 790 3063
imp 3064 89
imp 2886 3065
imp 3066 89
imp 3058 3067
imp 3068 89
imp 2880 3043
= 2901 51
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 1115 3075
imp 3076 89
imp 2886 3077
imp 3078 89
imp 3070 3079
imp 3080 89
imp 3081 104
imp 3069 3082
all 3083
imp 288 903
= 300 51
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 298 3090
imp 3091 89
imp 294 3092
imp 3093 89
imp 3085 3094
imp 3095 89
imp 288 3043
= 318 51
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 317 3102
imp 3103 89
imp 294 3104
imp 3105 89
imp 3097 3106
imp 3107 89
imp 3108 104
imp 3096 3109
all 3110
all 3111
spec 334 51 1236
spec 3112 112 3113
spec 3084 5 3114
spec 3057 51 3115
mp 921 3116 1236
refl 51
law 3118
intro 3119
mp 3010 1236 3120
= 3012 896
imp 3122 89
all 3123
imp 3124 89
s 230
= 3012 3126
imp 3127 89
all 3128
imp 3129 89
+ 3126 1
= 3131 5
imp 3132 89
all 3133
imp 3134 89
= 3012 5
imp 3136 89
all 3137
imp 3138 89
imp 3135 3139
imp 3130 3140
= 3012 17
imp 3142 89
all 3143
imp 3144 89
imp 108 3139
imp 3145 3146
all 3147
spec 125 3011 1236
spec 3148 1118 3149
spec 3141 112 3150
= 3012 6
imp 3152 89
all 3153
imp 3154 89
imp 220 3155
spec 175 51 1236
spec 3156 168 3157
imp 97 378
spec 175 0 1236
spec 3159 17 3160
spec 97 17 1236
mp 1573 3161 3162
mp 830 3158 3163
mp 3125 3151 3164
mp 901 3165 1236
mp 3016 1236 3166
+ 2975 51
= 3168 51
spec 3019 0 1236
+ 2979 51
= 3171 1
+ 0 51
spec 3 51 1236
= 3171 1675
refl 3168
law 3176
subst 3175 2975 0 2993 3177
subst 3172 3173 51 3174 3178
mp 3169 3170 3179
intro 3180
mp 3021 3167 3181
intro 3182
intro 3183
mp 3025 3121 3184
intro 3185
mp 3028 3117 3186
mp 903 3008 3187
intro 3188
intro 3189
intro 3190
gen 3191
gen 3192
gen 3193
gen 3194
mp 948 2819 3195
intro 3196
= 0 6
imp 861 3198
+ 871 0
= 3200 168
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 866 3205
imp 3206 89
imp 866 3207
imp 3208 89
imp 3199 3209
imp 3210 89
imp 824 990
= 695 253
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 694 3217
imp 3218 89
imp 830 3219
imp 3220 89
imp 3212 3221
imp 3222 89
imp 824 941
= 437 253
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 435 3229
imp 3230 89
imp 830 3231
imp 3232 89
imp 3224 3233
imp 3234 89
imp 3235 104
imp 3223 3236
imp 953 2148
= 963 230
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 962 3243
imp 3244 89
imp 958 3245
imp 3246 89
imp 3238 3247
imp 3248 89
imp 3249 104
imp 2334 3250
all 3251
imp 288 2881
= 300 233
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 298 3258
imp 3259 89
imp 294 3260
imp 3261 89
imp 3253 3262
imp 3263 89
imp 288 1079
= 318 233
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 317 3270
imp 3271 89
imp 294 3272
imp 3273 89
imp 3265 3274
imp 3275 89
imp 3276 104
imp 3264 3277
all 3278
all 3279
spec 334 6 1236
spec 3280 6 3281
spec 3252 1 3282
spec 3237 0 3283
mp 884 1236 1236
intro 3285
intro 3286
mp 891 1236 3287
intro 3288
dne 3289
spec 92 6 1236
mp 860 3290 3291
mp 883 3284 3292
refl 6
law 3294
subst 941 6 0 1236 3295
intro 3296
mp 3199 1236 3297
mp 866 1236 1236
* 6 51
+ 3300 0
= 3301 6
spec 3202 51 1236
* 168 51
+ 3304 0
= 3305 1
= 168 1
= 25 42
spec 15 5 1236
spec 3308 51 3309
= 1 2103
= 2103 1
= 2112 193
add0 5
law 3314
refl 1684
law 3316
subst 3313 1683 5 3315 3317
addS 5 0
law 3319
subst 3312 1684 6 3318 3320
refl 1678
law 3322
subst 3311 1678 6 3321 3323
subst 3307 1678 1648 3310 3324
subst 941 6 1648 3325 3295
+ 1648 0
add0 1648
law 3328
= 3305 1681
= 3304 1
* 1648 51
* 2079 51
= 3333 1
* 51 51
* 5 51
+ 3335 3336
* 17 51
+ 3335 3338
= 3339 1
+ 51 3336
+ 51 3338
= 3342 216
spec 53 5 1236
refl 3341
law 3345
subst 3343 3336 5 3344 3346
+ 1 3338
= 3339 3348
spec 56 51 1236
refl 3337
law 3351
subst 3349 3335 51 3350 3352
subst 3340 3341 1648 3347 3353
* 2079 1
+ 55 70
= 3355 3356
* 1648 1
+ 55 59
= 3358 3359
all 3360
spec 80 51 1236
spec 3361 5 3362
spec 3357 51 3363
subst 3334 3337 1648 3354 3364
= 3304 52
refl 3300
law 3367
subst 3366 6 1648 3325 3368
subst 3331 3332 1648 3365 3369
refl 3301
law 3371
subst 3330 3300 1648 3370 3372
subst 3306 3327 1648 3329 3373
subst 3306 1648 6 3326 3374
mp 3302 3303 3375
intro 3376
mp 3204 3299 3377
intro 3378
intro 3379
mp 3208 3298 3380
intro 3381
mp 3211 3293 3382
intro 3383
gen 3384
gen 3385
mp 895 3197 3386
intro 3387
= 6 6
imp 824 3389
+ 1118 1
= 3391 253
imp 3392 89
all 3393
imp 3394 89
+ 436 168
= 3396 168
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 830 3403
imp 3404 89
imp 3390 3405
imp 3406 89
imp 2745 104
imp 1031 3408
imp 2147 2322
= 2757 230
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 2756 3415
imp 3416 89
imp 2153 3417
imp 3418 89
imp 3410 3419
imp 3420 89
imp 2170 104
imp 3421 3422
all 3423
spec 3280 168 3281
spec 3424 1 3425
spec 3409 6 3426
mp 842 1236 1236
intro 3428
intro 3429
mp 846 1236 3430
intro 3431
dne 3432
= 113 253
imp 3434 89
all 3435
imp 3436 89
imp 743 2516
imp 987 3438
spec 2525 17 2526
spec 3439 168 3440
mp 298 3441 1236
spec 102 17 1236
mp 3437 3442 3443
mp 694 3433 3444
mp 841 3427 3445
intro 3295
mp 3390 1236 3447
= 897 6
imp 3449 89
all 3450
imp 3451 89
imp 2516 3452
spec 175 6 1236
spec 3453 17 3454
mp 298 3455 1236
mp 3395 1236 3456
* 168 0
+ 3458 6
= 3459 6
spec 3398 0 1236
* 253 0
+ 3462 168
= 3463 1
+ 0 1648
spec 3 1648 1236
+ 0 6
= 2984 2
refl 3467
law 3469
subst 3468 6 1648 3325 3470
+ 1 168
= 3463 3472
= 3462 1
* 2079 0
mul0 2079
law 3476
* 1 0
= 3462 3478
refl 3458
law 3480
subst 3479 168 2079 2127 3481
subst 3474 3475 0 3477 3482
refl 3459
law 3484
subst 3473 3458 0 3483 3485
subst 3464 3467 3465 3471 3486
subst 3464 3465 1648 3466 3487
subst 3464 1648 6 3326 3488
mp 3460 3461 3489
intro 3490
mp 3400 3457 3491
intro 3492
intro 3493
mp 3404 3448 3494
intro 3495
mp 3407 3446 3496
intro 3497
intro 3498
gen 3499
gen 3500
gen 3501
mp 856 3388 3502
intro 3503
mp 844 1236 1236
intro 3505
intro 3506
mp 846 1236 3507
intro 3508
dne 3509
mp 370 3510 1236
intro 3511
intro 3512
gen 3513
gen 3514
gen 3515
mp 851 3504 3516
intro 3517
imp 509 417
imp 220 3519
all 3520
= 2633 5
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3521 3526
imp 3527 89
imp 3528 89
imp 220 3529
imp 3530 89
imp 3531 89
all 3532
+ 1010 1
= 3534 5
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 420 3539
imp 3540 89
imp 3541 89
imp 220 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
spec 430 113 1236
spec 3547 5 3548
* 233 5
s 3550
= 231 3551
imp 3552 89
all 3553
imp 3554 89
* 1 3551
+ 3556 127
= 17 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3555 3562
imp 3563 89
* 168 797
s 3565
= 7 3566
imp 3567 89
all 3568
imp 3569 89
* 1 3566
+ 3571 5
= 1366 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3570 3577
imp 3578 89
imp 3579 473
imp 1365 3580
all 3581
all 3582
imp 3583 89
imp 3564 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 806 758
imp 790 3593
all 3594
all 3595
imp 3596 89
all 3597
imp 1322 417
imp 220 3599
all 3600
= 1654 5
imp 3602 89
all 3603
imp 3604 89
imp 3579 758
imp 1365 3606
all 3607
all 3608
imp 3609 89
all 3610
imp 3611 89
imp 3605 3612
imp 3601 3613
imp 220 3614
* 168 1366
s 3616
= 7 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 5
= 1426 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
imp 3630 758
imp 644 3631
all 3632
all 3633
imp 3634 89
all 3635
imp 3636 89
imp 1111 3637
imp 420 3638
imp 220 3639
all 3640
= 1483 654
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 651 3646
imp 3647 89
imp 3648 758
imp 644 3649
all 3650
all 3651
imp 3652 89
all 3653
imp 3654 89
imp 1301 3655
imp 420 3656
imp 220 3657
all 3658
all 3659
spec 771 127 1236
spec 3660 112 3661
spec 3641 17 3662
spec 3615 1 3663
mp 220 3664 1236
mp 3521 3665 1236
= 1639 2632
imp 3667 89
all 3668
imp 3669 89
= 1654 1010
imp 3671 89
all 3672
imp 3673 89
imp 3538 3605
imp 3674 3675
= 1107 17
imp 3677 89
all 3678
imp 3679 89
imp 108 1111
imp 3680 3681
all 3682
spec 125 127 1236
spec 3683 2044 3684
spec 3676 1 3685
= 2044 2044
spec 3668 5 1236
refl 2044
law 3689
mp 3687 3688 3690
intro 3691
mp 3670 3686 3692
mp 3525 3693 1236
mp 2565 3666 3694
* 1041 5
s 3696
= 1074 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 232
= 17 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
= 169 797
imp 3711 89
all 3712
imp 3713 89
imp 3630 473
imp 3714 3715
all 3716
all 3717
imp 3718 89
imp 3710 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
* 233 112
s 3728
= 231 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 127
= 5 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
= 7 522
imp 3743 89
all 3744
imp 3745 89
* 1 522
+ 3747 5
= 127 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3746 3753
imp 3754 89
= 112 3748
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3746 3760
imp 3761 89
imp 3755 3762
imp 1365 3763
all 3764
all 3765
imp 3766 89
imp 3742 3767
imp 3768 89
imp 3769 89
all 3770
imp 1322 557
imp 220 3772
all 3773
imp 1385 630
imp 220 3775
all 3776
* 1041 127
s 3778
= 169 3779
imp 3780 89
all 3781
imp 3782 89
* 1 3779
+ 3784 17
= 5 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3783 3790
imp 3791 89
= 232 654
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 651 3797
imp 3798 89
imp 3799 668
imp 3714 3800
all 3801
all 3802
imp 3803 89
imp 3792 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 413 3809
imp 3777 3810
imp 294 3811
imp 413 513
imp 220 3813
all 3814
= 169 525
imp 3816 89
all 3817
imp 3818 89
* 1 525
+ 3820 17
= 5 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3819 3826
imp 3827 89
= 645 799
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 796 3833
imp 3834 89
= 112 799
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 796 3840
imp 3841 89
imp 3835 3842
imp 644 3843
all 3844
all 3845
imp 3846 89
imp 3828 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 509 3852
imp 3815 3853
imp 505 3854
all 3855
spec 684 1 1236
spec 683 5 3857
spec 3856 112 3858
spec 3812 17 3859
mp 341 3860 1236
mp 3774 3861 1236
= 3534 17
imp 3863 89
all 3864
imp 3865 89
= 113 1010
imp 3867 89
all 3868
imp 3869 89
= 128 2282
imp 3871 89
all 3872
imp 3873 89
+ 2282 1
= 3875 5
imp 3876 89
all 3877
imp 3878 89
imp 3879 743
imp 3874 3880
spec 2568 2632 2569
spec 3881 5 3882
+ 17 232
= 3884 2632
spec 3868 232 1236
spec 2105 232 2106
mp 3885 3886 3887
intro 3888
mp 3870 3883 3889
mp 3866 3890 1236
mp 117 3862 3891
* 1348 5
s 3893
= 1042 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 645
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
= 169 1366
imp 3908 89
all 3909
imp 3910 89
* 168 1426
s 3912
= 7 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 5
= 1483 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
imp 3926 473
imp 3911 3927
all 3928
all 3929
imp 3930 89
imp 3907 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
spec 3937 1 1236
imp 3579 3762
imp 1365 3941
all 3942
all 3943
imp 3944 89
imp 3742 3945
imp 3946 89
spec 3722 17 1236
mp 3742 1236 1236
= 254 797
imp 3950 89
all 3951
imp 3952 89
* 253 645
s 3954
= 7 3955
imp 3956 89
all 3957
imp 3958 89
* 1 3955
+ 3960 5
= 232 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3959 3966
imp 3967 89
= 127 3961
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3959 3973
imp 3974 89
imp 3968 3975
imp 3953 3976
= 232 799
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 796 3982
imp 3983 89
imp 3835 3984
imp 3911 3985
all 3986
spec 3987 5 1236
spec 3977 1 3988
mp 1365 3989 1236
* 253 1366
s 3991
= 7 3992
imp 3993 89
all 3994
imp 3995 89
* 1 3992
+ 3997 5
= 1426 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3996 4003
imp 4004 89
imp 4005 3968
imp 3953 4006
imp 3926 3835
imp 3911 4008
all 4009
spec 4010 5 1236
spec 4007 1 4011
mp 1365 4012 1236
mp 3579 4013 1236
mp 3755 3990 4014
intro 4015
intro 4016
gen 4017
gen 4018
mp 3944 3949 4019
intro 4020
mp 3947 3948 4021
intro 4022
mp 3724 3940 4023
intro 4024
intro 4025
mp 3766 1236 1236
intro 4027
intro 4028
mp 3768 1236 4029
intro 4030
dne 4031
mp 3766 4026 4032
intro 4033
intro 3949
intro 4035
mp 3768 1236 4036
intro 4037
dne 4038
mp 3742 4034 4039
intro 4040
mp 3769 4041 1236
mp 3939 1236 4042
intro 4043
gen 4044
mp 3771 3892 4045
intro 4046
dne 4047
mp 3727 1236 4048
intro 4049
gen 4050
mp 3598 3695 4051
intro 4052
dne 4053
intro 4054
mp 3525 1236 1236
intro 4056
intro 4057
mp 3527 1236 4058
intro 4059
dne 4060
mp 3525 4055 4061
intro 4062
mp 3521 1236 1236
intro 4064
intro 4065
mp 3527 1236 4066
intro 4067
dne 4068
mp 3521 4063 4069
intro 4070
mp 3528 1236 1236
intro 4072
intro 4073
mp 3530 1236 4074
intro 4075
dne 4076
mp 3528 4071 4077
intro 4078
mp 220 1236 1236
intro 4080
intro 4081
mp 3530 1236 4082
intro 4083
dne 4084
mp 220 4079 4085
intro 4086
mp 3531 4087 1236
mp 3592 1236 4088
intro 4089
gen 4090
mp 3533 3549 4091
intro 4092
dne 4093
gen 4094
gen 4095
gen 4096
gen 4097
mp 823 3518 4098
intro 4099
imp 806 3762
imp 908 4101
all 4102
all 4103
imp 4104 89
all 4105
imp 4106 89
imp 413 4107
all 4108
= 25 17
imp 4110 89
all 4111
imp 4112 89
spec 4108 5 1236
spec 92 5 1236
mp 4113 4114 4115
intro 4116
imp 952 4101
all 4118
all 4119
imp 4120 89
all 4121
imp 4122 89
imp 317 4123
imp 4108 4124
all 4125
= 169 0
imp 4127 89
all 4128
imp 4129 89
imp 4130 759
all 4131
all 4132
imp 4133 89
all 4134
imp 4135 89
imp 2617 4136
ind 4108
= 645 3748
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 3746 4143
imp 4144 89
= 0 466
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 455 4150
imp 4151 89
imp 4145 4152
imp 4130 4153
all 4154
all 4155
spec 4134 0 1236
= 254 0
imp 4158 89
all 4159
imp 4160 89
imp 97 2516
imp 4161 4162
spec 2525 0 2526
spec 4163 5 4164
mp 4130 4165 1236
mp 2617 4166 2659
mp 888 2512 4167
intro 4168
dne 4169
intro 4170
intro 4171
gen 4172
gen 4173
mp 4156 4157 4174
intro 4175
intro 4176
mp 4137 4138 4177
mp 413 1236 1236
imp 3579 668
imp 2756 4180
all 4181
all 4182
imp 4183 89
all 4184
imp 4185 89
= 652 3961
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 3959 4191
imp 4192 89
imp 4193 89
all 4194
imp 806 89
all 4196
imp 4197 89
= 1366 466
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 455 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
all 4208
spec 483 232 1236
spec 4209 127 4210
spec 4198 5 4211
imp 3630 3842
imp 2189 4213
all 4214
all 4215
imp 4216 89
all 4217
imp 4218 89
* 230 232
s 4220
= 169 4221
imp 4222 89
all 4223
imp 4224 89
* 1 4221
+ 4226 17
= 5 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4225 4232
imp 4233 89
imp 3984 3842
imp 790 4235
all 4236
all 4237
imp 4238 89
imp 4234 4239
imp 4240 89
imp 4241 89
all 4242
= 59 645
imp 4244 89
all 4245
imp 4246 89
imp 1322 4247
imp 220 4248
all 4249
* 233 645
s 4251
= 169 4252
imp 4253 89
all 4254
imp 4255 89
* 1 4252
+ 4257 17
= 5 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
= 645 3572
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 3570 4270
imp 4271 89
= 112 3572
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 3570 4277
imp 4278 89
imp 4272 4279
imp 1365 4280
all 4281
all 4282
imp 4283 89
imp 4265 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 1322 4289
imp 4250 4290
imp 2851 4291
= 59 652
imp 4293 89
all 4294
imp 4295 89
imp 413 4296
imp 220 4297
all 4298
* 253 652
s 4300
= 169 4301
imp 4302 89
all 4303
imp 4304 89
* 1 4301
+ 4306 17
= 5 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4305 4312
imp 4313 89
= 652 3623
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 3621 4319
imp 4320 89
= 112 3623
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 3621 4326
imp 4327 89
imp 4321 4328
imp 644 4329
all 4330
all 4331
imp 4332 89
imp 4314 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 1385 4338
imp 4299 4339
imp 2886 4340
all 4341
= 797 654
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 651 4347
imp 4348 89
imp 4349 668
imp 644 4350
all 4351
all 4352
imp 4353 89
imp 640 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 413 4359
imp 633 4360
imp 294 4361
all 4362
all 4363
spec 684 5 1236
spec 4364 112 4365
spec 4342 17 4366
spec 4292 1 4367
mp 505 4368 1236
= 8 652
imp 4370 89
all 4371
imp 4372 89
imp 4373 4247
imp 220 4374
spec 4375 1 1236
mp 220 4376 1236
= 128 645
imp 4378 89
all 4379
imp 4380 89
= 25 232
imp 4382 89
all 4383
imp 4384 89
imp 2565 108
imp 4385 4386
spec 124 112 1797
spec 4387 232 4388
mp 509 4389 1236
mp 4381 4390 1236
mp 1385 4377 4391
intro 4392
intro 4393
gen 4394
mp 516 4369 4395
= 1107 127
imp 4397 89
all 4398
imp 4399 89
= 25 797
imp 4401 89
all 4402
imp 4403 89
imp 1301 108
imp 4404 4405
spec 124 645 1797
spec 4406 112 4407
* 230 652
s 4409
= 7 4410
imp 4411 89
all 4412
imp 4413 89
* 1 4410
+ 4415 5
= 797 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4414 4421
imp 4422 89
= 8 797
imp 4424 89
all 4425
imp 4426 89
imp 4423 4427
= 8 1366
imp 4429 89
all 4430
imp 4431 89
imp 3579 4432
all 4433
= 1426 466
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 455 4439
imp 4440 89
= 8 1426
imp 4442 89
all 4443
imp 4444 89
imp 4441 4445
all 4446
all 4447
spec 689 645 1236
spec 4448 232 4449
spec 4434 17 4450
spec 4428 1 4451
mp 4193 4452 1236
mp 4373 4408 4453
mp 4400 4454 1236
mp 509 4396 4455
= 169 1348
imp 4457 89
all 4458
imp 4459 89
imp 3926 4279
imp 4460 4461
all 4462
all 4463
imp 4464 89
all 4465
imp 4466 89
spec 4465 1 1236
= 5 232
imp 4469 89
= 254 652
imp 4471 89
all 4472
imp 4473 89
* 253 797
s 4475
= 7 4476
imp 4477 89
all 4478
imp 4479 89
* 1 4476
+ 4481 5
= 645 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4480 4487
imp 4488 89
= 127 4482
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4480 4494
imp 4495 89
imp 4489 4496
imp 4474 4497
= 232 3623
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 3621 4503
imp 4504 89
imp 4321 4505
imp 3714 4506
all 4507
spec 4508 5 1236
spec 4498 1 4509
mp 790 4510 1236
* 253 1426
s 4512
= 7 4513
imp 4514 89
all 4515
imp 4516 89
* 1 4513
+ 4518 5
= 1483 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4517 4524
imp 4525 89
imp 4526 4489
imp 4474 4527
* 168 1483
s 4529
= 7 4530
imp 4531 89
all 4532
imp 4533 89
v n12
* 1 4530
+ 4536 5
= 4535 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4534 4542
imp 4543 89
imp 4544 4321
imp 3714 4545
all 4546
spec 4547 5 1236
spec 4528 1 4548
mp 790 4549 1236
mp 3630 4550 1236
mp 3984 4511 4551
intro 4552
= 25 645
imp 4554 89
all 4555
imp 4556 89
imp 277 2516
imp 121 4558
spec 210 5 1236
spec 4559 232 4560
= 254 6
imp 4562 89
all 4563
imp 4564 89
imp 4565 121
spec 401 5 1236
spec 4566 232 4567
mp 2189 4568 1236
mp 4557 4561 4569
mp 4470 4570 1236
mp 790 4553 4571
mp 3842 1236 4572
intro 4573
* 6 797
s 4575
= 169 4576
imp 4577 89
all 4578
imp 4579 89
* 1 4576
+ 4581 17
= 127 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4580 4587
imp 4588 89
subst 2135 5 232 1236 2137
* 1041 1366
s 4591
= 7 4592
imp 4593 89
all 4594
imp 4595 89
* 1 4592
+ 4597 5
= 1426 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4596 4603
imp 4604 89
* 1348 797
s 4606
= 7 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 5
= 127 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
= 231 4592
imp 4621 89
all 4622
imp 4623 89
+ 4597 127
= 1426 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
* 1348 1426
s 4633
= 1074 4634
imp 4635 89
all 4636
imp 4637 89
* 1 4634
+ 4639 232
= 1483 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4638 4645
imp 4646 89
= 7 4634
imp 4648 89
all 4649
imp 4650 89
+ 4639 5
= 1483 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4651 4657
imp 4658 89
= 127 1
imp 4659 4660
imp 4647 4661
* 1412 1483
s 4663
= 169 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 17
= 4535 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
= 7 4664
imp 4678 89
all 4679
imp 4680 89
+ 4669 5
= 4535 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 104
imp 4677 4690
all 4691
* 253 4535
s 4693
= 169 4694
imp 4695 89
all 4696
imp 4697 89
v n13
* 1 4694
+ 4700 17
= 4699 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4698 4706
imp 4707 89
= 7 4694
imp 4709 89
all 4710
imp 4711 89
+ 4700 5
= 4699 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 104
imp 4708 4721
all 4722
all 4723
v n14
= 4725 599
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 597 4730
imp 4731 89
= 4725 725
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 724 4737
imp 4738 89
imp 4739 104
imp 4732 4740
all 4741
all 4742
all 4743
spec 738 1366 1236
spec 4744 797 4745
spec 4724 232 4746
spec 4692 112 4747
spec 4662 1 4748
mp 4632 4749 1236
mp 4605 4750 1236
subst 4620 112 1 4751 1236
intro 4752
* 6 1426
s 4754
= 169 4755
imp 4756 89
all 4757
imp 4758 89
* 1 4755
+ 4760 17
= 1483 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
refl 232
law 4769
subst 1061 232 5 4590 4770
subst 4768 5 232 4771 1236
mp 4605 4753 4772
subst 4589 232 5 4590 4773
mp 3842 1236 4774
intro 4775
mp 4470 4574 4776
intro 4777
dne 4778
intro 4779
intro 4780
gen 4781
gen 4782
mp 4216 4468 4783
intro 4784
intro 4785
mp 4238 1236 1236
intro 4787
intro 4788
mp 4240 1236 4789
intro 4790
dne 4791
mp 4238 4786 4792
intro 4793
mp 4234 1236 1236
intro 4795
intro 4796
mp 4240 1236 4797
intro 4798
dne 4799
mp 4234 4794 4800
intro 4801
mp 4241 4802 1236
mp 4467 1236 4803
intro 4804
gen 4805
mp 4243 4456 4806
intro 4807
dne 4808
mp 4219 1236 4809
intro 4810
gen 4811
mp 4195 4212 4812
intro 4813
dne 4814
mp 4186 1236 4815
intro 4816
gen 4817
mp 4106 4179 4818
intro 4819
dne 4820
intro 4821
spec 1796 17 1798
mp 102 4823 1800
mp 317 4824 1236
mp 413 4822 4825
intro 4826
intro 4827
gen 4828
mp 4126 4178 4829
mp 4109 4117 4830
intro 4831
intro 4832
intro 4833
gen 4834
gen 4835
gen 4836
gen 4837
mp 772 4100 4838
intro 4839
+ 607 5
= 4841 232
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 724 4846
imp 4847 89
+ 607 17
= 4849 232
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 597 4854
imp 4855 89
= 254 4221
imp 4857 89
all 4858
imp 4859 89
* 4221 1
+ 4861 112
= 4862 645
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4860 4867
imp 4868 89
= 7 4221
imp 4870 89
all 4871
imp 4872 89
+ 4861 5
= 4874 645
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4873 4879
imp 4880 89
imp 4881 276
imp 4869 4882
* 4252 1
+ 4884 17
= 4885 652
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4256 4890
imp 4891 89
= 7 4252
imp 4893 89
all 4894
imp 4895 89
+ 4884 5
= 4897 652
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4896 4902
imp 4903 89
imp 4904 104
imp 4892 4905
all 4906
= 695 797
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 694 4912
imp 4913 89
= 437 797
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 435 4919
imp 4920 89
imp 4921 104
imp 4914 4922
all 4923
all 4924
spec 714 127 1236
spec 4925 450 4926
spec 4907 5 4927
spec 4883 1 4928
+ 4226 5
= 645 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4873 4935
imp 4936 89
imp 4937 4881
* 647 1
+ 4939 5
= 4940 652
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 651 4945
imp 4946 89
imp 661 4947
all 4948
= 797 466
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 455 4954
imp 4955 89
= 457 797
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 455 4961
imp 4962 89
imp 4956 4963
all 4964
all 4965
spec 719 127 1236
spec 4966 112 4967
spec 4949 17 4968
spec 4938 5 4969
mp 606 4970 1236
mp 4856 4929 4971
spec 4938 1 4969
mp 732 4973 1236
mp 4848 4972 4974
intro 4975
intro 4976
gen 4977
gen 4978
gen 4979
gen 4980
gen 4981
mp 739 4840 4982
intro 4983
mp 455 1236 1236
intro 4985
intro 4986
mp 472 1236 4987
intro 4988
dne 4989
mp 455 1236 4990
mp 470 1236 1236
intro 4992
intro 4993
mp 472 1236 4994
intro 4995
dne 4996
spec 4851 1 1236
* 565 5
+ 4999 17
= 5000 1
subst 2419 127 466 1236 2421
= 5000 42
= 607 598
spec 66 451 1236
spec 5004 1 5005
refl 457
law 5007
subst 5003 456 465 5006 5008
subst 5001 466 127 5002 5009
mp 458 4998 5010
intro 5011
mp 4853 1236 5012
intro 5013
gen 5014
mp 469 4997 5015
intro 5016
dne 5017
mp 461 4991 5018
intro 5019
intro 5020
gen 5021
gen 5022
gen 5023
gen 5024
mp 720 4984 5025
intro 5026
imp 243 89
all 5028
+ 238 17
= 239 5030
spec 2410 238 2416
* 233 17
+ 5033 127
= 5034 1
+ 5033 112
= 2378 5036
imp 413 276
imp 121 5038
spec 214 5 1236
spec 5039 1 5040
= 231 1041
imp 5042 89
all 5043
imp 5044 89
+ 3550 112
= 5046 645
+ 2158 127
= 5048 645
imp 5049 204
imp 5047 5050
imp 5045 5051
= 1074 1348
imp 5053 89
all 5054
imp 5055 89
+ 3696 127
= 5057 652
+ 2200 232
= 5059 652
imp 5060 204
imp 5058 5061
imp 5056 5062
all 5063
= 1042 1412
imp 5065 89
all 5066
imp 5067 89
+ 3893 232
= 5069 797
* 1348 1
+ 5071 17
= 5072 797
imp 5073 204
imp 5070 5074
imp 5068 5075
all 5076
all 5077
= 231 1469
imp 5079 89
all 5080
imp 5081 89
* 1412 5
+ 5083 112
= 5084 1366
* 1412 1
+ 5086 17
= 5087 1366
imp 5088 204
imp 5085 5089
imp 5082 5090
all 5091
all 5092
all 5093
= 239 1426
= 242 1426
imp 5096 204
imp 5095 5097
imp 237 5098
all 5099
all 5100
all 5101
all 5102
spec 251 232 1236
spec 5103 127 5104
spec 5094 17 5105
spec 5078 112 5106
spec 5064 1 5107
spec 5052 5 5108
mp 2377 5109 1236
mp 243 5110 1236
mp 240 5111 1236
mp 108 5041 5112
= 1074 1041
imp 5114 89
all 5115
imp 5116 89
= 5034 645
= 2378 645
imp 5119 413
imp 5118 5120
imp 5117 5121
= 1042 1348
imp 5123 89
all 5124
imp 5125 89
+ 3696 232
= 5127 652
+ 2200 127
= 5129 652
imp 5130 204
imp 5128 5131
imp 5126 5132
all 5133
= 1349 1412
imp 5135 89
all 5136
imp 5137 89
+ 3893 645
= 5139 797
imp 5140 5074
imp 5138 5141
all 5142
all 5143
spec 5094 112 5105
spec 5144 17 5145
spec 5134 5 5146
spec 5122 1 5147
mp 237 5148 1236
mp 240 5149 1236
mp 243 5150 1236
mp 204 5113 5151
subst 2135 5 1 5152 2137
refl 1
law 5154
subst 843 1 5 5153 5155
refl 5030
law 5157
subst 5037 5 1 5156 5158
= 1 5046
refl 242
law 5161
subst 5160 242 232 1236 5162
subst 1880 242 5030 5159 5163
subst 5035 232 5030 5164 1236
mp 5031 5032 5165
mp 2311 1236 5166
intro 5167
gen 5168
mp 5029 1236 5169
intro 5170
dne 5171
mp 37 1236 5172
intro 5173
gen 5174
mp 698 1236 5175
intro 5176
dne 5177
intro 5178
mp 706 1236 1236
intro 5180
intro 5181
mp 708 1236 5182
intro 5183
dne 5184
mp 706 5179 5185
intro 5186
mp 435 1236 1236
intro 5188
intro 5189
mp 708 1236 5190
intro 5191
dne 5192
mp 435 5187 5193
intro 5194
mp 709 5195 1236
intro 5196
mp 699 1236 1236
intro 5198
intro 5199
mp 701 1236 5200
intro 5201
dne 5202
mp 699 5197 5203
intro 5204
mp 694 1236 1236
intro 5206
intro 5207
mp 701 1236 5208
intro 5209
dne 5210
mp 694 5205 5211
intro 5212
mp 702 5213 1236
intro 5214
intro 5215
gen 5216
gen 5217
gen 5218
gen 5219
mp 715 5027 5220
intro 5221
+ 5 465
= 5223 127
spec 4383 465 1236
* 5 565
+ 17 5226
= 5227 1
spec 3308 465 3309
subst 5228 466 127 5002 5229
mp 5224 5225 5230
intro 5231
mp 4385 1236 5232
intro 5233
gen 5234
mp 469 4997 5235
intro 5236
dne 5237
intro 5238
gen 5239
gen 5240
gen 5241
gen 5242
mp 690 5222 5243
intro 5244
* 6 232
s 5246
* 5247 1
* 4221 17
s 5249
= 5248 5250
imp 5251 89
all 5252
imp 5253 89
imp 927 5254
all 5255
imp 5256 89
all 5257
imp 204 513
imp 220 5259
all 5260
* 6 645
s 5262
* 5263 1
* 3955 17
s 5265
= 5264 5266
imp 5267 89
all 5268
imp 5269 89
imp 317 5270
all 5271
imp 5272 89
all 5273
imp 5274 89
imp 5261 5275
imp 505 5276
spec 579 17 1236
spec 5277 5 5278
mp 294 5279 1236
mp 633 5280 1236
+ 4226 112
= 5 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 4860 5287
imp 5288 89
imp 806 3842
imp 790 5290
all 5291
all 5292
imp 5293 89
imp 5289 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
s 4999
* 564 232
+ 5301 17
* 5300 5302
+ 232 5303
= 5304 599
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 597 5309
imp 5310 89
* 4252 112
s 5312
* 4251 652
+ 5314 127
* 5313 5315
+ 652 5316
= 5317 654
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 651 5322
imp 5323 89
imp 661 5324
imp 644 5325
all 5326
all 5327
imp 5328 89
imp 5311 5329
imp 5330 89
s 456
* 450 127
+ 5333 5
* 5332 5334
+ 127 5335
spec 5297 5336 1236
= 25 564
imp 5338 89
all 5339
imp 5340 89
imp 121 4565
spec 175 5 1236
spec 5342 450 5343
= 128 564
imp 5345 89
all 5346
imp 5347 89
= 25 127
imp 5349 89
all 5350
imp 5351 89
= 113 232
imp 5353 89
all 5354
imp 5355 89
imp 2565 121
imp 5356 5357
= 128 17
imp 5359 89
all 5360
imp 5361 89
imp 108 743
imp 5362 5363
all 5364
spec 125 5 1236
spec 5365 112 5366
spec 5358 450 5367
mp 5352 5368 1236
* 51 127
+ 5370 1
= 5371 564
imp 5372 89
all 5373
imp 5374 89
= 128 5370
imp 5376 89
all 5377
imp 5378 89
* 51 232
= 1639 5380
imp 5381 89
all 5382
imp 5383 89
+ 5380 1
= 5385 5
imp 5386 89
all 5387
imp 5388 89
imp 5389 2565
imp 5384 5390
= 1654 17
imp 5392 89
all 5393
imp 5394 89
imp 108 3605
imp 5395 5396
all 5397
* 51 112
spec 125 112 1236
spec 5398 5399 5400
spec 5391 450 5401
= 112 5399
imp 4660 2565
spec 110 112 1236
spec 5404 5399 5405
= 1 5370
spec 56 112 1236
refl 5399
law 5409
subst 5407 5399 112 5408 5410
mp 5403 5406 5411
mp 5379 5402 5412
= 5385 238
imp 5414 89
all 5415
imp 5416 89
imp 2565 5417
imp 958 5418
+ 1597 1
= 5420 3550
imp 5421 89
all 5422
imp 5423 89
imp 108 5424
imp 2153 5425
all 5426
= 5420 148
imp 5428 89
all 5429
imp 5430 89
imp 108 5431
imp 294 5432
all 5433
all 5434
spec 157 51 1236
spec 5435 168 5436
spec 5427 112 5437
spec 5419 112 5438
spec 378 17 1236
mp 830 5439 5440
spec 92 112 1236
mp 2621 5441 5442
mp 5375 5413 5443
mp 5348 5369 5444
mp 5341 5344 5445
mp 597 1236 5446
* 1 5334
+ 5448 127
* 5449 451
+ 5450 5
= 5336 5451
spec 5306 5449 1236
s 607
* 5454 5302
+ 232 5455
* 1 5302
+ 5457 232
* 5458 565
+ 5459 17
= 5456 5460
s 4861
* 4220 645
+ 5463 5
* 5462 5464
+ 645 5465
* 1 5464
+ 5467 645
* 5468 4221
+ 5469 5
= 5466 5470
all 5471
s 4884
* 4251 17
+ 5474 5
* 5473 5475
+ 17 5476
* 1 5475
+ 5478 17
* 5479 4252
+ 5480 5
= 5477 5481
all 5482
all 5483
spec 592 450 1236
spec 5484 127 5485
spec 5472 5 5486
spec 5461 1 5487
mp 5452 5453 5488
intro 5489
mp 5308 5447 5490
intro 5491
mp 5311 1236 5492
= 4939 5316
imp 5494 89
all 5495
imp 5496 89
= 797 4307
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 4305 5502
imp 5503 89
* 4301 1
= 5505 5
imp 5506 89
all 5507
imp 5508 89
= 1386 4307
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 4305 5514
imp 5515 89
imp 5509 5516
imp 5504 5517
+ 5463 112
* 5250 5519
* 230 797
s 5521
= 169 5522
imp 5523 89
all 5524
imp 5525 89
* 1 5522
+ 5527 17
= 1366 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
* 5522 1
= 5536 5
imp 5537 89
all 5538
imp 5539 89
= 1442 5528
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5526 5545
imp 5546 89
imp 5540 5547
imp 5535 5548
all 5549
= 169 3992
imp 5551 89
all 5552
imp 5553 89
+ 3997 17
= 1426 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5554 5560
imp 5561 89
* 3992 1
= 5563 5
imp 5564 89
all 5565
imp 5566 89
= 1494 5555
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5554 5572
imp 5573 89
imp 5567 5574
imp 5562 5575
all 5576
all 5577
= 1483 599
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 597 5583
imp 5584 89
+ 1483 5
= 5586 599
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 597 5591
imp 5592 89
imp 611 5593
imp 5585 5594
all 5595
all 5596
all 5597
spec 625 645 1236
spec 5598 232 5599
spec 5578 5 5600
spec 5550 1 5601
spec 5518 5520 5602
mp 661 5603 1236
= 4939 5313
imp 5605 89
all 5606
imp 5607 89
* 1041 652
s 5609
* 5610 127
s 5611
= 5505 5612
imp 5613 89
all 5614
imp 5615 89
* 5612 5
= 5505 5617
imp 5618 89
all 5619
imp 5620 89
imp 5616 5621
= 5536 17
imp 5623 89
all 5624
imp 5625 89
= 5536 69
imp 5627 89
all 5628
imp 5629 89
imp 5626 5630
all 5631
spec 398 5247 1236
spec 5632 5250 5633
spec 5622 5519 5634
* 6 652
s 5636
* 5637 1
= 5638 5612
imp 5639 89
all 5640
imp 5641 89
imp 1115 5642
spec 5643 5 1236
mp 644 5644 1236
mp 5608 5635 5645
mp 5497 5604 5646
intro 5647
intro 5648
gen 5649
gen 5650
mp 5328 5493 5651
intro 5652
mp 5331 5337 5653
intro 5654
mp 5299 1236 5655
intro 5656
gen 5657
mp 5258 5281 5658
intro 5659
dne 5660
intro 5661
intro 5662
intro 5663
gen 5664
gen 5665
gen 5666
gen 5667
mp 685 5245 5668
intro 5669
mp 597 1236 1236
intro 5671
intro 5672
mp 605 1236 5673
intro 5674
dne 5675
mp 597 1236 5676
mp 603 1236 1236
intro 5678
intro 5679
mp 605 1236 5680
intro 5681
dne 5682
= 1012 5282
imp 5684 89
all 5685
imp 5686 89
= 4861 17
imp 5688 89
all 5689
+ 4257 127
= 2010 5691
imp 5692 89
all 5693
imp 5694 89
* 8 4221
+ 5696 112
= 1012 5697
spec 5693 8 1236
* 18 4252
+ 5700 127
= 2104 5701
* 5 4221
+ 5703 112
= 1 652
refl 645
law 5706
subst 5705 645 5704 1236 5707
* 17 4252
+ 5709 127
+ 5710 1
= 5711 5701
* 4252 5
= 1 5713
refl 4861
law 5715
subst 5714 4861 17 1236 5716
refl 17
law 5718
subst 312 17 4861 5717 5719
+ 5710 5713
= 5721 1
* 127 232
* 1 5723
* 1 232
* 5 5723
* 5 232
+ 5727 112
+ 5726 5728
+ 5 5729
+ 5725 5730
+ 5724 5731
+ 1 5732
= 1 5701
= 5701 1
+ 5726 5727
+ 5 5736
+ 5725 5737
+ 5724 5738
+ 1 5739
+ 5740 112
* 232 645
* 5 5742
* 5 645
* 17 5742
* 17 645
+ 5745 5746
+ 17 5747
+ 5744 5748
+ 5743 5749
+ 5 5750
+ 5751 127
= 5752 1
+ 5739 112
+ 1 5754
+ 5750 127
+ 5 5756
= 5757 8
= 5756 1
+ 5738 112
+ 5724 5760
+ 5749 127
+ 5743 5762
+ 5743 1
= 5763 5764
= 5762 1
+ 5737 112
+ 5725 5767
+ 5748 127
+ 5744 5769
+ 5744 1
= 5770 5771
= 5769 1
+ 5736 112
+ 5 5774
+ 5747 127
+ 17 5776
= 5777 25
+ 5747 1
+ 5746 1
+ 5745 5780
= 5779 5781
* 645 652
* 112 5783
+ 5784 5
+ 5785 1
+ 5784 8
= 5786 5787
all 5788
spec 23 5726 1236
spec 5789 5727 5790
spec 5782 112 5791
refl 5775
law 5793
subst 5778 5774 5729 5792 5794
+ 5748 1
+ 17 5779
= 5796 5797
+ 112 8
= 159 5799
all 5800
spec 23 5 1236
spec 5801 5736 5802
spec 5798 112 5803
subst 5773 5775 5730 5795 5804
refl 5768
law 5806
subst 5772 5767 5730 5805 5807
+ 5749 1
+ 5744 5796
= 5809 5810
* 17 652
+ 5812 5
+ 5813 1
+ 5812 8
= 5814 5815
all 5816
spec 23 5725 1236
spec 5817 5737 5818
spec 5811 112 5819
subst 5766 5768 5731 5808 5820
refl 5761
law 5822
subst 5765 5760 5731 5821 5823
+ 5750 1
+ 5743 5809
= 5825 5826
* 17 5783
+ 5828 5
+ 5829 1
+ 5828 8
= 5830 5831
all 5832
spec 23 5724 1236
spec 5833 5738 5834
spec 5827 112 5835
subst 5759 5761 5732 5824 5836
refl 5755
law 5838
subst 5758 5754 5732 5837 5839
+ 5751 1
+ 5 5825
= 5841 5842
spec 22 5739 1727
spec 5843 112 5844
subst 5753 5755 5733 5840 5845
= 5701 2407
= 5700 1
+ 5723 232
+ 51 5849
* 13 5850
+ 5 17
+ 5742 645
+ 51 5853
* 5852 5854
= 5855 1
+ 5724 5725
+ 1 5857
+ 5858 5737
+ 5743 5744
+ 5 5860
+ 5861 5748
= 5862 1
+ 5857 5737
+ 1 5864
+ 5860 5748
+ 5 5866
= 5867 8
+ 5860 1
+ 5743 5771
= 5869 5870
spec 5833 5725 5834
spec 5871 5737 5872
refl 5865
law 5874
subst 5868 5864 5739 5873 5875
+ 5861 1
+ 5 5869
= 5877 5878
spec 22 5857 1727
spec 5879 5737 5880
subst 5863 5865 5740 5876 5881
* 1 5850
* 5 5850
+ 5883 5884
* 5 5854
* 17 5854
+ 5886 5887
= 5888 1
+ 5858 5884
+ 5861 5887
= 5891 5877
= 5887 1
* 5 5849
+ 3336 5894
* 17 5853
+ 3338 5896
= 5897 1
+ 5 5894
+ 17 5896
= 5900 25
+ 5742 1
* 17 5902
+ 5745 70
= 5903 5904
* 112 8
+ 148 299
= 5906 5907
all 5908
spec 74 5 1236
spec 5909 5723 5910
spec 5905 232 5911
refl 5899
law 5913
subst 5901 5894 5736 5912 5914
+ 1 5896
= 5897 5916
refl 5895
law 5918
subst 5917 3336 5 3344 5919
subst 5898 5899 5737 5915 5920
* 17 216
+ 3338 70
= 5922 5923
spec 5909 51 5910
spec 5924 5849 5925
subst 5893 5895 5737 5921 5926
refl 5890
law 5928
subst 5892 5884 5737 5927 5929
+ 1 5887
= 5888 5931
= 5886 1
* 1 5849
+ 52 5934
* 5 5853
+ 3336 5936
= 5937 1
+ 1 5934
+ 5 5936
= 5940 8
* 5 5902
+ 5743 59
= 5942 5943
spec 74 1 1236
spec 73 5723 5945
spec 5944 232 5946
refl 5939
law 5948
subst 5941 5934 5857 5947 5949
+ 1 5936
= 5937 5951
spec 53 1 1236
refl 5935
law 5954
subst 5952 52 1 5953 5955
subst 5938 5939 5858 5950 5956
* 5 216
+ 3336 59
= 5958 5959
spec 73 51 5945
spec 5960 5849 5961
subst 5933 5935 5858 5957 5962
refl 5885
law 5964
subst 5932 5883 5858 5963 5965
subst 5889 5890 5859 5930 5966
* 5852 1
+ 59 70
= 5968 5969
spec 80 1 1236
spec 79 5 5971
spec 5970 5850 5972
subst 5856 5885 5859 5967 5973
subst 5856 5859 5740 5882 5974
* 13 4221
* 5852 4252
= 5977 5968
= 4252 1
+ 5849 51
+ 5853 51
= 5981 1
+ 5723 1707
+ 5742 216
+ 51 5902
= 5984 5985
+ 5783 8
+ 5783 1
+ 5 5988
= 5987 5989
all 5990
spec 34 5723 1236
spec 5991 51 5992
spec 5986 232 5993
+ 5723 1715
+ 5742 1717
= 5996 5902
refl 5995
law 5998
subst 5997 1715 1707 1720 5999
+ 5853 1
+ 5742 1654
= 6001 6002
+ 5783 5
+ 6004 1
= 6005 5987
all 6006
spec 23 5723 1236
spec 6007 232 6008
spec 6003 51 6009
subst 5982 5995 5983 6000 6010
subst 5982 5983 5850 5994 6011
s 5849
= 1 5981
+ 5849 0
s 6015
+ 5853 0
s 6017
= 6018 193
add0 5849
law 6020
refl 6016
law 6022
subst 6019 6015 5849 6021 6023
addS 5849 0
law 6025
subst 5982 6016 6013 6024 6026
refl 5980
law 6028
subst 6014 5980 6013 6027 6029
= 4252 193
= 4251 1
+ 51 127
* 6033 232
* 1707 645
= 6035 1
+ 232 5723
spec 1656 5723 1657
+ 5380 5723
* 51 645
+ 6040 5742
+ 1 5742
= 6041 6042
spec 56 232 1236
refl 6039
law 6045
subst 6043 5380 232 6044 6046
* 1707 1
+ 55 2852
= 6048 6049
spec 3361 127 3362
spec 6050 232 6051
subst 6036 6039 6037 6047 6052
subst 6036 6037 5849 6038 6053
* 1 645
= 4251 6055
= 233 1
+ 127 51
= 1639 1643
spec 15 127 1236
spec 6059 51 6060
= 1 1715
= 1715 1
s 1612
= 1580 193
refl 6064
law 6066
subst 6065 1612 127 1615 6067
addS 127 0
law 6069
subst 6063 6064 230 6068 6070
refl 6058
law 6072
subst 6062 6058 230 6071 6073
subst 6057 6058 6033 6061 6074
refl 4220
law 6076
subst 6056 230 6033 6075 6077
subst 6032 6034 5849 6054 6078
refl 4221
law 6080
subst 6031 4220 5849 6079 6081
subst 5979 6013 5980 6030 6082
subst 5979 5980 5850 6012 6083
refl 5976
law 6085
subst 5978 4221 5850 6084 6086
= 5700 4257
spec 3308 1 3309
refl 5696
law 6090
subst 6088 8 13 6089 6091
subst 5848 5976 5851 6087 6092
subst 5848 5851 5740 5975 6093
refl 5697
law 6095
subst 5847 5696 5740 6094 6096
subst 5735 5741 5733 5846 6097
subst 5734 5697 5733 6098 6096
+ 5730 5858
+ 5746 127
+ 5745 6101
+ 17 6102
+ 6103 5861
= 6104 1
+ 5725 5729
+ 5724 6106
+ 1 6107
+ 5 6108
+ 5744 6102
+ 5743 6110
+ 5 6111
+ 17 6112
= 6113 1
+ 5 6107
+ 1 6115
+ 17 6111
+ 5 6117
= 6118 8
= 6117 1
+ 5 6106
+ 5724 6121
+ 17 6110
+ 5743 6123
= 6124 5764
+ 17 5771
+ 5744 25
= 6126 6127
+ 5 113
= 5799 6129
all 6130
spec 34 5 1236
spec 6131 5725 6132
spec 6128 5729 6133
refl 6122
law 6135
subst 6125 6121 5731 6134 6136
+ 17 5764
+ 5743 25
= 6138 6139
spec 6131 5724 6132
spec 6140 6106 6141
subst 6120 6122 5732 6137 6142
refl 6116
law 6144
subst 6119 6115 5732 6143 6145
spec 6131 1 6132
spec 32 6107 6147
subst 6114 6116 5733 6146 6148
+ 5729 5858
+ 5 6150
+ 6102 5861
+ 17 6152
= 6153 25
= 6152 1
+ 5725 5728
+ 5724 6156
+ 1 6157
+ 5726 6158
+ 5744 6101
+ 5743 6160
+ 5 6161
+ 5745 6162
= 6163 1
+ 5726 6157
+ 1 6165
+ 5745 6161
+ 5 6167
= 6168 8
= 6167 1
+ 5726 6156
+ 5724 6171
+ 5745 6160
+ 5743 6173
= 6174 5764
+ 5745 5771
+ 5745 1
+ 5744 6177
= 6176 6178
+ 5784 1
+ 5 6180
= 5787 6181
all 6182
spec 34 5726 1236
spec 6183 5725 6184
spec 6179 5728 6185
refl 6172
law 6187
subst 6175 6171 6106 6186 6188
+ 5745 5764
+ 5743 6177
= 6190 6191
spec 6183 5724 6184
spec 6192 6156 6193
subst 6170 6172 6107 6189 6194
refl 6166
law 6196
subst 6169 6165 6107 6195 6197
+ 5745 8
+ 5 6177
= 6199 6200
spec 6183 1 6184
spec 6201 6157 6202
subst 6164 6166 6108 6198 6203
+ 5728 5858
+ 5726 6205
+ 6101 5861
+ 5745 6207
= 6208 6177
= 6207 1
+ 5725 112
+ 5724 6211
+ 1 6212
+ 5727 6213
+ 5744 127
+ 5743 6215
+ 5 6216
+ 5746 6217
= 6218 1
+ 5727 6212
+ 1 6220
+ 5746 6216
+ 5 6222
= 6223 8
= 6222 1
+ 5727 6211
+ 5724 6226
+ 5746 6215
+ 5743 6228
= 6229 5764
+ 5746 5771
+ 5744 5780
= 6231 6232
* 112 652
+ 6234 8
+ 6234 1
+ 5 6236
= 6235 6237
all 6238
spec 34 5727 1236
spec 6239 5725 6240
spec 6233 112 6241
refl 6227
law 6243
subst 6230 6226 6156 6242 6244
+ 5746 5764
+ 5743 5780
= 6246 6247
spec 6239 5724 6240
spec 6248 6211 6249
subst 6225 6227 6157 6245 6250
refl 6221
law 6252
subst 6224 6220 6157 6251 6253
+ 5746 8
+ 5 5780
= 6255 6256
spec 6239 1 6240
spec 6257 6212 6258
subst 6219 6221 6158 6254 6259
+ 112 5858
+ 5727 6261
+ 127 5861
+ 5746 6263
= 6264 5780
= 6263 1
+ 112 5857
+ 1 6267
+ 127 5860
+ 5 6269
= 6270 8
= 6269 1
+ 112 5725
+ 5724 6273
+ 127 5744
+ 5743 6275
= 6276 5764
= 128 2407
spec 15 112 1236
spec 6278 5725 6279
refl 6274
law 6281
subst 6277 6273 6211 6280 6282
+ 127 5764
+ 5743 128
= 6284 6285
+ 232 8
+ 5 1639
= 6287 6288
all 6289
spec 34 112 1236
spec 6290 5724 6291
spec 6286 5725 6292
subst 6272 6274 6212 6283 6293
refl 6268
law 6295
subst 6271 6267 6212 6294 6296
spec 6290 1 6291
spec 2025 5857 6298
subst 6266 6268 6213 6297 6299
refl 6262
law 6301
subst 6265 6261 6213 6300 6302
+ 6101 1
+ 5746 128
= 6304 6305
+ 6234 5
+ 6307 1
= 6308 6235
all 6309
spec 23 5727 1236
spec 6310 112 6311
spec 6306 5858 6312
subst 6210 6262 6214 6303 6313
subst 6210 6214 6158 6260 6314
refl 6206
law 6316
subst 6209 6205 6158 6315 6317
+ 6102 1
+ 5745 6304
= 6319 6320
spec 5789 5728 5790
spec 6321 5858 6322
subst 6155 6206 6159 6318 6323
subst 6155 6159 6108 6204 6324
refl 6151
law 6326
subst 6154 6150 6108 6325 6327
+ 6103 1
+ 17 6319
= 6329 6330
spec 5801 5729 5802
spec 6331 5858 6332
subst 6105 6151 6109 6328 6333
subst 6105 6109 5733 6149 6334
+ 5730 4861
+ 6103 5713
= 6337 6329
= 5713 1
* 5850 1
* 5854 5
= 6341 1
* 5849 1
+ 55 6343
* 5853 5
+ 1092 6345
= 6346 1
+ 1 6343
+ 5 6345
= 6349 8
= 6345 1
* 5723 1
+ 6352 2852
* 5742 5
* 645 5
+ 6354 6355
= 6356 1
+ 5724 2852
+ 5743 6355
= 6359 5764
= 2887 6055
spec 66 232 1236
spec 6361 1 6362
refl 6358
law 6364
subst 6360 2852 5725 6363 6365
+ 1 6355
= 6356 6367
= 6354 1
* 127 5725
* 232 5744
= 6371 1
* 1 127
* 6373 232
* 5727 1
* 5 2852
= 6375 6376
spec 86 1 1236
spec 85 127 6378
spec 6377 232 6379
* 909 232
* 232 5
* 6382 645
= 6383 6055
= 2852 5725
spec 66 127 1236
spec 6385 1 6386
refl 6381
law 6388
subst 6384 909 6373 6387 6389
= 1 6383
* 6382 1
* 232 59
= 6392 6393
* 6355 1
* 645 59
= 6395 6396
all 6397
spec 86 127 1236
spec 6398 1 6399
spec 6394 232 6400
subst 6391 6381 6370 6401 6389
subst 6372 6381 6374 6390 6402
subst 6372 6374 5724 6380 6403
* 127 2852
* 232 6355
= 6406 2852
refl 6405
law 6408
subst 6407 2852 5725 6363 6409
* 5742 1
* 232 2887
= 6411 6412
spec 6398 232 6399
spec 6413 1 6414
subst 6369 6405 6370 6410 6415
subst 6369 6370 5724 6404 6416
refl 6353
law 6418
subst 6368 6352 5724 6417 6419
subst 6357 6358 5857 6366 6420
* 5853 1
+ 6411 2887
= 6422 6423
* 6004 1
* 5783 1
+ 6426 59
= 6425 6427
all 6428
spec 80 5723 1236
spec 6429 232 6430
spec 6424 1 6431
subst 6351 6353 5857 6421 6432
refl 6348
law 6434
subst 6350 6343 5857 6433 6435
+ 1 6345
= 6346 6437
spec 56 1 1236
refl 6344
law 6440
subst 6438 55 1 6439 6441
subst 6347 6348 5858 6436 6442
* 5854 1
+ 55 6422
= 6444 6445
spec 3361 5849 3362
spec 6446 1 6447
subst 6342 6344 5858 6443 6448
= 5713 64
subst 6450 4221 5850 6084 5716
subst 6339 6340 5858 6449 6451
refl 6336
law 6453
subst 6338 4861 5858 6452 6454
+ 1 5713
= 5721 6456
= 5710 1
= 5710 2407
= 5709 1
= 5709 70
refl 5703
law 6462
subst 6461 4221 5850 6084 6463
subst 6460 5884 5737 5927 6464
refl 5704
law 6466
subst 6459 5703 5737 6465 6467
subst 6458 5767 5730 5805 6468
+ 5704 4861
refl 6470
law 6471
subst 6457 5704 5730 6469 6472
subst 5722 6336 6100 6455 6473
subst 5722 6100 5733 6335 6474
subst 5722 5733 5697 6099 6475
subst 5712 4861 17 5720 6476
subst 5702 5704 645 5708 6477
mp 5698 5699 6478
intro 6479
mp 5695 1236 6480
intro 6481
gen 6482
mp 5690 1236 6483
intro 6484
dne 6485
mp 5687 1236 6486
intro 6487
gen 6488
mp 602 5683 6489
intro 6490
dne 6491
mp 616 5677 6492
intro 6493
intro 6494
intro 6495
gen 6496
gen 6497
gen 6498
gen 6499
gen 6500
mp 626 5670 6501
intro 6502
* 773 260
+ 112 6504
= 6505 1
* 5 112
* 1 6507
* 17 112
* 1 6509
* 112 112
* 17 6511
* 1 6512
+ 17 6509
+ 5 6514
+ 6513 6515
+ 6510 6516
+ 6508 6517
+ 64 6518
* 5 260
+ 6520 112
* 6521 230
+ 6522 17
= 1 6523
= 6523 1
+ 6513 6514
+ 6510 6526
+ 6508 6527
+ 64 6528
+ 6529 5
* 5 17
* 17 127
* 5 6532
* 112 127
* 5 6534
* 127 127
* 112 6536
* 5 6537
+ 112 6534
+ 6538 6539
+ 6535 6540
+ 6533 6541
+ 6531 6542
+ 6543 17
= 6544 1
+ 6528 5
+ 64 6546
+ 6542 17
+ 6531 6548
+ 6531 1
= 6549 6550
= 6548 1
+ 6527 5
+ 6508 6553
+ 6541 17
+ 6533 6555
+ 6533 1
= 6556 6557
= 6555 1
+ 6526 5
+ 6510 6560
+ 6540 17
+ 6535 6562
+ 6535 1
= 6563 6564
= 6562 1
+ 6514 5
+ 6513 6567
+ 6539 17
+ 6538 6569
+ 6538 1
= 6570 6571
= 6569 1
+ 5 6509
+ 17 6574
+ 112 25
+ 17 113
= 6576 6577
spec 2026 5 2027
spec 6578 6509 6579
+ 6509 5
+ 17 6581
+ 6534 17
+ 112 6583
= 6584 113
+ 6534 1
+ 1 6534
= 6586 6587
spec 15 6509 1236
spec 6588 5 6589
refl 6582
law 6591
subst 6585 6581 6574 6590 6592
+ 6539 1
+ 112 6586
= 6594 6595
spec 2047 6509 2048
spec 6596 5 6597
subst 6573 6582 6575 6593 6598
subst 6573 6575 6515 6580 6599
refl 6568
law 6601
subst 6572 6567 6515 6600 6602
+ 6540 1
+ 6538 6594
= 6604 6605
* 232 232
* 127 6607
* 17 6608
+ 6609 5
+ 6610 1
+ 6609 8
= 6611 6612
all 6613
spec 23 6513 1236
spec 6614 6514 6615
spec 6606 5 6616
subst 6566 6568 6516 6603 6617
refl 6561
law 6619
subst 6565 6560 6516 6618 6620
+ 6541 1
+ 6535 6604
= 6622 6623
* 17 5723
+ 6625 5
+ 6626 1
+ 6625 8
= 6627 6628
all 6629
spec 23 6510 1236
spec 6630 6526 6631
spec 6624 5 6632
subst 6559 6561 6517 6621 6633
refl 6554
law 6635
subst 6558 6553 6517 6634 6636
+ 6542 1
+ 6533 6622
= 6638 6639
* 112 232
* 17 6641
+ 6642 5
+ 6643 1
+ 6642 8
= 6644 6645
all 6646
spec 23 6508 1236
spec 6647 6527 6648
spec 6640 5 6649
subst 6552 6554 6518 6637 6650
refl 6547
law 6652
subst 6551 6546 6518 6651 6653
+ 6543 1
+ 6531 6638
= 6655 6656
+ 6581 1
+ 6509 8
= 6658 6659
all 6660
spec 23 64 1236
spec 6661 6528 6662
spec 6657 5 6663
subst 6545 6547 6519 6654 6664
= 6523 42
= 6522 1
+ 6510 17
+ 64 6668
* 6669 2081
+ 6535 112
+ 6531 6671
* 6672 6033
= 6673 1
+ 64 6508
+ 6675 6527
+ 6531 6533
+ 6677 1
+ 6531 6557
= 6678 6679
spec 6661 6508 6662
spec 6680 6527 6681
* 64 2081
* 6668 2081
+ 6683 6684
* 6531 6033
* 6671 6033
+ 6686 6687
= 6688 1
+ 6675 6684
+ 6677 6687
= 6691 6678
= 6687 1
+ 6510 6513
+ 6694 6514
+ 6535 6538
+ 6696 1
+ 6535 6571
= 6697 6698
spec 6630 6513 6631
spec 6699 6514 6700
* 6510 2081
* 17 2081
+ 6702 6703
* 6535 6033
* 112 6033
+ 6705 6706
= 6707 1
+ 6694 6703
+ 6696 6706
= 6710 6697
= 6706 1
+ 3338 6509
* 112 51
+ 6714 6534
= 6715 6587
spec 53 17 1236
refl 6713
law 6718
subst 6716 3338 17 6717 6719
* 112 216
+ 6714 299
= 6721 6722
* 127 8
+ 269 909
= 6724 6725
all 6726
spec 74 17 1236
spec 6727 51 6728
spec 6723 112 6729
subst 6712 6713 6514 6720 6730
refl 6709
law 6732
subst 6711 6703 6514 6731 6733
+ 1 6706
= 6707 6735
= 6705 1
* 6510 51
* 6510 112
+ 6738 6739
* 6535 51
* 6535 127
+ 6741 6742
= 6743 1
+ 6510 6739
+ 6535 6742
= 6746 6564
= 6742 1
* 6509 112
* 1 6749
* 6534 127
* 5 6751
= 6752 59
* 6534 1
* 112 909
= 6754 6755
* 269 1
* 127 59
= 6757 6758
all 6759
spec 86 17 1236
spec 6760 112 6761
spec 6756 112 6762
refl 6750
law 6764
subst 6753 6749 6512 6763 6765
* 6535 1
* 5 6754
= 6767 6768
spec 85 6509 6378
spec 6769 112 6770
subst 6748 6750 6513 6766 6771
refl 6745
law 6773
subst 6747 6739 6513 6772 6774
+ 1 6742
= 6743 6776
spec 53 6510 1236
refl 6740
law 6779
subst 6777 6738 6510 6778 6780
subst 6744 6745 6694 6775 6781
* 6535 216
+ 6741 6767
= 6783 6784
* 6625 8
* 6625 5
* 6625 1
+ 6787 6788
= 6786 6789
all 6790
spec 74 6510 1236
spec 6791 51 6792
spec 6785 112 6793
subst 6737 6740 6694 6782 6794
refl 6704
law 6796
subst 6736 6702 6694 6795 6797
subst 6708 6709 6695 6734 6798
* 6671 1
+ 6767 299
= 6800 6801
* 6626 1
+ 6788 59
= 6803 6804
all 6805
spec 80 6510 1236
spec 6806 17 6807
spec 6802 2081 6808
subst 6693 6704 6695 6799 6809
subst 6693 6695 6527 6701 6810
refl 6690
law 6812
subst 6692 6684 6527 6811 6813
+ 1 6687
= 6688 6815
= 6686 1
* 64 51
* 64 112
+ 6818 6819
* 6531 51
* 6531 127
+ 6821 6822
= 6823 1
+ 64 6819
+ 6531 6822
= 6826 6550
* 6531 1
* 5 70
= 6828 6829
spec 85 5 6378
spec 6830 112 6831
refl 6825
law 6833
subst 6827 6819 6508 6832 6834
+ 1 6822
= 6823 6836
spec 53 64 1236
refl 6820
law 6839
subst 6837 6818 64 6838 6840
subst 6824 6825 6675 6835 6841
* 6531 216
+ 6821 6828
= 6843 6844
* 6509 8
* 6509 5
* 6509 1
+ 6847 6848
= 6846 6849
all 6850
spec 74 64 1236
spec 6851 51 6852
spec 6845 112 6853
subst 6817 6820 6675 6842 6854
refl 6685
law 6856
subst 6816 6683 6675 6855 6857
subst 6689 6690 6676 6814 6858
* 6672 1
+ 6828 6800
= 6860 6861
* 6581 1
+ 6848 59
= 6863 6864
all 6865
spec 80 64 1236
spec 6866 6668 6867
spec 6862 2081 6868
subst 6674 6685 6676 6859 6869
subst 6674 6676 6529 6682 6870
* 6669 253
* 6672 230
= 6873 6860
= 230 1
spec 6278 51 6279
= 1 6058
= 6058 1
= 6064 193
add0 112
law 6880
refl 2114
law 6882
subst 6879 2113 112 6881 6883
addS 112 0
law 6885
subst 6878 2114 253 6884 6886
refl 2108
law 6888
subst 6877 2108 253 6887 6889
subst 6875 2108 2081 6876 6890
refl 6872
law 6892
subst 6874 253 2081 6891 6893
* 1 230
= 6522 6895
= 6521 1
+ 64 6510
+ 6898 17
+ 6531 6535
+ 6900 1
+ 6531 6564
= 6901 6902
spec 6661 6510 6662
spec 6903 17 6904
= 6521 2104
= 6520 1
* 1 6574
* 5 25
+ 6531 59
= 6909 6910
spec 73 5 5945
spec 6911 6509 6912
= 6520 59
= 260 1
= 260 42
= 909 6373
spec 66 112 1236
spec 6917 17 6918
refl 582
law 6920
subst 6916 494 6509 6919 6921
subst 6915 6581 6574 6590 6922
refl 585
law 6924
subst 6914 582 6574 6923 6925
subst 6907 6908 6898 6913 6926
refl 586
law 6928
subst 6906 585 6898 6927 6929
subst 6897 6899 6669 6905 6930
refl 587
law 6932
subst 6896 586 6669 6931 6933
subst 6667 6872 6670 6894 6934
subst 6667 6670 6529 6871 6935
refl 588
law 6937
subst 6666 587 6529 6936 6938
subst 6525 6530 6519 6665 6939
subst 6524 588 6519 6940 6938
+ 6513 6574
+ 6510 6942
+ 6508 6943
+ 64 6944
+ 17 6945
+ 17 6534
+ 6538 6947
+ 6535 6948
+ 6533 6949
+ 6531 6950
+ 112 6951
= 6952 1
+ 17 6944
+ 64 6954
+ 112 6950
+ 6531 6956
= 6957 6550
= 6956 1
+ 17 6943
+ 6508 6960
+ 112 6949
+ 6533 6962
= 6963 6557
= 6962 1
+ 17 6942
+ 6510 6966
+ 112 6948
+ 6535 6968
= 6969 6564
= 6968 1
+ 6513 6575
+ 112 6947
+ 6538 6973
= 6974 6571
refl 6972
law 6976
subst 6975 6575 6515 6580 6977
+ 112 6571
+ 6538 113
= 6979 6980
spec 2026 6513 2027
spec 6981 6574 6982
subst 6971 6972 6516 6978 6983
refl 6967
law 6985
subst 6970 6966 6516 6984 6986
+ 112 6564
+ 6535 113
= 6988 6989
spec 2026 6510 2027
spec 6990 6942 6991
subst 6965 6967 6517 6987 6992
refl 6961
law 6994
subst 6964 6960 6517 6993 6995
+ 112 6557
+ 6533 113
= 6997 6998
spec 2026 6508 2027
spec 6999 6943 7000
subst 6959 6961 6518 6996 7001
refl 6955
law 7003
subst 6958 6954 6518 7002 7004
+ 112 6550
+ 6531 113
= 7006 7007
spec 2026 64 2027
spec 7008 6944 7009
subst 6953 6955 6519 7005 7010
= 6505 113
= 6504 1
* 1 112
+ 1 7014
+ 51 7015
* 7016 6574
* 5 127
+ 5 7018
+ 51 7019
* 7020 6947
= 7021 1
+ 6508 6694
+ 64 7023
+ 6574 7024
+ 6533 6696
+ 6531 7026
+ 6947 7027
= 7028 1
+ 6513 6509
+ 6510 7030
+ 6508 7031
+ 64 7032
+ 5 7033
+ 6538 6534
+ 6535 7035
+ 6533 7036
+ 6531 7037
+ 17 7038
= 7039 1
+ 5 7032
+ 64 7041
+ 17 7037
+ 6531 7043
= 7044 6550
= 7043 1
+ 5 7031
+ 6508 7047
+ 17 7036
+ 6533 7049
= 7050 6557
= 7049 1
+ 5 7030
+ 6510 7053
+ 17 7035
+ 6535 7055
= 7056 6564
+ 17 6571
+ 6538 25
= 7058 7059
spec 6131 6513 6132
spec 7060 6509 7061
refl 7054
law 7063
subst 7057 7053 6942 7062 7064
+ 17 6564
+ 6535 25
= 7066 7067
spec 6131 6510 6132
spec 7068 7030 7069
subst 7052 7054 6943 7065 7070
refl 7048
law 7072
subst 7051 7047 6943 7071 7073
+ 17 6557
+ 6533 25
= 7075 7076
spec 6131 6508 6132
spec 7077 7031 7078
subst 7046 7048 6944 7074 7079
refl 7042
law 7081
subst 7045 7041 6944 7080 7082
+ 17 6550
+ 6531 25
= 7084 7085
spec 6131 64 6132
spec 7086 7032 7087
subst 7040 7042 6945 7083 7088
+ 6509 7024
+ 5 7090
+ 6534 7027
+ 17 7092
= 7093 25
= 7092 1
+ 6509 7023
+ 64 7096
+ 6534 7026
+ 6531 7098
= 7099 6550
= 7098 1
+ 6509 6694
+ 6508 7102
+ 6534 6696
+ 6533 7104
= 7105 6557
= 7104 1
+ 6509 6513
+ 6510 7108
+ 6534 6538
+ 6535 7110
= 7111 6564
spec 6588 6513 6589
refl 7109
law 7114
subst 7112 7108 7030 7113 7115
+ 6534 6564
+ 6535 6586
= 7117 7118
+ 5723 8
+ 5723 1
+ 5 7121
= 7120 7122
all 7123
spec 34 6509 1236
spec 7124 6510 7125
spec 7119 6513 7126
subst 7107 7109 7031 7116 7127
refl 7103
law 7129
subst 7106 7102 7031 7128 7130
+ 6534 6557
+ 6533 6586
= 7132 7133
spec 7124 6508 7125
spec 7134 6694 7135
subst 7101 7103 7032 7131 7136
refl 7097
law 7138
subst 7100 7096 7032 7137 7139
+ 6534 6550
+ 6531 6586
= 7141 7142
spec 7124 64 7125
spec 7143 7023 7144
subst 7095 7097 7033 7140 7145
refl 7091
law 7147
subst 7094 7090 7033 7146 7148
+ 6947 1
+ 17 6586
= 7150 7151
spec 5801 6509 5802
spec 7152 7024 7153
subst 7029 7091 7034 7149 7154
subst 7029 7034 6945 7089 7155
* 51 6574
* 7015 6574
+ 7157 7158
* 51 6947
* 7019 6947
+ 7160 7161
= 7162 1
+ 6574 7158
+ 6947 7161
= 7165 7150
= 7161 1
+ 6508 6513
+ 6898 7168
+ 6533 6538
+ 6900 7170
= 7171 1
+ 6510 7168
+ 64 7173
+ 6535 7170
+ 6531 7175
= 7176 6550
+ 6535 6557
+ 6533 6564
= 7178 7179
+ 6625 1
+ 5 7181
= 6628 7182
all 7183
spec 34 6510 1236
spec 7184 6508 7185
spec 7180 6513 7186
refl 7174
law 7188
subst 7177 7173 7023 7187 7189
spec 6903 7168 6904
subst 7172 7174 7024 7190 7191
* 7014 6574
+ 6908 7193
* 5 6947
* 7018 6947
+ 7195 7196
= 7197 1
+ 6898 7193
+ 6900 7196
= 7200 6901
= 7196 1
* 7014 5
* 7014 6509
+ 7203 7204
* 7018 17
* 7018 6534
+ 7206 7207
= 7208 1
+ 6508 7204
+ 6533 7207
= 7211 6557
= 7207 1
* 112 6509
* 1 7214
* 127 6534
* 5 7216
= 7217 59
= 7216 1
* 494 112
* 259 127
= 7221 6373
refl 7220
law 7223
subst 7222 494 6509 6919 7224
= 1 7221
* 259 1
* 127 299
= 7227 7228
all 6394
spec 86 112 1236
spec 7230 17 7231
spec 7229 112 7232
subst 7226 7220 7214 7233 7224
subst 7219 7220 6749 7225 7234
subst 7219 6749 6512 6763 7235
refl 7215
law 7237
subst 7218 7214 6512 7236 7238
* 7018 1
* 5 909
= 7240 7241
spec 85 112 6378
spec 7242 6509 7243
subst 7213 7215 6513 7239 7244
refl 7210
law 7246
subst 7212 7204 6513 7245 7247
+ 1 7207
= 7208 7249
= 7206 1
* 1 148
* 5 146
= 7253 59
spec 6917 5 6918
refl 7252
law 7256
subst 7254 148 6507 7255 7257
spec 7242 5 7243
subst 7251 7252 6508 7258 7259
refl 7205
law 7261
subst 7250 7203 6508 7260 7262
subst 7209 7210 7168 7248 7263
* 7018 25
+ 7206 7240
= 7265 7266
* 17 232
* 7268 8
* 7268 5
* 7268 1
+ 7270 7271
= 7269 7272
all 7273
spec 74 7014 1236
spec 7274 5 7275
spec 7267 6509 7276
subst 7202 7205 7168 7264 7277
refl 7199
law 7279
subst 7201 7193 7168 7278 7280
+ 1 7196
= 7197 7282
refl 7194
law 7284
subst 7283 6908 6898 6913 7285
subst 7198 7199 7169 7281 7286
* 7019 1
+ 59 7240
= 7288 7289
spec 79 7014 5971
spec 7290 6574 7291
subst 7167 7194 7169 7287 7292
subst 7167 7169 7024 7192 7293
refl 7164
law 7295
subst 7166 7158 7024 7294 7296
+ 1 7161
= 7162 7298
= 7160 1
* 51 6509
+ 1092 7301
* 51 6534
+ 1597 7303
= 7304 1
+ 5 7301
+ 17 7303
= 7307 25
spec 56 6509 1236
refl 7306
law 7310
subst 7308 7301 6509 7309 7311
+ 1 7303
= 7304 7313
spec 56 5 1236
refl 7302
law 7316
subst 7314 1092 5 7315 7317
subst 7305 7306 6574 7312 7318
* 51 25
+ 1597 55
= 7320 7321
* 51 8
+ 1092 55
= 7323 7324
all 7325
spec 74 51 1236
spec 7326 5 7327
spec 7322 6509 7328
subst 7300 7302 6574 7319 7329
refl 7159
law 7331
subst 7299 7157 6574 7330 7332
subst 7163 7164 7025 7297 7333
* 7020 1
+ 55 7288
= 7335 7336
spec 3361 7015 3362
spec 7337 6574 7338
subst 7022 7159 7025 7334 7339
subst 7022 7025 6945 7156 7340
* 7016 582
* 7020 260
= 7343 7335
refl 7342
law 7345
subst 7344 582 6574 6923 7346
* 1 260
= 6504 7348
= 773 1
+ 7015 51
+ 7019 51
= 7352 1
+ 51 7014
+ 1 7354
spec 1711 7014 1713
+ 7014 51
+ 1 7357
+ 7018 51
+ 5 7359
= 7360 8
+ 7018 1
+ 1 7018
= 7362 7363
spec 15 7014 1236
spec 7364 51 7365
refl 7358
law 7367
subst 7361 7357 7354 7366 7368
+ 7019 1
+ 5 7362
= 7370 7371
spec 22 7014 1727
spec 7372 51 7373
subst 7353 7358 7355 7369 7374
subst 7353 7355 7016 7356 7375
s 7015
= 1 7352
+ 7015 0
s 7379
+ 7019 0
s 7381
= 7382 193
add0 7015
law 7384
refl 7380
law 7386
subst 7383 7379 7015 7385 7387
addS 7015 0
law 7389
subst 7353 7380 7377 7388 7390
refl 7351
law 7392
subst 7378 7351 7377 7391 7393
= 773 193
= 238 1
* 2081 1
* 6033 5
= 7398 1
+ 55 299
+ 1092 269
= 7401 1
+ 1 299
+ 5 269
= 7404 8
spec 6917 1 6918
refl 7403
law 7407
subst 7405 299 7014 7406 7408
+ 1 269
= 7401 7410
refl 7400
law 7412
subst 7411 55 1 6439 7413
subst 7402 7403 7015 7409 7414
* 6033 1
+ 55 909
= 7416 7417
spec 3361 112 3362
spec 7418 1 7419
subst 7399 7400 7015 7415 7420
= 238 64
refl 436
law 7423
subst 7422 253 2081 6891 7424
subst 7396 7397 7015 7421 7425
refl 581
law 7427
subst 7395 436 7015 7426 7428
subst 7350 7377 7351 7394 7429
subst 7350 7351 7016 7376 7430
refl 583
law 7432
subst 7349 581 7016 7431 7433
subst 7013 7342 7017 7347 7434
subst 7013 7017 6945 7341 7435
refl 584
law 7437
subst 7012 583 6945 7436 7438
subst 6506 6946 6519 7011 7439
subst 6506 6519 588 6941 7440
gen 7441
gen 7442
gen 7443
gen 7444
mp 593 6503 7445
intro 7446
imp 317 5254
all 7448
imp 7449 89
all 7450
imp 7451 89
imp 204 7452
all 7453
spec 7453 1 1236
spec 92 1 1236
mp 92 7455 7456
intro 7457
imp 435 5254
all 7459
imp 7460 89
all 7461
imp 7462 89
imp 226 7463
imp 7453 7464
all 7465
= 7 0
imp 7467 89
all 7468
imp 7469 89
imp 7470 571
all 7471
imp 7472 89
all 7473
imp 7474 89
imp 97 7475
ind 7453
* 6 112
s 7478
* 7479 1
* 451 0
s 7481
= 7480 7482
imp 7483 89
all 7484
imp 7485 89
imp 7470 7486
all 7487
spec 7473 0 1236
spec 181 1 1236
imp 97 186
imp 4130 7491
all 2518
spec 125 193 1236
spec 7493 0 7494
spec 7492 1 7495
mp 7470 7496 1236
mp 97 7497 1965
mp 180 7490 7498
intro 7499
dne 7500
intro 7501
gen 7502
mp 7488 7489 7503
intro 7504
intro 7505
mp 7476 7477 7506
spec 1796 5 1798
mp 102 7508 1800
mp 226 7509 1236
mp 204 1236 7510
* 4252 17
s 7512
= 5264 7513
imp 7514 89
all 7515
imp 7516 89
imp 962 7517
all 7518
imp 7519 89
all 7520
imp 7521 89
* 525 5
= 7523 5462
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
* 647 5
= 7530 5473
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 927 7537
imp 2621 7538
imp 4250 7539
imp 2851 7540
imp 1385 4296
imp 220 7542
all 7543
* 792 5
s 5505
= 7545 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 226 7553
imp 4385 7554
imp 7544 7555
imp 2886 7556
all 7557
= 216 652
imp 7559 89
all 7560
imp 7561 89
= 59 797
imp 7563 89
all 7564
imp 7565 89
imp 509 7566
imp 220 7567
all 7568
* 3566 5
* 4476 1
s 7571
= 7570 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 226 7579
imp 520 7580
imp 7569 7581
imp 7562 7582
all 7583
all 7584
spec 541 112 1236
spec 7585 17 7586
spec 7558 17 7587
spec 7541 5 7588
mp 505 7589 1236
mp 516 7590 1236
mp 1277 7591 1530
mp 298 7592 1236
* 5610 17
s 7594
= 5638 7595
imp 7596 89
all 7597
imp 7598 89
imp 2157 7599
all 7600
imp 7601 89
all 7602
imp 7603 89
* 4576 1
* 4607 17
s 7606
= 7605 7607
imp 7608 89
all 7609
imp 7610 89
imp 2199 7611
all 7612
imp 7613 89
all 7614
imp 7615 89
* 127 7595
+ 7617 17
* 5610 7618
s 7619
= 5638 7620
imp 7621 89
all 7622
imp 7623 89
imp 2157 7624
all 7625
* 17 5462
+ 7627 1
spec 7614 7628 1236
* 3566 1
= 7630 5
imp 7631 89
all 7632
imp 7633 89
s 5713
* 5313 7635
* 112 7635
+ 7637 5
* 4252 7638
s 7639
= 1 7620
* 5610 1
s 7642
* 127 7643
+ 7644 1
* 5610 7645
s 7646
* 5612 7643
= 7647 7648
* 4607 1
s 7650
* 5 7651
+ 7652 1
* 4607 7653
s 7654
* 4607 5
s 7656
* 7657 7651
= 7655 7658
all 7659
spec 552 4252 1236
spec 7660 112 7661
spec 7649 5 7662
refl 7640
law 7664
subst 7641 7640 7636 7663 7665
imp 1047 89
* 5612 7595
= 5638 7668
imp 7669 89
all 7670
imp 7671 89
* 4607 232
s 7673
= 7630 7674
imp 7675 89
all 7676
imp 7677 89
* 7674 5
= 7630 7679
imp 7680 89
all 7681
imp 7682 89
imp 7678 7683
= 5563 17
imp 7685 89
all 7686
imp 7687 89
= 5563 69
imp 7689 89
all 7690
imp 7691 89
imp 7688 7692
all 7693
* 193 645
s 7695
spec 398 7696 1236
spec 7694 5313 7697
spec 7684 7635 7698
= 7605 7674
imp 7700 89
all 7701
imp 7702 89
imp 1115 7703
spec 7704 1 1236
spec 210 1 1236
spec 209 127 7706
spec 401 1 1236
spec 400 127 7708
mp 2157 7709 1236
mp 1322 7707 7710
mp 7667 7711 1236
mp 268 7705 7712
mp 5642 7699 7713
mp 7672 1236 7714
intro 7715
* 4607 112
s 7717
* 7674 7718
= 7605 7719
imp 7720 89
all 7721
imp 7722 89
subst 843 1 127 1236 5155
* 1041 797
s 7725
* 7726 1
= 7727 5
imp 7728 89
all 7729
imp 7730 89
* 7635 5313
= 1 7668
* 5612 1
* 1 5612
= 7734 7735
spec 66 5313 1236
spec 7736 7635 7737
refl 7636
law 7739
subst 7733 7636 7732 7738 7740
* 233 652
s 7742
* 7743 1
= 7744 7595
imp 7745 89
all 7746
imp 7747 89
= 7727 7718
imp 7749 89
all 7750
imp 7751 89
* 7718 5
= 7727 7753
imp 7754 89
all 7755
imp 7756 89
imp 7752 7757
* 1348 1366
s 7759
* 7760 1
= 7761 17
imp 7762 89
all 7763
imp 7764 89
= 7761 69
imp 7766 89
all 7767
imp 7768 89
imp 7765 7769
all 7770
* 230 645
s 7772
spec 398 7773 1236
spec 7771 7635 7774
spec 7758 5313 7775
* 7773 17
= 7777 7635
spec 7746 17 1236
mp 7778 7779 1236
intro 7780
mp 7748 7776 7781
subst 7731 7732 7636 7741 7782
subst 7723 127 1 7724 7783
mp 7672 1236 7784
intro 7785
mp 7667 7716 7786
intro 7787
dne 7788
subst 7634 7636 7640 7666 7789
intro 7790
gen 7791
mp 7626 7629 7792
intro 7793
mp 7616 1236 7794
intro 7795
gen 7796
mp 7526 1236 7797
intro 7798
dne 7799
mp 7604 1236 7800
intro 7801
gen 7802
mp 7529 7593 7803
intro 7804
dne 7805
mp 7522 1236 7806
intro 7807
gen 7808
mp 7451 7511 7809
intro 7810
dne 7811
intro 7812
intro 7813
gen 7814
mp 7466 7507 7815
mp 7454 7458 7816
intro 7817
intro 7818
gen 7819
gen 7820
mp 580 7447 7821
intro 7822
s 148
* 17 7824
+ 7825 5
* 112 7826
s 7827
= 7828 1
* 17 17
* 5 7830
* 1 7831
* 1 17
+ 7833 6531
+ 7832 7834
+ 51 7835
s 494
* 7837 7824
= 1 7838
= 7838 1
+ 51 6531
+ 51 7833
* 7841 7842
+ 51 6509
+ 51 6507
* 7844 7845
= 7846 1
+ 7832 6531
+ 7842 7848
* 5 6512
+ 7850 6509
+ 7845 7851
= 7852 1
+ 7833 7848
+ 51 7854
+ 6507 7851
+ 51 7856
= 7857 216
+ 7850 1
+ 6507 7859
+ 6507 1
+ 7850 7861
= 7860 7862
+ 6532 8
+ 6532 1
+ 5 7865
= 7864 7866
all 7867
spec 34 7833 1236
spec 7868 7832 7869
spec 7863 6531 7870
refl 7855
law 7872
subst 7858 7854 7835 7871 7873
+ 7845 1
+ 51 7861
= 7875 7876
+ 1648 1
= 7878 1710
all 7879
spec 23 51 1236
spec 7880 7833 7881
spec 7877 7848 7882
subst 7853 7855 7836 7874 7883
* 51 7842
* 6531 7842
+ 7885 7886
* 51 7845
* 6509 7845
+ 7888 7889
= 7890 1
+ 7842 7886
+ 7845 7889
= 7893 7875
= 7889 1
+ 6531 7832
+ 6509 1
+ 1 6509
= 7897 7898
spec 15 6531 1236
spec 7899 7832 7900
* 6531 7833
+ 6821 7902
* 6509 51
* 6509 6507
+ 7904 7905
= 7906 1
+ 6531 7902
+ 6509 7905
= 7909 7897
= 7905 1
* 1 7830
* 5 7912
* 5 6511
* 17 7914
= 7915 1
* 64 7830
spec 6830 7830 6831
* 59 7830
* 69 6511
* 1 6511
= 7920 7921
= 70 7833
spec 66 5 1236
spec 7923 1 7924
refl 7919
law 7926
subst 7922 59 64 7925 7927
= 1 7920
* 148 1
* 112 59
= 7930 7931
all 7932
spec 86 5 1236
spec 7933 1 7934
spec 84 7830 7935
subst 7929 7919 7913 7936 7927
subst 7916 7919 7917 7928 7937
subst 7916 7917 7832 7918 7938
* 17 7833
* 5 7940
* 112 6507
* 17 7942
= 7943 70
= 7942 1
* 7833 17
* 6507 1
* 5 299
= 7947 7948
spec 85 17 6378
spec 7949 17 7950
* 70 17
* 148 112
= 7953 7014
= 299 7014
spec 66 17 1236
spec 7955 1 7956
refl 7952
law 7958
subst 7954 70 7833 7957 7959
= 1 7953
spec 6760 1 6761
spec 7932 17 7962
subst 7961 7952 7940 7963 7959
subst 7945 7952 7946 7960 7964
subst 7945 7946 7912 7951 7965
refl 7941
law 7967
subst 7944 7940 7912 7966 7968
* 17 299
= 6848 7970
spec 7933 17 7934
spec 7971 7833 7972
subst 7911 7941 7913 7969 7973
subst 7911 7913 7832 7939 7974
refl 7908
law 7976
subst 7910 7902 7832 7975 7977
+ 1 7905
= 7906 7979
spec 53 6531 1236
refl 7903
law 7982
subst 7980 6821 6531 7981 7983
subst 7907 7908 7896 7978 7984
* 6509 216
+ 7904 6848
= 7986 7987
* 6534 8
* 6534 5
+ 7990 6754
= 7989 7991
all 7992
spec 74 6531 1236
spec 7993 51 7994
spec 7988 7833 7995
subst 7895 7903 7896 7985 7996
subst 7895 7896 7848 7901 7997
refl 7892
law 7999
subst 7894 7886 7848 7998 8000
+ 1 7889
= 7890 8002
= 7888 1
* 51 7833
+ 3335 8005
* 51 6507
+ 3335 8007
= 8008 1
+ 51 8005
+ 51 8007
= 8011 216
spec 56 7833 1236
refl 8010
law 8014
subst 8012 8005 7833 8013 8015
+ 1 8007
= 8008 8017
refl 8006
law 8019
subst 8018 3335 51 3350 8020
subst 8009 8010 7842 8016 8021
* 51 216
+ 3335 55
= 8023 8024
spec 7326 51 7327
spec 8025 7833 8026
subst 8004 8006 7842 8022 8027
refl 7887
law 8029
subst 8003 7885 7842 8028 8030
subst 7891 7892 7849 8001 8031
* 7844 1
+ 55 6848
= 8033 8034
spec 3361 6531 3362
spec 8035 7842 8036
subst 7847 7887 7849 8032 8037
subst 7847 7849 7836 7884 8038
* 7841 543
* 7844 7824
= 8041 8033
= 7824 1
+ 7833 51
+ 1 6507
= 7861 8045
spec 15 7833 1236
spec 8046 51 8047
s 7833
+ 6507 51
= 1 8050
= 8050 1
+ 7833 0
s 8053
+ 6507 0
s 8055
= 8056 193
add0 7833
law 8058
refl 8054
law 8060
subst 8057 8053 7833 8059 8061
addS 7833 0
law 8063
subst 8052 8054 8049 8062 8064
refl 8044
law 8066
subst 8051 8044 8049 8065 8067
= 7824 193
refl 543
law 8070
subst 8069 70 7833 7957 8071
subst 8043 8049 8044 8068 8072
subst 8043 8044 7842 8048 8073
refl 8040
law 8075
subst 8042 543 7842 8074 8076
* 1 7824
= 7838 8078
= 7837 1
+ 6531 51
spec 7899 51 7900
s 6531
+ 6509 51
= 1 8084
= 8084 1
+ 6531 0
s 8087
+ 6509 0
s 8089
= 8090 193
add0 6531
law 8092
refl 8088
law 8094
subst 8091 8087 6531 8093 8095
addS 6531 0
law 8097
subst 8086 8088 8083 8096 8098
refl 8081
law 8100
subst 8085 8081 8083 8099 8101
= 7837 193
spec 7955 5 7956
refl 548
law 8105
subst 8103 69 6531 8104 8106
subst 8080 8083 8081 8102 8107
subst 8080 8081 7841 8082 8108
refl 549
law 8110
subst 8079 548 7841 8109 8111
subst 7840 8040 7843 8077 8112
subst 7840 7843 7836 8039 8113
subst 7839 549 7836 8114 8111
+ 7835 51
+ 6507 6509
+ 7850 8117
+ 8118 51
= 8119 1
+ 51 7834
+ 7832 8121
+ 7850 216
+ 51 7859
= 8123 8124
* 17 6537
+ 8126 8
+ 8126 1
+ 5 8128
= 8127 8129
all 8130
spec 34 7832 1236
spec 8131 51 8132
spec 8125 7834 8133
+ 7834 51
+ 7832 8135
+ 8117 51
+ 7850 8137
= 8138 7859
= 8137 1
+ 7833 7841
+ 6507 216
= 8142 7876
spec 7868 51 7869
spec 8143 6531 8144
+ 7833 8081
+ 6507 8084
= 8147 7861
refl 8146
law 8149
subst 8148 8081 7841 8082 8150
+ 8117 1
+ 6507 7897
= 8152 8153
+ 6532 5
+ 8155 1
= 8156 7864
all 8157
spec 23 7833 1236
spec 8158 6531 8159
spec 8154 51 8160
subst 8140 8146 8141 8151 8161
subst 8140 8141 8121 8145 8162
refl 8136
law 8164
subst 8139 8135 8121 8163 8165
+ 8118 1
+ 7850 8152
= 8167 8168
+ 8126 5
+ 8170 1
= 8171 8127
all 8172
spec 23 7832 1236
spec 8173 7834 8174
spec 8169 51 8175
subst 8120 8136 8122 8166 8176
subst 8120 8122 7836 8134 8177
s 7835
= 1 8119
+ 7835 0
s 8181
+ 8118 0
s 8183
= 8184 193
add0 7835
law 8186
refl 8182
law 8188
subst 8185 8181 7835 8187 8189
addS 7835 0
law 8191
subst 8120 8182 8179 8190 8192
refl 8116
law 8194
subst 8180 8116 8179 8193 8195
= 7828 193
= 7827 1
* 1 6531
+ 8199 5
+ 1 8200
* 17 8201
* 5 6509
+ 8203 17
+ 5 8204
* 112 8205
= 8206 1
* 17 8200
+ 70 8208
* 112 8204
+ 148 8210
= 8211 1
+ 7833 8208
+ 6507 8210
= 8214 7861
= 8210 1
* 17 8199
+ 8217 69
* 112 8203
+ 8219 494
= 8220 1
+ 7832 69
+ 7850 494
= 8223 7859
refl 8222
law 8225
subst 8224 69 6531 8104 8226
+ 1 494
= 8220 8228
= 8219 1
* 17 6531
* 1 8231
* 5 7214
= 8233 59
= 7214 1
* 6531 17
spec 7971 17 7972
* 69 17
= 7220 7014
refl 8238
law 8240
subst 8239 69 6531 8104 8241
= 1 7220
* 494 1
* 112 70
= 8244 8245
spec 6760 5 6761
spec 8246 17 8247
subst 8243 8238 8231 8248 8241
subst 8235 8238 8236 8242 8249
subst 8235 8236 7831 8237 8250
refl 8232
law 8252
subst 8234 8231 7831 8251 8253
* 7833 6531
spec 7949 6531 7950
* 70 6531
* 148 6509
= 8258 6510
refl 8257
law 8260
subst 8259 70 7833 7957 8261
= 1 8258
spec 7932 6531 7962
subst 8263 8257 8217 8264 8261
subst 8230 8257 8255 8262 8265
subst 8230 8255 8232 8256 8266
subst 8230 8232 7832 8254 8267
refl 8218
law 8269
subst 8229 8217 7832 8268 8270
subst 8221 8222 7848 8227 8271
+ 8203 1
* 112 8273
+ 8219 299
= 8274 8275
spec 6727 8199 6728
spec 8276 5 8277
subst 8216 8218 7848 8272 8278
refl 8213
law 8280
subst 8215 8208 7848 8279 8281
+ 1 8210
= 8211 8283
refl 8209
law 8285
subst 8284 70 7833 7957 8286
subst 8212 8213 7854 8282 8287
spec 6727 1 6728
spec 5908 8200 8289
subst 8207 8209 7854 8288 8290
subst 8207 7854 7835 7871 8291
= 7827 299
= 7826 1
+ 8200 1
+ 8204 5
= 8296 1
+ 8199 13
+ 8203 8
+ 5 8273
= 8299 8300
* 17 6534
+ 8302 8
+ 8302 1
+ 5 8304
= 8303 8305
all 8306
spec 34 8199 1236
spec 8307 1 8308
spec 8301 5 8309
+ 8199 8
+ 8203 18
= 8312 8273
refl 8311
law 8314
subst 8313 8 13 6089 8315
+ 8204 1
+ 8203 25
= 8317 8318
+ 8302 5
+ 8320 1
= 8321 8303
all 8322
spec 23 8199 1236
spec 8323 5 8324
spec 8319 1 8325
subst 8297 8311 8298 8316 8326
subst 8297 8298 8201 8310 8327
= 7826 13
= 7825 1
* 5 7842
* 17 7845
= 8332 1
+ 5 8199
spec 3308 8199 3309
* 5 7833
+ 3336 8336
* 17 6507
+ 3338 8338
= 8339 1
+ 5 8336
+ 17 8338
= 8342 25
= 8338 1
* 64 17
spec 6830 17 6831
* 59 17
* 69 112
= 8348 7014
refl 8347
law 8350
subst 8349 59 64 7925 8351
= 1 8348
spec 84 17 7935
subst 8353 8347 8336 8354 8351
subst 8344 8347 8345 8352 8355
subst 8344 8345 8199 8346 8356
refl 8341
law 8358
subst 8343 8336 8199 8357 8359
+ 1 8338
= 8339 8361
refl 8337
law 8363
subst 8362 3336 5 3344 8364
subst 8340 8341 8334 8360 8365
spec 5924 7833 5925
subst 8333 8337 8334 8366 8367
subst 8333 8334 8200 8335 8368
= 7825 70
refl 544
law 8371
subst 8370 543 7842 8074 8372
subst 8330 8331 8200 8369 8373
refl 545
law 8375
subst 8329 544 8200 8374 8376
subst 8294 8295 8201 8328 8377
refl 546
law 8379
subst 8293 545 8201 8378 8380
subst 8198 8202 7835 8292 8381
refl 547
law 8383
subst 8197 546 7835 8382 8384
subst 7829 8179 8116 8196 8385
subst 7829 8116 7836 8178 8386
subst 7829 7836 549 8115 8387
gen 8388
gen 8389
gen 8390
mp 553 7823 8391
intro 8392
* 3955 5
* 7773 1
s 8395
= 8394 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
= 58 232
imp 8404 89
all 8405
spec 4249 193 1236
spec 378 1 1236
mp 378 8407 8408
= 113 127
imp 8410 89
all 8411
imp 8412 89
imp 743 186
imp 908 8414
spec 7493 17 7494
spec 8415 112 8416
+ 193 5
= 8418 17
spec 315 5 1236
+ 6 17
= 8421 1
+ 51 13
+ 168 5
= 1 8424
= 8424 1
+ 2079 5
= 8427 1
+ 51 18
= 8429 216
refl 1710
law 8431
subst 8430 8 13 6089 8432
+ 2079 1
+ 51 25
= 8434 8435
spec 7880 5 7881
spec 8436 1 8437
subst 8428 1710 8423 8433 8438
= 8424 13
refl 7
law 8441
subst 8440 6 1648 3325 8442
subst 8426 7878 8423 8439 8443
subst 8425 7 8423 8444 8442
+ 216 5
spec 7880 1 7881
spec 7879 5 8447
= 8421 42
refl 8418
law 8450
subst 8449 193 216 1697 8451
subst 8422 8446 8423 8448 8452
subst 8422 8423 7 8445 8453
subst 8422 7 17 1236 8454
mp 8419 8420 8455
intro 8456
mp 317 8417 8457
mp 8413 8458 1236
mp 927 8409 8459
* 4410 5
s 7744
= 8461 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
* 3955 1
* 3954 3954
* 3954 8471
s 8472
= 8470 8473
imp 8474 89
all 8475
= 216 3954
imp 8477 89
all 8478
imp 8479 89
spec 492 521 1236
= 216 238
imp 8482 89
all 8483
imp 8484 89
imp 220 8485
imp 958 8486
spec 386 168 1236
spec 8487 232 8488
mp 830 8489 5440
mp 2886 8490 1236
mp 8480 8481 8491
* 233 797
s 8493
* 8494 5
s 7727
= 8495 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
* 230 17
* 230 4409
* 8504 8505
+ 8506 5
* 4410 8507
= 8508 8462
imp 8509 89
all 8510
imp 8511 89
* 253 3954
* 1180 8513
+ 8514 1
spec 8501 8515 1236
* 3955 8515
* 7773 8514
s 8518
= 8517 8519
spec 8510 8514 1236
= 8508 1
* 3955 8514
+ 8523 8470
* 4410 8506
+ 8525 8461
= 8526 1
+ 8523 8473
* 4409 4409
* 4409 8529
s 8530
+ 8525 8531
= 8532 1
* 646 8514
s 8534
+ 8523 8535
* 4300 8506
s 8537
+ 8525 8538
= 8539 1
+ 3955 646
* 8541 8514
s 8542
+ 4410 4300
* 8544 8506
s 8545
* 1 8506
s 8547
= 8546 8548
= 1 7743
= 7743 1
+ 253 168
* 8552 645
s 8553
+ 230 253
* 8555 652
s 8556
= 8557 1
+ 3954 646
s 8559
= 1 8544
+ 4410 1
+ 4409 1
s 8563
= 8562 8564
spec 11 3954 1236
spec 8565 646 8566
refl 8541
law 8568
subst 8561 8541 8560 8567 8569
= 8557 193
* 8555 1
+ 241 436
= 8572 8573
+ 233 5
* 8575 1
+ 2158 59
= 8576 8577
all 8578
spec 80 253 1236
spec 8579 168 8580
spec 8574 645 8581
refl 8554
law 8583
subst 8571 8553 8559 8582 8584
subst 8558 8560 8541 8570 8585
* 1 652
s 8587
= 7743 8588
+ 253 17
s 8590
= 1 8555
addS 253 17
law 8593
refl 8552
law 8595
subst 8592 8552 8591 8594 8596
= 233 193
+ 230 112
= 1 8599
refl 8590
law 8601
subst 8600 8590 127 1236 8602
refl 230
law 8604
subst 8598 127 8590 8603 8605
subst 6057 8591 8552 8597 8606
refl 7773
law 8608
subst 8589 230 8552 8607 8609
subst 8551 8554 8541 8586 8610
subst 8550 7773 8541 8611 8609
refl 8543
law 8613
subst 8549 8541 7773 8612 8614
+ 8523 8534
s 8616
+ 8525 8537
s 8618
= 8619 193
= 1 8545
* 8544 1
* 4410 1
* 4300 1
+ 8623 8624
= 8622 8625
+ 8494 5
* 8627 1
* 8494 1
+ 8629 59
= 8628 8630
all 8631
spec 80 3955 1236
spec 8632 646 8633
spec 8626 8514 8634
refl 8542
law 8636
subst 8621 8542 8616 8635 8637
refl 8617
law 8639
subst 8620 8616 8542 8638 8640
addS 8523 8534
law 8642
subst 8540 8617 8543 8641 8643
subst 8540 8543 8519 8615 8644
+ 8525 193
= 8532 8646
= 1 8537
= 8537 1
* 168 1180
* 645 8513
* 8650 8651
* 652 8505
* 1 8653
= 8654 8530
* 253 8504
= 1 8656
= 8656 1
* 168 5
* 253 8659
* 253 17
* 230 8661
= 8662 241
refl 8660
law 8664
subst 8663 8659 645 1236 8665
+ 8203 6507
+ 6531 8667
+ 5 8668
= 1 8662
= 8662 1
+ 5 6531
* 2081 8672
* 6033 6514
= 8674 1
+ 8672 8667
+ 6514 1
+ 17 7897
= 8677 8678
spec 5801 6531 5802
spec 8679 8667 8680
* 51 8672
* 112 8672
+ 8682 8683
* 51 6514
* 127 6514
+ 8685 8686
= 8687 1
+ 8672 8683
+ 6514 8686
= 8690 8677
= 8686 1
+ 6507 8203
+ 1 6532
= 7865 8694
spec 15 6507 1236
spec 8695 8203 8696
* 112 6531
+ 148 8698
* 127 6509
+ 146 8700
= 8701 1
+ 6507 8698
+ 6532 8700
= 8704 7865
= 8700 1
* 5 494
* 17 259
= 8708 70
refl 8707
law 8710
subst 8709 494 6509 6919 8711
* 6507 17
* 6532 1
* 17 909
= 8714 8715
spec 7933 112 7934
spec 8716 17 8717
* 148 17
* 146 112
= 8720 7014
refl 8719
law 8722
subst 8721 148 6507 7255 8723
= 1 8720
* 146 1
* 127 70
= 8726 8727
spec 7230 5 7231
spec 8728 17 8729
subst 8725 8719 8698 8730 8723
subst 8706 8719 8713 8724 8731
subst 8706 8713 8707 8718 8732
subst 8706 8707 8203 8712 8733
refl 8703
law 8735
subst 8705 8698 8203 8734 8736
+ 1 8700
= 8701 8738
refl 8699
law 8740
subst 8739 148 6507 7255 8741
subst 8702 8703 8693 8737 8742
* 127 25
+ 146 909
= 8744 8745
* 232 8
+ 6382 2852
= 8747 8748
all 8749
spec 74 112 1236
spec 8750 5 8751
spec 8746 6531 8752
subst 8692 8699 8693 8743 8753
subst 8692 8693 8667 8697 8754
refl 8689
law 8756
subst 8691 8683 8667 8755 8757
+ 1 8686
= 8687 8759
= 8685 1
* 51 6531
+ 1092 8762
+ 1597 7301
= 8764 1
+ 5 8762
+ 17 7301
= 8767 25
spec 56 6531 1236
refl 8766
law 8770
subst 8768 8762 6531 8769 8771
+ 1 7301
= 8764 8773
refl 8763
law 8775
subst 8774 1092 5 7315 8776
subst 8765 8766 8672 8772 8777
spec 7322 6531 7328
subst 8761 8763 8672 8778 8779
refl 8684
law 8781
subst 8760 8682 8672 8780 8782
subst 8688 8689 8676 8758 8783
spec 7418 8672 7419
subst 8675 8684 8676 8784 8785
subst 8675 8676 8669 8681 8786
* 2081 8659
* 6033 8661
= 8789 7416
= 8661 1
* 2079 5
* 2081 17
= 8793 1
+ 1092 69
+ 1597 494
= 8796 1
+ 5 69
+ 17 494
= 8799 25
refl 8798
law 8801
subst 8800 69 6531 8104 8802
= 8796 8228
refl 8795
law 8805
subst 8804 1092 5 7315 8806
subst 8797 8798 8672 8803 8807
= 7397 7400
spec 3361 17 3362
spec 8809 5 8810
subst 8794 8795 8672 8808 8811
= 8661 7833
refl 8659
law 8814
subst 8813 168 2079 2127 8815
subst 8791 8792 8672 8812 8816
refl 8788
law 8818
subst 8790 8659 8672 8817 8819
* 1 8661
= 8662 8821
subst 8822 253 2081 6891 8665
subst 8671 8788 8673 8820 8823
subst 8671 8673 8669 8787 8824
subst 8670 8660 8669 8825 8665
+ 5 6507
* 2079 8827
+ 17 6532
* 2081 8829
= 8830 1
+ 6531 8203
+ 8827 8832
+ 6509 8302
+ 8829 8834
= 8835 1
+ 6507 8832
+ 5 8837
+ 6532 8834
+ 17 8839
= 8840 25
= 8839 1
+ 6531 8693
+ 6532 8302
+ 6509 8844
= 8845 7897
refl 8843
law 8847
subst 8846 8693 8667 8697 8848
+ 6532 7897
+ 6509 7865
= 8850 8851
+ 6641 8
+ 6641 1
+ 5 8854
= 8853 8855
all 8856
spec 34 6507 1236
spec 8857 6531 8858
spec 8852 8203 8859
subst 8842 8843 8668 8849 8860
refl 8838
law 8862
subst 8841 8837 8668 8861 8863
+ 8829 1
+ 17 7865
= 8865 8866
spec 5801 6507 5802
spec 8867 8832 8868
subst 8836 8838 8669 8864 8869
* 51 8827
* 17 8827
+ 8871 8872
* 51 8829
* 112 8829
+ 8874 8875
= 8876 1
+ 8827 8872
+ 8829 8875
= 8879 8865
= 8875 1
+ 69 8338
* 112 6532
+ 494 8883
= 8884 1
+ 6531 8338
+ 6509 8883
= 8887 7897
= 8883 1
* 6531 112
spec 7971 112 7972
* 494 127
= 8892 6373
refl 8348
law 8894
subst 8893 69 6531 8104 8895
= 1 8892
spec 8246 112 8247
subst 8897 8348 8338 8898 8895
subst 8889 8348 8890 8896 8899
subst 8889 8890 8203 8891 8900
refl 8886
law 8902
subst 8888 8338 8203 8901 8903
+ 1 8883
= 8884 8905
refl 8882
law 8907
subst 8906 69 6531 8104 8908
subst 8885 8886 8832 8904 8909
* 112 25
+ 494 299
= 8911 8912
spec 6727 5 6728
spec 8913 6507 8914
subst 8881 8882 8832 8910 8915
refl 8878
law 8917
subst 8880 8872 8832 8916 8918
+ 1 8875
= 8876 8920
= 8874 1
+ 1092 8007
* 51 6532
+ 1597 8924
= 8925 1
+ 5 8007
+ 17 8924
= 8928 25
spec 56 6507 1236
refl 8927
law 8931
subst 8929 8007 6507 8930 8932
+ 1 8924
= 8925 8934
refl 8923
law 8936
subst 8935 1092 5 7315 8937
subst 8926 8927 8827 8933 8938
spec 7322 6507 7328
subst 8922 8923 8827 8939 8940
refl 8873
law 8942
subst 8921 8871 8827 8941 8943
subst 8877 8878 8833 8919 8944
spec 8809 8827 8810
subst 8831 8873 8833 8945 8946
subst 8831 8833 8669 8870 8947
* 2079 1180
* 2081 8504
= 8950 7397
= 8504 1
* 2081 5
* 6033 17
= 8954 1
+ 1092 148
+ 1597 146
= 8957 1
+ 5 148
+ 17 146
= 8960 25
refl 8959
law 8962
subst 8961 148 6507 7255 8963
+ 1 146
= 8957 8965
refl 8956
law 8967
subst 8966 1092 5 7315 8968
subst 8958 8959 8827 8964 8969
spec 7418 5 7419
subst 8955 8956 8827 8970 8971
= 8504 7833
refl 1180
law 8974
subst 8973 253 2081 6891 8975
subst 8952 8953 8827 8972 8976
refl 8949
law 8978
subst 8951 1180 8827 8977 8979
* 1 8504
= 8656 8981
refl 8650
law 8983
subst 8982 168 2079 2127 8984
subst 8658 8949 8828 8980 8985
subst 8658 8828 8669 8948 8986
subst 8658 8669 8660 8826 8987
subst 8658 8660 3954 8666 8988
subst 8657 8650 3954 8989 8984
* 4409 1
= 8991 8530
= 1 8653
= 8653 1
* 645 253
* 8995 3954
* 652 230
* 8997 4409
* 1 4409
= 8998 8999
* 652 1
= 9001 8587
spec 66 645 1236
spec 9002 253 9003
refl 8996
law 9005
subst 9000 8995 3954 9004 9006
= 1 8998
* 8997 1
* 652 241
= 9009 9010
* 797 5
* 9012 1
* 797 59
= 9013 9014
all 9015
spec 86 645 1236
spec 9016 253 9017
spec 9011 3954 9018
subst 9008 8996 8651 9019 9006
subst 8994 8996 8471 9007 9020
refl 8651
law 9022
subst 8993 8651 8471 9021 9023
refl 8472
law 9025
subst 8992 8471 8651 9024 9026
subst 8655 3954 8650 8990 9027
* 8504 1
* 4300 9029
* 8656 9001
= 9030 9031
* 5521 59
* 797 1
* 238 9034
= 9033 9035
all 9036
* 5033 59
* 3550 70
= 9038 9039
all 9040
all 9041
spec 500 168 1236
spec 9042 645 9043
spec 9037 1180 9044
spec 9032 8513 9045
subst 8649 8652 8472 9028 9046
refl 8534
law 9048
subst 8648 8534 8472 9047 9049
refl 8528
law 9051
subst 8647 8472 8534 9050 9052
subst 8533 8536 8519 8645 9053
+ 8525 1
= 8526 9055
refl 8524
law 9057
subst 9056 8470 8473 1236 9058
subst 8527 8528 8519 9054 9059
+ 8506 1
* 4410 9061
+ 8525 8623
= 9062 9063
* 8494 8
+ 8495 8629
= 9065 9066
all 9067
spec 74 3955 1236
spec 9068 8514 9069
spec 9064 1 9070
subst 8522 8524 8519 9060 9071
mp 8520 8521 9072
intro 9073
mp 8512 8516 9074
intro 9075
mp 8503 1236 9076
intro 9077
gen 9078
mp 8476 8492 9079
intro 9080
dne 9081
mp 8469 1236 9082
intro 9083
gen 9084
mp 8406 8460 9085
intro 9086
dne 9087
mp 8403 1236 9088
intro 9089
gen 9090
mp 225 1236 9091
intro 9092
dne 9093
intro 9094
intro 9095
intro 9096
intro 9097
gen 9098
gen 9099
gen 9100
gen 9101
mp 542 8393 9102
intro 9103
* 259 69
= 9105 1
* 112 83
* 112 69
* 127 9108
= 9109 1
* 112 6829
* 146 148
= 1 9112
spec 8728 70 8729
refl 496
law 9115
subst 9113 496 9111 9114 9116
= 9109 909
= 9108 1
* 17 148
= 1 9120
= 9120 1
= 9120 70
refl 6829
law 9124
subst 9123 70 7833 7957 9125
subst 9122 8336 8199 8357 9126
subst 9121 6829 8199 9127 9125
* 17 64
= 8698 1
* 1 69
= 8707 59
refl 9131
law 9133
subst 9132 69 6531 8104 9134
* 7833 5
spec 7949 5 7950
* 70 5
= 8719 7833
refl 9138
law 9140
subst 9139 70 7833 7957 9141
= 1 8719
spec 7932 5 7962
subst 9143 9138 9129 9144 9141
subst 9130 9138 9136 9142 9145
subst 9130 9136 9131 9137 9146
subst 9130 9131 8199 9135 9147
= 9108 299
refl 83
law 9150
subst 9149 59 64 7925 9151
subst 9119 9129 8199 9148 9152
subst 9119 8199 6829 9128 9153
refl 9107
law 9155
subst 9118 83 6829 9154 9156
subst 9110 9111 496 9117 9157
spec 7229 59 7232
subst 9106 9107 496 9158 9159
gen 9160
gen 9161
gen 9162
gen 9163
mp 501 9104 9164
intro 9165
spec 221 1 1236
mp 220 9167 1236
* 17 7830
s 9169
= 871 9170
imp 9171 89
all 9172
imp 9173 89
s 59
* 6 9175
= 9176 487
spec 9172 9175 1236
s 64
* 193 9179
* 1 1
* 1 9181
s 9182
= 9180 9183
subst 2135 5 193 1236 2137
* 6 5
s 9186
* 1116 9187
= 9188 1
+ 9181 9182
+ 9181 9190
+ 9181 9191
+ 1 9192
+ 1 9193
+ 1 9194
+ 51 9195
+ 51 9196
* 193 193
* 193 9198
s 9199
* 6 6
* 6 9201
s 9202
= 1 9203
= 9203 1
+ 9196 51
+ 485 486
+ 485 9207
+ 485 9208
+ 5 9209
+ 5 9210
+ 5 9211
+ 51 9212
+ 9213 51
= 9214 1
+ 9195 51
+ 51 9216
+ 9212 51
+ 51 9218
= 9219 216
= 9218 1
+ 51 9194
+ 1 9222
spec 1711 9194 1713
+ 9194 51
+ 1 9225
+ 9211 51
+ 5 9227
= 9228 8
= 9227 1
+ 51 9193
+ 1 9231
spec 1711 9193 1713
+ 9193 51
+ 1 9234
+ 9210 51
+ 5 9236
= 9237 8
= 9236 1
+ 51 9192
+ 1 9240
spec 1711 9192 1713
+ 9192 51
+ 1 9243
+ 9209 51
+ 5 9245
= 9246 8
= 9245 1
+ 51 9191
+ 9181 9249
+ 485 216
+ 485 1
+ 51 9252
= 9251 9253
+ 7830 8
+ 7830 1
+ 5 9256
= 9255 9257
all 9258
spec 34 9181 1236
spec 9259 51 9260
spec 9254 9191 9261
+ 9191 51
+ 9181 9263
+ 9208 51
+ 485 9265
= 9266 9252
= 9265 1
+ 51 9190
+ 9181 9269
spec 9254 9190 9261
+ 9190 51
+ 9181 9272
+ 9207 51
+ 485 9274
= 9275 9252
= 9274 1
+ 51 9182
+ 9181 9278
spec 9254 9182 9261
+ 9182 51
+ 9181 9281
+ 486 51
+ 485 9283
= 9284 9252
+ 486 1
+ 1 486
= 9286 9287
spec 15 9182 1236
spec 9288 51 9289
refl 9282
law 9291
subst 9285 9281 9278 9290 9292
+ 9207 1
+ 485 9286
= 9294 9295
+ 7830 5
+ 9297 1
= 9298 9255
all 9299
spec 23 9181 1236
spec 9300 9182 9301
spec 9296 51 9302
subst 9277 9282 9279 9293 9303
subst 9277 9279 9269 9280 9304
refl 9273
law 9306
subst 9276 9272 9269 9305 9307
+ 9208 1
+ 485 9294
= 9309 9310
spec 9300 9190 9301
spec 9311 51 9312
subst 9268 9273 9270 9308 9313
subst 9268 9270 9249 9271 9314
refl 9264
law 9316
subst 9267 9263 9249 9315 9317
+ 9209 1
+ 485 9309
= 9319 9320
spec 9300 9191 9301
spec 9321 51 9322
subst 9248 9264 9250 9318 9323
subst 9248 9250 9240 9262 9324
refl 9244
law 9326
subst 9247 9243 9240 9325 9327
+ 9210 1
+ 5 9319
= 9329 9330
spec 22 9192 1727
spec 9331 51 9332
subst 9239 9244 9241 9328 9333
subst 9239 9241 9231 9242 9334
refl 9235
law 9336
subst 9238 9234 9231 9335 9337
+ 9211 1
+ 5 9329
= 9339 9340
spec 22 9193 1727
spec 9341 51 9342
subst 9230 9235 9232 9338 9343
subst 9230 9232 9222 9233 9344
refl 9226
law 9346
subst 9229 9225 9222 9345 9347
+ 9212 1
+ 5 9339
= 9349 9350
spec 22 9194 1727
spec 9351 51 9352
subst 9221 9226 9223 9348 9353
subst 9221 9223 9196 9224 9354
refl 9217
law 9356
subst 9220 9216 9196 9355 9357
+ 9213 1
+ 51 9349
= 9359 9360
spec 7880 9195 7881
spec 9361 51 9362
subst 9215 9217 9197 9358 9363
s 9196
= 1 9214
+ 9196 0
s 9367
+ 9213 0
s 9369
= 9370 193
add0 9196
law 9372
refl 9368
law 9374
subst 9371 9367 9196 9373 9375
addS 9196 0
law 9377
subst 9215 9368 9365 9376 9378
refl 9206
law 9380
subst 9366 9206 9365 9379 9381
= 9203 193
= 9202 1
+ 1 9181
+ 1 9385
+ 51 9386
* 216 9387
+ 5 485
+ 5 9389
+ 51 9390
* 1648 9391
= 9392 1
+ 1 9191
+ 9387 9394
+ 5 9208
+ 9391 9396
= 9397 1
+ 9386 9394
+ 51 9399
+ 9390 9396
+ 51 9401
= 9402 216
= 9401 1
+ 9385 9394
+ 1 9405
+ 9389 9396
+ 5 9407
= 9408 8
= 9407 1
+ 9181 9394
+ 1 9411
+ 485 9396
+ 5 9413
= 9414 8
+ 485 8
+ 5 9252
= 9416 9417
spec 9259 1 9260
spec 9418 9191 9419
refl 9412
law 9421
subst 9415 9411 9193 9420 9422
+ 9389 1
= 9424 9417
spec 22 9181 1727
spec 9425 9394 9426
subst 9410 9412 9194 9423 9427
refl 9406
law 9429
subst 9409 9405 9194 9428 9430
+ 9390 1
+ 5 9424
= 9432 9433
spec 22 9385 1727
spec 9434 9394 9435
subst 9404 9406 9195 9431 9436
refl 9400
law 9438
subst 9403 9399 9195 9437 9439
+ 9391 1
+ 51 9432
= 9441 9442
spec 7880 9386 7881
spec 9443 9394 9444
subst 9398 9400 9196 9440 9445
* 51 9387
* 1 9387
+ 9447 9448
* 51 9391
* 5 9391
+ 9450 9451
= 9452 1
+ 9387 9448
+ 9391 9451
= 9455 9441
= 9451 1
* 1 9386
+ 52 9458
* 5 9390
+ 3336 9460
= 9461 1
+ 1 9458
+ 5 9460
= 9464 8
= 9460 1
* 1 9385
+ 9181 9467
* 5 9389
+ 485 9469
= 9470 9252
* 5 8
+ 485 59
= 9472 9473
spec 73 1 5945
spec 9474 9181 9475
refl 9468
law 9477
subst 9471 9467 9190 9476 9478
spec 9474 9385 9475
subst 9466 9468 9191 9479 9480
refl 9463
law 9482
subst 9465 9458 9191 9481 9483
+ 1 9460
= 9461 9485
refl 9459
law 9487
subst 9486 52 1 5953 9488
subst 9462 9463 9394 9484 9489
spec 5960 9386 5961
subst 9457 9459 9394 9490 9491
refl 9454
law 9493
subst 9456 9448 9394 9492 9494
+ 1 9451
= 9452 9496
= 9450 1
* 51 9386
+ 3335 9499
* 51 9390
+ 3335 9501
= 9502 1
+ 51 9499
+ 51 9501
= 9505 216
= 9501 1
* 51 9385
+ 55 9508
* 51 9389
+ 1092 9510
= 9511 1
+ 1 9508
+ 5 9510
= 9514 8
= 9510 1
* 51 9181
+ 55 9517
* 51 485
+ 1092 9519
= 9520 1
+ 1 9517
+ 5 9519
= 9523 8
spec 56 9181 1236
refl 9522
law 9526
subst 9524 9517 9181 9525 9527
+ 1 9519
= 9520 9529
refl 9518
law 9531
subst 9530 55 1 6439 9532
subst 9521 9522 9385 9528 9533
spec 7326 1 7327
spec 7325 9181 9535
subst 9516 9518 9385 9534 9536
refl 9513
law 9538
subst 9515 9508 9385 9537 9539
+ 1 9510
= 9511 9541
refl 9509
law 9543
subst 9542 55 1 6439 9544
subst 9512 9513 9386 9540 9545
spec 7325 9385 9535
subst 9507 9509 9386 9546 9547
refl 9504
law 9549
subst 9506 9499 9386 9548 9550
+ 1 9501
= 9502 9552
refl 9500
law 9554
subst 9553 3335 51 3350 9555
subst 9503 9504 9387 9551 9556
spec 8025 9386 8026
subst 9498 9500 9387 9557 9558
refl 9449
law 9560
subst 9497 9447 9387 9559 9561
subst 9453 9454 9395 9495 9562
spec 3361 1 3362
spec 3360 9387 9564
subst 9393 9449 9395 9563 9565
subst 9393 9395 9196 9446 9566
* 216 9198
* 1648 9201
= 9569 3358
= 9201 1
* 216 216
* 1648 1648
= 9573 1
+ 216 9385
spec 7879 9385 8447
* 1 216
+ 8023 9577
* 51 1648
* 5 1648
+ 9579 9580
= 9581 1
+ 216 9577
+ 1648 9580
= 9584 7878
= 9580 1
+ 52 9181
+ 3336 485
+ 1 485
= 9588 9589
refl 9587
law 9591
subst 9590 52 1 5953 9592
spec 5960 1 5961
subst 9586 9587 9385 9593 9594
refl 9583
law 9596
subst 9585 9577 9385 9595 9597
+ 1 9580
= 9581 9599
= 9579 1
+ 3335 1092
= 9602 1
+ 51 55
+ 51 1092
= 9605 216
refl 9604
law 9607
subst 9606 55 1 6439 9608
+ 1 1092
= 9602 9610
refl 8024
law 9612
subst 9611 3335 51 3350 9613
subst 9603 9604 216 9609 9614
spec 8025 1 8026
subst 9601 8024 216 9615 9616
refl 9578
law 9618
subst 9600 8023 216 9617 9619
subst 9582 9583 9575 9598 9620
spec 3360 216 9564
subst 9574 9578 9575 9621 9622
subst 9574 9575 9387 9576 9623
* 216 193
* 1648 6
= 9626 3358
refl 9625
law 9628
subst 9627 193 216 1697 9629
* 1 6
= 9201 9631
refl 9198
law 9633
subst 9632 193 216 1697 9634
subst 9571 9625 9572 9630 9635
subst 9571 9572 9387 9624 9636
refl 9568
law 9638
subst 9570 9198 9387 9637 9639
* 1 9201
= 9202 9641
refl 9199
law 9643
subst 9642 193 216 1697 9644
subst 9384 9568 9388 9640 9645
subst 9384 9388 9196 9567 9646
refl 9200
law 9648
subst 9383 9199 9196 9647 9649
subst 9205 9365 9206 9382 9650
subst 9205 9206 9197 9364 9651
subst 9204 9200 9197 9652 9649
+ 51 216
+ 51 9385
* 9654 9655
+ 51 1648
+ 51 9389
* 9657 9658
= 9659 1
+ 1 9394
+ 51 9661
+ 9655 9662
+ 5 9396
+ 51 9664
+ 9658 9665
= 9666 1
+ 9385 9662
+ 51 9668
+ 9389 9665
+ 51 9670
= 9671 216
= 9670 1
+ 9181 9662
+ 1 9674
+ 485 9665
+ 5 9676
= 9677 8
= 9676 1
+ 9181 9661
+ 51 9680
+ 485 9664
+ 51 9682
= 9683 216
= 9682 1
spec 9418 9394 9419
subst 9685 9412 9194 9423 9686
refl 9681
law 9688
subst 9684 9680 9194 9687 9689
spec 9254 9661 9261
subst 9679 9681 9222 9690 9691
refl 9675
law 9693
subst 9678 9674 9222 9692 9694
spec 9425 9662 9426
subst 9673 9675 9223 9695 9696
subst 9673 9223 9196 9224 9697
refl 9669
law 9699
subst 9672 9668 9196 9698 9700
+ 9658 1
+ 51 9424
= 9702 9703
spec 7880 9385 7881
spec 9704 9662 9705
subst 9667 9669 9197 9701 9706
* 51 9655
* 216 9655
+ 9708 9709
* 51 9658
* 1648 9658
+ 9711 9712
= 9713 1
+ 9655 9709
+ 9658 9712
= 9716 9702
= 9712 1
+ 1 9190
+ 9655 9719
+ 5 9207
+ 9658 9721
= 9722 1
+ 9385 9719
+ 51 9724
+ 9389 9721
+ 51 9726
= 9727 216
= 9726 1
+ 9181 9719
+ 1 9730
+ 485 9721
+ 5 9732
= 9733 8
spec 9418 9190 9419
refl 9731
law 9736
subst 9734 9730 9394 9735 9737
spec 9425 9719 9426
subst 9729 9731 9661 9738 9739
refl 9725
law 9741
subst 9728 9724 9661 9740 9742
spec 9704 9719 9705
subst 9723 9725 9662 9743 9744
* 1 9655
+ 9708 9746
* 5 9658
+ 9711 9748
= 9749 1
+ 9655 9746
+ 9658 9748
= 9752 9702
= 9748 1
+ 52 9467
+ 3336 9469
= 9756 1
+ 1 9467
+ 5 9469
= 9759 8
refl 9758
law 9761
subst 9760 9467 9190 9476 9762
+ 1 9469
= 9756 9764
refl 9755
law 9766
subst 9765 52 1 5953 9767
subst 9757 9758 9719 9763 9768
spec 5960 9385 5961
subst 9754 9755 9719 9769 9770
refl 9751
law 9772
subst 9753 9746 9719 9771 9773
+ 1 9748
= 9749 9775
= 9711 1
+ 3335 9508
+ 3335 9510
= 9779 1
+ 51 9508
+ 51 9510
= 9782 216
refl 9781
law 9784
subst 9783 9508 9385 9537 9785
= 9779 9541
refl 9778
law 9788
subst 9787 3335 51 3350 9789
subst 9780 9781 9655 9786 9790
spec 8025 9385 8026
subst 9777 9778 9655 9791 9792
refl 9747
law 9794
subst 9776 9708 9655 9793 9795
subst 9750 9751 9720 9774 9796
spec 3360 9655 9564
subst 9718 9747 9720 9797 9798
subst 9718 9720 9662 9745 9799
refl 9715
law 9801
subst 9717 9709 9662 9800 9802
+ 1 9712
= 9713 9804
refl 9710
law 9806
subst 9805 9708 9655 9793 9807
subst 9714 9715 9663 9803 9808
* 9657 1
+ 55 3358
= 9810 9811
spec 3361 216 3362
spec 9812 9655 9813
subst 9660 9710 9663 9809 9814
subst 9660 9663 9197 9707 9815
* 193 1
s 9817
* 9654 9818
* 9657 9187
= 9820 9810
= 9187 1
+ 9385 51
+ 9389 51
= 9824 1
+ 51 9181
+ 1 9826
spec 1711 9181 1713
+ 9181 51
+ 1 9829
+ 485 51
+ 5 9831
= 9832 8
= 9252 9589
spec 15 9181 1236
spec 9834 51 9835
refl 9830
law 9837
subst 9833 9829 9826 9836 9838
spec 9425 51 9426
subst 9825 9830 9827 9839 9840
subst 9825 9827 9655 9828 9841
s 9385
= 1 9824
+ 9385 0
s 9845
+ 9389 0
s 9847
= 9848 193
add0 9385
law 9850
refl 9846
law 9852
subst 9849 9845 9385 9851 9853
addS 9385 0
law 9855
subst 9825 9846 9843 9854 9856
refl 9823
law 9858
subst 9844 9823 9843 9857 9859
= 9187 193
= 9186 1
* 216 1
* 1648 5
= 9864 1
+ 55 9181
+ 1092 485
= 9867 9589
refl 9866
law 9869
subst 9868 55 1 6439 9870
spec 3360 1 9564
subst 9865 9866 9385 9871 9872
= 9186 64
refl 9817
law 9875
subst 9874 193 216 1697 9876
subst 9862 9863 9385 9873 9877
refl 9818
law 9879
subst 9861 9817 9385 9878 9880
subst 9822 9843 9823 9860 9881
subst 9822 9823 9655 9842 9882
refl 9819
law 9884
subst 9821 9818 9655 9883 9885
* 1 9187
= 9188 9887
s 193
= 1116 1
+ 216 51
+ 1648 51
= 9892 1
+ 51 1675
+ 51 1678
= 9895 216
refl 9894
law 9897
subst 9896 1675 216 1677 9898
spec 7879 51 8447
subst 9893 9894 9654 9899 9900
s 216
= 1 9892
+ 216 0
s 9904
s 3327
= 9906 193
add0 216
law 9908
refl 9905
law 9910
subst 9907 9904 216 9909 9911
addS 216 0
law 9913
subst 9893 9905 9902 9912 9914
refl 9891
law 9916
subst 9903 9891 9902 9915 9917
= 1116 193
refl 9889
law 9920
subst 9919 193 216 1697 9921
subst 9890 9902 9891 9918 9922
subst 9890 9891 9654 9901 9923
* 9889 9818
refl 9925
law 9926
subst 9888 9889 9654 9924 9927
subst 9189 9819 9656 9886 9928
subst 9189 9656 9197 9816 9929
subst 9189 9197 9200 9653 9930
subst 9184 193 5 9185 9931
mp 9177 9178 9932
intro 9933
mp 9174 1236 9934
intro 9935
gen 9936
mp 196 9168 9937
intro 9938
dne 9939
intro 9940
gen 9941
mp 493 9166 9942
intro 9943
imp 464 89
all 9945
= 4841 17
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 724 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
* 193 5
spec 448 9957 1236
spec 9956 17 9958
imp 732 89
all 9960
imp 9961 89
spec 9960 1 1236
imp 4848 732
* 522 1
+ 9965 5
= 9966 645
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 3746 9971
imp 9972 89
imp 9973 4145
all 9974
= 457 652
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 455 9980
imp 9981 89
= 652 466
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 455 9987
imp 9988 89
imp 9982 9989
all 9990
all 9991
spec 477 112 1236
spec 9992 17 9993
spec 9975 5 9994
spec 9964 1 9995
mp 464 9996 1236
mp 473 9963 9997
intro 9998
mp 9962 1236 9999
intro 10000
gen 10001
mp 9946 9959 10002
intro 10003
dne 10004
gen 10005
gen 10006
gen 10007
mp 484 9944 10008
intro 10009
mp 463 1236 4987
intro 10011
dne 10012
mp 455 1236 10013
mp 461 1236 1236
intro 10015
intro 10016
mp 463 1236 10017
intro 10018
dne 10019
spec 601 1 1236
= 232 1
= 1 5000
subst 10023 457 127 1236 5008
subst 10022 457 466 5009 10024
mp 467 10021 10025
intro 10026
mp 603 1236 10027
intro 10028
gen 10029
mp 460 10020 10030
intro 10031
dne 10032
mp 470 10014 10033
intro 10034
intro 10035
gen 10036
gen 10037
gen 10038
gen 10039
mp 478 10010 10040
intro 10041
imp 837 89
all 10043
imp 10044 89
imp 447 10045
all 10046
= 872 0
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
imp 870 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
ind 447
+ 58 0
= 10059 0
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
imp 378 10064
imp 10065 89
spec 10055 0 1236
mp 378 1236 8408
* 193 0
+ 10069 0
= 10070 0
spec 10061 0 1236
* 6 0
+ 10073 0
= 10074 1
mul0 193
law 10076
add0 10069
law 10078
subst 10075 10069 0 10077 10079
mp 10071 10072 10080
intro 10081
mp 10063 10068 10082
intro 10083
mp 10066 10067 10084
intro 10085
mp 10057 10058 10086
imp 2741 89
all 10088
imp 10089 89
mp 441 1236 1236
intro 10091
intro 10092
mp 443 1236 10093
intro 10094
dne 10095
imp 2166 89
all 10097
imp 10098 89
= 6 253
imp 10100 89
= 3391 230
imp 10102 89
all 10103
imp 10104 89
+ 241 168
= 10106 253
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10105 10111
imp 10112 89
spec 10097 6 1236
imp 3307 89
= 897 5
imp 10116 89
all 10117
imp 10118 89
imp 10115 10119
imp 2516 10120
spec 210 6 1236
spec 10121 253 10122
mp 952 10123 1236
mp 10101 10124 1236
mp 10105 1236 10125
+ 436 6
= 10127 168
spec 10108 1 1236
+ 238 168
= 10130 1
s 437
s 5030
= 10133 193
refl 10132
law 10135
subst 10134 437 17 1236 10136
addS 436 5
law 10138
subst 10131 10132 168 10137 10139
mp 10128 10129 10140
intro 10141
mp 10110 10126 10142
intro 10143
mp 10113 10114 10144
intro 10145
mp 10099 1236 10146
intro 10147
+ 241 0
= 10149 253
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 958 10154
imp 10155 89
spec 10097 0 1236
spec 378 112 1236
mp 958 1236 10158
* 253 193
+ 10160 0
= 10161 168
spec 10151 193 1236
* 230 6
+ 10164 0
= 10165 1
+ 436 253
+ 238 230
= 10168 1
+ 64 1
+ 64 168
= 10170 10171
subst 941 6 253 1236 3295
refl 253
law 10174
subst 1079 253 6 10173 10175
+ 58 6
refl 10177
law 10178
subst 10172 6 253 10176 10179
subst 10169 10127 168 10140 10180
mulS 253 1
law 10182
add0 10160
law 10184
subst 10166 10160 10167 10183 10185
subst 10166 10167 168 10181 10186
mp 10162 10163 10187
intro 10188
mp 10153 10159 10189
intro 10190
mp 10156 10157 10191
intro 10192
mp 10099 1236 10193
intro 10194
mp 10101 10148 10195
intro 10196
dne 10197
mp 10099 1236 10198
intro 10199
gen 10200
mp 440 10096 10201
intro 10202
dne 10203
intro 10204
mp 443 1236 5190
intro 10206
dne 10207
mp 435 10205 10208
mp 10090 1236 10209
intro 10210
gen 10211
mp 446 1236 10212
intro 10213
dne 10214
intro 10215
gen 10216
mp 10047 10087 10217
gen 10218
mp 449 10042 10219
intro 10220
= 8 253
imp 10222 89
all 10223
imp 10224 89
imp 10225 417
imp 220 10226
all 10227
imp 10228 421
imp 10229 89
imp 10230 89
imp 220 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 429 10236
all 10237
= 8 0
imp 10239 89
all 10240
imp 10241 89
imp 10242 417
imp 220 10243
all 10244
imp 10245 200
imp 10246 89
imp 10247 89
imp 220 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
ind 429
= 59 168
imp 10255 89
all 10256
imp 10257 89
imp 10242 10258
imp 220 10259
all 10260
imp 102 89
imp 10261 10262
imp 10263 89
imp 10264 89
imp 378 10265
imp 10266 89
spec 10251 193 1236
= 216 0
imp 10269 89
all 10270
imp 10271 89
spec 181 0 1236
imp 108 220
imp 341 10274
all 10275
spec 125 51 1236
spec 10276 1 10277
spec 10275 0 10278
mp 220 10279 1236
mp 10242 10280 1236
mp 10272 10273 10281
intro 10282
dne 10283
intro 10284
intro 10285
gen 10286
mp 10261 1236 10287
mp 102 10288 1800
intro 10289
mp 10264 10068 10290
intro 10291
mp 10267 10268 10292
intro 10293
mp 10253 10254 10294
= 8 230
imp 10296 89
all 10297
imp 10298 89
imp 10299 417
imp 220 10300
all 10301
imp 743 89
imp 10302 10303
imp 10304 89
imp 10305 89
imp 220 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
* 5 168
= 216 10312
imp 10313 89
all 10314
imp 10315 89
* 17 253
= 59 10317
imp 10318 89
all 10319
imp 10320 89
imp 10225 10321
imp 220 10322
all 10323
= 113 10312
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10324 10329
imp 10330 89
imp 10331 89
imp 10316 10332
imp 10333 89
spec 10309 9631 1236
spec 386 1 1236
spec 385 6 10336
mp 220 10337 1236
spec 378 5 1236
mp 866 10338 10339
mp 10316 1236 10340
imp 941 89
= 70 112
imp 10343 89
all 10344
imp 10345 89
= 70 148
imp 10347 89
all 10348
imp 10349 89
imp 10346 10350
spec 398 1 1236
spec 397 5 10352
spec 10351 168 10353
imp 509 557
imp 220 10355
spec 10356 1 1236
mp 220 10357 1236
spec 400 17 7708
spec 209 168 7706
mp 10225 10360 1236
mp 10342 10361 1236
mp 435 10359 10362
mp 413 10358 10363
mp 417 10354 10364
mp 10321 1236 10365
intro 10366
= 64 10312
spec 10319 5 1236
= 7833 10317
subst 843 1 168 1236 5155
* 1 253
= 436 10372
spec 66 168 1236
spec 10373 5 10374
subst 10370 168 1 10371 10375
mp 10368 10369 10376
intro 10377
mp 10321 1236 10378
intro 10379
mp 10342 10367 10380
intro 10381
dne 10382
intro 10383
intro 10384
gen 10385
mp 10324 1236 10386
= 8 10312
imp 10388 89
all 10389
imp 10390 89
spec 2568 1 2569
spec 5364 9631 10392
mp 121 10393 1236
spec 408 1 1236
spec 407 6 10395
mp 866 10396 10339
mp 10391 10394 10397
mp 10328 10387 10398
intro 10399
mp 10331 10341 10400
intro 10401
mp 10334 10335 10402
intro 10403
intro 10404
mp 121 1236 1236
intro 10406
intro 10407
mp 422 1236 10408
intro 10409
dne 10410
mp 121 10405 10411
intro 10412
mp 420 1236 1236
intro 10414
intro 10415
mp 422 1236 10416
intro 10417
dne 10418
mp 420 10413 10419
intro 10420
mp 423 1236 1236
intro 10422
intro 10423
mp 425 1236 10424
intro 10425
dne 10426
mp 423 10421 10427
intro 10428
mp 425 1236 4082
intro 10430
dne 10431
mp 220 10429 10432
intro 10433
mp 426 10434 1236
mp 10311 1236 10435
intro 10436
gen 10437
mp 428 1236 10438
intro 10439
dne 10440
intro 10441
gen 10442
mp 10238 10295 10443
gen 10444
mp 431 10221 10445
intro 10446
+ 3338 1
= 10448 69
imp 10449 89
all 10450
imp 10451 89
= 25 3338
imp 10453 89
all 10454
imp 10455 89
= 113 6714
imp 10457 89
all 10458
imp 10459 89
+ 6714 1
= 10461 5
imp 10462 89
all 10463
imp 10464 89
imp 10465 121
imp 10460 10466
spec 5365 3336 5366
spec 10467 59 10468
= 5 3336
imp 276 121
spec 110 5 1236
spec 10471 3336 10472
= 1 3338
refl 3336
law 10475
subst 10474 3336 5 3344 10476
mp 10470 10473 10477
mp 10456 10469 10478
= 10461 148
imp 10480 89
all 10481
imp 10482 89
imp 220 10483
imp 1277 10484
= 147 269
imp 10486 89
all 10487
imp 10488 89
imp 108 10489
imp 2621 10490
all 10491
= 1639 112
imp 10493 89
all 10494
imp 10495 89
* 232 17
+ 10497 1
= 10498 148
imp 10499 89
all 10500
imp 10501 89
imp 108 10502
imp 10496 10503
all 10504
all 10505
spec 157 5 1236
spec 10506 5 10507
spec 10492 51 10508
spec 10485 1 10509
mp 4113 10510 4115
mp 220 10511 1236
mp 10452 10479 10512
intro 10513
gen 10514
gen 10515
mp 409 10447 10516
intro 10517
+ 2103 1
= 10519 1678
imp 10520 89
all 10521
imp 10522 89
= 2045 18
imp 10524 89
all 10525
imp 10526 89
imp 10527 5362
all 10528
spec 166 5 1236
spec 10529 1 10530
spec 164 51 10531
= 169 1678
imp 10533 89
all 10534
imp 10535 89
= 10519 168
imp 10537 89
all 10538
imp 10539 89
+ 2108 1
= 10541 253
imp 10542 89
all 10543
imp 10544 89
= 10541 5
imp 10546 89
all 10547
imp 10548 89
imp 2516 10549
imp 10545 10550
+ 6058 1
= 10552 17
imp 10553 89
all 10554
imp 10555 89
= 10552 5
imp 10557 89
all 10558
imp 10559 89
imp 108 10560
imp 10556 10561
all 10562
spec 125 1678 1236
spec 10563 6 10564
spec 10551 1675 10565
= 1678 6
imp 3312 10549
spec 110 1678 1236
spec 10568 6 10569
subst 3312 1648 6 3326 3310
mp 10567 10570 10571
mp 10540 10566 10572
= 7 1678
imp 10574 89
all 10575
imp 10576 89
= 254 168
imp 10578 89
all 10579
imp 10580 89
imp 186 2516
imp 10581 10582
spec 2525 193 2526
spec 10583 1675 10584
mp 173 10585 1236
= 193 1675
imp 1674 186
spec 110 193 1236
spec 10588 1675 10589
subst 1679 1675 216 1677 1695
subst 1674 216 1675 10591 1697
mp 10587 10590 10592
mp 10577 10586 10593
mp 10536 10573 10594
mp 10523 10532 10595
intro 10596
gen 10597
gen 10598
mp 402 10518 10599
intro 10600
= 909 494
imp 10602 89
all 10603
imp 10604 89
* 112 64
= 10606 69
spec 10603 64 1236
* 127 6531
= 10609 1
* 299 5
* 269 17
= 10612 7833
refl 10611
law 10614
subst 10613 299 17 1236 10615
= 1 10612
spec 7230 1 7231
spec 6759 5 10618
subst 10617 10611 10606 10619 10615
subst 10610 10611 69 10616 10620
mp 10607 10608 10621
intro 10622
mp 10605 1236 10623
intro 10624
gen 10625
mp 390 1236 10626
intro 10627
dne 10628
intro 10629
gen 10630
gen 10631
gen 10632
mp 399 10601 10633
intro 10634
+ 3335 1
= 10636 69
imp 10637 89
all 10638
imp 10639 89
= 216 3335
imp 10641 89
all 10642
imp 10643 89
= 10636 5
imp 10645 89
all 10646
imp 10647 89
imp 10648 220
imp 10644 10649
spec 10276 3335 10277
spec 10650 59 10651
= 51 3335
= 51 1
imp 10654 220
spec 110 51 1236
spec 10655 3335 10656
= 1 3335
refl 3335
law 10659
subst 10658 3335 51 3350 10660
mp 10653 10657 10661
mp 10644 10652 10662
= 10636 148
imp 10664 89
all 10665
imp 10666 89
imp 220 10667
imp 294 10668
= 5420 269
imp 10670 89
all 10671
imp 10672 89
imp 108 10673
imp 505 10674
all 10675
spec 5435 5 5436
spec 10676 51 10677
spec 10669 1 10678
mp 341 10679 1236
mp 220 10680 1236
mp 10640 10663 10681
intro 10682
intro 10683
gen 10684
gen 10685
mp 387 10635 10686
intro 10687
spec 3159 1 3160
mp 97 10689 1965
gen 10690
mp 379 10688 10691
intro 10692
+ 253 5
+ 10694 1
= 10695 18
imp 10696 89
all 10697
imp 10698 89
+ 230 5
+ 10700 1
= 10701 135
imp 10702 89
all 10703
imp 10704 89
imp 10705 1036
+ 8575 1
= 10707 18
imp 10708 89
all 10709
imp 10710 89
imp 10711 2255
all 10712
spec 166 168 1236
spec 10713 5 10714
spec 10706 1 10715
= 10695 361
imp 10717 89
all 10718
imp 10719 89
+ 230 17
+ 10721 1
s 133
= 10722 10723
imp 10724 89
all 10725
imp 10726 89
+ 10723 1
= 10728 5
imp 10729 89
all 10730
imp 10731 89
= 10722 5
imp 10733 89
all 10734
imp 10735 89
imp 10732 10736
imp 10727 10737
+ 233 112
+ 10739 1
= 10740 17
imp 10741 89
all 10742
imp 10743 89
= 10740 5
imp 10745 89
all 10746
imp 10747 89
imp 108 10748
imp 10744 10749
all 10750
s 25
spec 125 169 1236
spec 10751 10752 10753
spec 10738 8 10754
= 169 10752
= 10694 1
imp 10757 10736
spec 110 169 1236
spec 10758 10752 10759
s 113
= 254 10761
spec 11 17 1236
spec 10762 1 10763
mp 10756 10760 10764
mp 10720 10755 10765
mp 366 10766 1236
mp 10699 10716 10767
intro 10768
gen 10769
gen 10770
gen 10771
mp 374 10693 10772
intro 10773
spec 228 1 1236
spec 227 5 10775
mp 1006 10776 1236
mp 186 1236 10777
intro 10778
dne 10779
intro 10780
gen 10781
gen 10782
mp 360 10774 10783
intro 10784
= 0 0
imp 336 10786
+ 70 0
= 10788 0
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 341 10793
imp 10794 89
imp 341 10795
imp 10796 89
imp 10787 10797
imp 10798 89
imp 288 336
= 300 0
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 298 10805
imp 10806 89
imp 294 10807
imp 10808 89
imp 10800 10809
imp 10810 89
imp 2810 104
imp 10811 10812
imp 902 336
= 910 0
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 908 10819
imp 10820 89
imp 505 10821
imp 10822 89
imp 10814 10823
imp 10824 89
imp 902 191
= 928 0
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 927 10831
imp 10832 89
imp 505 10833
imp 10834 89
imp 10826 10835
imp 10836 89
imp 10837 104
imp 10825 10838
all 10839
all 10813
all 10841
spec 334 0 1236
spec 10842 5 10843
spec 10840 1 10844
spec 10813 0 10845
mp 353 10846 1236
refl 0
law 10848
intro 10849
mp 10787 1236 10850
mp 341 1236 1236
* 5 0
+ 10853 0
= 10854 0
spec 10790 0 1236
* 17 0
+ 10857 0
= 10858 1
+ 0 0
add0 0
law 10861
= 10858 1681
mul0 5
law 10864
refl 10854
law 10866
subst 10863 10853 0 10865 10867
subst 10859 10860 0 10862 10868
mp 10855 10856 10869
intro 10870
mp 10792 10852 10871
intro 10872
intro 10873
mp 10796 10851 10874
intro 10875
mp 10799 10847 10876
intro 10877
gen 10878
gen 10879
mp 356 10785 10880
intro 10881
imp 288 89
imp 987 302
imp 10884 89
= 910 232
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
imp 908 10890
imp 10891 89
imp 258 10887
imp 10893 89
imp 2311 89
imp 104 10895
+ 269 112
= 10897 232
imp 10898 89
imp 2183 10899
imp 10900 89
+ 10497 127
= 10902 645
imp 10903 89
imp 1078 10904
imp 10905 89
+ 6382 1
= 10907 645
imp 10908 89
imp 1115 10909
imp 10910 89
imp 4660 89
imp 37 10912
imp 10913 89
imp 10911 10914
imp 10906 10915
= 1042 652
imp 10917 89
all 10918
imp 10919 89
* 645 112
+ 10921 232
= 10922 652
imp 10923 89
imp 10920 10924
imp 10925 89
+ 6355 1
= 10927 652
imp 10928 89
imp 1305 10929
imp 10930 89
imp 10022 89
imp 275 10932
imp 10933 89
imp 10931 10934
imp 10926 10935
all 10936
* 652 127
+ 10938 17
= 10939 797
imp 10940 89
imp 3953 10941
imp 10942 89
* 652 5
+ 10944 1
= 10945 797
imp 10946 89
imp 1375 10947
imp 10948 89
= 127 5
imp 10950 277
imp 10951 89
imp 10949 10952
imp 10943 10953
all 10954
all 10955
= 254 1366
imp 10957 89
all 10958
imp 10959 89
* 797 112
+ 10961 17
= 10962 1366
imp 10963 89
imp 10960 10964
imp 10965 89
+ 9012 1
= 10967 1366
imp 10968 89
imp 1435 10969
imp 10970 89
imp 10971 279
imp 10966 10972
all 10973
all 10974
all 10975
= 260 1426
imp 10977 89
imp 258 10978
imp 10979 89
= 270 1426
imp 10981 89
imp 268 10982
imp 10983 89
imp 10984 279
imp 10980 10985
all 10986
all 10987
all 10988
all 10989
spec 286 232 1236
spec 10990 127 10991
spec 10976 5 10992
spec 10956 112 10993
spec 10937 1 10994
spec 10916 17 10995
mp 10901 10996 1236
mp 10894 10997 1236
mp 2311 1236 1236
intro 10999
intro 11000
mp 10896 10998 11001
intro 11002
dne 11003
intro 11004
mp 258 1236 1236
mp 10886 11006 1236
intro 11007
mp 10894 11005 11008
mp 2311 1236 11009
intro 11010
gen 11011
mp 10888 1236 11012
intro 11013
dne 11014
intro 11015
mp 10889 1236 1236
intro 11017
intro 11018
mp 10891 1236 11019
intro 11020
dne 11021
mp 10889 11016 11022
intro 11023
mp 908 1236 1236
intro 11025
intro 11026
mp 10891 1236 11027
intro 11028
dne 11029
mp 908 11024 11030
intro 11031
= 5 127
imp 902 11033
imp 505 10892
imp 11035 89
imp 11034 11036
mp 11035 1236 1236
intro 11038
intro 11039
mp 11037 1236 11040
intro 11041
dne 11042
= 0 112
imp 11044 89
= 2 127
imp 11046 89
all 11047
imp 11048 89
= 0 1
imp 11050 89
imp 11051 220
imp 97 11052
spec 210 0 1236
spec 11053 112 11054
spec 97 112 1236
mp 11049 11055 11056
subst 191 0 112 1236 10849
mp 902 1236 11058
intro 11059
mp 11045 11057 11060
mp 505 11043 11061
mp 10892 11032 11062
intro 11063
mp 987 1236 1236
mp 301 11065 1236
intro 11066
mp 10885 11064 11067
mp 37 1236 11068
intro 11069
gen 11070
mp 303 1236 11071
intro 11072
dne 11073
intro 11074
mp 304 1236 1236
intro 11076
intro 11077
mp 306 1236 11078
intro 11079
dne 11080
mp 304 11075 11081
intro 11082
mp 298 1236 1236
intro 11084
intro 11085
mp 306 1236 11086
intro 11087
dne 11088
mp 298 11083 11089
intro 11090
mp 308 1236 1236
intro 11092
intro 11093
mp 310 1236 11094
intro 11095
dne 11096
= 0 17
imp 11098 89
spec 11053 17 11054
mp 1573 11100 3162
subst 191 0 17 1236 10849
mp 288 1236 11102
intro 11103
mp 11099 11101 11104
mp 294 11097 11105
mp 307 11091 11106
mp 104 1236 11107
intro 11108
mp 313 1236 1236
intro 11110
intro 11111
mp 328 1236 11112
intro 11113
dne 11114
mp 288 11115 1236
subst 843 1 112 11116 5155
mp 290 1236 1236
intro 11118
intro 11119
mp 310 1236 11120
intro 11121
dne 11122
mp 288 11123 1236
subst 276 112 1 11117 11124
mp 104 1236 11125
intro 11126
mp 10883 11109 11127
intro 11128
dne 11129
intro 11130
intro 11131
gen 11132
gen 11133
gen 11134
gen 11135
mp 335 10882 11136
intro 11137
= 232 193
imp 11139 89
all 11140
spec 221 127 1236
imp 2522 220
imp 958 11143
spec 10276 168 10277
spec 11144 127 11145
mp 830 11146 3163
intro 11006
intro 11148
mp 263 1236 11149
intro 11150
dne 11151
mp 258 11147 11152
mp 2851 11142 11153
= 127 17
imp 275 89
imp 11155 11156
imp 11157 89
= 231 6
imp 11159 89
all 11160
imp 11161 89
* 193 127
+ 11163 112
= 11164 645
imp 11165 89
imp 11162 11166
imp 11167 89
* 193 17
+ 11169 5
= 11170 645
imp 11171 89
imp 173 11172
imp 11173 89
imp 1385 10022
imp 3605 11175
spec 214 127 1236
spec 11176 17 11177
+ 7478 17
= 11179 652
+ 58 127
= 11181 652
imp 11182 509
imp 11180 11183
imp 10581 11184
= 231 253
imp 11186 89
all 11187
imp 11188 89
+ 8659 112
= 11190 797
+ 871 232
= 11192 797
imp 11193 204
imp 11191 11194
imp 11189 11195
all 11196
= 1074 230
imp 11198 89
all 11199
imp 11200 89
+ 1180 127
= 11202 1366
= 695 1366
imp 11204 204
imp 11203 11205
imp 11201 11206
all 11207
all 11208
= 239 1483
= 242 1483
imp 11211 204
imp 11210 11212
imp 237 11213
all 11214
all 11215
all 11216
all 11217
spec 251 645 1236
spec 11218 1 11219
spec 5102 5 11220
spec 11209 112 11221
spec 11197 17 11222
spec 11185 127 11223
mp 173 11224 1236
mp 11171 11225 1236
mp 11165 11226 1236
mp 10496 11178 11227
= 1074 168
imp 11229 89
all 11230
imp 11231 89
+ 5246 127
= 11233 652
+ 58 17
= 11235 652
imp 11236 1385
imp 11234 11237
imp 11232 11238
= 1042 253
imp 11240 89
all 11241
imp 11242 89
+ 8659 232
= 11244 797
+ 871 112
= 11246 797
imp 11247 204
imp 11245 11248
imp 11243 11249
all 11250
= 1349 230
imp 11252 89
all 11253
imp 11254 89
+ 1180 645
= 11256 1366
imp 11257 11205
imp 11255 11258
all 11259
all 11260
spec 5102 112 11220
spec 11261 5 11262
spec 11251 127 11263
spec 11239 17 11264
mp 11162 11265 1236
mp 11165 11266 1236
mp 11171 11267 1236
mp 5356 11228 11268
mp 11155 1236 11269
+ 11163 5
= 11164 11271
= 2407 42
imp 11273 11155
spec 2414 5 2415
spec 11274 11163 11275
= 11233 1
= 652 1
= 11179 11235
subst 2419 127 17 11269 2421
refl 11170
law 11281
subst 11279 17 127 11280 11282
= 1 11179
subst 11284 11170 645 1236 11282
subst 11278 11170 11271 11283 11285
subst 11277 645 11271 11286 1236
mp 11272 11276 11287
mp 275 11270 11288
intro 11289
intro 11290
mp 11171 1236 1236
intro 11292
intro 11293
mp 11173 1236 11294
intro 11295
dne 11296
mp 11171 11291 11297
intro 11298
mp 173 1236 1236
intro 11300
intro 11301
mp 11173 1236 11302
intro 11303
dne 11304
mp 173 11299 11305
intro 11306
+ 7014 17
= 11308 652
imp 11309 89
imp 2516 11310
imp 11311 89
subst 11312 232 193 1236 1236
mp 11174 11307 11313
intro 11314
mp 11165 1236 1236
intro 11316
intro 11317
mp 11167 1236 11318
intro 11319
dne 11320
mp 11165 11315 11321
intro 11322
mp 11162 1236 1236
intro 11324
intro 11325
mp 11167 1236 11326
intro 11327
dne 11328
mp 11162 11323 11329
intro 11330
+ 5725 127
= 11332 652
imp 11333 89
imp 2394 11334
imp 11335 89
subst 11336 232 193 1236 1236
mp 11168 11331 11337
mp 11158 1236 11338
intro 11339
gen 11340
mp 11141 11154 11341
intro 11342
dne 11343
intro 11344
intro 11345
gen 11346
gen 11347
gen 11348
gen 11349
gen 11350
gen 11351
mp 287 11138 11352
intro 11353
s 5034
+ 11355 1
= 11356 5034
imp 11357 89
all 11358
imp 11359 89
spec 181 239 1236
+ 5046 1
= 11362 5034
imp 11363 89
all 11364
imp 11365 89
= 11356 5046
imp 11367 89
all 11368
imp 11369 89
* 1041 112
+ 11371 232
s 11372
+ 11373 1
* 1041 17
+ 11375 127
= 11374 11376
imp 11377 89
all 11378
imp 11379 89
+ 11376 1
= 11381 5
imp 11382 89
all 11383
imp 11384 89
= 11374 5
imp 11386 89
all 11387
imp 11388 89
imp 11385 11389
imp 11380 11390
* 1348 127
+ 11392 645
s 11393
+ 11394 1
= 11395 17
imp 11396 89
all 11397
imp 11398 89
= 11395 5
imp 11400 89
all 11401
imp 11402 89
imp 108 11403
imp 11399 11404
all 11405
s 239
spec 125 11407 1236
spec 11406 242 11408
spec 11391 239 11409
+ 5033 233
+ 11411 1
= 11412 5046
imp 11413 89
all 11414
imp 11415 89
= 11356 11411
imp 11417 89
all 11418
imp 11419 89
+ 11371 1041
= 11374 11421
imp 11422 89
all 11423
imp 11424 89
+ 11421 1
= 11426 5
imp 11427 89
all 11428
imp 11429 89
imp 11430 11389
imp 11425 11431
spec 11406 10168 11408
spec 11432 242 11433
+ 5033 230
+ 11435 1
= 11436 11411
imp 11437 89
all 11438
imp 11439 89
= 11356 11435
imp 11441 89
all 11442
imp 11443 89
+ 11371 233
= 11374 11445
imp 11446 89
all 11447
imp 11448 89
+ 11445 1
= 11450 5
imp 11451 89
all 11452
imp 11453 89
imp 11454 11389
imp 11449 11455
+ 238 253
spec 11406 11457 11408
spec 11456 10168 11458
= 11407 11457
= 11355 1
imp 11461 11389
spec 110 11407 1236
spec 11462 11457 11463
= 1 11435
addS 238 112
law 11466
refl 11457
law 11468
subst 11465 11457 11407 11467 11469
mp 11460 11464 11470
mp 11444 11459 11471
+ 5033 1
= 11473 5033
imp 11474 89
all 11475
imp 11476 89
+ 11371 1
= 11478 11371
imp 11479 89
all 11480
imp 11481 89
+ 11371 5
= 11450 11483
imp 11484 89
all 11485
imp 11486 89
imp 2394 11487
imp 11482 11488
+ 11392 1
= 11490 11392
imp 11491 89
all 11492
imp 11493 89
+ 11392 17
+ 11495 1
+ 11392 5
= 11496 11497
imp 11498 89
all 11499
imp 11500 89
imp 108 11501
imp 11494 11502
all 11503
* 1412 232
+ 11505 1
= 11506 112
imp 11507 89
all 11508
imp 11509 89
+ 11505 17
+ 11511 1
= 11512 135
imp 11513 89
all 11514
imp 11515 89
imp 108 11516
imp 11510 11517
all 11518
all 11519
spec 144 238 1236
spec 11520 238 11521
spec 11504 253 11522
spec 11489 230 11523
spec 92 238 1236
mp 11477 11524 11525
mp 237 11526 1236
mp 11440 11472 11527
mp 11420 11434 11528
+ 3550 1
= 11530 5046
imp 11531 89
all 11532
imp 11533 89
= 11412 3550
imp 11535 89
all 11536
imp 11537 89
= 11426 11375
imp 11539 89
all 11540
imp 11541 89
+ 11375 1
= 11543 5
imp 11544 89
all 11545
imp 11546 89
imp 11547 11430
imp 11542 11548
+ 11392 1348
+ 11550 1
= 11551 17
imp 11552 89
all 11553
imp 11554 89
= 11551 5
imp 11556 89
all 11557
imp 11558 89
imp 108 11559
imp 11555 11560
all 11561
spec 125 10168 1236
spec 11562 241 11563
spec 11549 242 11564
* 233 168
+ 11566 1
= 11567 3550
imp 11568 89
all 11569
imp 11570 89
= 11412 11566
imp 11572 89
all 11573
imp 11574 89
* 1041 253
= 11426 11576
imp 11577 89
all 11578
imp 11579 89
+ 11576 1
= 11581 5
imp 11582 89
all 11583
imp 11584 89
imp 11585 11430
imp 11580 11586
spec 11562 10164 11563
spec 11587 241 11588
= 10168 10164
= 11411 1
imp 11591 11430
spec 110 10168 1236
spec 11592 10164 11593
= 1 11566
mulS 230 5
law 11596
refl 10164
law 11598
subst 11595 10164 10168 11597 11599
mp 11590 11594 11600
mp 11575 11589 11601
= 1042 1041
imp 11603 89
all 11604
imp 11605 89
= 11581 3696
imp 11607 89
all 11608
imp 11609 89
imp 2516 11610
imp 11606 11611
= 1349 1348
imp 11613 89
all 11614
imp 11615 89
* 1348 17
+ 11617 1
= 11618 3893
imp 11619 89
all 11620
imp 11621 89
imp 108 11622
imp 11616 11623
all 11624
= 1413 112
imp 11626 89
all 11627
imp 11628 89
* 1412 17
+ 11630 1
= 11631 148
imp 11632 89
all 11633
imp 11634 89
imp 108 11635
imp 11629 11636
all 11637
all 11638
spec 157 230 1236
spec 11639 230 11640
spec 11625 6 11641
spec 11612 1 11642
spec 92 230 1236
mp 2347 11643 11644
mp 186 11645 1236
mp 11571 11602 11646
mp 11538 11565 11647
= 242 242
spec 11532 17 1236
mp 11649 11650 5162
intro 11651
mp 11534 11648 11652
mp 11416 11529 11653
mp 11370 11410 11654
= 242 239
= 5046 1
imp 11657 11385
spec 110 242 1236
spec 11658 239 11659
= 1 5034
refl 239
law 11662
subst 11661 239 232 1236 11663
subst 11657 232 239 11664 1236
mp 11656 11660 11665
mp 11366 11655 11666
mp 11360 11361 11667
intro 11668
mp 186 11669 10777
intro 11670
dne 11671
intro 11672
intro 11673
intro 11674
gen 11675
gen 11676
gen 11677
gen 11678
gen 11679
gen 11680
mp 252 11354 11681
intro 11682
imp 843 89
spec 209 5 7706
imp 421 413
spec 206 5 1236
spec 11686 1 11687
mp 200 11688 1236
mp 204 11685 11689
spec 10471 1 10472
subst 843 1 5 1236 5155
mp 104 11691 11692
mp 108 1236 11693
intro 11694
mp 11684 11690 11695
intro 11696
gen 11697
gen 11698
mp 229 11683 11699
intro 11700
spec 198 1 1236
imp 220 11051
spec 189 0 1236
spec 11703 1 11704
mp 220 11705 1236
subst 843 1 0 1236 5155
mp 11050 11706 11707
intro 11708
mp 192 11702 11709
intro 11710
gen 11711
mp 222 11701 11712
intro 11713
spec 4559 1 4560
mp 108 11715 1236
mp 187 11716 1236
mp 186 2528 11717
mp 204 11718 1236
mp 888 2512 11719
intro 11720
dne 11721
intro 11722
intro 11723
gen 11724
gen 11725
mp 215 11714 11726
intro 11727
mp 192 11702 1236
spec 1034 1 1236
= 10700 1
= 1 133
refl 135
law 11733
subst 11732 135 17 1236 11734
subst 312 17 135 11735 5719
= 10700 128
+ 51 2104
+ 112 193
+ 127 6
= 1 11740
= 11740 1
+ 127 1648
= 11743 1
+ 51 2044
= 11745 216
spec 6278 1 6279
refl 2021
law 11748
subst 11746 113 2104 11747 11749
+ 127 216
+ 51 128
= 11751 11752
spec 6290 51 6291
spec 11753 1 11754
subst 11744 2021 11738 11750 11755
= 11740 128
refl 11739
law 11758
subst 11757 193 216 1697 11759
subst 11742 2020 11738 11756 11760
subst 11741 11739 11738 11761 11759
+ 2081 1
+ 6033 5
= 11764 1
+ 6033 1
= 11766 11752
spec 7880 112 7881
spec 11767 1 11768
subst 11765 2021 11738 11750 11769
= 10700 13
refl 254
law 11772
subst 11771 253 2081 6891 11773
subst 11731 11763 11738 11770 11774
subst 11731 11738 11739 11762 11775
subst 11737 193 5 9185 11776
subst 11731 135 17 11736 11777
mp 367 11730 11778
intro 11779
mp 1036 1236 11780
intro 11781
gen 11782
mp 196 11729 11783
intro 11784
dne 11785
mp 370 1236 11786
intro 11787
= 112 113
subst 11789 0 1 11707 2580
subst 2573 25 5 1236 11790
mp 37 1236 11791
intro 11792
dne 11793
mp 370 1236 11794
intro 11795
mp 192 11788 11796
intro 11797
dne 11798
mp 370 1236 11799
intro 11800
gen 11801
mp 107 1236 11802
intro 11803
dne 11804
intro 11805
intro 11806
gen 11807
gen 11808
mp 211 11728 11809
intro 11810
= 8 168
imp 11812 89
all 11813
imp 11814 89
imp 357 11815
all 11816
imp 206 11817
all 11818
imp 97 89
imp 11820 10242
all 11821
ind 206
mp 97 1236 1965
intro 11824
dne 11825
intro 11826
gen 11827
mp 11822 11823 11828
= 25 253
imp 11830 89
all 11831
imp 11832 89
spec 175 1 1236
spec 174 17 11834
imp 10303 509
spec 11836 1 1236
imp 743 11162
spec 175 17 1236
spec 11838 1 11839
mp 121 11840 1236
subst 2522 193 5 9185 11841
mp 370 1236 11842
intro 11843
mp 421 11837 11844
mp 413 11835 11845
subst 10299 193 5 9185 11846
mp 11833 1236 11847
intro 11848
gen 11849
mp 196 11729 11850
intro 11851
dne 11852
mp 11815 1236 11853
intro 11854
spec 97 6 1236
subst 10225 0 1 11707 11856
mp 11815 1236 11857
intro 11858
mp 192 11855 11859
intro 11860
dne 11861
intro 11862
gen 11863
intro 11864
gen 11865
mp 11819 11829 11866
mp 207 11811 11867
intro 11868
= 193 0
imp 11870 89
= 6 193
imp 11872 89
all 11873
imp 11874 89
imp 11871 11875
imp 198 11876
all 11877
imp 10786 89
= 0 193
imp 11880 89
all 11881
imp 11882 89
imp 11879 11883
ind 198
mp 10786 1236 10849
intro 11886
dne 11887
intro 11888
mp 11884 11885 11889
= 193 193
spec 11873 1 1236
refl 193
law 11893
mp 11891 11892 11894
intro 11895
intro 11896
intro 11897
gen 11898
mp 11878 11890 11899
mp 199 11869 11900
intro 11901
spec 110 1 1236
spec 109 5 11903
subst 2135 5 1 1236 2137
mp 843 11904 11905
mp 204 2529 11906
mp 888 2512 11907
intro 11908
intro 11909
gen 11910
gen 11911
mp 190 11902 11912
intro 11913
nz 1
law 11915
+ 5 193
= 11917 1683
+ 1 6
= 11919 1681
imp 11920 861
= 3472 13
= 168 5
imp 11922 11923
all 11924
spec 46 193 1236
spec 11925 0 11926
spec 11921 5 11927
+ 17 6
= 11929 1
= 1 2111
refl 1683
law 11932
subst 11931 1683 5 3315 11933
subst 8426 5 1683 11934 1236
+ 17 1648
= 11936 1
+ 17 216
= 11938 8435
spec 6131 51 6132
spec 11939 1 11940
subst 11937 1710 8423 8433 11941
= 11929 25
refl 11917
law 11944
subst 11943 193 216 1697 11945
subst 11930 1709 8423 11942 11946
subst 11930 8423 7 8445 11947
subst 11930 7 1683 11935 11948
mp 11918 11928 11949
mp 11870 11916 11950
mp 89 1236 11951
intro 11952
gen 11953
mp 179 1236 11954
intro 11955
dne 11956
intro 11957
gen 11958
mp 182 11914 11959
intro 11960
spec 10579 1 1236
= 10694 193
= 1 135
refl 25
law 11965
subst 11964 25 5 1236 11966
subst 2135 5 25 11967 2137
+ 51 42
= 1 361
= 361 1
+ 42 51
+ 5 112
+ 11973 51
= 11974 1
+ 1 2079
spec 1711 17 1713
+ 1 2103
+ 5 2108
= 11979 8
refl 11978
law 11981
subst 11980 2103 2079 2107 11982
+ 11973 1
= 11984 6129
spec 22 17 1727
spec 11985 51 11986
subst 11975 11978 11976 11983 11987
subst 11975 11976 11969 11977 11988
s 42
= 1 11974
+ 42 0
s 11992
+ 11973 0
s 11994
= 11995 193
add0 42
law 11997
refl 11993
law 11999
subst 11996 11992 42 11998 12000
addS 42 0
law 12002
subst 11975 11993 11990 12001 12003
refl 11972
law 12005
subst 11991 11972 11990 12004 12006
= 361 193
spec 2105 1 2106
refl 10752
law 12010
subst 12008 25 42 12009 12011
subst 11971 11990 11972 12007 12012
subst 11971 11972 11969 11989 12013
subst 11970 10752 11969 12014 12011
+ 2081 5
= 12016 1
+ 51 135
= 12018 216
refl 8435
law 12020
subst 12019 25 42 12009 12021
= 11763 2021
spec 7880 17 7881
spec 12023 1 12024
subst 12017 8435 11969 12022 12025
= 10694 13
refl 169
law 12028
subst 12027 168 2079 2127 12029
subst 10757 8434 11969 12026 12030
subst 10757 11969 10752 12015 12031
subst 11963 25 5 11968 12032
mp 170 11962 12033
intro 12034
mp 10581 1236 12035
intro 12036
gen 12037
mp 107 1236 12038
intro 12039
dne 12040
intro 12041
gen 12042
gen 12043
mp 176 11961 12044
intro 12045
spec 130 1 1236
+ 113 5
= 12048 18
= 2045 113
= 2044 112
imp 12050 12051
= 2633 8
= 2632 5
imp 12053 12054
all 12055
spec 40 113 1236
spec 12056 17 12057
spec 12052 5 12058
+ 2044 17
= 12060 1
+ 1 11973
+ 133 5
= 1 12063
= 12063 1
+ 17 127
+ 12066 5
= 12067 1
+ 5 2104
spec 32 112 6147
+ 17 2044
= 12071 25
refl 6129
law 12073
subst 12072 113 2104 11747 12074
+ 12066 1
+ 17 128
= 12076 12077
spec 5801 112 5802
spec 12078 1 12079
subst 12068 6129 12069 12075 12080
subst 12068 12069 12062 12070 12081
= 12063 13
spec 6278 5 6279
refl 159
law 12085
subst 12083 135 11973 12084 12086
subst 12065 11984 12062 12082 12087
subst 12064 159 12062 12088 12086
+ 2104 5
+ 5 127
+ 12091 17
= 12092 1
+ 1 135
+ 5 133
= 12095 8
refl 12094
law 12097
subst 12096 135 11973 12084 12098
+ 12091 1
= 12100 2024
spec 22 112 1727
spec 12101 5 12102
subst 12093 12094 12062 12099 12103
= 12060 42
refl 12048
law 12106
subst 12105 113 2104 11747 12107
subst 12061 12090 12062 12104 12108
subst 12061 12062 159 12089 12109
subst 12061 159 18 1236 12110
mp 12049 12059 12111
mp 114 12047 12112
intro 12113
mp 132 1236 12114
intro 12115
gen 12116
mp 162 1236 12117
intro 12118
dne 12119
intro 12120
gen 12121
gen 12122
gen 12123
mp 167 12046 12124
intro 12125
* 232 112
+ 12127 1
= 12128 146
imp 12129 89
all 12130
imp 12131 89
* 645 127
+ 12133 1
= 12134 12127
imp 12135 89
all 12136
imp 12137 89
+ 6507 909
+ 12127 12139
= 12140 146
spec 12136 12139 1236
+ 6532 64
+ 12133 12143
= 12144 7014
= 1 1012
refl 612
law 12147
subst 12146 612 127 1236 12148
subst 2419 127 612 12149 2421
* 1012 5
+ 6532 12151
+ 12133 12152
* 1012 1
= 12153 12154
= 1 2044
refl 113
law 12157
subst 12156 113 17 1236 12158
subst 312 17 113 12159 5719
= 12153 1
+ 6507 6641
+ 5725 12162
+ 64 12163
* 612 113
* 1012 2044
= 1 12166
= 12166 1
+ 5 232
* 12169 2104
* 2007 12091
= 12171 1
+ 64 6507
+ 5725 6641
+ 12173 12174
+ 6531 6532
* 127 645
+ 5744 12177
+ 12176 12178
= 12179 1
+ 6507 12174
+ 64 12181
+ 6532 12178
+ 6531 12183
= 12184 6550
+ 6532 5771
+ 5744 7865
= 12186 12187
spec 8857 5725 8858
spec 12188 6641 12189
refl 12182
law 12191
subst 12185 12181 12163 12190 12192
+ 12176 1
+ 6531 7865
= 12194 12195
spec 6661 6507 6662
spec 12196 12174 12197
subst 12180 12182 12164 12193 12198
* 5 2104
* 232 2104
+ 12200 12201
* 17 12091
* 645 12091
+ 12203 12204
= 12205 1
+ 12173 12201
+ 12176 12204
= 12208 12194
= 12204 1
+ 2852 12127
+ 6355 12133
= 12212 1
+ 5725 12127
+ 5744 12133
= 12215 5771
spec 6361 112 6362
refl 12214
law 12218
subst 12216 12127 6641 12217 12219
+ 1 12133
= 12212 12221
refl 12211
law 12223
subst 12222 2852 5725 6363 12224
subst 12213 12214 12174 12220 12225
* 645 8
+ 6355 2887
= 12227 12228
* 652 8
+ 10944 9001
= 12230 12231
all 12232
spec 74 232 1236
spec 12233 1 12234
spec 12229 112 12235
subst 12210 12211 12174 12226 12236
refl 12207
law 12238
subst 12209 12201 12174 12237 12239
+ 1 12204
= 12205 12241
= 12203 1
+ 59 6507
+ 69 6532
= 12245 8694
refl 12244
law 12247
subst 12246 59 64 7925 12248
spec 5909 1 5910
spec 72 112 12250
subst 12243 12244 12173 12249 12251
refl 12202
law 12253
subst 12242 12200 12173 12252 12254
subst 12206 12207 12175 12240 12255
* 2007 1
+ 70 2887
= 12257 12258
* 135 1
+ 299 59
= 12260 12261
all 12262
spec 80 5 1236
spec 12263 232 12264
spec 12259 2104 12265
subst 12172 12202 12175 12256 12266
subst 12172 12175 12164 12199 12267
* 12169 113
* 2007 2044
= 12270 12257
refl 12269
law 12272
subst 12271 113 2104 11747 12273
* 1 2044
= 12166 12275
spec 1656 5 1657
refl 12165
law 12278
subst 12276 612 12169 12277 12279
subst 12168 12269 12170 12274 12280
subst 12168 12170 12164 12268 12281
subst 12167 12165 12164 12282 12279
+ 5725 6507
+ 64 12284
+ 6641 12285
+ 5744 6532
+ 6531 12287
+ 12177 12288
= 12289 1
+ 6641 12284
+ 64 12291
+ 12177 12287
+ 6531 12293
= 12294 6550
= 12293 1
+ 6641 6507
+ 5725 12297
+ 12177 6532
+ 5744 12299
= 12300 5771
+ 12177 1
+ 1 12177
= 12302 12303
spec 15 6641 1236
spec 12304 6507 12305
refl 12298
law 12307
subst 12301 12297 12162 12306 12308
+ 12177 5771
+ 5744 12302
= 12310 12311
* 232 652
+ 12313 8
+ 12313 1
+ 5 12315
= 12314 12316
all 12317
spec 34 6641 1236
spec 12318 5725 12319
spec 12312 6507 12320
subst 12296 12298 12163 12309 12321
refl 12292
law 12323
subst 12295 12291 12163 12322 12324
+ 12177 6550
+ 6531 12302
= 12326 12327
spec 12318 64 12319
spec 12328 12284 12329
subst 12290 12292 12164 12325 12330
* 612 1
+ 6507 12332
+ 6641 12333
+ 12177 12152
= 12335 12302
= 12152 1
+ 64 5725
+ 6507 12338
+ 6531 5744
+ 6532 12340
= 12341 1
+ 6507 5725
+ 64 12343
+ 6532 5744
+ 6531 12345
= 12346 6550
spec 8695 5725 8696
refl 12344
law 12349
subst 12347 12343 12284 12348 12350
+ 6532 6550
= 12352 12195
spec 8857 64 8858
spec 12353 5725 12354
subst 12342 12344 12285 12351 12355
= 12152 7865
= 12151 1
* 12169 1
* 2007 5
= 12360 1
+ 59 2852
+ 69 6355
= 12363 1
+ 64 2852
+ 6531 6355
= 12366 6550
refl 12365
law 12368
subst 12367 2852 5725 6363 12369
= 12363 6367
refl 12362
law 12372
subst 12371 59 64 7925 12373
subst 12364 12365 12338 12370 12374
spec 12259 1 12265
subst 12361 12362 12338 12375 12376
= 12151 64
refl 12332
law 12379
subst 12378 612 12169 12277 12380
subst 12358 12359 12338 12377 12381
refl 12333
law 12383
subst 12357 12332 12338 12382 12384
subst 12337 12339 12285 12356 12385
refl 12334
law 12387
subst 12336 12333 12285 12386 12388
+ 1 12152
= 12153 12390
+ 12127 12333
refl 12392
law 12393
subst 12391 12127 6641 12217 12394
subst 12161 12334 12286 12389 12395
subst 12161 12286 12164 12331 12396
subst 12161 12164 12165 12283 12397
subst 12155 113 17 12160 12398
subst 12145 612 127 12150 12399
mp 12141 12142 12400
intro 12401
mp 12138 1236 12402
intro 12403
gen 12404
mp 116 1236 12405
intro 12406
dne 12407
mp 12132 1236 12408
intro 12409
gen 12410
mp 131 1236 12411
intro 12412
dne 12413
intro 12414
intro 12415
gen 12416
gen 12417
gen 12418
gen 12419
mp 158 12126 12420
intro 12421
= 1173 133
imp 12423 89
all 12424
imp 12425 89
+ 645 127
+ 12427 1
= 12428 1172
imp 12429 89
all 12430
imp 12431 89
+ 1172 8
= 12433 133
spec 12430 8 1236
+ 12427 18
= 12436 2104
= 12436 2645
= 12436 1
+ 112 232
+ 5 12440
+ 1 12441
+ 612 113
+ 1012 2044
= 1 12444
= 12444 1
+ 12169 2104
+ 2007 12091
= 12448 1
+ 1 12440
+ 5 12450
spec 32 12440 6147
+ 232 2104
+ 5 12453
+ 645 12091
+ 17 12455
= 12456 25
= 12455 1
+ 1 1172
+ 5 12427
= 12460 8
spec 1656 112 1657
refl 12459
law 12463
subst 12461 1172 12440 12462 12464
+ 645 8
= 12466 1725
spec 1668 1 1669
spec 12467 112 12468
subst 12458 12459 12450 12465 12469
refl 12454
law 12471
subst 12457 12453 12450 12470 12472
+ 2007 1
+ 17 1654
= 12474 12475
spec 5801 232 5802
spec 12476 2104 12477
subst 12449 12454 12451 12473 12478
subst 12449 12451 12442 12452 12479
+ 12169 113
+ 2007 2044
= 12482 12474
refl 12481
law 12484
subst 12483 113 2104 11747 12485
+ 1 2044
= 12444 12487
refl 12443
law 12489
subst 12488 612 12169 12277 12490
subst 12446 12481 12447 12486 12491
subst 12446 12447 12442 12480 12492
subst 12445 12443 12442 12493 12490
+ 12440 13
+ 127 645
+ 12496 5852
= 12497 1
+ 1 12169
+ 112 12499
+ 5 2007
+ 127 12501
= 12502 1
+ 112 12169
+ 1 12504
+ 127 2007
+ 5 12506
= 12507 8
+ 127 25
= 12509 12077
spec 6290 5 6291
spec 12510 232 12511
refl 12505
law 12513
subst 12508 12504 12441 12512 12514
spec 2025 12169 6298
subst 12503 12505 12442 12515 12516
+ 232 13
+ 112 12518
+ 645 5852
+ 127 12520
= 12521 128
= 12520 1
+ 1 612
+ 5 1012
= 12525 8
refl 12524
law 12527
subst 12526 612 12169 12277 12528
spec 12467 5 12468
subst 12523 12524 12499 12529 12530
refl 12519
law 12532
subst 12522 12518 12499 12531 12533
+ 12496 1
+ 127 1654
= 12535 12536
+ 612 1
= 12538 6287
all 12539
spec 23 112 1236
spec 12540 232 12541
spec 12537 13 12542
subst 12498 12519 12500 12534 12543
subst 12498 12500 12442 12517 12544
+ 12440 8
+ 12496 18
= 12547 12535
refl 12546
law 12549
subst 12548 8 13 6089 12550
+ 1 18
= 12436 12552
refl 12433
law 12554
subst 12553 1172 12440 12462 12555
subst 12439 12546 12495 12551 12556
subst 12439 12495 12442 12545 12557
subst 12439 12442 12443 12494 12558
subst 12438 113 17 12160 12559
subst 12437 612 127 12150 12560
mp 12434 12435 12561
intro 12562
mp 12432 1236 12563
intro 12564
gen 12565
mp 116 1236 12566
intro 12567
dne 12568
mp 12426 1236 12569
intro 12570
gen 12571
mp 131 1236 12572
intro 12573
dne 12574
intro 12575
intro 12576
gen 12577
gen 12578
gen 12579
gen 12580
mp 145 12422 12581
intro 12582
= 2023 17
spec 10494 8 1236
+ 232 18
= 12586 1
= 12586 13
= 1 2632
subst 12589 2044 112 1236 3690
subst 1047 112 2044 12590 2400
+ 1 12091
+ 2632 5
= 1 12593
= 12593 1
+ 3884 5
= 12596 1
+ 5 2407
spec 32 127 6147
+ 17 612
= 12600 25
spec 6059 1 6060
refl 2024
law 12603
subst 12601 128 2407 12602 12604
+ 3884 1
+ 17 1639
= 12606 12607
spec 5801 127 5802
spec 12608 1 12609
subst 12597 2024 12598 12605 12610
subst 12597 12598 12592 12599 12611
= 12593 13
spec 6059 5 6060
refl 2045
law 12615
subst 12613 2044 12091 12614 12616
subst 12595 12100 12592 12612 12617
subst 12594 2045 12592 12618 12616
+ 127 13
+ 232 5852
= 12621 1
+ 5 2632
= 12623 8
refl 12487
law 12625
subst 12624 2044 12091 12614 12626
all 12467
spec 34 127 1236
spec 12628 1 12629
spec 6289 5 12630
subst 12622 12487 12592 12627 12631
= 12586 1639
refl 2023
law 12634
subst 12633 8 13 6089 12635
subst 12587 12620 12592 12632 12636
subst 12587 12592 2045 12619 12637
subst 12588 2044 112 12591 12638
subst 12587 113 17 12160 12639
mp 12584 12585 12640
intro 12641
mp 10496 1236 12642
intro 12643
gen 12644
mp 116 1236 12645
intro 12646
dne 12647
mp 5362 1236 12648
intro 12649
gen 12650
mp 116 1236 12651
intro 12652
dne 12653
intro 12654
intro 12655
gen 12656
gen 12657
gen 12658
mp 126 12583 12659
intro 12660
= 1683 1
spec 106 0 1236
= 2111 1
subst 12664 5 1 1236 3315
mp 12662 12663 12665
intro 12666
intro 12667
gen 12668
gen 12669
mp 111 12661 12670
intro 12671
= 1675 193
spec 100 51 1236
subst 825 193 216 1697 11894
subst 1680 216 193 12675 1677
mp 12673 12674 12676
intro 12677
gen 12678
mp 103 12672 12679
intro 12680
spec 95 1 1236
spec 3 1 1236
mp 3 12682 12683
intro 12684
gen 12685
mp 98 12681 12686
intro 12687
= 1681 1
spec 90 0 1236
mp 12689 12690 1687
intro 12691
gen 12692
mp 93 12688 12693
intro 12694
* 69 193
* 5 193
* 17 12697
= 12696 12698
imp 84 12699
all 12700
* 59 0
* 5 3478
= 12702 12703
ind 84
* 69 0
= 12706 1
= 10857 70
= 1 10853
mul0 1
law 12710
refl 3478
law 12712
subst 12709 3478 0 12711 12713
refl 10853
law 12715
subst 12708 0 3478 12714 12716
= 1 10857
subst 12718 10853 0 10865 12716
subst 11050 10853 12703 12717 12719
mul0 59
law 12721
subst 12707 0 12703 12720 12722
mp 12704 12705 12723
* 494 6
= 12725 1
+ 82 69
* 494 5
+ 12728 494
= 12729 1
+ 83 69
+ 9108 494
= 12732 1
+ 59 5
* 17 12734
+ 69 17
* 112 12736
= 12737 299
* 17 6
= 1 12739
mulS 5 1
law 12741
refl 12697
law 12743
subst 12740 12697 12734 12742 12744
refl 12735
law 12746
subst 12738 12734 12697 12745 12747
= 1 12737
+ 69 1
* 112 12750
+ 9108 299
= 12751 12752
spec 6727 59 6728
spec 12753 5 12754
subst 12749 12735 12731 12755 12747
subst 12733 12735 12698 12748 12756
= 12729 8228
refl 12727
law 12759
subst 12758 82 83 1236 12760
subst 12730 12731 12698 12757 12761
mulS 69 1
law 12763
subst 12726 12727 12698 12762 12764
intro 12765
gen 12766
mp 12701 12724 12767
gen 12768
gen 12769
mp 87 12695 12770
intro 12771
* 929 5
= 12773 1
* 1 18
* 5 929
= 12776 1
+ 7833 64
+ 6507 6531
= 12779 1
+ 70 64
+ 148 6531
+ 148 1
= 12782 12783
spec 66 1 1236
spec 65 5 12785
refl 12781
law 12787
subst 12784 64 59 12786 12788
+ 1 6531
= 12779 12790
spec 65 17 12785
refl 12778
law 12793
subst 12791 7833 70 12792 12794
subst 12780 12781 77 12789 12795
* 5 113
+ 6507 59
= 12797 12798
spec 73 17 5945
spec 12799 5 12800
subst 12777 12778 77 12796 12801
* 929 1
* 1 929
= 12803 12804
spec 66 18 1236
spec 12805 1 12806
subst 12774 12775 77 12802 12807
gen 12808
gen 12809
gen 12810
mp 81 12772 12811
intro 12812
* 17 11917
* 17 193
+ 69 12815
= 12814 12816
imp 72 12817
all 12818
* 5 1681
+ 59 10853
= 12820 12821
ind 72
* 17 1683
= 12824 1
= 69 1
+ 59 0
+ 69 0
= 12828 12750
refl 12827
law 12830
subst 12829 0 10853 12719 12831
= 1 12828
add0 59
law 12834
subst 12833 12827 59 12835 12831
subst 12826 12827 12821 12832 12836
= 12824 70
refl 12820
law 12839
subst 12838 1681 1 1687 12840
subst 12825 59 12821 12837 12841
mp 12822 12823 12842
* 112 11929
= 12844 1
* 17 9
s 18
* 112 12847
= 12848 1
+ 68 17
* 112 18
+ 12851 112
= 12852 1
+ 71 17
+ 494 148
+ 12855 112
= 12856 1
+ 70 17
+ 69 12858
+ 148 112
+ 494 12860
+ 494 1
= 12861 12862
* 112 6
= 1 12864
mulS 17 1
law 12866
refl 12815
law 12868
subst 12865 12815 12858 12867 12869
refl 12859
law 12871
subst 12863 12858 12815 12870 12872
+ 12855 1
+ 494 12783
= 12874 12875
+ 259 5
+ 12877 1
+ 259 8
= 12878 12879
all 12880
spec 23 69 1236
spec 12881 70 12882
spec 12876 17 12883
subst 12857 12859 12816 12873 12884
= 12852 2104
refl 12850
law 12887
subst 12886 68 71 1236 12888
subst 12853 12854 12816 12885 12889
mulS 17 8
law 12891
subst 12849 12850 12816 12890 12892
= 12844 299
addS 5 1
law 12895
refl 12814
law 12897
subst 12894 11917 9 12896 12898
subst 12845 12846 12816 12893 12899
intro 12900
gen 12901
mp 12819 12843 12902
gen 12903
gen 12904
mp 75 12813 12905
intro 12906
= 12697 9957
imp 65 12908
all 12909
= 3478 48
ind 65
= 10853 1
* 0 5
= 1 12914
spec 49 1 1236
refl 48
law 12917
subst 12915 48 0 12916 12918
subst 12913 0 48 12919 12711
mp 12911 12912 12920
= 12739 1
= 12736 1
+ 64 5
= 1 1147
spec 62 1 1236
spec 61 5 12926
refl 9957
law 12928
subst 12925 9957 12924 12927 12929
= 12736 42
refl 12734
law 12932
subst 12931 59 64 1236 12933
subst 12923 12924 9957 12930 12934
subst 12922 12734 9957 12935 12742
intro 12936
gen 12937
mp 12910 12921 12938
gen 12939
mp 67 12907 12940
intro 12941
* 6 193
+ 12697 193
= 12943 12944
imp 61 12945
all 12946
+ 3478 0
= 10069 12948
ind 61
= 10073 1
= 1 10854
add0 3478
law 12953
refl 12948
law 12955
subst 12952 12948 3478 12954 12956
subst 11050 3478 12948 12957 12714
subst 12951 0 12948 12958 10077
mp 12949 12950 12959
* 168 6
= 12961 1
+ 8659 168
= 12963 1
+ 60 6
+ 69 5
+ 12966 168
= 12967 1
+ 60 5
s 12969
+ 12966 17
s 12971
= 12972 1
+ 12734 1
s 12974
+ 12736 5
s 12976
= 12977 1
+ 12734 193
+ 12736 6
= 12980 11919
refl 12979
law 12982
subst 12981 12734 12697 12745 12983
= 1 12980
addS 12734 1
law 12986
subst 12985 12979 12975 12987 12983
subst 12978 12979 12944 12984 12988
= 12972 193
+ 12966 1
+ 12750 5
= 12991 12992
+ 582 1
+ 12862 5
= 12994 12995
all 12996
spec 29 59 1236
spec 12997 1 12998
spec 12993 5 12999
refl 12970
law 13001
subst 12990 12969 12974 13000 13002
subst 12973 12975 12944 12989 13003
addS 60 5
law 13005
subst 12968 12970 12944 13004 13006
= 12963 3472
subst 13008 58 60 1236 10179
subst 12964 12965 12944 13007 13009
mulS 6 1
law 13011
subst 12962 10177 12944 13010 13012
intro 13013
gen 13014
mp 12947 12960 13015
gen 13016
mp 63 12942 13017
intro 13018
* 51 193
= 13020 193
imp 56 13021
all 13022
* 51 0
= 13024 0
ind 56
mul0 51
law 13027
mp 13025 13026 13028
* 51 6
= 13030 1
+ 55 51
+ 1092 51
= 13033 1
+ 55 0
s 13035
+ 1092 0
s 13037
= 13038 1
s 55
= 1093 193
refl 13040
law 13042
subst 13041 55 1 1236 13043
= 13038 193
add0 55
law 13046
refl 13036
law 13048
subst 13045 13035 55 13047 13049
subst 13039 13040 193 13044 13050
addS 55 0
law 13052
subst 13034 13036 193 13051 13053
mulS 51 1
law 13055
subst 13031 13032 193 13054 13056
intro 13057
gen 13058
mp 13023 13029 13059
mp 57 13019 13060
intro 13061
= 3336 1
+ 3478 1
+ 10853 5
= 13065 1
= 13065 13
refl 13064
law 13068
subst 13067 3478 0 12711 13069
subst 13066 2 1 12683 13070
mulS 1 0
law 13072
subst 13063 13064 1 13071 13073
gen 13074
mp 54 13062 13075
intro 13076
* 0 193
= 13078 0
imp 49 13079
all 13080
* 0 0
= 13082 0
ind 49
mul0 0
law 13085
mp 13083 13084 13086
* 0 6
= 13088 1
+ 48 0
+ 12914 0
= 13091 1
add0 48
law 13093
subst 13092 48 0 1236 13094
mulS 0 1
law 13096
subst 13089 13090 0 13095 13097
intro 13098
gen 13099
mp 13081 13087 13100
mp 50 13077 13101
intro 13102
= 113 25
imp 13104 2311
= 128 8
imp 13106 10950
all 13107
spec 40 17 1236
spec 13108 5 13109
spec 13105 1 13110
= 135 1
= 11973 1
spec 14 5 1676
subst 13113 13 8 13114 1236
subst 13112 42 8 13115 12009
mp 36 13111 13116
intro 13117
gen 13118
gen 13119
gen 13120
mp 47 13103 13121
intro 13122
+ 17 193
= 13124 11917
imp 13125 37
imp 38 13126
all 13127
= 1683 1681
imp 13129 104
ind 38
subst 12664 1681 1 1687 1236
subst 276 1683 1 13132 11934
intro 13133
mp 13130 13131 13134
= 10752 9
inj 25 8
law 13137
+ 112 6
= 13139 1
subst 13140 11917 9 12896 1236
= 1 13139
addS 17 1
law 13143
refl 13124
law 13145
subst 13142 13124 10752 13144 13146
subst 11971 13124 9 13141 13147
mp 13136 13138 13148
mp 36 1236 13149
intro 13150
intro 13151
gen 13152
mp 13128 13135 13153
gen 13154
gen 13155
mp 41 13123 13156
intro 13157
+ 112 18
= 13159 1
+ 929 5
= 13161 1
+ 5852 1
+ 17 112
+ 13164 1
= 13165 6577
spec 5801 17 5802
spec 13166 1 13167
= 13161 13
spec 2105 5 2106
refl 19
law 13171
subst 13169 18 5852 13170 13172
subst 13162 13163 31 13168 13173
= 1 13161
= 2583 6576
spec 2047 5 2048
spec 13176 1 13177
subst 13175 19 20 13178 13172
subst 13160 19 31 13174 13179
gen 13180
gen 13181
gen 13182
mp 35 13158 13183
intro 13184
+ 17 13
+ 135 17
= 1 13187
spec 2047 1 2048
spec 5800 5 13189
refl 26
law 13191
subst 13188 26 13186 13190 13192
= 13159 113
refl 20
law 13195
subst 13194 8 13 6089 13196
subst 13160 13186 26 13193 13197
subst 13162 20 26 13198 13178
gen 13199
gen 13200
gen 13201
mp 30 13185 13202
intro 13203
+ 18 193
+ 17 11917
= 13205 13206
imp 21 13207
all 13208
+ 8 0
+ 5 1681
= 13210 13211
ind 21
+ 18 0
= 13214 1
= 18 25
= 1 1683
refl 1681
law 13218
subst 13217 1681 1 1687 13219
refl 8
law 13221
subst 13216 1 1681 13220 13222
add0 8
law 13224
subst 13215 8 13211 13223 13225
mp 13212 13213 13226
+ 929 6
= 13228 1
s 19
s 13161
= 13231 1
s 20
s 13159
= 13234 1
+ 17 9
+ 112 12847
= 13237 113
= 1 11929
subst 13239 11917 9 12896 11945
refl 13236
law 13241
subst 13238 9 11917 13240 13242
= 1 13237
addS 17 8
law 13245
subst 13244 13236 13233 13246 13242
subst 13235 13236 13206 13243 13247
= 13231 193
refl 13230
law 13250
subst 13249 19 20 1236 13251
subst 13232 13233 13206 13248 13252
addS 18 1
law 13254
subst 13229 13230 13206 13253 13255
intro 13256
gen 13257
mp 13209 13227 13258
gen 13259
gen 13260
mp 24 13204 13261
intro 13262
= 11917 8418
imp 14 13264
all 13265
= 1681 2
ind 14
+ 0 5
= 1 13269
refl 2
law 13271
subst 13270 2 1 12683 13272
subst 12662 1 2 13273 1687
mp 13267 13268 13274
= 12847 1
s 13
= 1 8421
spec 11 1 1236
spec 10 5 13279
subst 13278 8418 13277 13280 8451
= 12847 193
refl 9
law 13283
subst 13282 8 13 1236 13284
subst 13276 13277 8418 13281 13285
subst 11930 9 8418 13286 12896
intro 13287
gen 13288
mp 13266 13275 13289
gen 13290
mp 16 13263 13291
intro 13292
+ 6 193
s 11917
= 13294 13295
imp 10 13296
all 13297
+ 193 0
= 13299 1682
ind 10
+ 6 0
= 13302 1
subst 11872 1 1681 13220 11894
add0 193
law 13305
subst 13303 193 1682 13304 13306
mp 13300 13301 13307
+ 168 6
= 13309 1
s 7
s 8424
= 13312 1
s 9
s 12847
= 13315 193
refl 13314
law 13317
subst 13316 9 11917 13240 13318
= 13312 193
refl 13311
law 13321
subst 13320 7 9 1236 13322
subst 13313 13314 13295 13319 13323
addS 6 1
law 13325
subst 13310 13311 13295 13324 13326
intro 13327
gen 13328
mp 13298 13308 13329
gen 13330
mp 12 13293 13331
intro 13332
+ 0 193
= 13334 193
imp 3 13335
all 13336
= 10860 0
ind 3
mp 13338 13339 10862
= 3467 1
s 2
s 13269
= 13343 193
refl 13342
law 13345
subst 13344 2 1 1236 13346
addS 0 1
law 13348
subst 13341 13342 193 13347 13349
intro 13350
gen 13351
mp 13337 13340 13352
mp 4 13333 13353"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 10 result8 bodyOk)))))))))
theorem exportedNegative :
    (((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ n0) * n3) + n2) = (Nat.succ n1)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = (Nat.succ n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ n0)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ n0) * n2) + n1) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = n0)) → False)) → False) → (n1 = 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n2 = (Nat.succ 0))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ n1))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ n0) * n4) + n3) = (Nat.succ n2)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = n2)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (n3 = (Nat.succ n1)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = n2) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n2) → False)) → False) → (n6 = n2))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → ((n2 = n1) → (n6 = n0))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n3)) → False)) → False) → (((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ n3)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n3)) → False)) → False) → (((∀ n7 : Nat, (((((Nat.succ n3) * n7) + n5) = (Nat.succ n4)) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (n5 = n4)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n1) → False)) → False) → (n6 = (Nat.succ n2)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n0 + n7) = n6) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False))))))) → (((∀ n5 : Nat, ((((n0 + n2) + n5) = n1) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n0 + n2)) + n5) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + (n0 + n2))) → False)) → False) → False)) → False))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n2 = (Nat.succ n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ n0))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, ((((Nat.succ n0) * n3) + n2) = (Nat.succ n1))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n1))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = (Nat.succ n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n1 = (Nat.succ n0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ n0))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) ∧ (∃ n2 : Nat, ((((Nat.succ n0) * n2) + n1) = (Nat.succ n0))))))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = n0))) → (n1 = 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = n0)) → ((((n0 = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = (Nat.succ 0)))))) → ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n1 + n2)))))) → (n3 = (Nat.succ n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = 0))))) → (n1 = 0)))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → ((((Nat.succ n0) = 0) → (n3 = (Nat.succ n2))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0))) ∧ (∃ n4 : Nat, ((((Nat.succ n0) * n4) + n3) = (Nat.succ n2))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = n2))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → (n3 = (Nat.succ n1))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = n2) → (∃ n3 : Nat, ((n0 + n3) = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → False)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((∃ n7 : Nat, (((Nat.succ n1) + n7) = n2)) → (n6 = n2))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((n2 = n1) → (n6 = n0))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 + n3) = n1) → (((n0 + n4) = n2) → (((n0 + n5) = n6) → ((((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n3))) → ((((Nat.succ n3) = 0) → (n5 = (Nat.succ n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ n3))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n3))) ∧ (∃ n7 : Nat, ((((Nat.succ n3) * n7) + n5) = (Nat.succ n4))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → (n5 = n4))) → ((∃ n7 : Nat, (((Nat.succ n2) + n7) = n1)) → (n6 = (Nat.succ n2))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + n0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, ((n0 + n7) = n6)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))))))))))) → ((∃ n5 : Nat, (((n0 + n2) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (n0 + n2)) + n5) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n2) * n4))) + (n0 + n2))))))))))))))) :=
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
