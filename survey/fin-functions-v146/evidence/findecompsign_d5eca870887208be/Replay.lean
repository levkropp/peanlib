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
= 0 0
v n0
v n1
= 2 3
imp 1 4
bot
imp 1 6
= 0 3
= 2 0
imp 8 9
imp 7 10
imp 8 6
imp 12 9
imp 7 13
imp 14 6
imp 11 15
imp 16 6
imp 17 6
imp 5 18
imp 19 6
imp 20 4
all 21
all 22
v n2
= 24 0
v n3
= 3 26
imp 25 27
imp 25 6
= 24 26
= 3 0
imp 30 31
imp 29 32
imp 30 6
= 3 24
imp 34 35
imp 29 36
imp 37 6
imp 33 38
imp 39 6
imp 40 6
imp 28 41
imp 42 6
= 2 26
imp 25 44
imp 30 9
imp 29 46
= 2 24
imp 34 48
imp 29 49
imp 50 6
imp 47 51
imp 52 6
imp 53 6
imp 45 54
imp 55 6
= 3 2
imp 56 57
imp 43 58
all 59
all 60
all 61
all 62
s 3
s 64
= 65 0
s 0
= 2 67
imp 66 68
+ 67 2
s 24
s 71
= 70 72
imp 73 6
all 74
imp 75 6
+ 64 2
= 77 72
imp 78 6
all 79
imp 80 6
* 72 2
+ 82 3
= 83 67
imp 84 6
all 85
imp 86 6
imp 87 6
imp 81 88
imp 89 6
imp 76 90
imp 91 6
imp 69 92
imp 93 6
imp 94 68
all 95
all 96
imp 97 6
imp 63 98
imp 99 6
imp 100 6
imp 23 101
imp 102 6
v n4
= 24 104
imp 105 27
imp 105 6
= 3 104
imp 30 108
imp 107 109
imp 107 36
imp 111 6
imp 110 112
imp 113 6
imp 114 6
imp 106 115
imp 116 6
s 104
= 71 118
s 26
= 2 120
imp 119 121
imp 119 6
= 71 120
= 2 118
imp 124 125
imp 123 126
imp 124 6
= 2 71
imp 128 129
imp 123 130
imp 131 6
imp 127 132
imp 133 6
imp 134 6
imp 122 135
imp 136 6
= 2 64
imp 137 138
imp 117 139
all 140
all 141
all 142
all 143
all 144
imp 145 6
imp 103 146
imp 147 6"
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
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
+ 117 1
= 141 18
imp 142 76
all 143
imp 144 76
imp 145 99
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 76
all 153
imp 154 76
imp 90 155
all 156
all 157
= 7 5
imp 159 76
all 160
imp 161 76
imp 162 76
all 163
= 151 5
imp 165 76
all 166
imp 167 76
imp 86 76
imp 168 169
all 170
all 171
= 1 0
imp 173 76
s 1
= 5 175
imp 176 76
all 177
imp 178 76
imp 174 179
all 180
imp 90 76
= 8 17
imp 183 76
all 184
imp 185 76
imp 182 186
all 187
all 188
imp 169 168
imp 90 190
all 191
all 192
imp 186 86
imp 90 194
all 195
all 196
s 0
+ 198 1
= 199 5
imp 200 76
all 201
imp 202 76
imp 203 179
all 204
= 7 17
imp 206 76
all 207
imp 208 76
imp 182 209
all 210
all 211
s 109
+ 213 1
v n5
s 215
= 214 216
imp 217 76
all 218
imp 219 76
* 213 5
+ 221 94
= 222 215
* 213 1
+ 224 17
= 225 215
imp 226 186
imp 223 227
imp 220 228
all 229
all 230
all 231
all 232
all 233
all 234
s 94
+ 236 1
= 237 215
imp 238 76
all 239
imp 240 76
* 109 94
+ 242 17
= 243 215
imp 244 76
imp 241 245
imp 246 76
= 7 215
imp 248 76
all 249
imp 250 76
* 109 5
+ 252 1
= 253 215
imp 254 76
imp 251 255
imp 256 76
= 94 5
= 17 1
imp 259 76
imp 258 260
imp 261 76
imp 257 262
imp 247 263
all 264
all 265
all 266
all 267
all 268
all 269
= 17 0
= 5 94
imp 271 272
= 199 94
imp 274 76
all 275
imp 276 76
= 151 94
imp 278 76
all 279
imp 280 76
* 94 1
+ 282 17
= 283 109
imp 284 76
all 285
imp 286 76
imp 287 76
imp 281 288
imp 289 76
imp 277 290
imp 291 76
imp 273 292
imp 293 76
= 1 94
imp 271 295
= 7 94
imp 297 76
all 298
imp 299 76
+ 282 5
= 301 109
imp 302 76
all 303
imp 304 76
imp 305 76
imp 300 306
imp 307 76
imp 277 308
imp 309 76
imp 296 310
imp 311 76
imp 312 86
imp 294 313
all 314
all 315
all 316
all 317
imp 155 90
all 319
all 320
= 0 0
= 1 5
imp 322 323
imp 322 76
= 0 5
imp 326 173
imp 325 327
imp 326 76
imp 329 173
imp 325 330
imp 331 76
imp 328 332
imp 333 76
imp 334 76
imp 324 335
imp 336 76
imp 337 323
all 338
all 339
imp 271 76
= 17 94
= 5 0
imp 342 343
imp 341 344
imp 342 76
= 5 17
imp 346 347
imp 341 348
imp 349 76
imp 345 350
imp 351 76
imp 352 76
imp 273 353
imp 354 76
imp 342 173
imp 341 356
= 1 17
imp 346 358
imp 341 359
imp 360 76
imp 357 361
imp 362 76
imp 363 76
imp 296 364
imp 365 76
imp 366 86
imp 355 367
all 368
all 369
all 370
all 371
s 6
= 373 0
= 1 198
imp 374 375
s 150
= 199 377
imp 378 76
all 379
imp 380 76
= 7 377
imp 382 76
all 383
imp 384 76
* 377 1
+ 386 5
= 387 198
imp 388 76
all 389
imp 390 76
imp 391 76
imp 385 392
imp 393 76
imp 381 394
imp 395 76
imp 376 396
imp 397 76
imp 398 375
all 399
all 400
= 17 109
imp 402 272
imp 402 76
= 5 109
imp 342 405
imp 404 406
imp 404 348
imp 408 76
imp 407 409
imp 410 76
imp 411 76
imp 403 412
imp 413 76
= 150 213
= 1 236
imp 415 416
imp 415 76
= 150 236
= 1 213
imp 419 420
imp 418 421
imp 419 76
= 1 150
imp 423 424
imp 418 425
imp 426 76
imp 422 427
imp 428 76
imp 429 76
imp 417 430
imp 431 76
= 1 6
imp 432 433
imp 414 434
all 435
all 436
all 437
all 438
all 439
imp 401 76
imp 372 441
imp 442 76
imp 443 76
imp 340 444
imp 445 76
hyp
mp 340 447 447
mp 372 447 447
mp 401 449 447
intro 450
mp 443 448 451
intro 452
mp 446 447 453
mp 440 454 447
intro 455
intro 456
= 236 175
refl 5
law 459
subst 358 5 17 447 460
refl 150
law 462
subst 458 17 5 461 463
mp 429 447 447
intro 465
intro 466
mp 431 447 467
intro 468
dne 469
mp 426 447 447
intro 471
intro 472
mp 428 470 473
intro 474
dne 475
+ 215 1
= 477 94
imp 478 76
all 479
imp 480 76
= 95 215
imp 482 76
all 483
imp 484 76
= 110 5
imp 486 76
all 487
imp 488 76
= 8 109
imp 490 76
all 491
imp 492 76
= 94 1
imp 493 494
imp 489 495
spec 196 17 447
spec 496 109 497
= 237 216
imp 499 76
all 500
imp 501 76
= 214 6
imp 503 76
all 504
imp 505 76
imp 506 489
spec 320 17 447
spec 507 109 508
= 236 1
= 214 5
imp 511 76
all 512
imp 513 76
imp 510 514
spec 92 150 447
spec 515 213 516
mp 415 517 447
mp 502 509 518
mp 485 498 519
+ 216 1
= 521 236
imp 522 76
all 523
imp 524 76
v n6
s 526
+ 527 1
= 528 6
imp 529 76
all 530
imp 531 76
+ 526 1
= 533 5
imp 534 76
all 535
imp 536 76
imp 532 537
spec 320 109 447
spec 538 17 539
= 213 150
= 216 1
= 528 5
imp 543 76
all 544
imp 545 76
imp 542 546
spec 92 213 447
spec 547 150 548
subst 416 150 213 447 463
mp 541 549 550
mp 525 540 551
mp 481 520 552
mp 402 447 553
intro 554
mp 418 476 555
= 95 109
imp 557 76
all 558
imp 559 76
spec 496 94 497
= 237 213
imp 562 76
all 563
imp 564 76
spec 507 94 508
spec 515 236 516
mp 419 567 447
mp 565 566 568
mp 560 561 569
= 214 236
imp 571 76
all 572
imp 573 76
= 521 6
imp 575 76
all 576
imp 577 76
= 477 5
imp 579 76
all 580
imp 581 76
imp 578 582
spec 320 94 447
spec 583 17 584
= 236 150
= 213 1
= 521 5
imp 588 76
all 589
imp 590 76
imp 587 591
spec 92 236 447
spec 592 150 593
subst 416 150 236 447 463
mp 586 594 595
mp 574 585 596
mp 114 570 597
mp 342 447 598
intro 599
mp 423 556 600
subst 86 150 6 464 601
intro 602
mp 411 447 447
intro 604
intro 605
mp 413 447 606
intro 607
dne 608
mp 408 447 447
intro 610
intro 611
mp 410 609 612
intro 613
dne 614
mp 404 615 447
mp 346 616 447
mp 347 603 617
mp 433 447 618
intro 619
= 216 175
subst 358 5 109 447 460
refl 213
law 623
subst 621 109 5 622 624
mp 422 447 447
intro 626
intro 627
mp 428 470 628
intro 629
dne 630
mp 418 631 555
= 175 213
refl 17
law 634
subst 295 17 94 447 635
refl 236
law 637
subst 633 94 17 636 638
mp 419 632 639
subst 86 213 6 625 640
intro 641
mp 407 447 447
intro 643
intro 644
mp 410 609 645
intro 646
dne 647
mp 404 648 447
mp 342 649 447
mp 405 642 650
mp 433 447 651
intro 652
mp 346 620 653
intro 654
dne 655
mp 433 447 656
intro 657
= 213 175
subst 358 5 94 447 460
subst 659 94 5 660 638
mp 417 447 447
intro 662
intro 663
mp 431 447 664
intro 665
dne 666
= 175 216
subst 295 17 109 447 635
subst 668 109 17 669 624
mp 415 667 670
subst 86 236 6 661 671
intro 672
mp 403 447 447
intro 674
intro 675
mp 413 447 676
intro 677
dne 678
mp 402 679 447
mp 272 673 680
mp 433 447 681
intro 682
mp 404 658 683
intro 684
dne 685
intro 686
intro 687
gen 688
gen 689
gen 690
gen 691
gen 692
mp 440 457 693
intro 694
= 198 198
imp 374 696
s 198
+ 698 1
= 699 377
imp 700 76
all 701
imp 702 76
+ 386 198
= 704 198
imp 705 76
all 706
imp 707 76
imp 708 76
imp 703 709
imp 710 76
imp 381 711
imp 712 76
imp 697 713
imp 714 76
= 377 0
= 5 198
imp 716 717
s 236
= 199 719
imp 720 76
all 721
imp 722 76
= 151 719
imp 724 76
all 725
imp 726 76
* 719 1
+ 728 17
= 729 198
imp 730 76
all 731
imp 732 76
imp 733 76
imp 727 734
imp 735 76
imp 723 736
imp 737 76
imp 718 738
imp 739 76
imp 716 375
= 7 719
imp 742 76
all 743
imp 744 76
+ 728 5
= 746 198
imp 747 76
all 748
imp 749 76
imp 750 76
imp 745 751
imp 752 76
imp 723 753
imp 754 76
imp 741 755
imp 756 76
imp 757 86
imp 740 758
= 719 0
imp 760 717
s 213
= 199 762
imp 763 76
all 764
imp 765 76
= 151 762
imp 767 76
all 768
imp 769 76
* 762 1
+ 771 17
= 772 198
imp 773 76
all 774
imp 775 76
imp 776 76
imp 770 777
imp 778 76
imp 766 779
imp 780 76
imp 761 781
imp 782 76
imp 760 375
= 7 762
imp 785 76
all 786
imp 787 76
+ 771 5
= 789 198
imp 790 76
all 791
imp 792 76
imp 793 76
imp 788 794
imp 795 76
imp 766 796
imp 797 76
imp 784 798
imp 799 76
imp 800 86
imp 783 801
all 802
imp 271 717
= 283 198
imp 805 76
all 806
imp 807 76
imp 808 76
imp 281 809
imp 810 76
imp 277 811
imp 812 76
imp 804 813
imp 814 76
imp 271 375
= 301 198
imp 817 76
all 818
imp 819 76
imp 820 76
imp 300 821
imp 822 76
imp 277 823
imp 824 76
imp 816 825
imp 826 76
imp 827 86
imp 815 828
all 829
all 830
spec 317 198 447
spec 831 373 832
spec 803 1 833
spec 759 198 834
mp 398 835 447
refl 198
law 837
intro 838
mp 697 447 839
= 199 150
imp 841 76
all 842
imp 843 76
= 699 6
imp 845 76
all 846
imp 847 76
imp 203 848
spec 157 198 447
spec 849 6 850
= 2 17
imp 852 76
all 853
imp 854 76
= 199 6
imp 856 76
all 857
imp 858 76
imp 84 859
spec 157 0 447
spec 860 5 861
spec 84 5 447
mp 855 862 863
mp 844 851 864
mp 703 447 865
* 373 0
+ 867 198
= 868 198
spec 706 0 447
* 377 0
+ 871 198
= 872 1
+ 0 198
spec 3 198 447
+ 1 198
= 872 876
= 871 1
+ 198 5
+ 198 879
* 880 0
mul0 880
law 882
* 1 0
= 871 884
= 377 1
+ 879 198
+ 198 17
+ 888 198
= 889 1
+ 5 198
+ 198 891
+ 17 198
+ 198 893
= 894 199
= 25 42
spec 15 5 447
spec 896 198 897
refl 892
law 899
subst 895 891 879 898 900
+ 888 1
+ 198 25
= 902 903
+ 879 1
+ 198 8
= 905 906
all 907
spec 23 198 447
spec 908 5 909
spec 904 198 910
subst 890 892 880 901 911
s 879
= 1 889
+ 879 0
s 915
+ 888 0
s 917
= 918 175
add0 879
law 920
refl 916
law 922
subst 919 915 879 921 923
addS 879 0
law 925
subst 890 916 913 924 926
refl 887
law 928
subst 914 887 913 927 929
= 377 175
= 150 1
= 1 893
= 893 1
+ 5 0
s 935
+ 17 0
s 937
= 938 175
add0 5
law 940
refl 936
law 942
subst 939 935 5 941 943
addS 5 0
law 945
subst 934 936 6 944 946
refl 891
law 948
subst 933 891 6 947 949
subst 932 891 879 898 950
refl 373
law 952
subst 931 6 879 951 953
subst 886 913 887 930 954
subst 886 887 880 912 955
refl 867
law 957
subst 885 373 880 956 958
subst 878 881 0 883 959
refl 868
law 961
subst 877 867 0 960 962
subst 873 874 198 875 963
mp 869 870 964
intro 965
mp 708 866 966
intro 967
intro 968
mp 712 840 969
intro 970
mp 715 836 971
intro 972
gen 973
gen 974
mp 401 695 975
intro 976
mp 363 447 447
intro 978
intro 979
mp 365 447 980
intro 981
dne 982
mp 360 447 447
intro 984
intro 985
mp 362 983 986
intro 987
dne 988
mp 341 989 447
mp 346 990 447
refl 1
law 992
subst 323 1 17 991 993
mp 352 447 447
intro 995
intro 996
mp 354 447 997
intro 998
dne 999
mp 349 447 447
intro 1001
intro 1002
mp 351 1000 1003
intro 1004
dne 1005
mp 341 1006 447
mp 346 1007 447
subst 259 17 1 994 1008
mp 86 447 1009
intro 1010
mp 357 447 447
intro 1012
intro 1013
mp 362 983 1014
intro 1015
dne 1016
mp 341 1017 447
mp 342 1018 447
subst 323 1 0 1019 993
mp 345 447 447
intro 1021
intro 1022
mp 351 1000 1023
intro 1024
dne 1025
mp 341 1026 447
mp 342 1027 447
subst 259 0 1 1020 1028
mp 86 447 1029
intro 1030
mp 346 1011 1031
intro 1032
dne 1033
mp 86 447 1034
intro 1035
mp 296 447 447
intro 1037
intro 1038
mp 365 447 1039
intro 1040
dne 1041
mp 271 1042 447
subst 323 1 94 1043 993
mp 273 447 447
intro 1045
intro 1046
mp 354 447 1047
intro 1048
dne 1049
mp 271 1050 447
subst 259 94 1 1044 1051
mp 86 447 1052
intro 1053
mp 341 1036 1054
intro 1055
dne 1056
intro 1057
intro 1058
gen 1059
gen 1060
gen 1061
gen 1062
mp 372 977 1063
intro 1064
mp 324 447 447
intro 1066
intro 1067
mp 336 447 1068
intro 1069
dne 1070
refl 0
law 1072
mp 322 1071 1073
intro 1074
gen 1075
gen 1076
mp 340 1065 1077
intro 1078
+ 893 1
= 1080 891
imp 1081 76
all 1082
imp 1083 76
+ 109 5
+ 1085 1
= 1086 18
imp 1087 76
all 1088
imp 1089 76
= 110 17
imp 1091 76
all 1092
imp 1093 76
imp 1090 1094
all 1095
spec 148 5 447
spec 1096 1 1097
spec 146 198 1098
= 151 891
imp 1100 76
all 1101
imp 1102 76
= 1080 150
imp 1104 76
all 1105
imp 1106 76
+ 94 198
+ 1108 1
= 1109 236
imp 1110 76
all 1111
imp 1112 76
= 237 5
imp 1114 76
all 1115
imp 1116 76
= 1109 5
imp 1118 76
all 1119
imp 1120 76
imp 1117 1121
imp 1113 1122
+ 109 198
+ 1124 1
= 1125 17
imp 1126 76
all 1127
imp 1128 76
= 1125 5
imp 1130 76
all 1131
imp 1132 76
imp 90 1133
imp 1129 1134
all 1135
spec 107 891 447
spec 1136 6 1137
spec 1123 876 1138
= 891 6
imp 934 1121
spec 92 891 447
spec 1141 6 1142
refl 6
law 1144
subst 424 6 879 951 1145
subst 934 879 6 1146 898
mp 1140 1143 1147
mp 1107 1139 1148
= 7 891
imp 1150 76
all 1151
imp 1152 76
= 237 150
imp 1154 76
all 1155
imp 1156 76
imp 168 1117
imp 1157 1158
= 214 17
imp 1160 76
all 1161
imp 1162 76
imp 90 514
imp 1163 1164
all 1165
spec 107 6 447
spec 1166 175 1167
spec 1159 876 1168
mp 155 1169 447
= 175 876
= 6 1
imp 1172 168
spec 92 175 447
spec 1173 876 1174
= 1 891
spec 15 1 447
spec 14 198 1177
refl 876
law 1179
subst 1176 876 199 1178 1180
= 891 1
+ 1 0
s 1183
= 936 175
add0 1
law 1186
refl 1184
law 1188
subst 1185 1183 1 1187 1189
addS 1 0
law 1191
subst 1182 1184 175 1190 1192
subst 1176 876 175 1193 1180
subst 1172 876 199 1178 1194
subst 1172 199 876 1181 1195
mp 1171 1175 1196
mp 1153 1170 1197
mp 1103 1149 1198
mp 1084 1099 1199
intro 1200
gen 1201
gen 1202
mp 321 1079 1203
intro 1204
= 237 109
imp 1206 76
all 1207
imp 1208 76
imp 1209 285
imp 1210 76
= 151 109
imp 1212 76
all 1213
imp 1214 76
* 109 1
+ 1216 17
= 1217 215
imp 1218 76
all 1219
imp 1220 76
imp 1221 76
imp 1215 1222
imp 1223 76
= 94 17
imp 241 1219
imp 1226 76
imp 1225 76
imp 86 1228
= 214 215
imp 1230 76
all 1231
imp 1232 76
+ 252 94
= 1234 215
imp 1235 76
imp 1233 1236
imp 1237 76
= 521 526
imp 1239 76
all 1240
imp 1241 76
* 215 17
+ 1243 109
= 1244 526
imp 1245 76
imp 1242 1246
imp 1247 76
= 7 526
imp 1249 76
all 1250
imp 1251 76
* 215 5
+ 1253 1
= 1254 526
imp 1255 76
imp 1252 1256
imp 1257 76
= 109 1
imp 1259 76
imp 37 1260
imp 1261 76
imp 1258 1262
imp 1248 1263
v n7
= 528 1265
imp 1266 76
all 1267
imp 1268 76
* 526 94
+ 1270 215
= 1271 1265
imp 1272 76
imp 1269 1273
imp 1274 76
= 7 1265
imp 1276 76
all 1277
imp 1278 76
* 526 5
+ 1280 1
= 1281 1265
imp 1282 76
imp 1279 1283
imp 1284 76
= 215 1
imp 1286 76
imp 258 1287
imp 1288 76
imp 1285 1289
imp 1275 1290
all 1291
v n8
= 237 1293
imp 1294 76
all 1295
imp 1296 76
* 1265 109
+ 1298 17
= 1299 1293
imp 1300 76
imp 1297 1301
imp 1302 76
= 7 1293
imp 1304 76
all 1305
imp 1306 76
* 1265 5
+ 1308 1
= 1309 1293
imp 1310 76
imp 1307 1311
imp 1312 76
= 109 5
imp 1314 260
imp 1315 76
imp 1313 1316
imp 1303 1317
all 1318
all 1319
v n9
= 237 1321
imp 1322 76
all 1323
imp 1324 76
* 1293 94
+ 1326 17
= 1327 1321
imp 1328 76
imp 1325 1329
imp 1330 76
= 7 1321
imp 1332 76
all 1333
imp 1334 76
* 1293 5
+ 1336 1
= 1337 1321
imp 1338 76
imp 1335 1339
imp 1340 76
imp 1341 262
imp 1331 1342
all 1343
all 1344
all 1345
v n10
= 243 1347
imp 1348 76
imp 241 1349
imp 1350 76
= 253 1347
imp 1352 76
imp 251 1353
imp 1354 76
imp 1355 262
imp 1351 1356
all 1357
all 1358
all 1359
all 1360
spec 269 215 447
spec 1361 109 1362
spec 1346 5 1363
spec 1320 94 1364
spec 1292 1 1365
spec 1264 17 1366
mp 1238 1367 447
mp 1227 1368 447
mp 1225 447 447
intro 1370
intro 1371
mp 1229 1369 1372
intro 1373
dne 1374
intro 1375
mp 241 447 447
mp 1218 1377 447
intro 1378
mp 1227 1376 1379
mp 1225 447 1380
intro 1381
gen 1382
mp 1220 447 1383
intro 1384
dne 1385
intro 1386
mp 1221 447 447
intro 1388
intro 1389
mp 1223 447 1390
intro 1391
dne 1392
mp 1221 1387 1393
intro 1394
mp 1215 447 447
intro 1396
intro 1397
mp 1223 447 1398
intro 1399
dne 1400
mp 1215 1395 1401
intro 1402
= 199 109
imp 1404 76
all 1405
imp 1406 76
= 94 0
imp 1408 405
imp 1407 1224
imp 1410 76
imp 1409 1411
mp 1410 447 447
intro 1413
intro 1414
mp 1412 447 1415
intro 1416
dne 1417
= 0 94
imp 1419 76
= 2 109
imp 1421 76
all 1422
imp 1423 76
= 0 1
imp 1425 76
imp 1426 203
imp 84 1427
spec 192 0 447
spec 1428 94 1429
spec 84 94 447
mp 1424 1430 1431
subst 173 0 94 447 1073
mp 1408 447 1433
intro 1434
mp 1420 1432 1435
mp 1407 1418 1436
mp 1224 1403 1437
intro 1438
mp 1209 447 447
mp 284 1440 447
intro 1441
mp 1211 1439 1442
mp 37 447 1443
intro 1444
gen 1445
mp 286 447 1446
intro 1447
dne 1448
intro 1449
mp 287 447 447
intro 1451
intro 1452
mp 289 447 1453
intro 1454
dne 1455
mp 287 1450 1456
intro 1457
mp 281 447 447
intro 1459
intro 1460
mp 289 447 1461
intro 1462
dne 1463
mp 281 1458 1464
intro 1465
mp 291 447 447
intro 1467
intro 1468
mp 293 447 1469
intro 1470
dne 1471
= 0 17
imp 1473 76
= 2 94
imp 1475 76
all 1476
imp 1477 76
spec 1428 17 1429
spec 84 17 447
mp 1478 1479 1480
subst 173 0 17 447 1073
mp 271 447 1482
intro 1483
mp 1474 1481 1484
mp 277 1472 1485
mp 290 1466 1486
mp 86 447 1487
intro 1488
mp 311 447 1039
intro 1490
dne 1491
mp 271 1492 447
subst 323 1 94 1493 993
mp 293 447 1047
intro 1495
dne 1496
mp 271 1497 447
subst 259 94 1 1494 1498
mp 86 447 1499
intro 1500
mp 341 1489 1501
intro 1502
dne 1503
intro 1504
intro 1505
gen 1506
gen 1507
gen 1508
gen 1509
mp 318 1205 1510
intro 1511
= 215 175
imp 1513 76
all 1514
= 199 215
imp 1516 76
all 1517
imp 1518 76
spec 204 109 447
= 199 236
imp 1521 76
all 1522
imp 1523 76
= 199 213
imp 1525 76
all 1526
imp 1527 76
imp 514 203
imp 1528 1529
= 199 17
imp 1531 76
all 1532
imp 1533 76
imp 90 203
imp 1534 1535
all 1536
spec 107 198 447
spec 1537 150 1538
spec 1530 109 1539
spec 860 17 861
mp 1478 1541 1480
mp 1524 1540 1542
intro 1377
intro 1544
mp 246 447 1545
intro 1546
dne 1547
mp 241 1543 1548
mp 1519 1520 1549
= 109 17
imp 258 76
imp 1551 1552
imp 1553 76
* 175 109
+ 1555 94
= 1556 526
imp 1557 76
imp 506 1558
imp 1559 76
* 175 17
+ 1561 5
= 1562 526
imp 1563 76
imp 155 1564
imp 1565 76
= 8 526
imp 1567 76
all 1568
imp 1569 76
imp 1570 1286
imp 537 1571
spec 196 109 447
spec 1572 17 1573
* 6 94
+ 1575 17
= 1576 1265
+ 51 109
= 1578 1265
imp 1579 493
imp 1577 1580
imp 1157 1581
* 150 5
+ 1583 94
= 1584 1293
* 150 1
+ 1586 215
= 1587 1293
imp 1588 186
imp 1585 1589
imp 574 1590
all 1591
= 521 213
imp 1593 76
all 1594
imp 1595 76
* 236 5
+ 1597 109
= 1598 1321
* 236 1
+ 1600 17
= 1601 1321
imp 1602 186
imp 1599 1603
imp 1596 1604
all 1605
all 1606
= 222 1347
= 225 1347
imp 1609 186
imp 1608 1610
imp 220 1611
all 1612
all 1613
all 1614
v n11
= 222 1616
= 225 1616
imp 1618 186
imp 1617 1619
imp 220 1620
all 1621
all 1622
all 1623
all 1624
spec 234 526 447
spec 1625 1 1626
spec 1615 5 1627
spec 1607 94 1628
spec 1592 17 1629
spec 1582 109 1630
mp 155 1631 447
mp 1563 1632 447
mp 1557 1633 447
mp 481 1574 1634
= 521 150
imp 1636 76
all 1637
imp 1638 76
* 6 215
+ 1640 109
= 1641 1265
+ 51 17
= 1643 1265
imp 1644 1570
imp 1642 1645
imp 1639 1646
= 528 236
imp 1648 76
all 1649
imp 1650 76
+ 1583 215
= 1652 1293
+ 1586 94
= 1654 1293
imp 1655 186
imp 1653 1656
imp 1651 1657
all 1658
s 1265
+ 1660 1
= 1661 213
imp 1662 76
all 1663
imp 1664 76
+ 1597 526
= 1666 1321
imp 1667 1603
imp 1665 1668
all 1669
all 1670
spec 1615 94 1627
spec 1671 5 1672
spec 1659 109 1673
spec 1647 17 1674
mp 506 1675 447
mp 1557 1676 447
mp 1563 1677 447
mp 485 1635 1678
mp 1551 447 1679
+ 1555 5
= 1556 1681
+ 1 109
= 1683 42
imp 1684 1551
+ 1 215
= 1686 13
= 215 5
imp 1687 1688
all 1689
spec 46 94 447
spec 1690 5 1691
spec 1685 1555 1692
= 1641 1
= 1265 1
= 1576 1643
= 1 215
refl 109
law 1698
subst 1697 109 17 1679 1699
refl 1562
law 1701
subst 1696 17 109 1700 1702
= 1 1576
subst 1704 1562 526 447 1702
subst 1695 1562 1681 1703 1705
subst 1694 526 1681 1706 447
mp 1682 1693 1707
mp 258 1680 1708
intro 1709
intro 1710
mp 1563 447 447
intro 1712
intro 1713
mp 1565 447 1714
intro 1715
dne 1716
mp 1563 1711 1717
intro 1718
mp 155 447 447
intro 1720
intro 1721
mp 1565 447 1722
intro 1723
dne 1724
mp 155 1719 1725
intro 1726
* 1 94
+ 1728 17
= 1729 1265
imp 1730 76
imp 1117 1731
imp 1732 76
subst 1733 215 175 447 447
mp 1566 1727 1734
intro 1735
mp 1557 447 447
intro 1737
intro 1738
mp 1559 447 1739
intro 1740
dne 1741
mp 1557 1736 1742
intro 1743
mp 506 447 447
intro 1745
intro 1746
mp 1559 447 1747
intro 1748
dne 1749
mp 506 1744 1750
intro 1751
* 1 215
+ 1753 109
= 1754 1265
imp 1755 76
imp 591 1756
imp 1757 76
subst 1758 215 175 447 447
mp 1560 1752 1759
mp 1554 447 1760
intro 1761
gen 1762
mp 1515 1550 1763
intro 1764
dne 1765
intro 1766
intro 1767
gen 1768
gen 1769
gen 1770
gen 1771
gen 1772
gen 1773
mp 270 1512 1774
intro 1775
* 216 17
+ 1777 109
s 1778
+ 1779 1
= 1780 1778
imp 1781 76
all 1782
imp 1783 76
spec 163 222 447
* 216 5
+ 1786 94
+ 1787 1
= 1788 1778
imp 1789 76
all 1790
imp 1791 76
= 1780 1787
imp 1793 76
all 1794
imp 1795 76
* 527 94
+ 1797 215
s 1798
+ 1799 1
* 527 17
+ 1801 109
= 1800 1802
imp 1803 76
all 1804
imp 1805 76
+ 1802 1
= 1807 5
imp 1808 76
all 1809
imp 1810 76
= 1800 5
imp 1812 76
all 1813
imp 1814 76
imp 1811 1815
imp 1806 1816
* 1660 109
+ 1818 526
s 1819
+ 1820 1
= 1821 17
imp 1822 76
all 1823
imp 1824 76
= 1821 5
imp 1826 76
all 1827
imp 1828 76
imp 90 1829
imp 1825 1830
all 1831
s 222
spec 107 1833 447
spec 1832 225 1834
spec 1817 222 1835
+ 1777 216
+ 1837 1
= 1838 1787
imp 1839 76
all 1840
imp 1841 76
= 1780 1837
imp 1843 76
all 1844
imp 1845 76
+ 1797 527
= 1800 1847
imp 1848 76
all 1849
imp 1850 76
+ 1847 1
= 1852 5
imp 1853 76
all 1854
imp 1855 76
imp 1856 1815
imp 1851 1857
+ 221 213
spec 1832 1859 1834
spec 1858 225 1860
+ 1777 213
+ 1862 1
= 1863 1837
imp 1864 76
all 1865
imp 1866 76
= 1780 1862
imp 1868 76
all 1869
imp 1870 76
+ 1797 216
= 1800 1872
imp 1873 76
all 1874
imp 1875 76
+ 1872 1
= 1877 5
imp 1878 76
all 1879
imp 1880 76
imp 1881 1815
imp 1876 1882
+ 221 236
spec 1832 1884 1834
spec 1883 1859 1885
= 1833 1884
= 1779 1
imp 1888 1815
spec 92 1833 447
spec 1889 1884 1890
= 1 1862
addS 221 94
law 1893
refl 1884
law 1895
subst 1892 1884 1833 1894 1896
mp 1887 1891 1897
mp 1871 1886 1898
+ 1777 1
= 1900 1777
imp 1901 76
all 1902
imp 1903 76
+ 1797 1
= 1905 1797
imp 1906 76
all 1907
imp 1908 76
+ 1797 5
= 1877 1910
imp 1911 76
all 1912
imp 1913 76
imp 591 1914
imp 1909 1915
+ 1818 1
= 1917 1818
imp 1918 76
all 1919
imp 1920 76
+ 1818 17
+ 1922 1
+ 1818 5
= 1923 1924
imp 1925 76
all 1926
imp 1927 76
imp 90 1928
imp 1921 1929
all 1930
s 1293
* 1932 215
+ 1933 1
= 1934 94
imp 1935 76
all 1936
imp 1937 76
+ 1933 17
+ 1939 1
= 1940 117
imp 1941 76
all 1942
imp 1943 76
imp 90 1944
imp 1938 1945
all 1946
all 1947
spec 126 221 447
spec 1948 221 1949
spec 1931 236 1950
spec 1916 213 1951
spec 79 221 447
mp 1904 1952 1953
mp 220 1954 447
mp 1867 1899 1955
mp 1846 1861 1956
+ 1786 1
= 1958 1787
imp 1959 76
all 1960
imp 1961 76
= 1838 1786
imp 1963 76
all 1964
imp 1965 76
= 1852 1801
imp 1967 76
all 1968
imp 1969 76
+ 1801 1
= 1971 5
imp 1972 76
all 1973
imp 1974 76
imp 1975 1856
imp 1970 1976
+ 1818 1660
+ 1978 1
= 1979 17
imp 1980 76
all 1981
imp 1982 76
= 1979 5
imp 1984 76
all 1985
imp 1986 76
imp 90 1987
imp 1983 1988
all 1989
spec 107 1859 447
spec 1990 224 1991
spec 1977 225 1992
* 216 150
+ 1994 1
= 1995 1786
imp 1996 76
all 1997
imp 1998 76
= 1838 1994
imp 2000 76
all 2001
imp 2002 76
* 527 236
= 1852 2004
imp 2005 76
all 2006
imp 2007 76
+ 2004 1
= 2009 5
imp 2010 76
all 2011
imp 2012 76
imp 2013 1856
imp 2008 2014
* 213 6
spec 1990 2016 1991
spec 2015 224 2017
= 1859 2016
= 1837 1
imp 2020 1856
spec 92 1859 447
spec 2021 2016 2022
= 1 1994
mulS 213 5
law 2025
refl 2016
law 2027
subst 2024 2016 1859 2026 2028
mp 2019 2023 2029
mp 2003 2018 2030
= 521 216
imp 2032 76
all 2033
imp 2034 76
= 528 527
imp 2036 76
all 2037
imp 2038 76
* 527 5
= 2009 2040
imp 2041 76
all 2042
imp 2043 76
imp 1117 2044
imp 2039 2045
= 1661 1660
imp 2047 76
all 2048
imp 2049 76
* 1660 17
+ 2051 1
* 1660 5
= 2052 2053
imp 2054 76
all 2055
imp 2056 76
imp 90 2057
imp 2050 2058
all 2059
+ 1932 1
= 2061 94
imp 2062 76
all 2063
imp 2064 76
* 1932 17
+ 2066 1
= 2067 130
imp 2068 76
all 2069
imp 2070 76
imp 90 2071
imp 2065 2072
all 2073
all 2074
spec 139 213 447
spec 2075 213 2076
spec 2060 6 2077
spec 2046 1 2078
spec 79 213 447
mp 2035 2079 2080
mp 168 2081 447
mp 1999 2031 2082
mp 1966 1993 2083
= 225 225
spec 1960 17 447
refl 225
law 2087
mp 2085 2086 2088
intro 2089
mp 1962 2084 2090
mp 1842 1957 2091
mp 1796 1836 2092
= 225 222
= 1787 1
imp 2095 1811
spec 92 225 447
spec 2096 222 2097
= 1 1778
refl 222
law 2100
subst 2099 222 215 447 2101
subst 2095 215 222 2102 447
mp 2094 2098 2103
mp 1792 2093 2104
mp 1784 1785 2105
intro 2106
imp 186 76
spec 211 1 447
spec 210 5 2109
mp 2108 2110 447
mp 168 2107 2111
intro 2112
dne 2113
intro 2114
intro 2115
intro 2116
gen 2117
gen 2118
gen 2119
gen 2120
gen 2121
gen 2122
mp 235 1776 2123
intro 2124
imp 323 76
spec 192 1 447
spec 191 5 2127
imp 103 76
= 8 94
imp 2130 76
all 2131
imp 2132 76
imp 2129 2133
spec 188 5 447
spec 2134 1 2135
mp 182 2136 447
mp 186 2128 2137
imp 259 103
spec 92 5 447
spec 2139 1 2140
subst 323 1 5 447 993
mp 86 2141 2142
mp 90 447 2143
intro 2144
mp 2126 2138 2145
intro 2146
gen 2147
gen 2148
mp 212 2125 2149
intro 2150
spec 180 1 447
imp 203 1426
spec 171 0 447
spec 2153 1 2154
mp 203 2155 447
subst 323 1 0 447 993
mp 1425 2156 2157
intro 2158
mp 174 2152 2159
intro 2160
gen 2161
mp 205 2151 2162
intro 2163
= 151 17
imp 2165 76
all 2166
imp 2167 76
spec 163 5 447
= 237 17
imp 2170 76
all 2171
imp 2172 76
imp 90 1117
imp 2173 2174
spec 1166 1 1167
spec 2175 5 2176
imp 260 1117
imp 103 2178
spec 192 5 447
spec 2179 1 2180
mp 90 2181 447
mp 169 2182 447
mp 168 2177 2183
mp 186 2184 447
mp 2168 2169 2185
intro 2186
dne 2187
intro 2188
intro 2189
gen 2190
gen 2191
mp 197 2164 2192
intro 2193
mp 174 2152 447
= 214 94
imp 2196 76
all 2197
imp 2198 76
spec 2197 1 447
+ 213 5
= 2201 1
= 1 115
refl 117
law 2204
subst 2203 117 17 447 2205
subst 295 17 117 2206 635
= 2201 110
subst 358 5 175 447 460
+ 1 94
+ 198 2210
+ 94 175
+ 109 6
= 1 2213
= 2213 1
+ 94 199
+ 109 879
= 2217 1
+ 198 95
+ 198 1085
= 2220 199
= 110 1683
spec 15 94 447
spec 2222 1 2223
refl 2219
law 2225
subst 2221 95 2210 2224 2226
+ 109 199
+ 198 110
= 2228 2229
+ 215 8
+ 5 477
= 2231 2232
all 2233
spec 34 94 447
spec 2234 198 2235
spec 2230 1 2236
subst 2218 2219 2211 2227 2237
= 2213 110
refl 2212
law 2240
subst 2239 175 199 1195 2241
subst 2215 2216 2211 2238 2242
subst 2214 2212 2211 2243 2241
+ 198 94
+ 2245 1
+ 198 109
+ 2247 5
= 2248 1
+ 2247 1
= 2250 2229
spec 908 94 909
spec 2251 1 2252
subst 2249 2219 2211 2227 2253
= 2201 13
spec 2222 198 2223
= 1 1124
= 1124 1
+ 94 0
s 2259
+ 109 0
s 2261
= 2262 175
add0 94
law 2264
refl 2260
law 2266
subst 2263 2259 94 2265 2267
addS 94 0
law 2269
subst 2258 2260 236 2268 2270
refl 1108
law 2272
subst 2257 1108 236 2271 2273
subst 587 1108 2245 2256 2274
refl 237
law 2276
subst 2255 236 2245 2275 2277
subst 2202 2246 2211 2254 2278
subst 2202 2211 2212 2244 2279
subst 2208 175 5 2209 2280
subst 2202 117 17 2207 2281
mp 2170 2200 2282
intro 2283
mp 2199 447 2284
intro 2285
gen 2286
mp 178 2195 2287
intro 2288
dne 2289
mp 2173 447 2290
intro 2291
= 94 95
= 1 2259
add0 17
law 2295
refl 937
law 2297
subst 2294 937 17 2296 2298
subst 2293 0 1 2157 2299
subst 494 25 5 447 2300
mp 37 447 2301
intro 2302
dne 2303
mp 2173 447 2304
intro 2305
mp 174 2292 2306
intro 2307
dne 2308
mp 2173 447 2309
intro 2310
gen 2311
mp 89 447 2312
intro 2313
dne 2314
intro 2315
intro 2316
gen 2317
gen 2318
mp 193 2194 2319
intro 2320
imp 168 76
= 8 150
imp 2323 76
all 2324
imp 2325 76
imp 2322 2326
all 2327
imp 188 2328
all 2329
imp 84 76
= 8 0
imp 2332 76
all 2333
imp 2334 76
imp 2331 2335
all 2336
ind 188
spec 84 1 447
mp 84 447 2339
intro 2340
dne 2341
intro 2342
gen 2343
mp 2337 2338 2344
= 25 236
imp 2346 76
all 2347
imp 2348 76
= 8 213
imp 2350 76
all 2351
imp 2352 76
spec 157 1 447
spec 156 17 2354
imp 489 76
imp 2356 493
spec 2357 1 447
imp 489 506
spec 157 17 447
spec 2359 1 2360
mp 103 2361 447
subst 514 175 5 2209 2362
mp 2173 447 2363
intro 2364
mp 2129 2358 2365
mp 2133 2355 2366
subst 2353 175 5 2209 2367
mp 2349 447 2368
intro 2369
gen 2370
mp 178 2195 2371
intro 2372
dne 2373
mp 2326 447 2374
intro 2375
= 8 236
imp 2377 76
all 2378
imp 2379 76
spec 84 6 447
subst 2380 0 1 2157 2381
mp 2326 447 2382
intro 2383
mp 174 2376 2384
intro 2385
dne 2386
intro 2387
gen 2388
intro 2389
gen 2390
mp 2330 2345 2391
mp 189 2321 2392
intro 2393
= 175 0
imp 2395 76
= 6 175
imp 2397 76
all 2398
imp 2399 76
imp 2396 2400
imp 180 2401
all 2402
= 0 175
imp 2404 76
all 2405
imp 2406 76
imp 325 2407
ind 180
mp 322 447 1073
intro 2410
dne 2411
intro 2412
mp 2408 2409 2413
= 175 175
spec 2398 1 447
refl 175
law 2417
mp 2415 2416 2418
intro 2419
intro 2420
intro 2421
gen 2422
mp 2403 2414 2423
mp 181 2394 2424
intro 2425
mp 168 2177 447
spec 92 1 447
spec 91 5 2428
subst 358 5 1 447 460
mp 323 2429 2430
mp 186 2427 2431
mp 2168 2169 2432
intro 2433
intro 2434
gen 2435
gen 2436
mp 172 2426 2437
intro 2438
nz 1
law 2440
+ 5 175
= 2442 935
+ 1 6
= 2444 1183
= 6 0
imp 2445 2446
+ 1 150
= 2448 13
= 150 5
imp 2449 2450
all 2451
spec 46 175 447
spec 2452 0 2453
spec 2447 5 2454
+ 17 6
= 2456 1
+ 150 5
= 2458 1
= 1 937
refl 935
law 2461
subst 2460 935 5 941 2462
subst 2459 5 935 2463 447
+ 198 13
= 1 2458
+ 888 5
= 2467 1
+ 198 18
= 2469 199
spec 896 1 897
refl 906
law 2472
subst 2470 8 13 2471 2473
spec 904 1 910
subst 2468 906 2465 2474 2475
= 2458 13
refl 7
law 2478
subst 2477 6 879 951 2479
subst 2459 905 2465 2476 2480
subst 2466 7 2465 2481 2479
+ 5 199
+ 17 879
= 2484 1
+ 17 199
= 2486 903
+ 94 8
+ 5 95
= 2488 2489
all 2490
spec 34 5 447
spec 2491 198 2492
spec 2487 1 2493
subst 2485 906 2465 2474 2494
= 2456 25
refl 2442
law 2497
subst 2496 175 199 1195 2498
subst 2457 2483 2465 2495 2499
subst 2457 2465 7 2482 2500
subst 2457 7 935 2464 2501
mp 2443 2455 2502
mp 2395 2441 2503
mp 76 447 2504
intro 2505
gen 2506
mp 161 447 2507
intro 2508
dne 2509
intro 2510
gen 2511
mp 164 2439 2512
intro 2513
spec 1155 1 447
+ 236 5
= 2516 175
= 1 117
refl 25
law 2519
subst 2518 25 5 447 2520
subst 358 5 25 2521 460
= 2516 1
+ 198 42
s 25
s 117
= 1 2526
= 2526 1
+ 42 198
+ 5 94
+ 2530 198
= 2531 1
+ 1 888
= 2483 906
spec 34 1 447
spec 33 198 2535
spec 2534 17 2536
+ 1 893
+ 5 1108
= 2539 8
= 95 2210
spec 15 17 447
spec 2541 198 2542
refl 2538
law 2544
subst 2540 893 888 2543 2545
+ 2530 1
= 2547 2489
spec 23 1 447
spec 22 17 2549
spec 2548 198 2550
subst 2532 2538 2533 2546 2551
subst 2532 2533 2524 2537 2552
s 42
= 1 2531
+ 42 0
s 2556
+ 2530 0
s 2558
= 2559 175
add0 42
law 2561
refl 2557
law 2563
subst 2560 2556 42 2562 2564
addS 42 0
law 2566
subst 2532 2557 2554 2565 2567
refl 2529
law 2569
subst 2555 2529 2554 2568 2570
= 2526 175
spec 2541 1 2542
refl 2525
law 2574
subst 2572 25 42 2573 2575
subst 2528 2554 2529 2571 2576
subst 2528 2529 2524 2553 2577
subst 2527 2525 2524 2578 2575
+ 2245 5
= 2580 1
+ 198 117
= 2582 199
refl 903
law 2584
subst 2583 25 42 2573 2585
= 2246 2219
spec 908 17 909
spec 2587 1 2588
subst 2581 903 2524 2586 2589
= 2516 13
= 1 1108
= 1108 1
= 2260 175
refl 938
law 2595
subst 2594 937 17 2296 2596
addS 17 0
law 2598
subst 2593 938 150 2597 2599
refl 893
law 2601
subst 2592 893 150 2600 2602
subst 510 893 888 2543 2603
refl 151
law 2605
subst 2591 150 888 2604 2606
subst 2523 902 2524 2590 2607
subst 2523 2524 2525 2579 2608
subst 2517 25 5 2522 2609
mp 152 2515 2610
intro 2611
mp 1157 447 2612
intro 2613
gen 2614
mp 89 447 2615
intro 2616
dne 2617
intro 2618
gen 2619
gen 2620
mp 158 2514 2621
intro 2622
spec 112 1 447
+ 95 5
= 2625 18
= 1086 95
= 1085 94
imp 2627 2628
+ 215 17
+ 2630 1
= 2631 8
= 2630 5
imp 2632 2633
all 2634
spec 40 95 447
spec 2635 17 2636
spec 2629 5 2637
+ 1085 17
= 2639 1
+ 1 2530
+ 115 5
= 1 2642
= 2642 1
+ 17 109
+ 2645 5
= 2646 1
+ 5 2210
spec 2491 1 2492
spec 32 94 2649
+ 17 1085
= 2651 25
refl 2489
law 2653
subst 2652 95 2210 2224 2654
+ 2645 1
+ 17 110
= 2656 2657
= 141 2488
all 2659
spec 23 5 447
spec 2660 94 2661
spec 2658 1 2662
subst 2647 2489 2648 2655 2663
subst 2647 2648 2641 2650 2664
= 2642 13
spec 2222 5 2223
refl 141
law 2668
subst 2666 117 2530 2667 2669
subst 2644 2547 2641 2665 2670
subst 2643 141 2641 2671 2669
+ 2210 5
+ 5 109
+ 2674 17
= 2675 1
+ 1 117
+ 5 115
= 2678 8
refl 2677
law 2680
subst 2679 117 2530 2667 2681
+ 2674 1
+ 5 110
= 2683 2684
spec 22 94 2549
spec 2685 5 2686
subst 2676 2677 2641 2682 2687
= 2639 42
refl 2625
law 2690
subst 2689 95 2210 2224 2691
subst 2640 2673 2641 2688 2692
subst 2640 2641 141 2672 2693
subst 2640 141 18 447 2694
mp 2626 2638 2695
mp 96 2624 2696
intro 2697
mp 114 447 2698
intro 2699
gen 2700
mp 144 447 2701
intro 2702
dne 2703
intro 2704
gen 2705
gen 2706
gen 2707
mp 149 2623 2708
intro 2709
* 215 94
+ 2711 1
= 2712 128
imp 2713 76
all 2714
imp 2715 76
* 526 109
+ 2717 1
= 2718 2711
imp 2719 76
all 2720
imp 2721 76
* 5 94
+ 2723 1216
+ 2711 2724
= 2725 128
spec 2720 2724 447
* 17 109
+ 2728 57
+ 2717 2729
= 2730 1728
+ 215 5
+ 526 17
= 1 2733
refl 2732
law 2735
subst 2734 2732 109 447 2736
subst 1697 109 2732 2737 1699
* 2733 5
+ 2728 2739
+ 2717 2740
* 2733 1
= 2741 2742
= 1 1085
refl 95
law 2745
subst 2744 95 17 447 2746
subst 295 17 95 2747 635
= 2741 1
* 94 215
+ 2723 2750
+ 1753 2751
+ 57 2752
* 2732 95
* 2733 1085
= 1 2755
= 2755 1
+ 5 215
* 2758 2210
+ 17 526
* 2760 2674
= 2761 1
+ 57 2723
+ 1753 2750
+ 2763 2764
* 5 17
+ 2766 2728
* 5 526
* 109 526
+ 2768 2769
+ 2767 2770
= 2771 1
+ 2723 2764
+ 57 2773
+ 2728 2770
+ 2766 2775
+ 2766 1
= 2776 2777
+ 2768 1
+ 2728 2779
+ 2728 1
+ 2768 2781
= 2780 2782
+ 2750 8
+ 2750 1
+ 5 2785
= 2784 2786
all 2787
spec 34 2723 447
spec 2788 1753 2789
spec 2783 2750 2790
refl 2774
law 2792
subst 2778 2773 2752 2791 2793
+ 2767 1
+ 2766 2781
= 2795 2796
* 17 94
+ 2798 5
+ 2799 1
+ 2798 8
= 2800 2801
all 2802
spec 23 57 447
spec 2803 2723 2804
spec 2797 2764 2805
subst 2772 2774 2753 2794 2806
* 5 2210
* 215 2210
+ 2808 2809
* 17 2674
* 526 2674
+ 2811 2812
= 2813 1
+ 2763 2809
+ 2767 2812
= 2816 2795
= 2812 1
* 215 1
+ 2819 2711
+ 1280 2717
= 2821 1
+ 1753 2711
+ 2768 2717
= 2824 2779
* 526 1
* 1 526
= 2826 2827
spec 59 215 447
spec 2828 94 2829
refl 2823
law 2831
subst 2825 2711 2750 2830 2832
+ 1 2717
= 2821 2834
spec 2828 1 2829
refl 2820
law 2837
subst 2835 2819 1753 2836 2838
subst 2822 2823 2764 2833 2839
* 526 8
+ 1280 2826
= 2841 2842
* 1265 8
* 1265 1
+ 1308 2845
= 2844 2846
all 2847
spec 67 215 447
spec 2848 1 2849
spec 2843 94 2850
subst 2818 2820 2764 2840 2851
refl 2815
law 2853
subst 2817 2809 2764 2852 2854
+ 1 2812
= 2813 2856
= 2811 1
+ 52 2723
+ 62 2728
+ 1 2728
= 2860 2861
* 1 17
= 63 2863
spec 59 5 447
spec 2864 1 2865
refl 2859
law 2867
subst 2862 52 57 2866 2868
* 94 8
+ 130 282
= 2870 2871
all 2872
spec 67 5 447
spec 2873 1 2874
spec 65 94 2875
subst 2858 2859 2763 2869 2876
refl 2810
law 2878
subst 2857 2808 2763 2877 2879
subst 2814 2815 2765 2855 2880
* 2760 1
+ 63 2826
= 2882 2883
* 117 1
+ 282 52
= 2885 2886
all 2887
spec 73 5 447
spec 2888 215 2889
spec 2884 2210 2890
subst 2762 2810 2765 2881 2891
subst 2762 2765 2753 2807 2892
* 2758 95
* 2760 1085
= 2895 2882
refl 2894
law 2897
subst 2896 95 2210 2224 2898
* 1 1085
= 2755 2900
+ 1 526
= 533 2902
spec 15 215 447
spec 2903 5 2904
refl 2754
law 2906
subst 2901 2732 2758 2905 2907
subst 2757 2894 2759 2899 2908
subst 2757 2759 2753 2893 2909
subst 2756 2754 2753 2910 2907
+ 1753 2723
+ 57 2912
+ 2750 2913
+ 2768 2728
+ 2766 2915
+ 2769 2916
= 2917 1
+ 2750 2912
+ 57 2919
+ 2769 2915
+ 2766 2921
= 2922 2777
= 2921 1
+ 2750 2723
+ 1753 2925
+ 2769 2728
+ 2768 2927
= 2928 2779
+ 2769 1
+ 1 2769
= 2930 2931
spec 15 2750 447
spec 2932 2723 2933
refl 2926
law 2935
subst 2929 2925 2751 2934 2936
+ 2769 2779
+ 2768 2930
= 2938 2939
* 215 1265
+ 2941 8
+ 2941 1
+ 5 2943
= 2942 2944
all 2945
spec 34 2750 447
spec 2946 1753 2947
spec 2940 2723 2948
subst 2924 2926 2752 2937 2949
refl 2920
law 2951
subst 2923 2919 2752 2950 2952
+ 2769 2777
+ 2766 2930
= 2954 2955
spec 2946 57 2947
spec 2956 2912 2957
subst 2918 2920 2753 2953 2958
* 2732 1
+ 2723 2960
+ 2750 2961
+ 2769 2740
= 2963 2930
= 2740 1
+ 57 1753
+ 2723 2966
+ 2766 2768
+ 2728 2968
= 2969 1
+ 2723 1753
+ 57 2971
+ 2728 2768
+ 2766 2973
= 2974 2777
= 2781 2861
spec 15 2723 447
spec 2976 1753 2977
refl 2972
law 2979
subst 2975 2971 2912 2978 2980
+ 2728 2777
= 2982 2796
spec 2788 57 2789
spec 2983 1753 2984
subst 2970 2972 2913 2981 2985
= 2740 2781
= 2739 1
* 2758 1
* 2760 5
= 2990 1
+ 52 2819
+ 62 1280
= 2993 1
+ 57 2819
+ 2766 1280
= 2996 2777
refl 2995
law 2998
subst 2997 2819 1753 2836 2999
+ 1 1280
= 2993 3001
refl 2992
law 3003
subst 3002 52 57 2866 3004
subst 2994 2995 2966 3000 3005
spec 2884 1 2890
subst 2991 2992 2966 3006 3007
= 2739 57
refl 2960
law 3010
subst 3009 2732 2758 2905 3011
subst 2988 2989 2966 3008 3012
refl 2961
law 3014
subst 2987 2960 2966 3013 3015
subst 2965 2967 2913 2986 3016
refl 2962
law 3018
subst 2964 2961 2913 3017 3019
+ 1 2740
= 2741 3021
+ 2711 2961
refl 3023
law 3024
subst 3022 2711 2750 2830 3025
subst 2749 2962 2914 3020 3026
subst 2749 2914 2753 2959 3027
subst 2749 2753 2754 2911 3028
subst 2743 95 17 2748 3029
subst 2731 2732 109 2738 3030
mp 2726 2727 3031
intro 3032
mp 2722 447 3033
intro 3034
gen 3035
mp 98 447 3036
intro 3037
dne 3038
mp 2716 447 3039
intro 3040
gen 3041
mp 113 447 3042
intro 3043
dne 3044
intro 3045
intro 3046
gen 3047
gen 3048
gen 3049
gen 3050
mp 140 2710 3051
intro 3052
+ 215 94
+ 3054 1
= 3055 115
imp 3056 76
all 3057
imp 3058 76
+ 526 109
+ 3060 1
= 3061 3054
imp 3062 76
all 3063
imp 3064 76
+ 3054 8
= 3066 115
spec 3063 8 447
+ 3060 18
= 3069 2210
+ 2733 1
= 3069 3071
= 3069 1
+ 94 215
+ 5 3074
+ 1 3075
+ 2732 95
+ 2733 1085
= 1 3078
= 3078 1
+ 2758 2210
+ 2760 2674
= 3082 1
+ 1 3074
+ 5 3084
spec 32 3074 2649
+ 215 2210
+ 5 3087
+ 526 2674
+ 17 3089
= 3090 25
= 3089 1
+ 1 3054
+ 5 3060
= 3094 8
spec 2903 94 2904
refl 3093
law 3097
subst 3095 3054 3074 3096 3098
+ 526 8
+ 5 533
= 3100 3101
+ 1265 8
+ 1265 1
+ 5 3104
= 3103 3105
all 3106
spec 34 215 447
spec 3107 1 3108
spec 3102 94 3109
subst 3092 3093 3084 3099 3110
refl 3088
law 3112
subst 3091 3087 3084 3111 3113
+ 2760 1
+ 17 533
= 3115 3116
spec 2660 215 2661
spec 3117 2210 3118
subst 3083 3088 3085 3114 3119
subst 3083 3085 3076 3086 3120
+ 2758 95
+ 2760 1085
= 3123 3115
refl 3122
law 3125
subst 3124 95 2210 2224 3126
+ 1 1085
= 3078 3128
refl 3077
law 3130
subst 3129 2732 2758 2905 3131
subst 3080 3122 3081 3127 3132
subst 3080 3081 3076 3121 3133
subst 3079 3077 3076 3134 3131
+ 3074 13
+ 109 526
+ 5 17
+ 3137 3138
= 3139 1
+ 1 2758
+ 94 3141
+ 5 2760
+ 109 3143
= 3144 1
+ 94 2758
+ 1 3146
+ 109 2760
+ 5 3148
= 3149 8
+ 109 25
= 3151 2657
spec 2234 5 2235
spec 3152 215 3153
refl 3147
law 3155
subst 3150 3146 3075 3154 3156
+ 109 8
= 3158 2684
spec 2234 1 2235
spec 3159 2758 3160
subst 3145 3147 3076 3157 3161
+ 215 13
+ 94 3163
+ 526 3138
+ 109 3165
= 3166 110
= 3165 1
+ 1 2732
+ 5 2733
= 3170 8
refl 3169
law 3172
subst 3171 2732 2758 2905 3173
spec 3102 5 3109
subst 3168 3169 3141 3174 3175
refl 3164
law 3177
subst 3167 3163 3141 3176 3178
+ 3137 1
+ 109 533
= 3180 3181
+ 2732 1
= 3183 2231
all 3184
spec 23 94 447
spec 3185 215 3186
spec 3182 13 3187
subst 3140 3164 3142 3179 3188
subst 3140 3142 3076 3162 3189
+ 3074 8
+ 3137 18
= 3192 3180
refl 3191
law 3194
subst 3193 8 13 2471 3195
+ 1 18
= 3069 3197
refl 3066
law 3199
subst 3198 3054 3074 3096 3200
subst 3073 3191 3136 3196 3201
subst 3073 3136 3076 3190 3202
subst 3073 3076 3077 3135 3203
subst 3072 95 17 2748 3204
subst 3070 2732 109 2738 3205
mp 3067 3068 3206
intro 3207
mp 3065 447 3208
intro 3209
gen 3210
mp 98 447 3211
intro 3212
dne 3213
mp 3059 447 3214
intro 3215
gen 3216
mp 113 447 3217
intro 3218
dne 3219
intro 3220
intro 3221
gen 3222
gen 3223
gen 3224
gen 3225
mp 127 3053 3226
intro 3227
= 3158 17
spec 479 8 447
+ 215 18
= 3231 1
= 3231 13
= 1 109
= 1 2630
refl 1085
law 3236
subst 3235 1085 94 447 3237
refl 94
law 3239
subst 3234 94 1085 3238 3240
+ 1 2674
+ 2630 5
= 1 3243
= 3243 1
+ 17 215
+ 3246 5
= 3247 1
+ 5 1683
spec 32 109 2649
+ 17 2732
= 3251 25
= 477 1686
spec 15 109 447
spec 3253 1 3254
refl 2684
law 3256
subst 3252 110 1683 3255 3257
+ 3246 1
+ 17 477
= 3259 3260
spec 2660 109 2661
spec 3261 1 3262
subst 3248 2684 3249 3258 3263
subst 3248 3249 3242 3250 3264
= 3243 13
spec 3253 5 3254
refl 1086
law 3268
subst 3266 1085 2674 3267 3269
subst 3245 2683 3242 3265 3270
subst 3244 1086 3242 3271 3269
+ 109 13
+ 215 3138
= 3274 1
+ 5 2630
= 3276 8
refl 3128
law 3278
subst 3277 1085 2674 3267 3279
all 3102
spec 34 109 447
spec 3281 1 3282
spec 2233 5 3283
subst 3275 3128 3242 3280 3284
= 3231 477
refl 3158
law 3287
subst 3286 8 13 2471 3288
subst 3232 3273 3242 3285 3289
subst 3232 3242 1086 3272 3290
subst 3233 1085 94 3241 3291
subst 3232 95 17 2748 3292
mp 3229 3230 3293
intro 3294
mp 481 447 3295
intro 3296
gen 3297
mp 98 447 3298
intro 3299
dne 3300
mp 1094 447 3301
intro 3302
gen 3303
mp 98 447 3304
intro 3305
dne 3306
intro 3307
intro 3308
gen 3309
gen 3310
gen 3311
mp 108 3228 3312
intro 3313
= 935 1
spec 88 0 447
= 937 1
subst 3317 5 1 447 941
mp 3315 3316 3318
intro 3319
intro 3320
gen 3321
gen 3322
mp 93 3314 3323
intro 3324
spec 82 1 447
spec 3 1 447
mp 3 3326 3327
intro 3328
gen 3329
mp 85 3325 3330
intro 3331
= 1183 1
spec 77 0 447
mp 3333 3334 1187
intro 3335
gen 3336
mp 80 3332 3337
intro 3338
+ 94 17
* 3340 5
= 3341 1
* 1 18
* 5 3340
= 3344 1
+ 2863 57
+ 2723 2766
= 3347 1
+ 63 57
+ 130 2766
+ 130 1
= 3350 3351
spec 59 1 447
spec 58 5 3353
refl 3349
law 3355
subst 3352 57 52 3354 3356
+ 1 2766
= 3347 3358
spec 58 17 3353
refl 3346
law 3361
subst 3359 2863 63 3360 3362
subst 3348 3349 70 3357 3363
* 5 95
+ 2723 52
= 3365 3366
spec 67 1 447
spec 66 17 3368
spec 3367 5 3369
subst 3345 3346 70 3364 3370
* 3340 1
* 1 3340
= 3372 3373
spec 59 18 447
spec 3374 1 3375
subst 3342 3343 70 3371 3376
gen 3377
gen 3378
gen 3379
mp 74 3339 3380
intro 3381
* 17 2442
* 17 175
+ 62 3384
= 3383 3385
imp 65 3386
all 3387
* 5 1183
* 5 0
+ 52 3390
= 3389 3391
ind 65
* 17 935
= 3394 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 3398 3399
* 17 0
= 1 3401
mul0 5
law 3403
refl 3390
law 3405
subst 3402 3390 0 3404 3406
refl 3397
law 3408
subst 3400 0 3390 3407 3409
= 1 3398
add0 52
law 3412
subst 3411 3397 52 3413 3409
subst 3396 3397 3391 3410 3414
= 3394 63
refl 3389
law 3417
subst 3416 1183 1 1187 3418
subst 3395 52 3391 3415 3419
mp 3392 3393 3420
* 94 2456
= 3422 1
* 17 9
s 18
* 94 3425
= 3426 1
+ 61 17
* 94 18
+ 3429 94
= 3430 1
+ 64 17
* 94 17
+ 3433 130
+ 3434 94
= 3435 1
+ 63 17
+ 62 3437
+ 130 94
+ 3433 3439
+ 3433 1
= 3440 3441
* 94 6
= 1 3443
mulS 17 1
law 3445
refl 3384
law 3447
subst 3444 3384 3437 3446 3448
refl 3438
law 3450
subst 3442 3437 3384 3449 3451
+ 3434 1
+ 3433 3351
= 3453 3454
+ 242 5
+ 3456 1
+ 242 8
= 3457 3458
all 3459
spec 23 62 447
spec 3460 63 3461
spec 3455 17 3462
subst 3436 3438 3385 3452 3463
= 3430 2210
refl 3428
law 3466
subst 3465 61 64 447 3467
subst 3431 3432 3385 3464 3468
mulS 17 8
law 3470
subst 3427 3428 3385 3469 3471
= 3422 282
addS 5 1
law 3474
refl 3383
law 3476
subst 3473 2442 9 3475 3477
subst 3423 3424 3385 3472 3478
intro 3479
gen 3480
mp 3388 3421 3481
gen 3482
gen 3483
mp 68 3382 3484
intro 3485
* 5 175
* 175 5
= 3487 3488
imp 58 3489
all 3490
= 884 48
ind 58
= 3390 1
* 0 5
= 1 3495
spec 49 1 447
refl 48
law 3498
subst 3496 48 0 3497 3499
mul0 1
law 3501
subst 3494 0 48 3500 3502
mp 3492 3493 3503
* 17 6
= 3505 1
+ 52 5
+ 62 17
= 3508 1
+ 57 5
* 6 17
= 1 3511
spec 55 1 447
spec 54 5 3513
refl 3488
law 3515
subst 3512 3488 3510 3514 3516
= 3508 42
refl 3507
law 3519
subst 3518 52 57 447 3520
subst 3509 3510 3488 3517 3521
mulS 5 1
law 3523
subst 3506 3507 3488 3522 3524
intro 3525
gen 3526
mp 3491 3504 3527
gen 3528
mp 60 3486 3529
intro 3530
* 6 175
+ 3487 175
= 3532 3533
imp 54 3534
all 3535
* 175 0
+ 884 0
= 3537 3538
ind 54
* 6 0
= 3541 1
+ 3390 0
= 1 3543
add0 884
law 3545
refl 3538
law 3547
subst 3544 3538 884 3546 3548
= 1 3390
refl 884
law 3551
subst 3550 884 0 3502 3552
subst 1425 884 3538 3549 3553
mul0 175
law 3555
subst 3542 0 3538 3554 3556
mp 3539 3540 3557
* 150 6
= 3559 1
+ 51 6
+ 1583 150
= 3562 1
+ 53 6
+ 62 5
+ 3565 150
= 3566 1
+ 53 5
s 3568
+ 3565 17
s 3570
= 3571 1
+ 3507 1
s 3573
+ 3508 5
s 3575
= 3576 1
+ 3507 175
+ 3508 6
= 3579 2444
= 1 3505
refl 3487
law 3582
subst 3581 3487 3507 3524 3583
refl 3578
law 3585
subst 3580 3507 3487 3584 3586
= 1 3579
addS 3507 1
law 3589
subst 3588 3578 3574 3590 3586
subst 3577 3578 3533 3587 3591
= 3571 175
+ 3565 1
+ 3399 5
= 3594 3595
+ 3433 5
+ 3597 1
+ 3441 5
= 3598 3599
all 3600
spec 29 52 447
spec 3601 1 3602
spec 3596 5 3603
refl 3569
law 3605
subst 3593 3568 3573 3604 3606
subst 3572 3574 3533 3592 3607
addS 53 5
law 3609
subst 3567 3569 3533 3608 3610
= 3562 2448
refl 3561
law 3613
subst 3612 51 53 447 3614
subst 3563 3564 3533 3611 3615
mulS 6 1
law 3617
subst 3560 3561 3533 3616 3618
intro 3619
gen 3620
mp 3536 3558 3621
gen 3622
mp 56 3531 3623
intro 3624
* 0 175
= 3626 0
imp 49 3627
all 3628
* 0 0
= 3630 0
ind 49
mul0 0
law 3633
mp 3631 3632 3634
* 0 6
= 3636 1
+ 48 0
+ 3495 0
= 3639 1
add0 48
law 3641
subst 3640 48 0 447 3642
mulS 0 1
law 3644
subst 3637 3638 0 3643 3645
intro 3646
gen 3647
mp 3629 3635 3648
mp 50 3625 3649
intro 3650
= 95 25
imp 3652 1225
= 110 8
imp 3654 1314
all 3655
spec 40 17 447
spec 3656 5 3657
spec 3653 1 3658
= 117 1
= 2530 1
spec 14 5 1177
subst 3661 13 8 3662 447
subst 3660 42 8 3663 2573
mp 36 3659 3664
intro 3665
gen 3666
gen 3667
gen 3668
mp 47 3651 3669
intro 3670
+ 17 175
= 3672 2442
imp 3673 37
imp 38 3674
all 3675
= 935 1183
imp 3677 86
ind 38
subst 3317 1183 1 1187 447
subst 259 935 1 3680 2463
intro 3681
mp 3678 3679 3682
= 2525 9
inj 25 8
law 3685
+ 94 6
= 3687 1
subst 3688 2442 9 3475 447
= 1 3687
addS 17 1
law 3691
refl 3672
law 3693
subst 3690 3672 2525 3692 3694
subst 2528 3672 9 3689 3695
mp 3684 3686 3696
mp 36 447 3697
intro 3698
intro 3699
gen 3700
mp 3676 3683 3701
gen 3702
gen 3703
mp 41 3671 3704
intro 3705
+ 94 18
= 3707 1
+ 3340 5
= 3709 1
+ 3138 1
+ 17 94
+ 3712 1
+ 17 95
= 3713 3714
spec 2660 17 2661
spec 3715 1 3716
= 3709 13
spec 2541 5 2542
refl 19
law 3720
subst 3718 18 3138 3719 3721
subst 3710 3711 31 3717 3722
= 1 3709
+ 3340 1
+ 94 25
= 3725 3726
= 1086 3158
all 3728
spec 23 17 447
spec 3729 5 3730
spec 3727 1 3731
subst 3724 19 20 3732 3721
subst 3708 19 31 3723 3733
gen 3734
gen 3735
gen 3736
mp 35 3706 3737
intro 3738
+ 17 13
+ 117 17
= 1 3741
spec 3729 1 3730
spec 2659 5 3743
refl 26
law 3745
subst 3742 26 3740 3744 3746
= 3707 95
refl 20
law 3749
subst 3748 8 13 2471 3750
subst 3708 3740 26 3747 3751
subst 3710 20 26 3752 3732
gen 3753
gen 3754
gen 3755
mp 30 3739 3756
intro 3757
+ 18 175
+ 17 2442
= 3759 3760
imp 21 3761
all 3762
+ 8 0
+ 5 1183
= 3764 3765
ind 21
+ 18 0
= 3768 1
= 18 25
= 1 935
refl 1183
law 3772
subst 3771 1183 1 1187 3773
refl 8
law 3775
subst 3770 1 1183 3774 3776
add0 8
law 3778
subst 3769 8 3765 3777 3779
mp 3766 3767 3780
+ 3340 6
= 3782 1
s 19
s 3709
= 3785 1
s 20
s 3707
= 3788 1
+ 17 9
+ 94 3425
= 3791 95
= 1 2456
subst 3793 2442 9 3475 2498
refl 3790
law 3795
subst 3792 9 2442 3794 3796
= 1 3791
addS 17 8
law 3799
subst 3798 3790 3787 3800 3796
subst 3789 3790 3760 3797 3801
= 3785 175
refl 3784
law 3804
subst 3803 19 20 447 3805
subst 3786 3787 3760 3802 3806
addS 18 1
law 3808
subst 3783 3784 3760 3807 3809
intro 3810
gen 3811
mp 3763 3781 3812
gen 3813
gen 3814
mp 24 3758 3815
intro 3816
+ 175 5
= 2442 3818
imp 14 3819
all 3820
= 1183 2
ind 14
+ 0 5
= 1 3824
refl 2
law 3826
subst 3825 2 1 3327 3827
subst 3315 1 2 3828 1187
mp 3822 3823 3829
= 3425 1
s 13
+ 6 17
= 1 3833
spec 11 1 447
spec 10 5 3835
refl 3818
law 3837
subst 3834 3818 3832 3836 3838
= 3425 175
refl 9
law 3841
subst 3840 8 13 447 3842
subst 3831 3832 3818 3839 3843
subst 2457 9 3818 3844 3475
intro 3845
gen 3846
mp 3821 3830 3847
gen 3848
mp 16 3817 3849
intro 3850
+ 6 175
s 2442
= 3852 3853
imp 10 3854
all 3855
+ 175 0
= 3857 1184
ind 10
+ 6 0
= 3860 1
subst 2397 1 1183 3774 2418
add0 175
law 3863
subst 3861 175 1184 3862 3864
mp 3858 3859 3865
+ 150 6
= 3867 1
s 7
s 2458
= 3870 1
s 9
s 3425
= 3873 175
refl 3872
law 3875
subst 3874 9 2442 3794 3876
= 3870 175
refl 3869
law 3879
subst 3878 7 9 447 3880
subst 3871 3872 3853 3877 3881
addS 6 1
law 3883
subst 3868 3869 3853 3882 3884
intro 3885
gen 3886
mp 3856 3866 3887
gen 3888
mp 12 3851 3889
intro 3890
+ 0 175
= 3892 175
imp 3 3893
all 3894
+ 0 0
= 3896 0
ind 3
add0 0
law 3899
mp 3897 3898 3900
+ 0 6
= 3902 1
s 2
s 3824
= 3905 175
refl 3904
law 3907
subst 3906 2 1 447 3908
addS 0 1
law 3910
subst 3903 3904 175 3909 3911
intro 3912
gen 3913
mp 3895 3901 3914
mp 4 3891 3915"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (((((0 = 0) → (n1 = n0)) → ((((((0 = 0) → False) → ((0 = n0) → (n1 = 0))) → ((((0 = 0) → False) → (((0 = n0) → False) → (n1 = 0))) → False)) → False) → False)) → False) → (n1 = n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((((n1 = 0) → False) → ((n1 = n0) → (n2 = 0))) → ((((n1 = 0) → False) → (((n1 = n0) → False) → (n2 = n1))) → False)) → False) → False)) → False) → (((((n1 = 0) → (n3 = n0)) → ((((((n1 = 0) → False) → ((n1 = n0) → (n3 = 0))) → ((((n1 = 0) → False) → (((n1 = n0) → False) → (n3 = n1))) → False)) → False) → False)) → False) → (n2 = n3))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ n0)) = 0) → (n1 = (Nat.succ 0))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ n0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) * n2) + n1) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n2 = n0) → (n3 = n1)) → ((((((n2 = n0) → False) → ((n2 = n1) → (n3 = n0))) → ((((n2 = n0) → False) → (((n2 = n1) → False) → (n3 = n2))) → False)) → False) → False)) → False) → ((((((Nat.succ n2) = (Nat.succ n0)) → (n4 = (Nat.succ n1))) → (((((((Nat.succ n2) = (Nat.succ n0)) → False) → (((Nat.succ n2) = (Nat.succ n1)) → (n4 = (Nat.succ n0)))) → (((((Nat.succ n2) = (Nat.succ n0)) → False) → ((((Nat.succ n2) = (Nat.succ n1)) → False) → (n4 = (Nat.succ n2)))) → False)) → False) → False)) → False) → (n4 = (Nat.succ n3))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((((0 = 0) → (n1 = n0)) ∧ ((((0 = 0) → False) → ((0 = n0) → (n1 = 0))) ∧ (((0 = 0) → False) → (((0 = n0) → False) → (n1 = 0))))) → (n1 = n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((((n1 = 0) → False) → ((n1 = n0) → (n2 = 0))) ∧ (((n1 = 0) → False) → (((n1 = n0) → False) → (n2 = n1))))) → ((((n1 = 0) → (n3 = n0)) ∧ ((((n1 = 0) → False) → ((n1 = n0) → (n3 = 0))) ∧ (((n1 = 0) → False) → (((n1 = n0) → False) → (n3 = n1))))) → (n2 = n3))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ n0)) = 0) → (n1 = (Nat.succ 0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ n0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ n0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) * n2) + n1) = (Nat.succ 0)))))) → (n1 = (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n2 = n0) → (n3 = n1)) ∧ ((((n2 = n0) → False) → ((n2 = n1) → (n3 = n0))) ∧ (((n2 = n0) → False) → (((n2 = n1) → False) → (n3 = n2))))) → (((((Nat.succ n2) = (Nat.succ n0)) → (n4 = (Nat.succ n1))) ∧ (((((Nat.succ n2) = (Nat.succ n0)) → False) → (((Nat.succ n2) = (Nat.succ n1)) → (n4 = (Nat.succ n0)))) ∧ ((((Nat.succ n2) = (Nat.succ n0)) → False) → ((((Nat.succ n2) = (Nat.succ n1)) → False) → (n4 = (Nat.succ n2)))))) → (n4 = (Nat.succ n3)))))))))) :=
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
