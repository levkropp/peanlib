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
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
= 3 26
imp 82 10
all 83
imp 84 10
v n13
* 1 86
s 87
= 25 88
imp 89 10
all 90
imp 91 10
v n14
* 2 88
+ 94 14
= 93 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 92 100
imp 101 10
v n11
* 1 103
s 104
= 32 105
imp 106 10
all 107
imp 108 10
v n12
* 2 105
+ 111 6
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
+ 6 14
s 120
+ 121 2
s 1
* 123 103
s 124
= 122 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 120
= 110 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
imp 119 138
imp 102 139
imp 85 140
all 141
all 142
all 143
v n9
* 1 145
s 146
= 25 147
imp 148 10
all 149
imp 150 10
v n10
* 2 147
+ 153 14
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 151 159
imp 160 10
* 1 33
s 162
= 32 163
imp 164 10
all 165
imp 166 10
* 2 163
+ 168 6
= 40 169
imp 170 10
all 171
imp 172 10
imp 173 10
imp 167 174
imp 175 10
* 123 33
s 177
= 122 178
imp 179 10
all 180
imp 181 10
* 2 178
+ 183 120
= 40 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 182 189
imp 190 10
imp 176 191
imp 161 192
imp 85 193
all 194
all 195
all 196
z
s 198
+ 199 2
* 199 40
s 201
= 200 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 198
= 145 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
* 199 4
s 216
= 200 217
imp 218 10
all 219
imp 220 10
v n5
* 2 217
+ 223 198
= 222 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 221 229
imp 230 10
= 32 147
imp 232 10
all 233
imp 234 10
+ 153 6
= 152 236
imp 237 10
all 238
imp 239 10
imp 240 10
imp 235 241
imp 242 10
= 14 4
+ 2 0
= 6 245
imp 244 246
imp 244 10
= 6 2
imp 248 249
imp 250 10
imp 247 251
imp 252 10
imp 243 253
imp 102 254
imp 85 255
all 256
all 257
all 258
+ 0 2
= 260 26
imp 261 10
all 262
imp 263 10
= 25 163
imp 265 10
all 266
imp 267 10
+ 168 14
= 40 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 268 274
imp 275 10
= 260 222
imp 277 10
all 278
imp 279 10
= 2 6
imp 280 281
s 222
+ 283 2
= 284 0
imp 285 10
all 286
imp 287 10
+ 6 0
= 2 289
imp 288 290
imp 291 10
imp 282 292
imp 293 10
imp 119 294
imp 276 295
imp 264 296
all 297
all 298
all 299
imp 259 300
imp 231 301
imp 215 302
imp 197 303
imp 144 304
all 305
all 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
all 315
= 3 4
imp 317 10
all 318
imp 319 10
* 1 222
s 321
= 32 322
imp 323 10
all 324
imp 325 10
* 2 322
+ 327 6
= 26 328
imp 329 10
all 330
imp 331 10
imp 332 10
imp 326 333
imp 334 10
* 123 222
s 336
= 122 337
imp 338 10
all 339
imp 340 10
* 2 337
+ 342 120
= 26 343
imp 344 10
all 345
imp 346 10
imp 347 10
imp 341 348
imp 349 10
imp 335 350
imp 276 351
imp 320 352
all 353
all 354
all 355
* 199 14
s 357
= 200 358
imp 359 10
all 360
imp 361 10
* 2 358
+ 363 198
= 0 364
imp 365 10
all 366
imp 367 10
imp 368 10
imp 362 369
imp 370 10
= 32 14
imp 372 10
all 373
imp 374 10
* 31 222
s 376
= 200 377
imp 378 10
all 379
imp 380 10
* 2 377
+ 382 198
= 26 383
imp 384 10
all 385
imp 386 10
imp 387 10
imp 381 388
imp 389 10
imp 375 390
all 391
+ 14 2
= 393 0
imp 394 10
all 395
imp 396 10
* 24 4
s 398
= 32 399
imp 400 10
all 401
imp 402 10
* 2 399
+ 404 6
= 222 405
imp 406 10
all 407
imp 408 10
imp 409 10
imp 403 410
imp 411 10
= 2 198
imp 412 413
imp 397 414
all 415
all 416
imp 392 417
imp 371 418
imp 356 419
all 420
all 421
all 422
all 423
all 424
imp 425 10
imp 316 426
imp 427 10
imp 428 10
imp 81 429
imp 430 10"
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
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 665 512
imp 717 89
all 718
imp 719 89
v n13
* 283 721
s 722
= 169 723
imp 724 89
all 725
imp 726 89
v n14
* 1 723
+ 729 17
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
v n11
* 283 738
s 739
= 7 740
imp 741 89
all 742
imp 743 89
v n12
* 1 740
+ 746 5
= 745 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 744 752
imp 753 89
+ 5 17
s 755
+ 756 1
s 283
* 758 738
s 759
= 757 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 755
= 745 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
imp 754 773
imp 737 774
imp 720 775
all 776
all 777
all 778
v n9
* 283 780
s 781
= 169 782
imp 783 89
all 784
imp 785 89
v n10
* 1 782
+ 788 17
= 787 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 786 794
imp 795 89
* 283 519
s 797
= 7 798
imp 799 89
all 800
imp 801 89
* 1 798
+ 803 5
= 690 804
imp 805 89
all 806
imp 807 89
imp 808 89
imp 802 809
imp 810 89
* 758 519
s 812
= 757 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 755
= 690 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
imp 811 826
imp 796 827
imp 720 828
all 829
all 830
all 831
* 51 690
s 833
= 216 834
imp 835 89
all 836
imp 837 89
* 1 834
+ 839 0
= 780 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 838 845
imp 846 89
* 51 127
s 848
= 216 849
imp 850 89
all 851
imp 852 89
* 1 849
+ 854 0
= 364 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 853 860
imp 861 89
= 7 782
imp 863 89
all 864
imp 865 89
+ 788 5
= 787 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 866 872
imp 873 89
= 17 127
+ 1 112
= 5 876
imp 875 877
imp 875 89
imp 879 104
imp 880 89
imp 878 881
imp 882 89
imp 874 883
imp 737 884
imp 720 885
all 886
all 887
all 888
= 113 512
imp 890 89
all 891
imp 892 89
= 169 798
imp 894 89
all 895
imp 896 89
+ 803 17
= 690 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
= 113 364
imp 906 89
all 907
imp 908 89
= 1 5
imp 909 910
+ 563 1
= 912 112
imp 913 89
all 914
imp 915 89
+ 5 112
= 1 917
imp 916 918
imp 919 89
imp 911 920
imp 921 89
imp 754 922
imp 905 923
imp 893 924
all 925
all 926
all 927
imp 889 928
imp 862 929
imp 847 930
imp 832 931
imp 779 932
all 933
all 934
all 935
all 936
all 937
all 938
all 939
all 940
all 941
all 942
all 943
= 665 127
imp 945 89
all 946
imp 947 89
= 7 384
imp 949 89
all 950
imp 951 89
* 1 384
+ 953 5
= 512 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
* 758 364
s 962
= 757 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 755
= 512 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
imp 961 976
imp 905 977
imp 948 978
all 979
all 980
all 981
* 51 17
s 983
= 216 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 0
= 112 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
* 6 364
s 998
= 216 999
imp 1000 89
all 1001
imp 1002 89
* 1 999
+ 1004 0
= 512 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1003 1010
imp 1011 89
imp 379 1012
all 1013
= 364 643
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 641 1019
imp 1020 89
imp 1021 191
imp 375 1022
all 1023
all 1024
imp 1014 1025
imp 997 1026
imp 982 1027
all 1028
all 1029
all 1030
all 1031
all 1032
imp 1033 89
imp 944 1034
imp 1035 89
hyp
mp 716 1037 1037
= 169 813
imp 1039 89
all 1040
imp 1041 89
+ 818 17
= 690 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
= 7 760
imp 1051 89
all 1052
imp 1053 89
+ 765 5
= 745 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1054 1060
imp 1061 89
= 665 364
imp 1063 89
all 1064
imp 1065 89
imp 1066 910
= 912 283
imp 1068 89
all 1069
imp 1070 89
imp 1071 918
imp 1072 89
imp 1067 1073
imp 1074 89
imp 1062 1075
imp 1050 1076
imp 720 1077
all 1078
all 1079
imp 927 1080
all 1081
= 2 364
imp 1083 89
all 1084
imp 1085 89
* 51 512
s 1087
= 169 1088
imp 1089 89
all 1090
imp 1091 89
* 1 1088
+ 1093 17
= 519 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1092 1099
imp 1100 89
* 51 787
s 1102
= 7 1103
imp 1104 89
all 1105
imp 1106 89
* 1 1103
+ 1108 5
= 738 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1107 1114
imp 1115 89
= 2 127
imp 1117 89
all 1118
imp 1119 89
imp 1120 910
= 562 0
imp 1122 89
all 1123
imp 1124 89
= 1 755
imp 1125 1126
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1116 1130
imp 1101 1131
imp 1086 1132
all 1133
all 1134
ind 927
= 5 0
= 1 17
refl 5
law 1139
subst 1138 5 0 1037 1140
subst 104 0 5 1141 1037
intro 1142
mp 1121 1037 1143
= 562 127
imp 1145 89
all 1146
imp 1147 89
spec 181 112 1037
= 912 0
imp 1150 89
all 1151
imp 1152 89
= 912 5
imp 1154 89
all 1155
imp 1156 89
imp 97 1157
imp 1153 1158
s 512
+ 1160 1
= 1161 17
imp 1162 89
all 1163
imp 1164 89
= 1161 5
imp 1166 89
all 1167
imp 1168 89
imp 108 1169
imp 1165 1170
all 1171
spec 125 283 1037
spec 1172 0 1173
spec 1159 112 1174
mp 1125 1175 1037
spec 97 112 1037
mp 1120 1176 1177
mp 1148 1149 1178
intro 1179
dne 1180
intro 1181
mp 1127 1144 1182
intro 1183
intro 1184
= 216 1103
imp 1186 89
all 1187
imp 1188 89
+ 1108 0
= 738 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1189 1195
imp 1196 89
* 51 738
s 1198
= 169 1199
imp 1200 89
all 1201
imp 1202 89
* 1 1199
+ 1204 17
= 745 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1203 1210
imp 1211 89
= 7 1199
imp 1213 89
all 1214
imp 1215 89
+ 1204 5
= 745 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1216 1222
imp 1223 89
imp 1224 104
imp 1212 1225
* 51 745
s 1227
= 169 1228
imp 1229 89
all 1230
imp 1231 89
* 1 1228
+ 1233 17
= 721 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1232 1239
imp 1240 89
= 7 1228
imp 1242 89
all 1243
imp 1244 89
+ 1233 5
= 721 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1245 1251
imp 1252 89
imp 1253 104
imp 1241 1254
all 1255
= 7 723
imp 1257 89
all 1258
imp 1259 89
+ 729 5
= 728 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
imp 1268 104
imp 737 1269
all 1270
all 1271
v n15
= 1273 462
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 460 1278
imp 1279 89
= 1273 617
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 616 1285
imp 1286 89
imp 1287 104
imp 1280 1288
all 1289
all 1290
all 1291
spec 630 787 1037
spec 1292 780 1293
spec 1272 0 1294
spec 1256 1 1295
spec 1226 0 1296
mp 1116 1297 1037
mp 1197 1298 1037
mp 191 1185 1299
intro 1300
= 216 1088
imp 1302 89
all 1303
imp 1304 89
+ 1093 0
= 519 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
* 51 519
s 1314
= 665 1315
imp 1316 89
all 1317
imp 1318 89
* 1 1315
+ 1320 112
= 690 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1319 1326
imp 1327 89
= 7 1315
imp 1329 89
all 1330
imp 1331 89
+ 1320 5
= 690 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
= 17 1
imp 1340 1341
imp 1328 1342
= 169 834
imp 1344 89
all 1345
imp 1346 89
+ 839 17
= 780 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1347 1353
imp 1354 89
= 7 834
imp 1356 89
all 1357
imp 1358 89
+ 839 5
= 780 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1359 1365
imp 1366 89
imp 1367 104
imp 1355 1368
all 1369
imp 874 104
imp 796 1371
all 1372
all 1373
= 738 462
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 460 1379
imp 1380 89
= 738 617
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 616 1386
imp 1387 89
imp 1388 104
imp 1381 1389
all 1390
all 1391
all 1392
spec 630 512 1037
spec 1393 364 1394
spec 1374 0 1395
spec 1370 5 1396
spec 1343 0 1397
mp 1101 1398 1037
mp 1313 1399 1037
mp 1137 1301 1400
intro 1401
intro 1402
intro 1403
gen 1404
gen 1405
mp 1135 1136 1406
* 561 728
s 1408
= 7 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 5
= 1273 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 89
all 1423
* 168 1273
s 1425
= 7 1426
imp 1427 89
all 1428
imp 1429 89
v n16
* 1 1426
+ 1432 5
= 1431 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1430 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
v n17
= 1444 318
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 307 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
all 1454
spec 335 721 1037
spec 1455 745 1456
spec 1443 17 1457
= 562 512
imp 1459 89
all 1460
imp 1461 89
= 5 17
imp 1462 1463
= 1161 561
imp 1465 89
all 1466
imp 1467 89
+ 17 127
= 5 1469
imp 1468 1470
imp 1471 89
imp 1464 1472
imp 1473 89
* 563 738
s 1475
= 7 1476
imp 1477 89
all 1478
imp 1479 89
* 1 1476
+ 1481 5
= 745 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1480 1487
imp 1488 89
imp 1489 89
all 1490
* 168 745
s 1492
= 7 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 5
= 721 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
= 728 318
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 307 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
all 1519
spec 335 787 1037
spec 1520 780 1521
spec 1509 112 1522
= 912 519
imp 1524 89
all 1525
imp 1526 89
= 17 112
imp 1527 1528
s 519
+ 1530 1
= 1531 563
imp 1532 89
all 1533
imp 1534 89
+ 112 364
= 17 1536
imp 1535 1537
imp 1538 89
imp 1529 1539
imp 1540 89
* 1160 728
s 1542
= 7 1543
imp 1544 89
all 1545
imp 1546 89
* 1 1543
+ 1548 5
= 1273 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1547 1554
imp 1555 89
imp 1556 89
all 1557
spec 1443 127 1457
= 1161 690
imp 1560 89
all 1561
imp 1562 89
= 112 127
imp 1563 1564
s 690
+ 1566 1
= 1567 1160
imp 1568 89
all 1569
imp 1570 89
+ 127 512
= 112 1572
imp 1571 1573
imp 1574 89
imp 1565 1575
imp 1576 89
* 1530 738
s 1578
= 7 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 5
= 745 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
imp 1592 89
all 1593
spec 1509 364 1522
= 1531 780
imp 1596 89
all 1597
imp 1598 89
= 127 364
imp 1599 1600
s 780
+ 1602 1
= 1603 1530
imp 1604 89
all 1605
imp 1606 89
+ 364 519
= 127 1608
imp 1607 1609
imp 1610 89
imp 1601 1611
imp 1612 89
+ 519 1
= 1614 780
imp 1615 89
all 1616
imp 1617 89
imp 1618 104
= 1603 519
imp 1620 89
all 1621
imp 1622 89
+ 1 519
= 5 1624
imp 1623 1625
imp 1626 89
imp 1619 1627
imp 1628 89
= 512 690
+ 17 519
= 112 1631
imp 1630 1632
imp 1630 89
= 112 17
imp 1634 1635
imp 1636 89
imp 1633 1637
imp 1638 89
= 364 42
= 127 917
= 1 512
= 1 364
refl 127
law 1644
subst 1643 127 917 1037 1645
= 1469 1
refl 364
law 1648
subst 1642 364 42 1037 1649
+ 1 127
= 1651 917
subst 1138 5 1 1037 1140
= 8 917
= 1 127
refl 112
law 1656
subst 1655 112 17 1037 1657
refl 42
law 1659
subst 1654 17 112 1658 1660
subst 1652 1 5 1653 1661
subst 1647 42 364 1650 1662
subst 1642 917 127 1646 1663
intro 1664
= 1567 5
imp 1666 89
all 1667
imp 1668 89
= 519 1
imp 1670 89
imp 1669 1671
spec 189 512 1037
spec 1672 690 1673
mp 1599 1674 1037
mp 1634 1037 1675
mp 1635 1665 1676
intro 1677
= 1614 1530
imp 1679 89
all 1680
imp 1681 89
+ 690 1
= 1683 1566
imp 1684 89
all 1685
imp 1686 89
= 1683 5
imp 1688 89
all 1689
imp 1690 89
imp 1669 1691
imp 1687 1692
+ 780 1
= 1694 17
imp 1695 89
all 1696
imp 1697 89
= 1694 5
imp 1699 89
all 1700
imp 1701 89
imp 108 1702
imp 1698 1703
all 1704
spec 125 512 1037
spec 1705 1160 1706
spec 1693 690 1707
spec 102 512 1037
mp 1682 1708 1709
mp 1599 1710 1037
mp 1618 1037 1711
mp 104 1678 1712
intro 1713
mp 1601 1037 1714
+ 512 690
= 1 1716
+ 1 690
= 1469 1718
+ 917 690
= 1651 1720
subst 1138 5 1624 1037 1140
+ 5 690
+ 1723 1
= 1724 1720
+ 1723 112
= 1726 1
+ 1 1631
+ 42 519
= 1 1720
+ 917 1
+ 5 113
= 1731 1732
spec 23 1 1037
spec 22 17 1734
spec 1733 519 1735
refl 1729
law 1737
subst 1730 1729 1728 1736 1738
+ 519 17
+ 1 1740
+ 690 112
+ 5 1742
= 1743 8
= 1683 1718
spec 15 519 1037
spec 1745 17 1746
refl 1741
law 1748
subst 1744 1740 1631 1747 1749
+ 5 1683
= 1724 1751
spec 22 519 1734
spec 1752 17 1753
subst 1727 1741 1728 1750 1754
subst 1727 1728 1729 1739 1755
subst 1725 17 112 1658 1756
subst 1721 1624 5 1722 1757
subst 1719 42 364 1650 1758
subst 1717 917 127 1646 1759
intro 1760
mp 1634 1037 1037
mp 1635 1761 1762
intro 1763
= 690 512
imp 1765 89
= 1694 519
imp 1767 89
all 1768
imp 1769 89
+ 787 1
= 1771 5
imp 1772 89
all 1773
imp 1774 89
= 780 1
imp 1776 89
s 787
+ 1778 1
= 1779 5
imp 1780 89
all 1781
imp 1782 89
imp 1777 1783
imp 1775 1784
spec 210 690 1037
spec 1785 512 1786
= 1779 6
imp 1788 89
all 1789
imp 1790 89
imp 1791 1775
spec 252 690 1037
spec 1792 512 1793
mp 1607 1794 1037
mp 1770 1787 1795
= 1 780
refl 690
law 1798
subst 1797 690 512 1037 1799
mp 1630 1037 1800
intro 1801
mp 1766 1796 1802
mp 1623 1037 1803
mp 1625 1764 1804
mp 1609 1037 1805
intro 1806
= 8 1720
subst 1655 112 1631 1037 1657
subst 1808 1631 112 1809 1739
subst 1721 1 5 1653 1810
subst 1719 42 364 1650 1811
subst 1717 917 127 1646 1812
intro 1813
mp 1630 1037 1037
mp 1632 1814 1815
intro 1816
imp 1670 1691
spec 110 512 1037
spec 1818 690 1819
mp 1630 1820 1037
mp 1618 1037 1821
mp 104 1817 1822
mp 1609 1037 1823
intro 1824
mp 1634 1807 1825
intro 1826
dne 1827
intro 1828
mp 1610 1715 1829
intro 1830
intro 1831
s 1469
+ 1833 1
s 1530
* 1835 1273
s 1836
= 1834 1837
imp 1838 89
all 1839
imp 1840 89
* 1 1837
+ 1842 1469
= 1431 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1841 1848
imp 1849 89
= 912 1837
imp 1851 89
all 1852
imp 1853 89
+ 1842 364
= 1431 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1854 1860
imp 1861 89
s 1566
* 1863 1431
s 1864
= 1161 1865
imp 1866 89
all 1867
imp 1868 89
* 1 1865
+ 1870 512
= 1444 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1869 1876
imp 1877 89
= 7 1865
imp 1879 89
all 1880
imp 1881 89
+ 1870 5
= 1444 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
= 364 1
imp 1890 1891
imp 1878 1892
s 1602
* 1894 1444
s 1895
= 169 1896
imp 1897 89
all 1898
imp 1899 89
v n18
* 1 1896
+ 1902 17
= 1901 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1900 1908
imp 1909 89
= 7 1896
imp 1911 89
all 1912
imp 1913 89
+ 1902 5
= 1901 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1914 1920
imp 1921 89
imp 1922 104
imp 1910 1923
all 1924
* 283 1901
s 1926
= 169 1927
imp 1928 89
all 1929
imp 1930 89
v n19
* 1 1927
+ 1933 17
= 1932 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1931 1939
imp 1940 89
= 7 1927
imp 1942 89
all 1943
imp 1944 89
+ 1933 5
= 1932 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1945 1951
imp 1952 89
imp 1953 104
imp 1941 1954
all 1955
all 1956
v n20
= 1958 462
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 460 1963
imp 1964 89
= 1958 617
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 616 1970
imp 1971 89
imp 1972 104
imp 1965 1973
all 1974
all 1975
all 1976
spec 630 1273 1037
spec 1977 728 1978
spec 1957 1160 1979
spec 1925 127 1980
spec 1893 917 1981
mp 1862 1982 1037
* 1530 1273
s 1984
= 169 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 17
= 1431 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
* 1530 1444
s 1999
= 562 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 127
= 1901 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
= 1531 787
imp 2014 89
all 2015
imp 2016 89
= 1567 738
imp 2018 89
all 2019
imp 2020 89
* 1566 1901
s 2022
= 912 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 364
= 1932 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
* 1566 1431
s 2037
= 7 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 5
= 1444 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
+ 5 364
s 2052
+ 2053 1
= 2054 1865
imp 2055 89
all 2056
imp 2057 89
+ 1870 2052
= 1444 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2058 2064
imp 2065 89
imp 2051 2066
imp 2036 2067
imp 2021 2068
= 1603 745
imp 2070 89
all 2071
imp 2072 89
* 1602 1932
s 2074
= 169 2075
imp 2076 89
all 2077
imp 2078 89
* 1 2075
+ 2080 17
= 1958 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2079 2086
imp 2087 89
* 1602 1444
s 2089
= 7 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 5
= 1901 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
= 757 1896
imp 2104 89
all 2105
imp 2106 89
+ 1902 755
= 1901 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2107 2113
imp 2114 89
imp 2103 2115
imp 2088 2116
imp 2073 2117
all 2118
= 665 721
imp 2120 89
all 2121
imp 2122 89
* 283 1958
s 2124
= 169 2125
imp 2126 89
all 2127
imp 2128 89
v n21
* 1 2125
+ 2131 17
= 2130 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2129 2137
imp 2138 89
* 758 1901
s 2140
= 757 2141
imp 2142 89
all 2143
imp 2144 89
* 1 2141
+ 2146 755
= 1932 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2145 2152
imp 2153 89
imp 1953 2154
imp 2139 2155
imp 2123 2156
all 2157
all 2158
spec 2159 512 1037
spec 2119 112 2160
spec 2069 5 2161
mp 2017 2162 1037
mp 2013 2163 1037
mp 1998 2164 1037
mp 1850 1983 2165
mp 1641 1832 2166
intro 2167
s 917
+ 2169 1
* 1835 738
s 2171
= 2170 2172
imp 2173 89
all 2174
imp 2175 89
* 1 2172
+ 2177 917
= 745 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2176 2183
imp 2184 89
= 1161 2172
imp 2186 89
all 2187
imp 2188 89
+ 2177 512
= 745 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2189 2195
imp 2196 89
* 1863 745
s 2198
= 1531 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 519
= 721 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
= 7 2199
imp 2213 89
all 2214
imp 2215 89
+ 2204 5
= 721 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2216 2222
imp 2223 89
= 512 1
imp 2224 2225
imp 2212 2226
* 1894 721
s 2228
= 169 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 17
= 728 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
= 7 2229
imp 2243 89
all 2244
imp 2245 89
+ 2234 5
= 728 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2246 2252
imp 2253 89
imp 2254 104
imp 2242 2255
all 2256
* 283 728
s 2258
= 169 2259
imp 2260 89
all 2261
imp 2262 89
* 1 2259
+ 2264 17
= 1273 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
= 7 2259
imp 2273 89
all 2274
imp 2275 89
+ 2264 5
= 1273 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2276 2282
imp 2283 89
imp 2284 104
imp 2272 2285
all 2286
all 2287
= 1431 462
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 460 2293
imp 2294 89
= 1431 617
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 616 2300
imp 2301 89
imp 2302 104
imp 2295 2303
all 2304
all 2305
all 2306
spec 630 738 1037
spec 2307 787 2308
spec 2288 1160 2309
spec 2257 364 2310
spec 2227 42 2311
mp 2197 2312 1037
* 1530 721
s 2314
= 665 2315
imp 2316 89
all 2317
imp 2318 89
* 1 2315
+ 2320 112
= 728 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2319 2326
imp 2327 89
* 1566 728
s 2329
= 562 2330
imp 2331 89
all 2332
imp 2333 89
* 1 2330
+ 2335 127
= 1273 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2334 2341
imp 2342 89
* 1566 745
s 2344
= 7 2345
imp 2346 89
all 2347
imp 2348 89
* 1 2345
+ 2350 5
= 721 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
+ 5 127
s 2359
+ 2360 1
= 2361 2199
imp 2362 89
all 2363
imp 2364 89
+ 2204 2359
= 721 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2365 2371
imp 2372 89
imp 2358 2373
imp 2343 2374
imp 2021 2375
* 1602 1273
s 2377
= 169 2378
imp 2379 89
all 2380
imp 2381 89
* 1 2378
+ 2383 17
= 1431 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2382 2389
imp 2390 89
* 1602 721
s 2392
= 7 2393
imp 2394 89
all 2395
imp 2396 89
* 1 2393
+ 2398 5
= 728 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2397 2404
imp 2405 89
= 757 2229
imp 2407 89
all 2408
imp 2409 89
+ 2234 755
= 728 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 2406 2418
imp 2391 2419
imp 2073 2420
all 2421
* 283 1431
s 2423
= 169 2424
imp 2425 89
all 2426
imp 2427 89
* 1 2424
+ 2429 17
= 1444 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2428 2435
imp 2436 89
* 758 728
s 2438
= 757 2439
imp 2440 89
all 2441
imp 2442 89
* 1 2439
+ 2444 755
= 1273 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2443 2450
imp 2451 89
imp 2284 2452
imp 2437 2453
imp 2123 2454
all 2455
all 2456
spec 2457 512 1037
spec 2422 17 2458
spec 2376 1 2459
mp 2017 2460 1037
mp 2328 2461 1037
mp 1592 2462 1037
mp 2185 2313 2463
mp 1640 2168 2464
intro 2465
mp 1636 1037 1037
intro 2467
intro 2468
mp 1638 1037 2469
intro 2470
dne 2471
mp 1636 2466 2472
intro 2473
mp 1633 1037 1037
intro 2475
intro 2476
mp 1638 1037 2477
intro 2478
dne 2479
mp 1633 2474 2480
intro 2481
= 7 2330
imp 2483 89
all 2484
imp 2485 89
+ 2335 5
= 1273 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
= 519 780
= 127 1718
imp 2495 2496
imp 2495 89
= 127 1
imp 2498 2499
imp 2500 89
imp 2497 2501
imp 2502 89
imp 2494 2503
imp 2036 2504
imp 2021 2505
= 7 2378
imp 2507 89
all 2508
imp 2509 89
+ 2383 5
= 1431 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2510 2516
imp 2517 89
= 690 787
+ 1 780
= 5 2520
imp 2519 2521
imp 2519 89
imp 2523 104
imp 2524 89
imp 2522 2525
imp 2526 89
imp 2518 2527
imp 2088 2528
imp 2073 2529
all 2530
= 7 2424
imp 2532 89
all 2533
imp 2534 89
+ 2429 5
= 1444 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2535 2541
imp 2542 89
= 17 738
+ 1 787
= 5 2545
imp 2544 2546
imp 2544 89
imp 2548 104
imp 2549 89
imp 2547 2550
imp 2551 89
imp 2543 2552
imp 2139 2553
imp 2123 2554
all 2555
all 2556
spec 2557 512 1037
spec 2531 112 2558
spec 2506 17 2559
mp 2017 2560 1037
mp 2013 2561 1037
mp 2328 2562 1037
mp 1639 2482 2563
intro 2564
mp 1626 1037 1037
intro 2566
intro 2567
mp 1628 1037 2568
intro 2569
dne 2570
mp 1626 2565 2571
intro 2572
mp 1619 1037 1037
intro 2574
intro 2575
mp 1628 1037 2576
intro 2577
dne 2578
mp 1619 2573 2579
intro 2580
= 1614 787
imp 2582 89
all 2583
imp 2584 89
= 1683 738
imp 2586 89
all 2587
imp 2588 89
= 169 2345
imp 2590 89
all 2591
imp 2592 89
+ 2350 17
= 721 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2593 2599
imp 2600 89
= 1683 787
imp 2602 89
all 2603
imp 2604 89
imp 2605 910
= 1779 690
imp 2607 89
all 2608
imp 2609 89
= 1 1723
imp 2610 2611
imp 2612 89
imp 2606 2613
imp 2614 89
imp 2051 2615
imp 2601 2616
imp 2589 2617
= 1694 745
imp 2619 89
all 2620
imp 2621 89
= 169 2393
imp 2623 89
all 2624
imp 2625 89
+ 2398 17
= 728 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2626 2632
imp 2633 89
= 1694 738
imp 2635 89
all 2636
imp 2637 89
imp 2638 910
s 738
+ 2640 1
= 2641 780
imp 2642 89
all 2643
imp 2644 89
+ 5 780
= 1 2646
imp 2645 2647
imp 2648 89
imp 2639 2649
imp 2650 89
imp 2103 2651
imp 2634 2652
imp 2622 2653
all 2654
spec 2655 1 1037
spec 2618 5 2656
spec 1693 780 1707
mp 1682 2658 1709
mp 2017 2659 1037
mp 2585 2657 2660
mp 1592 2661 1037
mp 1998 2662 1037
mp 1629 2581 2663
mp 1613 1037 2664
intro 2665
gen 2666
mp 1594 1595 2667
intro 2668
dne 2669
mp 1577 1037 2670
intro 2671
gen 2672
mp 1558 1559 2673
intro 2674
dne 2675
mp 1541 1037 2676
intro 2677
gen 2678
mp 1491 1523 2679
intro 2680
dne 2681
mp 1474 1037 2682
intro 2683
gen 2684
mp 1424 1458 2685
intro 2686
dne 2687
intro 2688
intro 2689
intro 2690
gen 2691
gen 2692
intro 2693
gen 2694
mp 1082 1407 2695
intro 2696
intro 2697
intro 2698
intro 2699
intro 2700
gen 2701
gen 2702
gen 2703
gen 2704
gen 2705
gen 2706
gen 2707
gen 2708
gen 2709
gen 2710
gen 2711
mp 944 1037 2712
= 169 112
imp 2714 89
all 2715
imp 2716 89
s 168
* 2718 127
s 2719
= 7 2720
imp 2721 89
all 2722
imp 2723 89
* 1 2720
+ 2725 5
= 364 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2724 2731
imp 2732 89
imp 2733 191
imp 2717 2734
all 2735
imp 1024 2736
all 2737
= 2 17
imp 2739 89
all 2740
imp 2741 89
* 51 112
s 2743
= 7 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 5
= 127 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
imp 2757 191
imp 2742 2758
all 2759
ind 1024
= 216 2744
imp 2762 89
all 2763
imp 2764 89
+ 2749 0
= 127 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
= 169 849
imp 2774 89
all 2775
imp 2776 89
+ 854 17
= 364 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2777 2783
imp 2784 89
= 7 849
imp 2786 89
all 2787
imp 2788 89
+ 854 5
= 364 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2789 2795
imp 2796 89
imp 2797 104
imp 2785 2798
* 51 364
s 2800
= 169 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 17
= 512 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
= 7 2801
imp 2815 89
all 2816
imp 2817 89
+ 2806 5
= 512 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2818 2824
imp 2825 89
imp 2826 104
imp 2814 2827
all 2828
* 283 512
s 2830
= 169 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 17
= 519 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
= 7 2831
imp 2845 89
all 2846
imp 2847 89
+ 2836 5
= 519 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 2848 2854
imp 2855 89
imp 2856 104
imp 2844 2857
all 2858
all 2859
= 690 462
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 460 2865
imp 2866 89
= 690 617
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 616 2872
imp 2873 89
imp 2874 104
imp 2867 2875
all 2876
all 2877
all 2878
spec 630 112 1037
spec 2879 17 2880
spec 2860 0 2881
spec 2829 1 2882
spec 2799 0 2883
mp 2757 2884 1037
mp 2773 2885 1037
intro 2886
intro 2887
gen 2888
mp 2760 2761 2889
imp 961 89
all 2891
imp 528 89
all 2893
imp 2894 89
= 690 318
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 307 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
all 2905
spec 335 127 1037
spec 2906 112 2907
spec 2895 5 2908
+ 1 0
= 5 2910
subst 1138 5 2910 1037 1140
= 2910 0
refl 1
law 2914
subst 910 1 0 1037 2915
add0 0
law 2917
subst 2913 0 1 2916 2918
subst 191 2910 5 2912 2919
intro 2920
+ 5 0
s 2922
+ 2923 1
= 2924 963
imp 2925 89
all 2926
imp 2927 89
+ 968 2922
= 512 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
= 169 963
imp 2937 89
all 2938
imp 2939 89
+ 968 17
= 512 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2940 2946
imp 2947 89
s 561
* 2949 512
s 2950
= 665 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 112
= 519 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
= 7 2951
imp 2965 89
all 2966
imp 2967 89
+ 2956 5
= 519 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 2976 1341
imp 2964 2977
s 563
* 2979 519
s 2980
= 169 2981
imp 2982 89
all 2983
imp 2984 89
* 1 2981
+ 2986 17
= 690 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2985 2992
imp 2993 89
= 7 2981
imp 2995 89
all 2996
imp 2997 89
+ 2986 5
= 690 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2998 3004
imp 3005 89
imp 3006 104
imp 2994 3007
all 3008
* 283 690
s 3010
= 169 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 17
= 780 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
= 7 3011
imp 3025 89
all 3026
imp 3027 89
+ 3016 5
= 780 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3028 3034
imp 3035 89
imp 3036 104
imp 3024 3037
all 3038
all 3039
= 787 462
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 460 3045
imp 3046 89
= 787 617
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 616 3052
imp 3053 89
imp 3054 104
imp 3047 3055
all 3056
all 3057
all 3058
spec 630 364 1037
spec 3059 127 3060
spec 3040 168 3061
spec 3009 5 3062
spec 2978 2910 3063
mp 2948 3064 1037
= 216 798
imp 3066 89
all 3067
imp 3068 89
+ 803 0
= 690 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3069 3075
imp 3076 89
= 562 364
imp 3078 89
all 3079
imp 3080 89
* 561 690
s 3082
= 216 3083
imp 3084 89
all 3085
imp 3086 89
* 1 3083
+ 3088 0
= 780 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3087 3094
imp 3095 89
* 561 512
s 3097
= 7 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 5
= 519 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
= 2924 2951
imp 3112 89
all 3113
imp 3114 89
+ 2956 2922
= 519 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3115 3121
imp 3122 89
imp 3111 3123
imp 3096 3124
imp 3081 3125
= 912 512
imp 3127 89
all 3128
imp 3129 89
* 563 780
s 3131
= 169 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 17
= 787 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
* 563 519
s 3146
= 7 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 5
= 690 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
= 757 2981
imp 3161 89
all 3162
imp 3163 89
+ 2986 755
= 690 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3164 3170
imp 3171 89
imp 3160 3172
imp 3145 3173
imp 3130 3174
all 3175
= 665 519
imp 3177 89
all 3178
imp 3179 89
* 283 787
s 3181
= 169 3182
imp 3183 89
all 3184
imp 3185 89
* 1 3182
+ 3187 17
= 738 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3186 3193
imp 3194 89
* 758 690
s 3196
= 757 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 755
= 780 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
imp 3036 3210
imp 3195 3211
imp 3180 3212
all 3213
all 3214
spec 3215 17 1037
spec 3176 0 3216
spec 3126 1 3217
mp 948 3218 1037
= 7 364
imp 3220 89
all 3221
imp 3222 89
* 6 690
s 3224
= 216 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 0
= 780 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
imp 3223 3238
spec 3239 17 1037
mp 948 3240 1037
mp 3077 3219 3241
mp 961 3242 1037
mp 2936 3065 3243
mp 2911 2921 3244
intro 3245
= 113 127
imp 3247 89
all 3248
imp 3249 89
= 128 364
imp 3251 89
all 3252
imp 3253 89
imp 3111 191
imp 3254 3255
spec 3256 1 1037
= 113 283
imp 3258 89
all 3259
imp 3260 89
= 128 561
imp 3262 89
all 3263
imp 3264 89
= 562 5
imp 3266 89
all 3267
imp 3268 89
imp 3269 635
imp 3265 3270
+ 364 1
= 3272 17
imp 3273 89
all 3274
imp 3275 89
= 3272 5
imp 3277 89
all 3278
imp 3279 89
imp 108 3280
imp 3276 3281
all 3282
spec 125 17 1037
spec 3283 168 3284
spec 3271 112 3285
spec 102 17 1037
mp 3261 3286 3287
mp 948 3288 1037
mp 3250 3257 3289
mp 961 3290 1037
mp 191 3246 3291
mp 1137 1037 3292
intro 3293
gen 3294
mp 2892 2909 3295
intro 3296
dne 3297
intro 3298
intro 3299
gen 3300
intro 3301
gen 3302
mp 2738 2890 3303
intro 3304
intro 3305
intro 3306
gen 3307
gen 3308
gen 3309
gen 3310
gen 3311
mp 1033 2713 3312
intro 3313
mp 1036 1038 3314
intro 3315
intro 3316
imp 363 268
imp 229 3318
all 3319
+ 364 17
+ 3321 1
= 3322 5
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3320 3327
imp 3328 89
imp 3329 89
imp 229 3330
imp 3331 89
imp 3332 89
all 3333
+ 512 112
+ 3335 1
= 3336 5
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 271 3341
imp 3342 89
imp 3343 89
imp 229 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
spec 281 113 1037
spec 3349 5 3350
* 563 5
s 3352
= 562 3353
imp 3354 89
all 3355
imp 3356 89
* 1 3353
+ 3358 127
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3357 3364
imp 3365 89
= 169 519
imp 3367 89
all 3368
imp 3369 89
* 168 690
s 3371
= 7 3372
imp 3373 89
all 3374
imp 3375 89
* 1 3372
+ 3377 5
= 780 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3376 3383
imp 3384 89
imp 3385 325
imp 3370 3386
all 3387
all 3388
imp 3389 89
imp 3366 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 699 650
imp 683 3399
all 3400
all 3401
imp 3402 89
all 3403
= 8 364
imp 3405 89
all 3406
imp 3407 89
imp 3408 268
imp 229 3409
all 3410
+ 512 1
= 3412 5
imp 3413 89
all 3414
imp 3415 89
imp 3385 650
imp 3370 3417
all 3418
all 3419
imp 3420 89
all 3421
imp 3422 89
imp 3416 3423
imp 3411 3424
imp 229 3425
= 1614 5
imp 3427 89
all 3428
imp 3429 89
* 168 780
s 3431
= 7 3432
imp 3433 89
all 3434
imp 3435 89
* 1 3432
+ 3437 5
= 787 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3436 3443
imp 3444 89
imp 3445 650
imp 511 3446
all 3447
all 3448
imp 3449 89
all 3450
imp 3451 89
imp 3430 3452
imp 271 3453
imp 229 3454
all 3455
= 738 521
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 518 3461
imp 3462 89
imp 3463 650
imp 511 3464
all 3465
all 3466
imp 3467 89
all 3468
imp 3469 89
imp 1691 3470
imp 271 3471
imp 229 3472
all 3473
all 3474
spec 663 127 1037
spec 3475 112 3476
spec 3456 17 3477
spec 3426 1 3478
mp 229 3479 1037
mp 3320 3480 1037
= 3272 3321
imp 3482 89
all 3483
imp 3484 89
= 3412 3335
imp 3486 89
all 3487
imp 3488 89
imp 3340 3416
imp 3489 3490
= 1614 17
imp 3492 89
all 3493
imp 3494 89
imp 108 3430
imp 3495 3496
all 3497
+ 127 5
spec 125 127 1037
spec 3498 3499 3500
spec 3491 1 3501
= 3499 3499
spec 3483 5 1037
refl 3499
law 3505
mp 3503 3504 3506
intro 3507
mp 3485 3502 3508
mp 3326 3509 1037
mp 3280 3481 3510
* 1160 5
s 3512
= 912 3513
imp 3514 89
all 3515
imp 3516 89
* 1 3513
+ 3518 364
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3517 3524
imp 3525 89
= 169 690
imp 3527 89
all 3528
imp 3529 89
imp 3445 325
imp 3530 3531
all 3532
all 3533
imp 3534 89
imp 3526 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
* 563 112
s 3544
= 562 3545
imp 3546 89
all 3547
imp 3548 89
* 1 3545
+ 3550 127
= 5 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3549 3556
imp 3557 89
= 7 381
imp 3559 89
all 3560
imp 3561 89
* 1 381
+ 3563 5
= 127 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3562 3569
imp 3570 89
= 112 3564
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3562 3576
imp 3577 89
imp 3571 3578
imp 3370 3579
all 3580
all 3581
imp 3582 89
imp 3558 3583
imp 3584 89
imp 3585 89
all 3586
imp 3408 416
imp 229 3588
all 3589
= 8 512
imp 3591 89
all 3592
imp 3593 89
imp 3594 497
imp 229 3595
all 3596
* 1160 127
s 3598
= 169 3599
imp 3600 89
all 3601
imp 3602 89
* 1 3599
+ 3604 17
= 5 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3603 3610
imp 3611 89
= 364 521
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 518 3617
imp 3618 89
imp 3619 535
imp 3530 3620
all 3621
all 3622
imp 3623 89
imp 3612 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 264 3629
imp 3597 3630
imp 493 3631
imp 264 368
imp 229 3633
all 3634
= 169 384
imp 3636 89
all 3637
imp 3638 89
+ 953 17
= 5 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3639 3645
imp 3646 89
= 512 692
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 689 3652
imp 3653 89
= 112 692
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 689 3659
imp 3660 89
imp 3654 3661
imp 511 3662
all 3663
all 3664
imp 3665 89
imp 3647 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 363 3671
imp 3635 3672
imp 359 3673
all 3674
spec 551 1 1037
spec 550 5 3676
spec 3675 112 3677
spec 3632 17 3678
mp 225 3679 1037
mp 3590 3680 1037
= 3336 17
imp 3682 89
all 3683
imp 3684 89
= 113 3335
imp 3686 89
all 3687
imp 3688 89
+ 519 127
= 128 3690
imp 3691 89
all 3692
imp 3693 89
+ 3690 1
= 3695 5
imp 3696 89
all 3697
imp 3698 89
imp 3699 635
imp 3694 3700
spec 3283 3321 3284
spec 3701 5 3702
+ 17 364
= 3704 3321
spec 3687 364 1037
= 113 876
spec 15 17 1037
spec 3707 364 3708
mp 3705 3706 3709
intro 3710
mp 3689 3703 3711
mp 3685 3712 1037
mp 117 3681 3713
* 1530 5
s 3715
= 1161 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 512
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
= 169 780
imp 3730 89
all 3731
imp 3732 89
* 168 787
s 3734
= 7 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 5
= 738 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3739 3746
imp 3747 89
imp 3748 325
imp 3733 3749
all 3750
all 3751
imp 3752 89
imp 3729 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
spec 3759 1 1037
imp 3385 3578
imp 3370 3763
all 3764
all 3765
imp 3766 89
imp 3558 3767
imp 3768 89
spec 3538 17 1037
mp 3558 1037 1037
= 665 690
imp 3772 89
all 3773
imp 3774 89
= 364 2849
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 2848 3780
imp 3781 89
= 127 2849
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 2848 3787
imp 3788 89
imp 3782 3789
imp 3775 3790
= 364 692
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 689 3796
imp 3797 89
imp 3654 3798
imp 3733 3799
all 3800
spec 3801 5 1037
spec 3791 1 3802
mp 3370 3803 1037
imp 874 3782
imp 3775 3805
imp 3748 3654
imp 3733 3807
all 3808
spec 3809 5 1037
spec 3806 1 3810
mp 3370 3811 1037
mp 3385 3812 1037
mp 3571 3804 3813
intro 3814
intro 3815
gen 3816
gen 3817
mp 3766 3771 3818
intro 3819
mp 3769 3770 3820
intro 3821
mp 3540 3762 3822
intro 3823
intro 3824
mp 3582 1037 1037
intro 3826
intro 3827
mp 3584 1037 3828
intro 3829
dne 3830
mp 3582 3825 3831
intro 3832
intro 3771
intro 3834
mp 3584 1037 3835
intro 3836
dne 3837
mp 3558 3833 3838
intro 3839
mp 3585 3840 1037
mp 3761 1037 3841
intro 3842
gen 3843
mp 3587 3714 3844
intro 3845
dne 3846
mp 3543 1037 3847
intro 3848
gen 3849
mp 3404 3511 3850
intro 3851
dne 3852
intro 3853
mp 3326 1037 1037
intro 3855
intro 3856
mp 3328 1037 3857
intro 3858
dne 3859
mp 3326 3854 3860
intro 3861
mp 3320 1037 1037
intro 3863
intro 3864
mp 3328 1037 3865
intro 3866
dne 3867
mp 3320 3862 3868
intro 3869
mp 3329 1037 1037
intro 3871
intro 3872
mp 3331 1037 3873
intro 3874
dne 3875
mp 3329 3870 3876
intro 3877
mp 229 1037 1037
intro 3879
intro 3880
mp 3331 1037 3881
intro 3882
dne 3883
mp 229 3878 3884
intro 3885
mp 3332 3886 1037
mp 3398 1037 3887
intro 3888
gen 3889
mp 3334 3351 3890
intro 3891
dne 3892
gen 3893
gen 3894
gen 3895
gen 3896
mp 716 3317 3897
intro 3898
= 169 127
imp 3900 89
all 3901
imp 3902 89
imp 699 3578
imp 3903 3904
all 3905
all 3906
imp 3907 89
all 3908
imp 3909 89
imp 264 3910
all 3911
= 25 17
imp 3913 89
all 3914
imp 3915 89
spec 3911 5 1037
spec 92 5 1037
mp 3916 3917 3918
intro 3919
= 169 561
imp 3921 89
all 3922
imp 3923 89
imp 3924 3904
all 3925
all 3926
imp 3927 89
all 3928
imp 3929 89
imp 423 3930
imp 3911 3931
all 3932
= 169 0
imp 3934 89
all 3935
imp 3936 89
imp 3937 651
all 3938
all 3939
imp 3940 89
all 3941
imp 3942 89
imp 2742 3943
ind 3911
= 512 3564
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3562 3950
imp 3951 89
= 0 318
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 307 3957
imp 3958 89
imp 3952 3959
imp 3937 3960
all 3961
all 3962
spec 3941 0 1037
= 169 17
imp 3965 89
all 3966
imp 3967 89
spec 181 5 1037
= 665 0
imp 3970 89
all 3971
imp 3972 89
= 665 5
imp 3974 89
all 3975
imp 3976 89
imp 97 3977
imp 3973 3978
= 562 17
imp 3980 89
all 3981
imp 3982 89
imp 108 3269
imp 3983 3984
all 3985
spec 125 6 1037
spec 3986 0 3987
spec 3979 5 3988
mp 3937 3989 1037
spec 97 5 1037
mp 2742 3990 3991
mp 3968 3969 3992
intro 3993
dne 3994
intro 3995
intro 3996
gen 3997
gen 3998
mp 3963 3964 3999
intro 4000
intro 4001
mp 3944 3945 4002
mp 264 1037 1037
= 169 563
imp 4005 89
all 4006
imp 4007 89
imp 3385 535
imp 4008 4009
all 4010
all 4011
imp 4012 89
all 4013
imp 4014 89
imp 2856 89
all 4016
imp 699 89
all 4018
imp 4019 89
= 780 318
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 307 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
all 4030
spec 335 364 1037
spec 4031 127 4032
spec 4020 5 4033
= 169 1160
imp 4035 89
all 4036
imp 4037 89
imp 3445 3661
imp 4038 4039
all 4040
all 4041
imp 4042 89
all 4043
imp 4044 89
* 561 364
s 4046
= 169 4047
imp 4048 89
all 4049
imp 4050 89
* 1 4047
+ 4052 17
= 5 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4051 4058
imp 4059 89
imp 3798 3661
imp 683 4061
all 4062
all 4063
imp 4064 89
imp 4060 4065
imp 4066 89
imp 4067 89
all 4068
= 216 364
imp 4070 89
all 4071
imp 4072 89
= 59 512
imp 4074 89
all 4075
imp 4076 89
imp 3408 4077
imp 229 4078
all 4079
* 563 512
s 4081
= 169 4082
imp 4083 89
all 4084
imp 4085 89
* 1 4082
+ 4087 17
= 5 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4086 4093
imp 4094 89
= 512 3378
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 3376 4100
imp 4101 89
= 112 3378
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 3376 4107
imp 4108 89
imp 4102 4109
imp 3370 4110
all 4111
all 4112
imp 4113 89
imp 4095 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 3408 4119
imp 4080 4120
imp 4073 4121
= 216 512
imp 4123 89
all 4124
imp 4125 89
= 59 519
imp 4127 89
all 4128
imp 4129 89
imp 264 4130
imp 229 4131
all 4132
= 5 898
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 897 4138
imp 4139 89
= 519 3438
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 3436 4145
imp 4146 89
= 112 3438
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 3436 4152
imp 4153 89
imp 4147 4154
imp 511 4155
all 4156
all 4157
imp 4158 89
imp 4140 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 3594 4164
imp 4133 4165
imp 4126 4166
all 4167
= 690 521
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 518 4173
imp 4174 89
imp 4175 535
imp 511 4176
all 4177
all 4178
imp 4179 89
imp 507 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 264 4185
imp 500 4186
imp 493 4187
all 4188
all 4189
spec 551 5 1037
spec 4190 112 4191
spec 4168 17 4192
spec 4122 1 4193
mp 359 4194 1037
= 8 519
imp 4196 89
all 4197
imp 4198 89
imp 4199 4077
imp 229 4200
spec 4201 1 1037
mp 229 4202 1037
= 128 512
imp 4204 89
all 4205
imp 4206 89
= 25 364
imp 4208 89
all 4209
imp 4210 89
imp 3280 108
imp 4211 4212
spec 125 1 1037
spec 124 112 4214
spec 4213 364 4215
mp 363 4216 1037
mp 4207 4217 1037
mp 3594 4203 4218
intro 4219
intro 4220
gen 4221
mp 371 4195 4222
= 1614 127
imp 4224 89
all 4225
imp 4226 89
= 25 690
imp 4228 89
all 4229
imp 4230 89
imp 1691 108
imp 4231 4232
spec 124 512 4214
spec 4233 112 4234
* 561 519
s 4236
= 7 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 5
= 690 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
= 8 690
imp 4251 89
all 4252
imp 4253 89
imp 4250 4254
= 8 780
imp 4256 89
all 4257
imp 4258 89
imp 3385 4259
all 4260
= 787 318
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 307 4266
imp 4267 89
= 8 787
imp 4269 89
all 4270
imp 4271 89
imp 4268 4272
all 4273
all 4274
spec 556 512 1037
spec 4275 364 4276
spec 4261 17 4277
spec 4255 1 4278
mp 2856 4279 1037
mp 4199 4235 4280
mp 4227 4281 1037
mp 363 4223 4282
= 169 1530
imp 4284 89
all 4285
imp 4286 89
imp 3748 4109
imp 4287 4288
all 4289
all 4290
imp 4291 89
all 4292
imp 4293 89
spec 4292 1 1037
= 5 364
imp 4296 89
= 512 3029
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 3028 4302
imp 4303 89
= 127 3029
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 3028 4309
imp 4310 89
imp 4304 4311
imp 3180 4312
= 364 3438
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 3436 4318
imp 4319 89
imp 4147 4320
imp 3530 4321
all 4322
spec 4323 5 1037
spec 4313 1 4324
mp 683 4325 1037
= 7 3182
imp 4327 89
all 4328
imp 4329 89
+ 3187 5
= 738 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 4330 4336
imp 4337 89
imp 4338 4304
imp 3180 4339
* 168 738
s 4341
= 7 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 5
= 745 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 4355 4147
imp 3530 4356
all 4357
spec 4358 5 1037
spec 4340 1 4359
mp 683 4360 1037
mp 3445 4361 1037
mp 3798 4326 4362
intro 4363
= 25 512
imp 4365 89
all 4366
imp 4367 89
imp 1341 89
imp 4369 3977
imp 121 4370
spec 210 5 1037
spec 4371 364 4372
= 665 6
imp 4374 89
all 4375
imp 4376 89
imp 4377 121
spec 252 5 1037
spec 4378 364 4379
mp 4038 4380 1037
mp 4368 4373 4381
mp 4297 4382 1037
mp 683 4364 4383
mp 3661 1037 4384
intro 4385
= 169 3225
imp 4387 89
all 4388
imp 4389 89
+ 3230 17
= 127 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4390 4396
imp 4397 89
subst 1138 5 364 1037 1140
* 1160 780
s 4400
= 7 4401
imp 4402 89
all 4403
imp 4404 89
* 1 4401
+ 4406 5
= 787 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4405 4412
imp 4413 89
* 1530 690
s 4415
= 7 4416
imp 4417 89
all 4418
imp 4419 89
* 1 4416
+ 4421 5
= 127 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4420 4427
imp 4428 89
= 562 4401
imp 4430 89
all 4431
imp 4432 89
+ 4406 127
= 787 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4433 4439
imp 4440 89
* 1530 787
s 4442
= 912 4443
imp 4444 89
all 4445
imp 4446 89
* 1 4443
+ 4448 364
= 738 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4447 4454
imp 4455 89
= 7 4443
imp 4457 89
all 4458
imp 4459 89
+ 4448 5
= 738 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4460 4466
imp 4467 89
imp 4468 2499
imp 4456 4469
* 1566 738
s 4471
= 169 4472
imp 4473 89
all 4474
imp 4475 89
* 1 4472
+ 4477 17
= 745 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4476 4483
imp 4484 89
= 7 4472
imp 4486 89
all 4487
imp 4488 89
+ 4477 5
= 745 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
imp 4497 104
imp 4485 4498
all 4499
* 283 745
s 4501
= 169 4502
imp 4503 89
all 4504
imp 4505 89
* 1 4502
+ 4507 17
= 721 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
= 7 4502
imp 4516 89
all 4517
imp 4518 89
+ 4507 5
= 721 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4519 4525
imp 4526 89
imp 4527 104
imp 4515 4528
all 4529
all 4530
= 728 462
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 460 4536
imp 4537 89
= 728 617
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 616 4543
imp 4544 89
imp 4545 104
imp 4538 4546
all 4547
all 4548
all 4549
spec 630 780 1037
spec 4550 690 4551
spec 4531 364 4552
spec 4500 112 4553
spec 4470 1 4554
mp 4441 4555 1037
mp 4414 4556 1037
subst 4429 112 1 4557 1037
intro 4558
* 6 787
s 4560
= 169 4561
imp 4562 89
all 4563
imp 4564 89
* 1 4561
+ 4566 17
= 738 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 4565 4572
imp 4573 89
subst 1642 364 5 4399 1649
subst 4574 5 364 4575 1037
mp 4414 4559 4576
subst 4398 364 5 4399 4577
mp 3661 1037 4578
intro 4579
mp 4297 4386 4580
intro 4581
dne 4582
intro 4583
intro 4584
gen 4585
gen 4586
mp 4042 4295 4587
intro 4588
intro 4589
mp 4064 1037 1037
intro 4591
intro 4592
mp 4066 1037 4593
intro 4594
dne 4595
mp 4064 4590 4596
intro 4597
mp 4060 1037 1037
intro 4599
intro 4600
mp 4066 1037 4601
intro 4602
dne 4603
mp 4060 4598 4604
intro 4605
mp 4067 4606 1037
mp 4294 1037 4607
intro 4608
gen 4609
mp 4069 4283 4610
intro 4611
dne 4612
mp 4045 1037 4613
intro 4614
gen 4615
mp 4017 4034 4616
intro 4617
dne 4618
mp 4015 1037 4619
intro 4620
gen 4621
mp 3909 4004 4622
intro 4623
dne 4624
intro 4625
= 25 168
imp 4627 89
all 4628
imp 4629 89
imp 186 108
imp 4630 4631
spec 124 193 4214
spec 4632 17 4633
spec 102 1 1037
mp 102 4634 4635
mp 423 4636 1037
mp 264 4626 4637
intro 4638
intro 4639
gen 4640
mp 3933 4003 4641
mp 3912 3920 4642
intro 4643
intro 4644
intro 4645
gen 4646
gen 4647
gen 4648
gen 4649
mp 664 3899 4650
intro 4651
+ 470 5
= 4653 364
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 616 4658
imp 4659 89
+ 470 17
= 4661 364
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 460 4666
imp 4667 89
= 665 4047
imp 4669 89
all 4670
imp 4671 89
* 4047 1
+ 4673 112
= 4674 512
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4672 4679
imp 4680 89
= 7 4047
imp 4682 89
all 4683
imp 4684 89
+ 4673 5
= 4686 512
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4685 4691
imp 4692 89
imp 4693 1341
imp 4681 4694
* 4082 1
+ 4696 17
= 4697 519
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4086 4702
imp 4703 89
= 7 4082
imp 4705 89
all 4706
imp 4707 89
+ 4696 5
= 4709 519
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
imp 4716 104
imp 4704 4717
all 4718
= 587 690
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 586 4724
imp 4725 89
= 289 690
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 287 4731
imp 4732 89
imp 4733 104
imp 4726 4734
all 4735
all 4736
spec 606 127 1037
spec 4737 302 4738
spec 4719 5 4739
spec 4695 1 4740
+ 4052 5
= 512 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4685 4747
imp 4748 89
imp 4749 4693
* 514 1
+ 4751 5
= 4752 519
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 518 4757
imp 4758 89
imp 528 4759
all 4760
= 309 690
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 307 4766
imp 4767 89
imp 2902 4768
all 4769
all 4770
spec 611 127 1037
spec 4771 112 4772
spec 4761 17 4773
spec 4750 5 4774
mp 469 4775 1037
mp 4668 4741 4776
spec 4750 1 4774
mp 624 4778 1037
mp 4660 4777 4779
intro 4780
intro 4781
gen 4782
gen 4783
gen 4784
gen 4785
gen 4786
mp 631 4652 4787
intro 4788
mp 307 1037 1037
intro 4790
intro 4791
mp 324 1037 4792
intro 4793
dne 4794
mp 307 1037 4795
mp 322 1037 1037
intro 4797
intro 4798
mp 324 1037 4799
intro 4800
dne 4801
spec 4663 1 1037
* 428 5
+ 4804 17
= 4805 1
subst 1643 127 318 1037 1645
= 4805 42
= 470 461
spec 66 303 1037
spec 4809 1 4810
refl 309
law 4812
subst 4808 308 317 4811 4813
subst 4806 318 127 4807 4814
mp 310 4803 4815
intro 4816
mp 4665 1037 4817
intro 4818
gen 4819
mp 321 4802 4820
intro 4821
dne 4822
mp 313 4796 4823
intro 4824
intro 4825
gen 4826
gen 4827
gen 4828
gen 4829
mp 612 4789 4830
intro 4831
imp 573 89
all 4833
+ 568 17
= 569 4835
= 1651 876
= 127 112
imp 4837 4838
+ 1 364
= 4840 13
= 364 5
imp 4841 4842
all 4843
spec 46 112 1037
spec 4844 17 4845
spec 4839 568 4846
* 563 17
+ 4848 127
= 4849 1
* 563 1
+ 4851 112
+ 4848 112
= 4852 4853
imp 264 1341
imp 121 4855
spec 214 5 1037
spec 4856 1 4857
= 665 563
imp 4859 89
all 4860
imp 4861 89
= 562 1160
imp 4863 89
all 4864
imp 4865 89
+ 3352 112
= 4867 512
+ 4851 127
= 4869 512
imp 4870 204
imp 4868 4871
imp 4866 4872
= 912 1530
imp 4874 89
all 4875
imp 4876 89
+ 3512 127
= 4878 519
* 1160 1
+ 4880 364
= 4881 519
imp 4882 204
imp 4879 4883
imp 4877 4884
all 4885
= 1161 1566
imp 4887 89
all 4888
imp 4889 89
+ 3715 364
= 4891 690
* 1530 1
+ 4893 17
= 4894 690
imp 4895 204
imp 4892 4896
imp 4890 4897
all 4898
all 4899
= 562 1602
imp 4901 89
all 4902
imp 4903 89
* 1566 5
+ 4905 112
= 4906 780
* 1566 1
+ 4908 17
= 4909 780
imp 4910 204
imp 4907 4911
imp 4904 4912
all 4913
all 4914
all 4915
= 569 787
= 572 787
imp 4918 204
imp 4917 4919
imp 567 4920
all 4921
all 4922
all 4923
all 4924
spec 581 364 1037
spec 4925 127 4926
spec 4916 17 4927
spec 4900 112 4928
spec 4886 1 4929
spec 4873 5 4930
mp 4862 4931 1037
mp 573 4932 1037
mp 570 4933 1037
mp 108 4858 4934
= 912 1160
imp 4936 89
all 4937
imp 4938 89
= 4849 512
= 4852 512
imp 4941 264
imp 4940 4942
imp 4939 4943
= 1161 1530
imp 4945 89
all 4946
imp 4947 89
+ 3512 364
= 4949 519
+ 4880 127
= 4951 519
imp 4952 204
imp 4950 4953
imp 4948 4954
all 4955
= 1531 1566
imp 4957 89
all 4958
imp 4959 89
+ 3715 512
= 4961 690
imp 4962 4896
imp 4960 4963
all 4964
all 4965
spec 4916 112 4927
spec 4966 17 4967
spec 4956 5 4968
spec 4944 1 4969
mp 567 4970 1037
mp 570 4971 1037
mp 573 4972 1037
mp 204 4935 4973
subst 1138 5 1 4974 1140
subst 910 1 5 4975 2915
refl 4835
law 4977
subst 4854 5 1 4976 4978
= 1 4867
refl 572
law 4981
subst 4980 572 364 1037 4982
subst 2225 572 4835 4979 4983
subst 4850 364 4835 4984 1037
mp 4836 4847 4985
mp 1635 1037 4986
intro 4987
gen 4988
mp 4834 1037 4989
intro 4990
dne 4991
mp 37 1037 4992
intro 4993
gen 4994
mp 590 1037 4995
intro 4996
dne 4997
intro 4998
mp 598 1037 1037
intro 5000
intro 5001
mp 600 1037 5002
intro 5003
dne 5004
mp 598 4999 5005
intro 5006
mp 287 1037 1037
intro 5008
intro 5009
mp 600 1037 5010
intro 5011
dne 5012
mp 287 5007 5013
intro 5014
mp 601 5015 1037
intro 5016
mp 591 1037 1037
intro 5018
intro 5019
mp 593 1037 5020
intro 5021
dne 5022
mp 591 5017 5023
intro 5024
mp 586 1037 1037
intro 5026
intro 5027
mp 593 1037 5028
intro 5029
dne 5030
mp 586 5025 5031
intro 5032
mp 594 5033 1037
intro 5034
intro 5035
gen 5036
gen 5037
gen 5038
gen 5039
mp 607 4832 5040
intro 5041
s 4849
+ 5043 1
= 5044 4849
imp 5045 89
all 5046
imp 5047 89
spec 181 569 1037
+ 4867 1
= 5050 4849
imp 5051 89
all 5052
imp 5053 89
= 5044 4867
imp 5055 89
all 5056
imp 5057 89
* 1160 112
+ 5059 364
s 5060
+ 5061 1
* 1160 17
+ 5063 127
= 5062 5064
imp 5065 89
all 5066
imp 5067 89
+ 5064 1
= 5069 5
imp 5070 89
all 5071
imp 5072 89
= 5062 5
imp 5074 89
all 5075
imp 5076 89
imp 5073 5077
imp 5068 5078
* 1530 127
+ 5080 512
s 5081
+ 5082 1
= 5083 17
imp 5084 89
all 5085
imp 5086 89
= 5083 5
imp 5088 89
all 5089
imp 5090 89
imp 108 5091
imp 5087 5092
all 5093
s 569
spec 125 5095 1037
spec 5094 572 5096
spec 5079 569 5097
+ 4848 563
+ 5099 1
= 5100 4867
imp 5101 89
all 5102
imp 5103 89
= 5044 5099
imp 5105 89
all 5106
imp 5107 89
+ 5059 1160
= 5062 5109
imp 5110 89
all 5111
imp 5112 89
+ 5109 1
= 5114 5
imp 5115 89
all 5116
imp 5117 89
imp 5118 5077
imp 5113 5119
+ 568 561
spec 5094 5121 5096
spec 5120 572 5122
+ 4848 561
+ 5124 1
= 5125 5099
imp 5126 89
all 5127
imp 5128 89
= 5044 5124
imp 5130 89
all 5131
imp 5132 89
+ 5059 563
= 5062 5134
imp 5135 89
all 5136
imp 5137 89
+ 5134 1
= 5139 5
imp 5140 89
all 5141
imp 5142 89
imp 5143 5077
imp 5138 5144
+ 568 283
spec 5094 5146 5096
spec 5145 5121 5147
= 5095 5146
= 5043 1
imp 5150 5077
spec 110 5095 1037
spec 5151 5146 5152
= 1 5124
addS 568 112
law 5155
refl 5146
law 5157
subst 5154 5146 5095 5156 5158
mp 5149 5153 5159
mp 5133 5148 5160
+ 4848 1
= 5162 4848
imp 5163 89
all 5164
imp 5165 89
+ 5059 1
= 5167 5059
imp 5168 89
all 5169
imp 5170 89
+ 5059 5
= 5139 5172
imp 5173 89
all 5174
imp 5175 89
imp 1157 5176
imp 5171 5177
+ 5080 1
= 5179 5080
imp 5180 89
all 5181
imp 5182 89
+ 5080 17
+ 5184 1
+ 5080 5
= 5185 5186
imp 5187 89
all 5188
imp 5189 89
imp 108 5190
imp 5183 5191
all 5192
* 1566 364
+ 5194 1
= 5195 112
imp 5196 89
all 5197
imp 5198 89
+ 5194 17
+ 5200 1
= 5201 135
imp 5202 89
all 5203
imp 5204 89
imp 108 5205
imp 5199 5206
all 5207
all 5208
spec 144 568 1037
spec 5209 568 5210
spec 5193 283 5211
spec 5178 561 5212
spec 92 568 1037
mp 5166 5213 5214
mp 567 5215 1037
mp 5129 5161 5216
mp 5108 5123 5217
+ 3352 1
= 5219 4867
imp 5220 89
all 5221
imp 5222 89
= 5100 3352
imp 5224 89
all 5225
imp 5226 89
= 5114 5063
imp 5228 89
all 5229
imp 5230 89
+ 5063 1
= 5232 5
imp 5233 89
all 5234
imp 5235 89
imp 5236 5118
imp 5231 5237
+ 5080 1530
+ 5239 1
= 5240 17
imp 5241 89
all 5242
imp 5243 89
= 5240 5
imp 5245 89
all 5246
imp 5247 89
imp 108 5248
imp 5244 5249
all 5250
spec 125 5121 1037
spec 5251 571 5252
spec 5238 572 5253
* 563 168
+ 5255 1
= 5256 3352
imp 5257 89
all 5258
imp 5259 89
= 5100 5255
imp 5261 89
all 5262
imp 5263 89
* 1160 283
= 5114 5265
imp 5266 89
all 5267
imp 5268 89
+ 5265 1
= 5270 5
imp 5271 89
all 5272
imp 5273 89
imp 5274 5118
imp 5269 5275
* 561 6
spec 5251 5277 5252
spec 5276 571 5278
= 5121 5277
= 5099 1
imp 5281 5118
spec 110 5121 1037
spec 5282 5277 5283
= 1 5255
mulS 561 5
law 5286
refl 5277
law 5288
subst 5285 5277 5121 5287 5289
mp 5280 5284 5290
mp 5264 5279 5291
= 912 563
imp 5293 89
all 5294
imp 5295 89
= 1161 1160
imp 5297 89
all 5298
imp 5299 89
= 5270 3512
imp 5301 89
all 5302
imp 5303 89
imp 3977 5304
imp 5300 5305
= 1531 1530
imp 5307 89
all 5308
imp 5309 89
* 1530 17
+ 5311 1
= 5312 3715
imp 5313 89
all 5314
imp 5315 89
imp 108 5316
imp 5310 5317
all 5318
= 1567 112
imp 5320 89
all 5321
imp 5322 89
* 1566 17
+ 5324 1
= 5325 148
imp 5326 89
all 5327
imp 5328 89
imp 108 5329
imp 5323 5330
all 5331
all 5332
spec 157 561 1037
spec 5333 561 5334
spec 5319 6 5335
spec 5306 1 5336
spec 92 561 1037
mp 5296 5337 5338
mp 186 5339 1037
mp 5260 5292 5340
mp 5227 5254 5341
= 572 572
spec 5221 17 1037
mp 5343 5344 4982
intro 5345
mp 5223 5342 5346
mp 5104 5218 5347
mp 5058 5098 5348
= 572 569
= 4867 1
imp 5351 5073
spec 110 572 1037
spec 5352 569 5353
= 1 4849
refl 569
law 5356
subst 5355 569 364 1037 5357
subst 5351 364 569 5358 1037
mp 5350 5354 5359
mp 5054 5349 5360
mp 5048 5049 5361
intro 5362
imp 204 89
spec 559 1 1037
spec 558 5 5365
mp 5364 5366 1037
mp 186 5363 5367
intro 5368
dne 5369
intro 5370
intro 5371
intro 5372
gen 5373
gen 5374
gen 5375
gen 5376
gen 5377
gen 5378
mp 582 5042 5379
intro 5380
imp 910 89
spec 210 1 1037
spec 209 5 5383
imp 272 264
spec 206 5 1037
spec 5385 1 5386
mp 200 5387 1037
mp 204 5384 5388
imp 1341 121
spec 110 5 1037
spec 5390 1 5391
subst 910 1 5 1037 2915
mp 104 5392 5393
mp 108 1037 5394
intro 5395
mp 5382 5389 5396
intro 5397
gen 5398
gen 5399
mp 560 5381 5400
intro 5401
+ 5 317
= 5403 127
spec 4209 317 1037
* 5 428
+ 17 5406
= 5407 1
= 25 42
spec 15 5 1037
spec 5409 317 5410
subst 5408 318 127 4807 5411
mp 5404 5405 5412
intro 5413
mp 4211 1037 5414
intro 5415
gen 5416
mp 321 4802 5417
intro 5418
dne 5419
intro 5420
gen 5421
gen 5422
gen 5423
gen 5424
mp 557 5402 5425
intro 5426
= 7 127
imp 5428 89
all 5429
imp 5430 89
* 999 1
* 4047 17
s 5433
= 5432 5434
imp 5435 89
all 5436
imp 5437 89
imp 5431 5438
all 5439
imp 5440 89
all 5441
imp 204 368
imp 229 5443
all 5444
* 6 512
s 5446
* 5447 1
* 2831 17
s 5449
= 5448 5450
imp 5451 89
all 5452
imp 5453 89
imp 423 5454
all 5455
imp 5456 89
all 5457
imp 5458 89
imp 5445 5459
imp 359 5460
spec 442 17 1037
spec 5461 5 5462
mp 493 5463 1037
mp 500 5464 1037
+ 4052 112
= 5 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 4672 5471
imp 5472 89
imp 699 3661
imp 683 5474
all 5475
all 5476
imp 5477 89
imp 5473 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
s 4804
* 427 364
+ 5485 17
* 5484 5486
+ 364 5487
= 5488 462
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 460 5493
imp 5494 89
* 4082 112
s 5496
* 4081 519
+ 5498 127
* 5497 5499
+ 519 5500
= 5501 521
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 518 5506
imp 5507 89
imp 528 5508
imp 511 5509
all 5510
all 5511
imp 5512 89
imp 5495 5513
imp 5514 89
s 308
* 302 127
+ 5517 5
* 5516 5518
+ 127 5519
spec 5481 5520 1037
= 25 427
imp 5522 89
all 5523
imp 5524 89
imp 121 4377
spec 175 5 1037
spec 5526 302 5527
= 128 427
imp 5529 89
all 5530
imp 5531 89
= 25 127
imp 5533 89
all 5534
imp 5535 89
imp 3280 121
imp 909 5537
= 128 17
imp 5539 89
all 5540
imp 5541 89
imp 108 635
imp 5542 5543
all 5544
spec 125 5 1037
spec 5545 112 5546
spec 5538 302 5547
mp 5536 5548 1037
+ 848 1
= 5550 427
imp 5551 89
all 5552
imp 5553 89
= 128 848
imp 5555 89
all 5556
imp 5557 89
= 3272 2800
imp 5559 89
all 5560
imp 5561 89
+ 2800 1
= 5563 5
imp 5564 89
all 5565
imp 5566 89
imp 5567 3280
imp 5562 5568
= 3412 17
imp 5570 89
all 5571
imp 5572 89
imp 108 3416
imp 5573 5574
all 5575
spec 125 112 1037
spec 5576 2743 5577
spec 5569 302 5578
= 112 2743
imp 2499 3280
spec 110 112 1037
spec 5581 2743 5582
= 1 848
spec 56 112 1037
refl 2743
law 5586
subst 5584 2743 112 5585 5587
mp 5580 5583 5588
mp 5558 5579 5589
= 128 127
imp 5591 89
all 5592
imp 5593 89
= 216 283
imp 5595 89
all 5596
imp 5597 89
= 216 561
imp 5599 89
all 5600
imp 5601 89
= 5563 568
imp 5603 89
all 5604
imp 5605 89
imp 3280 5606
imp 5602 5607
= 216 563
imp 5609 89
all 5610
imp 5611 89
+ 983 1
= 5613 3352
imp 5614 89
all 5615
imp 5616 89
imp 108 5617
imp 5612 5618
all 5619
= 5613 148
imp 5621 89
all 5622
imp 5623 89
imp 108 5624
imp 493 5625
all 5626
all 5627
spec 157 51 1037
spec 5628 168 5629
spec 5620 112 5630
spec 5608 112 5631
spec 220 17 1037
mp 5598 5632 5633
spec 92 112 1037
mp 5594 5634 5635
mp 5554 5590 5636
mp 5532 5549 5637
mp 5525 5528 5638
mp 460 1037 5639
* 1 5518
+ 5641 127
* 5642 303
+ 5643 5
= 5520 5644
spec 5490 5642 1037
s 470
* 5647 5486
+ 364 5648
* 1 5486
+ 5650 364
* 5651 428
+ 5652 17
= 5649 5653
s 4673
* 4046 512
+ 5656 5
* 5655 5657
+ 512 5658
* 1 5657
+ 5660 512
* 5661 4047
+ 5662 5
= 5659 5663
all 5664
s 4696
* 4081 17
+ 5667 5
* 5666 5668
+ 17 5669
* 1 5668
+ 5671 17
* 5672 4082
+ 5673 5
= 5670 5674
all 5675
all 5676
spec 455 302 1037
spec 5677 127 5678
spec 5665 5 5679
spec 5654 1 5680
mp 5645 5646 5681
intro 5682
mp 5492 5640 5683
intro 5684
mp 5495 1037 5685
= 4751 5500
imp 5687 89
all 5688
imp 5689 89
* 798 1
= 5691 5
imp 5692 89
all 5693
imp 5694 89
+ 690 5
= 5696 898
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 897 5701
imp 5702 89
imp 5695 5703
imp 905 5704
+ 5656 112
* 5434 5706
= 169 3083
imp 5708 89
all 5709
imp 5710 89
+ 3088 17
= 780 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5711 5717
imp 5718 89
* 3083 1
= 5720 5
imp 5721 89
all 5722
imp 5723 89
+ 780 5
= 5725 5712
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5711 5730
imp 5731 89
imp 5724 5732
imp 5719 5733
all 5734
* 782 1
= 5736 5
imp 5737 89
all 5738
imp 5739 89
+ 787 5
= 5741 789
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 786 5746
imp 5747 89
imp 5740 5748
imp 796 5749
all 5750
all 5751
+ 738 5
= 5753 462
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 460 5758
imp 5759 89
imp 474 5760
imp 1381 5761
all 5762
all 5763
all 5764
spec 488 512 1037
spec 5765 364 5766
spec 5752 5 5767
spec 5735 1 5768
spec 5705 5707 5769
mp 528 5770 1037
= 4751 5497
imp 5772 89
all 5773
imp 5774 89
* 1160 519
s 5776
* 5777 127
s 5778
= 5691 5779
imp 5780 89
all 5781
imp 5782 89
* 5779 5
= 5691 5784
imp 5785 89
all 5786
imp 5787 89
imp 5783 5788
= 5720 17
imp 5790 89
all 5791
imp 5792 89
= 5720 69
imp 5794 89
all 5795
imp 5796 89
imp 5793 5797
all 5798
spec 249 999 1037
spec 5799 5434 5800
spec 5789 5706 5801
= 7 512
imp 5803 89
all 5804
imp 5805 89
* 6 519
s 5807
* 5808 1
= 5809 5779
imp 5810 89
all 5811
imp 5812 89
imp 5806 5813
spec 5814 5 1037
mp 511 5815 1037
mp 5775 5802 5816
mp 5690 5771 5817
intro 5818
intro 5819
gen 5820
gen 5821
mp 5512 5686 5822
intro 5823
mp 5515 5521 5824
intro 5825
mp 5483 1037 5826
intro 5827
gen 5828
mp 5442 5465 5829
intro 5830
dne 5831
intro 5832
intro 5833
intro 5834
gen 5835
gen 5836
gen 5837
gen 5838
mp 552 5427 5839
intro 5840
mp 460 1037 1037
intro 5842
intro 5843
mp 468 1037 5844
intro 5845
dne 5846
mp 460 1037 5847
mp 466 1037 1037
intro 5849
intro 5850
mp 468 1037 5851
intro 5852
dne 5853
+ 512 17
= 5855 5466
imp 5856 89
all 5857
imp 5858 89
= 4673 17
imp 5860 89
all 5861
+ 519 112
+ 4087 127
= 5863 5864
imp 5865 89
all 5866
imp 5867 89
* 8 4047
+ 5869 112
= 5855 5870
spec 5866 8 1037
* 18 4082
+ 5873 127
= 876 5874
* 5 4047
+ 5876 112
= 1 519
refl 512
law 5879
subst 5878 512 5877 1037 5880
* 17 4082
+ 5882 127
+ 5883 1
= 5884 5874
= 1 112
* 4082 5
= 1 5887
refl 4673
law 5889
subst 5888 4673 17 1037 5890
refl 17
law 5892
subst 5886 17 4673 5891 5893
+ 5883 5887
= 5895 1
* 127 364
* 1 5897
* 1 364
* 5 5897
* 5 364
+ 5901 112
+ 5900 5902
+ 5 5903
+ 5899 5904
+ 5898 5905
+ 1 5906
= 1 5874
= 5874 1
+ 5900 5901
+ 5 5910
+ 5899 5911
+ 5898 5912
+ 1 5913
+ 5914 112
* 364 512
* 5 5916
* 5 512
* 17 5916
* 17 512
+ 5919 5920
+ 17 5921
+ 5918 5922
+ 5917 5923
+ 5 5924
+ 5925 127
= 5926 1
+ 5913 112
+ 1 5928
+ 5924 127
+ 5 5930
= 5931 8
= 5930 1
+ 5912 112
+ 5898 5934
+ 5923 127
+ 5917 5936
+ 5917 1
= 5937 5938
= 5936 1
+ 5911 112
+ 5899 5941
+ 5922 127
+ 5918 5943
+ 5918 1
= 5944 5945
= 5943 1
+ 5910 112
+ 5 5948
+ 5921 127
+ 17 5950
= 5951 25
+ 5921 1
+ 5920 1
+ 5919 5954
= 5953 5955
* 512 519
* 112 5957
+ 5958 5
+ 5959 1
+ 5958 8
= 5960 5961
all 5962
spec 23 5900 1037
spec 5963 5901 5964
spec 5956 112 5965
refl 5949
law 5967
subst 5952 5948 5903 5966 5968
+ 5922 1
+ 17 5953
= 5970 5971
+ 112 8
= 159 5973
all 5974
spec 23 5 1037
spec 5975 5910 5976
spec 5972 112 5977
subst 5947 5949 5904 5969 5978
refl 5942
law 5980
subst 5946 5941 5904 5979 5981
+ 5923 1
+ 5918 5970
= 5983 5984
* 17 519
+ 5986 5
+ 5987 1
+ 5986 8
= 5988 5989
all 5990
spec 23 5899 1037
spec 5991 5911 5992
spec 5985 112 5993
subst 5940 5942 5905 5982 5994
refl 5935
law 5996
subst 5939 5934 5905 5995 5997
+ 5924 1
+ 5917 5983
= 5999 6000
* 17 5957
+ 6002 5
+ 6003 1
+ 6002 8
= 6004 6005
all 6006
spec 23 5898 1037
spec 6007 5912 6008
spec 6001 112 6009
subst 5933 5935 5906 5998 6010
refl 5929
law 6012
subst 5932 5928 5906 6011 6013
+ 5925 1
+ 5 5999
= 6015 6016
spec 22 5913 1734
spec 6017 112 6018
subst 5927 5929 5907 6014 6019
= 5874 1651
= 5873 1
+ 5897 364
+ 51 6023
* 13 6024
+ 5916 512
+ 51 6026
* 755 6027
= 6028 1
+ 5898 5899
+ 1 6030
+ 6031 5911
+ 5917 5918
+ 5 6033
+ 6034 5922
= 6035 1
+ 6030 5911
+ 1 6037
+ 6033 5922
+ 5 6039
= 6040 8
+ 6033 1
+ 5917 5945
= 6042 6043
spec 6007 5899 6008
spec 6044 5911 6045
refl 6038
law 6047
subst 6041 6037 5913 6046 6048
+ 6034 1
+ 5 6042
= 6050 6051
spec 22 6030 1734
spec 6052 5911 6053
subst 6036 6038 5914 6049 6054
* 1 6024
* 5 6024
+ 6056 6057
* 5 6027
* 17 6027
+ 6059 6060
= 6061 1
+ 6031 6057
+ 6034 6060
= 6064 6050
= 6060 1
* 5 51
* 5 6023
+ 6067 6068
* 17 51
* 17 6026
+ 6070 6071
= 6072 1
+ 5 6068
+ 17 6071
= 6075 25
+ 5916 1
* 17 6077
+ 5919 70
= 6078 6079
* 112 8
+ 148 238
= 6081 6082
all 6083
spec 74 5 1037
spec 6084 5897 6085
spec 6080 364 6086
refl 6074
law 6088
subst 6076 6068 5910 6087 6089
+ 1 6071
= 6072 6091
spec 53 5 1037
refl 6069
law 6094
subst 6092 6067 5 6093 6095
subst 6073 6074 5911 6090 6096
* 17 216
+ 6070 70
= 6098 6099
spec 6084 51 6085
spec 6100 6023 6101
subst 6066 6069 5911 6097 6102
refl 6063
law 6104
subst 6065 6057 5911 6103 6105
+ 1 6060
= 6061 6107
= 6059 1
* 1 6023
+ 52 6110
* 5 6026
+ 6067 6112
= 6113 1
+ 1 6110
+ 5 6112
= 6116 8
* 5 6077
+ 5917 59
= 6118 6119
spec 74 1 1037
spec 73 5897 6121
spec 6120 364 6122
refl 6115
law 6124
subst 6117 6110 6030 6123 6125
+ 1 6112
= 6113 6127
spec 53 1 1037
refl 6111
law 6130
subst 6128 52 1 6129 6131
subst 6114 6115 6031 6126 6132
* 5 216
+ 6067 59
= 6134 6135
spec 73 51 6121
spec 6136 6023 6137
subst 6109 6111 6031 6133 6138
refl 6058
law 6140
subst 6108 6056 6031 6139 6141
subst 6062 6063 6032 6106 6142
* 755 1
+ 59 70
= 6144 6145
spec 80 1 1037
spec 79 5 6147
spec 6146 6024 6148
subst 6029 6058 6032 6143 6149
subst 6029 6032 5914 6055 6150
* 13 4047
* 755 4082
= 6153 6144
= 4082 1
+ 6023 51
+ 6026 51
= 6157 1
+ 51 364
+ 5897 6159
+ 5916 216
+ 51 6077
= 6161 6162
+ 5957 8
+ 5957 1
+ 5 6165
= 6164 6166
all 6167
spec 34 5897 1037
spec 6168 51 6169
spec 6163 364 6170
+ 364 51
+ 5897 6172
+ 512 51
+ 5916 6174
= 6175 6077
+ 1 512
= 3412 6177
spec 15 364 1037
spec 6178 51 6179
refl 6173
law 6181
subst 6176 6172 6159 6180 6182
+ 6026 1
+ 5916 3412
= 6184 6185
+ 5957 5
+ 6187 1
= 6188 6164
all 6189
spec 23 5897 1037
spec 6190 364 6191
spec 6186 51 6192
subst 6158 6173 6160 6183 6193
subst 6158 6160 6024 6171 6194
s 6023
= 1 6157
+ 6023 0
s 6198
+ 6026 0
s 6200
= 6201 193
add0 6023
law 6203
refl 6199
law 6205
subst 6202 6198 6023 6204 6206
addS 6023 0
law 6208
subst 6158 6199 6196 6207 6209
refl 6156
law 6211
subst 6197 6156 6196 6210 6212
= 4082 193
= 4081 1
+ 51 127
* 6216 364
* 6159 512
= 6218 1
+ 364 5897
spec 6178 5897 6179
+ 2800 5897
+ 1087 5916
+ 1 5916
= 6223 6224
spec 56 364 1037
refl 6222
law 6227
subst 6225 2800 364 6226 6228
* 6159 1
* 364 1
+ 55 6231
= 6230 6232
+ 51 5
* 6234 1
+ 55 59
= 6235 6236
all 6237
spec 80 51 1037
spec 6238 127 6239
spec 6233 364 6240
subst 6219 6222 6220 6229 6241
subst 6219 6220 6023 6221 6242
* 1 512
= 4081 6244
= 563 1
+ 127 51
= 3272 4840
spec 15 127 1037
spec 6248 51 6249
= 1 6172
= 6172 1
+ 127 0
s 6253
+ 364 0
s 6255
= 6256 193
add0 127
law 6258
refl 6254
law 6260
subst 6257 6253 127 6259 6261
addS 127 0
law 6263
subst 6252 6254 561 6262 6264
refl 6247
law 6266
subst 6251 6247 561 6265 6267
subst 6246 6247 6216 6250 6268
refl 4046
law 6270
subst 6245 561 6216 6269 6271
subst 6215 6217 6023 6243 6272
refl 4047
law 6274
subst 6214 4046 6023 6273 6275
subst 6155 6196 6156 6213 6276
subst 6155 6156 6024 6195 6277
refl 6152
law 6279
subst 6154 4047 6024 6278 6280
= 5873 4087
spec 5409 1 5410
refl 5869
law 6284
subst 6282 8 13 6283 6285
subst 6022 6152 6025 6281 6286
subst 6022 6025 5914 6151 6287
refl 5870
law 6289
subst 6021 5869 5914 6288 6290
subst 5909 5915 5907 6020 6291
subst 5908 5870 5907 6292 6290
+ 5904 6031
+ 5920 127
+ 5919 6295
+ 17 6296
+ 6297 6034
= 6298 1
+ 5899 5903
+ 5898 6300
+ 1 6301
+ 5 6302
+ 5918 6296
+ 5917 6304
+ 5 6305
+ 17 6306
= 6307 1
+ 5 6301
+ 1 6309
+ 17 6305
+ 5 6311
= 6312 8
= 6311 1
+ 5 6300
+ 5898 6315
+ 17 6304
+ 5917 6317
= 6318 5938
+ 17 5945
+ 5918 25
= 6320 6321
= 5973 1732
all 6323
spec 34 5 1037
spec 6324 5899 6325
spec 6322 5903 6326
refl 6316
law 6328
subst 6319 6315 5905 6327 6329
+ 17 5938
+ 5917 25
= 6331 6332
spec 6324 5898 6325
spec 6333 6300 6334
subst 6314 6316 5906 6330 6335
refl 6310
law 6337
subst 6313 6309 5906 6336 6338
spec 6324 1 6325
spec 32 6301 6340
subst 6308 6310 5907 6339 6341
+ 5903 6031
+ 5 6343
+ 6296 6034
+ 17 6345
= 6346 25
= 6345 1
+ 5899 5902
+ 5898 6349
+ 1 6350
+ 5900 6351
+ 5918 6295
+ 5917 6353
+ 5 6354
+ 5919 6355
= 6356 1
+ 5900 6350
+ 1 6358
+ 5919 6354
+ 5 6360
= 6361 8
= 6360 1
+ 5900 6349
+ 5898 6364
+ 5919 6353
+ 5917 6366
= 6367 5938
+ 5919 5945
+ 5919 1
+ 5918 6370
= 6369 6371
+ 5958 1
+ 5 6373
= 5961 6374
all 6375
spec 34 5900 1037
spec 6376 5899 6377
spec 6372 5902 6378
refl 6365
law 6380
subst 6368 6364 6300 6379 6381
+ 5919 5938
+ 5917 6370
= 6383 6384
spec 6376 5898 6377
spec 6385 6349 6386
subst 6363 6365 6301 6382 6387
refl 6359
law 6389
subst 6362 6358 6301 6388 6390
+ 5919 8
+ 5 6370
= 6392 6393
spec 6376 1 6377
spec 6394 6350 6395
subst 6357 6359 6302 6391 6396
+ 5902 6031
+ 5900 6398
+ 6295 6034
+ 5919 6400
= 6401 6370
= 6400 1
+ 5899 112
+ 5898 6404
+ 1 6405
+ 5901 6406
+ 5918 127
+ 5917 6408
+ 5 6409
+ 5920 6410
= 6411 1
+ 5901 6405
+ 1 6413
+ 5920 6409
+ 5 6415
= 6416 8
= 6415 1
+ 5901 6404
+ 5898 6419
+ 5920 6408
+ 5917 6421
= 6422 5938
+ 5920 5945
+ 5918 5954
= 6424 6425
* 112 519
+ 6427 8
+ 6427 1
+ 5 6429
= 6428 6430
all 6431
spec 34 5901 1037
spec 6432 5899 6433
spec 6426 112 6434
refl 6420
law 6436
subst 6423 6419 6349 6435 6437
+ 5920 5938
+ 5917 5954
= 6439 6440
spec 6432 5898 6433
spec 6441 6404 6442
subst 6418 6420 6350 6438 6443
refl 6414
law 6445
subst 6417 6413 6350 6444 6446
+ 5920 8
+ 5 5954
= 6448 6449
spec 6432 1 6433
spec 6450 6405 6451
subst 6412 6414 6351 6447 6452
+ 112 6031
+ 5901 6454
+ 127 6034
+ 5920 6456
= 6457 5954
= 6456 1
+ 112 6030
+ 1 6460
+ 127 6033
+ 5 6462
= 6463 8
= 6462 1
+ 112 5899
+ 5898 6466
+ 127 5918
+ 5917 6468
= 6469 5938
= 128 1651
spec 15 112 1037
spec 6471 5899 6472
refl 6467
law 6474
subst 6470 6466 6404 6473 6475
+ 127 5938
+ 5917 128
= 6477 6478
+ 364 8
+ 5 3272
= 6480 6481
all 6482
spec 34 112 1037
spec 6483 5898 6484
spec 6479 5899 6485
subst 6465 6467 6405 6476 6486
refl 6461
law 6488
subst 6464 6460 6405 6487 6489
+ 127 8
+ 5 128
= 6491 6492
spec 6483 1 6484
spec 6493 6030 6494
subst 6459 6461 6406 6490 6495
refl 6455
law 6497
subst 6458 6454 6406 6496 6498
+ 6295 1
+ 5920 128
= 6500 6501
+ 6427 5
+ 6503 1
= 6504 6428
all 6505
spec 23 5901 1037
spec 6506 112 6507
spec 6502 6031 6508
subst 6403 6455 6407 6499 6509
subst 6403 6407 6351 6453 6510
refl 6399
law 6512
subst 6402 6398 6351 6511 6513
+ 6296 1
+ 5919 6500
= 6515 6516
spec 5963 5902 5964
spec 6517 6031 6518
subst 6348 6399 6352 6514 6519
subst 6348 6352 6302 6397 6520
refl 6344
law 6522
subst 6347 6343 6302 6521 6523
+ 6297 1
+ 17 6515
= 6525 6526
spec 5975 5903 5976
spec 6527 6031 6528
subst 6299 6344 6303 6524 6529
subst 6299 6303 5907 6342 6530
+ 5904 4673
+ 6297 5887
= 6533 6525
= 5887 1
* 6024 1
* 6027 5
= 6537 1
* 6023 1
+ 55 6539
* 51 5
* 6026 5
+ 6541 6542
= 6543 1
+ 1 6539
+ 5 6542
= 6546 8
= 6542 1
* 5897 1
+ 6549 6231
* 5916 5
* 512 5
+ 6551 6552
= 6553 1
+ 5898 6231
+ 5917 6552
= 6556 5938
* 512 1
= 6558 6244
spec 66 364 1037
spec 6559 1 6560
refl 6555
law 6562
subst 6557 6231 5899 6561 6563
+ 1 6552
= 6553 6565
= 6551 1
* 127 5899
* 364 5918
= 6569 1
* 1 127
* 6571 364
* 5901 1
* 5 6231
= 6573 6574
spec 86 1 1037
spec 85 127 6576
spec 6575 364 6577
* 127 1
* 6579 364
* 364 5
* 6581 512
= 6582 6244
= 6231 5899
spec 66 127 1037
spec 6584 1 6585
refl 6580
law 6587
subst 6583 6579 6571 6586 6588
= 1 6582
* 6581 1
* 364 59
= 6591 6592
* 6552 1
* 512 59
= 6594 6595
all 6596
spec 86 127 1037
spec 6597 1 6598
spec 6593 364 6599
subst 6590 6580 6568 6600 6588
subst 6570 6580 6572 6589 6601
subst 6570 6572 5898 6578 6602
* 127 6231
* 364 6552
= 6605 6231
refl 6604
law 6607
subst 6606 6231 5899 6561 6608
* 5916 1
* 364 6558
= 6610 6611
spec 6597 364 6598
spec 6612 1 6613
subst 6567 6604 6568 6609 6614
subst 6567 6568 5898 6603 6615
refl 6550
law 6617
subst 6566 6549 5898 6616 6618
subst 6554 6555 6030 6564 6619
* 6026 1
+ 6610 6558
= 6621 6622
* 6187 1
* 5957 1
+ 6625 59
= 6624 6626
all 6627
spec 80 5897 1037
spec 6628 364 6629
spec 6623 1 6630
subst 6548 6550 6030 6620 6631
refl 6545
law 6633
subst 6547 6539 6030 6632 6634
+ 1 6542
= 6543 6636
spec 56 1 1037
refl 6540
law 6639
subst 6637 55 1 6638 6640
subst 6544 6545 6031 6635 6641
* 6027 1
+ 55 6621
= 6643 6644
spec 6238 6023 6239
spec 6645 1 6646
subst 6538 6540 6031 6642 6647
= 5887 64
subst 6649 4047 6024 6278 5890
subst 6535 6536 6031 6648 6650
refl 6532
law 6652
subst 6534 4673 6031 6651 6653
+ 1 5887
= 5895 6655
= 5883 1
= 5883 1651
= 5882 1
= 5882 70
refl 5876
law 6661
subst 6660 4047 6024 6278 6662
subst 6659 6057 5911 6103 6663
refl 5877
law 6665
subst 6658 5876 5911 6664 6666
subst 6657 5941 5904 5979 6667
+ 5877 4673
refl 6669
law 6670
subst 6656 5877 5904 6668 6671
subst 5896 6532 6294 6654 6672
subst 5896 6294 5907 6531 6673
subst 5896 5907 5870 6293 6674
subst 5885 4673 17 5894 6675
subst 5875 5877 512 5881 6676
mp 5871 5872 6677
intro 6678
mp 5868 1037 6679
intro 6680
gen 6681
mp 5862 1037 6682
intro 6683
dne 6684
mp 5859 1037 6685
intro 6686
gen 6687
mp 465 5854 6688
intro 6689
dne 6690
mp 479 5848 6691
intro 6692
intro 6693
intro 6694
gen 6695
gen 6696
gen 6697
gen 6698
gen 6699
mp 489 5841 6700
intro 6701
* 127 112
+ 6703 17
* 666 6704
+ 112 6705
= 6706 1
* 5 112
* 1 6708
* 17 112
* 1 6710
* 112 112
* 17 6712
* 1 6713
+ 17 6710
+ 5 6715
+ 6714 6716
+ 6711 6717
+ 6709 6718
+ 64 6719
* 5 6704
+ 6721 112
* 6722 561
+ 6723 17
= 1 6724
= 6724 1
+ 6714 6715
+ 6711 6727
+ 6709 6728
+ 64 6729
+ 6730 5
* 5 17
* 17 127
* 5 6733
* 112 127
* 5 6735
* 127 127
* 112 6737
* 5 6738
+ 112 6735
+ 6739 6740
+ 6736 6741
+ 6734 6742
+ 6732 6743
+ 6744 17
= 6745 1
+ 6729 5
+ 64 6747
+ 6743 17
+ 6732 6749
+ 6732 1
= 6750 6751
= 6749 1
+ 6728 5
+ 6709 6754
+ 6742 17
+ 6734 6756
+ 6734 1
= 6757 6758
= 6756 1
+ 6727 5
+ 6711 6761
+ 6741 17
+ 6736 6763
+ 6736 1
= 6764 6765
= 6763 1
+ 6715 5
+ 6714 6768
+ 6740 17
+ 6739 6770
+ 6739 1
= 6771 6772
= 6770 1
+ 5 6710
+ 17 6775
+ 112 25
+ 17 113
= 6777 6778
all 6493
spec 34 17 1037
spec 6780 5 6781
spec 6779 6710 6782
+ 6710 5
+ 17 6784
+ 6735 17
+ 112 6786
= 6787 113
+ 6735 1
+ 1 6735
= 6789 6790
spec 15 6710 1037
spec 6791 5 6792
refl 6785
law 6794
subst 6788 6784 6775 6793 6795
+ 6740 1
+ 112 6789
= 6797 6798
+ 3499 1
= 6800 6491
all 6801
spec 23 17 1037
spec 6802 6710 6803
spec 6799 5 6804
subst 6774 6785 6776 6796 6805
subst 6774 6776 6716 6783 6806
refl 6769
law 6808
subst 6773 6768 6716 6807 6809
+ 6741 1
+ 6739 6797
= 6811 6812
* 364 364
* 127 6814
* 17 6815
+ 6816 5
+ 6817 1
+ 6816 8
= 6818 6819
all 6820
spec 23 6714 1037
spec 6821 6715 6822
spec 6813 5 6823
subst 6767 6769 6717 6810 6824
refl 6762
law 6826
subst 6766 6761 6717 6825 6827
+ 6742 1
+ 6736 6811
= 6829 6830
* 17 5897
+ 6832 5
+ 6833 1
+ 6832 8
= 6834 6835
all 6836
spec 23 6711 1037
spec 6837 6727 6838
spec 6831 5 6839
subst 6760 6762 6718 6828 6840
refl 6755
law 6842
subst 6759 6754 6718 6841 6843
+ 6743 1
+ 6734 6829
= 6845 6846
* 112 364
* 17 6848
+ 6849 5
+ 6850 1
+ 6849 8
= 6851 6852
all 6853
spec 23 6709 1037
spec 6854 6728 6855
spec 6847 5 6856
subst 6753 6755 6719 6844 6857
refl 6748
law 6859
subst 6752 6747 6719 6858 6860
+ 6744 1
+ 6732 6845
= 6862 6863
+ 6784 1
+ 6710 8
= 6865 6866
all 6867
spec 23 64 1037
spec 6868 6729 6869
spec 6864 5 6870
subst 6746 6748 6720 6861 6871
= 6724 42
= 6723 1
+ 6711 17
+ 64 6875
+ 51 112
* 6876 6877
+ 6736 112
+ 6732 6879
* 6880 6216
= 6881 1
+ 64 6709
+ 6883 6728
+ 6732 6734
+ 6885 1
+ 6732 6758
= 6886 6887
spec 6868 6709 6869
spec 6888 6728 6889
* 64 6877
* 6875 6877
+ 6891 6892
* 6732 6216
* 6879 6216
+ 6894 6895
= 6896 1
+ 6883 6892
+ 6885 6895
= 6899 6886
= 6895 1
+ 6711 6714
+ 6902 6715
+ 6736 6739
+ 6904 1
+ 6736 6772
= 6905 6906
spec 6837 6714 6838
spec 6907 6715 6908
* 6711 6877
* 17 6877
+ 6910 6911
* 6736 6216
* 112 6216
+ 6913 6914
= 6915 1
+ 6902 6911
+ 6904 6914
= 6918 6905
= 6914 1
+ 6070 6710
* 112 51
+ 6922 6735
= 6923 6790
spec 53 17 1037
refl 6921
law 6926
subst 6924 6070 17 6925 6927
* 112 216
+ 6922 238
= 6929 6930
* 127 8
* 127 5
+ 6933 6579
= 6932 6934
all 6935
spec 74 17 1037
spec 6936 51 6937
spec 6931 112 6938
subst 6920 6921 6715 6928 6939
refl 6917
law 6941
subst 6919 6911 6715 6940 6942
+ 1 6914
= 6915 6944
= 6913 1
* 6711 51
* 6711 112
+ 6947 6948
* 6736 51
* 6736 127
+ 6950 6951
= 6952 1
+ 6711 6948
+ 6736 6951
= 6955 6765
= 6951 1
* 6710 112
* 1 6958
* 6735 127
* 5 6960
= 6961 59
* 6735 1
* 112 6579
= 6963 6964
* 6933 1
* 127 59
= 6966 6967
all 6968
spec 86 17 1037
spec 6969 112 6970
spec 6965 112 6971
refl 6959
law 6973
subst 6962 6958 6713 6972 6974
* 6736 1
* 5 6963
= 6976 6977
spec 85 6710 6576
spec 6978 112 6979
subst 6957 6959 6714 6975 6980
refl 6954
law 6982
subst 6956 6948 6714 6981 6983
+ 1 6951
= 6952 6985
spec 53 6711 1037
refl 6949
law 6988
subst 6986 6947 6711 6987 6989
subst 6953 6954 6902 6984 6990
* 6736 216
+ 6950 6976
= 6992 6993
* 6832 8
* 6832 5
* 6832 1
+ 6996 6997
= 6995 6998
all 6999
spec 74 6711 1037
spec 7000 51 7001
spec 6994 112 7002
subst 6946 6949 6902 6991 7003
refl 6912
law 7005
subst 6945 6910 6902 7004 7006
subst 6916 6917 6903 6943 7007
* 6879 1
+ 6976 238
= 7009 7010
* 6833 1
+ 6997 59
= 7012 7013
all 7014
spec 80 6711 1037
spec 7015 17 7016
spec 7011 6877 7017
subst 6901 6912 6903 7008 7018
subst 6901 6903 6728 6909 7019
refl 6898
law 7021
subst 6900 6892 6728 7020 7022
+ 1 6895
= 6896 7024
= 6894 1
* 64 51
* 64 112
+ 7027 7028
* 6732 51
* 6732 127
+ 7030 7031
= 7032 1
+ 64 7028
+ 6732 7031
= 7035 6751
* 6732 1
* 5 70
= 7037 7038
spec 85 5 6576
spec 7039 112 7040
refl 7034
law 7042
subst 7036 7028 6709 7041 7043
+ 1 7031
= 7032 7045
spec 53 64 1037
refl 7029
law 7048
subst 7046 7027 64 7047 7049
subst 7033 7034 6883 7044 7050
* 6732 216
+ 7030 7037
= 7052 7053
* 6710 8
* 6710 5
* 6710 1
+ 7056 7057
= 7055 7058
all 7059
spec 74 64 1037
spec 7060 51 7061
spec 7054 112 7062
subst 7026 7029 6883 7051 7063
refl 6893
law 7065
subst 7025 6891 6883 7064 7066
subst 6897 6898 6884 7023 7067
* 6880 1
+ 7037 7009
= 7069 7070
* 6784 1
+ 7057 59
= 7072 7073
all 7074
spec 80 64 1037
spec 7075 6875 7076
spec 7071 6877 7077
subst 6882 6893 6884 7068 7078
subst 6882 6884 6730 6890 7079
* 6876 283
* 6880 561
= 7082 7069
= 561 1
+ 112 51
spec 6471 51 6472
= 1 6247
= 6247 1
+ 112 0
s 7089
= 6254 193
add0 112
law 7092
refl 7090
law 7094
subst 7091 7089 112 7093 7095
addS 112 0
law 7097
subst 7088 7090 283 7096 7098
refl 7085
law 7100
subst 7087 7085 283 7099 7101
subst 7084 7085 6877 7086 7102
refl 7081
law 7104
subst 7083 283 6877 7103 7105
* 1 561
= 6723 7107
= 6722 1
+ 64 6711
+ 7110 17
+ 6732 6736
+ 7112 1
+ 6732 6765
= 7113 7114
spec 6868 6711 6869
spec 7115 17 7116
= 6722 876
= 6721 1
* 1 6775
* 5 25
+ 6732 59
= 7121 7122
spec 73 5 6121
spec 7123 6710 7124
= 6721 59
= 6704 1
= 6704 42
= 6579 6571
spec 66 112 1037
spec 7129 17 7130
refl 445
law 7132
subst 7128 348 6710 7131 7133
subst 7127 6784 6775 6793 7134
refl 448
law 7136
subst 7126 445 6775 7135 7137
subst 7119 7120 7110 7125 7138
refl 449
law 7140
subst 7118 448 7110 7139 7141
subst 7109 7111 6876 7117 7142
refl 450
law 7144
subst 7108 449 6876 7143 7145
subst 6874 7081 6878 7106 7146
subst 6874 6878 6730 7080 7147
refl 451
law 7149
subst 6873 450 6730 7148 7150
subst 6726 6731 6720 6872 7151
subst 6725 451 6720 7152 7150
+ 6714 6775
+ 6711 7154
+ 6709 7155
+ 64 7156
+ 17 7157
+ 17 6735
+ 6739 7159
+ 6736 7160
+ 6734 7161
+ 6732 7162
+ 112 7163
= 7164 1
+ 17 7156
+ 64 7166
+ 112 7162
+ 6732 7168
= 7169 6751
= 7168 1
+ 17 7155
+ 6709 7172
+ 112 7161
+ 6734 7174
= 7175 6758
= 7174 1
+ 17 7154
+ 6711 7178
+ 112 7160
+ 6736 7180
= 7181 6765
= 7180 1
+ 6714 6776
+ 112 7159
+ 6739 7185
= 7186 6772
refl 7184
law 7188
subst 7187 6776 6716 6783 7189
+ 112 6772
+ 6739 113
= 7191 7192
spec 6780 6714 6781
spec 7193 6775 7194
subst 7183 7184 6717 7190 7195
refl 7179
law 7197
subst 7182 7178 6717 7196 7198
+ 112 6765
+ 6736 113
= 7200 7201
spec 6780 6711 6781
spec 7202 7154 7203
subst 7177 7179 6718 7199 7204
refl 7173
law 7206
subst 7176 7172 6718 7205 7207
+ 112 6758
+ 6734 113
= 7209 7210
spec 6780 6709 6781
spec 7211 7155 7212
subst 7171 7173 6719 7208 7213
refl 7167
law 7215
subst 7170 7166 6719 7214 7216
+ 112 6751
+ 6732 113
= 7218 7219
spec 6780 64 6781
spec 7220 7156 7221
subst 7165 7167 6720 7217 7222
= 6706 113
= 6705 1
* 1 112
+ 1 7226
+ 51 7227
* 7228 6775
* 5 127
+ 5 7230
+ 51 7231
* 7232 7159
= 7233 1
+ 6709 6902
+ 64 7235
+ 6775 7236
+ 6734 6904
+ 6732 7238
+ 7159 7239
= 7240 1
+ 6714 6710
+ 6711 7242
+ 6709 7243
+ 64 7244
+ 5 7245
+ 6739 6735
+ 6736 7247
+ 6734 7248
+ 6732 7249
+ 17 7250
= 7251 1
+ 5 7244
+ 64 7253
+ 17 7249
+ 6732 7255
= 7256 6751
= 7255 1
+ 5 7243
+ 6709 7259
+ 17 7248
+ 6734 7261
= 7262 6758
= 7261 1
+ 5 7242
+ 6711 7265
+ 17 7247
+ 6736 7267
= 7268 6765
+ 17 6772
+ 6739 25
= 7270 7271
spec 6324 6714 6325
spec 7272 6710 7273
refl 7266
law 7275
subst 7269 7265 7154 7274 7276
+ 17 6765
+ 6736 25
= 7278 7279
spec 6324 6711 6325
spec 7280 7242 7281
subst 7264 7266 7155 7277 7282
refl 7260
law 7284
subst 7263 7259 7155 7283 7285
+ 17 6758
+ 6734 25
= 7287 7288
spec 6324 6709 6325
spec 7289 7243 7290
subst 7258 7260 7156 7286 7291
refl 7254
law 7293
subst 7257 7253 7156 7292 7294
+ 17 6751
+ 6732 25
= 7296 7297
spec 6324 64 6325
spec 7298 7244 7299
subst 7252 7254 7157 7295 7300
+ 6710 7236
+ 5 7302
+ 6735 7239
+ 17 7304
= 7305 25
= 7304 1
+ 6710 7235
+ 64 7308
+ 6735 7238
+ 6732 7310
= 7311 6751
= 7310 1
+ 6710 6902
+ 6709 7314
+ 6735 6904
+ 6734 7316
= 7317 6758
= 7316 1
+ 6710 6714
+ 6711 7320
+ 6735 6739
+ 6736 7322
= 7323 6765
spec 6791 6714 6792
refl 7321
law 7326
subst 7324 7320 7242 7325 7327
+ 6735 6765
+ 6736 6789
= 7329 7330
+ 5897 8
+ 5897 1
+ 5 7333
= 7332 7334
all 7335
spec 34 6710 1037
spec 7336 6711 7337
spec 7331 6714 7338
subst 7319 7321 7243 7328 7339
refl 7315
law 7341
subst 7318 7314 7243 7340 7342
+ 6735 6758
+ 6734 6789
= 7344 7345
spec 7336 6709 7337
spec 7346 6902 7347
subst 7313 7315 7244 7343 7348
refl 7309
law 7350
subst 7312 7308 7244 7349 7351
+ 6735 6751
+ 6732 6789
= 7353 7354
spec 7336 64 7337
spec 7355 7235 7356
subst 7307 7309 7245 7352 7357
refl 7303
law 7359
subst 7306 7302 7245 7358 7360
+ 7159 1
+ 17 6789
= 7362 7363
spec 5975 6710 5976
spec 7364 7236 7365
subst 7241 7303 7246 7361 7366
subst 7241 7246 7157 7301 7367
* 51 6775
* 7227 6775
+ 7369 7370
* 51 7159
* 7231 7159
+ 7372 7373
= 7374 1
+ 6775 7370
+ 7159 7373
= 7377 7362
= 7373 1
+ 6709 6714
+ 7110 7380
+ 6734 6739
+ 7112 7382
= 7383 1
+ 6711 7380
+ 64 7385
+ 6736 7382
+ 6732 7387
= 7388 6751
+ 6736 6758
+ 6734 6765
= 7390 7391
+ 6832 1
+ 5 7393
= 6835 7394
all 7395
spec 34 6711 1037
spec 7396 6709 7397
spec 7392 6714 7398
refl 7386
law 7400
subst 7389 7385 7235 7399 7401
spec 7115 7380 7116
subst 7384 7386 7236 7402 7403
* 7226 6775
+ 7120 7405
* 5 7159
* 7230 7159
+ 7407 7408
= 7409 1
+ 7110 7405
+ 7112 7408
= 7412 7113
= 7408 1
* 7226 5
* 7226 6710
+ 7415 7416
* 7230 17
* 7230 6735
+ 7418 7419
= 7420 1
+ 6709 7416
+ 6734 7419
= 7423 6758
= 7419 1
* 112 6710
* 1 7426
* 127 6735
* 5 7428
= 7429 59
= 7428 1
* 348 112
* 6703 127
= 7433 6571
refl 7432
law 7435
subst 7434 348 6710 7131 7436
= 1 7433
* 6703 1
* 127 238
= 7439 7440
all 6593
spec 86 112 1037
spec 7442 17 7443
spec 7441 112 7444
subst 7438 7432 7426 7445 7436
subst 7431 7432 6958 7437 7446
subst 7431 6958 6713 6972 7447
refl 7427
law 7449
subst 7430 7426 6713 7448 7450
* 7230 1
* 5 6579
= 7452 7453
spec 85 112 6576
spec 7454 6710 7455
subst 7425 7427 6714 7451 7456
refl 7422
law 7458
subst 7424 7416 6714 7457 7459
+ 1 7419
= 7420 7461
= 7418 1
* 1 148
* 5 146
= 7465 59
spec 7129 5 7130
refl 7464
law 7468
subst 7466 148 6708 7467 7469
spec 7454 5 7455
subst 7463 7464 6709 7470 7471
refl 7417
law 7473
subst 7462 7415 6709 7472 7474
subst 7421 7422 7380 7460 7475
* 7230 25
+ 7418 7452
= 7477 7478
* 17 364
* 7480 8
* 7480 5
* 7480 1
+ 7482 7483
= 7481 7484
all 7485
spec 74 7226 1037
spec 7486 5 7487
spec 7479 6710 7488
subst 7414 7417 7380 7476 7489
refl 7411
law 7491
subst 7413 7405 7380 7490 7492
+ 1 7408
= 7409 7494
refl 7406
law 7496
subst 7495 7120 7110 7125 7497
subst 7410 7411 7381 7493 7498
* 7231 1
+ 59 7452
= 7500 7501
spec 79 7226 6147
spec 7502 6775 7503
subst 7379 7406 7381 7499 7504
subst 7379 7381 7236 7404 7505
refl 7376
law 7507
subst 7378 7370 7236 7506 7508
+ 1 7373
= 7374 7510
= 7372 1
* 51 6710
+ 6541 7513
* 51 6735
+ 983 7515
= 7516 1
+ 5 7513
+ 17 7515
= 7519 25
spec 56 6710 1037
refl 7518
law 7522
subst 7520 7513 6710 7521 7523
+ 1 7515
= 7516 7525
spec 56 5 1037
refl 7514
law 7528
subst 7526 6541 5 7527 7529
subst 7517 7518 6775 7524 7530
* 51 25
+ 983 55
= 7532 7533
* 51 8
+ 6541 55
= 7535 7536
all 7537
spec 74 51 1037
spec 7538 5 7539
spec 7534 6710 7540
subst 7512 7514 6775 7531 7541
refl 7371
law 7543
subst 7511 7369 6775 7542 7544
subst 7375 7376 7237 7509 7545
* 7232 1
+ 55 7500
= 7547 7548
spec 6238 7227 6239
spec 7549 6775 7550
subst 7234 7371 7237 7546 7551
subst 7234 7237 7157 7368 7552
* 7228 445
* 7232 6704
= 7555 7547
refl 7554
law 7557
subst 7556 445 6775 7135 7558
* 1 6704
= 6705 7560
= 666 1
+ 7227 51
+ 7231 51
= 7564 1
+ 51 7226
+ 1 7566
+ 5 216
+ 51 8
= 7568 7569
spec 34 1 1037
spec 33 51 7571
spec 7570 7226 7572
+ 7226 51
+ 1 7574
+ 7230 51
+ 5 7576
= 7577 8
+ 7230 1
+ 1 7230
= 7579 7580
spec 15 7226 1037
spec 7581 51 7582
refl 7575
law 7584
subst 7578 7574 7566 7583 7585
+ 7231 1
+ 5 7579
= 7587 7588
spec 22 7226 1734
spec 7589 51 7590
subst 7565 7575 7567 7586 7591
subst 7565 7567 7228 7573 7592
s 7227
= 1 7564
+ 7227 0
s 7596
+ 7231 0
s 7598
= 7599 193
add0 7227
law 7601
refl 7597
law 7603
subst 7600 7596 7227 7602 7604
addS 7227 0
law 7606
subst 7565 7597 7594 7605 7607
refl 7563
law 7609
subst 7595 7563 7594 7608 7610
= 666 193
= 568 1
* 6877 1
* 6216 5
= 7615 1
+ 55 238
+ 6541 6933
= 7618 1
+ 1 238
+ 5 6933
= 7621 8
spec 7129 1 7130
refl 7620
law 7624
subst 7622 238 7226 7623 7625
+ 1 6933
= 7618 7627
refl 7617
law 7629
subst 7628 55 1 6638 7630
subst 7619 7620 7227 7626 7631
* 6216 1
+ 55 6579
= 7633 7634
spec 6238 112 6239
spec 7635 1 7636
subst 7616 7617 7227 7632 7637
= 568 64
refl 288
law 7640
subst 7639 283 6877 7103 7641
subst 7613 7614 7227 7638 7642
refl 444
law 7644
subst 7612 288 7227 7643 7645
subst 7562 7594 7563 7611 7646
subst 7562 7563 7228 7593 7647
refl 446
law 7649
subst 7561 444 7228 7648 7650
subst 7225 7554 7229 7559 7651
subst 7225 7229 7157 7553 7652
refl 447
law 7654
subst 7224 446 7157 7653 7655
subst 6707 7158 6720 7223 7656
subst 6707 6720 451 7153 7657
gen 7658
gen 7659
gen 7660
gen 7661
mp 456 6702 7662
intro 7663
imp 423 5438
all 7665
imp 7666 89
all 7667
imp 7668 89
imp 204 7669
all 7670
spec 7670 1 1037
spec 92 1 1037
mp 92 7672 7673
intro 7674
imp 287 5438
all 7676
imp 7677 89
all 7678
imp 7679 89
imp 379 7680
imp 7670 7681
all 7682
= 7 0
imp 7684 89
all 7685
imp 7686 89
imp 7687 434
all 7688
imp 7689 89
all 7690
imp 7691 89
imp 97 7692
ind 7670
* 6 112
s 7695
* 7696 1
* 303 0
s 7698
= 7697 7699
imp 7700 89
all 7701
imp 7702 89
imp 7687 7703
all 7704
spec 7690 0 1037
spec 181 1 1037
imp 97 186
imp 3937 7708
= 665 17
imp 7710 89
all 7711
imp 7712 89
imp 108 3977
imp 7713 7714
all 7715
spec 125 193 1037
spec 7716 0 7717
spec 7709 1 7718
mp 7687 7719 1037
spec 97 1 1037
mp 97 7720 7721
mp 180 7707 7722
intro 7723
dne 7724
intro 7725
gen 7726
mp 7705 7706 7727
intro 7728
intro 7729
mp 7693 7694 7730
spec 4632 5 4633
mp 102 7732 4635
mp 379 7733 1037
mp 204 1037 7734
= 7 561
imp 7736 89
all 7737
imp 7738 89
* 4082 17
s 7740
= 5448 7741
imp 7742 89
all 7743
imp 7744 89
imp 7739 7745
all 7746
imp 7747 89
all 7748
imp 7749 89
* 384 5
= 7751 5655
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
= 113 112
imp 7758 89
all 7759
imp 7760 89
* 514 5
= 7762 5666
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 5431 7769
imp 5594 7770
imp 4080 7771
imp 4073 7772
imp 3594 4130
imp 229 7774
all 7775
* 685 5
s 5691
= 7777 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 379 7785
imp 4211 7786
imp 7776 7787
imp 4126 7788
all 7789
= 216 519
imp 7791 89
all 7792
imp 7793 89
= 59 690
imp 7795 89
all 7796
imp 7797 89
imp 363 7798
imp 229 7799
all 7800
* 3372 5
* 3011 1
s 7803
= 7802 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 379 7811
imp 375 7812
imp 7801 7813
imp 7794 7814
all 7815
all 7816
spec 400 112 1037
spec 7817 17 7818
spec 7790 17 7819
spec 7773 5 7820
mp 359 7821 1037
mp 371 7822 1037
spec 92 17 1037
mp 7761 7823 7824
mp 2717 7825 1037
= 7 563
imp 7827 89
all 7828
imp 7829 89
* 5777 17
s 7831
= 5809 7832
imp 7833 89
all 7834
imp 7835 89
imp 7830 7836
all 7837
imp 7838 89
all 7839
imp 7840 89
= 7 1160
imp 7842 89
all 7843
imp 7844 89
* 3225 1
* 4416 17
s 7847
= 7846 7848
imp 7849 89
all 7850
imp 7851 89
imp 7845 7852
all 7853
imp 7854 89
all 7855
imp 7856 89
* 127 7832
+ 7858 17
* 5777 7859
s 7860
= 5809 7861
imp 7862 89
all 7863
imp 7864 89
imp 7830 7865
all 7866
* 17 5655
+ 7868 1
spec 7855 7869 1037
* 3372 1
= 7871 5
imp 7872 89
all 7873
imp 7874 89
s 5887
* 5497 7876
* 112 7876
+ 7878 5
* 4082 7879
s 7880
= 1 7861
* 5777 1
s 7883
* 127 7884
+ 7885 1
* 5777 7886
s 7887
* 5779 7884
= 7888 7889
* 4416 1
s 7891
* 5 7892
+ 7893 1
* 4416 7894
s 7895
* 4416 5
s 7897
* 7898 7892
= 7896 7899
all 7900
spec 411 4082 1037
spec 7901 112 7902
spec 7890 5 7903
refl 7881
law 7905
subst 7882 7881 7877 7904 7906
imp 1655 89
* 5779 7832
= 5809 7909
imp 7910 89
all 7911
imp 7912 89
* 4416 364
s 7914
= 7871 7915
imp 7916 89
all 7917
imp 7918 89
* 7915 5
= 7871 7920
imp 7921 89
all 7922
imp 7923 89
imp 7919 7924
= 5736 17
imp 7926 89
all 7927
imp 7928 89
= 5736 69
imp 7930 89
all 7931
imp 7932 89
imp 7929 7933
all 7934
* 193 512
s 7936
spec 249 7937 1037
spec 7935 5497 7938
spec 7925 7876 7939
= 7846 7915
imp 7941 89
all 7942
imp 7943 89
imp 5806 7944
spec 7945 1 1037
spec 209 127 5383
spec 252 1 1037
spec 251 127 7948
mp 7830 7949 1037
mp 3408 7947 7950
mp 7908 7951 1037
mp 3223 7946 7952
mp 5813 7940 7953
mp 7913 1037 7954
intro 7955
* 4416 112
s 7957
* 7915 7958
= 7846 7959
imp 7960 89
all 7961
imp 7962 89
subst 910 1 127 1037 2915
* 1160 690
s 7965
* 7966 1
= 7967 5
imp 7968 89
all 7969
imp 7970 89
* 7876 5497
= 1 7909
* 5779 1
* 1 5779
= 7974 7975
spec 66 5497 1037
spec 7976 7876 7977
refl 7877
law 7979
subst 7973 7877 7972 7978 7980
* 3147 1
= 7982 7832
imp 7983 89
all 7984
imp 7985 89
= 7967 7958
imp 7987 89
all 7988
imp 7989 89
* 7958 5
= 7967 7991
imp 7992 89
all 7993
imp 7994 89
imp 7990 7995
* 1530 780
s 7997
* 7998 1
= 7999 17
imp 8000 89
all 8001
imp 8002 89
= 7999 69
imp 8004 89
all 8005
imp 8006 89
imp 8003 8007
all 8008
spec 249 3098 1037
spec 8009 7876 8010
spec 7996 5497 8011
* 3098 17
= 8013 7876
spec 7984 17 1037
mp 8014 8015 1037
intro 8016
mp 7986 8012 8017
subst 7971 7972 7877 7981 8018
subst 7963 127 1 7964 8019
mp 7913 1037 8020
intro 8021
mp 7908 7956 8022
intro 8023
dne 8024
subst 7875 7877 7881 7907 8025
intro 8026
gen 8027
mp 7867 7870 8028
intro 8029
mp 7857 1037 8030
intro 8031
gen 8032
mp 7754 1037 8033
intro 8034
dne 8035
mp 7841 1037 8036
intro 8037
gen 8038
mp 7757 7826 8039
intro 8040
dne 8041
mp 7750 1037 8042
intro 8043
gen 8044
mp 7668 7735 8045
intro 8046
dne 8047
intro 8048
intro 8049
gen 8050
mp 7683 7731 8051
mp 7671 7675 8052
intro 8053
intro 8054
gen 8055
gen 8056
mp 443 7664 8057
intro 8058
s 148
* 17 8060
+ 8061 5
* 112 8062
s 8063
= 8064 1
* 17 17
* 5 8066
* 1 8067
* 1 17
+ 8069 6732
+ 8068 8070
+ 51 8071
s 348
* 8073 8060
= 1 8074
= 8074 1
+ 51 6732
+ 51 8069
* 8077 8078
+ 51 6710
+ 51 6708
* 8080 8081
= 8082 1
+ 8068 6732
+ 8078 8084
* 5 6713
+ 8086 6710
+ 8081 8087
= 8088 1
+ 8069 8084
+ 51 8090
+ 6708 8087
+ 51 8092
= 8093 216
+ 8086 1
+ 6708 8095
+ 6708 1
+ 8086 8097
= 8096 8098
+ 6733 8
+ 6733 1
+ 5 8101
= 8100 8102
all 8103
spec 34 8069 1037
spec 8104 8068 8105
spec 8099 6732 8106
refl 8091
law 8108
subst 8094 8090 8071 8107 8109
+ 8081 1
+ 51 8097
= 8111 8112
+ 6234 1
= 8114 7569
all 8115
spec 23 51 1037
spec 8116 8069 8117
spec 8113 8084 8118
subst 8089 8091 8072 8110 8119
* 51 8078
* 6732 8078
+ 8121 8122
* 51 8081
* 6710 8081
+ 8124 8125
= 8126 1
+ 8078 8122
+ 8081 8125
= 8129 8111
= 8125 1
+ 6732 8068
+ 6710 1
+ 1 6710
= 8133 8134
spec 15 6732 1037
spec 8135 8068 8136
* 6732 8069
+ 7030 8138
* 6710 51
* 6710 6708
+ 8140 8141
= 8142 1
+ 6732 8138
+ 6710 8141
= 8145 8133
= 8141 1
* 1 8066
* 5 8148
* 5 6712
* 17 8150
= 8151 1
* 64 8066
spec 7039 8066 7040
* 59 8066
* 69 6712
* 1 6712
= 8156 8157
= 70 8069
spec 66 5 1037
spec 8159 1 8160
refl 8155
law 8162
subst 8158 59 64 8161 8163
= 1 8156
* 148 1
* 112 59
= 8166 8167
all 8168
spec 86 5 1037
spec 8169 1 8170
spec 84 8066 8171
subst 8165 8155 8149 8172 8163
subst 8152 8155 8153 8164 8173
subst 8152 8153 8068 8154 8174
* 17 8069
* 5 8176
* 112 6708
* 17 8178
= 8179 70
= 8178 1
* 8069 17
* 6708 1
* 5 238
= 8183 8184
spec 85 17 6576
spec 8185 17 8186
* 70 17
* 148 112
= 8189 7226
= 238 7226
spec 66 17 1037
spec 8191 1 8192
refl 8188
law 8194
subst 8190 70 8069 8193 8195
= 1 8189
spec 6969 1 6970
spec 8168 17 8198
subst 8197 8188 8176 8199 8195
subst 8181 8188 8182 8196 8200
subst 8181 8182 8148 8187 8201
refl 8177
law 8203
subst 8180 8176 8148 8202 8204
* 17 238
= 7057 8206
spec 8169 17 8170
spec 8207 8069 8208
subst 8147 8177 8149 8205 8209
subst 8147 8149 8068 8175 8210
refl 8144
law 8212
subst 8146 8138 8068 8211 8213
+ 1 8141
= 8142 8215
spec 53 6732 1037
refl 8139
law 8218
subst 8216 7030 6732 8217 8219
subst 8143 8144 8132 8214 8220
* 6710 216
+ 8140 7057
= 8222 8223
* 6735 8
* 6735 5
+ 8226 6963
= 8225 8227
all 8228
spec 74 6732 1037
spec 8229 51 8230
spec 8224 8069 8231
subst 8131 8139 8132 8221 8232
subst 8131 8132 8084 8137 8233
refl 8128
law 8235
subst 8130 8122 8084 8234 8236
+ 1 8125
= 8126 8238
= 8124 1
* 51 51
* 51 8069
+ 8241 8242
* 51 6708
+ 8241 8244
= 8245 1
+ 51 8242
+ 51 8244
= 8248 216
spec 56 8069 1037
refl 8247
law 8251
subst 8249 8242 8069 8250 8252
+ 1 8244
= 8245 8254
spec 56 51 1037
refl 8243
law 8257
subst 8255 8241 51 8256 8258
subst 8246 8247 8078 8253 8259
* 51 216
+ 8241 55
= 8261 8262
spec 7538 51 7539
spec 8263 8069 8264
subst 8240 8243 8078 8260 8265
refl 8123
law 8267
subst 8239 8121 8078 8266 8268
subst 8127 8128 8085 8237 8269
* 8080 1
+ 55 7057
= 8271 8272
spec 6238 6732 6239
spec 8273 8078 8274
subst 8083 8123 8085 8270 8275
subst 8083 8085 8072 8120 8276
* 8077 402
* 8080 8060
= 8279 8271
= 8060 1
+ 8069 51
+ 1 6708
= 8097 8283
spec 15 8069 1037
spec 8284 51 8285
s 8069
+ 6708 51
= 1 8288
= 8288 1
+ 8069 0
s 8291
+ 6708 0
s 8293
= 8294 193
add0 8069
law 8296
refl 8292
law 8298
subst 8295 8291 8069 8297 8299
addS 8069 0
law 8301
subst 8290 8292 8287 8300 8302
refl 8282
law 8304
subst 8289 8282 8287 8303 8305
= 8060 193
refl 402
law 8308
subst 8307 70 8069 8193 8309
subst 8281 8287 8282 8306 8310
subst 8281 8282 8078 8286 8311
refl 8278
law 8313
subst 8280 402 8078 8312 8314
* 1 8060
= 8074 8316
= 8073 1
+ 6732 51
spec 8135 51 8136
s 6732
+ 6710 51
= 1 8322
= 8322 1
+ 6732 0
s 8325
+ 6710 0
s 8327
= 8328 193
add0 6732
law 8330
refl 8326
law 8332
subst 8329 8325 6732 8331 8333
addS 6732 0
law 8335
subst 8324 8326 8321 8334 8336
refl 8319
law 8338
subst 8323 8319 8321 8337 8339
= 8073 193
spec 8191 5 8192
refl 407
law 8343
subst 8341 69 6732 8342 8344
subst 8318 8321 8319 8340 8345
subst 8318 8319 8077 8320 8346
refl 408
law 8348
subst 8317 407 8077 8347 8349
subst 8076 8278 8079 8315 8350
subst 8076 8079 8072 8277 8351
subst 8075 408 8072 8352 8349
+ 8071 51
+ 6708 6710
+ 8086 8355
+ 8356 51
= 8357 1
+ 51 8070
+ 8068 8359
+ 8086 216
+ 51 8095
= 8361 8362
* 17 6738
+ 8364 8
+ 8364 1
+ 5 8366
= 8365 8367
all 8368
spec 34 8068 1037
spec 8369 51 8370
spec 8363 8070 8371
+ 8070 51
+ 8068 8373
+ 8355 51
+ 8086 8375
= 8376 8095
= 8375 1
+ 8069 8077
+ 6708 216
= 8380 8112
spec 8104 51 8105
spec 8381 6732 8382
+ 8069 8319
+ 6708 8322
= 8385 8097
refl 8384
law 8387
subst 8386 8319 8077 8320 8388
+ 8355 1
+ 6708 8133
= 8390 8391
+ 6733 5
+ 8393 1
= 8394 8100
all 8395
spec 23 8069 1037
spec 8396 6732 8397
spec 8392 51 8398
subst 8378 8384 8379 8389 8399
subst 8378 8379 8359 8383 8400
refl 8374
law 8402
subst 8377 8373 8359 8401 8403
+ 8356 1
+ 8086 8390
= 8405 8406
+ 8364 5
+ 8408 1
= 8409 8365
all 8410
spec 23 8068 1037
spec 8411 8070 8412
spec 8407 51 8413
subst 8358 8374 8360 8404 8414
subst 8358 8360 8072 8372 8415
s 8071
= 1 8357
+ 8071 0
s 8419
+ 8356 0
s 8421
= 8422 193
add0 8071
law 8424
refl 8420
law 8426
subst 8423 8419 8071 8425 8427
addS 8071 0
law 8429
subst 8358 8420 8417 8428 8430
refl 8354
law 8432
subst 8418 8354 8417 8431 8433
= 8064 193
= 8063 1
* 1 6732
+ 8437 5
+ 1 8438
* 17 8439
* 5 6710
+ 8441 17
+ 5 8442
* 112 8443
= 8444 1
* 17 8438
+ 70 8446
* 112 8442
+ 148 8448
= 8449 1
+ 8069 8446
+ 6708 8448
= 8452 8097
= 8448 1
* 17 8437
+ 8455 69
* 112 8441
+ 8457 348
= 8458 1
+ 8068 69
+ 8086 348
= 8461 8095
refl 8460
law 8463
subst 8462 69 6732 8342 8464
+ 1 348
= 8458 8466
= 8457 1
* 17 6732
* 1 8469
* 5 7426
= 8471 59
= 7426 1
* 6732 17
spec 8207 17 8208
* 69 17
= 7432 7226
refl 8476
law 8478
subst 8477 69 6732 8342 8479
= 1 7432
* 348 1
* 112 70
= 8482 8483
spec 6969 5 6970
spec 8484 17 8485
subst 8481 8476 8469 8486 8479
subst 8473 8476 8474 8480 8487
subst 8473 8474 8067 8475 8488
refl 8470
law 8490
subst 8472 8469 8067 8489 8491
* 8069 6732
spec 8185 6732 8186
* 70 6732
* 148 6710
= 8496 6711
refl 8495
law 8498
subst 8497 70 8069 8193 8499
= 1 8496
spec 8168 6732 8198
subst 8501 8495 8455 8502 8499
subst 8468 8495 8493 8500 8503
subst 8468 8493 8470 8494 8504
subst 8468 8470 8068 8492 8505
refl 8456
law 8507
subst 8467 8455 8068 8506 8508
subst 8459 8460 8084 8465 8509
+ 8441 1
* 112 8511
+ 8457 238
= 8512 8513
spec 6936 8437 6937
spec 8514 5 8515
subst 8454 8456 8084 8510 8516
refl 8451
law 8518
subst 8453 8446 8084 8517 8519
+ 1 8448
= 8449 8521
refl 8447
law 8523
subst 8522 70 8069 8193 8524
subst 8450 8451 8090 8520 8525
spec 6936 1 6937
spec 6083 8438 8527
subst 8445 8447 8090 8526 8528
subst 8445 8090 8071 8107 8529
= 8063 238
= 8062 1
+ 8438 1
+ 8442 5
= 8534 1
+ 8437 13
+ 8441 8
+ 5 8511
= 8537 8538
* 17 6735
+ 8540 8
+ 8540 1
+ 5 8542
= 8541 8543
all 8544
spec 34 8437 1037
spec 8545 1 8546
spec 8539 5 8547
+ 8437 8
+ 8441 18
= 8550 8511
refl 8549
law 8552
subst 8551 8 13 6283 8553
+ 8442 1
+ 8441 25
= 8555 8556
+ 8540 5
+ 8558 1
= 8559 8541
all 8560
spec 23 8437 1037
spec 8561 5 8562
spec 8557 1 8563
subst 8535 8549 8536 8554 8564
subst 8535 8536 8439 8548 8565
= 8062 13
= 8061 1
* 5 8078
* 17 8081
= 8570 1
+ 5 8437
spec 5409 8437 5410
* 5 8069
+ 6067 8574
* 17 6708
+ 6070 8576
= 8577 1
+ 5 8574
+ 17 8576
= 8580 25
= 8576 1
* 64 17
spec 7039 17 7040
* 59 17
* 69 112
= 8586 7226
refl 8585
law 8588
subst 8587 59 64 8161 8589
= 1 8586
spec 84 17 8171
subst 8591 8585 8574 8592 8589
subst 8582 8585 8583 8590 8593
subst 8582 8583 8437 8584 8594
refl 8579
law 8596
subst 8581 8574 8437 8595 8597
+ 1 8576
= 8577 8599
refl 8575
law 8601
subst 8600 6067 5 6093 8602
subst 8578 8579 8572 8598 8603
spec 6100 8069 6101
subst 8571 8575 8572 8604 8605
subst 8571 8572 8438 8573 8606
= 8061 70
refl 403
law 8609
subst 8608 402 8078 8312 8610
subst 8568 8569 8438 8607 8611
refl 404
law 8613
subst 8567 403 8438 8612 8614
subst 8532 8533 8439 8566 8615
refl 405
law 8617
subst 8531 404 8439 8616 8618
subst 8436 8440 8071 8530 8619
refl 406
law 8621
subst 8435 405 8071 8620 8622
subst 8065 8417 8354 8434 8623
subst 8065 8354 8072 8416 8624
subst 8065 8072 408 8353 8625
gen 8626
gen 8627
gen 8628
mp 412 8059 8629
intro 8630
* 2831 5
* 3098 1
s 8633
= 8632 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
= 58 364
imp 8642 89
all 8643
spec 4079 193 1037
spec 220 1 1037
mp 220 8645 8646
imp 635 186
imp 3903 8648
spec 7716 17 7717
spec 8649 112 8650
+ 193 5
= 8652 17
spec 421 5 1037
+ 6 17
= 8655 1
+ 51 13
+ 168 5
= 1 8658
= 8658 1
+ 51 17
+ 8661 5
= 8662 1
+ 51 18
= 8664 216
refl 7569
law 8666
subst 8665 8 13 6283 8667
+ 8661 1
+ 51 25
= 8669 8670
spec 8116 5 8117
spec 8671 1 8672
subst 8663 7569 8657 8668 8673
= 8658 13
= 168 1
+ 5 51
spec 5409 51 5410
+ 17 51
= 1 8679
= 8679 1
+ 17 0
s 8682
= 8683 193
add0 5
law 8685
refl 2923
law 8687
subst 8684 2922 5 8686 8688
addS 5 0
law 8690
subst 8681 2923 6 8689 8691
refl 8677
law 8693
subst 8680 8677 6 8692 8694
subst 8676 8677 6234 8678 8695
refl 7
law 8697
subst 8675 6 6234 8696 8698
subst 8660 8114 8657 8674 8699
subst 8659 7 8657 8700 8698
+ 216 5
spec 8116 1 8117
spec 8115 5 8703
= 8655 42
= 6 1
+ 1 51
spec 15 1 1037
spec 14 51 8708
= 1 8677
= 8677 1
s 2910
= 2923 193
add0 1
law 8714
refl 8712
law 8716
subst 8713 2910 1 8715 8717
addS 1 0
law 8719
subst 8711 8712 193 8718 8720
refl 8707
law 8722
subst 8710 8707 193 8721 8723
subst 8706 8707 216 8709 8724
refl 8652
law 8726
subst 8705 193 216 8725 8727
subst 8656 8702 8657 8704 8728
subst 8656 8657 7 8701 8729
subst 8656 7 17 1037 8730
mp 8653 8654 8731
intro 8732
mp 423 8651 8733
mp 3250 8734 1037
mp 5431 8647 8735
* 4237 5
s 7982
= 8737 8738
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
* 2831 1
* 2830 2830
* 2830 8747
s 8748
= 8746 8749
imp 8750 89
all 8751
= 216 2830
imp 8753 89
all 8754
imp 8755 89
spec 346 380 1037
= 216 568
imp 8758 89
all 8759
imp 8760 89
imp 229 8761
imp 5602 8762
spec 236 168 1037
spec 8763 364 8764
mp 5598 8765 5633
mp 4126 8766 1037
mp 8756 8757 8767
* 563 690
s 8769
* 8770 5
s 7967
= 8771 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
* 561 17
* 561 4236
* 8780 8781
+ 8782 5
* 4237 8783
= 8784 8738
imp 8785 89
all 8786
imp 8787 89
* 283 5
* 283 2830
* 8789 8790
+ 8791 1
spec 8777 8792 1037
* 2831 8792
* 3098 8791
s 8795
= 8794 8796
spec 8786 8791 1037
= 8784 1
* 2831 8791
+ 8800 8746
* 4237 8782
+ 8802 8737
= 8803 1
+ 8800 8749
* 4236 4236
* 4236 8806
s 8807
+ 8802 8808
= 8809 1
* 513 8791
s 8811
+ 8800 8812
* 797 8782
s 8814
+ 8802 8815
= 8816 1
+ 2831 513
* 8818 8791
s 8819
+ 4237 797
* 8821 8782
s 8822
* 1 8782
s 8824
= 8823 8825
= 1 3147
= 3147 1
+ 283 168
* 8829 512
s 8830
+ 561 283
* 8832 519
s 8833
= 8834 1
+ 2830 513
s 8836
= 1 8821
+ 4237 1
+ 4236 1
s 8840
= 8839 8841
spec 11 2830 1037
spec 8842 513 8843
refl 8818
law 8845
subst 8838 8818 8837 8844 8846
= 8834 193
* 8832 1
+ 571 288
= 8849 8850
+ 563 5
* 8852 1
+ 4851 59
= 8853 8854
all 8855
spec 80 283 1037
spec 8856 168 8857
spec 8851 512 8858
refl 8831
law 8860
subst 8848 8830 8836 8859 8861
subst 8835 8837 8818 8847 8862
* 1 519
s 8864
= 3147 8865
+ 283 17
s 8867
= 1 8832
addS 283 17
law 8870
refl 8829
law 8872
subst 8869 8829 8868 8871 8873
= 563 193
+ 561 112
= 1 8876
refl 8867
law 8878
subst 8877 8867 127 1037 8879
refl 561
law 8881
subst 8875 127 8867 8880 8882
subst 6246 8868 8829 8874 8883
refl 3098
law 8885
subst 8866 561 8829 8884 8886
subst 8828 8831 8818 8863 8887
subst 8827 3098 8818 8888 8886
refl 8820
law 8890
subst 8826 8818 3098 8889 8891
+ 8800 8811
s 8893
+ 8802 8814
s 8895
= 8896 193
= 1 8822
* 8821 1
* 4237 1
* 797 1
+ 8900 8901
= 8899 8902
+ 8770 5
* 8904 1
* 8770 1
+ 8906 59
= 8905 8907
all 8908
spec 80 2831 1037
spec 8909 513 8910
spec 8903 8791 8911
refl 8819
law 8913
subst 8898 8819 8893 8912 8914
refl 8894
law 8916
subst 8897 8893 8819 8915 8917
addS 8800 8811
law 8919
subst 8817 8894 8820 8918 8920
subst 8817 8820 8796 8892 8921
+ 8802 193
= 8809 8923
= 1 8814
= 8814 1
* 168 8789
* 512 8790
* 8927 8928
* 519 8781
* 1 8930
= 8931 8807
* 283 8780
= 1 8933
= 8933 1
* 168 5
* 283 8936
* 283 17
* 561 8938
= 8939 571
refl 8937
law 8941
subst 8940 8936 512 1037 8942
+ 8441 6708
+ 6732 8944
+ 5 8945
= 1 8939
= 8939 1
+ 5 6732
* 6877 8949
* 6216 6715
= 8951 1
+ 8949 8944
+ 6715 1
+ 17 8133
= 8954 8955
spec 5975 6732 5976
spec 8956 8944 8957
* 51 8949
* 112 8949
+ 8959 8960
* 51 6715
* 127 6715
+ 8962 8963
= 8964 1
+ 8949 8960
+ 6715 8963
= 8967 8954
= 8963 1
+ 6708 8441
+ 1 6733
= 8101 8971
spec 15 6708 1037
spec 8972 8441 8973
* 112 6732
+ 148 8975
* 127 6710
+ 146 8977
= 8978 1
+ 6708 8975
+ 6733 8977
= 8981 8101
= 8977 1
* 5 348
* 17 6703
= 8985 70
refl 8984
law 8987
subst 8986 348 6710 7131 8988
* 6708 17
* 6733 1
* 17 6579
= 8991 8992
spec 8169 112 8170
spec 8993 17 8994
* 148 17
* 146 112
= 8997 7226
refl 8996
law 8999
subst 8998 148 6708 7467 9000
= 1 8997
* 146 1
* 127 70
= 9003 9004
spec 7442 5 7443
spec 9005 17 9006
subst 9002 8996 8975 9007 9000
subst 8983 8996 8990 9001 9008
subst 8983 8990 8984 8995 9009
subst 8983 8984 8441 8989 9010
refl 8980
law 9012
subst 8982 8975 8441 9011 9013
+ 1 8977
= 8978 9015
refl 8976
law 9017
subst 9016 148 6708 7467 9018
subst 8979 8980 8970 9014 9019
* 127 25
+ 146 6579
= 9021 9022
* 364 8
+ 6581 6231
= 9024 9025
all 9026
spec 74 112 1037
spec 9027 5 9028
spec 9023 6732 9029
subst 8969 8976 8970 9020 9030
subst 8969 8970 8944 8974 9031
refl 8966
law 9033
subst 8968 8960 8944 9032 9034
+ 1 8963
= 8964 9036
= 8962 1
* 51 6732
+ 6541 9039
+ 983 7513
= 9041 1
+ 5 9039
+ 17 7513
= 9044 25
spec 56 6732 1037
refl 9043
law 9047
subst 9045 9039 6732 9046 9048
+ 1 7513
= 9041 9050
refl 9040
law 9052
subst 9051 6541 5 7527 9053
subst 9042 9043 8949 9049 9054
spec 7534 6732 7540
subst 9038 9040 8949 9055 9056
refl 8961
law 9058
subst 9037 8959 8949 9057 9059
subst 8965 8966 8953 9035 9060
spec 7635 8949 7636
subst 8952 8961 8953 9061 9062
subst 8952 8953 8946 8958 9063
* 6877 8936
* 6216 8938
= 9066 7633
= 8938 1
* 8661 5
* 6877 17
= 9070 1
+ 6541 69
+ 983 348
= 9073 1
+ 5 69
+ 17 348
= 9076 25
refl 9075
law 9078
subst 9077 69 6732 8342 9079
= 9073 8466
refl 9072
law 9082
subst 9081 6541 5 7527 9083
subst 9074 9075 8949 9080 9084
= 7614 7617
spec 6238 17 6239
spec 9086 5 9087
subst 9071 9072 8949 9085 9088
= 8938 8069
= 283 1
spec 3707 51 3708
= 1 7085
= 7085 1
= 7090 193
add0 17
law 9096
refl 8683
law 9098
subst 9095 8682 17 9097 9099
addS 17 0
law 9101
subst 9094 8683 168 9100 9102
refl 8679
law 9104
subst 9093 8679 168 9103 9105
subst 9091 8679 8661 9092 9106
refl 8936
law 9108
subst 9090 168 8661 9107 9109
subst 9068 9069 8949 9089 9110
refl 9065
law 9112
subst 9067 8936 8949 9111 9113
* 1 8938
= 8939 9115
subst 9116 283 6877 7103 8942
subst 8948 9065 8950 9114 9117
subst 8948 8950 8946 9064 9118
subst 8947 8937 8946 9119 8942
+ 5 6708
* 8661 9121
+ 17 6733
* 6877 9123
= 9124 1
+ 6732 8441
+ 9121 9126
+ 6710 8540
+ 9123 9128
= 9129 1
+ 6708 9126
+ 5 9131
+ 6733 9128
+ 17 9133
= 9134 25
= 9133 1
+ 6732 8970
+ 6733 8540
+ 6710 9138
= 9139 8133
refl 9137
law 9141
subst 9140 8970 8944 8974 9142
+ 6733 8133
+ 6710 8101
= 9144 9145
+ 6848 8
+ 6848 1
+ 5 9148
= 9147 9149
all 9150
spec 34 6708 1037
spec 9151 6732 9152
spec 9146 8441 9153
subst 9136 9137 8945 9143 9154
refl 9132
law 9156
subst 9135 9131 8945 9155 9157
+ 9123 1
+ 17 8101
= 9159 9160
spec 5975 6708 5976
spec 9161 9126 9162
subst 9130 9132 8946 9158 9163
* 51 9121
* 17 9121
+ 9165 9166
* 51 9123
* 112 9123
+ 9168 9169
= 9170 1
+ 9121 9166
+ 9123 9169
= 9173 9159
= 9169 1
+ 69 8576
* 112 6733
+ 348 9177
= 9178 1
+ 6732 8576
+ 6710 9177
= 9181 8133
= 9177 1
* 6732 112
spec 8207 112 8208
* 348 127
= 9186 6571
refl 8586
law 9188
subst 9187 69 6732 8342 9189
= 1 9186
spec 8484 112 8485
subst 9191 8586 8576 9192 9189
subst 9183 8586 9184 9190 9193
subst 9183 9184 8441 9185 9194
refl 9180
law 9196
subst 9182 8576 8441 9195 9197
+ 1 9177
= 9178 9199
refl 9176
law 9201
subst 9200 69 6732 8342 9202
subst 9179 9180 9126 9198 9203
* 112 25
+ 348 238
= 9205 9206
spec 6936 5 6937
spec 9207 6708 9208
subst 9175 9176 9126 9204 9209
refl 9172
law 9211
subst 9174 9166 9126 9210 9212
+ 1 9169
= 9170 9214
= 9168 1
+ 6541 8244
* 51 6733
+ 983 9218
= 9219 1
+ 5 8244
+ 17 9218
= 9222 25
spec 56 6708 1037
refl 9221
law 9225
subst 9223 8244 6708 9224 9226
+ 1 9218
= 9219 9228
refl 9217
law 9230
subst 9229 6541 5 7527 9231
subst 9220 9221 9121 9227 9232
spec 7534 6708 7540
subst 9216 9217 9121 9233 9234
refl 9167
law 9236
subst 9215 9165 9121 9235 9237
subst 9171 9172 9127 9213 9238
spec 9086 9121 9087
subst 9125 9167 9127 9239 9240
subst 9125 9127 8946 9164 9241
* 8661 8789
* 6877 8780
= 9244 7614
= 8780 1
* 6877 5
* 6216 17
= 9248 1
+ 6541 148
+ 983 146
= 9251 1
+ 5 148
+ 17 146
= 9254 25
refl 9253
law 9256
subst 9255 148 6708 7467 9257
+ 1 146
= 9251 9259
refl 9250
law 9261
subst 9260 6541 5 7527 9262
subst 9252 9253 9121 9258 9263
spec 7635 5 7636
subst 9249 9250 9121 9264 9265
= 8780 8069
refl 8789
law 9268
subst 9267 283 6877 7103 9269
subst 9246 9247 9121 9266 9270
refl 9243
law 9272
subst 9245 8789 9121 9271 9273
* 1 8780
= 8933 9275
refl 8927
law 9277
subst 9276 168 8661 9107 9278
subst 8935 9243 9122 9274 9279
subst 8935 9122 8946 9242 9280
subst 8935 8946 8937 9120 9281
subst 8935 8937 2830 8943 9282
subst 8934 8927 2830 9283 9278
* 4236 1
= 9285 8807
= 1 8930
= 8930 1
* 512 283
* 9289 2830
* 519 561
* 9291 4236
* 1 4236
= 9292 9293
* 519 1
= 9295 8864
spec 66 512 1037
spec 9296 283 9297
refl 9290
law 9299
subst 9294 9289 2830 9298 9300
= 1 9292
* 9291 1
* 519 571
= 9303 9304
* 690 5
* 9306 1
* 690 59
= 9307 9308
all 9309
spec 86 512 1037
spec 9310 283 9311
spec 9305 2830 9312
subst 9302 9290 8928 9313 9300
subst 9288 9290 8747 9301 9314
refl 8928
law 9316
subst 9287 8928 8747 9315 9317
refl 8748
law 9319
subst 9286 8747 8928 9318 9320
subst 8932 2830 8927 9284 9321
* 8780 1
* 797 9323
* 8933 9295
= 9324 9325
* 3082 59
* 690 1
* 568 9328
= 9327 9329
all 9330
* 4848 59
* 3352 70
= 9332 9333
all 9334
all 9335
spec 354 168 1037
spec 9336 512 9337
spec 9331 8789 9338
spec 9326 8790 9339
subst 8926 8929 8748 9322 9340
refl 8811
law 9342
subst 8925 8811 8748 9341 9343
refl 8805
law 9345
subst 8924 8748 8811 9344 9346
subst 8810 8813 8796 8922 9347
+ 8802 1
= 8803 9349
refl 8801
law 9351
subst 9350 8746 8749 1037 9352
subst 8804 8805 8796 9348 9353
+ 8782 1
* 4237 9355
+ 8802 8900
= 9356 9357
* 8770 8
+ 8771 8906
= 9359 9360
all 9361
spec 74 2831 1037
spec 9362 8791 9363
spec 9358 1 9364
subst 8799 8801 8796 9354 9365
mp 8797 8798 9366
intro 9367
mp 8788 8793 9368
intro 9369
mp 8779 1037 9370
intro 9371
gen 9372
mp 8752 8768 9373
intro 9374
dne 9375
mp 8745 1037 9376
intro 9377
gen 9378
mp 8644 8736 9379
intro 9380
dne 9381
mp 8641 1037 9382
intro 9383
gen 9384
mp 378 1037 9385
intro 9386
dne 9387
intro 9388
intro 9389
intro 9390
intro 9391
gen 9392
gen 9393
gen 9394
gen 9395
mp 401 8631 9396
intro 9397
* 6703 69
= 9399 1
* 112 83
* 112 69
* 127 9402
= 9403 1
* 112 7038
* 146 148
= 1 9406
spec 9005 70 9006
refl 350
law 9409
subst 9407 350 9405 9408 9410
= 9403 6579
= 9402 1
* 17 148
= 1 9414
= 9414 1
= 9414 70
refl 7038
law 9418
subst 9417 70 8069 8193 9419
subst 9416 8574 8437 8595 9420
subst 9415 7038 8437 9421 9419
* 17 64
= 8975 1
* 1 69
= 8984 59
refl 9425
law 9427
subst 9426 69 6732 8342 9428
* 8069 5
spec 8185 5 8186
* 70 5
= 8996 8069
refl 9432
law 9434
subst 9433 70 8069 8193 9435
= 1 8996
spec 8168 5 8198
subst 9437 9432 9423 9438 9435
subst 9424 9432 9430 9436 9439
subst 9424 9430 9425 9431 9440
subst 9424 9425 8437 9429 9441
= 9402 238
refl 83
law 9444
subst 9443 59 64 8161 9445
subst 9413 9423 8437 9442 9446
subst 9413 8437 7038 9422 9447
refl 9401
law 9449
subst 9412 83 7038 9448 9450
subst 9404 9405 350 9411 9451
spec 7441 59 7444
subst 9400 9401 350 9452 9453
gen 9454
gen 9455
gen 9456
gen 9457
mp 355 9398 9458
intro 9459
spec 337 1 1037
mp 229 9461 1037
* 168 1
* 17 8066
s 9464
= 9463 9465
imp 9466 89
all 9467
imp 9468 89
s 59
* 6 9470
= 9471 341
spec 9467 9470 1037
s 64
* 193 9474
* 1 1
* 1 9476
s 9477
= 9475 9478
subst 1138 5 193 1037 1140
s 6
* 6 5
s 9482
* 9481 9483
= 9484 1
+ 9476 9477
+ 9476 9486
+ 9476 9487
+ 1 9488
+ 1 9489
+ 1 9490
+ 51 9491
+ 51 9492
* 193 193
* 193 9494
s 9495
* 6 6
* 6 9497
s 9498
= 1 9499
= 9499 1
+ 9492 51
+ 339 340
+ 339 9503
+ 339 9504
+ 5 9505
+ 5 9506
+ 5 9507
+ 51 9508
+ 9509 51
= 9510 1
+ 9491 51
+ 51 9512
+ 9508 51
+ 51 9514
= 9515 216
= 9514 1
+ 51 9490
+ 1 9518
spec 7570 9490 7572
+ 9490 51
+ 1 9521
+ 9507 51
+ 5 9523
= 9524 8
= 9523 1
+ 51 9489
+ 1 9527
spec 7570 9489 7572
+ 9489 51
+ 1 9530
+ 9506 51
+ 5 9532
= 9533 8
= 9532 1
+ 51 9488
+ 1 9536
spec 7570 9488 7572
+ 9488 51
+ 1 9539
+ 9505 51
+ 5 9541
= 9542 8
= 9541 1
+ 51 9487
+ 9476 9545
+ 339 216
+ 339 1
+ 51 9548
= 9547 9549
+ 8066 8
+ 8066 1
+ 5 9552
= 9551 9553
all 9554
spec 34 9476 1037
spec 9555 51 9556
spec 9550 9487 9557
+ 9487 51
+ 9476 9559
+ 9504 51
+ 339 9561
= 9562 9548
= 9561 1
+ 51 9486
+ 9476 9565
spec 9550 9486 9557
+ 9486 51
+ 9476 9568
+ 9503 51
+ 339 9570
= 9571 9548
= 9570 1
+ 51 9477
+ 9476 9574
spec 9550 9477 9557
+ 9477 51
+ 9476 9577
+ 340 51
+ 339 9579
= 9580 9548
+ 340 1
+ 1 340
= 9582 9583
spec 15 9477 1037
spec 9584 51 9585
refl 9578
law 9587
subst 9581 9577 9574 9586 9588
+ 9503 1
+ 339 9582
= 9590 9591
+ 8066 5
+ 9593 1
= 9594 9551
all 9595
spec 23 9476 1037
spec 9596 9477 9597
spec 9592 51 9598
subst 9573 9578 9575 9589 9599
subst 9573 9575 9565 9576 9600
refl 9569
law 9602
subst 9572 9568 9565 9601 9603
+ 9504 1
+ 339 9590
= 9605 9606
spec 9596 9486 9597
spec 9607 51 9608
subst 9564 9569 9566 9604 9609
subst 9564 9566 9545 9567 9610
refl 9560
law 9612
subst 9563 9559 9545 9611 9613
+ 9505 1
+ 339 9605
= 9615 9616
spec 9596 9487 9597
spec 9617 51 9618
subst 9544 9560 9546 9614 9619
subst 9544 9546 9536 9558 9620
refl 9540
law 9622
subst 9543 9539 9536 9621 9623
+ 9506 1
+ 5 9615
= 9625 9626
spec 22 9488 1734
spec 9627 51 9628
subst 9535 9540 9537 9624 9629
subst 9535 9537 9527 9538 9630
refl 9531
law 9632
subst 9534 9530 9527 9631 9633
+ 9507 1
+ 5 9625
= 9635 9636
spec 22 9489 1734
spec 9637 51 9638
subst 9526 9531 9528 9634 9639
subst 9526 9528 9518 9529 9640
refl 9522
law 9642
subst 9525 9521 9518 9641 9643
+ 9508 1
+ 5 9635
= 9645 9646
spec 22 9490 1734
spec 9647 51 9648
subst 9517 9522 9519 9644 9649
subst 9517 9519 9492 9520 9650
refl 9513
law 9652
subst 9516 9512 9492 9651 9653
+ 9509 1
+ 51 9645
= 9655 9656
spec 8116 9491 8117
spec 9657 51 9658
subst 9511 9513 9493 9654 9659
s 9492
= 1 9510
+ 9492 0
s 9663
+ 9509 0
s 9665
= 9666 193
add0 9492
law 9668
refl 9664
law 9670
subst 9667 9663 9492 9669 9671
addS 9492 0
law 9673
subst 9511 9664 9661 9672 9674
refl 9502
law 9676
subst 9662 9502 9661 9675 9677
= 9499 193
= 9498 1
+ 1 9476
+ 1 9681
+ 51 9682
* 216 9683
+ 5 339
+ 5 9685
+ 51 9686
* 6234 9687
= 9688 1
+ 1 9487
+ 9683 9690
+ 5 9504
+ 9687 9692
= 9693 1
+ 9682 9690
+ 51 9695
+ 9686 9692
+ 51 9697
= 9698 216
= 9697 1
+ 9681 9690
+ 1 9701
+ 9685 9692
+ 5 9703
= 9704 8
= 9703 1
+ 9476 9690
+ 1 9707
+ 339 9692
+ 5 9709
= 9710 8
+ 339 8
+ 5 9548
= 9712 9713
spec 9555 1 9556
spec 9714 9487 9715
refl 9708
law 9717
subst 9711 9707 9489 9716 9718
+ 9685 1
= 9720 9713
spec 22 9476 1734
spec 9721 9690 9722
subst 9706 9708 9490 9719 9723
refl 9702
law 9725
subst 9705 9701 9490 9724 9726
+ 9686 1
+ 5 9720
= 9728 9729
spec 22 9681 1734
spec 9730 9690 9731
subst 9700 9702 9491 9727 9732
refl 9696
law 9734
subst 9699 9695 9491 9733 9735
+ 9687 1
+ 51 9728
= 9737 9738
spec 8116 9682 8117
spec 9739 9690 9740
subst 9694 9696 9492 9736 9741
* 51 9683
* 1 9683
+ 9743 9744
* 51 9687
* 5 9687
+ 9746 9747
= 9748 1
+ 9683 9744
+ 9687 9747
= 9751 9737
= 9747 1
* 1 9682
+ 52 9754
* 5 9686
+ 6067 9756
= 9757 1
+ 1 9754
+ 5 9756
= 9760 8
= 9756 1
* 1 9681
+ 9476 9763
* 5 9685
+ 339 9765
= 9766 9548
* 5 8
+ 339 59
= 9768 9769
spec 73 1 6121
spec 9770 9476 9771
refl 9764
law 9773
subst 9767 9763 9486 9772 9774
spec 9770 9681 9771
subst 9762 9764 9487 9775 9776
refl 9759
law 9778
subst 9761 9754 9487 9777 9779
+ 1 9756
= 9757 9781
refl 9755
law 9783
subst 9782 52 1 6129 9784
subst 9758 9759 9690 9780 9785
spec 6136 9682 6137
subst 9753 9755 9690 9786 9787
refl 9750
law 9789
subst 9752 9744 9690 9788 9790
+ 1 9747
= 9748 9792
= 9746 1
* 51 9682
+ 8241 9795
* 51 9686
+ 8241 9797
= 9798 1
+ 51 9795
+ 51 9797
= 9801 216
= 9797 1
* 51 9681
+ 55 9804
* 51 9685
+ 6541 9806
= 9807 1
+ 1 9804
+ 5 9806
= 9810 8
= 9806 1
* 51 9476
+ 55 9813
* 51 339
+ 6541 9815
= 9816 1
+ 1 9813
+ 5 9815
= 9819 8
spec 56 9476 1037
refl 9818
law 9822
subst 9820 9813 9476 9821 9823
+ 1 9815
= 9816 9825
refl 9814
law 9827
subst 9826 55 1 6638 9828
subst 9817 9818 9681 9824 9829
spec 7538 1 7539
spec 7537 9476 9831
subst 9812 9814 9681 9830 9832
refl 9809
law 9834
subst 9811 9804 9681 9833 9835
+ 1 9806
= 9807 9837
refl 9805
law 9839
subst 9838 55 1 6638 9840
subst 9808 9809 9682 9836 9841
spec 7537 9681 9831
subst 9803 9805 9682 9842 9843
refl 9800
law 9845
subst 9802 9795 9682 9844 9846
+ 1 9797
= 9798 9848
refl 9796
law 9850
subst 9849 8241 51 8256 9851
subst 9799 9800 9683 9847 9852
spec 8263 9682 8264
subst 9794 9796 9683 9853 9854
refl 9745
law 9856
subst 9793 9743 9683 9855 9857
subst 9749 9750 9691 9791 9858
spec 6238 1 6239
spec 6237 9683 9860
subst 9689 9745 9691 9859 9861
subst 9689 9691 9492 9742 9862
* 216 9494
* 6234 9497
= 9865 6235
= 9497 1
* 216 216
* 6234 6234
= 9869 1
+ 216 9681
spec 8115 9681 8703
* 1 216
+ 8261 9873
* 51 6234
* 5 6234
+ 9875 9876
= 9877 1
+ 216 9873
+ 6234 9876
= 9880 8114
= 9876 1
+ 52 9476
+ 6067 339
+ 1 339
= 9884 9885
refl 9883
law 9887
subst 9886 52 1 6129 9888
spec 6136 1 6137
subst 9882 9883 9681 9889 9890
refl 9879
law 9892
subst 9881 9873 9681 9891 9893
+ 1 9876
= 9877 9895
= 9875 1
+ 8241 6541
= 9898 1
+ 51 55
+ 51 6541
= 9901 216
refl 9900
law 9903
subst 9902 55 1 6638 9904
+ 1 6541
= 9898 9906
refl 8262
law 9908
subst 9907 8241 51 8256 9909
subst 9899 9900 216 9905 9910
spec 8263 1 8264
subst 9897 8262 216 9911 9912
refl 9874
law 9914
subst 9896 8261 216 9913 9915
subst 9878 9879 9871 9894 9916
spec 6237 216 9860
subst 9870 9874 9871 9917 9918
subst 9870 9871 9683 9872 9919
* 216 193
* 6234 6
= 9922 6235
refl 9921
law 9924
subst 9923 193 216 8725 9925
* 1 6
= 9497 9927
refl 9494
law 9929
subst 9928 193 216 8725 9930
subst 9867 9921 9868 9926 9931
subst 9867 9868 9683 9920 9932
refl 9864
law 9934
subst 9866 9494 9683 9933 9935
* 1 9497
= 9498 9937
refl 9495
law 9939
subst 9938 193 216 8725 9940
subst 9680 9864 9684 9936 9941
subst 9680 9684 9492 9863 9942
refl 9496
law 9944
subst 9679 9495 9492 9943 9945
subst 9501 9661 9502 9678 9946
subst 9501 9502 9493 9660 9947
subst 9500 9496 9493 9948 9945
+ 51 216
+ 51 9681
* 9950 9951
+ 51 6234
+ 51 9685
* 9953 9954
= 9955 1
+ 1 9690
+ 51 9957
+ 9951 9958
+ 5 9692
+ 51 9960
+ 9954 9961
= 9962 1
+ 9681 9958
+ 51 9964
+ 9685 9961
+ 51 9966
= 9967 216
= 9966 1
+ 9476 9958
+ 1 9970
+ 339 9961
+ 5 9972
= 9973 8
= 9972 1
+ 9476 9957
+ 51 9976
+ 339 9960
+ 51 9978
= 9979 216
= 9978 1
spec 9714 9690 9715
subst 9981 9708 9490 9719 9982
refl 9977
law 9984
subst 9980 9976 9490 9983 9985
spec 9550 9957 9557
subst 9975 9977 9518 9986 9987
refl 9971
law 9989
subst 9974 9970 9518 9988 9990
spec 9721 9958 9722
subst 9969 9971 9519 9991 9992
subst 9969 9519 9492 9520 9993
refl 9965
law 9995
subst 9968 9964 9492 9994 9996
+ 9954 1
+ 51 9720
= 9998 9999
spec 8116 9681 8117
spec 10000 9958 10001
subst 9963 9965 9493 9997 10002
* 51 9951
* 216 9951
+ 10004 10005
* 51 9954
* 6234 9954
+ 10007 10008
= 10009 1
+ 9951 10005
+ 9954 10008
= 10012 9998
= 10008 1
+ 1 9486
+ 9951 10015
+ 5 9503
+ 9954 10017
= 10018 1
+ 9681 10015
+ 51 10020
+ 9685 10017
+ 51 10022
= 10023 216
= 10022 1
+ 9476 10015
+ 1 10026
+ 339 10017
+ 5 10028
= 10029 8
spec 9714 9486 9715
refl 10027
law 10032
subst 10030 10026 9690 10031 10033
spec 9721 10015 9722
subst 10025 10027 9957 10034 10035
refl 10021
law 10037
subst 10024 10020 9957 10036 10038
spec 10000 10015 10001
subst 10019 10021 9958 10039 10040
* 1 9951
+ 10004 10042
* 5 9954
+ 10007 10044
= 10045 1
+ 9951 10042
+ 9954 10044
= 10048 9998
= 10044 1
+ 52 9763
+ 6067 9765
= 10052 1
+ 1 9763
+ 5 9765
= 10055 8
refl 10054
law 10057
subst 10056 9763 9486 9772 10058
+ 1 9765
= 10052 10060
refl 10051
law 10062
subst 10061 52 1 6129 10063
subst 10053 10054 10015 10059 10064
spec 6136 9681 6137
subst 10050 10051 10015 10065 10066
refl 10047
law 10068
subst 10049 10042 10015 10067 10069
+ 1 10044
= 10045 10071
= 10007 1
+ 8241 9804
+ 8241 9806
= 10075 1
+ 51 9804
+ 51 9806
= 10078 216
refl 10077
law 10080
subst 10079 9804 9681 9833 10081
= 10075 9837
refl 10074
law 10084
subst 10083 8241 51 8256 10085
subst 10076 10077 9951 10082 10086
spec 8263 9681 8264
subst 10073 10074 9951 10087 10088
refl 10043
law 10090
subst 10072 10004 9951 10089 10091
subst 10046 10047 10016 10070 10092
spec 6237 9951 9860
subst 10014 10043 10016 10093 10094
subst 10014 10016 9958 10041 10095
refl 10011
law 10097
subst 10013 10005 9958 10096 10098
+ 1 10008
= 10009 10100
refl 10006
law 10102
subst 10101 10004 9951 10089 10103
subst 10010 10011 9959 10099 10104
* 9953 1
+ 55 6235
= 10106 10107
spec 6238 216 6239
spec 10108 9951 10109
subst 9956 10006 9959 10105 10110
subst 9956 9959 9493 10003 10111
* 193 1
s 10113
* 9950 10114
* 9953 9483
= 10116 10106
= 9483 1
+ 9681 51
+ 9685 51
= 10120 1
+ 51 9476
+ 1 10122
spec 7570 9476 7572
+ 9476 51
+ 1 10125
+ 339 51
+ 5 10127
= 10128 8
= 9548 9885
spec 15 9476 1037
spec 10130 51 10131
refl 10126
law 10133
subst 10129 10125 10122 10132 10134
spec 9721 51 9722
subst 10121 10126 10123 10135 10136
subst 10121 10123 9951 10124 10137
s 9681
= 1 10120
+ 9681 0
s 10141
+ 9685 0
s 10143
= 10144 193
add0 9681
law 10146
refl 10142
law 10148
subst 10145 10141 9681 10147 10149
addS 9681 0
law 10151
subst 10121 10142 10139 10150 10152
refl 10119
law 10154
subst 10140 10119 10139 10153 10155
= 9483 193
= 9482 1
* 216 1
* 6234 5
= 10160 1
+ 55 9476
+ 6541 339
= 10163 9885
refl 10162
law 10165
subst 10164 55 1 6638 10166
spec 6237 1 9860
subst 10161 10162 9681 10167 10168
= 9482 64
refl 10113
law 10171
subst 10170 193 216 8725 10172
subst 10158 10159 9681 10169 10173
refl 10114
law 10175
subst 10157 10113 9681 10174 10176
subst 10118 10139 10119 10156 10177
subst 10118 10119 9951 10138 10178
refl 10115
law 10180
subst 10117 10114 9951 10179 10181
* 1 9483
= 9484 10183
s 193
= 9481 1
+ 216 51
+ 6234 51
= 10188 1
+ 51 8707
+ 51 8677
= 10191 216
refl 10190
law 10193
subst 10192 8707 216 8709 10194
spec 8115 51 8703
subst 10189 10190 9950 10195 10196
s 216
= 1 10188
+ 216 0
s 10200
+ 6234 0
s 10202
= 10203 193
add0 216
law 10205
refl 10201
law 10207
subst 10204 10200 216 10206 10208
addS 216 0
law 10210
subst 10189 10201 10198 10209 10211
refl 10187
law 10213
subst 10199 10187 10198 10212 10214
= 9481 193
refl 10185
law 10217
subst 10216 193 216 8725 10218
subst 10186 10198 10187 10215 10219
subst 10186 10187 9950 10197 10220
* 10185 10114
refl 10222
law 10223
subst 10184 10185 9950 10221 10224
subst 9485 10115 9952 10182 10225
subst 9485 9952 9493 10112 10226
subst 9485 9493 9496 9949 10227
subst 9479 193 5 9480 10228
mp 9472 9473 10229
intro 10230
mp 9469 1037 10231
intro 10232
gen 10233
mp 196 9462 10234
intro 10235
dne 10236
intro 10237
gen 10238
mp 347 9460 10239
intro 10240
spec 198 1 1037
= 0 1
imp 10243 89
imp 229 10244
spec 189 0 1037
spec 10245 1 10246
mp 229 10247 1037
mp 10243 10248 2916
intro 10249
mp 192 10242 10250
intro 10251
gen 10252
mp 338 10241 10253
intro 10254
imp 316 89
all 10256
= 4653 17
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 616 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
* 193 5
spec 300 10268 1037
spec 10267 17 10269
imp 624 89
all 10271
imp 10272 89
spec 10271 1 1037
imp 4660 624
* 381 1
+ 10276 5
= 10277 512
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 3562 10282
imp 10283 89
imp 10284 3952
all 10285
= 309 519
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 307 10291
imp 10292 89
= 519 318
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 307 10298
imp 10299 89
imp 10293 10300
all 10301
all 10302
spec 329 112 1037
spec 10303 17 10304
spec 10286 5 10305
spec 10275 1 10306
mp 316 10307 1037
mp 325 10274 10308
intro 10309
mp 10273 1037 10310
intro 10311
gen 10312
mp 10257 10270 10313
intro 10314
dne 10315
gen 10316
gen 10317
gen 10318
mp 336 10255 10319
intro 10320
mp 315 1037 4792
intro 10322
dne 10323
mp 307 1037 10324
mp 313 1037 1037
intro 10326
intro 10327
mp 315 1037 10328
intro 10329
dne 10330
spec 464 1 1037
= 1 4805
subst 10333 309 127 1037 4813
subst 1891 309 318 4814 10334
mp 319 10332 10335
intro 10336
mp 466 1037 10337
intro 10338
gen 10339
mp 312 10331 10340
intro 10341
dne 10342
mp 322 10325 10343
intro 10344
intro 10345
gen 10346
gen 10347
gen 10348
gen 10349
mp 330 10321 10350
intro 10351
= 289 168
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 287 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 299 10362
all 10363
= 7 168
imp 10365 89
all 10366
imp 10367 89
+ 9463 5
= 10369 0
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10368 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
ind 299
+ 58 0
= 10381 0
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 220 10386
imp 10387 89
spec 10377 0 1037
mp 220 1037 8646
* 193 0
+ 10391 0
= 10392 0
spec 10383 0 1037
* 6 0
+ 10395 0
= 10396 1
mul0 193
law 10398
add0 10391
law 10400
subst 10397 10391 0 10399 10401
mp 10393 10394 10402
intro 10403
mp 10385 10390 10404
intro 10405
mp 10388 10389 10406
intro 10407
mp 10379 10380 10408
+ 571 5
= 10410 283
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 7739 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
mp 293 1037 1037
intro 10421
intro 10422
mp 295 1037 10423
intro 10424
dne 10425
+ 4851 5
= 10427 561
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 7830 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
= 6 283
imp 10438 89
+ 2718 1
= 10440 561
imp 10441 89
all 10442
imp 10443 89
+ 571 168
= 10445 283
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10444 10450
imp 10451 89
spec 10435 6 1037
imp 8676 89
+ 758 1
= 10455 5
imp 10456 89
all 10457
imp 10458 89
imp 10454 10459
imp 3977 10460
spec 210 6 1037
spec 10461 283 10462
mp 3924 10463 1037
mp 10439 10464 1037
mp 10444 1037 10465
+ 288 6
= 10467 168
spec 10447 1 1037
+ 568 168
= 10470 1
s 289
s 4835
= 10473 193
refl 10472
law 10475
subst 10474 289 17 1037 10476
addS 288 5
law 10478
subst 10471 10472 168 10477 10479
mp 10468 10469 10480
intro 10481
mp 10449 10466 10482
intro 10483
mp 10452 10453 10484
intro 10485
mp 10437 1037 10486
intro 10487
+ 571 0
= 10489 283
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 5602 10494
imp 10495 89
spec 10435 0 1037
spec 220 112 1037
mp 5602 1037 10498
* 283 193
+ 10500 0
= 10501 168
spec 10491 193 1037
+ 5277 0
= 10504 1
+ 288 283
= 5121 1
+ 64 1
+ 64 168
= 10508 10509
= 1 561
= 1 168
refl 6
law 10513
subst 10512 6 283 1037 10514
refl 283
law 10516
subst 10511 283 6 10515 10517
+ 58 6
refl 10519
law 10520
subst 10510 6 283 10518 10521
subst 10507 10467 168 10480 10522
mulS 283 1
law 10524
add0 10500
law 10526
subst 10505 10500 10506 10525 10527
subst 10505 10506 168 10523 10528
mp 10502 10503 10529
intro 10530
mp 10493 10499 10531
intro 10532
mp 10496 10497 10533
intro 10534
mp 10437 1037 10535
intro 10536
mp 10439 10488 10537
intro 10538
dne 10539
mp 10437 1037 10540
intro 10541
gen 10542
mp 292 10426 10543
intro 10544
dne 10545
intro 10546
mp 295 1037 5010
intro 10548
dne 10549
mp 287 10547 10550
mp 10420 1037 10551
intro 10552
gen 10553
mp 298 1037 10554
intro 10555
dne 10556
intro 10557
gen 10558
mp 10364 10409 10559
gen 10560
mp 301 10352 10561
intro 10562
= 8 283
imp 10564 89
all 10565
imp 10566 89
imp 10567 268
imp 229 10568
all 10569
imp 10570 272
imp 10571 89
imp 10572 89
imp 229 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 280 10578
all 10579
= 8 0
imp 10581 89
all 10582
imp 10583 89
imp 10584 268
imp 229 10585
all 10586
imp 10587 200
imp 10588 89
imp 10589 89
imp 229 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
ind 280
= 59 168
imp 10597 89
all 10598
imp 10599 89
imp 10584 10600
imp 229 10601
all 10602
imp 102 89
imp 10603 10604
imp 10605 89
imp 10606 89
imp 220 10607
imp 10608 89
spec 10593 193 1037
= 216 0
imp 10611 89
all 10612
imp 10613 89
spec 181 0 1037
imp 108 229
imp 225 10616
all 10617
spec 125 51 1037
spec 10618 1 10619
spec 10617 0 10620
mp 229 10621 1037
mp 10584 10622 1037
mp 10614 10615 10623
intro 10624
dne 10625
intro 10626
intro 10627
gen 10628
mp 10603 1037 10629
mp 102 10630 4635
intro 10631
mp 10606 10390 10632
intro 10633
mp 10609 10610 10634
intro 10635
mp 10595 10596 10636
= 8 561
imp 10638 89
all 10639
imp 10640 89
imp 10641 268
imp 229 10642
all 10643
imp 635 89
imp 10644 10645
imp 10646 89
imp 10647 89
imp 229 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
* 5 168
= 216 10654
imp 10655 89
all 10656
imp 10657 89
* 17 283
= 59 10659
imp 10660 89
all 10661
imp 10662 89
imp 10567 10663
imp 229 10664
all 10665
= 113 10654
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10666 10671
imp 10672 89
imp 10673 89
imp 10658 10674
imp 10675 89
spec 10651 9927 1037
= 216 168
imp 10678 89
all 10679
imp 10680 89
spec 236 1 1037
spec 235 6 10682
mp 229 10683 1037
spec 220 5 1037
mp 10681 10684 10685
mp 10658 1037 10686
imp 10512 89
= 70 112
imp 10689 89
all 10690
imp 10691 89
= 70 148
imp 10693 89
all 10694
imp 10695 89
imp 10692 10696
spec 249 1 1037
spec 248 5 10698
spec 10697 168 10699
imp 363 416
imp 229 10701
spec 10702 1 1037
mp 229 10703 1037
spec 251 17 7948
spec 209 168 5383
mp 10567 10706 1037
mp 10688 10707 1037
mp 287 10705 10708
mp 264 10704 10709
mp 268 10700 10710
mp 10663 1037 10711
intro 10712
= 64 10654
spec 10661 5 1037
= 8069 10659
subst 910 1 168 1037 2915
* 1 283
= 288 10718
spec 66 168 1037
spec 10719 5 10720
subst 10716 168 1 10717 10721
mp 10714 10715 10722
intro 10723
mp 10663 1037 10724
intro 10725
mp 10688 10713 10726
intro 10727
dne 10728
intro 10729
intro 10730
gen 10731
mp 10666 1037 10732
= 8 10654
imp 10734 89
all 10735
imp 10736 89
spec 3283 1 3284
spec 5544 9927 10738
mp 121 10739 1037
spec 259 1 1037
spec 258 6 10741
mp 10681 10742 10685
mp 10737 10740 10743
mp 10670 10733 10744
intro 10745
mp 10673 10687 10746
intro 10747
mp 10676 10677 10748
intro 10749
intro 10750
mp 121 1037 1037
intro 10752
intro 10753
mp 273 1037 10754
intro 10755
dne 10756
mp 121 10751 10757
intro 10758
mp 271 1037 1037
intro 10760
intro 10761
mp 273 1037 10762
intro 10763
dne 10764
mp 271 10759 10765
intro 10766
mp 274 1037 1037
intro 10768
intro 10769
mp 276 1037 10770
intro 10771
dne 10772
mp 274 10767 10773
intro 10774
mp 276 1037 3881
intro 10776
dne 10777
mp 229 10775 10778
intro 10779
mp 277 10780 1037
mp 10653 1037 10781
intro 10782
gen 10783
mp 279 1037 10784
intro 10785
dne 10786
intro 10787
gen 10788
mp 10580 10637 10789
gen 10790
mp 282 10563 10791
intro 10792
+ 6070 1
= 10794 69
imp 10795 89
all 10796
imp 10797 89
= 25 6070
imp 10799 89
all 10800
imp 10801 89
= 113 6922
imp 10803 89
all 10804
imp 10805 89
+ 6922 1
= 10807 5
imp 10808 89
all 10809
imp 10810 89
imp 10811 121
imp 10806 10812
spec 5545 6067 5546
spec 10813 59 10814
= 5 6067
spec 5390 6067 5391
= 1 6070
refl 6067
law 10819
subst 10818 6067 5 6093 10820
mp 10816 10817 10821
mp 10802 10815 10822
= 10807 148
imp 10824 89
all 10825
imp 10826 89
imp 229 10827
imp 7761 10828
= 147 6933
imp 10830 89
all 10831
imp 10832 89
imp 108 10833
imp 5594 10834
all 10835
= 3272 112
imp 10837 89
all 10838
imp 10839 89
* 364 17
+ 10841 1
= 10842 148
imp 10843 89
all 10844
imp 10845 89
imp 108 10846
imp 10840 10847
all 10848
all 10849
spec 157 5 1037
spec 10850 5 10851
spec 10836 51 10852
spec 10829 1 10853
mp 3916 10854 3918
mp 229 10855 1037
mp 10798 10823 10856
intro 10857
gen 10858
gen 10859
mp 260 10793 10860
intro 10861
+ 8679 1
= 10863 8677
imp 10864 89
all 10865
imp 10866 89
= 6800 18
imp 10868 89
all 10869
imp 10870 89
imp 10871 5542
all 10872
spec 166 5 1037
spec 10873 1 10874
spec 164 51 10875
= 169 8677
imp 10877 89
all 10878
imp 10879 89
= 10863 168
imp 10881 89
all 10882
imp 10883 89
+ 7085 1
= 10885 283
imp 10886 89
all 10887
imp 10888 89
= 10885 5
imp 10890 89
all 10891
imp 10892 89
imp 3977 10893
imp 10889 10894
+ 6247 1
= 10896 17
imp 10897 89
all 10898
imp 10899 89
= 10896 5
imp 10901 89
all 10902
imp 10903 89
imp 108 10904
imp 10900 10905
all 10906
spec 125 8677 1037
spec 10907 6 10908
spec 10895 8707 10909
= 8677 6
imp 8681 10893
spec 110 8677 1037
spec 10912 6 10913
subst 10512 6 6234 8696 10514
subst 8681 6234 6 10915 8678
mp 10911 10914 10916
mp 10884 10910 10917
= 7 8677
imp 10919 89
all 10920
imp 10921 89
= 665 168
imp 10923 89
all 10924
imp 10925 89
imp 186 3977
imp 10926 10927
spec 3986 193 3987
spec 10928 8707 10929
mp 173 10930 1037
= 193 8707
imp 8706 186
spec 110 193 1037
spec 10933 8707 10934
subst 8710 8707 216 8709 8723
subst 8706 216 8707 10936 8725
mp 10932 10935 10937
mp 10922 10931 10938
mp 10880 10918 10939
mp 10867 10876 10940
intro 10941
gen 10942
gen 10943
mp 253 10862 10944
intro 10945
= 6579 348
imp 10947 89
all 10948
imp 10949 89
* 112 64
= 10951 69
spec 10948 64 1037
* 127 6732
= 10954 1
* 238 5
* 6933 17
= 10957 8069
refl 10956
law 10959
subst 10958 238 17 1037 10960
= 1 10957
spec 7442 1 7443
spec 6968 5 10963
subst 10962 10956 10951 10964 10960
subst 10955 10956 69 10961 10965
mp 10952 10953 10966
intro 10967
mp 10950 1037 10968
intro 10969
gen 10970
mp 241 1037 10971
intro 10972
dne 10973
intro 10974
gen 10975
gen 10976
gen 10977
mp 250 10946 10978
intro 10979
+ 8241 1
= 10981 69
imp 10982 89
all 10983
imp 10984 89
= 216 8241
imp 10986 89
all 10987
imp 10988 89
= 10981 5
imp 10990 89
all 10991
imp 10992 89
imp 10993 229
imp 10989 10994
spec 10618 8241 10619
spec 10995 59 10996
= 51 8241
= 51 1
imp 10999 229
spec 110 51 1037
spec 11000 8241 11001
= 1 8241
refl 8241
law 11004
subst 11003 8241 51 8256 11005
mp 10998 11002 11006
mp 10989 10997 11007
= 10981 148
imp 11009 89
all 11010
imp 11011 89
imp 229 11012
imp 493 11013
= 5613 6933
imp 11015 89
all 11016
imp 11017 89
imp 108 11018
imp 359 11019
all 11020
spec 5628 5 5629
spec 11021 51 11022
spec 11014 1 11023
mp 225 11024 1037
mp 229 11025 1037
mp 10985 11008 11026
intro 11027
intro 11028
gen 11029
gen 11030
mp 237 10980 11031
intro 11032
imp 97 220
spec 175 0 1037
spec 11034 1 11035
mp 97 11036 7721
gen 11037
mp 221 11033 11038
intro 11039
spec 3986 1 3987
spec 7715 5 11041
spec 4371 1 4372
mp 108 11043 1037
mp 187 11044 1037
mp 186 11042 11045
mp 204 11046 1037
mp 3968 3969 11047
intro 11048
dne 11049
intro 11050
intro 11051
gen 11052
gen 11053
mp 215 11040 11054
intro 11055
mp 192 10242 1037
= 562 112
imp 11058 89
all 11059
imp 11060 89
spec 11059 1 1037
+ 561 5
= 11063 1
= 1 133
refl 135
law 11066
subst 11065 135 17 1037 11067
subst 5886 17 135 11068 5893
= 11063 128
+ 51 876
+ 112 193
+ 127 6
= 1 11073
= 11073 1
+ 112 216
+ 127 6234
= 11077 1
+ 51 113
+ 51 3499
= 11080 216
spec 6471 1 6472
refl 11079
law 11083
subst 11081 113 876 11082 11084
+ 127 216
+ 51 128
= 11086 11087
spec 6483 51 6484
spec 11088 1 11089
subst 11078 11079 11071 11085 11090
= 11073 128
refl 11072
law 11093
subst 11092 193 216 8725 11094
subst 11075 11076 11071 11091 11095
subst 11074 11072 11071 11096 11094
+ 6877 1
+ 6216 5
= 11099 1
+ 6216 1
= 11101 11087
spec 8116 112 8117
spec 11102 1 11103
subst 11100 11079 11071 11085 11104
= 11063 13
refl 665
law 11107
subst 11106 283 6877 7103 11108
subst 11064 11098 11071 11105 11109
subst 11064 11071 11072 11097 11110
subst 11070 193 5 9480 11111
subst 11064 135 17 11069 11112
mp 7710 11062 11113
intro 11114
mp 11061 1037 11115
intro 11116
gen 11117
mp 196 11057 11118
intro 11119
dne 11120
mp 7713 1037 11121
intro 11122
= 112 1
= 112 113
= 1 7089
refl 8682
law 11127
subst 11126 8682 17 9097 11128
subst 11125 0 1 2916 11129
subst 11124 25 5 1037 11130
mp 37 1037 11131
intro 11132
dne 11133
mp 7713 1037 11134
intro 11135
mp 192 11123 11136
intro 11137
dne 11138
mp 7713 1037 11139
intro 11140
gen 11141
mp 107 1037 11142
intro 11143
dne 11144
intro 11145
intro 11146
gen 11147
gen 11148
mp 211 11056 11149
intro 11150
imp 186 89
= 8 168
imp 11153 89
all 11154
imp 11155 89
imp 11152 11156
all 11157
imp 206 11158
all 11159
imp 97 89
imp 11161 10584
all 11162
ind 206
mp 97 1037 7721
intro 11165
dne 11166
intro 11167
gen 11168
mp 11163 11164 11169
= 25 283
imp 11171 89
all 11172
imp 11173 89
spec 175 1 1037
spec 174 17 11175
imp 10645 363
spec 11177 1 1037
= 562 6
imp 11179 89
all 11180
imp 11181 89
imp 635 11182
spec 175 17 1037
spec 11183 1 11184
mp 121 11185 1037
subst 3269 193 5 9480 11186
mp 7713 1037 11187
intro 11188
mp 272 11178 11189
mp 264 11176 11190
subst 10641 193 5 9480 11191
mp 11174 1037 11192
intro 11193
gen 11194
mp 196 11057 11195
intro 11196
dne 11197
mp 11156 1037 11198
intro 11199
spec 97 6 1037
subst 10567 0 1 2916 11201
mp 11156 1037 11202
intro 11203
mp 192 11200 11204
intro 11205
dne 11206
intro 11207
gen 11208
intro 11209
gen 11210
mp 11160 11170 11211
mp 207 11151 11212
intro 11213
= 193 0
imp 11215 89
= 6 193
imp 11217 89
all 11218
imp 11219 89
imp 11216 11220
imp 198 11221
all 11222
= 0 0
imp 11224 89
= 0 193
imp 11226 89
all 11227
imp 11228 89
imp 11225 11229
ind 198
refl 0
law 11232
mp 11224 1037 11233
intro 11234
dne 11235
intro 11236
mp 11230 11231 11237
= 193 193
spec 11218 1 1037
refl 193
law 11241
mp 11239 11240 11242
intro 11243
intro 11244
intro 11245
gen 11246
mp 11223 11238 11247
mp 199 11214 11248
intro 11249
mp 186 11042 1037
spec 110 1 1037
spec 109 5 11252
mp 910 11253 1653
mp 204 11251 11254
mp 3968 3969 11255
intro 11256
intro 11257
gen 11258
gen 11259
mp 190 11250 11260
intro 11261
nz 1
law 11263
+ 5 193
= 11265 2922
+ 1 6
= 11267 2910
= 6 0
imp 11268 11269
+ 1 168
= 11271 13
= 168 5
imp 11272 11273
all 11274
spec 46 193 1037
spec 11275 0 11276
spec 11270 5 11277
+ 17 6
= 11279 1
= 1 8682
refl 2922
law 11282
subst 11281 2922 5 8686 11283
subst 8660 5 2922 11284 1037
+ 17 6234
= 11286 1
+ 17 216
= 11288 8670
spec 6324 51 6325
spec 11289 1 11290
subst 11287 7569 8657 8668 11291
= 11279 25
refl 11265
law 11294
subst 11293 193 216 8725 11295
subst 11280 7568 8657 11292 11296
subst 11280 8657 7 8701 11297
subst 11280 7 2922 11285 11298
mp 11266 11278 11299
mp 11215 11264 11300
mp 89 1037 11301
intro 11302
gen 11303
mp 179 1037 11304
intro 11305
dne 11306
intro 11307
gen 11308
mp 182 11262 11309
intro 11310
spec 10924 1 1037
+ 283 5
= 11313 193
= 1 135
refl 25
law 11316
subst 11315 25 5 1037 11317
subst 1138 5 25 11318 1140
= 11313 1
+ 51 42
s 25
s 135
= 1 11323
= 11323 1
+ 42 51
+ 917 51
= 11327 1
+ 1 8661
spec 7570 17 7572
+ 1 8679
+ 5 7085
= 11332 8
refl 11331
law 11334
subst 11333 8679 8661 9092 11335
spec 1733 51 1735
subst 11328 11331 11329 11336 11337
subst 11328 11329 11321 11330 11338
s 42
= 1 11327
+ 42 0
s 11342
+ 917 0
s 11344
= 11345 193
add0 42
law 11347
refl 11343
law 11349
subst 11346 11342 42 11348 11350
addS 42 0
law 11352
subst 11328 11343 11340 11351 11353
refl 11326
law 11355
subst 11341 11326 11340 11354 11356
= 11323 193
spec 3707 1 3708
refl 11322
law 11360
subst 11358 25 42 11359 11361
subst 11325 11340 11326 11357 11362
subst 11325 11326 11321 11339 11363
subst 11324 11322 11321 11364 11361
+ 6877 5
= 11366 1
+ 51 135
= 11368 216
refl 8670
law 11370
subst 11369 25 42 11359 11371
= 11098 11079
spec 8116 17 8117
spec 11373 1 11374
subst 11367 8670 11321 11372 11375
= 11313 13
refl 169
law 11378
subst 11377 168 8661 9107 11379
subst 11320 8669 11321 11376 11380
subst 11320 11321 11322 11365 11381
subst 11314 25 5 11319 11382
mp 170 11312 11383
intro 11384
mp 10926 1037 11385
intro 11386
gen 11387
mp 107 1037 11388
intro 11389
dne 11390
intro 11391
gen 11392
gen 11393
mp 176 11311 11394
intro 11395
spec 130 1 1037
+ 113 5
= 11398 18
= 6800 113
= 3499 112
imp 11400 11401
= 3322 8
= 3321 5
imp 11403 11404
all 11405
spec 40 113 1037
spec 11406 17 11407
spec 11402 5 11408
+ 3499 17
= 11410 1
+ 1 917
+ 133 5
= 1 11413
= 11413 1
+ 1469 5
= 11416 1
+ 5 876
spec 32 112 6340
+ 17 3499
= 11420 25
refl 1732
law 11422
subst 11421 113 876 11082 11423
+ 1469 1
+ 17 128
= 11425 11426
spec 5975 112 5976
spec 11427 1 11428
subst 11417 1732 11418 11424 11429
subst 11417 11418 11412 11419 11430
= 11413 13
spec 6471 5 6472
refl 159
law 11434
subst 11432 135 917 11433 11435
subst 11415 1731 11412 11431 11436
subst 11414 159 11412 11437 11435
+ 876 5
+ 2359 17
= 11440 1
+ 1 135
+ 5 133
= 11443 8
refl 11442
law 11445
subst 11444 135 917 11433 11446
+ 2359 1
= 11448 6492
spec 22 112 1734
spec 11449 5 11450
subst 11441 11442 11412 11447 11451
= 11410 42
refl 11398
law 11454
subst 11453 113 876 11082 11455
subst 11411 11439 11412 11452 11456
subst 11411 11412 159 11438 11457
subst 11411 159 18 1037 11458
mp 11399 11409 11459
mp 114 11397 11460
intro 11461
mp 132 1037 11462
intro 11463
gen 11464
mp 162 1037 11465
intro 11466
dne 11467
intro 11468
gen 11469
gen 11470
gen 11471
mp 167 11396 11472
intro 11473
* 364 112
+ 11475 1
= 11476 146
imp 11477 89
all 11478
imp 11479 89
* 512 127
+ 11481 1
= 11482 11475
imp 11483 89
all 11484
imp 11485 89
+ 6708 6579
+ 11475 11487
= 11488 146
spec 11484 11487 1037
+ 6733 64
+ 11481 11491
= 11492 7226
= 1 5855
refl 475
law 11495
subst 11494 475 127 1037 11496
subst 1643 127 475 11497 1645
* 5855 5
+ 6733 11499
+ 11481 11500
* 5855 1
= 11501 11502
= 1 3499
refl 113
law 11505
subst 11504 113 17 1037 11506
subst 5886 17 113 11507 5893
= 11501 1
+ 6708 6848
+ 5899 11510
+ 64 11511
* 475 113
* 5855 3499
= 1 11514
= 11514 1
* 2052 876
+ 17 512
* 11518 2359
= 11519 1
+ 64 6708
+ 5899 6848
+ 11521 11522
+ 6732 6733
* 127 512
+ 5918 11525
+ 11524 11526
= 11527 1
+ 6708 11522
+ 64 11529
+ 6733 11526
+ 6732 11531
= 11532 6751
+ 6733 5945
+ 5918 8101
= 11534 11535
spec 9151 5899 9152
spec 11536 6848 11537
refl 11530
law 11539
subst 11533 11529 11511 11538 11540
+ 11524 1
+ 6732 8101
= 11542 11543
spec 6868 6708 6869
spec 11544 11522 11545
subst 11528 11530 11512 11541 11546
* 5 876
* 364 876
+ 11548 11549
* 17 2359
* 512 2359
+ 11551 11552
= 11553 1
+ 11521 11549
+ 11524 11552
= 11556 11542
= 11552 1
+ 6231 11475
+ 6552 11481
= 11560 1
+ 5899 11475
+ 5918 11481
= 11563 5945
spec 6559 112 6560
refl 11562
law 11566
subst 11564 11475 6848 11565 11567
+ 1 11481
= 11560 11569
refl 11559
law 11571
subst 11570 6231 5899 6561 11572
subst 11561 11562 11522 11568 11573
* 512 8
+ 6552 6558
= 11575 11576
* 519 8
* 519 5
+ 11579 9295
= 11578 11580
all 11581
spec 74 364 1037
spec 11582 1 11583
spec 11577 112 11584
subst 11558 11559 11522 11574 11585
refl 11555
law 11587
subst 11557 11549 11522 11586 11588
+ 1 11552
= 11553 11590
= 11551 1
+ 59 6708
+ 69 6733
= 11594 8971
refl 11593
law 11596
subst 11595 59 64 8161 11597
spec 6084 1 6085
spec 72 112 11599
subst 11592 11593 11521 11598 11600
refl 11550
law 11602
subst 11591 11548 11521 11601 11603
subst 11554 11555 11523 11589 11604
* 11518 1
+ 70 6558
= 11606 11607
* 135 1
+ 238 59
= 11609 11610
all 11611
spec 80 5 1037
spec 11612 364 11613
spec 11608 876 11614
subst 11520 11550 11523 11605 11615
subst 11520 11523 11512 11547 11616
* 2052 113
* 11518 3499
= 11619 11606
refl 11618
law 11621
subst 11620 113 876 11082 11622
* 1 3499
= 11514 11624
spec 6178 5 6179
refl 11513
law 11627
subst 11625 475 2052 11626 11628
subst 11516 11618 11517 11623 11629
subst 11516 11517 11512 11617 11630
subst 11515 11513 11512 11631 11628
+ 5899 6708
+ 64 11633
+ 6848 11634
+ 5918 6733
+ 6732 11636
+ 11525 11637
= 11638 1
+ 6848 11633
+ 64 11640
+ 11525 11636
+ 6732 11642
= 11643 6751
= 11642 1
+ 6848 6708
+ 5899 11646
+ 11525 6733
+ 5918 11648
= 11649 5945
+ 11525 1
+ 1 11525
= 11651 11652
spec 15 6848 1037
spec 11653 6708 11654
refl 11647
law 11656
subst 11650 11646 11510 11655 11657
+ 11525 5945
+ 5918 11651
= 11659 11660
* 364 519
+ 11662 8
+ 11662 1
+ 5 11664
= 11663 11665
all 11666
spec 34 6848 1037
spec 11667 5899 11668
spec 11661 6708 11669
subst 11645 11647 11511 11658 11670
refl 11641
law 11672
subst 11644 11640 11511 11671 11673
+ 11525 6751
+ 6732 11651
= 11675 11676
spec 11667 64 11668
spec 11677 11633 11678
subst 11639 11641 11512 11674 11679
* 475 1
+ 6708 11681
+ 6848 11682
+ 11525 11500
= 11684 11651
= 11500 1
+ 64 5899
+ 6708 11687
+ 6732 5918
+ 6733 11689
= 11690 1
+ 6708 5899
+ 64 11692
+ 6733 5918
+ 6732 11694
= 11695 6751
spec 8972 5899 8973
refl 11693
law 11698
subst 11696 11692 11633 11697 11699
+ 6733 6751
= 11701 11543
spec 9151 64 9152
spec 11702 5899 11703
subst 11691 11693 11634 11700 11704
= 11500 8101
= 11499 1
* 2052 1
* 11518 5
= 11709 1
+ 59 6231
+ 69 6552
= 11712 1
+ 64 6231
+ 6732 6552
= 11715 6751
refl 11714
law 11717
subst 11716 6231 5899 6561 11718
= 11712 6565
refl 11711
law 11721
subst 11720 59 64 8161 11722
subst 11713 11714 11687 11719 11723
spec 11608 1 11614
subst 11710 11711 11687 11724 11725
= 11499 64
refl 11681
law 11728
subst 11727 475 2052 11626 11729
subst 11707 11708 11687 11726 11730
refl 11682
law 11732
subst 11706 11681 11687 11731 11733
subst 11686 11688 11634 11705 11734
refl 11683
law 11736
subst 11685 11682 11634 11735 11737
+ 1 11500
= 11501 11739
+ 11475 11682
refl 11741
law 11742
subst 11740 11475 6848 11565 11743
subst 11509 11683 11635 11738 11744
subst 11509 11635 11512 11680 11745
subst 11509 11512 11513 11632 11746
subst 11503 113 17 11508 11747
subst 11493 475 127 11498 11748
mp 11489 11490 11749
intro 11750
mp 11486 1037 11751
intro 11752
gen 11753
mp 116 1037 11754
intro 11755
dne 11756
mp 11480 1037 11757
intro 11758
gen 11759
mp 131 1037 11760
intro 11761
dne 11762
intro 11763
intro 11764
gen 11765
gen 11766
gen 11767
gen 11768
mp 158 11474 11769
intro 11770
+ 364 112
+ 11772 1
= 11773 133
imp 11774 89
all 11775
imp 11776 89
+ 512 127
+ 11778 1
= 11779 11772
imp 11780 89
all 11781
imp 11782 89
+ 11772 8
= 11784 133
spec 11781 8 1037
+ 11778 18
= 11787 876
+ 5855 1
= 11787 11789
= 11787 1
+ 5 1536
+ 1 11792
+ 475 113
+ 5855 3499
= 1 11795
= 11795 1
+ 2052 876
+ 11518 2359
= 11799 1
+ 1 1536
+ 5 11801
spec 32 1536 6340
+ 364 876
+ 5 11804
+ 512 2359
+ 17 11806
= 11807 25
= 11806 1
+ 1 11772
+ 5 11778
= 11811 8
spec 6178 112 6179
refl 11810
law 11814
subst 11812 11772 1536 11813 11815
+ 512 8
+ 5 3412
= 11817 11818
+ 519 8
+ 5 1614
= 11820 11821
all 11822
spec 34 364 1037
spec 11823 1 11824
spec 11819 112 11825
subst 11809 11810 11801 11816 11826
refl 11805
law 11828
subst 11808 11804 11801 11827 11829
+ 11518 1
+ 17 3412
= 11831 11832
spec 5975 364 5976
spec 11833 876 11834
subst 11800 11805 11802 11830 11835
subst 11800 11802 11793 11803 11836
+ 2052 113
+ 11518 3499
= 11839 11831
refl 11838
law 11841
subst 11840 113 876 11082 11842
+ 1 3499
= 11795 11844
refl 11794
law 11846
subst 11845 475 2052 11626 11847
subst 11797 11838 11798 11843 11848
subst 11797 11798 11793 11837 11849
subst 11796 11794 11793 11850 11847
+ 1536 13
+ 1572 755
= 11853 1
+ 1 2052
+ 112 11855
+ 5 11518
+ 127 11857
= 11858 1
+ 112 2052
+ 1 11860
+ 127 11518
+ 5 11862
= 11863 8
+ 127 25
= 11865 11426
spec 6483 5 6484
spec 11866 364 11867
refl 11861
law 11869
subst 11864 11860 11792 11868 11870
spec 6493 2052 6494
subst 11859 11861 11793 11871 11872
+ 364 13
+ 112 11874
+ 512 755
+ 127 11876
= 11877 128
= 11876 1
+ 1 475
+ 5 5855
= 11881 8
refl 11880
law 11883
subst 11882 475 2052 11626 11884
spec 11819 5 11825
subst 11879 11880 11855 11885 11886
refl 11875
law 11888
subst 11878 11874 11855 11887 11889
+ 1572 1
+ 127 3412
= 11891 11892
+ 475 1
= 11894 6480
all 11895
spec 23 112 1037
spec 11896 364 11897
spec 11893 13 11898
subst 11854 11875 11856 11890 11899
subst 11854 11856 11793 11873 11900
+ 1536 8
+ 1572 18
= 11903 11891
refl 11902
law 11905
subst 11904 8 13 6283 11906
+ 1 18
= 11787 11908
refl 11784
law 11910
subst 11909 11772 1536 11813 11911
subst 11791 11902 11852 11907 11912
subst 11791 11852 11793 11901 11913
subst 11791 11793 11794 11851 11914
subst 11790 113 17 11508 11915
subst 11788 475 127 11498 11916
mp 11785 11786 11917
intro 11918
mp 11783 1037 11919
intro 11920
gen 11921
mp 116 1037 11922
intro 11923
dne 11924
mp 11777 1037 11925
intro 11926
gen 11927
mp 131 1037 11928
intro 11929
dne 11930
intro 11931
intro 11932
gen 11933
gen 11934
gen 11935
gen 11936
mp 145 11771 11937
intro 11938
= 6491 17
spec 10838 8 1037
+ 364 18
= 11942 1
= 11942 13
= 1 3321
subst 11945 3499 112 1037 3506
subst 1655 112 3499 11946 1657
+ 1 2359
+ 3321 5
= 1 11949
= 11949 1
+ 3704 5
= 11952 1
+ 5 1651
spec 32 127 6340
+ 17 475
= 11956 25
spec 6248 1 6249
refl 6492
law 11959
subst 11957 128 1651 11958 11960
+ 3704 1
+ 17 3272
= 11962 11963
spec 5975 127 5976
spec 11964 1 11965
subst 11953 6492 11954 11961 11966
subst 11953 11954 11948 11955 11967
= 11949 13
spec 6248 5 6249
refl 6800
law 11971
subst 11969 3499 2359 11970 11972
subst 11951 11448 11948 11968 11973
subst 11950 6800 11948 11974 11972
+ 127 13
+ 364 755
= 11977 1
+ 5 3321
= 11979 8
refl 11844
law 11981
subst 11980 3499 2359 11970 11982
all 11819
spec 34 127 1037
spec 11984 1 11985
spec 6482 5 11986
subst 11978 11844 11948 11983 11987
= 11942 3272
refl 6491
law 11990
subst 11989 8 13 6283 11991
subst 11943 11976 11948 11988 11992
subst 11943 11948 6800 11975 11993
subst 11944 3499 112 11947 11994
subst 11943 113 17 11508 11995
mp 11940 11941 11996
intro 11997
mp 10840 1037 11998
intro 11999
gen 12000
mp 116 1037 12001
intro 12002
dne 12003
mp 5542 1037 12004
intro 12005
gen 12006
mp 116 1037 12007
intro 12008
dne 12009
intro 12010
intro 12011
gen 12012
gen 12013
gen 12014
mp 126 11939 12015
intro 12016
= 2922 1
spec 106 0 1037
= 8682 1
subst 12020 5 1 1037 8686
mp 12018 12019 12021
intro 12022
intro 12023
gen 12024
gen 12025
mp 111 12017 12026
intro 12027
= 8707 193
spec 100 51 1037
= 1 6
subst 12031 193 216 8725 11242
subst 8711 216 193 12032 8709
mp 12029 12030 12033
intro 12034
gen 12035
mp 103 12028 12036
intro 12037
spec 95 1 1037
spec 3 1 1037
mp 3 12039 12040
intro 12041
gen 12042
mp 98 12038 12043
intro 12044
= 2910 1
spec 90 0 1037
mp 12046 12047 8715
intro 12048
gen 12049
mp 93 12045 12050
intro 12051
* 69 193
* 5 193
* 17 12054
= 12053 12055
imp 84 12056
all 12057
* 59 0
* 1 0
* 5 12060
= 12059 12061
ind 84
* 69 0
= 12064 1
* 5 0
* 17 0
= 12067 70
= 1 12066
mul0 1
law 12070
refl 12060
law 12072
subst 12069 12060 0 12071 12073
refl 12066
law 12075
subst 12068 0 12060 12074 12076
= 1 12067
mul0 5
law 12079
subst 12078 12066 0 12080 12076
subst 10243 12066 12061 12077 12081
mul0 59
law 12083
subst 12065 0 12061 12082 12084
mp 12062 12063 12085
* 348 6
= 12087 1
+ 82 69
* 348 5
+ 12090 348
= 12091 1
+ 83 69
+ 9402 348
= 12094 1
+ 59 5
* 17 12096
+ 69 17
* 112 12098
= 12099 238
* 17 6
= 1 12101
mulS 5 1
law 12103
refl 12054
law 12105
subst 12102 12054 12096 12104 12106
refl 12097
law 12108
subst 12100 12096 12054 12107 12109
= 1 12099
+ 69 1
* 112 12112
+ 9402 238
= 12113 12114
spec 6936 59 6937
spec 12115 5 12116
subst 12111 12097 12093 12117 12109
subst 12095 12097 12055 12110 12118
= 12091 8466
refl 12089
law 12121
subst 12120 82 83 1037 12122
subst 12092 12093 12055 12119 12123
mulS 69 1
law 12125
subst 12088 12089 12055 12124 12126
intro 12127
gen 12128
mp 12058 12086 12129
gen 12130
gen 12131
mp 87 12052 12132
intro 12133
+ 112 17
* 12135 5
= 12136 1
* 1 18
* 5 12135
= 12139 1
+ 8069 64
+ 6708 6732
= 12142 1
+ 70 64
+ 148 6732
+ 148 1
= 12145 12146
spec 66 1 1037
spec 65 5 12148
refl 12144
law 12150
subst 12147 64 59 12149 12151
+ 1 6732
= 12142 12153
spec 65 17 12148
refl 12141
law 12156
subst 12154 8069 70 12155 12157
subst 12143 12144 77 12152 12158
* 5 113
+ 6708 59
= 12160 12161
spec 73 17 6121
spec 12162 5 12163
subst 12140 12141 77 12159 12164
* 12135 1
* 1 12135
= 12166 12167
spec 66 18 1037
spec 12168 1 12169
subst 12137 12138 77 12165 12170
gen 12171
gen 12172
gen 12173
mp 81 12134 12174
intro 12175
* 17 11265
* 17 193
+ 69 12178
= 12177 12179
imp 72 12180
all 12181
* 5 2910
+ 59 12066
= 12183 12184
ind 72
* 17 2922
= 12187 1
= 69 1
+ 59 0
+ 69 0
= 12191 12112
refl 12190
law 12193
subst 12192 0 12066 12081 12194
= 1 12191
add0 59
law 12197
subst 12196 12190 59 12198 12194
subst 12189 12190 12184 12195 12199
= 12187 70
refl 12183
law 12202
subst 12201 2910 1 8715 12203
subst 12188 59 12184 12200 12204
mp 12185 12186 12205
* 112 11279
= 12207 1
* 17 9
s 18
* 112 12210
= 12211 1
+ 68 17
* 112 18
+ 12214 112
= 12215 1
+ 71 17
+ 348 148
+ 12218 112
= 12219 1
+ 70 17
+ 69 12221
+ 148 112
+ 348 12223
+ 348 1
= 12224 12225
* 112 6
= 1 12227
mulS 17 1
law 12229
refl 12178
law 12231
subst 12228 12178 12221 12230 12232
refl 12222
law 12234
subst 12226 12221 12178 12233 12235
+ 12218 1
+ 348 12146
= 12237 12238
+ 6703 5
+ 12240 1
+ 6703 8
= 12241 12242
all 12243
spec 23 69 1037
spec 12244 70 12245
spec 12239 17 12246
subst 12220 12222 12179 12236 12247
= 12215 876
refl 12213
law 12250
subst 12249 68 71 1037 12251
subst 12216 12217 12179 12248 12252
mulS 17 8
law 12254
subst 12212 12213 12179 12253 12255
= 12207 238
addS 5 1
law 12258
refl 12177
law 12260
subst 12257 11265 9 12259 12261
subst 12208 12209 12179 12256 12262
intro 12263
gen 12264
mp 12182 12206 12265
gen 12266
gen 12267
mp 75 12176 12268
intro 12269
= 12054 10268
imp 65 12271
all 12272
= 12060 48
ind 65
= 12066 1
* 0 5
= 1 12277
spec 49 1 1037
refl 48
law 12280
subst 12278 48 0 12279 12281
subst 12276 0 48 12282 12071
mp 12274 12275 12283
= 12101 1
= 12098 1
+ 64 5
* 6 17
= 1 12288
spec 62 1 1037
spec 61 5 12290
refl 10268
law 12292
subst 12289 10268 12287 12291 12293
= 12098 42
refl 12096
law 12296
subst 12295 59 64 1037 12297
subst 12286 12287 10268 12294 12298
subst 12285 12096 10268 12299 12104
intro 12300
gen 12301
mp 12273 12284 12302
gen 12303
mp 67 12270 12304
intro 12305
* 6 193
+ 12054 193
= 12307 12308
imp 61 12309
all 12310
+ 12060 0
= 10391 12312
ind 61
= 10395 1
+ 12066 0
= 1 12316
add0 12060
law 12318
refl 12312
law 12320
subst 12317 12312 12060 12319 12321
subst 10243 12060 12312 12322 12074
subst 12315 0 12312 12323 10399
mp 12313 12314 12324
* 168 6
= 12326 1
+ 8936 168
= 12328 1
+ 60 6
+ 69 5
+ 12331 168
= 12332 1
+ 60 5
s 12334
+ 12331 17
s 12336
= 12337 1
+ 12096 1
s 12339
+ 12098 5
s 12341
= 12342 1
+ 12096 193
+ 12098 6
= 12345 11267
refl 12344
law 12347
subst 12346 12096 12054 12107 12348
= 1 12345
addS 12096 1
law 12351
subst 12350 12344 12340 12352 12348
subst 12343 12344 12308 12349 12353
= 12337 193
+ 12331 1
+ 12112 5
= 12356 12357
+ 445 1
+ 12225 5
= 12359 12360
all 12361
spec 29 59 1037
spec 12362 1 12363
spec 12358 5 12364
refl 12335
law 12366
subst 12355 12334 12339 12365 12367
subst 12338 12340 12308 12354 12368
addS 60 5
law 12370
subst 12333 12335 12308 12369 12371
= 12328 11271
subst 12373 58 60 1037 10521
subst 12329 12330 12308 12372 12374
mulS 6 1
law 12376
subst 12327 10519 12308 12375 12377
intro 12378
gen 12379
mp 12311 12325 12380
gen 12381
mp 63 12306 12382
intro 12383
* 51 193
= 12385 193
imp 56 12386
all 12387
* 51 0
= 12389 0
ind 56
mul0 51
law 12392
mp 12390 12391 12393
* 51 6
= 12395 1
+ 55 51
+ 6541 51
= 12398 1
+ 55 0
s 12400
+ 6541 0
s 12402
= 12403 1
s 55
s 6541
= 12406 193
refl 12405
law 12408
subst 12407 55 1 1037 12409
= 12403 193
add0 55
law 12412
refl 12401
law 12414
subst 12411 12400 55 12413 12415
subst 12404 12405 193 12410 12416
addS 55 0
law 12418
subst 12399 12401 193 12417 12419
mulS 51 1
law 12421
subst 12396 12397 193 12420 12422
intro 12423
gen 12424
mp 12388 12394 12425
mp 57 12384 12426
intro 12427
= 6067 1
+ 12060 1
+ 12066 5
= 12431 1
= 12431 13
refl 12430
law 12434
subst 12433 12060 0 12071 12435
subst 12432 2 1 12040 12436
mulS 1 0
law 12438
subst 12429 12430 1 12437 12439
gen 12440
mp 54 12428 12441
intro 12442
* 0 193
= 12444 0
imp 49 12445
all 12446
* 0 0
= 12448 0
ind 49
mul0 0
law 12451
mp 12449 12450 12452
* 0 6
= 12454 1
+ 48 0
+ 12277 0
= 12457 1
add0 48
law 12459
subst 12458 48 0 1037 12460
mulS 0 1
law 12462
subst 12455 12456 0 12461 12463
intro 12464
gen 12465
mp 12447 12453 12466
mp 50 12443 12467
intro 12468
= 113 25
imp 12470 1635
= 128 8
= 127 5
imp 12472 12473
all 12474
spec 40 17 1037
spec 12475 5 12476
spec 12471 1 12477
= 135 1
= 917 1
spec 14 5 8708
subst 12480 13 8 12481 1037
subst 12479 42 8 12482 11359
mp 36 12478 12483
intro 12484
gen 12485
gen 12486
gen 12487
mp 47 12469 12488
intro 12489
+ 17 193
= 12491 11265
imp 12492 37
imp 38 12493
all 12494
= 2922 2910
imp 12496 104
ind 38
subst 12020 2910 1 8715 1037
subst 1341 2922 1 12499 11284
intro 12500
mp 12497 12498 12501
= 11322 9
inj 25 8
law 12504
+ 112 6
= 12506 1
subst 12507 11265 9 12259 1037
= 1 12506
addS 17 1
law 12510
refl 12491
law 12512
subst 12509 12491 11322 12511 12513
subst 11325 12491 9 12508 12514
mp 12503 12505 12515
mp 36 1037 12516
intro 12517
intro 12518
gen 12519
mp 12495 12502 12520
gen 12521
gen 12522
mp 41 12490 12523
intro 12524
+ 112 18
= 12526 1
+ 12135 5
= 12528 1
+ 755 1
+ 17 112
+ 12531 1
= 12532 6778
spec 5975 17 5976
spec 12533 1 12534
= 12528 13
spec 3707 5 3708
refl 19
law 12538
subst 12536 18 755 12537 12539
subst 12529 12530 31 12535 12540
= 1 12528
+ 12135 1
= 12543 6777
spec 6802 5 6803
spec 12544 1 12545
subst 12542 19 20 12546 12539
subst 12527 19 31 12541 12547
gen 12548
gen 12549
gen 12550
mp 35 12525 12551
intro 12552
+ 17 13
+ 135 17
= 1 12555
spec 6802 1 6803
spec 5974 5 12557
refl 26
law 12559
subst 12556 26 12554 12558 12560
= 12526 113
refl 20
law 12563
subst 12562 8 13 6283 12564
subst 12527 12554 26 12561 12565
subst 12529 20 26 12566 12546
gen 12567
gen 12568
gen 12569
mp 30 12553 12570
intro 12571
+ 18 193
+ 17 11265
= 12573 12574
imp 21 12575
all 12576
+ 8 0
+ 5 2910
= 12578 12579
ind 21
+ 18 0
= 12582 1
= 18 25
= 1 2922
refl 2910
law 12586
subst 12585 2910 1 8715 12587
refl 8
law 12589
subst 12584 1 2910 12588 12590
add0 8
law 12592
subst 12583 8 12579 12591 12593
mp 12580 12581 12594
+ 12135 6
= 12596 1
s 19
s 12528
= 12599 1
s 20
s 12526
= 12602 1
+ 17 9
+ 112 12210
= 12605 113
= 1 11279
subst 12607 11265 9 12259 11295
refl 12604
law 12609
subst 12606 9 11265 12608 12610
= 1 12605
addS 17 8
law 12613
subst 12612 12604 12601 12614 12610
subst 12603 12604 12574 12611 12615
= 12599 193
refl 12598
law 12618
subst 12617 19 20 1037 12619
subst 12600 12601 12574 12616 12620
addS 18 1
law 12622
subst 12597 12598 12574 12621 12623
intro 12624
gen 12625
mp 12577 12595 12626
gen 12627
gen 12628
mp 24 12572 12629
intro 12630
= 11265 8652
imp 14 12632
all 12633
= 2910 2
ind 14
+ 0 5
= 1 12637
refl 2
law 12639
subst 12638 2 1 12040 12640
subst 12018 1 2 12641 8715
mp 12635 12636 12642
= 12210 1
s 13
= 1 8655
spec 11 1 1037
spec 10 5 12647
subst 12646 8652 12645 12648 8727
= 12210 193
refl 9
law 12651
subst 12650 8 13 1037 12652
subst 12644 12645 8652 12649 12653
subst 11280 9 8652 12654 12259
intro 12655
gen 12656
mp 12634 12643 12657
gen 12658
mp 16 12631 12659
intro 12660
+ 6 193
s 11265
= 12662 12663
imp 10 12664
all 12665
+ 193 0
= 12667 8712
ind 10
+ 6 0
= 12670 1
subst 11217 1 2910 12588 11242
add0 193
law 12673
subst 12671 193 8712 12672 12674
mp 12668 12669 12675
+ 168 6
= 12677 1
s 7
s 8658
= 12680 1
s 9
s 12210
= 12683 193
refl 12682
law 12685
subst 12684 9 11265 12608 12686
= 12680 193
refl 12679
law 12689
subst 12688 7 9 1037 12690
subst 12681 12682 12663 12687 12691
addS 6 1
law 12693
subst 12678 12679 12663 12692 12694
intro 12695
gen 12696
mp 12666 12676 12697
gen 12698
mp 12 12661 12699
intro 12700
+ 0 193
= 12702 193
imp 3 12703
all 12704
+ 0 0
= 12706 0
ind 3
mp 12707 12708 2918
+ 0 6
= 12710 1
s 2
s 12637
= 12713 193
refl 12712
law 12715
subst 12714 2 1 1037 12716
addS 0 1
law 12718
subst 12711 12712 193 12717 12719
intro 12720
gen 12721
mp 12705 12709 12722
mp 4 12701 12723"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)) → False)) → False) → False)) → False) → ((((n11 = n9) → (n12 = (n13 + n10))) → ((((n11 = n9) → False) → (n12 = n13)) → False)) → False))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((n11 + n14) = n9) → False)) → False) → (n13 = n12)) → ((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n11) → False)) → False) → (n13 = (n12 + n10))) → False)) → False))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n6 = 0))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))))))))))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)))) → (((n11 = n9) → (n12 = (n13 + n10))) ∧ (((n11 = n9) → False) → (n12 = n13))))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n11 + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n14 : Nat, ((n11 + n14) = n9)) → (n13 = n12)) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n11)) → (n13 = (n12 + n10)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n6 = 0))))))))))))))) :=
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
