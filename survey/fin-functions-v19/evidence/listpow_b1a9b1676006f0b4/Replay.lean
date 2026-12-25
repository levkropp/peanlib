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
z
s 82
s 83
+ 84 2
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
= 25 33
imp 101 10
all 102
imp 103 10
* 6 40
s 105
+ 106 2
s 24
* 108 0
s 109
= 107 110
imp 111 10
all 112
imp 113 10
* 2 110
+ 115 105
= 4 116
imp 117 10
all 118
imp 119 10
imp 120 10
imp 114 121
imp 122 10
imp 64 123
imp 104 124
all 125
all 126
+ 5 2
v n5
s 129
* 130 6
s 131
= 128 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 4
= 14 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
imp 145 10
imp 127 146
imp 147 10
imp 148 10
imp 100 149
imp 150 10
imp 151 10
all 152
imp 153 10
imp 154 10
all 155
imp 156 10
= 3 132
imp 158 10
all 159
imp 160 10
+ 137 0
= 14 162
imp 163 10
all 164
imp 165 10
imp 166 10
imp 161 167
imp 168 10
imp 169 10
imp 127 170
imp 171 10
imp 172 10
imp 100 173
imp 174 10
imp 175 10
all 176
imp 177 10
imp 178 10
all 179
imp 180 10
= 6 2
imp 181 182
imp 157 183
all 184
all 185
all 186
all 187
imp 188 10
imp 81 189
imp 190 10"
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
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
= 169 0
imp 734 89
all 735
imp 736 89
* 5 512
s 738
+ 739 1
s 168
* 741 112
s 742
= 740 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 738
= 127 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
imp 325 756
imp 737 757
all 758
all 759
= 665 720
imp 761 89
all 762
imp 763 89
+ 725 112
= 17 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 764 770
imp 771 89
imp 772 89
imp 760 773
imp 774 89
imp 775 89
imp 733 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
= 1 51
imp 784 785
all 786
all 787
s 512
= 169 789
imp 790 89
all 791
imp 792 89
* 5 519
s 794
+ 795 1
= 796 743
imp 797 89
all 798
imp 799 89
+ 748 794
= 127 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 800 806
imp 807 89
imp 325 808
imp 793 809
all 810
all 811
s 561
* 813 5
s 814
= 665 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 112
= 17 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
imp 828 89
imp 812 829
imp 830 89
imp 831 89
imp 733 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 837 89
all 838
imp 839 89
= 169 519
imp 841 89
all 842
imp 843 89
* 5 690
s 845
+ 846 1
= 847 743
imp 848 89
all 849
imp 850 89
+ 748 845
= 127 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 325 859
imp 844 860
all 861
all 862
* 563 5
s 864
= 665 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 112
= 17 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
imp 878 89
imp 863 879
imp 880 89
imp 881 89
imp 733 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
* 1 112
= 5 891
imp 892 89
imp 890 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 840 898
all 899
all 900
all 901
= 562 865
imp 903 89
all 904
imp 905 89
+ 870 127
= 17 907
imp 908 89
all 909
imp 910 89
imp 911 89
imp 906 912
imp 913 89
imp 914 89
imp 863 915
imp 916 89
imp 917 89
imp 733 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 890 104
imp 926 927
all 928
all 929
all 930
all 931
hyp
mp 716 933 933
mp 932 934 933
intro 935
intro 936
s 519
= 169 938
imp 939 89
all 940
imp 941 89
imp 942 860
all 943
all 944
s 563
* 946 5
s 947
= 562 948
imp 949 89
all 950
imp 951 89
* 1 948
+ 953 127
= 17 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
imp 961 89
imp 945 962
imp 963 89
imp 964 89
imp 733 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 970 89
all 971
imp 972 89
= 665 948
imp 974 89
all 975
imp 976 89
+ 953 112
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 945 986
imp 987 89
imp 988 89
imp 733 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 104
imp 973 998
all 999
all 1000
imp 930 1001
all 1002
imp 737 809
all 1004
all 1005
= 562 720
imp 1007 89
all 1008
imp 1009 89
+ 725 127
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 89
imp 1006 1019
imp 1020 89
imp 1021 89
imp 733 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1006 773
imp 1031 89
imp 1032 89
imp 733 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 104
imp 1030 1042
all 1043
all 1044
ind 930
= 17 1
= 1 5
imp 737 860
all 1049
all 1050
imp 1051 773
imp 1052 89
imp 1053 89
imp 733 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 785
spec 787 17 933
spec 1063 1 1064
mp 1041 1065 933
refl 1
law 1067
subst 1048 1 51 1066 1068
spec 1063 5 1064
mp 1030 1070 933
subst 1047 51 1 1069 1071
intro 1072
intro 1073
gen 1074
gen 1075
mp 1045 1046 1076
= 169 690
imp 1078 89
all 1079
imp 1080 89
v n9
* 5 1082
s 1083
+ 1084 1
= 1085 743
imp 1086 89
all 1087
imp 1088 89
+ 748 1083
= 127 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1089 1095
imp 1096 89
imp 325 1097
imp 1081 1098
all 1099
all 1100
* 789 5
s 1102
= 665 1103
imp 1104 89
all 1105
imp 1106 89
* 1 1103
+ 1108 112
= 17 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1107 1114
imp 1115 89
imp 1116 89
imp 1101 1117
imp 1118 89
imp 1119 89
imp 733 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
* 1 127
= 17 1129
imp 1130 89
imp 1128 1131
imp 1132 89
imp 1133 89
all 1134
s 690
= 169 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 1098
all 1141
all 1142
s 789
* 1144 5
s 1145
= 665 1146
imp 1147 89
all 1148
imp 1149 89
* 1 1146
+ 1151 112
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1150 1157
imp 1158 89
imp 1159 89
imp 1143 1160
imp 1161 89
imp 1162 89
imp 733 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
= 169 1082
imp 1172 89
all 1173
imp 1174 89
v n10
* 5 1176
s 1177
+ 1178 1
= 1179 743
imp 1180 89
all 1181
imp 1182 89
+ 748 1177
= 127 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1183 1189
imp 1190 89
imp 325 1191
imp 1175 1192
all 1193
all 1194
* 938 5
s 1196
= 665 1197
imp 1198 89
all 1199
imp 1200 89
* 1 1197
+ 1202 112
= 17 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
imp 1210 89
imp 1195 1211
imp 1212 89
imp 1213 89
imp 733 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
* 1 364
= 5 1223
imp 1224 89
imp 1222 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1171 1230
imp 793 1192
all 1232
all 1233
imp 1234 829
imp 1235 89
imp 1236 89
imp 733 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
v n11
* 5 1246
s 1247
+ 1248 1
= 1249 743
imp 1250 89
all 1251
imp 1252 89
+ 748 1247
= 127 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1253 1259
imp 1260 89
imp 325 1261
imp 844 1262
all 1263
all 1264
imp 1265 879
imp 1266 89
imp 1267 89
imp 733 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
* 1 512
= 5 1277
imp 1278 89
imp 1276 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1245 1284
all 1285
spec 901 112 933
spec 1286 17 1287
spec 1231 5 1288
mp 973 1289 933
= 17 1223
imp 1291 89
imp 1222 1292
imp 1293 89
imp 1294 89
all 1295
= 562 1146
imp 1297 89
all 1298
imp 1299 89
+ 1151 127
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
imp 1308 89
imp 1143 1309
imp 1310 89
imp 1311 89
imp 733 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
s 1082
= 169 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 1192
all 1326
all 1327
s 938
* 1329 5
s 1330
= 665 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 112
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
imp 1328 1345
imp 1346 89
imp 1347 89
imp 733 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
= 169 1176
imp 1357 89
all 1358
imp 1359 89
imp 1360 1262
all 1361
all 1362
* 1136 5
s 1364
= 665 1365
imp 1366 89
all 1367
imp 1368 89
* 1 1365
+ 1370 112
= 17 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
imp 1378 89
imp 1363 1379
imp 1380 89
imp 1381 89
imp 733 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 1279
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1356 1395
imp 793 1262
all 1397
all 1398
imp 1399 829
imp 1400 89
imp 1401 89
imp 733 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
v n12
* 5 1411
s 1412
+ 1413 1
= 1414 743
imp 1415 89
all 1416
imp 1417 89
+ 748 1412
= 127 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1418 1424
imp 1425 89
imp 325 1426
imp 844 1427
all 1428
all 1429
imp 1430 879
imp 1431 89
imp 1432 89
imp 733 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
* 1 519
= 5 1442
imp 1443 89
imp 1441 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1410 1449
all 1450
spec 901 127 933
spec 1451 112 1452
spec 1396 5 1453
mp 1320 1454 933
= 112 17
= 127 1
* 5 364
* 17 512
= 1459 1
= 1 112
mp 1291 933 933
intro 1462
intro 1463
mp 1293 933 1464
intro 1465
dne 1466
refl 17
law 1468
subst 1461 17 1223 1467 1469
= 1459 1277
= 562 1197
imp 1472 89
all 1473
imp 1474 89
+ 1202 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1195 1484
imp 1485 89
imp 1486 89
imp 733 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
+ 563 1
= 1496 1365
imp 1497 89
all 1498
imp 1499 89
+ 1370 364
= 17 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 1508 89
imp 1363 1509
imp 1510 89
imp 1511 89
imp 733 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1390 1047
imp 1520 1521
= 169 1246
imp 1523 89
all 1524
imp 1525 89
imp 1526 1427
all 1527
all 1528
* 1321 5
s 1530
= 562 1531
imp 1532 89
all 1533
imp 1534 89
* 1 1531
+ 1536 127
= 17 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1535 1542
imp 1543 89
imp 1544 89
imp 1529 1545
imp 1546 89
imp 1547 89
imp 733 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
= 665 1531
imp 1557 89
all 1558
imp 1559 89
+ 1536 112
= 17 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1560 1566
imp 1567 89
imp 1568 89
imp 1529 1569
imp 1570 89
imp 1571 89
imp 733 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 104
imp 1556 1581
all 1582
spec 1583 5 933
spec 1522 1 1584
= 112 1458
imp 1586 89
imp 1495 1587
mp 1495 933 933
intro 1589
intro 1590
mp 1588 933 1591
intro 1592
dne 1593
mp 1495 1585 1594
mp 1222 933 933
intro 1596
intro 1597
mp 1293 933 1598
intro 1599
dne 1600
mp 1222 1595 1601
refl 1458
law 1603
subst 1471 5 1 1602 1604
subst 1460 1223 17 1470 1605
mp 1586 933 933
intro 1607
intro 1608
mp 1588 933 1609
intro 1610
dne 1611
subst 1457 1458 17 1606 1612
mp 1456 933 1613
intro 1614
gen 1615
mp 1296 1455 1616
intro 1617
dne 1618
mp 37 933 1619
intro 1620
gen 1621
mp 1135 1290 1622
intro 1623
dne 1624
intro 1625
intro 1626
gen 1627
gen 1628
intro 1629
gen 1630
mp 1003 1077 1631
gen 1632
mp 932 937 1633
intro 1634
imp 1135 89
= 112 1223
imp 1637 89
imp 1222 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
* 563 17
s 1644
= 7 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 5
= 112 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
imp 1658 89
all 1659
= 364 318
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 307 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
all 1670
spec 335 5 933
spec 1671 1 1672
spec 333 112 1673
= 127 1277
imp 1675 89
imp 1390 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
spec 1679 1 933
= 127 726
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 724 1687
imp 1688 89
= 512 318
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 307 1694
imp 1695 89
= 512 1090
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1089 1701
imp 1702 89
imp 1696 1703
imp 1081 1704
all 1705
all 1706
= 169 1103
imp 1708 89
all 1709
imp 1710 89
+ 1108 17
= 127 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 1719 89
imp 1707 1720
imp 1721 89
imp 1722 89
imp 1689 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
spec 1220 17 933
* 51 17
s 1730
= 718 1731
imp 1732 89
all 1733
imp 1734 89
* 1 1731
+ 1736 51
= 112 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1735 1742
imp 1743 89
= 364 643
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 641 1749
imp 1750 89
* 741 127
s 1752
= 847 1753
imp 1754 89
all 1755
imp 1756 89
* 1 1753
+ 1758 845
= 364 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1757 1764
imp 1765 89
imp 1751 1766
imp 844 1767
all 1768
all 1769
imp 1770 1659
imp 1771 89
imp 1772 89
imp 1744 1773
imp 1774 89
spec 1726 5 933
mp 1744 933 933
= 665 1136
imp 1778 89
all 1779
imp 1780 89
= 7 384
imp 1782 89
all 1783
imp 1784 89
* 1 384
+ 1786 5
= 512 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
s 283
* 1795 364
s 1796
= 1085 1797
imp 1798 89
all 1799
imp 1800 89
* 1 1797
+ 1802 1083
= 512 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1801 1808
imp 1809 89
imp 1794 1810
imp 1781 1811
* 741 512
s 1813
= 1179 1814
imp 1815 89
all 1816
imp 1817 89
* 1 1814
+ 1819 1177
= 519 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1818 1825
imp 1826 89
imp 528 1827
imp 1325 1828
all 1829
spec 1830 5 933
spec 1812 1 1831
+ 519 1
= 1833 938
imp 1834 89
all 1835
imp 1836 89
= 665 690
imp 1838 89
all 1839
imp 1840 89
+ 690 1
= 1842 5
imp 1843 89
all 1844
imp 1845 89
= 665 5
imp 1847 89
all 1848
imp 1849 89
imp 1846 1850
imp 1841 1851
= 562 17
imp 1853 89
all 1854
imp 1855 89
= 562 5
imp 1857 89
all 1858
imp 1859 89
imp 108 1860
imp 1856 1861
all 1862
spec 125 6 933
spec 1863 512 1864
spec 1852 789 1865
mp 844 1866 933
spec 102 512 933
mp 1837 1867 1868
mp 942 1832 1869
mp 1751 1870 933
intro 1871
intro 1872
gen 1873
gen 1874
mp 1770 933 1875
mp 1658 1876 933
intro 1877
mp 1772 1777 1878
intro 1879
mp 1775 1776 1880
intro 1881
mp 1728 1729 1882
intro 1883
mp 1222 933 1884
* 946 17
s 1886
= 740 1887
imp 1888 89
all 1889
imp 1890 89
* 1 1887
+ 1892 738
= 112 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1891 1898
imp 1899 89
= 562 1887
imp 1901 89
all 1902
imp 1903 89
+ 1892 127
= 112 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
* 1144 112
s 1913
= 1496 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 364
= 127 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
= 7 1914
imp 1928 89
all 1929
imp 1930 89
+ 1919 5
= 127 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 1457
imp 1927 1940
* 1329 127
s 1942
= 169 1943
imp 1944 89
all 1945
imp 1946 89
* 1 1943
+ 1948 17
= 364 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1947 1954
imp 1955 89
= 7 1943
imp 1957 89
all 1958
imp 1959 89
+ 1948 5
= 364 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1967 89
imp 1968 104
imp 1956 1969
all 1970
= 169 384
imp 1972 89
all 1973
imp 1974 89
+ 1786 17
= 512 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
imp 1794 104
imp 1983 1984
all 1985
all 1986
= 519 462
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 460 1992
imp 1993 89
= 519 617
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 616 1999
imp 2000 89
imp 2001 104
imp 1994 2002
all 2003
all 2004
all 2005
spec 630 17 933
spec 2006 5 2007
spec 1987 561 2008
spec 1971 112 2009
spec 1941 1223 2010
mp 1912 2011 933
= 1496 563
imp 2013 89
all 2014
imp 2015 89
+ 789 1
= 2017 789
imp 2018 89
all 2019
imp 2020 89
* 789 112
s 2022
= 7 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 5
= 127 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
= 796 1914
imp 2037 89
all 2038
imp 2039 89
+ 1919 794
= 127 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2040 2046
imp 2047 89
imp 2036 2048
imp 2021 2049
imp 942 1767
all 2051
spec 2052 127 933
spec 2050 1 2053
spec 92 561 933
mp 2016 2054 2055
mp 1658 2056 933
mp 1900 2012 2057
mp 1637 1885 2058
intro 2059
mp 1640 1682 2060
intro 2061
mp 1681 933 2062
intro 2063
gen 2064
mp 1660 1674 2065
intro 2066
dne 2067
intro 2068
mp 828 933 933
intro 2070
intro 2071
mp 830 933 2072
intro 2073
dne 2074
mp 828 2069 2075
intro 2076
mp 812 933 933
intro 2078
intro 2079
mp 830 933 2080
intro 2081
dne 2082
mp 812 2077 2083
intro 2084
mp 831 933 933
intro 2086
intro 2087
mp 833 933 2088
intro 2089
dne 2090
mp 831 2085 2091
intro 2092
mp 733 933 933
intro 2094
intro 2095
mp 833 933 2096
intro 2097
dne 2098
mp 733 2093 2099
intro 2100
mp 834 2101 933
mp 1643 933 2102
intro 2103
gen 2104
mp 836 933 2105
intro 2106
dne 2107
mp 1636 933 2108
intro 2109
gen 2110
mp 839 933 2111
intro 2112
dne 2113
intro 2114
gen 2115
gen 2116
gen 2117
mp 902 1635 2118
intro 2119
= 5 51
= 17 51
= 562 1731
imp 2123 89
all 2124
imp 2125 89
+ 1736 127
= 112 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
= 7 1731
imp 2135 89
all 2136
imp 2137 89
+ 1736 5
= 112 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
= 112 1
imp 2146 2147
imp 2134 2148
* 51 112
s 2150
= 169 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 17
= 127 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
= 7 2151
imp 2165 89
all 2166
imp 2167 89
+ 2156 5
= 127 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
imp 2176 104
imp 2164 2177
all 2178
= 512 462
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 460 2184
imp 2185 89
= 512 617
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 616 2191
imp 2192 89
imp 2193 104
imp 2186 2194
all 2195
all 2196
all 2197
spec 630 5 933
spec 2198 1 2199
spec 628 0 2200
spec 2179 17 2201
spec 2149 51 2202
mp 772 2203 933
mp 733 2204 933
intro 2205
mp 772 933 933
intro 2207
intro 2208
mp 774 933 2209
intro 2210
dne 2211
mp 772 2206 2212
intro 2213
mp 760 933 933
intro 2215
intro 2216
mp 774 933 2217
intro 2218
dne 2219
mp 760 2214 2220
intro 2221
mp 775 933 933
intro 2223
intro 2224
mp 777 933 2225
intro 2226
dne 2227
mp 775 2222 2228
intro 2229
mp 777 933 2096
intro 2231
dne 2232
mp 733 2230 2233
intro 2234
mp 778 2235 933
mp 2122 933 2236
intro 2237
gen 2238
mp 780 933 2239
intro 2240
dne 2241
mp 2121 933 2242
intro 2243
gen 2244
mp 783 933 2245
intro 2246
dne 2247
intro 2248
gen 2249
gen 2250
mp 788 2120 2251
intro 2252
imp 363 268
imp 229 2254
all 2255
+ 364 17
+ 2257 1
= 2258 5
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
imp 2265 89
imp 229 2266
imp 2267 89
imp 2268 89
all 2269
+ 512 112
+ 2271 1
= 2272 5
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 271 2277
imp 2278 89
imp 2279 89
imp 229 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
spec 281 113 933
spec 2285 5 2286
* 168 690
s 2288
= 7 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 5
= 1082 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
imp 2302 325
imp 844 2303
all 2304
all 2305
imp 2306 89
imp 914 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 699 650
imp 683 2316
all 2317
all 2318
imp 2319 89
all 2320
+ 364 1
= 2322 5
imp 2323 89
all 2324
imp 2325 89
= 8 364
imp 2327 89
all 2328
imp 2329 89
imp 2330 268
imp 229 2331
all 2332
+ 512 1
= 2334 5
imp 2335 89
all 2336
imp 2337 89
imp 2302 650
imp 844 2339
all 2340
all 2341
imp 2342 89
all 2343
imp 2344 89
imp 2338 2345
imp 2333 2346
imp 229 2347
= 1833 5
imp 2349 89
all 2350
imp 2351 89
* 168 1082
s 2353
= 7 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 5
= 1176 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
imp 2367 650
imp 511 2368
all 2369
all 2370
imp 2371 89
all 2372
imp 2373 89
imp 2352 2374
imp 271 2375
imp 229 2376
all 2377
= 1246 521
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 518 2383
imp 2384 89
imp 2385 650
imp 511 2386
all 2387
all 2388
imp 2389 89
all 2390
imp 2391 89
imp 1846 2392
imp 271 2393
imp 229 2394
all 2395
all 2396
spec 663 127 933
spec 2397 112 2398
spec 2378 17 2399
spec 2348 1 2400
mp 229 2401 933
mp 2256 2402 933
= 2322 2257
imp 2404 89
all 2405
imp 2406 89
= 2334 2271
imp 2408 89
all 2409
imp 2410 89
imp 2276 2338
imp 2411 2412
= 1833 17
imp 2414 89
all 2415
imp 2416 89
imp 108 2352
imp 2417 2418
all 2419
+ 127 5
spec 125 127 933
spec 2420 2421 2422
spec 2413 1 2423
= 2421 2421
spec 2405 5 933
refl 2421
law 2427
mp 2425 2426 2428
intro 2429
mp 2407 2424 2430
mp 2262 2431 933
mp 2326 2403 2432
= 1496 1103
imp 2434 89
all 2435
imp 2436 89
+ 1108 364
= 17 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2437 2443
imp 2444 89
imp 2367 325
imp 1081 2446
all 2447
all 2448
imp 2449 89
imp 2445 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
* 563 112
s 2459
= 562 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 127
= 5 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
= 7 381
imp 2474 89
all 2475
imp 2476 89
* 1 381
+ 2478 5
= 127 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2477 2484
imp 2485 89
= 112 2479
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2477 2491
imp 2492 89
imp 2486 2493
imp 844 2494
all 2495
all 2496
imp 2497 89
imp 2473 2498
imp 2499 89
imp 2500 89
all 2501
imp 2330 416
imp 229 2503
all 2504
= 8 512
imp 2506 89
all 2507
imp 2508 89
imp 2509 497
imp 229 2510
all 2511
* 789 127
s 2513
= 169 2514
imp 2515 89
all 2516
imp 2517 89
* 1 2514
+ 2519 17
= 5 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2518 2525
imp 2526 89
= 364 521
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 518 2532
imp 2533 89
imp 2534 535
imp 1081 2535
all 2536
all 2537
imp 2538 89
imp 2527 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 264 2544
imp 2512 2545
imp 493 2546
imp 264 368
imp 229 2548
all 2549
= 5 1976
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 1975 2555
imp 2556 89
= 512 692
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 689 2562
imp 2563 89
= 112 692
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 689 2569
imp 2570 89
imp 2564 2571
imp 511 2572
all 2573
all 2574
imp 2575 89
imp 2557 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 363 2581
imp 2550 2582
imp 359 2583
all 2584
spec 551 1 933
spec 550 5 2586
spec 2585 112 2587
spec 2547 17 2588
mp 225 2589 933
mp 2505 2590 933
= 2272 17
imp 2592 89
all 2593
imp 2594 89
= 113 2271
imp 2596 89
all 2597
imp 2598 89
+ 519 127
= 128 2600
imp 2601 89
all 2602
imp 2603 89
+ 2600 1
= 2605 5
imp 2606 89
all 2607
imp 2608 89
imp 2609 635
imp 2604 2610
= 2322 17
imp 2612 89
all 2613
imp 2614 89
imp 108 2326
imp 2615 2616
all 2617
spec 125 17 933
spec 2618 2257 2619
spec 2611 5 2620
+ 17 364
= 2622 2257
spec 2597 364 933
+ 1 112
= 113 2625
spec 15 17 933
spec 2626 364 2627
mp 2623 2624 2628
intro 2629
mp 2599 2621 2630
mp 2595 2631 933
mp 117 2591 2632
= 2017 1197
imp 2634 89
all 2635
imp 2636 89
+ 1202 512
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2637 2643
imp 2644 89
* 168 1176
s 2646
= 7 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 5
= 1246 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 2660 325
imp 1175 2661
all 2662
all 2663
imp 2664 89
imp 2645 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
spec 2671 1 933
imp 2302 2493
imp 844 2675
all 2676
all 2677
imp 2678 89
imp 2473 2679
imp 2680 89
spec 2453 17 933
mp 2473 933 933
* 283 512
s 2684
= 7 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 5
= 364 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
= 127 2691
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2689 2703
imp 2704 89
imp 2698 2705
imp 1841 2706
= 364 692
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 689 2712
imp 2713 89
imp 2564 2714
imp 1175 2715
all 2716
spec 2717 5 933
spec 2707 1 2718
mp 844 2719 933
* 283 1082
s 2721
= 7 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 5
= 1176 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2735 2698
imp 1841 2736
imp 2660 2564
imp 1175 2738
all 2739
spec 2740 5 933
spec 2737 1 2741
mp 844 2742 933
mp 2302 2743 933
mp 2486 2720 2744
intro 2745
intro 2746
gen 2747
gen 2748
mp 2678 2683 2749
intro 2750
mp 2681 2682 2751
intro 2752
mp 2455 2674 2753
intro 2754
intro 2755
mp 2497 933 933
intro 2757
intro 2758
mp 2499 933 2759
intro 2760
dne 2761
mp 2497 2756 2762
intro 2763
intro 2683
intro 2765
mp 2499 933 2766
intro 2767
dne 2768
mp 2473 2764 2769
intro 2770
mp 2500 2771 933
mp 2673 933 2772
intro 2773
gen 2774
mp 2502 2633 2775
intro 2776
dne 2777
mp 2458 933 2778
intro 2779
gen 2780
mp 2321 2433 2781
intro 2782
dne 2783
intro 2784
mp 2262 933 933
intro 2786
intro 2787
mp 2264 933 2788
intro 2789
dne 2790
mp 2262 2785 2791
intro 2792
mp 2256 933 933
intro 2794
intro 2795
mp 2264 933 2796
intro 2797
dne 2798
mp 2256 2793 2799
intro 2800
mp 2265 933 933
intro 2802
intro 2803
mp 2267 933 2804
intro 2805
dne 2806
mp 2265 2801 2807
intro 2808
mp 229 933 933
intro 2810
intro 2811
mp 2267 933 2812
intro 2813
dne 2814
mp 229 2809 2815
intro 2816
mp 2268 2817 933
mp 2315 933 2818
intro 2819
gen 2820
mp 2270 2287 2821
intro 2822
dne 2823
gen 2824
gen 2825
gen 2826
gen 2827
mp 716 2253 2828
intro 2829
= 169 127
imp 2831 89
all 2832
imp 2833 89
imp 699 2493
imp 2834 2835
all 2836
all 2837
imp 2838 89
all 2839
imp 2840 89
imp 264 2841
all 2842
= 25 17
imp 2844 89
all 2845
imp 2846 89
spec 2842 5 933
spec 92 5 933
mp 2847 2848 2849
intro 2850
= 169 561
imp 2852 89
all 2853
imp 2854 89
imp 2855 2835
all 2856
all 2857
imp 2858 89
all 2859
imp 2860 89
imp 423 2861
imp 2842 2862
all 2863
= 2 17
imp 2865 89
all 2866
imp 2867 89
imp 737 651
all 2869
all 2870
imp 2871 89
all 2872
imp 2873 89
imp 2868 2874
ind 2842
= 512 2479
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2477 2881
imp 2882 89
= 0 318
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 307 2888
imp 2889 89
imp 2883 2890
imp 737 2891
all 2892
all 2893
spec 2872 0 933
= 169 17
imp 2896 89
all 2897
imp 2898 89
spec 181 5 933
= 665 0
imp 2901 89
all 2902
imp 2903 89
imp 97 1850
imp 2904 2905
spec 1863 0 1864
spec 2906 5 2907
mp 737 2908 933
spec 97 5 933
mp 2868 2909 2910
mp 2899 2900 2911
intro 2912
dne 2913
intro 2914
intro 2915
gen 2916
gen 2917
mp 2894 2895 2918
intro 2919
intro 2920
mp 2875 2876 2921
mp 264 933 933
= 169 563
imp 2924 89
all 2925
imp 2926 89
imp 2302 535
imp 2927 2928
all 2929
all 2930
imp 2931 89
all 2932
imp 2933 89
= 519 2691
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2689 2939
imp 2940 89
imp 2941 89
all 2942
imp 699 89
all 2944
imp 2945 89
= 1082 318
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 307 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
all 2956
spec 335 364 933
spec 2957 127 2958
spec 2946 5 2959
imp 2367 2571
imp 793 2961
all 2962
all 2963
imp 2964 89
all 2965
imp 2966 89
* 561 364
s 2968
= 169 2969
imp 2970 89
all 2971
imp 2972 89
* 1 2969
+ 2974 17
= 5 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
imp 2714 2571
imp 683 2983
all 2984
all 2985
imp 2986 89
imp 2982 2987
imp 2988 89
imp 2989 89
all 2990
= 216 364
imp 2992 89
all 2993
imp 2994 89
= 59 512
imp 2996 89
all 2997
imp 2998 89
imp 2330 2999
imp 229 3000
all 3001
* 563 512
s 3003
= 169 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 17
= 5 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
= 512 2295
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 2293 3022
imp 3023 89
= 112 2295
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 2293 3029
imp 3030 89
imp 3024 3031
imp 844 3032
all 3033
all 3034
imp 3035 89
imp 3017 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 2330 3041
imp 3002 3042
imp 2995 3043
= 216 512
imp 3045 89
all 3046
imp 3047 89
= 59 519
imp 3049 89
all 3050
imp 3051 89
imp 264 3052
imp 229 3053
all 3054
* 283 519
s 3056
= 169 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 17
= 5 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
= 519 2360
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 2358 3075
imp 3076 89
= 112 2360
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 2358 3082
imp 3083 89
imp 3077 3084
imp 511 3085
all 3086
all 3087
imp 3088 89
imp 3070 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2509 3094
imp 3055 3095
imp 3048 3096
all 3097
= 690 521
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 518 3103
imp 3104 89
imp 3105 535
imp 511 3106
all 3107
all 3108
imp 3109 89
imp 507 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 264 3115
imp 500 3116
imp 493 3117
all 3118
all 3119
spec 551 5 933
spec 3120 112 3121
spec 3098 17 3122
spec 3044 1 3123
mp 359 3124 933
= 8 519
imp 3126 89
all 3127
imp 3128 89
imp 3129 2999
imp 229 3130
spec 3131 1 933
mp 229 3132 933
= 128 512
imp 3134 89
all 3135
imp 3136 89
= 25 364
imp 3138 89
all 3139
imp 3140 89
imp 2326 108
imp 3141 3142
spec 125 1 933
spec 124 112 3144
spec 3143 364 3145
mp 363 3146 933
mp 3137 3147 933
mp 2509 3133 3148
intro 3149
intro 3150
gen 3151
mp 371 3125 3152
= 1833 127
imp 3154 89
all 3155
imp 3156 89
= 25 690
imp 3158 89
all 3159
imp 3160 89
imp 1846 108
imp 3161 3162
spec 124 512 3144
spec 3163 112 3164
* 561 519
s 3166
= 7 3167
imp 3168 89
all 3169
imp 3170 89
* 1 3167
+ 3172 5
= 690 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3171 3178
imp 3179 89
= 8 690
imp 3181 89
all 3182
imp 3183 89
imp 3180 3184
= 8 1082
imp 3186 89
all 3187
imp 3188 89
imp 2302 3189
all 3190
= 1176 318
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 307 3196
imp 3197 89
= 8 1176
imp 3199 89
all 3200
imp 3201 89
imp 3198 3202
all 3203
all 3204
spec 556 512 933
spec 3205 364 3206
spec 3191 17 3207
spec 3185 1 3208
mp 2941 3209 933
mp 3129 3165 3210
mp 3157 3211 933
mp 363 3153 3212
imp 2660 3031
imp 942 3214
all 3215
all 3216
imp 3217 89
all 3218
imp 3219 89
spec 3218 1 933
= 5 364
imp 3222 89
= 665 519
imp 3224 89
all 3225
imp 3226 89
* 283 690
s 3228
= 7 3229
imp 3230 89
all 3231
imp 3232 89
* 1 3229
+ 3234 5
= 512 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3233 3240
imp 3241 89
= 127 3235
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3233 3247
imp 3248 89
imp 3242 3249
imp 3227 3250
= 364 2360
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 2358 3256
imp 3257 89
imp 3077 3258
imp 1081 3259
all 3260
spec 3261 5 933
spec 3251 1 3262
mp 683 3263 933
* 283 1176
s 3265
= 7 3266
imp 3267 89
all 3268
imp 3269 89
* 1 3266
+ 3271 5
= 1246 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3270 3277
imp 3278 89
imp 3279 3242
imp 3227 3280
* 168 1246
s 3282
= 7 3283
imp 3284 89
all 3285
imp 3286 89
* 1 3283
+ 3288 5
= 1411 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3287 3294
imp 3295 89
imp 3296 3077
imp 1081 3297
all 3298
spec 3299 5 933
spec 3281 1 3300
mp 683 3301 933
mp 2367 3302 933
mp 2714 3264 3303
intro 3304
= 25 512
imp 3306 89
all 3307
imp 3308 89
imp 1047 89
imp 3310 1850
imp 121 3311
spec 210 5 933
spec 3312 364 3313
= 665 6
imp 3315 89
all 3316
imp 3317 89
imp 3318 121
spec 252 5 933
spec 3319 364 3320
mp 793 3321 933
mp 3309 3314 3322
mp 3223 3323 933
mp 683 3305 3324
mp 2571 933 3325
intro 3326
* 6 690
s 3328
= 169 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 17
= 127 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
= 1 17
refl 5
law 3344
subst 3343 5 364 933 3345
* 789 1082
s 3347
= 7 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 5
= 1176 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
* 938 690
s 3362
= 7 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 5
= 127 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
= 562 3348
imp 3377 89
all 3378
imp 3379 89
+ 3353 127
= 1176 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3380 3386
imp 3387 89
* 938 1176
s 3389
= 1496 3390
imp 3391 89
all 3392
imp 3393 89
* 1 3390
+ 3395 364
= 1246 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3394 3401
imp 3402 89
= 7 3390
imp 3404 89
all 3405
imp 3406 89
+ 3395 5
= 1246 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3407 3413
imp 3414 89
imp 3415 1457
imp 3403 3416
* 1136 1246
s 3418
= 169 3419
imp 3420 89
all 3421
imp 3422 89
* 1 3419
+ 3424 17
= 1411 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3423 3430
imp 3431 89
= 7 3419
imp 3433 89
all 3434
imp 3435 89
+ 3424 5
= 1411 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3436 3442
imp 3443 89
imp 3444 104
imp 3432 3445
all 3446
* 283 1411
s 3448
= 169 3449
imp 3450 89
all 3451
imp 3452 89
v n13
* 1 3449
+ 3455 17
= 3454 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3453 3461
imp 3462 89
= 7 3449
imp 3464 89
all 3465
imp 3466 89
+ 3455 5
= 3454 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3467 3473
imp 3474 89
imp 3475 104
imp 3463 3476
all 3477
all 3478
v n14
= 3480 462
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 460 3485
imp 3486 89
= 3480 617
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 616 3492
imp 3493 89
imp 3494 104
imp 3487 3495
all 3496
all 3497
all 3498
spec 630 1082 933
spec 3499 690 3500
spec 3479 364 3501
spec 3447 112 3502
spec 3417 1 3503
mp 3388 3504 933
mp 3361 3505 933
subst 3376 112 1 3506 933
intro 3507
* 6 1176
s 3509
= 169 3510
imp 3511 89
all 3512
imp 3513 89
* 1 3510
+ 3515 17
= 1246 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3514 3521
imp 3522 89
= 1 512
refl 364
law 3525
subst 3524 364 5 3346 3526
subst 3523 5 364 3527 933
mp 3361 3508 3528
subst 3342 364 5 3346 3529
mp 2571 933 3530
intro 3531
mp 3223 3327 3532
intro 3533
dne 3534
intro 3535
intro 3536
gen 3537
gen 3538
mp 2964 3221 3539
intro 3540
intro 3541
mp 2986 933 933
intro 3543
intro 3544
mp 2988 933 3545
intro 3546
dne 3547
mp 2986 3542 3548
intro 3549
mp 2982 933 933
intro 3551
intro 3552
mp 2988 933 3553
intro 3554
dne 3555
mp 2982 3550 3556
intro 3557
mp 2989 3558 933
mp 3220 933 3559
intro 3560
gen 3561
mp 2991 3213 3562
intro 3563
dne 3564
mp 2967 933 3565
intro 3566
gen 3567
mp 2943 2960 3568
intro 3569
dne 3570
mp 2934 933 3571
intro 3572
gen 3573
mp 2840 2923 3574
intro 3575
dne 3576
intro 3577
= 25 168
imp 3579 89
all 3580
imp 3581 89
imp 186 108
imp 3582 3583
spec 124 193 3144
spec 3584 17 3585
spec 102 1 933
mp 102 3586 3587
mp 423 3588 933
mp 264 3578 3589
intro 3590
intro 3591
gen 3592
mp 2864 2922 3593
mp 2843 2851 3594
intro 3595
intro 3596
intro 3597
gen 3598
gen 3599
gen 3600
gen 3601
mp 664 2830 3602
intro 3603
+ 470 5
= 3605 364
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 616 3610
imp 3611 89
+ 470 17
= 3613 364
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 460 3618
imp 3619 89
= 665 2969
imp 3621 89
all 3622
imp 3623 89
* 2969 1
+ 3625 112
= 3626 512
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3624 3631
imp 3632 89
= 7 2969
imp 3634 89
all 3635
imp 3636 89
+ 3625 5
= 3638 512
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3637 3643
imp 3644 89
imp 3645 1047
imp 3633 3646
* 3004 1
+ 3648 17
= 3649 519
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3008 3654
imp 3655 89
= 7 3004
imp 3657 89
all 3658
imp 3659 89
+ 3648 5
= 3661 519
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
imp 3668 104
imp 3656 3669
all 3670
= 587 690
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 586 3676
imp 3677 89
= 289 690
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 287 3683
imp 3684 89
imp 3685 104
imp 3678 3686
all 3687
all 3688
spec 606 127 933
spec 3689 302 3690
spec 3671 5 3691
spec 3647 1 3692
+ 2974 5
= 512 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3637 3699
imp 3700 89
imp 3701 3645
* 514 1
+ 3703 5
= 3704 519
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 518 3709
imp 3710 89
imp 528 3711
all 3712
= 690 318
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 307 3718
imp 3719 89
= 309 690
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 307 3725
imp 3726 89
imp 3720 3727
all 3728
all 3729
spec 611 127 933
spec 3730 112 3731
spec 3713 17 3732
spec 3702 5 3733
mp 469 3734 933
mp 3620 3693 3735
spec 3702 1 3733
mp 624 3737 933
mp 3612 3736 3738
intro 3739
intro 3740
gen 3741
gen 3742
gen 3743
gen 3744
gen 3745
mp 631 3604 3746
intro 3747
mp 307 933 933
intro 3749
intro 3750
mp 324 933 3751
intro 3752
dne 3753
mp 307 933 3754
mp 322 933 933
intro 3756
intro 3757
mp 324 933 3758
intro 3759
dne 3760
spec 3615 1 933
* 428 5
+ 3763 17
= 3764 1
= 1 364
refl 127
law 3767
subst 3766 127 318 933 3768
= 3764 42
= 470 461
spec 66 303 933
spec 3771 1 3772
refl 309
law 3774
subst 3770 308 317 3773 3775
subst 3765 318 127 3769 3776
mp 310 3762 3777
intro 3778
mp 3617 933 3779
intro 3780
gen 3781
mp 321 3761 3782
intro 3783
dne 3784
mp 313 3755 3785
intro 3786
intro 3787
gen 3788
gen 3789
gen 3790
gen 3791
mp 612 3748 3792
intro 3793
imp 573 89
all 3795
+ 568 17
= 569 3797
+ 1 127
= 3799 2625
= 127 112
imp 3800 3801
+ 1 364
= 3803 13
= 364 5
imp 3804 3805
all 3806
spec 46 112 933
spec 3807 17 3808
spec 3802 568 3809
+ 1644 127
= 3811 1
= 512 1
* 563 1
+ 3814 112
+ 1644 112
= 3815 3816
imp 264 1047
imp 121 3818
spec 214 5 933
spec 3819 1 3820
= 665 563
imp 3822 89
all 3823
imp 3824 89
= 562 789
imp 3826 89
all 3827
imp 3828 89
+ 864 112
= 3830 512
+ 3814 127
= 3832 512
imp 3833 204
imp 3831 3834
imp 3829 3835
= 1496 938
imp 3837 89
all 3838
imp 3839 89
+ 1102 127
= 3841 519
* 789 1
+ 3843 364
= 3844 519
imp 3845 204
imp 3842 3846
imp 3840 3847
all 3848
= 2017 1136
imp 3850 89
all 3851
imp 3852 89
+ 1196 364
= 3854 690
* 938 1
+ 3856 17
= 3857 690
imp 3858 204
imp 3855 3859
imp 3853 3860
all 3861
all 3862
= 562 1321
imp 3864 89
all 3865
imp 3866 89
+ 1364 112
= 3868 1082
* 1136 1
+ 3870 17
= 3871 1082
imp 3872 204
imp 3869 3873
imp 3867 3874
all 3875
all 3876
all 3877
= 569 1176
= 572 1176
imp 3880 204
imp 3879 3881
imp 567 3882
all 3883
all 3884
all 3885
all 3886
spec 581 364 933
spec 3887 127 3888
spec 3878 17 3889
spec 3863 112 3890
spec 3849 1 3891
spec 3836 5 3892
mp 3825 3893 933
mp 573 3894 933
mp 570 3895 933
mp 108 3821 3896
= 1496 789
imp 3898 89
all 3899
imp 3900 89
= 3811 512
= 3815 512
imp 3903 264
imp 3902 3904
imp 3901 3905
= 2017 938
imp 3907 89
all 3908
imp 3909 89
+ 1102 364
= 3911 519
+ 3843 127
= 3913 519
imp 3914 204
imp 3912 3915
imp 3910 3916
all 3917
+ 938 1
= 3919 1136
imp 3920 89
all 3921
imp 3922 89
+ 1196 512
= 3924 690
imp 3925 3859
imp 3923 3926
all 3927
all 3928
spec 3878 112 3889
spec 3929 17 3930
spec 3918 5 3931
spec 3906 1 3932
mp 567 3933 933
mp 570 3934 933
mp 573 3935 933
mp 204 3897 3936
subst 3343 5 1 3937 3345
subst 1048 1 5 3938 1068
refl 3797
law 3940
subst 3817 5 1 3939 3941
= 1 3830
refl 572
law 3944
subst 3943 572 364 933 3945
subst 3813 572 3797 3942 3946
subst 3812 364 3797 3947 933
mp 3798 3810 3948
mp 1456 933 3949
intro 3950
gen 3951
mp 3796 933 3952
intro 3953
dne 3954
mp 37 933 3955
intro 3956
gen 3957
mp 590 933 3958
intro 3959
dne 3960
intro 3961
mp 598 933 933
intro 3963
intro 3964
mp 600 933 3965
intro 3966
dne 3967
mp 598 3962 3968
intro 3969
mp 287 933 933
intro 3971
intro 3972
mp 600 933 3973
intro 3974
dne 3975
mp 287 3970 3976
intro 3977
mp 601 3978 933
intro 3979
mp 591 933 933
intro 3981
intro 3982
mp 593 933 3983
intro 3984
dne 3985
mp 591 3980 3986
intro 3987
mp 586 933 933
intro 3989
intro 3990
mp 593 933 3991
intro 3992
dne 3993
mp 586 3988 3994
intro 3995
mp 594 3996 933
intro 3997
intro 3998
gen 3999
gen 4000
gen 4001
gen 4002
mp 607 3794 4003
intro 4004
s 3811
+ 4006 1
= 4007 3811
imp 4008 89
all 4009
imp 4010 89
spec 181 569 933
+ 3830 1
= 4013 3811
imp 4014 89
all 4015
imp 4016 89
= 4007 3830
imp 4018 89
all 4019
imp 4020 89
+ 2022 364
s 4022
+ 4023 1
* 789 17
+ 4025 127
= 4024 4026
imp 4027 89
all 4028
imp 4029 89
+ 4026 1
= 4031 5
imp 4032 89
all 4033
imp 4034 89
= 4024 5
imp 4036 89
all 4037
imp 4038 89
imp 4035 4039
imp 4030 4040
* 938 127
+ 4042 512
s 4043
+ 4044 1
= 4045 17
imp 4046 89
all 4047
imp 4048 89
= 4045 5
imp 4050 89
all 4051
imp 4052 89
imp 108 4053
imp 4049 4054
all 4055
s 569
spec 125 4057 933
spec 4056 572 4058
spec 4041 569 4059
+ 1644 563
+ 4061 1
= 4062 3830
imp 4063 89
all 4064
imp 4065 89
= 4007 4061
imp 4067 89
all 4068
imp 4069 89
+ 2022 789
= 4024 4071
imp 4072 89
all 4073
imp 4074 89
+ 4071 1
= 4076 5
imp 4077 89
all 4078
imp 4079 89
imp 4080 4039
imp 4075 4081
+ 568 561
spec 4056 4083 4058
spec 4082 572 4084
+ 1644 561
+ 4086 1
= 4087 4061
imp 4088 89
all 4089
imp 4090 89
= 4007 4086
imp 4092 89
all 4093
imp 4094 89
+ 2022 563
= 4024 4096
imp 4097 89
all 4098
imp 4099 89
+ 4096 1
= 4101 5
imp 4102 89
all 4103
imp 4104 89
imp 4105 4039
imp 4100 4106
+ 568 283
spec 4056 4108 4058
spec 4107 4083 4109
= 4057 4108
= 4006 1
imp 4112 4039
spec 110 4057 933
spec 4113 4108 4114
= 1 4086
addS 568 112
law 4117
refl 4108
law 4119
subst 4116 4108 4057 4118 4120
mp 4111 4115 4121
mp 4095 4110 4122
+ 1644 1
= 4124 1644
imp 4125 89
all 4126
imp 4127 89
+ 2022 1
= 4129 2022
imp 4130 89
all 4131
imp 4132 89
= 1496 5
imp 4134 89
all 4135
imp 4136 89
+ 2022 5
= 4101 4138
imp 4139 89
all 4140
imp 4141 89
imp 4137 4142
imp 4133 4143
+ 4042 1
= 4145 4042
imp 4146 89
all 4147
imp 4148 89
+ 4042 17
+ 4150 1
+ 4042 5
= 4151 4152
imp 4153 89
all 4154
imp 4155 89
imp 108 4156
imp 4149 4157
all 4158
* 1136 364
+ 4160 1
= 4161 112
imp 4162 89
all 4163
imp 4164 89
+ 4160 17
+ 4166 1
= 4167 135
imp 4168 89
all 4169
imp 4170 89
imp 108 4171
imp 4165 4172
all 4173
all 4174
spec 144 568 933
spec 4175 568 4176
spec 4159 283 4177
spec 4144 561 4178
spec 92 568 933
mp 4128 4179 4180
mp 567 4181 933
mp 4091 4123 4182
mp 4070 4085 4183
+ 864 1
= 4185 3830
imp 4186 89
all 4187
imp 4188 89
= 4062 864
imp 4190 89
all 4191
imp 4192 89
= 4076 4025
imp 4194 89
all 4195
imp 4196 89
+ 4025 1
= 4198 5
imp 4199 89
all 4200
imp 4201 89
imp 4202 4080
imp 4197 4203
+ 4042 938
+ 4205 1
= 4206 17
imp 4207 89
all 4208
imp 4209 89
= 4206 5
imp 4211 89
all 4212
imp 4213 89
imp 108 4214
imp 4210 4215
all 4216
spec 125 4083 933
spec 4217 571 4218
spec 4204 572 4219
* 563 168
+ 4221 1
= 4222 864
imp 4223 89
all 4224
imp 4225 89
= 4062 4221
imp 4227 89
all 4228
imp 4229 89
* 789 283
= 4076 4231
imp 4232 89
all 4233
imp 4234 89
+ 4231 1
= 4236 5
imp 4237 89
all 4238
imp 4239 89
imp 4240 4080
imp 4235 4241
* 561 6
spec 4217 4243 4218
spec 4242 571 4244
= 4083 4243
= 4061 1
imp 4247 4080
spec 110 4083 933
spec 4248 4243 4249
= 1 4221
mulS 561 5
law 4252
refl 4243
law 4254
subst 4251 4243 4083 4253 4255
mp 4246 4250 4256
mp 4230 4245 4257
= 4236 1102
imp 4259 89
all 4260
imp 4261 89
imp 1850 4262
imp 2021 4263
= 3919 938
imp 4265 89
all 4266
imp 4267 89
* 938 17
+ 4269 1
= 4270 1196
imp 4271 89
all 4272
imp 4273 89
imp 108 4274
imp 4268 4275
all 4276
+ 1136 1
= 4278 112
imp 4279 89
all 4280
imp 4281 89
* 1136 17
+ 4283 1
= 4284 148
imp 4285 89
all 4286
imp 4287 89
imp 108 4288
imp 4282 4289
all 4290
all 4291
spec 157 561 933
spec 4292 561 4293
spec 4277 6 4294
spec 4264 1 4295
mp 2016 4296 2055
mp 186 4297 933
mp 4226 4258 4298
mp 4193 4220 4299
= 572 572
spec 4187 17 933
mp 4301 4302 3945
intro 4303
mp 4189 4300 4304
mp 4066 4184 4305
mp 4021 4060 4306
= 572 569
= 3830 1
imp 4309 4035
spec 110 572 933
spec 4310 569 4311
= 1 3811
refl 569
law 4314
subst 4313 569 364 933 4315
subst 4309 364 569 4316 933
mp 4308 4312 4317
mp 4017 4307 4318
mp 4011 4012 4319
intro 4320
imp 204 89
spec 559 1 933
spec 558 5 4323
mp 4322 4324 933
mp 186 4321 4325
intro 4326
dne 4327
intro 4328
intro 4329
intro 4330
gen 4331
gen 4332
gen 4333
gen 4334
gen 4335
gen 4336
mp 582 4005 4337
intro 4338
imp 1048 89
spec 210 1 933
spec 209 5 4341
imp 272 264
spec 206 5 933
spec 4343 1 4344
mp 200 4345 933
mp 204 4342 4346
imp 1047 121
spec 110 5 933
spec 4348 1 4349
subst 1048 1 5 933 1068
mp 104 4350 4351
mp 108 933 4352
intro 4353
mp 4340 4347 4354
intro 4355
gen 4356
gen 4357
mp 560 4339 4358
intro 4359
+ 5 317
= 4361 127
spec 3139 317 933
* 5 428
+ 17 4364
= 4365 1
= 25 42
spec 15 5 933
spec 4367 317 4368
subst 4366 318 127 3769 4369
mp 4362 4363 4370
intro 4371
mp 3141 933 4372
intro 4373
gen 4374
mp 321 3761 4375
intro 4376
dne 4377
intro 4378
gen 4379
gen 4380
gen 4381
gen 4382
mp 557 4360 4383
intro 4384
= 7 127
imp 4386 89
all 4387
imp 4388 89
* 6 364
s 4390
* 4391 1
* 2969 17
s 4393
= 4392 4394
imp 4395 89
all 4396
imp 4397 89
imp 4389 4398
all 4399
imp 4400 89
all 4401
imp 204 368
imp 229 4403
all 4404
* 6 512
s 4406
* 4407 1
* 2685 17
s 4409
= 4408 4410
imp 4411 89
all 4412
imp 4413 89
imp 423 4414
all 4415
imp 4416 89
all 4417
imp 4418 89
imp 4405 4419
imp 359 4420
spec 442 17 933
spec 4421 5 4422
mp 493 4423 933
mp 500 4424 933
+ 2974 112
= 5 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 3624 4431
imp 4432 89
imp 699 2571
imp 683 4434
all 4435
all 4436
imp 4437 89
imp 4433 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
s 3763
* 427 364
+ 4445 17
* 4444 4446
+ 364 4447
= 4448 462
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 460 4453
imp 4454 89
* 3004 112
s 4456
* 3003 519
+ 4458 127
* 4457 4459
+ 519 4460
= 4461 521
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 518 4466
imp 4467 89
imp 528 4468
imp 511 4469
all 4470
all 4471
imp 4472 89
imp 4455 4473
imp 4474 89
s 308
* 302 127
+ 4477 5
* 4476 4478
+ 127 4479
spec 4441 4480 933
= 25 427
imp 4482 89
all 4483
imp 4484 89
imp 121 3318
spec 175 5 933
spec 4486 302 4487
= 128 427
imp 4489 89
all 4490
imp 4491 89
= 25 127
imp 4493 89
all 4494
imp 4495 89
= 113 364
imp 4497 89
all 4498
imp 4499 89
imp 2326 121
imp 4500 4501
= 128 17
imp 4503 89
all 4504
imp 4505 89
imp 108 635
imp 4506 4507
all 4508
spec 125 5 933
spec 4509 112 4510
spec 4502 302 4511
mp 4496 4512 933
* 51 127
+ 4514 1
= 4515 427
imp 4516 89
all 4517
imp 4518 89
= 128 4514
imp 4520 89
all 4521
imp 4522 89
* 51 364
= 2322 4524
imp 4525 89
all 4526
imp 4527 89
+ 4524 1
= 4529 5
imp 4530 89
all 4531
imp 4532 89
imp 4533 2326
imp 4528 4534
= 2334 17
imp 4536 89
all 4537
imp 4538 89
imp 108 2338
imp 4539 4540
all 4541
spec 125 112 933
spec 4542 2150 4543
spec 4535 302 4544
= 112 2150
imp 1457 2326
spec 110 112 933
spec 4547 2150 4548
= 1 4514
spec 56 112 933
refl 2150
law 4552
subst 4550 2150 112 4551 4553
mp 4546 4549 4554
mp 4523 4545 4555
= 128 127
imp 4557 89
all 4558
imp 4559 89
= 216 283
imp 4561 89
all 4562
imp 4563 89
= 216 561
imp 4565 89
all 4566
imp 4567 89
= 4529 568
imp 4569 89
all 4570
imp 4571 89
imp 2326 4572
imp 4568 4573
= 216 563
imp 4575 89
all 4576
imp 4577 89
+ 1730 1
= 4579 864
imp 4580 89
all 4581
imp 4582 89
imp 108 4583
imp 4578 4584
all 4585
= 4579 148
imp 4587 89
all 4588
imp 4589 89
imp 108 4590
imp 493 4591
all 4592
all 4593
spec 157 51 933
spec 4594 168 4595
spec 4586 112 4596
spec 4574 112 4597
spec 220 17 933
mp 4564 4598 4599
spec 92 112 933
mp 4560 4600 4601
mp 4519 4556 4602
mp 4492 4513 4603
mp 4485 4488 4604
mp 460 933 4605
* 1 4478
+ 4607 127
* 4608 303
+ 4609 5
= 4480 4610
spec 4450 4608 933
s 470
* 4613 4446
+ 364 4614
* 1 4446
+ 4616 364
* 4617 428
+ 4618 17
= 4615 4619
s 3625
* 2968 512
+ 4622 5
* 4621 4623
+ 512 4624
* 1 4623
+ 4626 512
* 4627 2969
+ 4628 5
= 4625 4629
all 4630
s 3648
* 3003 17
+ 4633 5
* 4632 4634
+ 17 4635
* 1 4634
+ 4637 17
* 4638 3004
+ 4639 5
= 4636 4640
all 4641
all 4642
spec 455 302 933
spec 4643 127 4644
spec 4631 5 4645
spec 4620 1 4646
mp 4611 4612 4647
intro 4648
mp 4452 4606 4649
intro 4650
mp 4455 933 4651
= 3703 4460
imp 4653 89
all 4654
imp 4655 89
= 690 3063
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 3061 4661
imp 4662 89
* 3057 1
= 4664 5
imp 4665 89
all 4666
imp 4667 89
+ 690 5
= 4669 3063
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 3061 4674
imp 4675 89
imp 4668 4676
imp 4663 4677
+ 4622 112
* 4394 4679
* 561 690
s 4681
= 169 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 17
= 1082 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
* 4682 1
= 4696 5
imp 4697 89
all 4698
imp 4699 89
+ 1082 5
= 4701 4688
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4686 4706
imp 4707 89
imp 4700 4708
imp 4695 4709
all 4710
= 169 2722
imp 4712 89
all 4713
imp 4714 89
+ 2727 17
= 1176 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4715 4721
imp 4722 89
* 2722 1
= 4724 5
imp 4725 89
all 4726
imp 4727 89
+ 1176 5
= 4729 4716
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4715 4734
imp 4735 89
imp 4728 4736
imp 4723 4737
all 4738
all 4739
= 1246 462
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 460 4745
imp 4746 89
+ 1246 5
= 4748 462
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 460 4753
imp 4754 89
imp 474 4755
imp 4747 4756
all 4757
all 4758
all 4759
spec 488 512 933
spec 4760 364 4761
spec 4740 5 4762
spec 4711 1 4763
spec 4678 4680 4764
mp 528 4765 933
= 3703 4457
imp 4767 89
all 4768
imp 4769 89
* 789 519
s 4771
* 4772 127
s 4773
= 4664 4774
imp 4775 89
all 4776
imp 4777 89
* 4774 5
= 4664 4779
imp 4780 89
all 4781
imp 4782 89
imp 4778 4783
= 4696 17
imp 4785 89
all 4786
imp 4787 89
= 4696 69
imp 4789 89
all 4790
imp 4791 89
imp 4788 4792
all 4793
spec 249 4391 933
spec 4794 4394 4795
spec 4784 4679 4796
= 7 512
imp 4798 89
all 4799
imp 4800 89
* 6 519
s 4802
* 4803 1
= 4804 4774
imp 4805 89
all 4806
imp 4807 89
imp 4801 4808
spec 4809 5 933
mp 511 4810 933
mp 4770 4797 4811
mp 4656 4766 4812
intro 4813
intro 4814
gen 4815
gen 4816
mp 4472 4652 4817
intro 4818
mp 4475 4481 4819
intro 4820
mp 4443 933 4821
intro 4822
gen 4823
mp 4402 4425 4824
intro 4825
dne 4826
intro 4827
intro 4828
intro 4829
gen 4830
gen 4831
gen 4832
gen 4833
mp 552 4385 4834
intro 4835
mp 460 933 933
intro 4837
intro 4838
mp 468 933 4839
intro 4840
dne 4841
mp 460 933 4842
mp 466 933 933
intro 4844
intro 4845
mp 468 933 4846
intro 4847
dne 4848
+ 512 17
= 4850 4426
imp 4851 89
all 4852
imp 4853 89
= 3625 17
imp 4855 89
all 4856
+ 519 112
+ 3009 127
= 4858 4859
imp 4860 89
all 4861
imp 4862 89
* 8 2969
+ 4864 112
= 4850 4865
spec 4861 8 933
* 18 3004
+ 4868 127
= 2625 4869
* 5 2969
+ 4871 112
= 1 519
refl 512
law 4874
subst 4873 512 4872 933 4875
* 17 3004
+ 4877 127
+ 4878 1
= 4879 4869
* 3004 5
= 1 4881
refl 3625
law 4883
subst 4882 3625 17 933 4884
subst 1461 17 3625 4885 1469
+ 4878 4881
= 4887 1
* 127 364
* 1 4889
* 5 4889
+ 1458 112
+ 4891 4892
+ 5 4893
+ 1223 4894
+ 4890 4895
+ 1 4896
= 1 4869
= 4869 1
+ 4891 1458
+ 5 4900
+ 1223 4901
+ 4890 4902
+ 1 4903
+ 4904 112
* 364 512
* 5 4906
* 17 4906
+ 4908 1459
+ 17 4909
+ 738 4910
+ 4907 4911
+ 5 4912
+ 4913 127
= 4914 1
+ 4903 112
+ 1 4916
+ 4912 127
+ 5 4918
= 4919 8
= 4918 1
+ 4902 112
+ 4890 4922
+ 4911 127
+ 4907 4924
+ 4907 1
= 4925 4926
= 4924 1
+ 4901 112
+ 1223 4929
+ 4910 127
+ 738 4931
+ 738 1
= 4932 4933
= 4931 1
+ 4900 112
+ 5 4936
+ 4909 127
+ 17 4938
= 4939 25
+ 4909 1
+ 1459 1
+ 4908 4942
= 4941 4943
* 512 519
* 112 4945
+ 4946 5
+ 4947 1
+ 4946 8
= 4948 4949
all 4950
spec 23 4891 933
spec 4951 1458 4952
spec 4944 112 4953
refl 4937
law 4955
subst 4940 4936 4893 4954 4956
+ 4910 1
+ 17 4941
= 4958 4959
+ 112 8
= 159 4961
all 4962
spec 23 5 933
spec 4963 4900 4964
spec 4960 112 4965
subst 4935 4937 4894 4957 4966
refl 4930
law 4968
subst 4934 4929 4894 4967 4969
+ 4911 1
+ 738 4958
= 4971 4972
* 17 519
+ 4974 5
+ 4975 1
+ 4974 8
= 4976 4977
all 4978
spec 23 1223 933
spec 4979 4901 4980
spec 4973 112 4981
subst 4928 4930 4895 4970 4982
refl 4923
law 4984
subst 4927 4922 4895 4983 4985
+ 4912 1
+ 4907 4971
= 4987 4988
* 17 4945
+ 4990 5
+ 4991 1
+ 4990 8
= 4992 4993
all 4994
spec 23 4890 933
spec 4995 4902 4996
spec 4989 112 4997
subst 4921 4923 4896 4986 4998
refl 4917
law 5000
subst 4920 4916 4896 4999 5001
+ 4913 1
+ 5 4987
= 5003 5004
spec 23 1 933
spec 22 4903 5006
spec 5005 112 5007
subst 4915 4917 4897 5002 5008
= 4869 3799
= 4868 1
+ 4889 364
+ 51 5012
* 13 5013
+ 5 17
+ 4906 512
+ 51 5016
* 5015 5017
= 5018 1
+ 4890 1223
+ 1 5020
+ 5021 4901
+ 4907 738
+ 5 5023
+ 5024 4910
= 5025 1
+ 5020 4901
+ 1 5027
+ 5023 4910
+ 5 5029
= 5030 8
+ 5023 1
+ 4907 4933
= 5032 5033
spec 4995 1223 4996
spec 5034 4901 5035
refl 5028
law 5037
subst 5031 5027 4903 5036 5038
+ 5024 1
+ 5 5032
= 5040 5041
spec 22 5020 5006
spec 5042 4901 5043
subst 5026 5028 4904 5039 5044
* 1 5013
* 5 5013
+ 5046 5047
* 5 5017
* 17 5017
+ 5049 5050
= 5051 1
+ 5021 5047
+ 5024 5050
= 5054 5040
= 5050 1
* 5 51
* 5 5012
+ 5057 5058
* 17 51
* 17 5016
+ 5060 5061
= 5062 1
+ 5 5058
+ 17 5061
= 5065 25
+ 4906 1
* 17 5067
+ 4908 70
= 5068 5069
* 112 8
+ 148 238
= 5071 5072
all 5073
spec 74 5 933
spec 5074 4889 5075
spec 5070 364 5076
refl 5064
law 5078
subst 5066 5058 4900 5077 5079
+ 1 5061
= 5062 5081
spec 53 5 933
refl 5059
law 5084
subst 5082 5057 5 5083 5085
subst 5063 5064 4901 5080 5086
* 17 216
+ 5060 70
= 5088 5089
spec 5074 51 5075
spec 5090 5012 5091
subst 5056 5059 4901 5087 5092
refl 5053
law 5094
subst 5055 5047 4901 5093 5095
+ 1 5050
= 5051 5097
= 5049 1
* 1 5012
+ 52 5100
* 5 5016
+ 5057 5102
= 5103 1
+ 1 5100
+ 5 5102
= 5106 8
* 5 5067
+ 4907 59
= 5108 5109
spec 74 1 933
spec 73 4889 5111
spec 5110 364 5112
refl 5105
law 5114
subst 5107 5100 5020 5113 5115
+ 1 5102
= 5103 5117
spec 53 1 933
refl 5101
law 5120
subst 5118 52 1 5119 5121
subst 5104 5105 5021 5116 5122
* 5 216
+ 5057 59
= 5124 5125
spec 73 51 5111
spec 5126 5012 5127
subst 5099 5101 5021 5123 5128
refl 5048
law 5130
subst 5098 5046 5021 5129 5131
subst 5052 5053 5022 5096 5132
* 5015 1
+ 59 70
= 5134 5135
spec 80 1 933
spec 79 5 5137
spec 5136 5013 5138
subst 5019 5048 5022 5133 5139
subst 5019 5022 4904 5045 5140
* 13 2969
* 5015 3004
= 5143 5134
= 3004 1
+ 5012 51
+ 5016 51
= 5147 1
+ 51 364
+ 4889 5149
+ 4906 216
+ 51 5067
= 5151 5152
+ 4945 8
+ 4945 1
+ 5 5155
= 5154 5156
all 5157
spec 34 4889 933
spec 5158 51 5159
spec 5153 364 5160
+ 364 51
+ 4889 5162
+ 512 51
+ 4906 5164
= 5165 5067
+ 1 512
= 2334 5167
spec 15 364 933
spec 5168 51 5169
refl 5163
law 5171
subst 5166 5162 5149 5170 5172
+ 5016 1
+ 4906 2334
= 5174 5175
+ 4945 5
+ 5177 1
= 5178 5154
all 5179
spec 23 4889 933
spec 5180 364 5181
spec 5176 51 5182
subst 5148 5163 5150 5173 5183
subst 5148 5150 5013 5161 5184
s 5012
= 1 5147
+ 5012 0
s 5188
+ 5016 0
s 5190
= 5191 193
add0 5012
law 5193
refl 5189
law 5195
subst 5192 5188 5012 5194 5196
addS 5012 0
law 5198
subst 5148 5189 5186 5197 5199
refl 5146
law 5201
subst 5187 5146 5186 5200 5202
= 3004 193
= 3003 1
+ 51 127
* 5206 364
* 5149 512
= 5208 1
+ 364 4889
spec 5168 4889 5169
+ 4524 4889
* 51 512
+ 5213 4906
+ 1 4906
= 5214 5215
spec 56 364 933
refl 5212
law 5218
subst 5216 4524 364 5217 5219
* 5149 1
* 364 1
+ 55 5222
= 5221 5223
+ 51 5
* 5225 1
+ 55 59
= 5226 5227
all 5228
spec 80 51 933
spec 5229 127 5230
spec 5224 364 5231
subst 5209 5212 5210 5220 5232
subst 5209 5210 5012 5211 5233
= 3003 1277
= 563 1
+ 127 51
= 2322 3803
spec 15 127 933
spec 5238 51 5239
= 1 5162
= 5162 1
+ 127 0
s 5243
+ 364 0
s 5245
= 5246 193
add0 127
law 5248
refl 5244
law 5250
subst 5247 5243 127 5249 5251
addS 127 0
law 5253
subst 5242 5244 561 5252 5254
refl 5237
law 5256
subst 5241 5237 561 5255 5257
subst 5236 5237 5206 5240 5258
refl 2968
law 5260
subst 5235 561 5206 5259 5261
subst 5205 5207 5012 5234 5262
refl 2969
law 5264
subst 5204 2968 5012 5263 5265
subst 5145 5186 5146 5203 5266
subst 5145 5146 5013 5185 5267
refl 5142
law 5269
subst 5144 2969 5013 5268 5270
= 4868 3009
spec 4367 1 4368
refl 4864
law 5274
subst 5272 8 13 5273 5275
subst 5011 5142 5014 5271 5276
subst 5011 5014 4904 5141 5277
refl 4865
law 5279
subst 5010 4864 4904 5278 5280
subst 4899 4905 4897 5009 5281
subst 4898 4865 4897 5282 5280
+ 4894 5021
+ 1459 127
+ 4908 5285
+ 17 5286
+ 5287 5024
= 5288 1
+ 1223 4893
+ 4890 5290
+ 1 5291
+ 5 5292
+ 738 5286
+ 4907 5294
+ 5 5295
+ 17 5296
= 5297 1
+ 5 5291
+ 1 5299
+ 17 5295
+ 5 5301
= 5302 8
= 5301 1
+ 5 5290
+ 4890 5305
+ 17 5294
+ 4907 5307
= 5308 4926
+ 17 4933
+ 738 25
= 5310 5311
+ 5 113
= 4961 5313
all 5314
spec 34 5 933
spec 5315 1223 5316
spec 5312 4893 5317
refl 5306
law 5319
subst 5309 5305 4895 5318 5320
+ 17 4926
+ 4907 25
= 5322 5323
spec 5315 4890 5316
spec 5324 5290 5325
subst 5304 5306 4896 5321 5326
refl 5300
law 5328
subst 5303 5299 4896 5327 5329
spec 5315 1 5316
spec 32 5291 5331
subst 5298 5300 4897 5330 5332
+ 4893 5021
+ 5 5334
+ 5286 5024
+ 17 5336
= 5337 25
= 5336 1
+ 1223 4892
+ 4890 5340
+ 1 5341
+ 4891 5342
+ 738 5285
+ 4907 5344
+ 5 5345
+ 4908 5346
= 5347 1
+ 4891 5341
+ 1 5349
+ 4908 5345
+ 5 5351
= 5352 8
= 5351 1
+ 4891 5340
+ 4890 5355
+ 4908 5344
+ 4907 5357
= 5358 4926
+ 4908 4933
+ 4908 1
+ 738 5361
= 5360 5362
+ 4946 1
+ 5 5364
= 4949 5365
all 5366
spec 34 4891 933
spec 5367 1223 5368
spec 5363 4892 5369
refl 5356
law 5371
subst 5359 5355 5290 5370 5372
+ 4908 4926
+ 4907 5361
= 5374 5375
spec 5367 4890 5368
spec 5376 5340 5377
subst 5354 5356 5291 5373 5378
refl 5350
law 5380
subst 5353 5349 5291 5379 5381
+ 4908 8
+ 5 5361
= 5383 5384
spec 5367 1 5368
spec 5385 5341 5386
subst 5348 5350 5292 5382 5387
+ 4892 5021
+ 4891 5389
+ 5285 5024
+ 4908 5391
= 5392 5361
= 5391 1
+ 1223 112
+ 4890 5395
+ 1 5396
+ 1458 5397
+ 738 127
+ 4907 5399
+ 5 5400
+ 1459 5401
= 5402 1
+ 1458 5396
+ 1 5404
+ 1459 5400
+ 5 5406
= 5407 8
= 5406 1
+ 1458 5395
+ 4890 5410
+ 1459 5399
+ 4907 5412
= 5413 4926
+ 1459 4933
+ 738 4942
= 5415 5416
* 112 519
+ 5418 8
+ 5418 1
+ 5 5420
= 5419 5421
all 5422
spec 34 1458 933
spec 5423 1223 5424
spec 5417 112 5425
refl 5411
law 5427
subst 5414 5410 5340 5426 5428
+ 1459 4926
+ 4907 4942
= 5430 5431
spec 5423 4890 5424
spec 5432 5395 5433
subst 5409 5411 5341 5429 5434
refl 5405
law 5436
subst 5408 5404 5341 5435 5437
+ 1459 8
+ 5 4942
= 5439 5440
spec 5423 1 5424
spec 5441 5396 5442
subst 5403 5405 5342 5438 5443
+ 112 5021
+ 1458 5445
+ 127 5024
+ 1459 5447
= 5448 4942
= 5447 1
+ 112 5020
+ 1 5451
+ 127 5023
+ 5 5453
= 5454 8
= 5453 1
+ 112 1223
+ 4890 5457
+ 127 738
+ 4907 5459
= 5460 4926
= 128 3799
spec 15 112 933
spec 5462 1223 5463
refl 5458
law 5465
subst 5461 5457 5395 5464 5466
+ 127 4926
+ 4907 128
= 5468 5469
+ 364 8
+ 5 2322
= 5471 5472
all 5473
spec 34 112 933
spec 5474 4890 5475
spec 5470 1223 5476
subst 5456 5458 5396 5467 5477
refl 5452
law 5479
subst 5455 5451 5396 5478 5480
+ 127 8
+ 5 128
= 5482 5483
spec 5474 1 5475
spec 5484 5020 5485
subst 5450 5452 5397 5481 5486
refl 5446
law 5488
subst 5449 5445 5397 5487 5489
+ 5285 1
+ 1459 128
= 5491 5492
+ 5418 5
+ 5494 1
= 5495 5419
all 5496
spec 23 1458 933
spec 5497 112 5498
spec 5493 5021 5499
subst 5394 5446 5398 5490 5500
subst 5394 5398 5342 5444 5501
refl 5390
law 5503
subst 5393 5389 5342 5502 5504
+ 5286 1
+ 4908 5491
= 5506 5507
spec 4951 4892 4952
spec 5508 5021 5509
subst 5339 5390 5343 5505 5510
subst 5339 5343 5292 5388 5511
refl 5335
law 5513
subst 5338 5334 5292 5512 5514
+ 5287 1
+ 17 5506
= 5516 5517
spec 4963 4893 4964
spec 5518 5021 5519
subst 5289 5335 5293 5515 5520
subst 5289 5293 4897 5333 5521
+ 4894 3625
+ 5287 4881
= 5524 5516
= 4881 1
* 5013 1
* 5017 5
= 5528 1
* 5012 1
+ 55 5530
* 5016 5
+ 719 5532
= 5533 1
+ 1 5530
+ 5 5532
= 5536 8
= 5532 1
* 4889 1
+ 5539 5222
* 4906 5
* 512 5
+ 5541 5542
= 5543 1
+ 4890 5222
+ 4907 5542
= 5546 4926
* 512 1
= 5548 1277
spec 66 364 933
spec 5549 1 5550
refl 5545
law 5552
subst 5547 5222 1223 5551 5553
+ 1 5542
= 5543 5555
= 5541 1
* 127 1223
* 364 738
= 5559 1
* 1129 364
* 1458 1
* 5 5222
= 5562 5563
spec 86 1 933
spec 85 127 5565
spec 5564 364 5566
* 127 1
* 5568 364
* 364 5
* 5570 512
= 5571 1277
= 5222 1223
spec 66 127 933
spec 5573 1 5574
refl 5569
law 5576
subst 5572 5568 1129 5575 5577
= 1 5571
* 5570 1
* 364 59
= 5580 5581
* 5542 1
* 512 59
= 5583 5584
all 5585
spec 86 127 933
spec 5586 1 5587
spec 5582 364 5588
subst 5579 5569 5558 5589 5577
subst 5560 5569 5561 5578 5590
subst 5560 5561 4890 5567 5591
* 127 5222
* 364 5542
= 5594 5222
refl 5593
law 5596
subst 5595 5222 1223 5551 5597
* 4906 1
* 364 5548
= 5599 5600
spec 5586 364 5587
spec 5601 1 5602
subst 5557 5593 5558 5598 5603
subst 5557 5558 4890 5592 5604
refl 5540
law 5606
subst 5556 5539 4890 5605 5607
subst 5544 5545 5020 5554 5608
* 5016 1
+ 5599 5548
= 5610 5611
* 5177 1
* 4945 1
+ 5614 59
= 5613 5615
all 5616
spec 80 4889 933
spec 5617 364 5618
spec 5612 1 5619
subst 5538 5540 5020 5609 5620
refl 5535
law 5622
subst 5537 5530 5020 5621 5623
+ 1 5532
= 5533 5625
spec 56 1 933
refl 5531
law 5628
subst 5626 55 1 5627 5629
subst 5534 5535 5021 5624 5630
* 5017 1
+ 55 5610
= 5632 5633
spec 5229 5012 5230
spec 5634 1 5635
subst 5529 5531 5021 5631 5636
= 4881 64
subst 5638 2969 5013 5268 4884
subst 5526 5527 5021 5637 5639
refl 5523
law 5641
subst 5525 3625 5021 5640 5642
+ 1 4881
= 4887 5644
= 4878 1
= 4878 3799
= 4877 1
= 4877 70
refl 4871
law 5650
subst 5649 2969 5013 5268 5651
subst 5648 5047 4901 5093 5652
refl 4872
law 5654
subst 5647 4871 4901 5653 5655
subst 5646 4929 4894 4967 5656
+ 4872 3625
refl 5658
law 5659
subst 5645 4872 4894 5657 5660
subst 4888 5523 5284 5643 5661
subst 4888 5284 4897 5522 5662
subst 4888 4897 4865 5283 5663
subst 4880 3625 17 4886 5664
subst 4870 4872 512 4876 5665
mp 4866 4867 5666
intro 5667
mp 4863 933 5668
intro 5669
gen 5670
mp 4857 933 5671
intro 5672
dne 5673
mp 4854 933 5674
intro 5675
gen 5676
mp 465 4849 5677
intro 5678
dne 5679
mp 479 4843 5680
intro 5681
intro 5682
intro 5683
gen 5684
gen 5685
gen 5686
gen 5687
gen 5688
mp 489 4836 5689
intro 5690
* 127 112
+ 5692 17
* 666 5693
+ 112 5694
= 5695 1
* 5 112
* 1 5697
* 17 112
* 1 5699
* 112 112
* 17 5701
* 1 5702
+ 17 5699
+ 5 5704
+ 5703 5705
+ 5700 5706
+ 5698 5707
+ 64 5708
* 5 5693
+ 5710 112
* 5711 561
+ 5712 17
= 1 5713
= 5713 1
+ 5703 5704
+ 5700 5716
+ 5698 5717
+ 64 5718
+ 5719 5
* 5 17
* 17 127
* 5 5722
* 112 127
* 5 5724
* 127 127
* 112 5726
* 5 5727
+ 112 5724
+ 5728 5729
+ 5725 5730
+ 5723 5731
+ 5721 5732
+ 5733 17
= 5734 1
+ 5718 5
+ 64 5736
+ 5732 17
+ 5721 5738
+ 5721 1
= 5739 5740
= 5738 1
+ 5717 5
+ 5698 5743
+ 5731 17
+ 5723 5745
+ 5723 1
= 5746 5747
= 5745 1
+ 5716 5
+ 5700 5750
+ 5730 17
+ 5725 5752
+ 5725 1
= 5753 5754
= 5752 1
+ 5704 5
+ 5703 5757
+ 5729 17
+ 5728 5759
+ 5728 1
= 5760 5761
= 5759 1
+ 5 5699
+ 17 5764
+ 112 25
+ 17 113
= 5766 5767
all 5484
spec 34 17 933
spec 5769 5 5770
spec 5768 5699 5771
+ 5699 5
+ 17 5773
+ 5724 17
+ 112 5775
= 5776 113
+ 5724 1
+ 1 5724
= 5778 5779
spec 15 5699 933
spec 5780 5 5781
refl 5774
law 5783
subst 5777 5773 5764 5782 5784
+ 5729 1
+ 112 5778
= 5786 5787
+ 2421 1
= 5789 5482
all 5790
spec 23 17 933
spec 5791 5699 5792
spec 5788 5 5793
subst 5763 5774 5765 5785 5794
subst 5763 5765 5705 5772 5795
refl 5758
law 5797
subst 5762 5757 5705 5796 5798
+ 5730 1
+ 5728 5786
= 5800 5801
* 364 364
* 127 5803
* 17 5804
+ 5805 5
+ 5806 1
+ 5805 8
= 5807 5808
all 5809
spec 23 5703 933
spec 5810 5704 5811
spec 5802 5 5812
subst 5756 5758 5706 5799 5813
refl 5751
law 5815
subst 5755 5750 5706 5814 5816
+ 5731 1
+ 5725 5800
= 5818 5819
* 17 4889
+ 5821 5
+ 5822 1
+ 5821 8
= 5823 5824
all 5825
spec 23 5700 933
spec 5826 5716 5827
spec 5820 5 5828
subst 5749 5751 5707 5817 5829
refl 5744
law 5831
subst 5748 5743 5707 5830 5832
+ 5732 1
+ 5723 5818
= 5834 5835
* 112 364
* 17 5837
+ 5838 5
+ 5839 1
+ 5838 8
= 5840 5841
all 5842
spec 23 5698 933
spec 5843 5717 5844
spec 5836 5 5845
subst 5742 5744 5708 5833 5846
refl 5737
law 5848
subst 5741 5736 5708 5847 5849
+ 5733 1
+ 5721 5834
= 5851 5852
+ 5773 1
+ 5699 8
= 5854 5855
all 5856
spec 23 64 933
spec 5857 5718 5858
spec 5853 5 5859
subst 5735 5737 5709 5850 5860
= 5713 42
= 5712 1
+ 5700 17
+ 64 5864
+ 51 112
* 5865 5866
+ 5725 112
+ 5721 5868
* 5869 5206
= 5870 1
+ 64 5698
+ 5872 5717
+ 5721 5723
+ 5874 1
+ 5721 5747
= 5875 5876
spec 5857 5698 5858
spec 5877 5717 5878
* 64 5866
* 5864 5866
+ 5880 5881
* 5721 5206
* 5868 5206
+ 5883 5884
= 5885 1
+ 5872 5881
+ 5874 5884
= 5888 5875
= 5884 1
+ 5700 5703
+ 5891 5704
+ 5725 5728
+ 5893 1
+ 5725 5761
= 5894 5895
spec 5826 5703 5827
spec 5896 5704 5897
* 5700 5866
* 17 5866
+ 5899 5900
* 5725 5206
* 112 5206
+ 5902 5903
= 5904 1
+ 5891 5900
+ 5893 5903
= 5907 5894
= 5903 1
+ 5060 5699
* 112 51
+ 5911 5724
= 5912 5779
spec 53 17 933
refl 5910
law 5915
subst 5913 5060 17 5914 5916
* 112 216
+ 5911 238
= 5918 5919
* 127 8
* 127 5
+ 5922 5568
= 5921 5923
all 5924
spec 74 17 933
spec 5925 51 5926
spec 5920 112 5927
subst 5909 5910 5704 5917 5928
refl 5906
law 5930
subst 5908 5900 5704 5929 5931
+ 1 5903
= 5904 5933
= 5902 1
* 5700 51
* 5700 112
+ 5936 5937
* 5725 51
* 5725 127
+ 5939 5940
= 5941 1
+ 5700 5937
+ 5725 5940
= 5944 5754
= 5940 1
* 5699 112
* 1 5947
* 5724 127
* 5 5949
= 5950 59
* 5724 1
* 112 5568
= 5952 5953
* 5922 1
* 127 59
= 5955 5956
all 5957
spec 86 17 933
spec 5958 112 5959
spec 5954 112 5960
refl 5948
law 5962
subst 5951 5947 5702 5961 5963
* 5725 1
* 5 5952
= 5965 5966
spec 85 5699 5565
spec 5967 112 5968
subst 5946 5948 5703 5964 5969
refl 5943
law 5971
subst 5945 5937 5703 5970 5972
+ 1 5940
= 5941 5974
spec 53 5700 933
refl 5938
law 5977
subst 5975 5936 5700 5976 5978
subst 5942 5943 5891 5973 5979
* 5725 216
+ 5939 5965
= 5981 5982
* 5821 8
* 5821 5
* 5821 1
+ 5985 5986
= 5984 5987
all 5988
spec 74 5700 933
spec 5989 51 5990
spec 5983 112 5991
subst 5935 5938 5891 5980 5992
refl 5901
law 5994
subst 5934 5899 5891 5993 5995
subst 5905 5906 5892 5932 5996
* 5868 1
+ 5965 238
= 5998 5999
* 5822 1
+ 5986 59
= 6001 6002
all 6003
spec 80 5700 933
spec 6004 17 6005
spec 6000 5866 6006
subst 5890 5901 5892 5997 6007
subst 5890 5892 5717 5898 6008
refl 5887
law 6010
subst 5889 5881 5717 6009 6011
+ 1 5884
= 5885 6013
= 5883 1
* 64 51
* 64 112
+ 6016 6017
* 5721 51
* 5721 127
+ 6019 6020
= 6021 1
+ 64 6017
+ 5721 6020
= 6024 5740
* 5721 1
* 5 70
= 6026 6027
spec 85 5 5565
spec 6028 112 6029
refl 6023
law 6031
subst 6025 6017 5698 6030 6032
+ 1 6020
= 6021 6034
spec 53 64 933
refl 6018
law 6037
subst 6035 6016 64 6036 6038
subst 6022 6023 5872 6033 6039
* 5721 216
+ 6019 6026
= 6041 6042
* 5699 8
* 5699 5
* 5699 1
+ 6045 6046
= 6044 6047
all 6048
spec 74 64 933
spec 6049 51 6050
spec 6043 112 6051
subst 6015 6018 5872 6040 6052
refl 5882
law 6054
subst 6014 5880 5872 6053 6055
subst 5886 5887 5873 6012 6056
* 5869 1
+ 6026 5998
= 6058 6059
* 5773 1
+ 6046 59
= 6061 6062
all 6063
spec 80 64 933
spec 6064 5864 6065
spec 6060 5866 6066
subst 5871 5882 5873 6057 6067
subst 5871 5873 5719 5879 6068
* 5865 283
* 5869 561
= 6071 6058
= 561 1
+ 112 51
spec 5462 51 5463
= 1 5237
= 5237 1
+ 112 0
s 6078
= 5244 193
add0 112
law 6081
refl 6079
law 6083
subst 6080 6078 112 6082 6084
addS 112 0
law 6086
subst 6077 6079 283 6085 6087
refl 6074
law 6089
subst 6076 6074 283 6088 6090
subst 6073 6074 5866 6075 6091
refl 6070
law 6093
subst 6072 283 5866 6092 6094
* 1 561
= 5712 6096
= 5711 1
+ 64 5700
+ 6099 17
+ 5721 5725
+ 6101 1
+ 5721 5754
= 6102 6103
spec 5857 5700 5858
spec 6104 17 6105
= 5711 2625
= 5710 1
* 1 5764
* 5 25
+ 5721 59
= 6110 6111
spec 73 5 5111
spec 6112 5699 6113
= 5710 59
= 5693 1
= 5693 42
= 5568 1129
spec 66 112 933
spec 6118 17 6119
refl 445
law 6121
subst 6117 348 5699 6120 6122
subst 6116 5773 5764 5782 6123
refl 448
law 6125
subst 6115 445 5764 6124 6126
subst 6108 6109 6099 6114 6127
refl 449
law 6129
subst 6107 448 6099 6128 6130
subst 6098 6100 5865 6106 6131
refl 450
law 6133
subst 6097 449 5865 6132 6134
subst 5863 6070 5867 6095 6135
subst 5863 5867 5719 6069 6136
refl 451
law 6138
subst 5862 450 5719 6137 6139
subst 5715 5720 5709 5861 6140
subst 5714 451 5709 6141 6139
+ 5703 5764
+ 5700 6143
+ 5698 6144
+ 64 6145
+ 17 6146
+ 17 5724
+ 5728 6148
+ 5725 6149
+ 5723 6150
+ 5721 6151
+ 112 6152
= 6153 1
+ 17 6145
+ 64 6155
+ 112 6151
+ 5721 6157
= 6158 5740
= 6157 1
+ 17 6144
+ 5698 6161
+ 112 6150
+ 5723 6163
= 6164 5747
= 6163 1
+ 17 6143
+ 5700 6167
+ 112 6149
+ 5725 6169
= 6170 5754
= 6169 1
+ 5703 5765
+ 112 6148
+ 5728 6174
= 6175 5761
refl 6173
law 6177
subst 6176 5765 5705 5772 6178
+ 112 5761
+ 5728 113
= 6180 6181
spec 5769 5703 5770
spec 6182 5764 6183
subst 6172 6173 5706 6179 6184
refl 6168
law 6186
subst 6171 6167 5706 6185 6187
+ 112 5754
+ 5725 113
= 6189 6190
spec 5769 5700 5770
spec 6191 6143 6192
subst 6166 6168 5707 6188 6193
refl 6162
law 6195
subst 6165 6161 5707 6194 6196
+ 112 5747
+ 5723 113
= 6198 6199
spec 5769 5698 5770
spec 6200 6144 6201
subst 6160 6162 5708 6197 6202
refl 6156
law 6204
subst 6159 6155 5708 6203 6205
+ 112 5740
+ 5721 113
= 6207 6208
spec 5769 64 5770
spec 6209 6145 6210
subst 6154 6156 5709 6206 6211
= 5695 113
= 5694 1
+ 1 891
+ 51 6215
* 6216 5764
* 5 127
+ 5 6218
+ 51 6219
* 6220 6148
= 6221 1
+ 5698 5891
+ 64 6223
+ 5764 6224
+ 5723 5893
+ 5721 6226
+ 6148 6227
= 6228 1
+ 5703 5699
+ 5700 6230
+ 5698 6231
+ 64 6232
+ 5 6233
+ 5728 5724
+ 5725 6235
+ 5723 6236
+ 5721 6237
+ 17 6238
= 6239 1
+ 5 6232
+ 64 6241
+ 17 6237
+ 5721 6243
= 6244 5740
= 6243 1
+ 5 6231
+ 5698 6247
+ 17 6236
+ 5723 6249
= 6250 5747
= 6249 1
+ 5 6230
+ 5700 6253
+ 17 6235
+ 5725 6255
= 6256 5754
+ 17 5761
+ 5728 25
= 6258 6259
spec 5315 5703 5316
spec 6260 5699 6261
refl 6254
law 6263
subst 6257 6253 6143 6262 6264
+ 17 5754
+ 5725 25
= 6266 6267
spec 5315 5700 5316
spec 6268 6230 6269
subst 6252 6254 6144 6265 6270
refl 6248
law 6272
subst 6251 6247 6144 6271 6273
+ 17 5747
+ 5723 25
= 6275 6276
spec 5315 5698 5316
spec 6277 6231 6278
subst 6246 6248 6145 6274 6279
refl 6242
law 6281
subst 6245 6241 6145 6280 6282
+ 17 5740
+ 5721 25
= 6284 6285
spec 5315 64 5316
spec 6286 6232 6287
subst 6240 6242 6146 6283 6288
+ 5699 6224
+ 5 6290
+ 5724 6227
+ 17 6292
= 6293 25
= 6292 1
+ 5699 6223
+ 64 6296
+ 5724 6226
+ 5721 6298
= 6299 5740
= 6298 1
+ 5699 5891
+ 5698 6302
+ 5724 5893
+ 5723 6304
= 6305 5747
= 6304 1
+ 5699 5703
+ 5700 6308
+ 5724 5728
+ 5725 6310
= 6311 5754
spec 5780 5703 5781
refl 6309
law 6314
subst 6312 6308 6230 6313 6315
+ 5724 5754
+ 5725 5778
= 6317 6318
+ 4889 8
+ 4889 1
+ 5 6321
= 6320 6322
all 6323
spec 34 5699 933
spec 6324 5700 6325
spec 6319 5703 6326
subst 6307 6309 6231 6316 6327
refl 6303
law 6329
subst 6306 6302 6231 6328 6330
+ 5724 5747
+ 5723 5778
= 6332 6333
spec 6324 5698 6325
spec 6334 5891 6335
subst 6301 6303 6232 6331 6336
refl 6297
law 6338
subst 6300 6296 6232 6337 6339
+ 5724 5740
+ 5721 5778
= 6341 6342
spec 6324 64 6325
spec 6343 6223 6344
subst 6295 6297 6233 6340 6345
refl 6291
law 6347
subst 6294 6290 6233 6346 6348
+ 6148 1
+ 17 5778
= 6350 6351
spec 4963 5699 4964
spec 6352 6224 6353
subst 6229 6291 6234 6349 6354
subst 6229 6234 6146 6289 6355
* 51 5764
* 6215 5764
+ 6357 6358
* 51 6148
* 6219 6148
+ 6360 6361
= 6362 1
+ 5764 6358
+ 6148 6361
= 6365 6350
= 6361 1
+ 5698 5703
+ 6099 6368
+ 5723 5728
+ 6101 6370
= 6371 1
+ 5700 6368
+ 64 6373
+ 5725 6370
+ 5721 6375
= 6376 5740
+ 5725 5747
+ 5723 5754
= 6378 6379
+ 5821 1
+ 5 6381
= 5824 6382
all 6383
spec 34 5700 933
spec 6384 5698 6385
spec 6380 5703 6386
refl 6374
law 6388
subst 6377 6373 6223 6387 6389
spec 6104 6368 6105
subst 6372 6374 6224 6390 6391
* 891 5764
+ 6109 6393
* 5 6148
* 6218 6148
+ 6395 6396
= 6397 1
+ 6099 6393
+ 6101 6396
= 6400 6102
= 6396 1
* 891 5
* 891 5699
+ 6403 6404
* 6218 17
* 6218 5724
+ 6406 6407
= 6408 1
+ 5698 6404
+ 5723 6407
= 6411 5747
= 6407 1
* 112 5699
* 1 6414
* 127 5724
* 5 6416
= 6417 59
= 6416 1
* 348 112
* 5692 127
= 6421 1129
refl 6420
law 6423
subst 6422 348 5699 6120 6424
= 1 6421
* 5692 1
* 127 238
= 6427 6428
all 5582
spec 86 112 933
spec 6430 17 6431
spec 6429 112 6432
subst 6426 6420 6414 6433 6424
subst 6419 6420 5947 6425 6434
subst 6419 5947 5702 5961 6435
refl 6415
law 6437
subst 6418 6414 5702 6436 6438
* 6218 1
* 5 5568
= 6440 6441
spec 85 112 5565
spec 6442 5699 6443
subst 6413 6415 5703 6439 6444
refl 6410
law 6446
subst 6412 6404 5703 6445 6447
+ 1 6407
= 6408 6449
= 6406 1
* 1 148
* 5 146
= 6453 59
spec 6118 5 6119
refl 6452
law 6456
subst 6454 148 5697 6455 6457
spec 6442 5 6443
subst 6451 6452 5698 6458 6459
refl 6405
law 6461
subst 6450 6403 5698 6460 6462
subst 6409 6410 6368 6448 6463
* 6218 25
+ 6406 6440
= 6465 6466
* 17 364
* 6468 8
* 6468 5
* 6468 1
+ 6470 6471
= 6469 6472
all 6473
spec 74 891 933
spec 6474 5 6475
spec 6467 5699 6476
subst 6402 6405 6368 6464 6477
refl 6399
law 6479
subst 6401 6393 6368 6478 6480
+ 1 6396
= 6397 6482
refl 6394
law 6484
subst 6483 6109 6099 6114 6485
subst 6398 6399 6369 6481 6486
* 6219 1
+ 59 6440
= 6488 6489
spec 79 891 5137
spec 6490 5764 6491
subst 6367 6394 6369 6487 6492
subst 6367 6369 6224 6392 6493
refl 6364
law 6495
subst 6366 6358 6224 6494 6496
+ 1 6361
= 6362 6498
= 6360 1
* 51 5699
+ 719 6501
* 51 5724
+ 1730 6503
= 6504 1
+ 5 6501
+ 17 6503
= 6507 25
spec 56 5699 933
refl 6506
law 6510
subst 6508 6501 5699 6509 6511
+ 1 6503
= 6504 6513
spec 56 5 933
refl 6502
law 6516
subst 6514 719 5 6515 6517
subst 6505 6506 5764 6512 6518
* 51 25
+ 1730 55
= 6520 6521
* 51 8
+ 719 55
= 6523 6524
all 6525
spec 74 51 933
spec 6526 5 6527
spec 6522 5699 6528
subst 6500 6502 5764 6519 6529
refl 6359
law 6531
subst 6499 6357 5764 6530 6532
subst 6363 6364 6225 6497 6533
* 6220 1
+ 55 6488
= 6535 6536
spec 5229 6215 5230
spec 6537 5764 6538
subst 6222 6359 6225 6534 6539
subst 6222 6225 6146 6356 6540
* 6216 445
* 6220 5693
= 6543 6535
refl 6542
law 6545
subst 6544 445 5764 6124 6546
* 1 5693
= 5694 6548
= 666 1
+ 6215 51
+ 6219 51
= 6552 1
+ 51 891
+ 1 6554
+ 5 216
+ 51 8
= 6556 6557
spec 34 1 933
spec 33 51 6559
spec 6558 891 6560
+ 891 51
+ 1 6562
+ 6218 51
+ 5 6564
= 6565 8
+ 6218 1
+ 1 6218
= 6567 6568
spec 15 891 933
spec 6569 51 6570
refl 6563
law 6572
subst 6566 6562 6554 6571 6573
+ 6219 1
+ 5 6567
= 6575 6576
spec 22 891 5006
spec 6577 51 6578
subst 6553 6563 6555 6574 6579
subst 6553 6555 6216 6561 6580
s 6215
= 1 6552
+ 6215 0
s 6584
+ 6219 0
s 6586
= 6587 193
add0 6215
law 6589
refl 6585
law 6591
subst 6588 6584 6215 6590 6592
addS 6215 0
law 6594
subst 6553 6585 6582 6593 6595
refl 6551
law 6597
subst 6583 6551 6582 6596 6598
= 666 193
= 568 1
* 5866 1
* 5206 5
= 6603 1
+ 55 238
+ 719 5922
= 6606 1
+ 1 238
+ 5 5922
= 6609 8
spec 6118 1 6119
refl 6608
law 6612
subst 6610 238 891 6611 6613
+ 1 5922
= 6606 6615
refl 6605
law 6617
subst 6616 55 1 5627 6618
subst 6607 6608 6215 6614 6619
* 5206 1
+ 55 5568
= 6621 6622
spec 5229 112 5230
spec 6623 1 6624
subst 6604 6605 6215 6620 6625
= 568 64
refl 288
law 6628
subst 6627 283 5866 6092 6629
subst 6601 6602 6215 6626 6630
refl 444
law 6632
subst 6600 288 6215 6631 6633
subst 6550 6582 6551 6599 6634
subst 6550 6551 6216 6581 6635
refl 446
law 6637
subst 6549 444 6216 6636 6638
subst 6214 6542 6217 6547 6639
subst 6214 6217 6146 6541 6640
refl 447
law 6642
subst 6213 446 6146 6641 6643
subst 5696 6147 5709 6212 6644
subst 5696 5709 451 6142 6645
gen 6646
gen 6647
gen 6648
gen 6649
mp 456 5691 6650
intro 6651
imp 423 4398
all 6653
imp 6654 89
all 6655
imp 6656 89
imp 204 6657
all 6658
spec 6658 1 933
spec 92 1 933
mp 92 6660 6661
intro 6662
imp 287 4398
all 6664
imp 6665 89
all 6666
imp 6667 89
imp 379 6668
imp 6658 6669
all 6670
= 7 0
imp 6672 89
all 6673
imp 6674 89
imp 6675 434
all 6676
imp 6677 89
all 6678
imp 6679 89
imp 97 6680
ind 6658
* 6 112
s 6683
* 6684 1
* 303 0
s 6686
= 6685 6687
imp 6688 89
all 6689
imp 6690 89
imp 6675 6691
all 6692
spec 6678 0 933
spec 181 1 933
imp 97 186
imp 737 6696
= 665 17
imp 6698 89
all 6699
imp 6700 89
imp 108 1850
imp 6701 6702
all 6703
spec 125 193 933
spec 6704 0 6705
spec 6697 1 6706
mp 6675 6707 933
spec 97 1 933
mp 97 6708 6709
mp 180 6695 6710
intro 6711
dne 6712
intro 6713
gen 6714
mp 6693 6694 6715
intro 6716
intro 6717
mp 6681 6682 6718
spec 3584 5 3585
mp 102 6720 3587
mp 379 6721 933
mp 204 933 6722
= 7 561
imp 6724 89
all 6725
imp 6726 89
* 3004 17
s 6728
= 4408 6729
imp 6730 89
all 6731
imp 6732 89
imp 6727 6733
all 6734
imp 6735 89
all 6736
imp 6737 89
* 384 5
= 6739 4621
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
= 169 112
imp 6746 89
all 6747
imp 6748 89
= 113 112
imp 6750 89
all 6751
imp 6752 89
* 514 5
= 6754 4632
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 4389 6761
imp 4560 6762
imp 3002 6763
imp 2995 6764
imp 2509 3052
imp 229 6766
all 6767
* 685 5
s 4664
= 6769 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 379 6777
imp 3141 6778
imp 6768 6779
imp 3048 6780
all 6781
= 216 519
imp 6783 89
all 6784
imp 6785 89
= 59 690
imp 6787 89
all 6788
imp 6789 89
imp 363 6790
imp 229 6791
all 6792
* 2289 5
* 3229 1
s 6795
= 6794 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 379 6803
imp 375 6804
imp 6793 6805
imp 6786 6806
all 6807
all 6808
spec 400 112 933
spec 6809 17 6810
spec 6782 17 6811
spec 6765 5 6812
mp 359 6813 933
mp 371 6814 933
spec 92 17 933
mp 6753 6815 6816
mp 6749 6817 933
= 7 563
imp 6819 89
all 6820
imp 6821 89
* 4772 17
s 6823
= 4804 6824
imp 6825 89
all 6826
imp 6827 89
imp 6822 6828
all 6829
imp 6830 89
all 6831
imp 6832 89
= 7 789
imp 6834 89
all 6835
imp 6836 89
* 3329 1
* 3363 17
s 6839
= 6838 6840
imp 6841 89
all 6842
imp 6843 89
imp 6837 6844
all 6845
imp 6846 89
all 6847
imp 6848 89
* 127 6824
+ 6850 17
* 4772 6851
s 6852
= 4804 6853
imp 6854 89
all 6855
imp 6856 89
imp 6822 6857
all 6858
* 17 4621
+ 6860 1
spec 6847 6861 933
* 2289 1
= 6863 5
imp 6864 89
all 6865
imp 6866 89
s 4881
* 4457 6868
* 112 6868
+ 6870 5
* 3004 6871
s 6872
= 1 6853
* 4772 1
s 6875
* 127 6876
+ 6877 1
* 4772 6878
s 6879
* 4774 6876
= 6880 6881
* 3363 1
s 6883
* 5 6884
+ 6885 1
* 3363 6886
s 6887
* 3363 5
s 6889
* 6890 6884
= 6888 6891
all 6892
spec 411 3004 933
spec 6893 112 6894
spec 6882 5 6895
refl 6873
law 6897
subst 6874 6873 6869 6896 6898
= 1 127
imp 6900 89
* 4774 6824
= 4804 6902
imp 6903 89
all 6904
imp 6905 89
* 3363 364
s 6907
= 6863 6908
imp 6909 89
all 6910
imp 6911 89
* 6908 5
= 6863 6913
imp 6914 89
all 6915
imp 6916 89
imp 6912 6917
= 4724 17
imp 6919 89
all 6920
imp 6921 89
= 4724 69
imp 6923 89
all 6924
imp 6925 89
imp 6922 6926
all 6927
* 193 512
s 6929
spec 249 6930 933
spec 6928 4457 6931
spec 6918 6868 6932
= 7 364
imp 6934 89
all 6935
imp 6936 89
= 6838 6908
imp 6938 89
all 6939
imp 6940 89
imp 4801 6941
spec 6942 1 933
spec 209 127 4341
spec 252 1 933
spec 251 127 6945
mp 6822 6946 933
mp 2330 6944 6947
mp 6901 6948 933
mp 6937 6943 6949
mp 4808 6933 6950
mp 6906 933 6951
intro 6952
* 3363 112
s 6954
* 6908 6955
= 6838 6956
imp 6957 89
all 6958
imp 6959 89
subst 1048 1 127 933 1068
* 789 690
s 6962
* 6963 1
= 6964 5
imp 6965 89
all 6966
imp 6967 89
* 6868 4457
= 1 6902
* 4774 1
* 1 4774
= 6971 6972
spec 66 4457 933
spec 6973 6868 6974
refl 6869
law 6976
subst 6970 6869 6969 6975 6977
* 563 519
s 6979
* 6980 1
= 6981 6824
imp 6982 89
all 6983
imp 6984 89
= 6964 6955
imp 6986 89
all 6987
imp 6988 89
* 6955 5
= 6964 6990
imp 6991 89
all 6992
imp 6993 89
imp 6989 6994
* 938 1082
s 6996
* 6997 1
= 6998 17
imp 6999 89
all 7000
imp 7001 89
= 6998 69
imp 7003 89
all 7004
imp 7005 89
imp 7002 7006
all 7007
* 561 512
s 7009
spec 249 7010 933
spec 7008 6868 7011
spec 6995 4457 7012
* 7010 17
= 7014 6868
spec 6983 17 933
mp 7015 7016 933
intro 7017
mp 6985 7013 7018
subst 6968 6969 6869 6978 7019
subst 6960 127 1 6961 7020
mp 6906 933 7021
intro 7022
mp 6901 6953 7023
intro 7024
dne 7025
subst 6867 6869 6873 6899 7026
intro 7027
gen 7028
mp 6859 6862 7029
intro 7030
mp 6849 933 7031
intro 7032
gen 7033
mp 6742 933 7034
intro 7035
dne 7036
mp 6833 933 7037
intro 7038
gen 7039
mp 6745 6818 7040
intro 7041
dne 7042
mp 6738 933 7043
intro 7044
gen 7045
mp 6656 6723 7046
intro 7047
dne 7048
intro 7049
intro 7050
gen 7051
mp 6671 6719 7052
mp 6659 6663 7053
intro 7054
intro 7055
gen 7056
gen 7057
mp 443 6652 7058
intro 7059
s 148
* 17 7061
+ 7062 5
* 112 7063
s 7064
= 7065 1
* 17 17
* 5 7067
* 1 7068
* 1 17
+ 7070 5721
+ 7069 7071
+ 51 7072
s 348
* 7074 7061
= 1 7075
= 7075 1
+ 51 5721
+ 51 7070
* 7078 7079
+ 51 5699
+ 51 5697
* 7081 7082
= 7083 1
+ 7069 5721
+ 7079 7085
* 5 5702
+ 7087 5699
+ 7082 7088
= 7089 1
+ 7070 7085
+ 51 7091
+ 5697 7088
+ 51 7093
= 7094 216
+ 7087 1
+ 5697 7096
+ 5697 1
+ 7087 7098
= 7097 7099
+ 5722 8
+ 5722 1
+ 5 7102
= 7101 7103
all 7104
spec 34 7070 933
spec 7105 7069 7106
spec 7100 5721 7107
refl 7092
law 7109
subst 7095 7091 7072 7108 7110
+ 7082 1
+ 51 7098
= 7112 7113
+ 5225 1
= 7115 6557
all 7116
spec 23 51 933
spec 7117 7070 7118
spec 7114 7085 7119
subst 7090 7092 7073 7111 7120
* 51 7079
* 5721 7079
+ 7122 7123
* 51 7082
* 5699 7082
+ 7125 7126
= 7127 1
+ 7079 7123
+ 7082 7126
= 7130 7112
= 7126 1
+ 5721 7069
+ 5699 1
+ 1 5699
= 7134 7135
spec 15 5721 933
spec 7136 7069 7137
* 5721 7070
+ 6019 7139
* 5699 51
* 5699 5697
+ 7141 7142
= 7143 1
+ 5721 7139
+ 5699 7142
= 7146 7134
= 7142 1
* 1 7067
* 5 7149
* 5 5701
* 17 7151
= 7152 1
* 64 7067
spec 6028 7067 6029
* 59 7067
* 69 5701
* 1 5701
= 7157 7158
= 70 7070
spec 66 5 933
spec 7160 1 7161
refl 7156
law 7163
subst 7159 59 64 7162 7164
= 1 7157
* 148 1
* 112 59
= 7167 7168
all 7169
spec 86 5 933
spec 7170 1 7171
spec 84 7067 7172
subst 7166 7156 7150 7173 7164
subst 7153 7156 7154 7165 7174
subst 7153 7154 7069 7155 7175
* 17 7070
* 5 7177
* 112 5697
* 17 7179
= 7180 70
= 7179 1
* 7070 17
* 5697 1
* 5 238
= 7184 7185
spec 85 17 5565
spec 7186 17 7187
* 70 17
* 148 112
= 7190 891
= 238 891
spec 66 17 933
spec 7192 1 7193
refl 7189
law 7195
subst 7191 70 7070 7194 7196
= 1 7190
spec 5958 1 5959
spec 7169 17 7199
subst 7198 7189 7177 7200 7196
subst 7182 7189 7183 7197 7201
subst 7182 7183 7149 7188 7202
refl 7178
law 7204
subst 7181 7177 7149 7203 7205
* 17 238
= 6046 7207
spec 7170 17 7171
spec 7208 7070 7209
subst 7148 7178 7150 7206 7210
subst 7148 7150 7069 7176 7211
refl 7145
law 7213
subst 7147 7139 7069 7212 7214
+ 1 7142
= 7143 7216
spec 53 5721 933
refl 7140
law 7219
subst 7217 6019 5721 7218 7220
subst 7144 7145 7133 7215 7221
* 5699 216
+ 7141 6046
= 7223 7224
* 5724 8
* 5724 5
+ 7227 5952
= 7226 7228
all 7229
spec 74 5721 933
spec 7230 51 7231
spec 7225 7070 7232
subst 7132 7140 7133 7222 7233
subst 7132 7133 7085 7138 7234
refl 7129
law 7236
subst 7131 7123 7085 7235 7237
+ 1 7126
= 7127 7239
= 7125 1
* 51 51
* 51 7070
+ 7242 7243
* 51 5697
+ 7242 7245
= 7246 1
+ 51 7243
+ 51 7245
= 7249 216
spec 56 7070 933
refl 7248
law 7252
subst 7250 7243 7070 7251 7253
+ 1 7245
= 7246 7255
spec 56 51 933
refl 7244
law 7258
subst 7256 7242 51 7257 7259
subst 7247 7248 7079 7254 7260
* 51 216
+ 7242 55
= 7262 7263
spec 6526 51 6527
spec 7264 7070 7265
subst 7241 7244 7079 7261 7266
refl 7124
law 7268
subst 7240 7122 7079 7267 7269
subst 7128 7129 7086 7238 7270
* 7081 1
+ 55 6046
= 7272 7273
spec 5229 5721 5230
spec 7274 7079 7275
subst 7084 7124 7086 7271 7276
subst 7084 7086 7073 7121 7277
* 7078 402
* 7081 7061
= 7280 7272
= 7061 1
+ 7070 51
+ 1 5697
= 7098 7284
spec 15 7070 933
spec 7285 51 7286
s 7070
+ 5697 51
= 1 7289
= 7289 1
+ 7070 0
s 7292
+ 5697 0
s 7294
= 7295 193
add0 7070
law 7297
refl 7293
law 7299
subst 7296 7292 7070 7298 7300
addS 7070 0
law 7302
subst 7291 7293 7288 7301 7303
refl 7283
law 7305
subst 7290 7283 7288 7304 7306
= 7061 193
refl 402
law 7309
subst 7308 70 7070 7194 7310
subst 7282 7288 7283 7307 7311
subst 7282 7283 7079 7287 7312
refl 7279
law 7314
subst 7281 402 7079 7313 7315
* 1 7061
= 7075 7317
= 7074 1
+ 5721 51
spec 7136 51 7137
s 5721
+ 5699 51
= 1 7323
= 7323 1
+ 5721 0
s 7326
+ 5699 0
s 7328
= 7329 193
add0 5721
law 7331
refl 7327
law 7333
subst 7330 7326 5721 7332 7334
addS 5721 0
law 7336
subst 7325 7327 7322 7335 7337
refl 7320
law 7339
subst 7324 7320 7322 7338 7340
= 7074 193
spec 7192 5 7193
refl 407
law 7344
subst 7342 69 5721 7343 7345
subst 7319 7322 7320 7341 7346
subst 7319 7320 7078 7321 7347
refl 408
law 7349
subst 7318 407 7078 7348 7350
subst 7077 7279 7080 7316 7351
subst 7077 7080 7073 7278 7352
subst 7076 408 7073 7353 7350
+ 7072 51
+ 5697 5699
+ 7087 7356
+ 7357 51
= 7358 1
+ 51 7071
+ 7069 7360
+ 7087 216
+ 51 7096
= 7362 7363
* 17 5727
+ 7365 8
+ 7365 1
+ 5 7367
= 7366 7368
all 7369
spec 34 7069 933
spec 7370 51 7371
spec 7364 7071 7372
+ 7071 51
+ 7069 7374
+ 7356 51
+ 7087 7376
= 7377 7096
= 7376 1
+ 7070 7078
+ 5697 216
= 7381 7113
spec 7105 51 7106
spec 7382 5721 7383
+ 7070 7320
+ 5697 7323
= 7386 7098
refl 7385
law 7388
subst 7387 7320 7078 7321 7389
+ 7356 1
+ 5697 7134
= 7391 7392
+ 5722 5
+ 7394 1
= 7395 7101
all 7396
spec 23 7070 933
spec 7397 5721 7398
spec 7393 51 7399
subst 7379 7385 7380 7390 7400
subst 7379 7380 7360 7384 7401
refl 7375
law 7403
subst 7378 7374 7360 7402 7404
+ 7357 1
+ 7087 7391
= 7406 7407
+ 7365 5
+ 7409 1
= 7410 7366
all 7411
spec 23 7069 933
spec 7412 7071 7413
spec 7408 51 7414
subst 7359 7375 7361 7405 7415
subst 7359 7361 7073 7373 7416
s 7072
= 1 7358
+ 7072 0
s 7420
+ 7357 0
s 7422
= 7423 193
add0 7072
law 7425
refl 7421
law 7427
subst 7424 7420 7072 7426 7428
addS 7072 0
law 7430
subst 7359 7421 7418 7429 7431
refl 7355
law 7433
subst 7419 7355 7418 7432 7434
= 7065 193
= 7064 1
* 1 5721
+ 7438 5
+ 1 7439
* 17 7440
* 5 5699
+ 7442 17
+ 5 7443
* 112 7444
= 7445 1
* 17 7439
+ 70 7447
* 112 7443
+ 148 7449
= 7450 1
+ 7070 7447
+ 5697 7449
= 7453 7098
= 7449 1
* 17 7438
+ 7456 69
* 112 7442
+ 7458 348
= 7459 1
+ 7069 69
+ 7087 348
= 7462 7096
refl 7461
law 7464
subst 7463 69 5721 7343 7465
+ 1 348
= 7459 7467
= 7458 1
* 17 5721
* 1 7470
* 5 6414
= 7472 59
= 6414 1
* 5721 17
spec 7208 17 7209
* 69 17
= 6420 891
refl 7477
law 7479
subst 7478 69 5721 7343 7480
= 1 6420
* 348 1
* 112 70
= 7483 7484
spec 5958 5 5959
spec 7485 17 7486
subst 7482 7477 7470 7487 7480
subst 7474 7477 7475 7481 7488
subst 7474 7475 7068 7476 7489
refl 7471
law 7491
subst 7473 7470 7068 7490 7492
* 7070 5721
spec 7186 5721 7187
* 70 5721
* 148 5699
= 7497 5700
refl 7496
law 7499
subst 7498 70 7070 7194 7500
= 1 7497
spec 7169 5721 7199
subst 7502 7496 7456 7503 7500
subst 7469 7496 7494 7501 7504
subst 7469 7494 7471 7495 7505
subst 7469 7471 7069 7493 7506
refl 7457
law 7508
subst 7468 7456 7069 7507 7509
subst 7460 7461 7085 7466 7510
+ 7442 1
* 112 7512
+ 7458 238
= 7513 7514
spec 5925 7438 5926
spec 7515 5 7516
subst 7455 7457 7085 7511 7517
refl 7452
law 7519
subst 7454 7447 7085 7518 7520
+ 1 7449
= 7450 7522
refl 7448
law 7524
subst 7523 70 7070 7194 7525
subst 7451 7452 7091 7521 7526
spec 5925 1 5926
spec 5073 7439 7528
subst 7446 7448 7091 7527 7529
subst 7446 7091 7072 7108 7530
= 7064 238
= 7063 1
+ 7439 1
+ 7443 5
= 7535 1
+ 7438 13
+ 7442 8
+ 5 7512
= 7538 7539
* 17 5724
+ 7541 8
+ 7541 1
+ 5 7543
= 7542 7544
all 7545
spec 34 7438 933
spec 7546 1 7547
spec 7540 5 7548
+ 7438 8
+ 7442 18
= 7551 7512
refl 7550
law 7553
subst 7552 8 13 5273 7554
+ 7443 1
+ 7442 25
= 7556 7557
+ 7541 5
+ 7559 1
= 7560 7542
all 7561
spec 23 7438 933
spec 7562 5 7563
spec 7558 1 7564
subst 7536 7550 7537 7555 7565
subst 7536 7537 7440 7549 7566
= 7063 13
= 7062 1
* 5 7079
* 17 7082
= 7571 1
+ 5 7438
spec 4367 7438 4368
* 5 7070
+ 5057 7575
* 17 5697
+ 5060 7577
= 7578 1
+ 5 7575
+ 17 7577
= 7581 25
= 7577 1
* 64 17
spec 6028 17 6029
* 59 17
* 69 112
= 7587 891
refl 7586
law 7589
subst 7588 59 64 7162 7590
= 1 7587
spec 84 17 7172
subst 7592 7586 7575 7593 7590
subst 7583 7586 7584 7591 7594
subst 7583 7584 7438 7585 7595
refl 7580
law 7597
subst 7582 7575 7438 7596 7598
+ 1 7577
= 7578 7600
refl 7576
law 7602
subst 7601 5057 5 5083 7603
subst 7579 7580 7573 7599 7604
spec 5090 7070 5091
subst 7572 7576 7573 7605 7606
subst 7572 7573 7439 7574 7607
= 7062 70
refl 403
law 7610
subst 7609 402 7079 7313 7611
subst 7569 7570 7439 7608 7612
refl 404
law 7614
subst 7568 403 7439 7613 7615
subst 7533 7534 7440 7567 7616
refl 405
law 7618
subst 7532 404 7440 7617 7619
subst 7437 7441 7072 7531 7620
refl 406
law 7622
subst 7436 405 7072 7621 7623
subst 7066 7418 7355 7435 7624
subst 7066 7355 7073 7417 7625
subst 7066 7073 408 7354 7626
gen 7627
gen 7628
gen 7629
mp 412 7060 7630
intro 7631
* 2685 5
* 7010 1
s 7634
= 7633 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
= 58 364
imp 7643 89
all 7644
spec 3001 193 933
spec 220 1 933
mp 220 7646 7647
= 113 127
imp 7649 89
all 7650
imp 7651 89
imp 635 186
imp 2834 7653
spec 6704 17 6705
spec 7654 112 7655
+ 193 5
= 7657 17
spec 421 5 933
+ 6 17
= 7660 1
+ 51 13
+ 168 5
= 1 7663
= 7663 1
+ 51 17
+ 7666 5
= 7667 1
+ 51 18
= 7669 216
refl 6557
law 7671
subst 7670 8 13 5273 7672
+ 7666 1
+ 51 25
= 7674 7675
spec 7117 5 7118
spec 7676 1 7677
subst 7668 6557 7662 7673 7678
= 7663 13
= 168 1
+ 5 51
spec 4367 51 4368
+ 17 51
= 1 7684
= 7684 1
+ 5 0
s 7687
+ 17 0
s 7689
= 7690 193
add0 5
law 7692
refl 7688
law 7694
subst 7691 7687 5 7693 7695
addS 5 0
law 7697
subst 7686 7688 6 7696 7698
refl 7682
law 7700
subst 7685 7682 6 7699 7701
subst 7681 7682 5225 7683 7702
refl 7
law 7704
subst 7680 6 5225 7703 7705
subst 7665 7115 7662 7679 7706
subst 7664 7 7662 7707 7705
+ 216 5
spec 7117 1 7118
spec 7116 5 7710
= 7660 42
= 6 1
+ 1 51
spec 15 1 933
spec 14 51 7715
= 1 7682
= 7682 1
+ 1 0
s 7719
= 7688 193
add0 1
law 7722
refl 7720
law 7724
subst 7721 7719 1 7723 7725
addS 1 0
law 7727
subst 7718 7720 193 7726 7728
refl 7714
law 7730
subst 7717 7714 193 7729 7731
subst 7713 7714 216 7716 7732
refl 7657
law 7734
subst 7712 193 216 7733 7735
subst 7661 7709 7662 7711 7736
subst 7661 7662 7 7708 7737
subst 7661 7 17 933 7738
mp 7658 7659 7739
intro 7740
mp 423 7656 7741
mp 7652 7742 933
mp 4389 7648 7743
* 3167 5
s 6981
= 7745 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
* 2685 1
* 2684 2684
* 2684 7755
s 7756
= 7754 7757
imp 7758 89
all 7759
= 216 2684
imp 7761 89
all 7762
imp 7763 89
spec 346 380 933
= 216 568
imp 7766 89
all 7767
imp 7768 89
imp 229 7769
imp 4568 7770
spec 236 168 933
spec 7771 364 7772
mp 4564 7773 4599
mp 3048 7774 933
mp 7764 7765 7775
* 563 690
s 7777
* 7778 5
s 6964
= 7779 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
* 561 17
* 561 3166
* 7788 7789
+ 7790 5
* 3167 7791
= 7792 7746
imp 7793 89
all 7794
imp 7795 89
* 283 5
* 283 2684
* 7797 7798
+ 7799 1
spec 7785 7800 933
* 2685 7800
* 7010 7799
s 7803
= 7802 7804
spec 7794 7799 933
= 7792 1
* 2685 7799
+ 7808 7754
* 3167 7790
+ 7810 7745
= 7811 1
+ 7808 7757
* 3166 3166
* 3166 7814
s 7815
+ 7810 7816
= 7817 1
* 513 7799
s 7819
+ 7808 7820
* 3056 7790
s 7822
+ 7810 7823
= 7824 1
+ 2685 513
* 7826 7799
s 7827
+ 3167 3056
* 7829 7790
s 7830
* 1 7790
s 7832
= 7831 7833
= 1 6980
= 6980 1
+ 283 168
* 7837 512
s 7838
+ 561 283
* 7840 519
s 7841
= 7842 1
+ 2684 513
s 7844
= 1 7829
+ 3167 1
+ 3166 1
s 7848
= 7847 7849
spec 11 2684 933
spec 7850 513 7851
refl 7826
law 7853
subst 7846 7826 7845 7852 7854
= 7842 193
* 7840 1
+ 571 288
= 7857 7858
+ 563 5
* 7860 1
+ 3814 59
= 7861 7862
all 7863
spec 80 283 933
spec 7864 168 7865
spec 7859 512 7866
refl 7839
law 7868
subst 7856 7838 7844 7867 7869
subst 7843 7845 7826 7855 7870
s 1442
= 6980 7872
+ 283 17
s 7874
= 1 7840
addS 283 17
law 7877
refl 7837
law 7879
subst 7876 7837 7875 7878 7880
= 563 193
+ 561 112
= 1 7883
refl 7874
law 7885
subst 7884 7874 127 933 7886
refl 561
law 7888
subst 7882 127 7874 7887 7889
subst 5236 7875 7837 7881 7890
refl 7010
law 7892
subst 7873 561 7837 7891 7893
subst 7836 7839 7826 7871 7894
subst 7835 7010 7826 7895 7893
refl 7828
law 7897
subst 7834 7826 7010 7896 7898
+ 7808 7819
s 7900
+ 7810 7822
s 7902
= 7903 193
= 1 7830
* 7829 1
* 3167 1
* 3056 1
+ 7907 7908
= 7906 7909
+ 7778 5
* 7911 1
* 7778 1
+ 7913 59
= 7912 7914
all 7915
spec 80 2685 933
spec 7916 513 7917
spec 7910 7799 7918
refl 7827
law 7920
subst 7905 7827 7900 7919 7921
refl 7901
law 7923
subst 7904 7900 7827 7922 7924
addS 7808 7819
law 7926
subst 7825 7901 7828 7925 7927
subst 7825 7828 7804 7899 7928
+ 7810 193
= 7817 7930
= 1 7822
= 7822 1
* 168 7797
* 512 7798
* 7934 7935
* 519 7789
* 1 7937
= 7938 7815
* 283 7788
= 1 7940
= 7940 1
* 168 5
* 283 7943
* 283 17
* 561 7945
= 7946 571
refl 7944
law 7948
subst 7947 7943 512 933 7949
+ 7442 5697
+ 5721 7951
+ 5 7952
= 1 7946
= 7946 1
+ 5 5721
* 5866 7956
* 5206 5704
= 7958 1
+ 7956 7951
+ 5704 1
+ 17 7134
= 7961 7962
spec 4963 5721 4964
spec 7963 7951 7964
* 51 7956
* 112 7956
+ 7966 7967
* 51 5704
* 127 5704
+ 7969 7970
= 7971 1
+ 7956 7967
+ 5704 7970
= 7974 7961
= 7970 1
+ 5697 7442
+ 1 5722
= 7102 7978
spec 15 5697 933
spec 7979 7442 7980
* 112 5721
+ 148 7982
* 127 5699
+ 146 7984
= 7985 1
+ 5697 7982
+ 5722 7984
= 7988 7102
= 7984 1
* 5 348
* 17 5692
= 7992 70
refl 7991
law 7994
subst 7993 348 5699 6120 7995
* 5697 17
* 5722 1
* 17 5568
= 7998 7999
spec 7170 112 7171
spec 8000 17 8001
* 148 17
* 146 112
= 8004 891
refl 8003
law 8006
subst 8005 148 5697 6455 8007
= 1 8004
* 146 1
* 127 70
= 8010 8011
spec 6430 5 6431
spec 8012 17 8013
subst 8009 8003 7982 8014 8007
subst 7990 8003 7997 8008 8015
subst 7990 7997 7991 8002 8016
subst 7990 7991 7442 7996 8017
refl 7987
law 8019
subst 7989 7982 7442 8018 8020
+ 1 7984
= 7985 8022
refl 7983
law 8024
subst 8023 148 5697 6455 8025
subst 7986 7987 7977 8021 8026
* 127 25
+ 146 5568
= 8028 8029
* 364 8
+ 5570 5222
= 8031 8032
all 8033
spec 74 112 933
spec 8034 5 8035
spec 8030 5721 8036
subst 7976 7983 7977 8027 8037
subst 7976 7977 7951 7981 8038
refl 7973
law 8040
subst 7975 7967 7951 8039 8041
+ 1 7970
= 7971 8043
= 7969 1
* 51 5721
+ 719 8046
+ 1730 6501
= 8048 1
+ 5 8046
+ 17 6501
= 8051 25
spec 56 5721 933
refl 8050
law 8054
subst 8052 8046 5721 8053 8055
+ 1 6501
= 8048 8057
refl 8047
law 8059
subst 8058 719 5 6515 8060
subst 8049 8050 7956 8056 8061
spec 6522 5721 6528
subst 8045 8047 7956 8062 8063
refl 7968
law 8065
subst 8044 7966 7956 8064 8066
subst 7972 7973 7960 8042 8067
spec 6623 7956 6624
subst 7959 7968 7960 8068 8069
subst 7959 7960 7953 7965 8070
* 5866 7943
* 5206 7945
= 8073 6621
= 7945 1
* 7666 5
* 5866 17
= 8077 1
+ 719 69
+ 1730 348
= 8080 1
+ 5 69
+ 17 348
= 8083 25
refl 8082
law 8085
subst 8084 69 5721 7343 8086
= 8080 7467
refl 8079
law 8089
subst 8088 719 5 6515 8090
subst 8081 8082 7956 8087 8091
= 6602 6605
spec 5229 17 5230
spec 8093 5 8094
subst 8078 8079 7956 8092 8095
= 7945 7070
= 283 1
spec 2626 51 2627
= 1 6074
= 6074 1
= 6079 193
add0 17
law 8103
refl 7690
law 8105
subst 8102 7689 17 8104 8106
addS 17 0
law 8108
subst 8101 7690 168 8107 8109
refl 7684
law 8111
subst 8100 7684 168 8110 8112
subst 8098 7684 7666 8099 8113
refl 7943
law 8115
subst 8097 168 7666 8114 8116
subst 8075 8076 7956 8096 8117
refl 8072
law 8119
subst 8074 7943 7956 8118 8120
* 1 7945
= 7946 8122
subst 8123 283 5866 6092 7949
subst 7955 8072 7957 8121 8124
subst 7955 7957 7953 8071 8125
subst 7954 7944 7953 8126 7949
+ 5 5697
* 7666 8128
+ 17 5722
* 5866 8130
= 8131 1
+ 5721 7442
+ 8128 8133
+ 5699 7541
+ 8130 8135
= 8136 1
+ 5697 8133
+ 5 8138
+ 5722 8135
+ 17 8140
= 8141 25
= 8140 1
+ 5721 7977
+ 5722 7541
+ 5699 8145
= 8146 7134
refl 8144
law 8148
subst 8147 7977 7951 7981 8149
+ 5722 7134
+ 5699 7102
= 8151 8152
+ 5837 8
+ 5837 1
+ 5 8155
= 8154 8156
all 8157
spec 34 5697 933
spec 8158 5721 8159
spec 8153 7442 8160
subst 8143 8144 7952 8150 8161
refl 8139
law 8163
subst 8142 8138 7952 8162 8164
+ 8130 1
+ 17 7102
= 8166 8167
spec 4963 5697 4964
spec 8168 8133 8169
subst 8137 8139 7953 8165 8170
* 51 8128
* 17 8128
+ 8172 8173
* 51 8130
* 112 8130
+ 8175 8176
= 8177 1
+ 8128 8173
+ 8130 8176
= 8180 8166
= 8176 1
+ 69 7577
* 112 5722
+ 348 8184
= 8185 1
+ 5721 7577
+ 5699 8184
= 8188 7134
= 8184 1
* 5721 112
spec 7208 112 7209
* 348 127
= 8193 1129
refl 7587
law 8195
subst 8194 69 5721 7343 8196
= 1 8193
spec 7485 112 7486
subst 8198 7587 7577 8199 8196
subst 8190 7587 8191 8197 8200
subst 8190 8191 7442 8192 8201
refl 8187
law 8203
subst 8189 7577 7442 8202 8204
+ 1 8184
= 8185 8206
refl 8183
law 8208
subst 8207 69 5721 7343 8209
subst 8186 8187 8133 8205 8210
* 112 25
+ 348 238
= 8212 8213
spec 5925 5 5926
spec 8214 5697 8215
subst 8182 8183 8133 8211 8216
refl 8179
law 8218
subst 8181 8173 8133 8217 8219
+ 1 8176
= 8177 8221
= 8175 1
+ 719 7245
* 51 5722
+ 1730 8225
= 8226 1
+ 5 7245
+ 17 8225
= 8229 25
spec 56 5697 933
refl 8228
law 8232
subst 8230 7245 5697 8231 8233
+ 1 8225
= 8226 8235
refl 8224
law 8237
subst 8236 719 5 6515 8238
subst 8227 8228 8128 8234 8239
spec 6522 5697 6528
subst 8223 8224 8128 8240 8241
refl 8174
law 8243
subst 8222 8172 8128 8242 8244
subst 8178 8179 8134 8220 8245
spec 8093 8128 8094
subst 8132 8174 8134 8246 8247
subst 8132 8134 7953 8171 8248
* 7666 7797
* 5866 7788
= 8251 6602
= 7788 1
* 5866 5
* 5206 17
= 8255 1
+ 719 148
+ 1730 146
= 8258 1
+ 5 148
+ 17 146
= 8261 25
refl 8260
law 8263
subst 8262 148 5697 6455 8264
+ 1 146
= 8258 8266
refl 8257
law 8268
subst 8267 719 5 6515 8269
subst 8259 8260 8128 8265 8270
spec 6623 5 6624
subst 8256 8257 8128 8271 8272
= 7788 7070
refl 7797
law 8275
subst 8274 283 5866 6092 8276
subst 8253 8254 8128 8273 8277
refl 8250
law 8279
subst 8252 7797 8128 8278 8280
* 1 7788
= 7940 8282
refl 7934
law 8284
subst 8283 168 7666 8114 8285
subst 7942 8250 8129 8281 8286
subst 7942 8129 7953 8249 8287
subst 7942 7953 7944 8127 8288
subst 7942 7944 2684 7950 8289
subst 7941 7934 2684 8290 8285
* 3166 1
= 8292 7815
= 1 7937
= 7937 1
* 512 283
* 8296 2684
* 519 561
* 8298 3166
* 1 3166
= 8299 8300
* 519 1
= 8302 1442
spec 66 512 933
spec 8303 283 8304
refl 8297
law 8306
subst 8301 8296 2684 8305 8307
= 1 8299
* 8298 1
* 519 571
= 8310 8311
* 690 5
* 8313 1
* 690 59
= 8314 8315
all 8316
spec 86 512 933
spec 8317 283 8318
spec 8312 2684 8319
subst 8309 8297 7935 8320 8307
subst 8295 8297 7755 8308 8321
refl 7935
law 8323
subst 8294 7935 7755 8322 8324
refl 7756
law 8326
subst 8293 7755 7935 8325 8327
subst 7939 2684 7934 8291 8328
* 7788 1
* 3056 8330
* 7940 8302
= 8331 8332
* 4681 59
* 690 1
* 568 8335
= 8334 8336
all 8337
* 1644 59
* 864 70
= 8339 8340
all 8341
all 8342
spec 354 168 933
spec 8343 512 8344
spec 8338 7797 8345
spec 8333 7798 8346
subst 7933 7936 7756 8329 8347
refl 7819
law 8349
subst 7932 7819 7756 8348 8350
refl 7813
law 8352
subst 7931 7756 7819 8351 8353
subst 7818 7821 7804 7929 8354
+ 7810 1
= 7811 8356
refl 7809
law 8358
subst 8357 7754 7757 933 8359
subst 7812 7813 7804 8355 8360
+ 7790 1
* 3167 8362
+ 7810 7907
= 8363 8364
* 7778 8
+ 7779 7913
= 8366 8367
all 8368
spec 74 2685 933
spec 8369 7799 8370
spec 8365 1 8371
subst 7807 7809 7804 8361 8372
mp 7805 7806 8373
intro 8374
mp 7796 7801 8375
intro 8376
mp 7787 933 8377
intro 8378
gen 8379
mp 7760 7776 8380
intro 8381
dne 8382
mp 7753 933 8383
intro 8384
gen 8385
mp 7645 7744 8386
intro 8387
dne 8388
mp 7642 933 8389
intro 8390
gen 8391
mp 378 933 8392
intro 8393
dne 8394
intro 8395
intro 8396
intro 8397
intro 8398
gen 8399
gen 8400
gen 8401
gen 8402
mp 401 7632 8403
intro 8404
* 5692 69
= 8406 1
* 112 83
* 112 69
* 127 8409
= 8410 1
* 112 6027
* 146 148
= 1 8413
spec 8012 70 8013
refl 350
law 8416
subst 8414 350 8412 8415 8417
= 8410 5568
= 8409 1
* 17 148
= 1 8421
= 8421 1
= 8421 70
refl 6027
law 8425
subst 8424 70 7070 7194 8426
subst 8423 7575 7438 7596 8427
subst 8422 6027 7438 8428 8426
* 17 64
= 7982 1
* 1 69
= 7991 59
refl 8432
law 8434
subst 8433 69 5721 7343 8435
* 7070 5
spec 7186 5 7187
* 70 5
= 8003 7070
refl 8439
law 8441
subst 8440 70 7070 7194 8442
= 1 8003
spec 7169 5 7199
subst 8444 8439 8430 8445 8442
subst 8431 8439 8437 8443 8446
subst 8431 8437 8432 8438 8447
subst 8431 8432 7438 8436 8448
= 8409 238
refl 83
law 8451
subst 8450 59 64 7162 8452
subst 8420 8430 7438 8449 8453
subst 8420 7438 6027 8429 8454
refl 8408
law 8456
subst 8419 83 6027 8455 8457
subst 8411 8412 350 8418 8458
spec 6429 59 6432
subst 8407 8408 350 8459 8460
gen 8461
gen 8462
gen 8463
gen 8464
mp 355 8405 8465
intro 8466
spec 337 1 933
mp 229 8468 933
* 168 1
* 17 7067
s 8471
= 8470 8472
imp 8473 89
all 8474
imp 8475 89
s 59
* 6 8477
= 8478 341
spec 8474 8477 933
s 64
* 193 8481
* 1 1
* 1 8483
s 8484
= 8482 8485
subst 3343 5 193 933 3345
s 6
* 6 5
s 8489
* 8488 8490
= 8491 1
+ 8483 8484
+ 8483 8493
+ 8483 8494
+ 1 8495
+ 1 8496
+ 1 8497
+ 51 8498
+ 51 8499
* 193 193
* 193 8501
s 8502
* 6 6
* 6 8504
s 8505
= 1 8506
= 8506 1
+ 8499 51
+ 339 340
+ 339 8510
+ 339 8511
+ 5 8512
+ 5 8513
+ 5 8514
+ 51 8515
+ 8516 51
= 8517 1
+ 8498 51
+ 51 8519
+ 8515 51
+ 51 8521
= 8522 216
= 8521 1
+ 51 8497
+ 1 8525
spec 6558 8497 6560
+ 8497 51
+ 1 8528
+ 8514 51
+ 5 8530
= 8531 8
= 8530 1
+ 51 8496
+ 1 8534
spec 6558 8496 6560
+ 8496 51
+ 1 8537
+ 8513 51
+ 5 8539
= 8540 8
= 8539 1
+ 51 8495
+ 1 8543
spec 6558 8495 6560
+ 8495 51
+ 1 8546
+ 8512 51
+ 5 8548
= 8549 8
= 8548 1
+ 51 8494
+ 8483 8552
+ 339 216
+ 339 1
+ 51 8555
= 8554 8556
+ 7067 8
+ 7067 1
+ 5 8559
= 8558 8560
all 8561
spec 34 8483 933
spec 8562 51 8563
spec 8557 8494 8564
+ 8494 51
+ 8483 8566
+ 8511 51
+ 339 8568
= 8569 8555
= 8568 1
+ 51 8493
+ 8483 8572
spec 8557 8493 8564
+ 8493 51
+ 8483 8575
+ 8510 51
+ 339 8577
= 8578 8555
= 8577 1
+ 51 8484
+ 8483 8581
spec 8557 8484 8564
+ 8484 51
+ 8483 8584
+ 340 51
+ 339 8586
= 8587 8555
+ 340 1
+ 1 340
= 8589 8590
spec 15 8484 933
spec 8591 51 8592
refl 8585
law 8594
subst 8588 8584 8581 8593 8595
+ 8510 1
+ 339 8589
= 8597 8598
+ 7067 5
+ 8600 1
= 8601 8558
all 8602
spec 23 8483 933
spec 8603 8484 8604
spec 8599 51 8605
subst 8580 8585 8582 8596 8606
subst 8580 8582 8572 8583 8607
refl 8576
law 8609
subst 8579 8575 8572 8608 8610
+ 8511 1
+ 339 8597
= 8612 8613
spec 8603 8493 8604
spec 8614 51 8615
subst 8571 8576 8573 8611 8616
subst 8571 8573 8552 8574 8617
refl 8567
law 8619
subst 8570 8566 8552 8618 8620
+ 8512 1
+ 339 8612
= 8622 8623
spec 8603 8494 8604
spec 8624 51 8625
subst 8551 8567 8553 8621 8626
subst 8551 8553 8543 8565 8627
refl 8547
law 8629
subst 8550 8546 8543 8628 8630
+ 8513 1
+ 5 8622
= 8632 8633
spec 22 8495 5006
spec 8634 51 8635
subst 8542 8547 8544 8631 8636
subst 8542 8544 8534 8545 8637
refl 8538
law 8639
subst 8541 8537 8534 8638 8640
+ 8514 1
+ 5 8632
= 8642 8643
spec 22 8496 5006
spec 8644 51 8645
subst 8533 8538 8535 8641 8646
subst 8533 8535 8525 8536 8647
refl 8529
law 8649
subst 8532 8528 8525 8648 8650
+ 8515 1
+ 5 8642
= 8652 8653
spec 22 8497 5006
spec 8654 51 8655
subst 8524 8529 8526 8651 8656
subst 8524 8526 8499 8527 8657
refl 8520
law 8659
subst 8523 8519 8499 8658 8660
+ 8516 1
+ 51 8652
= 8662 8663
spec 7117 8498 7118
spec 8664 51 8665
subst 8518 8520 8500 8661 8666
s 8499
= 1 8517
+ 8499 0
s 8670
+ 8516 0
s 8672
= 8673 193
add0 8499
law 8675
refl 8671
law 8677
subst 8674 8670 8499 8676 8678
addS 8499 0
law 8680
subst 8518 8671 8668 8679 8681
refl 8509
law 8683
subst 8669 8509 8668 8682 8684
= 8506 193
= 8505 1
+ 1 8483
+ 1 8688
+ 51 8689
* 216 8690
+ 5 339
+ 5 8692
+ 51 8693
* 5225 8694
= 8695 1
+ 1 8494
+ 8690 8697
+ 5 8511
+ 8694 8699
= 8700 1
+ 8689 8697
+ 51 8702
+ 8693 8699
+ 51 8704
= 8705 216
= 8704 1
+ 8688 8697
+ 1 8708
+ 8692 8699
+ 5 8710
= 8711 8
= 8710 1
+ 8483 8697
+ 1 8714
+ 339 8699
+ 5 8716
= 8717 8
+ 339 8
+ 5 8555
= 8719 8720
spec 8562 1 8563
spec 8721 8494 8722
refl 8715
law 8724
subst 8718 8714 8496 8723 8725
+ 8692 1
= 8727 8720
spec 22 8483 5006
spec 8728 8697 8729
subst 8713 8715 8497 8726 8730
refl 8709
law 8732
subst 8712 8708 8497 8731 8733
+ 8693 1
+ 5 8727
= 8735 8736
spec 22 8688 5006
spec 8737 8697 8738
subst 8707 8709 8498 8734 8739
refl 8703
law 8741
subst 8706 8702 8498 8740 8742
+ 8694 1
+ 51 8735
= 8744 8745
spec 7117 8689 7118
spec 8746 8697 8747
subst 8701 8703 8499 8743 8748
* 51 8690
* 1 8690
+ 8750 8751
* 51 8694
* 5 8694
+ 8753 8754
= 8755 1
+ 8690 8751
+ 8694 8754
= 8758 8744
= 8754 1
* 1 8689
+ 52 8761
* 5 8693
+ 5057 8763
= 8764 1
+ 1 8761
+ 5 8763
= 8767 8
= 8763 1
* 1 8688
+ 8483 8770
* 5 8692
+ 339 8772
= 8773 8555
* 5 8
+ 339 59
= 8775 8776
spec 73 1 5111
spec 8777 8483 8778
refl 8771
law 8780
subst 8774 8770 8493 8779 8781
spec 8777 8688 8778
subst 8769 8771 8494 8782 8783
refl 8766
law 8785
subst 8768 8761 8494 8784 8786
+ 1 8763
= 8764 8788
refl 8762
law 8790
subst 8789 52 1 5119 8791
subst 8765 8766 8697 8787 8792
spec 5126 8689 5127
subst 8760 8762 8697 8793 8794
refl 8757
law 8796
subst 8759 8751 8697 8795 8797
+ 1 8754
= 8755 8799
= 8753 1
* 51 8689
+ 7242 8802
* 51 8693
+ 7242 8804
= 8805 1
+ 51 8802
+ 51 8804
= 8808 216
= 8804 1
* 51 8688
+ 55 8811
* 51 8692
+ 719 8813
= 8814 1
+ 1 8811
+ 5 8813
= 8817 8
= 8813 1
* 51 8483
+ 55 8820
* 51 339
+ 719 8822
= 8823 1
+ 1 8820
+ 5 8822
= 8826 8
spec 56 8483 933
refl 8825
law 8829
subst 8827 8820 8483 8828 8830
+ 1 8822
= 8823 8832
refl 8821
law 8834
subst 8833 55 1 5627 8835
subst 8824 8825 8688 8831 8836
spec 6526 1 6527
spec 6525 8483 8838
subst 8819 8821 8688 8837 8839
refl 8816
law 8841
subst 8818 8811 8688 8840 8842
+ 1 8813
= 8814 8844
refl 8812
law 8846
subst 8845 55 1 5627 8847
subst 8815 8816 8689 8843 8848
spec 6525 8688 8838
subst 8810 8812 8689 8849 8850
refl 8807
law 8852
subst 8809 8802 8689 8851 8853
+ 1 8804
= 8805 8855
refl 8803
law 8857
subst 8856 7242 51 7257 8858
subst 8806 8807 8690 8854 8859
spec 7264 8689 7265
subst 8801 8803 8690 8860 8861
refl 8752
law 8863
subst 8800 8750 8690 8862 8864
subst 8756 8757 8698 8798 8865
spec 5229 1 5230
spec 5228 8690 8867
subst 8696 8752 8698 8866 8868
subst 8696 8698 8499 8749 8869
* 216 8501
* 5225 8504
= 8872 5226
= 8504 1
* 216 216
* 5225 5225
= 8876 1
+ 216 8688
spec 7116 8688 7710
* 1 216
+ 7262 8880
* 51 5225
* 5 5225
+ 8882 8883
= 8884 1
+ 216 8880
+ 5225 8883
= 8887 7115
= 8883 1
+ 52 8483
+ 5057 339
+ 1 339
= 8891 8892
refl 8890
law 8894
subst 8893 52 1 5119 8895
spec 5126 1 5127
subst 8889 8890 8688 8896 8897
refl 8886
law 8899
subst 8888 8880 8688 8898 8900
+ 1 8883
= 8884 8902
= 8882 1
+ 7242 719
= 8905 1
+ 51 55
+ 51 719
= 8908 216
refl 8907
law 8910
subst 8909 55 1 5627 8911
+ 1 719
= 8905 8913
refl 7263
law 8915
subst 8914 7242 51 7257 8916
subst 8906 8907 216 8912 8917
spec 7264 1 7265
subst 8904 7263 216 8918 8919
refl 8881
law 8921
subst 8903 7262 216 8920 8922
subst 8885 8886 8878 8901 8923
spec 5228 216 8867
subst 8877 8881 8878 8924 8925
subst 8877 8878 8690 8879 8926
* 216 193
* 5225 6
= 8929 5226
refl 8928
law 8931
subst 8930 193 216 7733 8932
* 1 6
= 8504 8934
refl 8501
law 8936
subst 8935 193 216 7733 8937
subst 8874 8928 8875 8933 8938
subst 8874 8875 8690 8927 8939
refl 8871
law 8941
subst 8873 8501 8690 8940 8942
* 1 8504
= 8505 8944
refl 8502
law 8946
subst 8945 193 216 7733 8947
subst 8687 8871 8691 8943 8948
subst 8687 8691 8499 8870 8949
refl 8503
law 8951
subst 8686 8502 8499 8950 8952
subst 8508 8668 8509 8685 8953
subst 8508 8509 8500 8667 8954
subst 8507 8503 8500 8955 8952
+ 51 216
+ 51 8688
* 8957 8958
+ 51 5225
+ 51 8692
* 8960 8961
= 8962 1
+ 1 8697
+ 51 8964
+ 8958 8965
+ 5 8699
+ 51 8967
+ 8961 8968
= 8969 1
+ 8688 8965
+ 51 8971
+ 8692 8968
+ 51 8973
= 8974 216
= 8973 1
+ 8483 8965
+ 1 8977
+ 339 8968
+ 5 8979
= 8980 8
= 8979 1
+ 8483 8964
+ 51 8983
+ 339 8967
+ 51 8985
= 8986 216
= 8985 1
spec 8721 8697 8722
subst 8988 8715 8497 8726 8989
refl 8984
law 8991
subst 8987 8983 8497 8990 8992
spec 8557 8964 8564
subst 8982 8984 8525 8993 8994
refl 8978
law 8996
subst 8981 8977 8525 8995 8997
spec 8728 8965 8729
subst 8976 8978 8526 8998 8999
subst 8976 8526 8499 8527 9000
refl 8972
law 9002
subst 8975 8971 8499 9001 9003
+ 8961 1
+ 51 8727
= 9005 9006
spec 7117 8688 7118
spec 9007 8965 9008
subst 8970 8972 8500 9004 9009
* 51 8958
* 216 8958
+ 9011 9012
* 51 8961
* 5225 8961
+ 9014 9015
= 9016 1
+ 8958 9012
+ 8961 9015
= 9019 9005
= 9015 1
+ 1 8493
+ 8958 9022
+ 5 8510
+ 8961 9024
= 9025 1
+ 8688 9022
+ 51 9027
+ 8692 9024
+ 51 9029
= 9030 216
= 9029 1
+ 8483 9022
+ 1 9033
+ 339 9024
+ 5 9035
= 9036 8
spec 8721 8493 8722
refl 9034
law 9039
subst 9037 9033 8697 9038 9040
spec 8728 9022 8729
subst 9032 9034 8964 9041 9042
refl 9028
law 9044
subst 9031 9027 8964 9043 9045
spec 9007 9022 9008
subst 9026 9028 8965 9046 9047
* 1 8958
+ 9011 9049
* 5 8961
+ 9014 9051
= 9052 1
+ 8958 9049
+ 8961 9051
= 9055 9005
= 9051 1
+ 52 8770
+ 5057 8772
= 9059 1
+ 1 8770
+ 5 8772
= 9062 8
refl 9061
law 9064
subst 9063 8770 8493 8779 9065
+ 1 8772
= 9059 9067
refl 9058
law 9069
subst 9068 52 1 5119 9070
subst 9060 9061 9022 9066 9071
spec 5126 8688 5127
subst 9057 9058 9022 9072 9073
refl 9054
law 9075
subst 9056 9049 9022 9074 9076
+ 1 9051
= 9052 9078
= 9014 1
+ 7242 8811
+ 7242 8813
= 9082 1
+ 51 8811
+ 51 8813
= 9085 216
refl 9084
law 9087
subst 9086 8811 8688 8840 9088
= 9082 8844
refl 9081
law 9091
subst 9090 7242 51 7257 9092
subst 9083 9084 8958 9089 9093
spec 7264 8688 7265
subst 9080 9081 8958 9094 9095
refl 9050
law 9097
subst 9079 9011 8958 9096 9098
subst 9053 9054 9023 9077 9099
spec 5228 8958 8867
subst 9021 9050 9023 9100 9101
subst 9021 9023 8965 9048 9102
refl 9018
law 9104
subst 9020 9012 8965 9103 9105
+ 1 9015
= 9016 9107
refl 9013
law 9109
subst 9108 9011 8958 9096 9110
subst 9017 9018 8966 9106 9111
* 8960 1
+ 55 5226
= 9113 9114
spec 5229 216 5230
spec 9115 8958 9116
subst 8963 9013 8966 9112 9117
subst 8963 8966 8500 9010 9118
* 193 1
s 9120
* 8957 9121
* 8960 8490
= 9123 9113
= 8490 1
+ 8688 51
+ 8692 51
= 9127 1
+ 51 8483
+ 1 9129
spec 6558 8483 6560
+ 8483 51
+ 1 9132
+ 339 51
+ 5 9134
= 9135 8
= 8555 8892
spec 15 8483 933
spec 9137 51 9138
refl 9133
law 9140
subst 9136 9132 9129 9139 9141
spec 8728 51 8729
subst 9128 9133 9130 9142 9143
subst 9128 9130 8958 9131 9144
s 8688
= 1 9127
+ 8688 0
s 9148
+ 8692 0
s 9150
= 9151 193
add0 8688
law 9153
refl 9149
law 9155
subst 9152 9148 8688 9154 9156
addS 8688 0
law 9158
subst 9128 9149 9146 9157 9159
refl 9126
law 9161
subst 9147 9126 9146 9160 9162
= 8490 193
= 8489 1
* 216 1
* 5225 5
= 9167 1
+ 55 8483
+ 719 339
= 9170 8892
refl 9169
law 9172
subst 9171 55 1 5627 9173
spec 5228 1 8867
subst 9168 9169 8688 9174 9175
= 8489 64
refl 9120
law 9178
subst 9177 193 216 7733 9179
subst 9165 9166 8688 9176 9180
refl 9121
law 9182
subst 9164 9120 8688 9181 9183
subst 9125 9146 9126 9163 9184
subst 9125 9126 8958 9145 9185
refl 9122
law 9187
subst 9124 9121 8958 9186 9188
* 1 8490
= 8491 9190
s 193
= 8488 1
+ 216 51
+ 5225 51
= 9195 1
+ 51 7714
+ 51 7682
= 9198 216
refl 9197
law 9200
subst 9199 7714 216 7716 9201
spec 7116 51 7710
subst 9196 9197 8957 9202 9203
s 216
= 1 9195
+ 216 0
s 9207
+ 5225 0
s 9209
= 9210 193
add0 216
law 9212
refl 9208
law 9214
subst 9211 9207 216 9213 9215
addS 216 0
law 9217
subst 9196 9208 9205 9216 9218
refl 9194
law 9220
subst 9206 9194 9205 9219 9221
= 8488 193
refl 9192
law 9224
subst 9223 193 216 7733 9225
subst 9193 9205 9194 9222 9226
subst 9193 9194 8957 9204 9227
* 9192 9121
refl 9229
law 9230
subst 9191 9192 8957 9228 9231
subst 8492 9122 8959 9189 9232
subst 8492 8959 8500 9119 9233
subst 8492 8500 8503 8956 9234
subst 8486 193 5 8487 9235
mp 8479 8480 9236
intro 9237
mp 8476 933 9238
intro 9239
gen 9240
mp 196 8469 9241
intro 9242
dne 9243
intro 9244
gen 9245
mp 347 8467 9246
intro 9247
spec 198 1 933
= 0 1
imp 9250 89
imp 229 9251
spec 189 0 933
spec 9252 1 9253
mp 229 9254 933
subst 1048 1 0 933 1068
mp 9250 9255 9256
intro 9257
mp 192 9249 9258
intro 9259
gen 9260
mp 338 9248 9261
intro 9262
imp 316 89
all 9264
= 3605 17
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 616 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
* 193 5
spec 300 9276 933
spec 9275 17 9277
imp 624 89
all 9279
imp 9280 89
spec 9279 1 933
imp 3612 624
* 381 1
+ 9284 5
= 9285 512
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 2477 9290
imp 9291 89
imp 9292 2883
all 9293
= 309 519
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 307 9299
imp 9300 89
= 519 318
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 307 9306
imp 9307 89
imp 9301 9308
all 9309
all 9310
spec 329 112 933
spec 9311 17 9312
spec 9294 5 9313
spec 9283 1 9314
mp 316 9315 933
mp 325 9282 9316
intro 9317
mp 9281 933 9318
intro 9319
gen 9320
mp 9265 9278 9321
intro 9322
dne 9323
gen 9324
gen 9325
gen 9326
mp 336 9263 9327
intro 9328
mp 315 933 3751
intro 9330
dne 9331
mp 307 933 9332
mp 313 933 933
intro 9334
intro 9335
mp 315 933 9336
intro 9337
dne 9338
spec 464 1 933
= 364 1
= 1 3764
subst 9342 309 127 933 3775
subst 9341 309 318 3776 9343
mp 319 9340 9344
intro 9345
mp 466 933 9346
intro 9347
gen 9348
mp 312 9339 9349
intro 9350
dne 9351
mp 322 9333 9352
intro 9353
intro 9354
gen 9355
gen 9356
gen 9357
gen 9358
mp 330 9329 9359
intro 9360
= 289 168
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 287 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 299 9371
all 9372
= 7 168
imp 9374 89
all 9375
imp 9376 89
+ 8470 5
= 9378 0
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 9377 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
ind 299
+ 58 0
= 9390 0
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 220 9395
imp 9396 89
spec 9386 0 933
mp 220 933 7647
* 193 0
+ 9400 0
= 9401 0
spec 9392 0 933
* 6 0
+ 9404 0
= 9405 1
mul0 193
law 9407
add0 9400
law 9409
subst 9406 9400 0 9408 9410
mp 9402 9403 9411
intro 9412
mp 9394 9399 9413
intro 9414
mp 9397 9398 9415
intro 9416
mp 9388 9389 9417
+ 571 5
= 9419 283
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 6727 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
mp 293 933 933
intro 9430
intro 9431
mp 295 933 9432
intro 9433
dne 9434
+ 3814 5
= 9436 561
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 6822 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
= 6 283
imp 9447 89
+ 741 1
= 9449 561
imp 9450 89
all 9451
imp 9452 89
+ 571 168
= 9454 283
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
imp 9453 9459
imp 9460 89
spec 9444 6 933
imp 7681 89
+ 1795 1
= 9464 5
imp 9465 89
all 9466
imp 9467 89
imp 9463 9468
imp 1850 9469
spec 210 6 933
spec 9470 283 9471
mp 2855 9472 933
mp 9448 9473 933
mp 9453 933 9474
+ 288 6
= 9476 168
spec 9456 1 933
+ 568 168
= 9479 1
s 289
s 3797
= 9482 193
refl 9481
law 9484
subst 9483 289 17 933 9485
addS 288 5
law 9487
subst 9480 9481 168 9486 9488
mp 9477 9478 9489
intro 9490
mp 9458 9475 9491
intro 9492
mp 9461 9462 9493
intro 9494
mp 9446 933 9495
intro 9496
+ 571 0
= 9498 283
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 4568 9503
imp 9504 89
spec 9444 0 933
spec 220 112 933
mp 4568 933 9507
* 283 193
+ 9509 0
= 9510 168
spec 9500 193 933
+ 4243 0
= 9513 1
+ 288 283
= 4083 1
+ 64 1
+ 64 168
= 9517 9518
= 1 561
= 1 168
refl 6
law 9522
subst 9521 6 283 933 9523
refl 283
law 9525
subst 9520 283 6 9524 9526
+ 58 6
refl 9528
law 9529
subst 9519 6 283 9527 9530
subst 9516 9476 168 9489 9531
mulS 283 1
law 9533
add0 9509
law 9535
subst 9514 9509 9515 9534 9536
subst 9514 9515 168 9532 9537
mp 9511 9512 9538
intro 9539
mp 9502 9508 9540
intro 9541
mp 9505 9506 9542
intro 9543
mp 9446 933 9544
intro 9545
mp 9448 9497 9546
intro 9547
dne 9548
mp 9446 933 9549
intro 9550
gen 9551
mp 292 9435 9552
intro 9553
dne 9554
intro 9555
mp 295 933 3973
intro 9557
dne 9558
mp 287 9556 9559
mp 9429 933 9560
intro 9561
gen 9562
mp 298 933 9563
intro 9564
dne 9565
intro 9566
gen 9567
mp 9373 9418 9568
gen 9569
mp 301 9361 9570
intro 9571
= 8 283
imp 9573 89
all 9574
imp 9575 89
imp 9576 268
imp 229 9577
all 9578
imp 9579 272
imp 9580 89
imp 9581 89
imp 229 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 280 9587
all 9588
= 8 0
imp 9590 89
all 9591
imp 9592 89
imp 9593 268
imp 229 9594
all 9595
imp 9596 200
imp 9597 89
imp 9598 89
imp 229 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
ind 280
= 59 168
imp 9606 89
all 9607
imp 9608 89
imp 9593 9609
imp 229 9610
all 9611
imp 102 89
imp 9612 9613
imp 9614 89
imp 9615 89
imp 220 9616
imp 9617 89
spec 9602 193 933
= 216 0
imp 9620 89
all 9621
imp 9622 89
spec 181 0 933
imp 108 229
imp 225 9625
all 9626
spec 125 51 933
spec 9627 1 9628
spec 9626 0 9629
mp 229 9630 933
mp 9593 9631 933
mp 9623 9624 9632
intro 9633
dne 9634
intro 9635
intro 9636
gen 9637
mp 9612 933 9638
mp 102 9639 3587
intro 9640
mp 9615 9399 9641
intro 9642
mp 9618 9619 9643
intro 9644
mp 9604 9605 9645
= 8 561
imp 9647 89
all 9648
imp 9649 89
imp 9650 268
imp 229 9651
all 9652
imp 635 89
imp 9653 9654
imp 9655 89
imp 9656 89
imp 229 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
* 5 168
= 216 9663
imp 9664 89
all 9665
imp 9666 89
* 17 283
= 59 9668
imp 9669 89
all 9670
imp 9671 89
imp 9576 9672
imp 229 9673
all 9674
= 113 9663
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9675 9680
imp 9681 89
imp 9682 89
imp 9667 9683
imp 9684 89
spec 9660 8934 933
= 216 168
imp 9687 89
all 9688
imp 9689 89
spec 236 1 933
spec 235 6 9691
mp 229 9692 933
spec 220 5 933
mp 9690 9693 9694
mp 9667 933 9695
imp 9521 89
= 70 112
imp 9698 89
all 9699
imp 9700 89
= 70 148
imp 9702 89
all 9703
imp 9704 89
imp 9701 9705
spec 249 1 933
spec 248 5 9707
spec 9706 168 9708
imp 363 416
imp 229 9710
spec 9711 1 933
mp 229 9712 933
spec 251 17 6945
spec 209 168 4341
mp 9576 9715 933
mp 9697 9716 933
mp 287 9714 9717
mp 264 9713 9718
mp 268 9709 9719
mp 9672 933 9720
intro 9721
= 64 9663
spec 9670 5 933
= 7070 9668
subst 1048 1 168 933 1068
* 1 283
= 288 9727
spec 66 168 933
spec 9728 5 9729
subst 9725 168 1 9726 9730
mp 9723 9724 9731
intro 9732
mp 9672 933 9733
intro 9734
mp 9697 9722 9735
intro 9736
dne 9737
intro 9738
intro 9739
gen 9740
mp 9675 933 9741
= 8 9663
imp 9743 89
all 9744
imp 9745 89
spec 2618 1 2619
spec 4508 8934 9747
mp 121 9748 933
spec 259 1 933
spec 258 6 9750
mp 9690 9751 9694
mp 9746 9749 9752
mp 9679 9742 9753
intro 9754
mp 9682 9696 9755
intro 9756
mp 9685 9686 9757
intro 9758
intro 9759
mp 121 933 933
intro 9761
intro 9762
mp 273 933 9763
intro 9764
dne 9765
mp 121 9760 9766
intro 9767
mp 271 933 933
intro 9769
intro 9770
mp 273 933 9771
intro 9772
dne 9773
mp 271 9768 9774
intro 9775
mp 274 933 933
intro 9777
intro 9778
mp 276 933 9779
intro 9780
dne 9781
mp 274 9776 9782
intro 9783
mp 276 933 2812
intro 9785
dne 9786
mp 229 9784 9787
intro 9788
mp 277 9789 933
mp 9662 933 9790
intro 9791
gen 9792
mp 279 933 9793
intro 9794
dne 9795
intro 9796
gen 9797
mp 9589 9646 9798
gen 9799
mp 282 9572 9800
intro 9801
+ 5060 1
= 9803 69
imp 9804 89
all 9805
imp 9806 89
= 25 5060
imp 9808 89
all 9809
imp 9810 89
= 113 5911
imp 9812 89
all 9813
imp 9814 89
+ 5911 1
= 9816 5
imp 9817 89
all 9818
imp 9819 89
imp 9820 121
imp 9815 9821
spec 4509 5057 4510
spec 9822 59 9823
= 5 5057
spec 4348 5057 4349
= 1 5060
refl 5057
law 9828
subst 9827 5057 5 5083 9829
mp 9825 9826 9830
mp 9811 9824 9831
= 9816 148
imp 9833 89
all 9834
imp 9835 89
imp 229 9836
imp 6753 9837
= 147 5922
imp 9839 89
all 9840
imp 9841 89
imp 108 9842
imp 4560 9843
all 9844
= 2322 112
imp 9846 89
all 9847
imp 9848 89
* 364 17
+ 9850 1
= 9851 148
imp 9852 89
all 9853
imp 9854 89
imp 108 9855
imp 9849 9856
all 9857
all 9858
spec 157 5 933
spec 9859 5 9860
spec 9845 51 9861
spec 9838 1 9862
mp 2847 9863 2849
mp 229 9864 933
mp 9807 9832 9865
intro 9866
gen 9867
gen 9868
mp 260 9802 9869
intro 9870
+ 7684 1
= 9872 7682
imp 9873 89
all 9874
imp 9875 89
= 5789 18
imp 9877 89
all 9878
imp 9879 89
imp 9880 4506
all 9881
spec 166 5 933
spec 9882 1 9883
spec 164 51 9884
= 169 7682
imp 9886 89
all 9887
imp 9888 89
= 9872 168
imp 9890 89
all 9891
imp 9892 89
+ 6074 1
= 9894 283
imp 9895 89
all 9896
imp 9897 89
= 9894 5
imp 9899 89
all 9900
imp 9901 89
imp 1850 9902
imp 9898 9903
+ 5237 1
= 9905 17
imp 9906 89
all 9907
imp 9908 89
= 9905 5
imp 9910 89
all 9911
imp 9912 89
imp 108 9913
imp 9909 9914
all 9915
spec 125 7682 933
spec 9916 6 9917
spec 9904 7714 9918
= 7682 6
imp 7686 9902
spec 110 7682 933
spec 9921 6 9922
subst 9521 6 5225 7703 9523
subst 7686 5225 6 9924 7683
mp 9920 9923 9925
mp 9893 9919 9926
= 7 7682
imp 9928 89
all 9929
imp 9930 89
= 665 168
imp 9932 89
all 9933
imp 9934 89
imp 186 1850
imp 9935 9936
spec 1863 193 1864
spec 9937 7714 9938
mp 173 9939 933
= 193 7714
imp 7713 186
spec 110 193 933
spec 9942 7714 9943
subst 7717 7714 216 7716 7731
subst 7713 216 7714 9945 7733
mp 9941 9944 9946
mp 9931 9940 9947
mp 9889 9927 9948
mp 9876 9885 9949
intro 9950
gen 9951
gen 9952
mp 253 9871 9953
intro 9954
= 5568 348
imp 9956 89
all 9957
imp 9958 89
* 112 64
= 9960 69
spec 9957 64 933
* 127 5721
= 9963 1
* 238 5
* 5922 17
= 9966 7070
refl 9965
law 9968
subst 9967 238 17 933 9969
= 1 9966
spec 6430 1 6431
spec 5957 5 9972
subst 9971 9965 9960 9973 9969
subst 9964 9965 69 9970 9974
mp 9961 9962 9975
intro 9976
mp 9959 933 9977
intro 9978
gen 9979
mp 241 933 9980
intro 9981
dne 9982
intro 9983
gen 9984
gen 9985
gen 9986
mp 250 9955 9987
intro 9988
+ 7242 1
= 9990 69
imp 9991 89
all 9992
imp 9993 89
= 216 7242
imp 9995 89
all 9996
imp 9997 89
= 9990 5
imp 9999 89
all 10000
imp 10001 89
imp 10002 229
imp 9998 10003
spec 9627 7242 9628
spec 10004 59 10005
= 51 7242
= 51 1
imp 10008 229
spec 110 51 933
spec 10009 7242 10010
= 1 7242
refl 7242
law 10013
subst 10012 7242 51 7257 10014
mp 10007 10011 10015
mp 9998 10006 10016
= 9990 148
imp 10018 89
all 10019
imp 10020 89
imp 229 10021
imp 493 10022
= 4579 5922
imp 10024 89
all 10025
imp 10026 89
imp 108 10027
imp 359 10028
all 10029
spec 4594 5 4595
spec 10030 51 10031
spec 10023 1 10032
mp 225 10033 933
mp 229 10034 933
mp 9994 10017 10035
intro 10036
intro 10037
gen 10038
gen 10039
mp 237 9989 10040
intro 10041
imp 97 220
spec 175 0 933
spec 10043 1 10044
mp 97 10045 6709
gen 10046
mp 221 10042 10047
intro 10048
spec 1863 1 1864
spec 6703 5 10050
spec 3312 1 3313
mp 108 10052 933
mp 187 10053 933
mp 186 10051 10054
mp 204 10055 933
mp 2899 2900 10056
intro 10057
dne 10058
intro 10059
intro 10060
gen 10061
gen 10062
mp 215 10049 10063
intro 10064
mp 192 9249 933
= 562 112
imp 10067 89
all 10068
imp 10069 89
spec 10068 1 933
+ 561 5
= 10072 1
= 1 133
refl 135
law 10075
subst 10074 135 17 933 10076
subst 1461 17 135 10077 1469
= 10072 128
+ 51 2625
+ 112 193
+ 127 6
= 1 10082
= 10082 1
+ 112 216
+ 127 5225
= 10086 1
+ 51 113
+ 51 2421
= 10089 216
spec 5462 1 5463
refl 10088
law 10092
subst 10090 113 2625 10091 10093
+ 127 216
+ 51 128
= 10095 10096
spec 5474 51 5475
spec 10097 1 10098
subst 10087 10088 10080 10094 10099
= 10082 128
refl 10081
law 10102
subst 10101 193 216 7733 10103
subst 10084 10085 10080 10100 10104
subst 10083 10081 10080 10105 10103
+ 5866 1
+ 5206 5
= 10108 1
+ 5206 1
= 10110 10096
spec 7117 112 7118
spec 10111 1 10112
subst 10109 10088 10080 10094 10113
= 10072 13
refl 665
law 10116
subst 10115 283 5866 6092 10117
subst 10073 10107 10080 10114 10118
subst 10073 10080 10081 10106 10119
subst 10079 193 5 8487 10120
subst 10073 135 17 10078 10121
mp 6698 10071 10122
intro 10123
mp 10070 933 10124
intro 10125
gen 10126
mp 196 10066 10127
intro 10128
dne 10129
mp 6701 933 10130
intro 10131
= 112 113
= 1 6078
refl 7689
law 10135
subst 10134 7689 17 8104 10136
subst 10133 0 1 9256 10137
subst 2147 25 5 933 10138
mp 37 933 10139
intro 10140
dne 10141
mp 6701 933 10142
intro 10143
mp 192 10132 10144
intro 10145
dne 10146
mp 6701 933 10147
intro 10148
gen 10149
mp 107 933 10150
intro 10151
dne 10152
intro 10153
intro 10154
gen 10155
gen 10156
mp 211 10065 10157
intro 10158
imp 186 89
= 8 168
imp 10161 89
all 10162
imp 10163 89
imp 10160 10164
all 10165
imp 206 10166
all 10167
imp 97 89
imp 10169 9593
all 10170
ind 206
mp 97 933 6709
intro 10173
dne 10174
intro 10175
gen 10176
mp 10171 10172 10177
= 25 283
imp 10179 89
all 10180
imp 10181 89
spec 175 1 933
spec 174 17 10183
imp 9654 363
spec 10185 1 933
= 562 6
imp 10187 89
all 10188
imp 10189 89
imp 635 10190
spec 175 17 933
spec 10191 1 10192
mp 121 10193 933
subst 1860 193 5 8487 10194
mp 6701 933 10195
intro 10196
mp 272 10186 10197
mp 264 10184 10198
subst 9650 193 5 8487 10199
mp 10182 933 10200
intro 10201
gen 10202
mp 196 10066 10203
intro 10204
dne 10205
mp 10164 933 10206
intro 10207
spec 97 6 933
subst 9576 0 1 9256 10209
mp 10164 933 10210
intro 10211
mp 192 10208 10212
intro 10213
dne 10214
intro 10215
gen 10216
intro 10217
gen 10218
mp 10168 10178 10219
mp 207 10159 10220
intro 10221
= 193 0
imp 10223 89
= 6 193
imp 10225 89
all 10226
imp 10227 89
imp 10224 10228
imp 198 10229
all 10230
= 0 0
imp 10232 89
= 0 193
imp 10234 89
all 10235
imp 10236 89
imp 10233 10237
ind 198
refl 0
law 10240
mp 10232 933 10241
intro 10242
dne 10243
intro 10244
mp 10238 10239 10245
= 193 193
spec 10226 1 933
refl 193
law 10249
mp 10247 10248 10250
intro 10251
intro 10252
intro 10253
gen 10254
mp 10231 10246 10255
mp 199 10222 10256
intro 10257
mp 186 10051 933
spec 110 1 933
spec 109 5 10260
subst 3343 5 1 933 3345
mp 1048 10261 10262
mp 204 10259 10263
mp 2899 2900 10264
intro 10265
intro 10266
gen 10267
gen 10268
mp 190 10258 10269
intro 10270
nz 1
law 10272
+ 5 193
= 10274 7687
+ 1 6
= 10276 7719
= 6 0
imp 10277 10278
+ 1 168
= 10280 13
= 168 5
imp 10281 10282
all 10283
spec 46 193 933
spec 10284 0 10285
spec 10279 5 10286
+ 17 6
= 10288 1
= 1 7689
refl 7687
law 10291
subst 10290 7687 5 7693 10292
subst 7665 5 7687 10293 933
+ 17 5225
= 10295 1
+ 17 216
= 10297 7675
spec 5315 51 5316
spec 10298 1 10299
subst 10296 6557 7662 7673 10300
= 10288 25
refl 10274
law 10303
subst 10302 193 216 7733 10304
subst 10289 6556 7662 10301 10305
subst 10289 7662 7 7708 10306
subst 10289 7 7687 10294 10307
mp 10275 10287 10308
mp 10223 10273 10309
mp 89 933 10310
intro 10311
gen 10312
mp 179 933 10313
intro 10314
dne 10315
intro 10316
gen 10317
mp 182 10271 10318
intro 10319
spec 9933 1 933
+ 283 5
= 10322 193
= 1 135
refl 25
law 10325
subst 10324 25 5 933 10326
subst 3343 5 25 10327 3345
= 10322 1
+ 51 42
s 25
s 135
= 1 10332
= 10332 1
+ 42 51
+ 5 112
+ 10336 51
= 10337 1
+ 1 7666
spec 6558 17 6560
+ 1 7684
+ 5 6074
= 10342 8
refl 10341
law 10344
subst 10343 7684 7666 8099 10345
+ 10336 1
= 10347 5313
spec 22 17 5006
spec 10348 51 10349
subst 10338 10341 10339 10346 10350
subst 10338 10339 10330 10340 10351
s 42
= 1 10337
+ 42 0
s 10355
+ 10336 0
s 10357
= 10358 193
add0 42
law 10360
refl 10356
law 10362
subst 10359 10355 42 10361 10363
addS 42 0
law 10365
subst 10338 10356 10353 10364 10366
refl 10335
law 10368
subst 10354 10335 10353 10367 10369
= 10332 193
spec 2626 1 2627
refl 10331
law 10373
subst 10371 25 42 10372 10374
subst 10334 10353 10335 10370 10375
subst 10334 10335 10330 10352 10376
subst 10333 10331 10330 10377 10374
+ 5866 5
= 10379 1
+ 51 135
= 10381 216
refl 7675
law 10383
subst 10382 25 42 10372 10384
= 10107 10088
spec 7117 17 7118
spec 10386 1 10387
subst 10380 7675 10330 10385 10388
= 10322 13
refl 169
law 10391
subst 10390 168 7666 8114 10392
subst 10329 7674 10330 10389 10393
subst 10329 10330 10331 10378 10394
subst 10323 25 5 10328 10395
mp 170 10321 10396
intro 10397
mp 9935 933 10398
intro 10399
gen 10400
mp 107 933 10401
intro 10402
dne 10403
intro 10404
gen 10405
gen 10406
mp 176 10320 10407
intro 10408
spec 130 1 933
+ 113 5
= 10411 18
= 5789 113
= 2421 112
imp 10413 10414
= 2258 8
= 2257 5
imp 10416 10417
all 10418
spec 40 113 933
spec 10419 17 10420
spec 10415 5 10421
+ 2421 17
= 10423 1
+ 1 10336
+ 133 5
= 1 10426
= 10426 1
+ 17 127
+ 10429 5
= 10430 1
+ 5 2625
spec 32 112 5331
+ 17 2421
= 10434 25
refl 5313
law 10436
subst 10435 113 2625 10091 10437
+ 10429 1
+ 17 128
= 10439 10440
spec 4963 112 4964
spec 10441 1 10442
subst 10431 5313 10432 10438 10443
subst 10431 10432 10425 10433 10444
= 10426 13
spec 5462 5 5463
refl 159
law 10448
subst 10446 135 10336 10447 10449
subst 10428 10347 10425 10445 10450
subst 10427 159 10425 10451 10449
+ 2625 5
+ 5 127
+ 10454 17
= 10455 1
+ 1 135
+ 5 133
= 10458 8
refl 10457
law 10460
subst 10459 135 10336 10447 10461
+ 10454 1
= 10463 5483
spec 22 112 5006
spec 10464 5 10465
subst 10456 10457 10425 10462 10466
= 10423 42
refl 10411
law 10469
subst 10468 113 2625 10091 10470
subst 10424 10453 10425 10467 10471
subst 10424 10425 159 10452 10472
subst 10424 159 18 933 10473
mp 10412 10422 10474
mp 114 10410 10475
intro 10476
mp 132 933 10477
intro 10478
gen 10479
mp 162 933 10480
intro 10481
dne 10482
intro 10483
gen 10484
gen 10485
gen 10486
mp 167 10409 10487
intro 10488
* 364 112
+ 10490 1
= 10491 146
imp 10492 89
all 10493
imp 10494 89
* 512 127
+ 10496 1
= 10497 10490
imp 10498 89
all 10499
imp 10500 89
+ 5697 5568
+ 10490 10502
= 10503 146
spec 10499 10502 933
+ 5722 64
+ 10496 10506
= 10507 891
= 1 4850
refl 475
law 10510
subst 10509 475 127 933 10511
subst 3766 127 475 10512 3768
* 4850 5
+ 5722 10514
+ 10496 10515
* 4850 1
= 10516 10517
= 1 2421
refl 113
law 10520
subst 10519 113 17 933 10521
subst 1461 17 113 10522 1469
= 10516 1
+ 5697 5837
+ 1223 10525
+ 64 10526
* 475 113
* 4850 2421
= 1 10529
= 10529 1
+ 5 364
* 10532 2625
+ 17 512
* 10534 10454
= 10535 1
+ 64 5697
+ 1223 5837
+ 10537 10538
+ 5721 5722
* 127 512
+ 738 10541
+ 10540 10542
= 10543 1
+ 5697 10538
+ 64 10545
+ 5722 10542
+ 5721 10547
= 10548 5740
+ 5722 4933
+ 738 7102
= 10550 10551
spec 8158 1223 8159
spec 10552 5837 10553
refl 10546
law 10555
subst 10549 10545 10526 10554 10556
+ 10540 1
+ 5721 7102
= 10558 10559
spec 5857 5697 5858
spec 10560 10538 10561
subst 10544 10546 10527 10557 10562
* 5 2625
* 364 2625
+ 10564 10565
* 17 10454
* 512 10454
+ 10567 10568
= 10569 1
+ 10537 10565
+ 10540 10568
= 10572 10558
= 10568 1
+ 5222 10490
+ 5542 10496
= 10576 1
+ 1223 10490
+ 738 10496
= 10579 4933
spec 5549 112 5550
refl 10578
law 10582
subst 10580 10490 5837 10581 10583
+ 1 10496
= 10576 10585
refl 10575
law 10587
subst 10586 5222 1223 5551 10588
subst 10577 10578 10538 10584 10589
* 512 8
+ 5542 5548
= 10591 10592
* 519 8
* 519 5
+ 10595 8302
= 10594 10596
all 10597
spec 74 364 933
spec 10598 1 10599
spec 10593 112 10600
subst 10574 10575 10538 10590 10601
refl 10571
law 10603
subst 10573 10565 10538 10602 10604
+ 1 10568
= 10569 10606
= 10567 1
+ 59 5697
+ 69 5722
= 10610 7978
refl 10609
law 10612
subst 10611 59 64 7162 10613
spec 5074 1 5075
spec 72 112 10615
subst 10608 10609 10537 10614 10616
refl 10566
law 10618
subst 10607 10564 10537 10617 10619
subst 10570 10571 10539 10605 10620
* 10534 1
+ 70 5548
= 10622 10623
* 135 1
+ 238 59
= 10625 10626
all 10627
spec 80 5 933
spec 10628 364 10629
spec 10624 2625 10630
subst 10536 10566 10539 10621 10631
subst 10536 10539 10527 10563 10632
* 10532 113
* 10534 2421
= 10635 10622
refl 10634
law 10637
subst 10636 113 2625 10091 10638
* 1 2421
= 10529 10640
spec 5168 5 5169
refl 10528
law 10643
subst 10641 475 10532 10642 10644
subst 10531 10634 10533 10639 10645
subst 10531 10533 10527 10633 10646
subst 10530 10528 10527 10647 10644
+ 1223 5697
+ 64 10649
+ 5837 10650
+ 738 5722
+ 5721 10652
+ 10541 10653
= 10654 1
+ 5837 10649
+ 64 10656
+ 10541 10652
+ 5721 10658
= 10659 5740
= 10658 1
+ 5837 5697
+ 1223 10662
+ 10541 5722
+ 738 10664
= 10665 4933
+ 10541 1
+ 1 10541
= 10667 10668
spec 15 5837 933
spec 10669 5697 10670
refl 10663
law 10672
subst 10666 10662 10525 10671 10673
+ 10541 4933
+ 738 10667
= 10675 10676
* 364 519
+ 10678 8
+ 10678 1
+ 5 10680
= 10679 10681
all 10682
spec 34 5837 933
spec 10683 1223 10684
spec 10677 5697 10685
subst 10661 10663 10526 10674 10686
refl 10657
law 10688
subst 10660 10656 10526 10687 10689
+ 10541 5740
+ 5721 10667
= 10691 10692
spec 10683 64 10684
spec 10693 10649 10694
subst 10655 10657 10527 10690 10695
* 475 1
+ 5697 10697
+ 5837 10698
+ 10541 10515
= 10700 10667
= 10515 1
+ 64 1223
+ 5697 10703
+ 5721 738
+ 5722 10705
= 10706 1
+ 5697 1223
+ 64 10708
+ 5722 738
+ 5721 10710
= 10711 5740
spec 7979 1223 7980
refl 10709
law 10714
subst 10712 10708 10649 10713 10715
+ 5722 5740
= 10717 10559
spec 8158 64 8159
spec 10718 1223 10719
subst 10707 10709 10650 10716 10720
= 10515 7102
= 10514 1
* 10532 1
* 10534 5
= 10725 1
+ 59 5222
+ 69 5542
= 10728 1
+ 64 5222
+ 5721 5542
= 10731 5740
refl 10730
law 10733
subst 10732 5222 1223 5551 10734
= 10728 5555
refl 10727
law 10737
subst 10736 59 64 7162 10738
subst 10729 10730 10703 10735 10739
spec 10624 1 10630
subst 10726 10727 10703 10740 10741
= 10514 64
refl 10697
law 10744
subst 10743 475 10532 10642 10745
subst 10723 10724 10703 10742 10746
refl 10698
law 10748
subst 10722 10697 10703 10747 10749
subst 10702 10704 10650 10721 10750
refl 10699
law 10752
subst 10701 10698 10650 10751 10753
+ 1 10515
= 10516 10755
+ 10490 10698
refl 10757
law 10758
subst 10756 10490 5837 10581 10759
subst 10524 10699 10651 10754 10760
subst 10524 10651 10527 10696 10761
subst 10524 10527 10528 10648 10762
subst 10518 113 17 10523 10763
subst 10508 475 127 10513 10764
mp 10504 10505 10765
intro 10766
mp 10501 933 10767
intro 10768
gen 10769
mp 116 933 10770
intro 10771
dne 10772
mp 10495 933 10773
intro 10774
gen 10775
mp 131 933 10776
intro 10777
dne 10778
intro 10779
intro 10780
gen 10781
gen 10782
gen 10783
gen 10784
mp 158 10489 10785
intro 10786
+ 364 112
+ 10788 1
= 10789 133
imp 10790 89
all 10791
imp 10792 89
+ 512 127
+ 10794 1
= 10795 10788
imp 10796 89
all 10797
imp 10798 89
+ 10788 8
= 10800 133
spec 10797 8 933
+ 10794 18
= 10803 2625
+ 4850 1
= 10803 10805
= 10803 1
+ 112 364
+ 5 10808
+ 1 10809
+ 475 113
+ 4850 2421
= 1 10812
= 10812 1
+ 10532 2625
+ 10534 10454
= 10816 1
+ 1 10808
+ 5 10818
spec 32 10808 5331
+ 364 2625
+ 5 10821
+ 512 10454
+ 17 10823
= 10824 25
= 10823 1
+ 1 10788
+ 5 10794
= 10828 8
spec 5168 112 5169
refl 10827
law 10831
subst 10829 10788 10808 10830 10832
+ 512 8
+ 5 2334
= 10834 10835
+ 519 8
+ 5 1833
= 10837 10838
all 10839
spec 34 364 933
spec 10840 1 10841
spec 10836 112 10842
subst 10826 10827 10818 10833 10843
refl 10822
law 10845
subst 10825 10821 10818 10844 10846
+ 10534 1
+ 17 2334
= 10848 10849
spec 4963 364 4964
spec 10850 2625 10851
subst 10817 10822 10819 10847 10852
subst 10817 10819 10810 10820 10853
+ 10532 113
+ 10534 2421
= 10856 10848
refl 10855
law 10858
subst 10857 113 2625 10091 10859
+ 1 2421
= 10812 10861
refl 10811
law 10863
subst 10862 475 10532 10642 10864
subst 10814 10855 10815 10860 10865
subst 10814 10815 10810 10854 10866
subst 10813 10811 10810 10867 10864
+ 10808 13
+ 127 512
+ 10870 5015
= 10871 1
+ 1 10532
+ 112 10873
+ 5 10534
+ 127 10875
= 10876 1
+ 112 10532
+ 1 10878
+ 127 10534
+ 5 10880
= 10881 8
+ 127 25
= 10883 10440
spec 5474 5 5475
spec 10884 364 10885
refl 10879
law 10887
subst 10882 10878 10809 10886 10888
spec 5484 10532 5485
subst 10877 10879 10810 10889 10890
+ 364 13
+ 112 10892
+ 512 5015
+ 127 10894
= 10895 128
= 10894 1
+ 1 475
+ 5 4850
= 10899 8
refl 10898
law 10901
subst 10900 475 10532 10642 10902
spec 10836 5 10842
subst 10897 10898 10873 10903 10904
refl 10893
law 10906
subst 10896 10892 10873 10905 10907
+ 10870 1
+ 127 2334
= 10909 10910
+ 475 1
= 10912 5471
all 10913
spec 23 112 933
spec 10914 364 10915
spec 10911 13 10916
subst 10872 10893 10874 10908 10917
subst 10872 10874 10810 10891 10918
+ 10808 8
+ 10870 18
= 10921 10909
refl 10920
law 10923
subst 10922 8 13 5273 10924
+ 1 18
= 10803 10926
refl 10800
law 10928
subst 10927 10788 10808 10830 10929
subst 10807 10920 10869 10925 10930
subst 10807 10869 10810 10919 10931
subst 10807 10810 10811 10868 10932
subst 10806 113 17 10523 10933
subst 10804 475 127 10513 10934
mp 10801 10802 10935
intro 10936
mp 10799 933 10937
intro 10938
gen 10939
mp 116 933 10940
intro 10941
dne 10942
mp 10793 933 10943
intro 10944
gen 10945
mp 131 933 10946
intro 10947
dne 10948
intro 10949
intro 10950
gen 10951
gen 10952
gen 10953
gen 10954
mp 145 10787 10955
intro 10956
= 5482 17
spec 9847 8 933
+ 364 18
= 10960 1
= 10960 13
= 1 2257
subst 10963 2421 112 933 2428
refl 112
law 10965
subst 6900 112 2421 10964 10966
+ 1 10454
+ 2257 5
= 1 10969
= 10969 1
+ 2622 5
= 10972 1
+ 5 3799
spec 32 127 5331
+ 17 475
= 10976 25
spec 5238 1 5239
refl 5483
law 10979
subst 10977 128 3799 10978 10980
+ 2622 1
+ 17 2322
= 10982 10983
spec 4963 127 4964
spec 10984 1 10985
subst 10973 5483 10974 10981 10986
subst 10973 10974 10968 10975 10987
= 10969 13
spec 5238 5 5239
refl 5789
law 10991
subst 10989 2421 10454 10990 10992
subst 10971 10463 10968 10988 10993
subst 10970 5789 10968 10994 10992
+ 127 13
+ 364 5015
= 10997 1
+ 5 2257
= 10999 8
refl 10861
law 11001
subst 11000 2421 10454 10990 11002
all 10836
spec 34 127 933
spec 11004 1 11005
spec 5473 5 11006
subst 10998 10861 10968 11003 11007
= 10960 2322
refl 5482
law 11010
subst 11009 8 13 5273 11011
subst 10961 10996 10968 11008 11012
subst 10961 10968 5789 10995 11013
subst 10962 2421 112 10967 11014
subst 10961 113 17 10523 11015
mp 10958 10959 11016
intro 11017
mp 9849 933 11018
intro 11019
gen 11020
mp 116 933 11021
intro 11022
dne 11023
mp 4506 933 11024
intro 11025
gen 11026
mp 116 933 11027
intro 11028
dne 11029
intro 11030
intro 11031
gen 11032
gen 11033
gen 11034
mp 126 10957 11035
intro 11036
= 7687 1
spec 106 0 933
= 7689 1
subst 11040 5 1 933 7693
mp 11038 11039 11041
intro 11042
intro 11043
gen 11044
gen 11045
mp 111 11037 11046
intro 11047
= 7714 193
spec 100 51 933
= 1 6
subst 11051 193 216 7733 10250
subst 7718 216 193 11052 7716
mp 11049 11050 11053
intro 11054
gen 11055
mp 103 11048 11056
intro 11057
spec 95 1 933
spec 3 1 933
mp 3 11059 11060
intro 11061
gen 11062
mp 98 11058 11063
intro 11064
= 7719 1
spec 90 0 933
mp 11066 11067 7723
intro 11068
gen 11069
mp 93 11065 11070
intro 11071
* 69 193
* 5 193
* 17 11074
= 11073 11075
imp 84 11076
all 11077
* 59 0
* 1 0
* 5 11080
= 11079 11081
ind 84
* 69 0
= 11084 1
* 5 0
* 17 0
= 11087 70
= 1 11086
mul0 1
law 11090
refl 11080
law 11092
subst 11089 11080 0 11091 11093
refl 11086
law 11095
subst 11088 0 11080 11094 11096
= 1 11087
mul0 5
law 11099
subst 11098 11086 0 11100 11096
subst 9250 11086 11081 11097 11101
mul0 59
law 11103
subst 11085 0 11081 11102 11104
mp 11082 11083 11105
* 348 6
= 11107 1
+ 82 69
* 348 5
+ 11110 348
= 11111 1
+ 83 69
+ 8409 348
= 11114 1
+ 59 5
* 17 11116
+ 69 17
* 112 11118
= 11119 238
* 17 6
= 1 11121
mulS 5 1
law 11123
refl 11074
law 11125
subst 11122 11074 11116 11124 11126
refl 11117
law 11128
subst 11120 11116 11074 11127 11129
= 1 11119
+ 69 1
* 112 11132
+ 8409 238
= 11133 11134
spec 5925 59 5926
spec 11135 5 11136
subst 11131 11117 11113 11137 11129
subst 11115 11117 11075 11130 11138
= 11111 7467
refl 11109
law 11141
subst 11140 82 83 933 11142
subst 11112 11113 11075 11139 11143
mulS 69 1
law 11145
subst 11108 11109 11075 11144 11146
intro 11147
gen 11148
mp 11078 11106 11149
gen 11150
gen 11151
mp 87 11072 11152
intro 11153
+ 112 17
* 11155 5
= 11156 1
* 1 18
* 5 11155
= 11159 1
+ 7070 64
+ 5697 5721
= 11162 1
+ 70 64
+ 148 5721
+ 148 1
= 11165 11166
spec 66 1 933
spec 65 5 11168
refl 11164
law 11170
subst 11167 64 59 11169 11171
+ 1 5721
= 11162 11173
spec 65 17 11168
refl 11161
law 11176
subst 11174 7070 70 11175 11177
subst 11163 11164 77 11172 11178
* 5 113
+ 5697 59
= 11180 11181
spec 73 17 5111
spec 11182 5 11183
subst 11160 11161 77 11179 11184
* 11155 1
* 1 11155
= 11186 11187
spec 66 18 933
spec 11188 1 11189
subst 11157 11158 77 11185 11190
gen 11191
gen 11192
gen 11193
mp 81 11154 11194
intro 11195
* 17 10274
* 17 193
+ 69 11198
= 11197 11199
imp 72 11200
all 11201
* 5 7719
+ 59 11086
= 11203 11204
ind 72
* 17 7687
= 11207 1
= 69 1
+ 59 0
+ 69 0
= 11211 11132
refl 11210
law 11213
subst 11212 0 11086 11101 11214
= 1 11211
add0 59
law 11217
subst 11216 11210 59 11218 11214
subst 11209 11210 11204 11215 11219
= 11207 70
refl 11203
law 11222
subst 11221 7719 1 7723 11223
subst 11208 59 11204 11220 11224
mp 11205 11206 11225
* 112 10288
= 11227 1
* 17 9
s 18
* 112 11230
= 11231 1
+ 68 17
* 112 18
+ 11234 112
= 11235 1
+ 71 17
+ 348 148
+ 11238 112
= 11239 1
+ 70 17
+ 69 11241
+ 148 112
+ 348 11243
+ 348 1
= 11244 11245
* 112 6
= 1 11247
mulS 17 1
law 11249
refl 11198
law 11251
subst 11248 11198 11241 11250 11252
refl 11242
law 11254
subst 11246 11241 11198 11253 11255
+ 11238 1
+ 348 11166
= 11257 11258
+ 5692 5
+ 11260 1
+ 5692 8
= 11261 11262
all 11263
spec 23 69 933
spec 11264 70 11265
spec 11259 17 11266
subst 11240 11242 11199 11256 11267
= 11235 2625
refl 11233
law 11270
subst 11269 68 71 933 11271
subst 11236 11237 11199 11268 11272
mulS 17 8
law 11274
subst 11232 11233 11199 11273 11275
= 11227 238
addS 5 1
law 11278
refl 11197
law 11280
subst 11277 10274 9 11279 11281
subst 11228 11229 11199 11276 11282
intro 11283
gen 11284
mp 11202 11226 11285
gen 11286
gen 11287
mp 75 11196 11288
intro 11289
= 11074 9276
imp 65 11291
all 11292
= 11080 48
ind 65
= 11086 1
* 0 5
= 1 11297
spec 49 1 933
refl 48
law 11300
subst 11298 48 0 11299 11301
subst 11296 0 48 11302 11091
mp 11294 11295 11303
= 11121 1
= 11118 1
+ 64 5
* 6 17
= 1 11308
spec 62 1 933
spec 61 5 11310
refl 9276
law 11312
subst 11309 9276 11307 11311 11313
= 11118 42
refl 11116
law 11316
subst 11315 59 64 933 11317
subst 11306 11307 9276 11314 11318
subst 11305 11116 9276 11319 11124
intro 11320
gen 11321
mp 11293 11304 11322
gen 11323
mp 67 11290 11324
intro 11325
* 6 193
+ 11074 193
= 11327 11328
imp 61 11329
all 11330
+ 11080 0
= 9400 11332
ind 61
= 9404 1
+ 11086 0
= 1 11336
add0 11080
law 11338
refl 11332
law 11340
subst 11337 11332 11080 11339 11341
subst 9250 11080 11332 11342 11094
subst 11335 0 11332 11343 9408
mp 11333 11334 11344
* 168 6
= 11346 1
+ 7943 168
= 11348 1
+ 60 6
+ 69 5
+ 11351 168
= 11352 1
+ 60 5
s 11354
+ 11351 17
s 11356
= 11357 1
+ 11116 1
s 11359
+ 11118 5
s 11361
= 11362 1
+ 11116 193
+ 11118 6
= 11365 10276
refl 11364
law 11367
subst 11366 11116 11074 11127 11368
= 1 11365
addS 11116 1
law 11371
subst 11370 11364 11360 11372 11368
subst 11363 11364 11328 11369 11373
= 11357 193
+ 11351 1
+ 11132 5
= 11376 11377
+ 445 1
+ 11245 5
= 11379 11380
all 11381
spec 29 59 933
spec 11382 1 11383
spec 11378 5 11384
refl 11355
law 11386
subst 11375 11354 11359 11385 11387
subst 11358 11360 11328 11374 11388
addS 60 5
law 11390
subst 11353 11355 11328 11389 11391
= 11348 10280
subst 11393 58 60 933 9530
subst 11349 11350 11328 11392 11394
mulS 6 1
law 11396
subst 11347 9528 11328 11395 11397
intro 11398
gen 11399
mp 11331 11345 11400
gen 11401
mp 63 11326 11402
intro 11403
* 51 193
= 11405 193
imp 56 11406
all 11407
* 51 0
= 11409 0
ind 56
mul0 51
law 11412
mp 11410 11411 11413
* 51 6
= 11415 1
+ 55 51
+ 719 51
= 11418 1
+ 55 0
s 11420
+ 719 0
s 11422
= 11423 1
s 55
= 720 193
refl 11425
law 11427
subst 11426 55 1 933 11428
= 11423 193
add0 55
law 11431
refl 11421
law 11433
subst 11430 11420 55 11432 11434
subst 11424 11425 193 11429 11435
addS 55 0
law 11437
subst 11419 11421 193 11436 11438
mulS 51 1
law 11440
subst 11416 11417 193 11439 11441
intro 11442
gen 11443
mp 11408 11414 11444
mp 57 11404 11445
intro 11446
= 5057 1
+ 11080 1
+ 11086 5
= 11450 1
= 11450 13
refl 11449
law 11453
subst 11452 11080 0 11091 11454
subst 11451 2 1 11060 11455
mulS 1 0
law 11457
subst 11448 11449 1 11456 11458
gen 11459
mp 54 11447 11460
intro 11461
* 0 193
= 11463 0
imp 49 11464
all 11465
* 0 0
= 11467 0
ind 49
mul0 0
law 11470
mp 11468 11469 11471
* 0 6
= 11473 1
+ 48 0
+ 11297 0
= 11476 1
add0 48
law 11478
subst 11477 48 0 933 11479
mulS 0 1
law 11481
subst 11474 11475 0 11480 11482
intro 11483
gen 11484
mp 11466 11472 11485
mp 50 11462 11486
intro 11487
= 113 25
imp 11489 1456
= 128 8
= 127 5
imp 11491 11492
all 11493
spec 40 17 933
spec 11494 5 11495
spec 11490 1 11496
= 135 1
= 10336 1
spec 14 5 7715
subst 11499 13 8 11500 933
subst 11498 42 8 11501 10372
mp 36 11497 11502
intro 11503
gen 11504
gen 11505
gen 11506
mp 47 11488 11507
intro 11508
+ 17 193
= 11510 10274
imp 11511 37
imp 38 11512
all 11513
= 7687 7719
imp 11515 104
ind 38
subst 11040 7719 1 7723 933
subst 1047 7687 1 11518 10293
intro 11519
mp 11516 11517 11520
= 10331 9
inj 25 8
law 11523
+ 112 6
= 11525 1
subst 11526 10274 9 11279 933
= 1 11525
addS 17 1
law 11529
refl 11510
law 11531
subst 11528 11510 10331 11530 11532
subst 10334 11510 9 11527 11533
mp 11522 11524 11534
mp 36 933 11535
intro 11536
intro 11537
gen 11538
mp 11514 11521 11539
gen 11540
gen 11541
mp 41 11509 11542
intro 11543
+ 112 18
= 11545 1
+ 11155 5
= 11547 1
+ 5015 1
+ 17 112
+ 11550 1
= 11551 5767
spec 4963 17 4964
spec 11552 1 11553
= 11547 13
spec 2626 5 2627
refl 19
law 11557
subst 11555 18 5015 11556 11558
subst 11548 11549 31 11554 11559
= 1 11547
+ 11155 1
= 11562 5766
spec 5791 5 5792
spec 11563 1 11564
subst 11561 19 20 11565 11558
subst 11546 19 31 11560 11566
gen 11567
gen 11568
gen 11569
mp 35 11544 11570
intro 11571
+ 17 13
+ 135 17
= 1 11574
spec 5791 1 5792
spec 4962 5 11576
refl 26
law 11578
subst 11575 26 11573 11577 11579
= 11545 113
refl 20
law 11582
subst 11581 8 13 5273 11583
subst 11546 11573 26 11580 11584
subst 11548 20 26 11585 11565
gen 11586
gen 11587
gen 11588
mp 30 11572 11589
intro 11590
+ 18 193
+ 17 10274
= 11592 11593
imp 21 11594
all 11595
+ 8 0
+ 5 7719
= 11597 11598
ind 21
+ 18 0
= 11601 1
= 18 25
= 1 7687
refl 7719
law 11605
subst 11604 7719 1 7723 11606
refl 8
law 11608
subst 11603 1 7719 11607 11609
add0 8
law 11611
subst 11602 8 11598 11610 11612
mp 11599 11600 11613
+ 11155 6
= 11615 1
s 19
s 11547
= 11618 1
s 20
s 11545
= 11621 1
+ 17 9
+ 112 11230
= 11624 113
= 1 10288
subst 11626 10274 9 11279 10304
refl 11623
law 11628
subst 11625 9 10274 11627 11629
= 1 11624
addS 17 8
law 11632
subst 11631 11623 11620 11633 11629
subst 11622 11623 11593 11630 11634
= 11618 193
refl 11617
law 11637
subst 11636 19 20 933 11638
subst 11619 11620 11593 11635 11639
addS 18 1
law 11641
subst 11616 11617 11593 11640 11642
intro 11643
gen 11644
mp 11596 11614 11645
gen 11646
gen 11647
mp 24 11591 11648
intro 11649
= 10274 7657
imp 14 11651
all 11652
= 7719 2
ind 14
+ 0 5
= 1 11656
refl 2
law 11658
subst 11657 2 1 11060 11659
subst 11038 1 2 11660 7723
mp 11654 11655 11661
= 11230 1
s 13
= 1 7660
spec 11 1 933
spec 10 5 11666
subst 11665 7657 11664 11667 7735
= 11230 193
refl 9
law 11670
subst 11669 8 13 933 11671
subst 11663 11664 7657 11668 11672
subst 10289 9 7657 11673 11279
intro 11674
gen 11675
mp 11653 11662 11676
gen 11677
mp 16 11650 11678
intro 11679
+ 6 193
s 10274
= 11681 11682
imp 10 11683
all 11684
+ 193 0
= 11686 7720
ind 10
+ 6 0
= 11689 1
subst 10225 1 7719 11607 10250
add0 193
law 11692
subst 11690 193 7720 11691 11693
mp 11687 11688 11694
+ 168 6
= 11696 1
s 7
s 7663
= 11699 1
s 9
s 11230
= 11702 193
refl 11701
law 11704
subst 11703 9 10274 11627 11705
= 11699 193
refl 11698
law 11708
subst 11707 7 9 933 11709
subst 11700 11701 11682 11706 11710
addS 6 1
law 11712
subst 11697 11698 11682 11711 11713
intro 11714
gen 11715
mp 11685 11695 11716
gen 11717
mp 12 11680 11718
intro 11719
+ 0 193
= 11721 193
imp 3 11722
all 11723
+ 0 0
= 11725 0
ind 3
add0 0
law 11728
mp 11726 11727 11729
+ 0 6
= 11731 1
s 2
s 11656
= 11734 193
refl 11733
law 11736
subst 11735 2 1 933 11737
addS 0 1
law 11739
subst 11732 11733 193 11738 11740
intro 11741
gen 11742
mp 11724 11730 11743
mp 4 11720 11744"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = n3)))))))) :=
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
