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
= 3 4
imp 82 10
all 83
imp 84 10
* 1 33
s 86
= 25 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 14
= 40 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
v n5
* 1 101
s 102
= 32 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 6
= 26 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
+ 6 14
s 117
+ 118 2
s 1
* 120 101
s 121
= 119 122
imp 123 10
all 124
imp 125 10
* 2 122
+ 127 117
= 26 128
imp 129 10
all 130
imp 131 10
imp 132 10
imp 126 133
imp 134 10
imp 116 135
imp 100 136
imp 85 137
all 138
all 139
all 140
z
s 142
+ 143 2
* 143 14
s 145
= 144 146
imp 147 10
all 148
imp 149 10
* 2 146
+ 151 142
= 0 152
imp 153 10
all 154
imp 155 10
imp 156 10
imp 150 157
imp 158 10
= 25 0
imp 160 10
all 161
imp 162 10
* 24 26
s 164
= 32 165
imp 166 10
all 167
imp 168 10
* 2 165
+ 170 6
= 33 171
imp 172 10
all 173
imp 174 10
imp 175 10
imp 169 176
imp 177 10
+ 6 2
= 179 143
imp 180 10
all 181
imp 182 10
imp 178 183
imp 163 184
all 185
all 186
= 32 14
imp 188 10
all 189
imp 190 10
s 143
+ 192 2
* 31 101
s 194
= 193 195
imp 196 10
all 197
imp 198 10
* 2 195
+ 200 143
= 26 201
imp 202 10
all 203
imp 204 10
imp 205 10
imp 199 206
imp 207 10
imp 208 10
= 144 195
imp 210 10
all 211
imp 212 10
+ 200 142
= 26 214
imp 215 10
all 216
imp 217 10
imp 218 10
imp 213 219
imp 220 10
imp 209 221
imp 191 222
all 223
+ 14 2
= 225 0
imp 226 10
all 227
imp 228 10
* 24 4
s 230
= 32 231
imp 232 10
all 233
imp 234 10
* 2 231
+ 236 6
= 101 237
imp 238 10
all 239
imp 240 10
imp 241 10
imp 235 242
imp 243 10
= 2 6
= 32 0
imp 246 10
all 247
imp 248 10
* 31 33
s 250
= 193 251
imp 252 10
all 253
imp 254 10
* 2 251
+ 256 143
= 40 257
imp 258 10
all 259
imp 260 10
imp 261 10
imp 255 262
imp 263 10
imp 249 264
all 265
imp 245 266
imp 266 245
imp 268 10
imp 267 269
imp 270 10
= 2 142
= 144 251
imp 273 10
all 274
imp 275 10
+ 256 142
= 40 277
imp 278 10
all 279
imp 280 10
imp 281 10
imp 276 282
imp 283 10
imp 249 284
all 285
imp 272 286
imp 286 272
imp 288 10
imp 287 289
imp 290 10
imp 291 10
imp 271 292
imp 293 10
imp 244 294
imp 229 295
all 296
all 297
imp 224 298
imp 187 299
imp 159 300
imp 141 301
all 302
all 303
all 304
all 305
all 306
v n11
* 1 308
s 309
= 25 310
imp 311 10
all 312
imp 313 10
v n12
* 2 310
+ 316 14
= 315 317
imp 318 10
all 319
imp 320 10
imp 321 10
imp 314 322
imp 323 10
v n9
* 1 325
s 326
= 32 327
imp 328 10
all 329
imp 330 10
v n10
* 2 327
+ 333 6
= 332 334
imp 335 10
all 336
imp 337 10
imp 338 10
imp 331 339
imp 340 10
* 120 325
s 342
= 119 343
imp 344 10
all 345
imp 346 10
* 2 343
+ 348 117
= 332 349
imp 350 10
all 351
imp 352 10
imp 353 10
imp 347 354
imp 355 10
imp 341 356
imp 324 357
imp 85 358
all 359
all 360
all 361
* 143 26
s 363
= 144 364
imp 365 10
all 366
imp 367 10
* 2 364
+ 369 142
= 33 370
imp 371 10
all 372
imp 373 10
imp 374 10
imp 368 375
imp 376 10
= 32 87
imp 378 10
all 379
imp 380 10
+ 92 6
= 40 382
imp 383 10
all 384
imp 385 10
imp 386 10
imp 381 387
imp 388 10
= 225 6
imp 390 10
all 391
imp 392 10
imp 389 393
imp 324 394
imp 85 395
all 396
all 397
all 398
+ 0 2
= 400 4
imp 401 10
all 402
imp 403 10
= 25 327
imp 405 10
all 406
imp 407 10
+ 333 14
= 332 409
imp 410 10
all 411
imp 412 10
imp 413 10
imp 408 414
imp 415 10
imp 116 393
imp 416 417
imp 404 418
all 419
all 420
all 421
imp 399 422
imp 159 423
imp 377 424
imp 141 425
imp 362 426
all 427
all 428
all 429
all 430
all 431
all 432
all 433
all 434
all 435
+ 26 101
= 3 437
imp 438 10
all 439
imp 440 10
v n13
* 1 442
s 443
= 25 444
imp 445 10
all 446
imp 447 10
v n14
* 2 444
+ 450 14
= 449 451
imp 452 10
all 453
imp 454 10
imp 455 10
imp 448 456
imp 457 10
= 32 310
imp 459 10
all 460
imp 461 10
+ 316 6
= 315 463
imp 464 10
all 465
imp 466 10
imp 467 10
imp 462 468
imp 469 10
* 120 308
s 471
= 119 472
imp 473 10
all 474
imp 475 10
* 2 472
+ 477 117
= 315 478
imp 479 10
all 480
imp 481 10
imp 482 10
imp 476 483
imp 484 10
imp 470 485
imp 458 486
imp 441 487
all 488
all 489
all 490
= 3 101
imp 492 10
all 493
imp 494 10
* 120 33
s 496
= 119 497
imp 498 10
all 499
imp 500 10
* 2 497
+ 502 117
= 40 503
imp 504 10
all 505
imp 506 10
imp 507 10
imp 501 508
imp 509 10
imp 389 510
imp 416 511
imp 495 512
all 513
all 514
all 515
* 1 40
s 517
= 32 518
imp 519 10
all 520
imp 521 10
* 2 518
+ 523 6
= 325 524
imp 525 10
all 526
imp 527 10
imp 528 10
imp 522 529
imp 530 10
* 143 4
s 532
= 144 533
imp 534 10
all 535
imp 536 10
* 2 533
+ 538 142
= 101 539
imp 540 10
all 541
imp 542 10
imp 543 10
imp 537 544
imp 545 10
= 25 4
imp 547 10
all 548
imp 549 10
* 24 40
s 551
= 32 552
imp 553 10
all 554
imp 555 10
* 2 552
+ 557 6
= 325 558
imp 559 10
all 560
imp 561 10
imp 562 10
imp 556 563
imp 564 10
+ 101 14
s 566
* 567 315
s 568
= 32 569
imp 570 10
all 571
imp 572 10
* 2 569
+ 574 6
= 442 575
imp 576 10
all 577
imp 578 10
imp 579 10
imp 573 580
imp 581 10
imp 565 582
imp 550 583
all 584
all 585
= 400 101
imp 587 10
all 588
imp 589 10
+ 26 0
s 591
* 592 308
s 593
= 32 594
imp 595 10
all 596
imp 597 10
* 2 594
+ 599 6
= 315 600
imp 601 10
all 602
imp 603 10
imp 604 10
imp 598 605
imp 606 10
+ 0 6
= 2 608
imp 607 609
imp 100 610
imp 590 611
all 612
all 613
all 614
imp 586 615
imp 546 616
imp 531 617
imp 516 618
imp 491 619
all 620
all 621
all 622
all 623
all 624
all 625
all 626
all 627
all 628
all 629
all 630
imp 631 10
imp 436 632
imp 633 10
imp 634 10
imp 307 635
imp 636 10
imp 637 10
imp 81 638
imp 639 10"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
= 341 6
imp 342 89
all 343
imp 344 89
all 345
= 264 17
imp 347 89
all 348
imp 349 89
imp 350 89
imp 263 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
all 357
imp 301 292
all 359
all 360
all 361
all 362
imp 292 89
all 364
imp 365 89
all 366
all 367
all 368
= 341 17
imp 370 89
all 371
imp 372 89
= 341 5
imp 374 89
all 375
imp 376 89
= 341 69
imp 378 89
all 379
imp 380 89
imp 377 381
imp 373 382
all 383
all 384
* 112 1
= 386 17
imp 387 89
all 388
imp 389 89
= 386 69
imp 391 89
all 392
imp 393 89
imp 390 394
all 395
all 396
all 397
imp 173 108
all 399
all 400
= 25 69
imp 402 89
all 403
imp 404 89
imp 377 405
all 406
all 407
= 8 112
imp 409 89
all 410
imp 411 89
= 59 17
imp 413 89
all 414
imp 415 89
imp 412 416
imp 377 417
all 418
imp 121 89
imp 419 420
imp 421 89
imp 422 89
imp 377 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
imp 377 197
all 431
* 5 5
* 5 433
s 434
= 58 435
imp 436 89
all 437
imp 438 89
imp 377 439
all 440
* 112 17
* 442 59
* 148 70
= 443 444
all 445
all 446
all 447
all 448
= 341 127
imp 450 89
all 451
imp 452 89
= 8 127
imp 454 89
all 455
imp 456 89
= 59 225
imp 458 89
all 459
imp 460 89
imp 457 461
imp 377 462
all 463
= 25 112
imp 465 89
all 466
imp 467 89
* 168 225
s 469
* 470 5
* 246 225
s 472
* 473 1
s 474
= 471 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 219 482
imp 468 483
imp 464 484
imp 453 485
all 486
all 487
all 488
all 489
s 70
* 5 491
+ 492 1
* 17 493
s 494
s 69
* 496 491
= 495 497
all 498
all 499
all 500
= 59 112
imp 502 89
all 503
imp 504 89
imp 204 505
imp 377 506
all 507
= 7 112
imp 509 89
all 510
imp 511 89
* 6 127
s 513
* 514 1
* 308 17
s 516
= 515 517
imp 518 89
all 519
imp 520 89
imp 512 521
all 522
imp 523 89
all 524
imp 525 89
imp 508 526
imp 373 527
all 528
all 529
s 251
+ 442 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 246
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
* 308 1
= 544 5
imp 545 89
all 546
imp 547 89
+ 225 5
= 549 314
imp 550 89
all 551
imp 552 89
imp 553 89
imp 312 554
imp 555 89
imp 548 556
imp 321 557
all 558
all 559
all 560
all 561
all 562
= 341 112
imp 564 89
all 565
imp 566 89
= 59 127
imp 568 89
all 569
imp 570 89
imp 412 571
imp 377 572
all 573
= 5 314
imp 575 89
all 576
imp 577 89
imp 578 89
imp 312 579
imp 580 89
= 169 225
imp 582 89
all 583
imp 584 89
v n6
* 168 586
s 587
= 7 588
imp 589 89
all 590
imp 591 89
v n7
* 1 588
+ 594 5
= 593 595
imp 596 89
all 597
imp 598 89
imp 599 89
imp 592 600
imp 601 89
= 112 595
imp 603 89
all 604
imp 605 89
imp 606 89
imp 592 607
imp 608 89
imp 602 609
imp 585 610
all 611
all 612
imp 613 89
imp 581 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 412 619
imp 574 620
imp 567 621
all 622
all 623
all 624
all 625
imp 292 457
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
imp 602 650
imp 585 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 419 658
imp 377 659
all 660
all 661
all 662
all 663
+ 246 1
s 231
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
= 169 586
imp 680 89
all 681
imp 682 89
* 168 593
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
imp 699 292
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
= 224 112
imp 717 89
all 718
imp 719 89
s 133
+ 721 1
= 722 135
imp 723 89
all 724
imp 725 89
imp 108 726
imp 720 727
all 728
all 729
all 730
all 731
= 665 690
imp 733 89
all 734
imp 735 89
v n11
* 246 737
s 738
= 169 739
imp 740 89
all 741
imp 742 89
v n12
* 1 739
+ 745 17
= 744 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 743 751
imp 752 89
v n9
* 246 754
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n10
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
+ 5 17
s 771
+ 772 1
s 246
* 774 754
s 775
= 773 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 771
= 761 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
imp 770 789
imp 753 790
imp 736 791
all 792
all 793
all 794
= 224 225
imp 796 89
all 797
imp 798 89
* 223 690
s 800
= 665 801
imp 802 89
all 803
imp 804 89
* 1 801
+ 806 112
= 754 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 805 812
imp 813 89
* 223 586
s 815
= 169 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 17
= 593 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
s 223
* 830 586
s 831
= 7 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 5
= 593 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
= 1 771
imp 845 846
imp 829 847
imp 814 848
imp 799 849
imp 795 850
all 851
all 852
all 853
all 854
all 855
all 856
all 857
all 858
all 859
= 665 127
imp 861 89
all 862
imp 863 89
* 246 593
s 865
= 169 866
imp 867 89
all 868
imp 869 89
* 1 866
+ 871 17
= 690 872
imp 873 89
all 874
imp 875 89
imp 876 89
imp 870 877
imp 878 89
= 7 473
imp 880 89
all 881
imp 882 89
* 1 473
+ 884 5
= 586 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
* 774 225
s 893
= 773 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 771
= 586 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
imp 892 907
imp 879 908
imp 864 909
all 910
all 911
all 912
* 51 17
s 914
= 341 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 0
= 112 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
= 169 112
imp 929 89
all 930
imp 931 89
= 8 51
imp 933 89
all 934
imp 935 89
imp 602 936
imp 932 937
all 938
all 939
= 225 643
imp 941 89
all 942
imp 943 89
imp 944 89
imp 641 945
imp 946 89
imp 947 204
imp 468 948
all 949
all 950
imp 940 951
imp 928 952
imp 913 953
all 954
all 955
all 956
all 957
all 958
s 51
+ 960 1
* 6 225
s 962
= 961 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 51
= 586 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
imp 976 89
= 341 963
imp 978 89
all 979
imp 980 89
+ 968 0
= 586 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 977 989
imp 219 990
all 991
= 1 5
* 6 593
s 994
= 961 995
imp 996 89
all 997
imp 998 89
* 1 995
+ 1000 51
= 690 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 999 1006
imp 1007 89
imp 512 1008
all 1009
imp 993 1010
imp 1010 993
imp 1012 89
imp 1011 1013
imp 1014 89
= 341 995
imp 1016 89
all 1017
imp 1018 89
+ 1000 0
= 690 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 512 1027
all 1028
imp 191 1029
imp 1029 191
imp 1031 89
imp 1030 1032
imp 1033 89
imp 1034 89
imp 1015 1035
imp 1036 89
imp 947 1037
imp 468 1038
all 1039
all 1040
imp 992 1041
imp 940 1042
imp 928 1043
imp 913 1044
all 1045
all 1046
all 1047
all 1048
all 1049
imp 864 791
all 1051
all 1052
all 1053
* 51 586
s 1055
= 341 1056
imp 1057 89
all 1058
imp 1059 89
* 1 1056
+ 1061 0
= 593 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1060 1067
imp 1068 89
= 7 866
imp 1070 89
all 1071
imp 1072 89
+ 871 5
= 690 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 108
imp 753 1082
imp 864 1083
all 1084
all 1085
all 1086
= 113 127
imp 1088 89
all 1089
imp 1090 89
= 169 756
imp 1092 89
all 1093
imp 1094 89
+ 762 17
= 761 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 892 108
imp 1103 1104
imp 1091 1105
all 1106
all 1107
all 1108
imp 1087 1109
imp 928 1110
imp 1069 1111
imp 913 1112
imp 1054 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
+ 586 225
= 665 1124
imp 1125 89
all 1126
imp 1127 89
v n13
* 246 1129
s 1130
= 169 1131
imp 1132 89
all 1133
imp 1134 89
v n14
* 1 1131
+ 1137 17
= 1136 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1135 1143
imp 1144 89
= 7 739
imp 1146 89
all 1147
imp 1148 89
+ 745 5
= 744 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1149 1155
imp 1156 89
* 774 737
s 1158
= 773 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 771
= 744 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1157 1172
imp 1145 1173
imp 1128 1174
all 1175
all 1176
all 1177
= 665 225
imp 1179 89
all 1180
imp 1181 89
* 774 593
s 1183
= 773 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 771
= 690 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
imp 1081 1197
imp 1103 1198
imp 1182 1199
all 1200
all 1201
all 1202
* 246 690
s 1204
= 7 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 5
= 754 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
* 51 127
s 1219
= 341 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 0
= 225 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
= 169 127
imp 1234 89
all 1235
imp 1236 89
* 168 690
s 1238
= 7 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 5
= 754 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
+ 225 17
s 1253
* 1254 744
s 1255
= 7 1256
imp 1257 89
all 1258
imp 1259 89
* 1 1256
+ 1261 5
= 1129 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1260 1267
imp 1268 89
imp 1252 1269
imp 1237 1270
all 1271
all 1272
= 113 225
imp 1274 89
all 1275
imp 1276 89
+ 586 112
s 1278
* 1279 737
s 1280
= 7 1281
imp 1282 89
all 1283
imp 1284 89
* 1 1281
+ 1286 5
= 744 1287
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1285 1292
imp 1293 89
= 1 135
imp 1294 1295
imp 879 1296
imp 1277 1297
all 1298
all 1299
all 1300
imp 1273 1301
imp 1233 1302
imp 1218 1303
imp 1203 1304
imp 1178 1305
all 1306
all 1307
all 1308
all 1309
all 1310
all 1311
all 1312
all 1313
all 1314
all 1315
all 1316
imp 1317 89
imp 1123 1318
imp 1319 89
imp 1320 89
imp 1050 1321
imp 1322 89
hyp
mp 716 1324 1324
s 168
* 1326 127
s 1327
= 7 1328
imp 1329 89
all 1330
imp 1331 89
* 1 1328
+ 1333 5
= 225 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1332 1339
imp 1340 89
= 1 6
imp 263 1008
all 1343
imp 1342 1344
imp 1344 1342
imp 1346 89
imp 1345 1347
imp 1348 89
imp 263 1027
all 1350
imp 191 1351
imp 1351 191
imp 1353 89
imp 1352 1354
imp 1355 89
imp 1356 89
imp 1349 1357
imp 1358 89
imp 1341 1359
imp 932 1360
all 1361
imp 1040 1362
all 1363
= 2 17
imp 1365 89
all 1366
imp 1367 89
* 51 112
s 1369
= 7 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 5
= 127 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
= 7 0
imp 1384 89
all 1385
imp 1386 89
* 6 586
s 1388
= 961 1389
imp 1390 89
all 1391
imp 1392 89
* 1 1389
+ 1394 51
= 593 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
imp 1387 1402
all 1403
imp 191 1404
imp 1404 191
imp 1406 89
imp 1405 1407
imp 1408 89
= 341 1389
imp 1410 89
all 1411
imp 1412 89
+ 1394 0
= 593 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1413 1419
imp 1420 89
imp 1387 1421
all 1422
imp 191 1423
imp 1423 191
imp 1425 89
imp 1424 1426
imp 1427 89
imp 1428 89
imp 1409 1429
imp 1430 89
imp 1383 1431
imp 1368 1432
all 1433
ind 1040
spec 181 1 1324
= 169 0
imp 1437 89
all 1438
imp 1439 89
imp 97 186
imp 1440 1441
= 665 17
imp 1443 89
all 1444
imp 1445 89
= 665 5
imp 1447 89
all 1448
imp 1449 89
imp 108 1450
imp 1446 1451
all 1452
spec 125 193 1324
spec 1453 0 1454
spec 1442 1 1455
mp 1387 1456 1324
spec 97 1 1324
mp 97 1457 1458
mp 180 1436 1459
intro 1460
dne 1461
intro 1462
gen 1463
intro 1464
mp 1405 1324 1465
intro 1324
mp 1406 1466 1467
intro 1468
mp 1409 1324 1469
mp 1424 1324 1465
mp 1425 1471 1467
intro 1472
mp 1428 1470 1473
intro 1474
intro 1475
= 341 1370
imp 1477 89
all 1478
imp 1479 89
+ 1375 0
= 127 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1480 1486
imp 1487 89
= 169 1220
imp 1489 89
all 1490
imp 1491 89
+ 1225 17
= 225 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
= 7 1220
imp 1501 89
all 1502
imp 1503 89
+ 1225 5
= 225 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1504 1510
imp 1511 89
imp 1512 104
imp 1500 1513
* 51 225
s 1515
= 169 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 17
= 586 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
= 7 1516
imp 1530 89
all 1531
imp 1532 89
+ 1521 5
= 586 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 104
imp 1529 1542
all 1543
* 246 586
s 1545
= 169 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 17
= 593 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
= 7 1546
imp 1560 89
all 1561
imp 1562 89
+ 1551 5
= 593 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
imp 1571 104
imp 1559 1572
all 1573
all 1574
= 690 314
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 312 1580
imp 1581 89
= 690 326
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 325 1587
imp 1588 89
imp 1589 104
imp 1582 1590
all 1591
all 1592
all 1593
spec 339 112 1324
spec 1594 17 1595
spec 1575 0 1596
spec 1544 1 1597
spec 1514 0 1598
mp 1383 1599 1324
mp 1488 1600 1324
mp 191 1476 1601
intro 1602
intro 1603
gen 1604
mp 1434 1435 1605
imp 892 89
all 1607
imp 602 89
all 1609
imp 1610 89
= 690 285
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 283 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
all 1621
spec 368 127 1324
spec 1622 112 1623
spec 1611 5 1624
= 5 168
= 7 223
imp 1627 89
all 1628
imp 1629 89
* 6 690
s 1631
= 961 1632
imp 1633 89
all 1634
imp 1635 89
* 1 1632
+ 1637 51
= 754 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1636 1643
imp 1644 89
imp 1630 1645
all 1646
imp 1626 1647
imp 1647 1626
imp 1649 89
imp 1648 1650
imp 1651 89
= 5 0
= 341 1632
imp 1654 89
all 1655
imp 1656 89
+ 1637 0
= 754 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1657 1663
imp 1664 89
imp 1630 1665
all 1666
imp 1653 1667
imp 1667 1653
imp 1669 89
imp 1668 1670
imp 1671 89
imp 1672 89
imp 1652 1673
imp 1674 89
= 1 17
= 7 127
imp 1677 89
all 1678
imp 1679 89
imp 1680 1645
all 1681
imp 1676 1682
imp 1682 1676
imp 1684 89
imp 1683 1685
imp 1686 89
imp 1680 1665
all 1688
imp 191 1689
imp 1689 191
imp 1691 89
imp 1690 1692
imp 1693 89
imp 1694 89
imp 1687 1695
imp 1696 89
= 961 866
imp 1698 89
all 1699
imp 1700 89
+ 871 51
= 690 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
imp 1709 89
= 341 866
imp 1711 89
all 1712
imp 1713 89
+ 871 0
= 690 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
+ 1 0
= 5 1723
= 665 112
imp 1725 89
all 1726
imp 1727 89
spec 181 17 1324
= 665 246
imp 1730 89
all 1731
imp 1732 89
= 224 223
imp 1734 89
all 1735
imp 1736 89
= 224 5
imp 1738 89
all 1739
imp 1740 89
imp 1741 1741
imp 1737 1742
+ 226 1
= 1744 17
imp 1745 89
all 1746
imp 1747 89
= 1744 5
imp 1749 89
all 1750
imp 1751 89
imp 108 1752
imp 1748 1753
all 1754
spec 125 168 1324
spec 1755 168 1756
spec 1743 17 1757
spec 92 168 1324
mp 1733 1758 1759
+ 5 0
= 1761 1
refl 5
law 1763
subst 1676 5 1723 1324 1764
subst 1762 5 168 1324 1765
= 1 1761
add0 1
law 1768
refl 1723
law 1770
subst 1767 1723 1 1769 1771
subst 104 1723 168 1766 1772
subst 457 1 168 1773 1324
mp 1728 1760 1774
mp 1728 1729 1775
intro 1776
dne 1777
intro 1778
mp 1648 1324 1779
= 0 51
= 341 51
imp 1782 89
all 1783
imp 1784 89
= 0 1
imp 1786 89
imp 377 1787
spec 189 0 1324
spec 1788 51 1789
spec 92 51 1324
mp 1785 1790 1791
= 341 801
imp 1793 89
all 1794
imp 1795 89
+ 806 0
= 754 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
= 7 801
imp 1805 89
all 1806
imp 1807 89
+ 806 5
= 754 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 1786
imp 1804 1817
* 226 754
s 1819
= 169 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 17
= 761 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
= 7 1820
imp 1834 89
all 1835
imp 1836 89
+ 1825 5
= 761 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 104
imp 1833 1846
all 1847
* 246 761
s 1849
= 169 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 17
= 737 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
= 7 1850
imp 1864 89
all 1865
imp 1866 89
+ 1855 5
= 737 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1867 1873
imp 1874 89
imp 1875 104
imp 1863 1876
all 1877
all 1878
= 744 314
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 312 1884
imp 1885 89
= 744 326
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 325 1891
imp 1892 89
imp 1893 104
imp 1886 1894
all 1895
all 1896
all 1897
spec 339 593 1324
spec 1898 586 1899
spec 1879 17 1900
spec 1848 0 1901
spec 1818 51 1902
mp 1722 1903 1324
spec 1646 17 1324
mp 1733 1905 1759
mp 1709 1904 1906
mp 1781 1792 1907
intro 1908
dne 1909
intro 1910
mp 1649 1780 1911
intro 1912
mp 1652 1324 1913
= 1 112
imp 1915 89
= 7 225
imp 1917 89
all 1918
imp 1919 89
* 6 754
s 1921
= 341 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 0
= 761 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
imp 1920 1935
spec 1936 1 1324
spec 210 1 1324
spec 209 112 1938
spec 400 1 1324
spec 399 112 1940
mp 1630 1941 1324
mp 457 1939 1942
mp 1916 1943 1324
mp 1680 1937 1944
mp 1665 1324 1945
intro 1946
refl 1
law 1948
subst 993 1 112 1324 1949
subst 1935 112 1 1950 1324
mp 1665 1324 1951
intro 1952
mp 1916 1947 1953
intro 1954
dne 1955
intro 1956
gen 1957
intro 1958
mp 1690 1324 1324
intro 1960
intro 1961
mp 1693 1324 1962
intro 1963
dne 1964
mp 191 1965 1324
mp 1689 1959 1966
intro 1967
subst 1762 5 0 1324 1765
subst 104 1723 0 1969 1772
mp 191 1968 1970
intro 1971
mp 1668 1324 1972
= 1723 0
subst 993 1 0 1324 1949
add0 0
law 1976
subst 1974 0 1 1975 1977
subst 191 1723 5 1765 1978
intro 1979
mp 1691 1324 1324
intro 1981
intro 1982
mp 1693 1324 1983
intro 1984
dne 1985
mp 1689 1986 1324
mp 191 1980 1987
intro 1988
= 7 226
imp 1990 89
all 1991
imp 1992 89
imp 1993 1935
spec 1994 1 1324
= 128 223
imp 1996 89
all 1997
imp 1998 89
+ 225 1
= 2000 5
imp 2001 89
all 2002
imp 2003 89
imp 2004 186
imp 585 2005
spec 1453 112 1454
spec 2006 246 2007
mp 1680 2008 1324
spec 102 112 1324
mp 1999 2009 2010
mp 1630 1995 2011
intro 2012
gen 2013
mp 1689 1989 2014
intro 2015
mp 1669 1973 2016
intro 2017
mp 1672 1914 2018
intro 2019
intro 2020
= 169 894
imp 2022 89
all 2023
imp 2024 89
+ 899 17
= 586 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
= 665 593
imp 2034 89
all 2035
imp 2036 89
* 774 690
s 2038
= 773 2039
imp 2040 89
all 2041
imp 2042 89
* 1 2039
+ 2044 771
= 754 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2043 2050
imp 2051 89
imp 1218 2052
imp 1863 2053
imp 2037 2054
all 2055
all 2056
all 2057
imp 845 1767
imp 829 2059
imp 1804 2060
imp 799 2061
imp 795 2062
= 665 754
imp 2064 89
all 2065
imp 2066 89
* 246 744
s 2068
= 169 2069
imp 2070 89
all 2071
imp 2072 89
* 1 2069
+ 2074 17
= 1129 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2073 2080
imp 2081 89
* 774 761
s 2083
= 773 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 771
= 737 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
imp 1875 2097
imp 2082 2098
imp 2067 2099
all 2100
all 2101
all 2102
= 1744 586
imp 2104 89
all 2105
imp 2106 89
= 341 1820
imp 2108 89
all 2109
imp 2110 89
+ 1825 0
= 761 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
* 226 593
s 2120
= 169 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 17
= 690 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
s 226
* 2135 593
s 2136
= 7 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 5
= 690 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
imp 2150 1767
imp 2134 2151
imp 2119 2152
imp 2107 2153
imp 2103 2154
all 2155
= 665 761
imp 2157 89
all 2158
imp 2159 89
imp 2160 1174
all 2161
all 2162
all 2163
s 586
+ 2165 1
= 2166 593
imp 2167 89
all 2168
imp 2169 89
* 2165 761
s 2171
= 665 2172
imp 2173 89
all 2174
imp 2175 89
* 1 2172
+ 2177 112
= 737 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2176 2183
imp 2184 89
* 2165 690
s 2186
= 169 2187
imp 2188 89
all 2189
imp 2190 89
* 1 2187
+ 2192 17
= 754 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2191 2198
imp 2199 89
s 2165
* 2201 690
s 2202
= 7 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 5
= 754 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2216 846
imp 2200 2217
imp 2185 2218
imp 2170 2219
imp 2164 2220
all 2221
all 2222
= 665 737
imp 2224 89
all 2225
imp 2226 89
* 246 1136
s 2228
= 169 2229
imp 2230 89
all 2231
imp 2232 89
v n15
* 1 2229
+ 2235 17
= 2234 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2233 2241
imp 2242 89
= 7 2069
imp 2244 89
all 2245
imp 2246 89
+ 2074 5
= 1129 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2247 2253
imp 2254 89
* 774 744
s 2256
= 773 2257
imp 2258 89
all 2259
imp 2260 89
* 1 2257
+ 2262 771
= 1129 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2261 2268
imp 2269 89
imp 2255 2270
imp 2243 2271
imp 2227 2272
all 2273
all 2274
all 2275
= 224 690
imp 2277 89
all 2278
imp 2279 89
* 223 737
s 2281
= 665 2282
imp 2283 89
all 2284
imp 2285 89
* 1 2282
+ 2287 112
= 744 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2286 2293
imp 2294 89
* 223 754
s 2296
= 169 2297
imp 2298 89
all 2299
imp 2300 89
* 1 2297
+ 2302 17
= 761 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2301 2308
imp 2309 89
* 830 754
s 2311
= 7 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 5
= 761 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
imp 2325 846
imp 2310 2326
imp 2295 2327
imp 2280 2328
imp 2276 2329
all 2330
all 2331
all 2332
* 246 2234
s 2334
= 169 2335
imp 2336 89
all 2337
imp 2338 89
v n16
* 1 2335
+ 2341 17
= 2340 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2339 2347
imp 2348 89
= 7 1131
imp 2350 89
all 2351
imp 2352 89
+ 1137 5
= 1136 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2353 2359
imp 2360 89
* 774 1129
s 2362
= 773 2363
imp 2364 89
all 2365
imp 2366 89
* 1 2363
+ 2368 771
= 1136 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2367 2374
imp 2375 89
imp 2361 2376
imp 2349 2377
imp 736 2378
all 2379
all 2380
all 2381
* 223 744
s 2383
= 665 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 112
= 1129 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
* 223 761
s 2398
= 169 2399
imp 2400 89
all 2401
imp 2402 89
* 1 2399
+ 2404 17
= 737 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2403 2410
imp 2411 89
* 830 761
s 2413
= 7 2414
imp 2415 89
all 2416
imp 2417 89
* 1 2414
+ 2419 5
= 737 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2418 2425
imp 2426 89
imp 2427 846
imp 2412 2428
imp 2397 2429
imp 799 2430
imp 2382 2431
all 2432
all 2433
all 2434
all 2435
* 246 2340
s 2437
= 169 2438
imp 2439 89
all 2440
imp 2441 89
v n17
* 1 2438
+ 2444 17
= 2443 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2442 2450
imp 2451 89
= 2234 763
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 760 2457
imp 2458 89
= 2234 782
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 780 2464
imp 2465 89
imp 2459 2466
imp 2452 2467
imp 736 2468
all 2469
all 2470
all 2471
* 223 1129
s 2473
= 665 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 112
= 1136 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
= 744 822
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 820 2492
imp 2493 89
= 744 838
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 836 2499
imp 2500 89
imp 2501 846
imp 2494 2502
imp 2487 2503
imp 799 2504
imp 2472 2505
all 2506
all 2507
all 2508
all 2509
all 2510
* 246 2443
s 2512
= 169 2513
imp 2514 89
all 2515
imp 2516 89
v n18
* 1 2513
+ 2519 17
= 2518 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2517 2525
imp 2526 89
imp 2527 790
imp 736 2528
all 2529
all 2530
all 2531
* 223 1136
s 2533
= 665 2534
imp 2535 89
all 2536
imp 2537 89
* 1 2534
+ 2539 112
= 2234 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2538 2545
imp 2546 89
imp 2547 848
imp 799 2548
imp 2532 2549
all 2550
all 2551
all 2552
all 2553
all 2554
all 2555
v n19
= 2557 746
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 743 2562
imp 2563 89
imp 2564 790
imp 736 2565
all 2566
all 2567
all 2568
= 2340 807
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 805 2574
imp 2575 89
imp 2576 848
imp 799 2577
imp 2569 2578
all 2579
all 2580
all 2581
all 2582
all 2583
all 2584
all 2585
spec 859 593 1324
spec 2586 586 2587
spec 2556 225 2588
spec 2511 127 2589
spec 2436 112 2590
spec 2333 17 2591
spec 2223 0 2592
spec 2156 1 2593
spec 2063 5 2594
mp 2058 2595 1324
mp 864 2596 1324
mp 1722 2597 1324
mp 892 2598 1324
mp 2033 2599 1324
mp 1724 2021 2600
intro 2601
imp 1645 89
imp 2603 1665
imp 1920 2604
spec 2605 17 1324
mp 864 2606 1324
mp 1710 2607 1324
mp 1722 2602 2608
mp 1675 1324 2609
intro 2610
+ 1 51
= 5 2612
= 961 1922
imp 2614 89
all 2615
imp 2616 89
+ 1927 51
= 761 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 1920 2625
spec 2626 1 1324
mp 1680 2627 1944
mp 1645 1324 2628
intro 2629
subst 2625 112 1 1950 1324
mp 1645 1324 2631
intro 2632
mp 1916 2630 2633
intro 2634
dne 2635
intro 2636
gen 2637
intro 2638
mp 1683 1324 1324
intro 2640
intro 2641
mp 1686 1324 2642
intro 2643
dne 2644
mp 1676 2645 1324
mp 1682 2639 2646
intro 2647
+ 17 51
= 2612 2649
= 8 113
= 5 112
imp 2651 2652
spec 40 1 1324
spec 39 17 2654
spec 2653 51 2655
+ 5 51
= 2657 1
= 17 1
= 246 1
+ 51 17
+ 112 51
= 1 2662
+ 1 112
= 113 2664
spec 15 17 1324
spec 2665 51 2666
refl 2649
law 2668
subst 2663 2649 2661 2667 2669
= 2662 1
+ 17 0
s 2672
+ 112 0
s 2674
= 2675 193
add0 17
law 2677
refl 2673
law 2679
subst 2676 2672 17 2678 2680
addS 17 0
law 2682
subst 2671 2673 168 2681 2683
subst 2663 2649 168 2684 2669
subst 2660 2649 2661 2667 2685
subst 2660 2661 2649 2670 2686
subst 2659 168 2649 2687 1324
subst 1676 5 2612 1324 1764
subst 2658 5 2649 2688 2689
mp 2650 2656 2690
mp 1676 2648 2691
intro 2692
mp 1648 1324 2693
= 1 246
= 2612 246
subst 993 1 17 1324 1949
refl 168
law 2698
subst 2695 168 2661 2686 2699
subst 2671 2661 168 2700 2667
subst 2696 17 1 2697 2701
subst 2695 2612 5 2689 2702
intro 2703
mp 1684 1324 1324
intro 2705
intro 2706
mp 1686 1324 2707
intro 2708
dne 2709
mp 1682 2710 1324
mp 1676 2704 2711
intro 2712
imp 1993 2625
spec 2714 1 1324
mp 1630 2715 2011
intro 2716
gen 2717
mp 1682 2713 2718
intro 2719
mp 1649 2694 2720
intro 2721
mp 1652 1324 2722
= 341 0
imp 2724 89
all 2725
imp 2726 89
spec 181 0 1324
+ 2657 1
= 2729 0
imp 2730 89
all 2731
imp 2732 89
= 341 2657
imp 2734 89
all 2735
imp 2736 89
= 341 2649
imp 2738 89
all 2739
imp 2740 89
+ 2649 1
= 2742 5
imp 2743 89
all 2744
imp 2745 89
imp 2746 377
imp 2741 2747
imp 108 377
imp 373 2749
all 2750
spec 125 51 1324
spec 2751 2612 2752
spec 2748 0 2753
= 6 1
= 1 2657
spec 15 1 1324
spec 14 51 2757
refl 2612
law 2759
subst 2756 2612 341 2758 2760
s 1723
s 1761
= 2763 193
refl 2762
law 2765
subst 2764 1723 1 1769 2766
addS 1 0
law 2768
subst 2658 2762 193 2767 2769
subst 2756 2612 193 2770 2760
subst 2755 2612 341 2758 2771
subst 2755 341 2612 2761 2772
spec 345 1 1324
subst 377 193 2612 2773 2774
mp 2737 2754 2775
= 2612 0
imp 2658 2746
spec 110 2612 1324
spec 2778 0 2779
subst 2658 5 0 1324 2689
mp 2777 2780 2781
mp 2733 2776 2782
mp 2727 2728 2783
intro 2784
dne 2785
intro 2786
mp 1668 1324 2787
spec 1666 17 1324
mp 1733 2789 1759
mp 1722 1903 2790
mp 1709 2791 1324
mp 1781 1792 2792
intro 2793
dne 2794
intro 2795
mp 1669 2788 2796
intro 2797
mp 1672 2723 2798
intro 2799
intro 2800
= 961 801
imp 2802 89
all 2803
imp 2804 89
+ 806 51
= 754 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2805 2811
imp 2812 89
imp 845 2756
imp 829 2814
imp 2813 2815
imp 799 2816
imp 795 2817
= 961 1820
imp 2819 89
all 2820
imp 2821 89
+ 1825 51
= 761 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2822 2828
imp 2829 89
imp 2150 2756
imp 2134 2831
imp 2830 2832
imp 2107 2833
imp 2103 2834
all 2835
spec 2223 51 2592
spec 2836 1 2837
spec 2818 5 2838
mp 2058 2839 1324
mp 864 2840 1324
mp 1709 2841 1324
mp 892 2842 1324
mp 2033 2843 1324
mp 2613 2801 2844
mp 1675 1324 2845
intro 2846
mp 1710 2611 2847
intro 2848
dne 2849
intro 2850
mp 1694 1324 1324
intro 2852
intro 2853
mp 1696 1324 2854
intro 2855
dne 2856
mp 1694 2851 2857
intro 2858
mp 1687 1324 1324
intro 2860
intro 2861
mp 1696 1324 2862
intro 2863
dne 2864
mp 1687 2859 2865
intro 2866
= 128 225
imp 2868 89
all 2869
imp 2870 89
= 7 816
imp 2872 89
all 2873
imp 2874 89
+ 821 5
= 593 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
all 2626
imp 1915 2884
imp 2884 1915
imp 2886 89
imp 2885 2887
imp 2888 89
all 1936
imp 191 2890
imp 2890 191
imp 2892 89
imp 2891 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
imp 2883 2898
imp 2871 2899
spec 2900 1 1324
= 113 246
imp 2902 89
all 2903
imp 2904 89
imp 1741 635
imp 1999 2906
= 2000 17
imp 2908 89
all 2909
imp 2910 89
imp 108 2004
imp 2911 2912
all 2913
spec 125 17 1324
spec 2914 168 2915
spec 2907 112 2916
spec 102 17 1324
mp 2905 2917 2918
mp 864 2919 1324
mp 1091 2901 2920
mp 892 2921 1324
mp 1697 2867 2922
intro 2923
imp 2883 457
imp 2871 2925
= 25 586
imp 2927 89
all 2928
imp 2929 89
imp 699 204
imp 2930 2931
all 2932
* 168 754
s 2934
= 7 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 5
= 761 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
imp 2948 936
imp 683 2949
all 2950
all 2951
= 341 1516
imp 2953 89
all 2954
imp 2955 89
+ 1521 0
= 586 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2956 2962
imp 2963 89
* 168 761
s 2965
= 7 2966
imp 2967 89
all 2968
imp 2969 89
* 1 2966
+ 2971 5
= 737 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2970 2977
imp 2978 89
imp 2979 936
imp 932 2980
all 2981
all 2982
imp 1252 204
imp 468 2984
all 2985
all 2986
imp 2983 2987
imp 1069 2988
imp 1054 2989
= 737 885
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 883 2995
imp 2996 89
= 737 900
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 898 3002
imp 3003 89
imp 2997 3004
imp 2082 3005
imp 864 3006
all 3007
all 3008
all 3009
= 690 921
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 919 3015
imp 3016 89
* 168 737
s 3018
= 7 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 5
= 744 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 936
imp 932 3033
all 3034
all 3035
= 761 643
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 641 3041
imp 3042 89
imp 3043 204
imp 468 3044
all 3045
all 3046
imp 3036 3047
imp 3017 3048
imp 3010 3049
all 3050
imp 1145 908
imp 864 3052
all 3053
all 3054
all 3055
* 168 744
s 3057
= 7 3058
imp 3059 89
all 3060
imp 3061 89
* 1 3058
+ 3063 5
= 1129 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3062 3069
imp 3070 89
imp 3071 936
imp 932 3072
all 3073
all 3074
imp 3075 951
imp 928 3076
imp 3056 3077
all 3078
all 3079
= 2234 872
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 870 3085
imp 3086 89
imp 3087 908
imp 864 3088
all 3089
all 3090
all 3091
= 1136 595
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 592 3097
imp 3098 89
imp 3099 936
imp 932 3100
all 3101
all 3102
imp 3103 951
imp 928 3104
imp 3092 3105
all 3106
all 3107
all 3108
spec 958 593 1324
spec 3109 586 3110
spec 3080 225 3111
spec 3051 127 3112
spec 2990 112 3113
mp 2058 3114 1324
mp 2964 3115 1324
mp 2952 3116 1324
spec 2933 17 3117
spec 2926 1 3118
mp 1091 3119 2920
mp 892 3120 1324
mp 412 2924 3121
mp 1675 1324 3122
intro 3123
gen 3124
mp 1608 1625 3125
intro 3126
dne 3127
intro 3128
intro 3129
gen 3130
intro 3131
gen 3132
mp 1364 1606 3133
intro 3134
intro 3135
intro 3136
intro 3137
gen 3138
gen 3139
gen 3140
gen 3141
gen 3142
mp 1050 1324 3143
= 169 776
imp 3145 89
all 3146
imp 3147 89
+ 781 17
= 761 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3148 3154
imp 3155 89
= 7 894
imp 3157 89
all 3158
imp 3159 89
+ 899 5
= 586 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3160 3166
imp 3167 89
imp 3168 108
imp 3156 3169
imp 864 3170
all 3171
all 3172
imp 1108 3173
all 3174
= 2 112
imp 3176 89
all 3177
imp 3178 89
* 51 690
s 3180
= 169 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 17
= 754 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 1512 108
imp 3194 3195
imp 3179 3196
all 3197
all 3198
ind 1108
imp 2659 121
spec 110 5 1324
spec 3201 1 3202
subst 2659 0 1 1975 1324
mp 104 3203 3204
intro 3205
= 169 1056
imp 3207 89
all 3208
imp 3209 89
+ 1061 17
= 593 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3210 3216
imp 3217 89
= 7 1056
imp 3219 89
all 3220
imp 3221 89
+ 1061 5
= 593 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3222 3228
imp 3229 89
imp 3230 104
imp 3218 3231
all 3232
imp 1081 104
imp 879 3234
all 3235
all 3236
= 754 314
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 312 3242
imp 3243 89
= 754 326
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 325 3249
imp 3250 89
imp 3251 104
imp 3244 3252
all 3253
all 3254
all 3255
spec 339 127 1324
spec 3256 112 3257
spec 3237 0 3258
spec 3233 1 3259
spec 1543 0 3260
mp 1512 3261 1324
mp 1233 3262 1324
mp 191 3206 3263
intro 3264
= 341 3181
imp 3266 89
all 3267
imp 3268 89
+ 3186 0
= 754 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3269 3275
imp 3276 89
* 51 754
s 3278
= 665 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 112
= 761 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
= 7 3279
imp 3293 89
all 3294
imp 3295 89
+ 3284 5
= 761 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
imp 3304 2659
imp 3292 3305
* 51 761
s 3307
= 169 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 17
= 737 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
= 7 3308
imp 3322 89
all 3323
imp 3324 89
+ 3313 5
= 737 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
imp 3333 104
imp 3321 3334
all 3335
imp 1157 104
imp 753 3337
all 3338
all 3339
= 1129 314
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 312 3345
imp 3346 89
= 1129 326
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 325 3352
imp 3353 89
imp 3354 104
imp 3347 3355
all 3356
all 3357
all 3358
spec 339 690 1324
spec 3359 593 3360
spec 3340 0 3361
spec 3336 5 3362
spec 3306 0 3363
mp 3194 3364 1324
mp 3277 3365 1324
mp 1653 3265 3366
intro 3367
intro 3368
intro 3369
gen 3370
gen 3371
mp 3199 3200 3372
= 7 2384
imp 3374 89
all 3375
imp 3376 89
+ 2389 5
= 1129 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3377 3383
imp 3384 89
imp 3385 89
all 3386
* 168 1129
s 3388
= 7 3389
imp 3390 89
all 3391
imp 3392 89
* 1 3389
+ 3394 5
= 1136 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3393 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
= 2234 285
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 283 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
all 3415
spec 368 737 1324
spec 3416 761 3417
spec 3405 17 3418
imp 1845 89
all 3420
imp 2979 89
all 3422
imp 3423 89
= 744 285
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 283 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
all 3434
spec 368 690 1324
spec 3435 593 3436
spec 3424 112 3437
* 2165 744
s 3439
= 7 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 5
= 1129 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
imp 3453 89
all 3454
spec 3405 127 3418
= 2000 127
imp 3457 89
all 3458
imp 3459 89
s 593
* 3461 754
s 3462
= 7 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 5
= 761 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
imp 3476 89
all 3477
spec 3424 225 3437
+ 586 1
= 3480 225
imp 3481 89
all 3482
imp 3483 89
+ 5 112
= 225 3485
= 127 42
= 8 586
imp 3488 89
all 3489
imp 3490 89
= 1 586
refl 225
law 3493
subst 3492 225 3485 1324 3494
+ 112 225
+ 3496 1
= 3497 5
imp 3498 89
all 3499
imp 3500 89
= 1 225
refl 127
law 3503
subst 3502 127 42 1324 3504
= 3497 18
imp 3506 89
all 3507
imp 3508 89
imp 2004 3509
imp 117 3510
= 2000 112
imp 3512 89
all 3513
imp 3514 89
+ 1253 1
= 3516 135
imp 3517 89
all 3518
imp 3519 89
imp 108 3520
imp 3515 3521
all 3522
all 3523
spec 144 5 1324
spec 3524 1 3525
spec 142 112 3526
spec 3511 17 3527
* 3461 1129
s 3529
= 169 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 17
= 1136 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
+ 593 1
= 3544 690
imp 3545 89
all 3546
imp 3547 89
+ 690 1
= 3549 754
imp 3550 89
all 3551
imp 3552 89
s 690
* 3554 1136
s 3555
= 665 3556
imp 3557 89
all 3558
imp 3559 89
* 1 3556
+ 3561 112
= 2234 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3560 3567
imp 3568 89
* 3554 761
s 3570
= 7 3571
imp 3572 89
all 3573
imp 3574 89
* 1 3571
+ 3576 5
= 737 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
imp 3584 121
imp 3569 3585
imp 3553 3586
+ 754 1
= 3588 761
imp 3589 89
all 3590
imp 3591 89
s 754
* 3593 2234
s 3594
= 169 3595
imp 3596 89
all 3597
imp 3598 89
* 1 3595
+ 3600 17
= 2340 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3599 3606
imp 3607 89
* 3593 737
s 3609
= 7 3610
imp 3611 89
all 3612
imp 3613 89
* 1 3610
+ 3615 5
= 744 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3614 3621
imp 3622 89
imp 3623 108
imp 3608 3624
imp 3592 3625
all 3626
spec 3627 5 1324
spec 3587 1 3628
+ 3461 1
= 3630 690
imp 3631 89
all 3632
imp 3633 89
= 3544 3461
imp 3635 89
all 3636
imp 3637 89
= 3549 3554
imp 3639 89
all 3640
imp 3641 89
+ 3554 1
= 3643 5
imp 3644 89
all 3645
imp 3646 89
= 3549 5
imp 3648 89
all 3649
imp 3650 89
imp 3647 3651
imp 3642 3652
= 3588 17
imp 3654 89
all 3655
imp 3656 89
= 3588 5
imp 3658 89
all 3659
imp 3660 89
imp 108 3661
imp 3657 3662
all 3663
spec 125 586 1324
spec 3664 2165 3665
spec 3653 593 3666
spec 102 586 1324
mp 3638 3667 3668
mp 3634 3669 1324
mp 3548 3629 3670
mp 3543 3671 1324
mp 3476 3672 1324
mp 108 3528 3673
* 3461 737
s 3675
= 665 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 112
= 744 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
* 3461 2234
s 3690
= 224 3691
imp 3692 89
all 3693
imp 3694 89
* 1 3691
+ 3696 127
= 2340 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3695 3702
imp 3703 89
= 3643 754
imp 3705 89
all 3706
imp 3707 89
* 3554 2340
s 3709
= 1744 3710
imp 3711 89
all 3712
imp 3713 89
* 1 3710
+ 3715 225
= 2443 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3714 3721
imp 3722 89
* 3554 744
s 3724
= 7 3725
imp 3726 89
all 3727
imp 3728 89
* 1 3725
+ 3730 5
= 1129 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3729 3736
imp 3737 89
imp 3738 2004
imp 3723 3739
imp 3708 3740
+ 3593 1
= 3742 761
imp 3743 89
all 3744
imp 3745 89
* 3593 2443
s 3747
= 169 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 17
= 2518 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
* 3593 1129
s 3762
= 7 3763
imp 3764 89
all 3765
imp 3766 89
* 1 3763
+ 3768 5
= 1136 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3767 3774
imp 3775 89
imp 3776 108
imp 3761 3777
imp 3746 3778
all 3779
* 246 2518
s 3781
= 169 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 17
= 2557 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
= 7 2229
imp 3796 89
all 3797
imp 3798 89
+ 2235 5
= 2234 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3799 3805
imp 3806 89
imp 3807 108
imp 3795 3808
imp 2227 3809
all 3810
all 3811
spec 3812 586 1324
spec 3780 112 3813
spec 3741 17 3814
mp 3634 3815 1324
mp 3704 3816 1324
mp 3689 3817 1324
mp 132 3674 3818
subst 3501 42 127 3505 3819
subst 3491 3485 225 3495 3820
intro 3821
s 3461
* 3823 754
s 3824
= 1744 3825
imp 3826 89
all 3827
imp 3828 89
* 1 3825
+ 3830 225
= 761 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3829 3836
imp 3837 89
= 665 744
imp 3839 89
all 3840
imp 3841 89
imp 3842 2378
all 3843
all 3844
all 3845
= 224 3725
imp 3847 89
all 3848
imp 3849 89
+ 3730 127
= 1129 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3850 3856
imp 3857 89
= 169 3571
imp 3859 89
all 3860
imp 3861 89
+ 3576 17
= 737 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3862 3868
imp 3869 89
s 3554
* 3871 761
s 3872
= 7 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 5
= 737 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
= 1 3485
imp 3886 3887
imp 3870 3888
imp 3858 3889
imp 3708 3890
imp 3846 3891
= 665 1129
imp 3893 89
all 3894
imp 3895 89
* 774 1136
s 3897
= 773 3898
imp 3899 89
all 3900
imp 3901 89
* 1 3898
+ 3903 771
= 2234 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3902 3909
imp 3910 89
imp 3807 3911
imp 2452 3912
imp 3896 3913
all 3914
all 3915
all 3916
= 1744 3763
imp 3918 89
all 3919
imp 3920 89
+ 3768 225
= 1136 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3921 3927
imp 3928 89
= 169 3610
imp 3930 89
all 3931
imp 3932 89
+ 3615 17
= 744 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3933 3939
imp 3940 89
s 3593
* 3942 737
s 3943
= 7 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 5
= 744 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
+ 5 127
= 1 3958
imp 3957 3959
imp 3941 3960
imp 3929 3961
imp 3746 3962
imp 3917 3963
all 3964
= 665 1136
imp 3966 89
all 3967
imp 3968 89
= 7 2335
imp 3970 89
all 3971
imp 3972 89
+ 2341 5
= 2340 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 3973 3979
imp 3980 89
* 774 2234
s 3982
= 773 3983
imp 3984 89
all 3985
imp 3986 89
* 1 3983
+ 3988 771
= 2340 3989
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 3987 3994
imp 3995 89
imp 3981 3996
imp 2527 3997
imp 3969 3998
all 3999
all 4000
all 4001
s 761
+ 4003 1
= 4004 737
imp 4005 89
all 4006
imp 4007 89
* 4003 1136
s 4009
= 665 4010
imp 4011 89
all 4012
imp 4013 89
* 1 4010
+ 4015 112
= 2234 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4014 4021
imp 4022 89
* 4003 744
s 4024
= 169 4025
imp 4026 89
all 4027
imp 4028 89
* 1 4025
+ 4030 17
= 1129 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4029 4036
imp 4037 89
s 4003
* 4039 744
s 4040
= 7 4041
imp 4042 89
all 4043
imp 4044 89
* 1 4041
+ 4046 5
= 1129 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4045 4052
imp 4053 89
imp 4054 846
imp 4038 4055
imp 4023 4056
imp 4008 4057
imp 4002 4058
all 4059
all 4060
= 665 2234
imp 4062 89
all 4063
imp 4064 89
= 7 2438
imp 4066 89
all 4067
imp 4068 89
+ 2444 5
= 2443 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4069 4075
imp 4076 89
* 774 2340
s 4078
= 773 4079
imp 4080 89
all 4081
imp 4082 89
* 1 4079
+ 4084 771
= 2443 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4083 4090
imp 4091 89
imp 4077 4092
imp 3795 4093
imp 4065 4094
all 4095
all 4096
all 4097
= 224 744
imp 4099 89
all 4100
imp 4101 89
* 223 2234
s 4103
= 665 4104
imp 4105 89
all 4106
imp 4107 89
* 1 4104
+ 4109 112
= 2340 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4108 4115
imp 4116 89
= 169 2474
imp 4118 89
all 4119
imp 4120 89
+ 2479 17
= 1136 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4121 4127
imp 4128 89
* 830 1129
s 4130
= 7 4131
imp 4132 89
all 4133
imp 4134 89
* 1 4131
+ 4136 5
= 1136 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 4135 4142
imp 4143 89
imp 4144 846
imp 4129 4145
imp 4117 4146
imp 4102 4147
imp 4098 4148
all 4149
all 4150
all 4151
* 246 2557
s 4153
= 169 4154
imp 4155 89
all 4156
imp 4157 89
v n20
* 1 4154
+ 4160 17
= 4159 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4158 4166
imp 4167 89
= 7 2513
imp 4169 89
all 4170
imp 4171 89
+ 2519 5
= 2518 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
* 774 2443
s 4181
= 773 4182
imp 4183 89
all 4184
imp 4185 89
* 1 4182
+ 4187 771
= 2518 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 4186 4193
imp 4194 89
imp 4180 4195
imp 4168 4196
imp 736 4197
all 4198
all 4199
all 4200
* 223 2340
s 4202
= 665 4203
imp 4204 89
all 4205
imp 4206 89
* 1 4203
+ 4208 112
= 2443 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4207 4214
imp 4215 89
= 169 2534
imp 4217 89
all 4218
imp 4219 89
+ 2539 17
= 2234 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
* 830 1136
s 4229
= 7 4230
imp 4231 89
all 4232
imp 4233 89
* 1 4230
+ 4235 5
= 2234 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
imp 4243 846
imp 4228 4244
imp 4216 4245
imp 799 4246
imp 4201 4247
all 4248
all 4249
all 4250
all 4251
* 246 4159
s 4253
= 169 4254
imp 4255 89
all 4256
imp 4257 89
v n21
* 1 4254
+ 4260 17
= 4259 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4258 4266
imp 4267 89
= 2557 763
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 760 4273
imp 4274 89
= 2557 782
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 780 4280
imp 4281 89
imp 4275 4282
imp 4268 4283
imp 736 4284
all 4285
all 4286
all 4287
* 223 2443
s 4289
= 665 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 112
= 2518 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
= 2340 822
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 820 4308
imp 4309 89
= 2340 838
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 836 4315
imp 4316 89
imp 4317 846
imp 4310 4318
imp 4303 4319
imp 799 4320
imp 4288 4321
all 4322
all 4323
all 4324
all 4325
all 4326
* 246 4259
s 4328
= 169 4329
imp 4330 89
all 4331
imp 4332 89
v n22
* 1 4329
+ 4335 17
= 4334 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4333 4341
imp 4342 89
imp 4343 790
imp 736 4344
all 4345
all 4346
all 4347
* 223 2518
s 4349
= 665 4350
imp 4351 89
all 4352
imp 4353 89
* 1 4350
+ 4355 112
= 2557 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 4354 4361
imp 4362 89
imp 4363 848
imp 799 4364
imp 4348 4365
all 4366
all 4367
all 4368
all 4369
all 4370
all 4371
v n23
= 4373 746
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 743 4378
imp 4379 89
imp 4380 790
imp 736 4381
all 4382
all 4383
all 4384
= 4159 807
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 805 4390
imp 4391 89
imp 4392 848
imp 799 4393
imp 4385 4394
all 4395
all 4396
all 4397
all 4398
all 4399
all 4400
all 4401
spec 859 737 1324
spec 4402 761 4403
spec 4372 754 4404
spec 4327 690 4405
spec 4252 593 4406
spec 4152 586 4407
spec 4061 17 4408
spec 3965 1 4409
spec 3892 127 4410
mp 2276 4411 1324
mp 3634 4412 1324
mp 3689 4413 1324
mp 3476 4414 1324
mp 3838 4415 1324
mp 3487 3822 4416
intro 4417
* 3823 1129
s 4419
= 2166 4420
imp 4421 89
all 4422
imp 4423 89
* 1 4420
+ 4425 586
= 1136 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 4424 4431
imp 4432 89
imp 2227 4094
all 4434
all 4435
all 4436
imp 3842 4197
all 4438
all 4439
all 4440
* 3871 1136
s 4442
= 7 4443
imp 4444 89
all 4445
imp 4446 89
* 1 4443
+ 4448 5
= 2234 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4447 4454
imp 4455 89
+ 17 127
= 1 4457
imp 4456 4458
imp 3569 4459
imp 3723 4460
imp 3708 4461
imp 4441 4462
= 7 3782
imp 4464 89
all 4465
imp 4466 89
+ 3787 5
= 2557 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4467 4473
imp 4474 89
* 774 2518
s 4476
= 773 4477
imp 4478 89
all 4479
imp 4480 89
* 1 4477
+ 4482 771
= 2557 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4481 4488
imp 4489 89
imp 4475 4490
imp 4268 4491
imp 3896 4492
all 4493
all 4494
all 4495
= 2166 3748
imp 4497 89
all 4498
imp 4499 89
+ 3753 586
= 2518 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
* 3942 2234
s 4509
= 7 4510
imp 4511 89
all 4512
imp 4513 89
* 1 4510
+ 4515 5
= 2340 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4514 4521
imp 4522 89
+ 5 225
= 1 4524
imp 4523 4525
imp 3608 4526
imp 4508 4527
imp 3746 4528
imp 4496 4529
all 4530
= 7 4154
imp 4532 89
all 4533
imp 4534 89
+ 4160 5
= 4159 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4535 4541
imp 4542 89
* 774 2557
s 4544
= 773 4545
imp 4546 89
all 4547
imp 4548 89
* 1 4545
+ 4550 771
= 4159 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4549 4556
imp 4557 89
imp 4543 4558
imp 4343 4559
imp 3969 4560
all 4561
all 4562
all 4563
* 4003 2518
s 4565
= 665 4566
imp 4567 89
all 4568
imp 4569 89
* 1 4566
+ 4571 112
= 2557 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4570 4577
imp 4578 89
* 4003 2340
s 4580
= 169 4581
imp 4582 89
all 4583
imp 4584 89
* 1 4581
+ 4586 17
= 2443 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4585 4592
imp 4593 89
* 4039 2340
s 4595
= 7 4596
imp 4597 89
all 4598
imp 4599 89
* 1 4596
+ 4601 5
= 2443 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 4600 4607
imp 4608 89
imp 4609 846
imp 4594 4610
imp 4579 4611
imp 4008 4612
imp 4564 4613
all 4614
all 4615
* 246 4334
s 4617
= 169 4618
imp 4619 89
all 4620
imp 4621 89
* 1 4618
+ 4623 17
= 4373 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4622 4629
imp 4630 89
= 7 4254
imp 4632 89
all 4633
imp 4634 89
+ 4260 5
= 4259 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4635 4641
imp 4642 89
* 774 4159
s 4644
= 773 4645
imp 4646 89
all 4647
imp 4648 89
* 1 4645
+ 4650 771
= 4259 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4649 4656
imp 4657 89
imp 4643 4658
imp 4631 4659
imp 4065 4660
all 4661
all 4662
all 4663
* 223 2557
s 4665
= 665 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 112
= 4159 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
= 169 4290
imp 4680 89
all 4681
imp 4682 89
+ 4295 17
= 2518 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4683 4689
imp 4690 89
* 830 2443
s 4692
= 7 4693
imp 4694 89
all 4695
imp 4696 89
* 1 4693
+ 4698 5
= 2518 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4697 4704
imp 4705 89
imp 4706 846
imp 4691 4707
imp 4679 4708
imp 4102 4709
imp 4664 4710
all 4711
all 4712
all 4713
* 246 4373
s 4715
= 169 4716
imp 4717 89
all 4718
imp 4719 89
v n24
* 1 4716
+ 4722 17
= 4721 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4720 4728
imp 4729 89
= 7 4329
imp 4731 89
all 4732
imp 4733 89
+ 4335 5
= 4334 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4734 4740
imp 4741 89
* 774 4259
s 4743
= 773 4744
imp 4745 89
all 4746
imp 4747 89
* 1 4744
+ 4749 771
= 4334 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4748 4755
imp 4756 89
imp 4742 4757
imp 4730 4758
imp 736 4759
all 4760
all 4761
all 4762
* 223 4159
s 4764
= 665 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 112
= 4259 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
= 169 4350
imp 4779 89
all 4780
imp 4781 89
+ 4355 17
= 2557 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4782 4788
imp 4789 89
* 830 2518
s 4791
= 7 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 5
= 2557 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
imp 4805 846
imp 4790 4806
imp 4778 4807
imp 799 4808
imp 4763 4809
all 4810
all 4811
all 4812
all 4813
* 246 4721
s 4815
= 169 4816
imp 4817 89
all 4818
imp 4819 89
v n25
* 1 4816
+ 4822 17
= 4821 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4820 4828
imp 4829 89
= 4373 763
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 760 4835
imp 4836 89
= 4373 782
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 780 4842
imp 4843 89
imp 4837 4844
imp 4830 4845
imp 736 4846
all 4847
all 4848
all 4849
* 223 4259
s 4851
= 665 4852
imp 4853 89
all 4854
imp 4855 89
* 1 4852
+ 4857 112
= 4334 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4856 4863
imp 4864 89
= 4159 822
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 820 4870
imp 4871 89
= 4159 838
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 836 4877
imp 4878 89
imp 4879 846
imp 4872 4880
imp 4865 4881
imp 799 4882
imp 4850 4883
all 4884
all 4885
all 4886
all 4887
all 4888
* 246 4821
s 4890
= 169 4891
imp 4892 89
all 4893
imp 4894 89
v n26
* 1 4891
+ 4897 17
= 4896 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4895 4903
imp 4904 89
imp 4905 790
imp 736 4906
all 4907
all 4908
all 4909
* 223 4334
s 4911
= 665 4912
imp 4913 89
all 4914
imp 4915 89
* 1 4912
+ 4917 112
= 4373 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4916 4923
imp 4924 89
imp 4925 848
imp 799 4926
imp 4910 4927
all 4928
all 4929
all 4930
all 4931
all 4932
all 4933
v n27
= 4935 746
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 743 4940
imp 4941 89
imp 4942 790
imp 736 4943
all 4944
all 4945
all 4946
= 4721 807
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 805 4952
imp 4953 89
imp 4954 848
imp 799 4955
imp 4947 4956
all 4957
all 4958
all 4959
all 4960
all 4961
all 4962
all 4963
spec 859 2234 1324
spec 4964 1136 4965
spec 4934 1129 4966
spec 4889 744 4967
spec 4814 593 4968
spec 4714 586 4969
spec 4616 112 4970
spec 4531 5 4971
spec 4463 225 4972
mp 4437 4973 1324
mp 3634 4974 1324
mp 3704 4975 1324
mp 3543 4976 1324
mp 4433 4977 1324
mp 3486 4418 4978
mp 3484 1324 4979
intro 4980
gen 4981
mp 3478 3479 4982
intro 4983
dne 4984
mp 3460 1324 4985
intro 4986
gen 4987
mp 3455 3456 4988
intro 4989
dne 4990
mp 132 1324 4991
intro 4992
gen 4993
mp 3421 3438 4994
intro 4995
dne 4996
mp 117 1324 4997
intro 4998
gen 4999
mp 3387 3419 5000
intro 5001
dne 5002
intro 5003
intro 5004
intro 5005
gen 5006
gen 5007
intro 5008
gen 5009
mp 3175 3373 5010
intro 5011
intro 5012
intro 5013
intro 5014
intro 5015
gen 5016
gen 5017
gen 5018
gen 5019
gen 5020
gen 5021
gen 5022
gen 5023
gen 5024
mp 1123 1324 5025
= 169 1184
imp 5027 89
all 5028
imp 5029 89
+ 1189 17
= 690 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
+ 586 246
s 5039
* 5040 737
s 5041
= 7 5042
imp 5043 89
all 5044
imp 5045 89
* 1 5042
+ 5047 5
= 744 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5046 5053
imp 5054 89
imp 5055 1295
imp 5038 5056
imp 1182 5057
all 5058
all 5059
imp 1300 5060
all 5061
= 2 127
imp 5063 89
all 5064
imp 5065 89
+ 225 0
s 5067
* 5068 761
s 5069
= 7 5070
imp 5071 89
all 5072
imp 5073 89
* 1 5070
+ 5075 5
= 737 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5074 5081
imp 5082 89
= 1 18
imp 5083 5084
imp 3218 5085
imp 5066 5086
all 5087
all 5088
ind 1300
= 5 113
subst 1676 5 0 1324 1764
= 1 2674
refl 2672
law 5094
subst 5093 2672 17 2678 5095
subst 5093 17 1 2697 5096
subst 5091 0 5 5092 5097
intro 5098
* 226 761
s 5100
= 665 5101
imp 5102 89
all 5103
imp 5104 89
* 1 5101
+ 5106 112
= 737 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
= 7 5101
imp 5115 89
all 5116
imp 5117 89
+ 5106 5
= 737 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
* 2165 737
s 5127
= 169 5128
imp 5129 89
all 5130
imp 5131 89
* 1 5128
+ 5133 17
= 744 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5132 5139
imp 5140 89
= 7 5128
imp 5142 89
all 5143
imp 5144 89
+ 5133 5
= 744 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 104
imp 5141 5154
* 3461 744
s 5156
= 169 5157
imp 5158 89
all 5159
imp 5160 89
* 1 5157
+ 5162 17
= 1129 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5161 5168
imp 5169 89
= 7 5157
imp 5171 89
all 5172
imp 5173 89
+ 5162 5
= 1129 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5174 5180
imp 5181 89
imp 5182 104
imp 5170 5183
all 5184
imp 2361 104
imp 1145 5186
all 5187
all 5188
= 2234 314
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 312 5194
imp 5195 89
= 2234 326
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 325 5201
imp 5202 89
imp 5203 104
imp 5196 5204
all 5205
all 5206
all 5207
spec 339 761 1324
spec 5208 754 5209
spec 5189 127 5210
spec 5185 1 5211
spec 5155 17 5212
* 6 737
s 5214
= 169 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 17
= 744 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
+ 127 0
add0 127
law 5230
subst 5228 5229 127 5231 1324
mp 5126 5213 5232
mp 5114 5233 1324
mp 1676 5099 5234
intro 5235
* 51 593
s 5237
= 665 5238
imp 5239 89
all 5240
imp 5241 89
* 1 5238
+ 5243 112
= 690 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5242 5249
imp 5250 89
= 7 5238
imp 5252 89
all 5253
imp 5254 89
+ 5243 5
= 690 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5263 2659
imp 5251 5264
= 7 3181
imp 5266 89
all 5267
imp 5268 89
+ 3186 5
= 754 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5269 5275
imp 5276 89
imp 5277 104
imp 3194 5278
all 5279
imp 770 104
imp 1103 5281
all 5282
all 5283
= 737 314
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 312 5289
imp 5290 89
= 737 326
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 325 5296
imp 5297 89
imp 5298 104
imp 5291 5299
all 5300
all 5301
all 5302
spec 339 586 1324
spec 5303 225 5304
spec 5284 0 5305
spec 5280 5 5306
spec 5265 0 5307
mp 3218 5308 1324
mp 1069 5309 1324
mp 1653 5236 5310
intro 5311
intro 5312
intro 5313
gen 5314
gen 5315
mp 5089 5090 5316
= 7 2399
imp 5318 89
all 5319
imp 5320 89
+ 2404 5
= 737 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5321 5327
imp 5328 89
imp 5329 89
all 5330
imp 3032 89
all 5332
imp 5333 89
= 1129 285
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 283 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
all 5344
spec 368 754 1324
spec 5345 690 5346
spec 5334 17 5347
= 5 133
+ 225 112
= 17 5350
+ 754 586
s 5352
* 5353 1136
s 5354
= 7 5355
imp 5356 89
all 5357
imp 5358 89
* 1 5355
+ 5360 5
= 2234 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5359 5366
imp 5367 89
imp 5368 89
all 5369
* 168 2234
s 5371
= 7 5372
imp 5373 89
all 5374
imp 5375 89
* 1 5372
+ 5377 5
= 2340 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5376 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
+ 593 127
= 2443 285
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 283 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
all 5399
spec 368 1129 1324
spec 5400 744 5401
spec 5388 5389 5402
+ 586 127
= 112 5404
+ 586 5
= 1 5406
= 127 771
= 112 42
= 127 3544
subst 3502 127 771 1324 3504
+ 17 112
+ 593 5412
= 1 5413
= 1 127
refl 112
law 5416
subst 5415 112 42 1324 5417
= 2664 5413
subst 993 1 5406 1324 1949
+ 593 17
+ 5421 112
= 5422 1
+ 17 586
+ 5 5424
+ 586 771
= 5413 1
+ 586 17
+ 5 5428
+ 593 112
+ 17 5430
= 5431 25
+ 1 593
= 3544 5433
spec 15 586 1324
spec 5434 17 5435
refl 5429
law 5437
subst 5432 5428 5424 5436 5438
+ 593 25
+ 17 3544
= 5440 5441
+ 690 8
+ 5 3549
= 5443 5444
all 5445
spec 34 586 1324
spec 5446 5 5447
spec 5442 17 5448
subst 5427 5429 5425 5439 5449
refl 5426
law 5451
subst 5414 5426 5425 5450 5452
+ 5 586
+ 5454 17
+ 17 593
+ 5456 112
= 5457 1
+ 5456 1
= 5459 5441
+ 112 8
= 159 5461
all 5462
spec 23 5 1324
spec 5463 586 5464
spec 5460 17 5465
subst 5458 5429 5425 5439 5466
= 5422 2664
spec 5434 5 5435
+ 5406 17
refl 5470
law 5471
subst 5468 5406 5454 5469 5472
subst 5423 5455 5425 5467 5473
subst 5423 5425 5426 5453 5474
subst 5419 5406 1 5420 5475
subst 5414 42 112 5418 5476
subst 5410 771 127 5411 5477
intro 5478
s 5353
* 5480 1136
s 5481
= 224 5482
imp 5483 89
all 5484
imp 5485 89
* 1 5482
+ 5487 127
= 2234 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5486 5493
imp 5494 89
* 5353 2340
s 5496
= 665 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 112
= 2443 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
+ 5353 1
+ 754 690
= 5511 5512
imp 5513 89
all 5514
imp 5515 89
+ 744 737
= 665 5517
imp 5518 89
all 5519
imp 5520 89
imp 5521 4197
all 5522
all 5523
all 5524
+ 1129 744
= 665 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 4492
all 5531
all 5532
all 5533
+ 761 593
s 5535
+ 5536 1
+ 761 754
= 5537 5538
imp 5539 89
all 5540
imp 5541 89
* 5536 2443
s 5543
= 224 5544
imp 5545 89
all 5546
imp 5547 89
* 1 5544
+ 5549 127
= 2518 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 5548 5555
imp 5556 89
* 5536 2234
s 5558
= 169 5559
imp 5560 89
all 5561
imp 5562 89
* 1 5559
+ 5564 17
= 2340 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5563 5570
imp 5571 89
s 5536
* 5573 2234
s 5574
= 7 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 5
= 2340 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
imp 5588 3887
imp 5572 5589
imp 5557 5590
imp 5542 5591
imp 5534 5592
+ 1136 1129
= 665 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 4560
all 5599
all 5600
all 5601
+ 737 690
s 5603
+ 5604 1
+ 737 761
= 5605 5606
imp 5607 89
all 5608
imp 5609 89
* 5604 2518
s 5611
= 1744 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 225
= 2557 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
* 5604 2340
s 5626
= 169 5627
imp 5628 89
all 5629
imp 5630 89
* 1 5627
+ 5632 17
= 2443 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5631 5638
imp 5639 89
s 5604
* 5641 2340
s 5642
= 7 5643
imp 5644 89
all 5645
imp 5646 89
* 1 5643
+ 5648 5
= 2443 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5647 5654
imp 5655 89
imp 5656 3959
imp 5640 5657
imp 5625 5658
imp 5610 5659
imp 5602 5660
all 5661
+ 2234 1136
= 665 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 4660
all 5668
all 5669
all 5670
+ 744 754
s 5672
+ 5673 1
= 5674 5517
imp 5675 89
all 5676
imp 5677 89
* 5673 2557
s 5679
= 665 5680
imp 5681 89
all 5682
imp 5683 89
* 1 5680
+ 5685 112
= 4159 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5684 5691
imp 5692 89
* 5673 2443
s 5694
= 169 5695
imp 5696 89
all 5697
imp 5698 89
* 1 5695
+ 5700 17
= 2518 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 5699 5706
imp 5707 89
s 5673
* 5709 2443
s 5710
= 7 5711
imp 5712 89
all 5713
imp 5714 89
* 1 5711
+ 5716 5
= 2518 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
imp 5724 846
imp 5708 5725
imp 5693 5726
imp 5678 5727
imp 5671 5728
all 5729
all 5730
+ 2340 2234
= 665 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 4759
all 5737
all 5738
all 5739
= 224 5526
imp 5741 89
all 5742
imp 5743 89
imp 5744 4808
imp 5740 5745
all 5746
all 5747
all 5748
+ 690 225
= 7 4618
imp 5751 89
all 5752
imp 5753 89
+ 4623 5
= 4373 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
* 774 4334
s 5763
= 773 5764
imp 5765 89
all 5766
imp 5767 89
* 1 5764
+ 5769 771
= 4373 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5768 5775
imp 5776 89
imp 5762 5777
imp 4830 5778
imp 736 5779
all 5780
all 5781
all 5782
= 169 4666
imp 5784 89
all 5785
imp 5786 89
+ 4671 17
= 4159 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5787 5793
imp 5794 89
* 830 2557
s 5796
= 7 5797
imp 5798 89
all 5799
imp 5800 89
* 1 5797
+ 5802 5
= 4159 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5801 5808
imp 5809 89
imp 5810 846
imp 5795 5811
imp 4865 5812
imp 799 5813
imp 5783 5814
all 5815
all 5816
all 5817
all 5818
+ 690 593
= 4721 763
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 760 5825
imp 5826 89
= 4721 782
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 780 5832
imp 5833 89
imp 5827 5834
imp 4905 5835
imp 736 5836
all 5837
all 5838
all 5839
= 4259 822
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 820 5845
imp 5846 89
= 4259 838
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 836 5852
imp 5853 89
imp 5854 846
imp 5847 5855
imp 4925 5856
imp 799 5857
imp 5840 5858
all 5859
all 5860
all 5861
all 5862
all 5863
* 246 4896
s 5865
= 169 5866
imp 5867 89
all 5868
imp 5869 89
* 1 5866
+ 5871 17
= 4935 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5870 5877
imp 5878 89
imp 5879 790
imp 736 5880
all 5881
all 5882
all 5883
* 223 4373
s 5885
= 665 5886
imp 5887 89
all 5888
imp 5889 89
* 1 5886
+ 5891 112
= 4721 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5890 5897
imp 5898 89
imp 5899 848
imp 799 5900
imp 5884 5901
all 5902
all 5903
all 5904
all 5905
all 5906
all 5907
v n28
= 5909 746
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 743 5914
imp 5915 89
imp 5916 790
imp 736 5917
all 5918
all 5919
all 5920
= 4821 807
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 805 5926
imp 5927 89
imp 5928 848
imp 799 5929
imp 5921 5930
all 5931
all 5932
all 5933
all 5934
all 5935
all 5936
all 5937
spec 859 2340 1324
spec 5938 2234 5939
spec 5908 1136 5940
spec 5864 1129 5941
spec 5819 5820 5942
spec 5749 5750 5943
spec 5731 17 5944
spec 5662 1 5945
spec 5593 112 5946
mp 5525 5947 1324
= 7 5538
imp 5949 89
all 5950
imp 5951 89
+ 225 690
= 1 5352
+ 1 754
= 3588 5955
spec 15 690 1324
spec 5956 225 5957
refl 5750
law 5959
subst 5954 5750 5953 5958 5960
+ 593 761
s 5962
+ 5963 1
= 5964 5
imp 5965 89
all 5966
imp 5967 89
+ 593 690
= 1 5512
spec 5956 593 5957
refl 5820
law 5972
subst 5970 5820 5969 5971 5973
= 3588 754
imp 5975 89
all 5976
imp 5977 89
= 2166 690
imp 5979 89
all 5980
imp 5981 89
= 3630 754
imp 5983 89
all 5984
imp 5985 89
+ 761 1
= 5987 5
imp 5988 89
all 5989
imp 5990 89
+ 754 5
= 5964 5992
imp 5993 89
all 5994
imp 5995 89
imp 5991 5996
imp 5986 5997
= 3643 761
imp 5999 89
all 6000
imp 6001 89
+ 690 17
s 6003
+ 6004 1
+ 761 5
= 6005 6006
imp 6007 89
all 6008
imp 6009 89
imp 108 6010
imp 6002 6011
all 6012
= 3742 112
imp 6014 89
all 6015
imp 6016 89
+ 754 17
s 6018
+ 6019 1
= 6020 135
imp 6021 89
all 6022
imp 6023 89
imp 108 6024
imp 6017 6025
all 6026
all 6027
spec 731 225 1324
spec 6028 593 6029
spec 6013 690 6030
spec 5998 690 6031
mp 5982 6032 1324
spec 92 690 1324
mp 5978 6033 6034
subst 5968 5969 5820 5974 6035
subst 5952 5953 5750 5961 6036
mp 5516 5948 6037
= 665 3440
imp 6039 89
all 6040
imp 6041 89
+ 3445 112
= 1129 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6042 6048
imp 6049 89
= 7 3530
imp 6051 89
all 6052
imp 6053 89
+ 3535 5
= 1136 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
= 7 5544
imp 6063 89
all 6064
imp 6065 89
+ 5549 5
= 2518 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6066 6072
imp 6073 89
imp 6062 6074
imp 5986 6075
= 169 761
imp 6077 89
all 6078
imp 6079 89
* 168 1136
s 6081
= 7 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 5
= 2234 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
+ 737 17
s 6096
* 6097 2518
s 6098
= 7 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 5
= 2557 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
imp 6095 6112
imp 6080 6113
all 6114
spec 6115 225 1324
spec 6076 17 6116
mp 5982 6117 1324
mp 6050 6118 1324
mp 5510 6038 6119
mp 5368 6120 1324
* 6 2234
s 6122
= 1744 6123
imp 6124 89
all 6125
imp 6126 89
* 1 6123
+ 6128 225
= 2340 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 6127 6134
imp 6135 89
+ 690 226
s 5750
+ 754 2165
= 6139 1
+ 51 5953
= 1 5353
= 5353 1
+ 5953 51
+ 586 754
+ 6145 51
= 6146 1
+ 51 690
+ 225 6148
+ 586 341
+ 51 3480
= 6150 6151
+ 593 8
+ 5 3544
= 6153 6154
all 6155
spec 34 225 1324
spec 6156 51 6157
spec 6152 690 6158
+ 690 51
+ 225 6160
+ 754 51
+ 586 6162
= 6163 3480
spec 5956 51 5957
refl 6161
law 6166
subst 6164 6160 6148 6165 6167
+ 6145 1
+ 586 3588
= 6169 6170
+ 593 5
+ 6172 1
= 6173 6153
all 6174
spec 23 225 1324
spec 6175 690 6176
spec 6171 51 6177
subst 6147 6161 6149 6168 6178
subst 6147 6149 6141 6159 6179
s 5953
= 1 6146
+ 5953 0
s 6183
+ 6145 0
s 6185
= 6186 193
add0 5953
law 6188
refl 6184
law 6190
subst 6187 6183 5953 6189 6191
addS 5953 0
law 6193
subst 6147 6184 6181 6192 6194
refl 6144
law 6196
subst 6182 6144 6181 6195 6197
= 5353 193
refl 6138
law 6200
subst 6199 5750 5953 5958 6201
subst 6143 6181 6144 6198 6202
subst 6143 6144 6141 6180 6203
subst 6142 6138 6141 6204 6201
+ 51 225
+ 690 6206
+ 51 586
+ 754 6208
= 6209 1
+ 51 5750
+ 51 5352
= 6212 341
refl 6211
law 6214
subst 6213 5750 5953 5958 6215
+ 754 341
+ 51 3588
= 6217 6218
+ 761 8
+ 5 5987
= 6220 6221
all 6222
spec 34 690 1324
spec 6223 51 6224
spec 6219 225 6225
subst 6210 6211 6141 6216 6226
= 6139 3588
= 2165 1
+ 225 51
+ 1 586
= 3480 6231
spec 15 225 1324
spec 6232 51 6233
+ 586 51
= 1 6235
= 6235 1
+ 586 0
s 6238
= 6239 193
add0 225
law 6241
refl 5068
law 6243
subst 6240 5067 225 6242 6244
addS 225 0
law 6246
subst 6237 5068 226 6245 6247
refl 6230
law 6249
subst 6236 6230 226 6248 6250
subst 6229 6230 6206 6234 6251
refl 6137
law 6253
subst 6228 226 6206 6252 6254
subst 6140 6207 6141 6227 6255
subst 6140 6141 6138 6205 6256
subst 6136 6137 6138 6257 1324
mp 5495 6121 6258
mp 5409 5479 6259
intro 6260
* 2201 761
s 6262
= 1744 6263
imp 6264 89
all 6265
imp 6266 89
* 1 6263
+ 6268 225
= 737 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6267 6274
imp 6275 89
= 169 2172
imp 6277 89
all 6278
imp 6279 89
+ 2177 17
= 737 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6280 6286
imp 6287 89
imp 2227 2378
all 6289
all 6290
all 6291
imp 3842 3913
all 6293
all 6294
all 6295
= 224 3530
imp 6297 89
all 6298
imp 6299 89
+ 3535 127
= 1136 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6300 6306
imp 6307 89
* 3823 737
s 6309
= 7 6310
imp 6311 89
all 6312
imp 6313 89
* 1 6310
+ 6315 5
= 744 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6314 6321
imp 6322 89
= 1 5412
imp 6323 6324
imp 3689 6325
imp 6308 6326
imp 5986 6327
imp 6296 6328
imp 3896 3998
all 6330
all 6331
all 6332
= 1744 3556
imp 6334 89
all 6335
imp 6336 89
+ 3561 225
= 2234 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6337 6343
imp 6344 89
= 169 3725
imp 6346 89
all 6347
imp 6348 89
+ 3730 17
= 1129 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
* 3871 744
s 6358
= 7 6359
imp 6360 89
all 6361
imp 6362 89
* 1 6359
+ 6364 5
= 1129 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 6363 6370
imp 6371 89
imp 6372 3959
imp 6357 6373
imp 6345 6374
imp 6002 6375
imp 6333 6376
all 6377
imp 3969 4094
all 6379
all 6380
all 6381
= 3742 737
imp 6383 89
all 6384
imp 6385 89
= 665 3595
imp 6387 89
all 6388
imp 6389 89
+ 3600 112
= 2340 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6390 6396
imp 6397 89
= 169 3763
imp 6399 89
all 6400
imp 6401 89
+ 3768 17
= 1136 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6402 6408
imp 6409 89
* 3942 1129
s 6411
= 7 6412
imp 6413 89
all 6414
imp 6415 89
* 1 6412
+ 6417 5
= 1136 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 6416 6423
imp 6424 89
imp 6425 846
imp 6410 6426
imp 6398 6427
imp 6386 6428
imp 6382 6429
all 6430
all 6431
imp 4065 4197
all 6433
all 6434
all 6435
imp 4102 4246
imp 6436 6437
all 6438
all 6439
all 6440
imp 736 4492
all 6442
all 6443
all 6444
= 169 4104
imp 6446 89
all 6447
imp 6448 89
+ 4109 17
= 2340 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6449 6455
imp 6456 89
* 830 2234
s 6458
= 7 6459
imp 6460 89
all 6461
imp 6462 89
* 1 6459
+ 6464 5
= 2340 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
imp 6472 846
imp 6457 6473
imp 4303 6474
imp 799 6475
imp 6445 6476
all 6477
all 6478
all 6479
all 6480
= 4159 763
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 760 6486
imp 6487 89
= 4159 782
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 780 6493
imp 6494 89
imp 6488 6495
imp 4343 6496
imp 736 6497
all 6498
all 6499
all 6500
= 2443 822
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 820 6506
imp 6507 89
= 2443 838
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 836 6513
imp 6514 89
imp 6515 846
imp 6508 6516
imp 4363 6517
imp 799 6518
imp 6501 6519
all 6520
all 6521
all 6522
all 6523
all 6524
imp 4631 790
imp 736 6526
all 6527
all 6528
all 6529
imp 4679 848
imp 799 6531
imp 6530 6532
all 6533
all 6534
all 6535
all 6536
all 6537
all 6538
= 4721 746
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 743 6544
imp 6545 89
imp 6546 790
imp 736 6547
all 6548
all 6549
all 6550
= 4259 807
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 805 6556
imp 6557 89
imp 6558 848
imp 799 6559
imp 6551 6560
all 6561
all 6562
all 6563
all 6564
all 6565
all 6566
all 6567
spec 859 744 1324
spec 6568 737 6569
spec 6539 761 6570
spec 6525 754 6571
spec 6481 593 6572
spec 6441 225 6573
spec 6432 17 6574
spec 6378 5 6575
spec 6329 127 6576
mp 6292 6577 1324
mp 5982 6578 1324
mp 6050 6579 1324
mp 6288 6580 1324
mp 6276 6581 1324
mp 5408 6261 6582
intro 6583
= 3480 690
imp 6585 89
all 6586
imp 6587 89
= 3544 754
imp 6589 89
all 6590
imp 6591 89
= 7 5559
imp 6593 89
all 6594
imp 6595 89
+ 5564 5
= 2340 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6596 6602
imp 6603 89
= 1 5421
imp 6604 6605
imp 3689 6606
imp 6592 6607
= 3549 761
imp 6609 89
all 6610
imp 6611 89
= 7 5627
imp 6613 89
all 6614
imp 6615 89
+ 5632 5
= 2443 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6616 6622
imp 6623 89
+ 690 5
= 1 6625
imp 6624 6626
imp 6357 6627
imp 6612 6628
all 6629
spec 6630 5 1324
spec 6608 1 6631
= 3480 2165
imp 6633 89
all 6634
imp 6635 89
= 3630 5
imp 6637 89
all 6638
imp 6639 89
= 3544 5
imp 6641 89
all 6642
imp 6643 89
imp 6640 6644
imp 3638 6645
= 3549 17
imp 6647 89
all 6648
imp 6649 89
imp 108 3651
imp 6650 6651
all 6652
spec 125 225 1324
spec 6653 226 6654
spec 6646 593 6655
spec 102 225 1324
mp 6636 6656 6657
mp 5982 6658 1324
mp 6588 6632 6659
mp 6288 6660 1324
mp 5368 6661 1324
mp 5407 6584 6662
mp 5405 1324 6663
intro 6664
gen 6665
mp 5370 5403 6666
intro 6667
dne 6668
mp 5351 1324 6669
intro 6670
gen 6671
mp 3421 3438 6672
intro 6673
dne 6674
mp 5349 1324 6675
intro 6676
gen 6677
mp 5331 5348 6678
intro 6679
dne 6680
intro 6681
intro 6682
intro 6683
gen 6684
gen 6685
intro 6686
gen 6687
mp 5062 5317 6688
intro 6689
intro 6690
intro 6691
intro 6692
intro 6693
gen 6694
gen 6695
gen 6696
gen 6697
gen 6698
gen 6699
gen 6700
gen 6701
gen 6702
gen 6703
gen 6704
mp 1317 5026 6705
intro 6706
mp 1320 3144 6707
intro 6708
mp 1323 1325 6709
intro 6710
intro 6711
= 8 168
imp 6713 89
all 6714
imp 6715 89
imp 1341 6716
imp 932 6717
all 6718
imp 950 6719
all 6720
= 8 0
imp 6722 89
all 6723
imp 6724 89
imp 1383 6725
imp 1368 6726
all 6727
ind 950
spec 110 1 1324
spec 109 0 6730
mp 191 6731 1601
intro 6732
intro 6733
gen 6734
mp 6728 6729 6735
imp 1081 89
all 6737
imp 1252 89
all 6739
imp 6740 89
= 761 285
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 283 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
all 6751
spec 368 586 1324
spec 6752 225 6753
spec 6741 5 6754
= 25 246
imp 6756 89
all 6757
imp 6758 89
imp 2883 89
all 6760
imp 699 89
all 6762
imp 6763 89
= 754 285
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 283 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
all 6774
spec 368 225 1324
spec 6775 127 6776
spec 6764 17 6777
= 113 223
imp 6779 89
all 6780
imp 6781 89
= 17 13
= 8 226
imp 6784 89
all 6785
imp 6786 89
refl 17
law 6788
subst 1915 17 13 1324 6789
+ 5412 1
= 6791 5
imp 6792 89
all 6793
imp 6794 89
+ 127 51
= 6796 1
+ 51 112
= 1 223
= 223 1
+ 1 127
= 128 6801
spec 15 112 1324
spec 6802 51 6803
= 1 6796
s 5229
= 6806 193
add0 112
law 6808
refl 2675
law 6810
subst 6807 2674 112 6809 6811
addS 112 0
law 6813
subst 6797 2675 246 6812 6814
refl 2662
law 6816
subst 6805 2662 246 6815 6817
subst 6800 2662 6798 6804 6818
refl 246
law 6820
subst 6799 246 6798 6819 6821
subst 6797 6798 246 6822 6804
= 25 51
imp 6824 89
all 6825
imp 6826 89
= 25 225
imp 6828 89
all 6829
imp 6830 89
= 6791 549
imp 6832 89
all 6833
imp 6834 89
imp 121 6835
imp 6831 6836
= 113 586
imp 6838 89
all 6839
imp 6840 89
+ 112 17
+ 6842 1
= 6843 5406
imp 6844 89
all 6845
imp 6846 89
imp 108 6847
imp 6841 6848
all 6849
spec 144 1 1324
spec 143 112 6851
spec 6850 5 6852
spec 6837 51 6853
= 2000 586
imp 6855 89
all 6856
imp 6857 89
= 7 2121
imp 6859 89
all 6860
imp 6861 89
+ 2126 5
= 690 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6862 6868
imp 6869 89
= 8 225
imp 6871 89
all 6872
imp 6873 89
imp 6870 6874
imp 6858 6875
spec 6876 1 1324
= 2000 226
imp 6878 89
all 6879
imp 6880 89
imp 1752 2004
imp 6881 6882
= 3480 17
imp 6884 89
all 6885
imp 6886 89
= 3480 5
imp 6888 89
all 6889
imp 6890 89
imp 108 6891
imp 6887 6892
all 6893
spec 125 112 1324
spec 6894 246 6895
spec 6883 127 6896
mp 1999 6897 2010
mp 799 6898 1324
mp 2871 6877 6899
mp 2883 6900 1324
mp 457 6854 6901
= 169 801
imp 6903 89
all 6904
imp 6905 89
+ 806 17
= 754 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6906 6912
imp 6913 89
imp 1845 936
imp 2107 6915
= 169 593
imp 6917 89
all 6918
imp 6919 89
imp 6920 2980
all 6921
spec 6922 112 1324
spec 6916 5 6923
mp 799 6924 1324
mp 6914 6925 1324
mp 6827 6902 6926
subst 6795 2662 246 6823 6927
subst 6787 13 17 6790 6928
intro 6929
= 665 832
imp 6931 89
all 6932
imp 6933 89
+ 837 112
= 593 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
= 665 1820
imp 6943 89
all 6944
imp 6945 89
+ 1825 112
= 761 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6946 6952
imp 6953 89
imp 2150 846
imp 2134 6955
imp 6954 6956
imp 2107 6957
imp 2103 6958
= 224 2172
imp 6960 89
all 6961
imp 6962 89
+ 2177 127
= 737 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6963 6969
imp 6970 89
imp 2216 3887
imp 2200 6972
imp 6971 6973
imp 2170 6974
imp 2164 6975
all 6976
= 169 3463
imp 6978 89
all 6979
imp 6980 89
+ 3468 17
= 761 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6981 6987
imp 6988 89
= 7 3825
imp 6990 89
all 6991
imp 6992 89
+ 3830 5
= 761 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6993 6999
imp 7000 89
imp 7001 846
imp 6989 7002
imp 3689 7003
imp 3634 7004
imp 2276 7005
all 7006
all 7007
= 224 754
imp 7009 89
all 7010
imp 7011 89
imp 7012 2430
imp 3846 7013
all 7014
all 7015
all 7016
imp 736 3913
all 7018
all 7019
all 7020
= 169 2282
imp 7022 89
all 7023
imp 7024 89
+ 2287 17
= 744 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7025 7031
imp 7032 89
* 830 737
s 7034
= 7 7035
imp 7036 89
all 7037
imp 7038 89
* 1 7035
+ 7040 5
= 744 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7039 7046
imp 7047 89
imp 7048 846
imp 7033 7049
imp 2487 7050
imp 799 7051
imp 7021 7052
all 7053
all 7054
all 7055
all 7056
= 2340 763
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 760 7062
imp 7063 89
= 2340 782
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 780 7069
imp 7070 89
imp 7064 7071
imp 2527 7072
imp 736 7073
all 7074
all 7075
all 7076
= 1129 822
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 820 7082
imp 7083 89
= 1129 838
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 836 7089
imp 7090 89
imp 7091 846
imp 7084 7092
imp 2547 7093
imp 799 7094
imp 7077 7095
all 7096
all 7097
all 7098
all 7099
all 7100
imp 3795 790
imp 736 7102
all 7103
all 7104
all 7105
imp 4117 848
imp 799 7107
imp 7106 7108
all 7109
all 7110
all 7111
all 7112
all 7113
all 7114
= 4159 746
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 743 7120
imp 7121 89
imp 7122 790
imp 736 7123
all 7124
all 7125
all 7126
= 2443 807
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 805 7132
imp 7133 89
imp 7134 848
imp 799 7135
imp 7127 7136
all 7137
all 7138
all 7139
all 7140
all 7141
all 7142
all 7143
spec 859 690 1324
spec 7144 593 7145
spec 7115 586 7146
spec 7101 225 7147
spec 7057 127 7148
spec 7017 112 7149
spec 7008 5 7150
spec 6977 1 7151
spec 6959 17 7152
mp 795 7153 1324
mp 799 7154 1324
mp 6914 7155 1324
mp 2883 7156 1324
mp 6942 7157 1324
mp 6783 6930 7158
mp 6782 1324 7159
intro 7160
gen 7161
mp 6761 6778 7162
intro 7163
dne 7164
mp 6759 1324 7165
intro 7166
gen 7167
mp 6738 6755 7168
intro 7169
dne 7170
intro 7171
intro 7172
gen 7173
intro 7174
gen 7175
mp 6721 6736 7176
intro 7177
intro 7178
intro 7179
gen 7180
gen 7181
gen 7182
gen 7183
gen 7184
mp 959 6712 7185
intro 7186
s 5412
+ 7188 1
= 7189 832
imp 7190 89
all 7191
imp 7192 89
+ 837 5412
= 593 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7193 7199
imp 7200 89
= 169 2137
imp 7202 89
all 7203
imp 7204 89
+ 2142 17
= 690 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7205 7211
imp 7212 89
imp 2150 104
imp 7213 7214
= 169 2203
imp 7216 89
all 7217
imp 7218 89
+ 2208 17
= 754 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7219 7225
imp 7226 89
imp 2216 104
imp 7227 7228
all 7229
spec 5284 246 5305
spec 7230 1 7231
spec 7215 771 7232
mp 845 7233 1324
= 224 1820
imp 7235 89
all 7236
imp 7237 89
+ 1825 127
= 761 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7238 7244
imp 7245 89
s 3958
+ 7247 1
= 7248 2137
imp 7249 89
all 7250
imp 7251 89
+ 2142 3958
= 690 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7252 7258
imp 7259 89
imp 6870 7260
imp 7246 7261
imp 2107 7262
= 7 2187
imp 7264 89
all 7265
imp 7266 89
+ 2192 5
= 754 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7267 7273
imp 7274 89
= 773 2203
imp 7276 89
all 7277
imp 7278 89
+ 2208 771
= 754 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7279 7285
imp 7286 89
imp 7275 7287
imp 6288 7288
imp 2170 7289
all 7290
spec 794 112 1324
spec 7291 17 7292
spec 7263 5 7293
mp 799 7294 1324
mp 814 7295 1324
mp 829 7296 1324
mp 7201 7234 7297
intro 7298
intro 7299
intro 7300
intro 7301
intro 7302
gen 7303
gen 7304
gen 7305
gen 7306
gen 7307
gen 7308
gen 7309
gen 7310
gen 7311
mp 860 7187 7312
intro 7313
+ 223 17
+ 7315 1
= 7316 135
imp 7317 89
all 7318
imp 7319 89
= 722 7315
imp 7321 89
all 7322
imp 7323 89
s 5350
+ 7325 1
+ 226 112
= 7326 7327
imp 7328 89
all 7329
imp 7330 89
+ 7327 1
= 7332 5
imp 7333 89
all 7334
imp 7335 89
= 7326 5
imp 7337 89
all 7338
imp 7339 89
imp 7336 7340
imp 7331 7341
s 5404
+ 7343 1
= 7344 17
imp 7345 89
all 7346
imp 7347 89
= 7344 5
imp 7349 89
all 7350
imp 7351 89
imp 108 7352
imp 7348 7353
all 7354
+ 246 5
s 135
spec 125 7357 1324
spec 7355 7356 7358
spec 7342 25 7359
= 7357 7356
= 721 1
imp 7362 7340
spec 110 7357 1324
spec 7363 7356 7364
= 1 7315
s 128
= 224 7367
spec 11 112 1324
spec 7368 5 7369
refl 7356
law 7371
subst 7366 7356 7357 7370 7372
mp 7361 7365 7373
mp 7324 7360 7374
= 1744 127
imp 7376 89
all 7377
imp 7378 89
+ 127 5
= 7332 7380
imp 7381 89
all 7382
imp 7383 89
imp 121 7384
imp 7379 7385
= 2166 225
imp 7387 89
all 7388
imp 7389 89
+ 2165 17
+ 7391 1
= 7392 549
imp 7393 89
all 7394
imp 7395 89
imp 108 7396
imp 7390 7397
all 7398
= 3630 112
imp 7400 89
all 7401
imp 7402 89
+ 3461 17
+ 7404 1
= 7405 135
imp 7406 89
all 7407
imp 7408 89
imp 108 7409
imp 7403 7410
all 7411
all 7412
spec 144 246 1324
spec 7413 17 7414
spec 7399 5 7415
spec 7386 1 7416
mp 720 7417 1324
mp 108 7418 1324
mp 7320 7375 7419
intro 7420
intro 7421
gen 7422
gen 7423
gen 7424
gen 7425
mp 732 7314 7426
intro 7427
imp 457 416
imp 377 7429
all 7430
= 3516 5
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 7431 7436
imp 7437 89
imp 7438 89
imp 377 7439
imp 7440 89
imp 7441 89
all 7442
+ 1278 1
= 7444 5
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 419 7449
imp 7450 89
imp 7451 89
imp 377 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
spec 429 113 1324
spec 7457 5 7458
* 226 5
s 7460
= 224 7461
imp 7462 89
all 7463
imp 7464 89
* 1 7461
+ 7466 127
= 17 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 7465 7472
imp 7473 89
imp 1252 292
imp 6920 7475
all 7476
all 7477
imp 7478 89
imp 7474 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 699 650
imp 683 7488
all 7489
all 7490
imp 7491 89
all 7492
imp 6874 416
imp 377 7494
all 7495
imp 1252 650
imp 6920 7497
all 7498
all 7499
imp 7500 89
all 7501
imp 7502 89
imp 6891 7503
imp 7496 7504
imp 377 7505
imp 2948 650
imp 585 7507
all 7508
all 7509
imp 7510 89
all 7511
imp 7512 89
imp 6644 7513
imp 419 7514
imp 377 7515
all 7516
= 737 595
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 592 7522
imp 7523 89
imp 7524 650
imp 585 7525
all 7526
all 7527
imp 7528 89
all 7529
imp 7530 89
imp 3651 7531
imp 419 7532
imp 377 7533
all 7534
all 7535
spec 663 127 1324
spec 7536 112 7537
spec 7517 17 7538
spec 7506 1 7539
mp 377 7540 1324
mp 7431 7541 1324
= 2000 1253
imp 7543 89
all 7544
imp 7545 89
= 3480 1278
imp 7547 89
all 7548
imp 7549 89
imp 7448 6891
imp 7550 7551
= 3544 17
imp 7553 89
all 7554
imp 7555 89
imp 108 6644
imp 7556 7557
all 7558
spec 125 127 1324
spec 7559 7380 7560
spec 7552 1 7561
= 7380 7380
spec 7544 5 1324
refl 7380
law 7565
mp 7563 7564 7566
intro 7567
mp 7546 7562 7568
mp 7435 7569 1324
mp 2004 7542 7570
* 2165 5
s 7572
= 1744 7573
imp 7574 89
all 7575
imp 7576 89
* 1 7573
+ 7578 225
= 17 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7577 7584
imp 7585 89
= 169 690
imp 7587 89
all 7588
imp 7589 89
imp 2948 292
imp 7590 7591
all 7592
all 7593
imp 7594 89
imp 7586 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
* 226 112
s 7604
= 224 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 127
= 5 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
= 7 470
imp 7619 89
all 7620
imp 7621 89
* 1 470
+ 7623 5
= 127 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7622 7629
imp 7630 89
= 112 7624
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7622 7636
imp 7637 89
imp 7631 7638
imp 6920 7639
all 7640
all 7641
imp 7642 89
imp 7618 7643
imp 7644 89
imp 7645 89
all 7646
imp 6874 505
imp 377 7648
all 7649
imp 3491 571
imp 377 7651
all 7652
* 2165 127
s 7654
= 169 7655
imp 7656 89
all 7657
imp 7658 89
* 1 7655
+ 7660 17
= 5 7661
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
imp 7659 7666
imp 7667 89
= 225 595
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 592 7673
imp 7674 89
imp 7675 609
imp 7590 7676
all 7677
all 7678
imp 7679 89
imp 7668 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 412 7685
imp 7653 7686
imp 567 7687
imp 412 461
imp 377 7689
all 7690
= 169 473
imp 7692 89
all 7693
imp 7694 89
+ 884 17
= 5 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7695 7701
imp 7702 89
= 586 692
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 689 7708
imp 7709 89
= 112 692
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 689 7715
imp 7716 89
imp 7710 7717
imp 585 7718
all 7719
all 7720
imp 7721 89
imp 7703 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 457 7727
imp 7691 7728
imp 453 7729
all 7730
spec 625 1 1324
spec 624 5 7732
spec 7731 112 7733
spec 7688 17 7734
mp 373 7735 1324
mp 7650 7736 1324
= 7444 17
imp 7738 89
all 7739
imp 7740 89
= 113 1278
imp 7742 89
all 7743
imp 7744 89
= 128 5389
imp 7746 89
all 7747
imp 7748 89
+ 5389 1
= 7750 5
imp 7751 89
all 7752
imp 7753 89
imp 7754 635
imp 7749 7755
spec 2914 1253 2915
spec 7756 5 7757
+ 17 225
= 7759 1253
spec 7743 225 1324
spec 2665 225 2666
mp 7760 7761 7762
intro 7763
mp 7745 7758 7764
mp 7741 7765 1324
mp 117 7737 7766
* 3461 5
s 7768
= 2166 7769
imp 7770 89
all 7771
imp 7772 89
* 1 7769
+ 7774 586
= 17 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7773 7780
imp 7781 89
= 169 754
imp 7783 89
all 7784
imp 7785 89
imp 2979 292
imp 7786 7787
all 7788
all 7789
imp 7790 89
imp 7782 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
spec 7797 1 1324
imp 1252 7638
imp 6920 7801
all 7802
all 7803
imp 7804 89
imp 7618 7805
imp 7806 89
spec 7598 17 1324
mp 7618 1324 1324
= 225 1564
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 1563 7814
imp 7815 89
= 127 1564
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 1563 7821
imp 7822 89
imp 7816 7823
imp 736 7824
= 225 692
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 689 7830
imp 7831 89
imp 7710 7832
imp 7786 7833
all 7834
spec 7835 5 1324
spec 7825 1 7836
mp 6920 7837 1324
imp 770 7816
imp 736 7839
imp 2979 7710
imp 7786 7841
all 7842
spec 7843 5 1324
spec 7840 1 7844
mp 6920 7845 1324
mp 1252 7846 1324
mp 7631 7838 7847
intro 7848
intro 7849
gen 7850
gen 7851
mp 7804 7809 7852
intro 7853
mp 7807 7808 7854
intro 7855
mp 7600 7800 7856
intro 7857
intro 7858
mp 7642 1324 1324
intro 7860
intro 7861
mp 7644 1324 7862
intro 7863
dne 7864
mp 7642 7859 7865
intro 7866
intro 7809
intro 7868
mp 7644 1324 7869
intro 7870
dne 7871
mp 7618 7867 7872
intro 7873
mp 7645 7874 1324
mp 7799 1324 7875
intro 7876
gen 7877
mp 7647 7767 7878
intro 7879
dne 7880
mp 7603 1324 7881
intro 7882
gen 7883
mp 7493 7571 7884
intro 7885
dne 7886
intro 7887
mp 7435 1324 1324
intro 7889
intro 7890
mp 7437 1324 7891
intro 7892
dne 7893
mp 7435 7888 7894
intro 7895
mp 7431 1324 1324
intro 7897
intro 7898
mp 7437 1324 7899
intro 7900
dne 7901
mp 7431 7896 7902
intro 7903
mp 7438 1324 1324
intro 7905
intro 7906
mp 7440 1324 7907
intro 7908
dne 7909
mp 7438 7904 7910
intro 7911
mp 377 1324 1324
intro 7913
intro 7914
mp 7440 1324 7915
intro 7916
dne 7917
mp 377 7912 7918
intro 7919
mp 7441 7920 1324
mp 7487 1324 7921
intro 7922
gen 7923
mp 7443 7459 7924
intro 7925
dne 7926
gen 7927
gen 7928
gen 7929
gen 7930
mp 716 7428 7931
intro 7932
imp 699 7638
imp 1237 7934
all 7935
all 7936
imp 7937 89
all 7938
imp 7939 89
imp 412 7940
all 7941
= 25 17
imp 7943 89
all 7944
imp 7945 89
spec 7941 5 1324
spec 92 5 1324
mp 7946 7947 7948
intro 7949
= 169 223
imp 7951 89
all 7952
imp 7953 89
imp 7954 7934
all 7955
all 7956
imp 7957 89
all 7958
imp 7959 89
imp 512 7960
imp 7941 7961
all 7962
imp 1440 651
all 7964
all 7965
imp 7966 89
all 7967
imp 7968 89
imp 1368 7969
ind 7941
= 586 7624
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7622 7976
imp 7977 89
= 0 285
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 283 7983
imp 7984 89
imp 7978 7985
imp 1440 7986
all 7987
all 7988
spec 7967 0 1324
= 169 17
imp 7991 89
all 7992
imp 7993 89
spec 181 5 1324
= 665 0
imp 7996 89
all 7997
imp 7998 89
imp 97 1450
imp 7999 8000
= 224 17
imp 8002 89
all 8003
imp 8004 89
imp 108 1741
imp 8005 8006
all 8007
spec 125 6 1324
spec 8008 0 8009
spec 8001 5 8010
mp 1440 8011 1324
spec 97 5 1324
mp 1368 8012 8013
mp 7994 7995 8014
intro 8015
dne 8016
intro 8017
intro 8018
gen 8019
gen 8020
mp 7989 7990 8021
intro 8022
intro 8023
mp 7970 7971 8024
mp 412 1324 1324
= 169 226
imp 8027 89
all 8028
imp 8029 89
imp 1252 609
imp 8030 8031
all 8032
all 8033
imp 8034 89
all 8035
imp 8036 89
imp 1571 89
all 8038
spec 6764 5 6777
= 169 2165
imp 8041 89
all 8042
imp 8043 89
imp 2948 7717
imp 8044 8045
all 8046
all 8047
imp 8048 89
all 8049
imp 8050 89
* 223 225
s 8052
= 169 8053
imp 8054 89
all 8055
imp 8056 89
* 1 8053
+ 8058 17
= 5 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 8057 8064
imp 8065 89
imp 7832 7717
imp 683 8067
all 8068
all 8069
imp 8070 89
imp 8066 8071
imp 8072 89
imp 8073 89
all 8074
= 341 225
imp 8076 89
all 8077
imp 8078 89
= 59 586
imp 8080 89
all 8081
imp 8082 89
imp 6874 8083
imp 377 8084
all 8085
* 226 586
s 8087
= 169 8088
imp 8089 89
all 8090
imp 8091 89
* 1 8088
+ 8093 17
= 5 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8092 8099
imp 8100 89
= 586 1245
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 1243 8106
imp 8107 89
= 112 1245
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 1243 8113
imp 8114 89
imp 8108 8115
imp 6920 8116
all 8117
all 8118
imp 8119 89
imp 8101 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 6874 8125
imp 8086 8126
imp 8079 8127
= 341 586
imp 8129 89
all 8130
imp 8131 89
= 59 593
imp 8133 89
all 8134
imp 8135 89
imp 412 8136
imp 377 8137
all 8138
= 5 872
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 870 8144
imp 8145 89
= 593 2941
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 2939 8151
imp 8152 89
= 112 2941
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 2939 8158
imp 8159 89
imp 8153 8160
imp 585 8161
all 8162
all 8163
imp 8164 89
imp 8146 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 3491 8170
imp 8139 8171
imp 8132 8172
all 8173
= 690 595
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 592 8179
imp 8180 89
imp 8181 609
imp 585 8182
all 8183
all 8184
imp 8185 89
imp 581 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 412 8191
imp 574 8192
imp 567 8193
all 8194
all 8195
spec 625 5 1324
spec 8196 112 8197
spec 8174 17 8198
spec 8128 1 8199
mp 453 8200 1324
= 8 593
imp 8202 89
all 8203
imp 8204 89
imp 8205 8083
imp 377 8206
spec 8207 1 1324
mp 377 8208 1324
= 128 586
imp 8210 89
all 8211
imp 8212 89
imp 2004 108
imp 6831 8214
spec 125 1 1324
spec 124 112 8216
spec 8215 225 8217
mp 457 8218 1324
mp 8213 8219 1324
mp 3491 8209 8220
intro 8221
intro 8222
gen 8223
mp 464 8201 8224
= 3544 127
imp 8226 89
all 8227
imp 8228 89
= 25 690
imp 8230 89
all 8231
imp 8232 89
imp 3651 108
imp 8233 8234
spec 124 586 8216
spec 8235 112 8236
* 223 593
s 8238
= 7 8239
imp 8240 89
all 8241
imp 8242 89
* 1 8239
+ 8244 5
= 690 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8243 8250
imp 8251 89
= 8 690
imp 8253 89
all 8254
imp 8255 89
imp 8252 8256
= 8 754
imp 8258 89
all 8259
imp 8260 89
imp 1252 8261
all 8262
= 8 761
imp 8264 89
all 8265
imp 8266 89
imp 6748 8267
all 8268
all 8269
spec 630 586 1324
spec 8270 225 8271
spec 8263 17 8272
spec 8257 1 8273
mp 1571 8274 1324
mp 8205 8237 8275
mp 8229 8276 1324
mp 457 8225 8277
= 169 3461
imp 8279 89
all 8280
imp 8281 89
imp 2979 8115
imp 8282 8283
all 8284
all 8285
imp 8286 89
all 8287
imp 8288 89
spec 8287 1 1324
= 5 225
imp 8291 89
= 586 1211
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 1209 8297
imp 8298 89
= 127 1211
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 1209 8304
imp 8305 89
imp 8299 8306
imp 2037 8307
= 225 2941
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 2939 8313
imp 8314 89
imp 8153 8315
imp 7590 8316
all 8317
spec 8318 5 1324
spec 8308 1 8319
mp 683 8320 1324
imp 1875 8299
imp 2037 8322
imp 3032 8153
imp 7590 8324
all 8325
spec 8326 5 1324
spec 8323 1 8327
mp 683 8328 1324
mp 2948 8329 1324
mp 7832 8321 8330
intro 8331
imp 2659 89
imp 8333 1450
imp 121 8334
spec 210 5 1324
spec 8335 225 8336
= 665 6
imp 8338 89
all 8339
imp 8340 89
imp 8341 121
spec 400 5 1324
spec 8342 225 8343
mp 8044 8344 1324
mp 2930 8337 8345
mp 8292 8346 1324
mp 683 8332 8347
mp 7717 1324 8348
intro 8349
= 169 1632
imp 8351 89
all 8352
imp 8353 89
+ 1637 17
= 127 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8354 8360
imp 8361 89
subst 1676 5 225 1324 1764
* 2165 754
s 8364
= 7 8365
imp 8366 89
all 8367
imp 8368 89
* 1 8365
+ 8370 5
= 761 8371
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 8369 8376
imp 8377 89
* 3461 690
s 8379
= 7 8380
imp 8381 89
all 8382
imp 8383 89
* 1 8380
+ 8385 5
= 127 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
imp 8384 8391
imp 8392 89
= 224 8365
imp 8394 89
all 8395
imp 8396 89
+ 8370 127
= 761 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 8397 8403
imp 8404 89
* 3461 761
s 8406
= 1744 8407
imp 8408 89
all 8409
imp 8410 89
* 1 8407
+ 8412 225
= 737 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8411 8418
imp 8419 89
= 7 8407
imp 8421 89
all 8422
imp 8423 89
+ 8412 5
= 737 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8424 8430
imp 8431 89
= 127 1
imp 8432 8433
imp 8420 8434
* 3554 737
s 8436
= 169 8437
imp 8438 89
all 8439
imp 8440 89
* 1 8437
+ 8442 17
= 744 8443
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 8441 8448
imp 8449 89
= 7 8437
imp 8451 89
all 8452
imp 8453 89
+ 8442 5
= 744 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8454 8460
imp 8461 89
imp 8462 104
imp 8450 8463
all 8464
imp 2255 104
imp 2082 8466
all 8467
all 8468
= 1136 314
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 312 8474
imp 8475 89
= 1136 326
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 325 8481
imp 8482 89
imp 8483 104
imp 8476 8484
all 8485
all 8486
all 8487
spec 339 754 1324
spec 8488 690 8489
spec 8469 225 8490
spec 8465 112 8491
spec 8435 1 8492
mp 8405 8493 1324
mp 8378 8494 1324
subst 8393 112 1 8495 1324
intro 8496
* 6 761
s 8498
= 169 8499
imp 8500 89
all 8501
imp 8502 89
* 1 8499
+ 8504 17
= 737 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8503 8510
imp 8511 89
subst 3492 225 5 8363 3494
subst 8512 5 225 8513 1324
mp 8378 8497 8514
subst 8362 225 5 8363 8515
mp 7717 1324 8516
intro 8517
mp 8292 8350 8518
intro 8519
dne 8520
intro 8521
intro 8522
gen 8523
gen 8524
mp 8048 8290 8525
intro 8526
intro 8527
mp 8070 1324 1324
intro 8529
intro 8530
mp 8072 1324 8531
intro 8532
dne 8533
mp 8070 8528 8534
intro 8535
mp 8066 1324 1324
intro 8537
intro 8538
mp 8072 1324 8539
intro 8540
dne 8541
mp 8066 8536 8542
intro 8543
mp 8073 8544 1324
mp 8289 1324 8545
intro 8546
gen 8547
mp 8075 8278 8548
intro 8549
dne 8550
mp 8051 1324 8551
intro 8552
gen 8553
mp 8039 8040 8554
intro 8555
dne 8556
mp 8037 1324 8557
intro 8558
gen 8559
mp 7939 8026 8560
intro 8561
dne 8562
intro 8563
= 25 168
imp 8565 89
all 8566
imp 8567 89
imp 186 108
imp 8568 8569
spec 124 193 8216
spec 8570 17 8571
spec 102 1 1324
mp 102 8572 8573
mp 512 8574 1324
mp 412 8564 8575
intro 8576
intro 8577
gen 8578
mp 7963 8025 8579
mp 7942 7950 8580
intro 8581
intro 8582
intro 8583
gen 8584
gen 8585
gen 8586
gen 8587
mp 664 7933 8588
intro 8589
mp 289 1324 1324
intro 8591
intro 8592
mp 291 1324 8593
intro 8594
dne 8595
+ 5 284
= 8597 127
spec 6829 284 1324
* 5 308
+ 17 8600
= 8601 1
subst 3502 127 285 1324 3504
= 25 42
spec 15 5 1324
spec 8604 284 8605
subst 8602 285 127 8603 8606
mp 8598 8599 8607
intro 8608
mp 6831 1324 8609
intro 8610
gen 8611
mp 288 8596 8612
intro 8613
dne 8614
intro 8615
gen 8616
gen 8617
gen 8618
gen 8619
mp 631 8590 8620
intro 8621
* 963 1
* 8053 17
s 8624
= 8623 8625
imp 8626 89
all 8627
imp 8628 89
imp 1680 8629
all 8630
imp 8631 89
all 8632
imp 204 461
imp 377 8634
all 8635
* 1389 1
* 1546 17
s 8638
= 8637 8639
imp 8640 89
all 8641
imp 8642 89
imp 512 8643
all 8644
imp 8645 89
all 8646
imp 8647 89
imp 8636 8648
imp 453 8649
spec 529 17 1324
spec 8650 5 8651
mp 567 8652 1324
mp 574 8653 1324
= 665 8053
imp 8655 89
all 8656
imp 8657 89
+ 8058 112
= 5 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 8658 8664
imp 8665 89
imp 699 7717
imp 683 8667
all 8668
all 8669
imp 8670 89
imp 8666 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
* 308 5
s 8677
* 307 225
+ 8679 17
* 8678 8680
+ 225 8681
= 8682 314
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 312 8687
imp 8688 89
* 8088 112
s 8690
* 8087 593
+ 8692 127
* 8691 8693
+ 593 8694
= 8695 595
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 592 8700
imp 8701 89
imp 602 8702
imp 585 8703
all 8704
all 8705
imp 8706 89
imp 8689 8707
imp 8708 89
s 293
* 278 127
+ 8711 5
* 8710 8712
+ 127 8713
spec 8674 8714 1324
= 25 307
imp 8716 89
all 8717
imp 8718 89
imp 121 8341
spec 175 5 1324
spec 8720 278 8721
= 128 307
imp 8723 89
all 8724
imp 8725 89
= 25 127
imp 8727 89
all 8728
imp 8729 89
imp 2004 121
imp 1277 8731
= 128 17
imp 8733 89
all 8734
imp 8735 89
imp 108 635
imp 8736 8737
all 8738
spec 125 5 1324
spec 8739 112 8740
spec 8732 278 8741
mp 8730 8742 1324
+ 1219 1
= 8744 307
imp 8745 89
all 8746
imp 8747 89
= 128 1219
imp 8749 89
all 8750
imp 8751 89
= 2000 1515
imp 8753 89
all 8754
imp 8755 89
+ 1515 1
= 8757 5
imp 8758 89
all 8759
imp 8760 89
imp 8761 2004
imp 8756 8762
spec 6894 1369 6895
spec 8763 278 8764
= 112 1369
imp 8433 2004
spec 110 112 1324
spec 8767 1369 8768
= 1 1219
spec 56 112 1324
refl 1369
law 8772
subst 8770 1369 112 8771 8773
mp 8766 8769 8774
mp 8752 8765 8775
= 128 127
imp 8777 89
all 8778
imp 8779 89
= 341 246
imp 8781 89
all 8782
imp 8783 89
= 341 223
imp 8785 89
all 8786
imp 8787 89
= 8757 231
imp 8789 89
all 8790
imp 8791 89
imp 2004 8792
imp 8788 8793
= 341 226
imp 8795 89
all 8796
imp 8797 89
+ 914 1
= 8799 7460
imp 8800 89
all 8801
imp 8802 89
imp 108 8803
imp 8798 8804
all 8805
= 8799 148
imp 8807 89
all 8808
imp 8809 89
imp 108 8810
imp 567 8811
all 8812
all 8813
spec 157 51 1324
spec 8814 168 8815
spec 8806 112 8816
spec 8794 112 8817
spec 345 17 1324
mp 8784 8818 8819
spec 92 112 1324
mp 8780 8820 8821
mp 8748 8776 8822
mp 8726 8743 8823
mp 8719 8722 8824
mp 312 1324 8825
* 1 8712
+ 8827 127
* 8828 279
+ 8829 5
= 8714 8830
spec 8684 8828 1324
s 544
* 8833 8680
+ 225 8834
* 1 8680
+ 8836 225
* 8837 308
+ 8838 17
= 8835 8839
* 8053 1
s 8841
* 8052 586
+ 8843 5
* 8842 8844
+ 586 8845
* 1 8844
+ 8847 586
* 8848 8053
+ 8849 5
= 8846 8850
all 8851
* 8088 1
s 8853
* 8087 17
+ 8855 5
* 8854 8856
+ 17 8857
* 1 8856
+ 8859 17
* 8860 8088
+ 8861 5
= 8858 8862
all 8863
all 8864
spec 542 278 1324
spec 8865 127 8866
spec 8852 5 8867
spec 8840 1 8868
mp 8831 8832 8869
intro 8870
mp 8686 8826 8871
intro 8872
mp 8689 1324 8873
* 588 1
= 8875 8694
imp 8876 89
all 8877
imp 8878 89
* 866 1
= 8880 5
imp 8881 89
all 8882
imp 8883 89
= 6625 872
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 870 8889
imp 8890 89
imp 8884 8891
imp 879 8892
+ 8843 112
* 8625 8894
* 801 1
= 8896 5
imp 8897 89
all 8898
imp 8899 89
= 5992 6907
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 6906 8905
imp 8906 89
imp 8900 8907
imp 6914 8908
all 8909
* 756 1
= 8911 5
imp 8912 89
all 8913
imp 8914 89
= 6006 1096
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 1095 8920
imp 8921 89
imp 8915 8922
imp 1103 8923
all 8924
all 8925
+ 737 5
= 8927 314
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 312 8932
imp 8933 89
imp 548 8934
imp 5291 8935
all 8936
all 8937
all 8938
spec 562 586 1324
spec 8939 225 8940
spec 8926 5 8941
spec 8910 1 8942
spec 8893 8895 8943
mp 602 8944 1324
= 8875 8691
imp 8946 89
all 8947
imp 8948 89
* 2165 593
s 8950
* 8951 127
s 8952
= 8880 8953
imp 8954 89
all 8955
imp 8956 89
* 8953 5
= 8880 8958
imp 8959 89
all 8960
imp 8961 89
imp 8957 8962
= 8896 17
imp 8964 89
all 8965
imp 8966 89
= 8896 69
imp 8968 89
all 8969
imp 8970 89
imp 8967 8971
all 8972
spec 397 963 1324
spec 8973 8625 8974
spec 8963 8894 8975
= 7 586
imp 8977 89
all 8978
imp 8979 89
* 995 1
= 8981 8953
imp 8982 89
all 8983
imp 8984 89
imp 8980 8985
spec 8986 5 1324
mp 585 8987 1324
mp 8949 8976 8988
mp 8879 8945 8989
intro 8990
intro 8991
gen 8992
gen 8993
mp 8706 8874 8994
intro 8995
mp 8709 8715 8996
intro 8997
mp 8676 1324 8998
intro 8999
gen 9000
mp 8633 8654 9001
intro 9002
dne 9003
intro 9004
intro 9005
intro 9006
gen 9007
gen 9008
gen 9009
gen 9010
mp 626 8622 9011
intro 9012
mp 312 1324 1324
intro 9014
intro 9015
mp 320 1324 9016
intro 9017
dne 9018
mp 312 1324 9019
mp 318 1324 1324
intro 9021
intro 9022
mp 320 1324 9023
intro 9024
dne 9025
= 5428 8659
imp 9027 89
all 9028
imp 9029 89
= 8841 17
imp 9031 89
all 9032
+ 8093 127
= 5430 9034
imp 9035 89
all 9036
imp 9037 89
* 8 8053
+ 9039 112
= 5428 9040
spec 9036 8 1324
* 18 8088
+ 9043 127
= 2664 9044
* 5 8053
+ 9046 112
= 1 593
refl 586
law 9049
subst 9048 586 9047 1324 9050
* 17 8088
+ 9052 127
+ 9053 1
= 9054 9044
* 8088 5
= 1 9056
refl 8841
law 9058
subst 9057 8841 17 1324 9059
subst 1915 17 8841 9060 6789
+ 9053 9056
= 9062 1
* 127 225
* 1 9064
* 1 225
* 5 9064
* 5 225
+ 9068 112
+ 9067 9069
+ 5 9070
+ 9066 9071
+ 9065 9072
+ 1 9073
= 1 9044
= 9044 1
+ 9067 9068
+ 5 9077
+ 9066 9078
+ 9065 9079
+ 1 9080
+ 9081 112
* 225 586
* 5 9083
* 5 586
* 17 9083
* 17 586
+ 9086 9087
+ 17 9088
+ 9085 9089
+ 9084 9090
+ 5 9091
+ 9092 127
= 9093 1
+ 9080 112
+ 1 9095
+ 9091 127
+ 5 9097
= 9098 8
= 9097 1
+ 9079 112
+ 9065 9101
+ 9090 127
+ 9084 9103
+ 9084 1
= 9104 9105
= 9103 1
+ 9078 112
+ 9066 9108
+ 9089 127
+ 9085 9110
+ 9085 1
= 9111 9112
= 9110 1
+ 9077 112
+ 5 9115
+ 9088 127
+ 17 9117
= 9118 25
+ 9088 1
+ 9087 1
+ 9086 9121
= 9120 9122
* 586 593
* 112 9124
+ 9125 5
+ 9126 1
+ 9125 8
= 9127 9128
all 9129
spec 23 9067 1324
spec 9130 9068 9131
spec 9123 112 9132
refl 9116
law 9134
subst 9119 9115 9070 9133 9135
+ 9089 1
+ 17 9120
= 9137 9138
spec 5463 9077 5464
spec 9139 112 9140
subst 9114 9116 9071 9136 9141
refl 9109
law 9143
subst 9113 9108 9071 9142 9144
+ 9090 1
+ 9085 9137
= 9146 9147
* 17 593
+ 9149 5
+ 9150 1
+ 9149 8
= 9151 9152
all 9153
spec 23 9066 1324
spec 9154 9078 9155
spec 9148 112 9156
subst 9107 9109 9072 9145 9157
refl 9102
law 9159
subst 9106 9101 9072 9158 9160
+ 9091 1
+ 9084 9146
= 9162 9163
* 17 9124
+ 9165 5
+ 9166 1
+ 9165 8
= 9167 9168
all 9169
spec 23 9065 1324
spec 9170 9079 9171
spec 9164 112 9172
subst 9100 9102 9073 9161 9173
refl 9096
law 9175
subst 9099 9095 9073 9174 9176
+ 9092 1
+ 5 9162
= 9178 9179
spec 23 1 1324
spec 22 9080 9181
spec 9180 112 9182
subst 9094 9096 9074 9177 9183
= 9044 6801
= 9043 1
+ 9064 225
+ 51 9187
* 13 9188
+ 9083 586
+ 51 9190
* 771 9191
= 9192 1
+ 9065 9066
+ 1 9194
+ 9195 9078
+ 9084 9085
+ 5 9197
+ 9198 9089
= 9199 1
+ 9194 9078
+ 1 9201
+ 9197 9089
+ 5 9203
= 9204 8
+ 9197 1
+ 9084 9112
= 9206 9207
spec 9170 9066 9171
spec 9208 9078 9209
refl 9202
law 9211
subst 9205 9201 9080 9210 9212
+ 9198 1
+ 5 9206
= 9214 9215
spec 22 9194 9181
spec 9216 9078 9217
subst 9200 9202 9081 9213 9218
* 1 9188
* 5 9188
+ 9220 9221
* 5 9191
* 17 9191
+ 9223 9224
= 9225 1
+ 9195 9221
+ 9198 9224
= 9228 9214
= 9224 1
* 5 51
* 5 9187
+ 9231 9232
* 17 51
* 17 9190
+ 9234 9235
= 9236 1
+ 5 9232
+ 17 9235
= 9239 25
+ 9083 1
* 17 9241
+ 9086 70
= 9242 9243
* 112 8
+ 148 386
= 9245 9246
all 9247
spec 74 5 1324
spec 9248 9064 9249
spec 9244 225 9250
refl 9238
law 9252
subst 9240 9232 9077 9251 9253
+ 1 9235
= 9236 9255
spec 53 5 1324
refl 9233
law 9258
subst 9256 9231 5 9257 9259
subst 9237 9238 9078 9254 9260
* 17 341
+ 9234 70
= 9262 9263
spec 9248 51 9249
spec 9264 9187 9265
subst 9230 9233 9078 9261 9266
refl 9227
law 9268
subst 9229 9221 9078 9267 9269
+ 1 9224
= 9225 9271
= 9223 1
* 1 9187
+ 52 9274
* 5 9190
+ 9231 9276
= 9277 1
+ 1 9274
+ 5 9276
= 9280 8
* 5 9241
+ 9084 59
= 9282 9283
spec 74 1 1324
spec 73 9064 9285
spec 9284 225 9286
refl 9279
law 9288
subst 9281 9274 9194 9287 9289
+ 1 9276
= 9277 9291
spec 53 1 1324
refl 9275
law 9294
subst 9292 52 1 9293 9295
subst 9278 9279 9195 9290 9296
* 5 341
+ 9231 59
= 9298 9299
spec 73 51 9285
spec 9300 9187 9301
subst 9273 9275 9195 9297 9302
refl 9222
law 9304
subst 9272 9220 9195 9303 9305
subst 9226 9227 9196 9270 9306
* 771 1
+ 59 70
= 9308 9309
spec 80 1 1324
spec 79 5 9311
spec 9310 9188 9312
subst 9193 9222 9196 9307 9313
subst 9193 9196 9081 9219 9314
* 13 8053
* 771 8088
= 9317 9308
= 8088 1
+ 9187 51
+ 9190 51
= 9321 1
+ 9064 6206
+ 9083 341
+ 51 9241
= 9324 9325
+ 9124 8
+ 9124 1
+ 5 9328
= 9327 9329
all 9330
spec 34 9064 1324
spec 9331 51 9332
spec 9326 225 9333
+ 9064 6230
+ 9083 6235
= 9336 9241
refl 9335
law 9338
subst 9337 6230 6206 6234 9339
+ 9190 1
+ 9083 3480
= 9341 9342
+ 9124 5
+ 9344 1
= 9345 9327
all 9346
spec 23 9064 1324
spec 9347 225 9348
spec 9343 51 9349
subst 9322 9335 9323 9340 9350
subst 9322 9323 9188 9334 9351
s 9187
= 1 9321
+ 9187 0
s 9355
+ 9190 0
s 9357
= 9358 193
add0 9187
law 9360
refl 9356
law 9362
subst 9359 9355 9187 9361 9363
addS 9187 0
law 9365
subst 9322 9356 9353 9364 9366
refl 9320
law 9368
subst 9354 9320 9353 9367 9369
= 8088 193
= 8087 1
+ 51 127
* 9373 225
* 6206 586
= 9375 1
+ 225 9064
spec 6232 9064 6233
+ 1515 9064
+ 1055 9083
+ 1 9083
= 9380 9381
spec 56 225 1324
refl 9379
law 9384
subst 9382 1515 225 9383 9385
* 6206 1
* 225 1
+ 55 9388
= 9387 9389
+ 51 5
* 9391 1
+ 55 59
= 9392 9393
all 9394
spec 80 51 1324
spec 9395 127 9396
spec 9390 225 9397
subst 9376 9379 9377 9386 9398
subst 9376 9377 9187 9378 9399
* 1 586
= 8087 9401
= 226 1
+ 1 225
= 2000 9404
spec 15 127 1324
spec 9405 51 9406
= 1 6230
= 6230 1
= 5068 193
refl 6806
law 9411
subst 9410 5229 127 5231 9412
addS 127 0
law 9414
subst 9409 6806 223 9413 9415
refl 6796
law 9417
subst 9408 6796 223 9416 9418
subst 9403 6796 9373 9407 9419
refl 8052
law 9421
subst 9402 223 9373 9420 9422
subst 9372 9374 9187 9400 9423
refl 8053
law 9425
subst 9371 8052 9187 9424 9426
subst 9319 9353 9320 9370 9427
subst 9319 9320 9188 9352 9428
refl 9316
law 9430
subst 9318 8053 9188 9429 9431
= 9043 8093
spec 8604 1 8605
refl 9039
law 9435
subst 9433 8 13 9434 9436
subst 9186 9316 9189 9432 9437
subst 9186 9189 9081 9315 9438
refl 9040
law 9440
subst 9185 9039 9081 9439 9441
subst 9076 9082 9074 9184 9442
subst 9075 9040 9074 9443 9441
+ 9071 9195
+ 9087 127
+ 9086 9446
+ 17 9447
+ 9448 9198
= 9449 1
+ 9066 9070
+ 9065 9451
+ 1 9452
+ 5 9453
+ 9085 9447
+ 9084 9455
+ 5 9456
+ 17 9457
= 9458 1
+ 5 9452
+ 1 9460
+ 17 9456
+ 5 9462
= 9463 8
= 9462 1
+ 5 9451
+ 9065 9466
+ 17 9455
+ 9084 9468
= 9469 9105
+ 17 9112
+ 9085 25
= 9471 9472
+ 5 113
= 5461 9474
all 9475
spec 34 5 1324
spec 9476 9066 9477
spec 9473 9070 9478
refl 9467
law 9480
subst 9470 9466 9072 9479 9481
+ 17 9105
+ 9084 25
= 9483 9484
spec 9476 9065 9477
spec 9485 9451 9486
subst 9465 9467 9073 9482 9487
refl 9461
law 9489
subst 9464 9460 9073 9488 9490
spec 9476 1 9477
spec 32 9452 9492
subst 9459 9461 9074 9491 9493
+ 9070 9195
+ 5 9495
+ 9447 9198
+ 17 9497
= 9498 25
= 9497 1
+ 9066 9069
+ 9065 9501
+ 1 9502
+ 9067 9503
+ 9085 9446
+ 9084 9505
+ 5 9506
+ 9086 9507
= 9508 1
+ 9067 9502
+ 1 9510
+ 9086 9506
+ 5 9512
= 9513 8
= 9512 1
+ 9067 9501
+ 9065 9516
+ 9086 9505
+ 9084 9518
= 9519 9105
+ 9086 9112
+ 9086 1
+ 9085 9522
= 9521 9523
+ 9125 1
+ 5 9525
= 9128 9526
all 9527
spec 34 9067 1324
spec 9528 9066 9529
spec 9524 9069 9530
refl 9517
law 9532
subst 9520 9516 9451 9531 9533
+ 9086 9105
+ 9084 9522
= 9535 9536
spec 9528 9065 9529
spec 9537 9501 9538
subst 9515 9517 9452 9534 9539
refl 9511
law 9541
subst 9514 9510 9452 9540 9542
+ 9086 8
+ 5 9522
= 9544 9545
spec 9528 1 9529
spec 9546 9502 9547
subst 9509 9511 9453 9543 9548
+ 9069 9195
+ 9067 9550
+ 9446 9198
+ 9086 9552
= 9553 9522
= 9552 1
+ 9066 112
+ 9065 9556
+ 1 9557
+ 9068 9558
+ 9085 127
+ 9084 9560
+ 5 9561
+ 9087 9562
= 9563 1
+ 9068 9557
+ 1 9565
+ 9087 9561
+ 5 9567
= 9568 8
= 9567 1
+ 9068 9556
+ 9065 9571
+ 9087 9560
+ 9084 9573
= 9574 9105
+ 9087 9112
+ 9085 9121
= 9576 9577
* 112 593
+ 9579 8
+ 9579 1
+ 5 9581
= 9580 9582
all 9583
spec 34 9068 1324
spec 9584 9066 9585
spec 9578 112 9586
refl 9572
law 9588
subst 9575 9571 9501 9587 9589
+ 9087 9105
+ 9084 9121
= 9591 9592
spec 9584 9065 9585
spec 9593 9556 9594
subst 9570 9572 9502 9590 9595
refl 9566
law 9597
subst 9569 9565 9502 9596 9598
+ 9087 8
+ 5 9121
= 9600 9601
spec 9584 1 9585
spec 9602 9557 9603
subst 9564 9566 9503 9599 9604
+ 112 9195
+ 9068 9606
+ 127 9198
+ 9087 9608
= 9609 9121
= 9608 1
+ 112 9194
+ 1 9612
+ 127 9197
+ 5 9614
= 9615 8
= 9614 1
+ 112 9066
+ 9065 9618
+ 127 9085
+ 9084 9620
= 9621 9105
spec 6802 9066 6803
refl 9619
law 9624
subst 9622 9618 9556 9623 9625
+ 127 9105
+ 9084 128
= 9627 9628
+ 225 8
+ 5 2000
= 9630 9631
all 9632
spec 34 112 1324
spec 9633 9065 9634
spec 9629 9066 9635
subst 9617 9619 9557 9626 9636
refl 9613
law 9638
subst 9616 9612 9557 9637 9639
+ 127 8
+ 5 128
= 9641 9642
spec 9633 1 9634
spec 9643 9194 9644
subst 9611 9613 9558 9640 9645
refl 9607
law 9647
subst 9610 9606 9558 9646 9648
+ 9446 1
+ 9087 128
= 9650 9651
+ 9579 5
+ 9653 1
= 9654 9580
all 9655
spec 23 9068 1324
spec 9656 112 9657
spec 9652 9195 9658
subst 9555 9607 9559 9649 9659
subst 9555 9559 9503 9605 9660
refl 9551
law 9662
subst 9554 9550 9503 9661 9663
+ 9447 1
+ 9086 9650
= 9665 9666
spec 9130 9069 9131
spec 9667 9195 9668
subst 9500 9551 9504 9664 9669
subst 9500 9504 9453 9549 9670
refl 9496
law 9672
subst 9499 9495 9453 9671 9673
+ 9448 1
+ 17 9665
= 9675 9676
spec 5463 9070 5464
spec 9677 9195 9678
subst 9450 9496 9454 9674 9679
subst 9450 9454 9074 9494 9680
+ 9071 8841
+ 9448 9056
= 9683 9675
= 9056 1
* 9188 1
* 9191 5
= 9687 1
* 9187 1
+ 55 9689
* 51 5
* 9190 5
+ 9691 9692
= 9693 1
+ 1 9689
+ 5 9692
= 9696 8
= 9692 1
* 9064 1
+ 9699 9388
* 9083 5
* 586 5
+ 9701 9702
= 9703 1
+ 9065 9388
+ 9084 9702
= 9706 9105
* 586 1
= 9708 9401
spec 66 225 1324
spec 9709 1 9710
refl 9705
law 9712
subst 9707 9388 9066 9711 9713
+ 1 9702
= 9703 9715
= 9701 1
* 127 9066
* 225 9085
= 9719 1
* 1 127
* 9721 225
* 9068 1
* 5 9388
= 9723 9724
spec 86 1 1324
spec 85 127 9726
spec 9725 225 9727
* 127 1
* 9729 225
* 225 5
* 9731 586
= 9732 9401
= 9388 9066
spec 66 127 1324
spec 9734 1 9735
refl 9730
law 9737
subst 9733 9729 9721 9736 9738
= 1 9732
* 9731 1
* 225 59
= 9741 9742
* 9702 1
* 586 59
= 9744 9745
all 9746
spec 86 127 1324
spec 9747 1 9748
spec 9743 225 9749
subst 9740 9730 9718 9750 9738
subst 9720 9730 9722 9739 9751
subst 9720 9722 9065 9728 9752
* 127 9388
* 225 9702
= 9755 9388
refl 9754
law 9757
subst 9756 9388 9066 9711 9758
* 9083 1
* 225 9708
= 9760 9761
spec 9747 225 9748
spec 9762 1 9763
subst 9717 9754 9718 9759 9764
subst 9717 9718 9065 9753 9765
refl 9700
law 9767
subst 9716 9699 9065 9766 9768
subst 9704 9705 9194 9714 9769
* 9190 1
+ 9760 9708
= 9771 9772
* 9344 1
* 9124 1
+ 9775 59
= 9774 9776
all 9777
spec 80 9064 1324
spec 9778 225 9779
spec 9773 1 9780
subst 9698 9700 9194 9770 9781
refl 9695
law 9783
subst 9697 9689 9194 9782 9784
+ 1 9692
= 9693 9786
spec 56 1 1324
refl 9690
law 9789
subst 9787 55 1 9788 9790
subst 9694 9695 9195 9785 9791
* 9191 1
+ 55 9771
= 9793 9794
spec 9395 9187 9396
spec 9795 1 9796
subst 9688 9690 9195 9792 9797
= 9056 64
subst 9799 8053 9188 9429 9059
subst 9685 9686 9195 9798 9800
refl 9682
law 9802
subst 9684 8841 9195 9801 9803
+ 1 9056
= 9062 9805
= 9053 1
= 9053 6801
= 9052 1
= 9052 70
refl 9046
law 9811
subst 9810 8053 9188 9429 9812
subst 9809 9221 9078 9267 9813
refl 9047
law 9815
subst 9808 9046 9078 9814 9816
subst 9807 9108 9071 9142 9817
+ 9047 8841
refl 9819
law 9820
subst 9806 9047 9071 9818 9821
subst 9063 9682 9445 9804 9822
subst 9063 9445 9074 9681 9823
subst 9063 9074 9040 9444 9824
subst 9055 8841 17 9061 9825
subst 9045 9047 586 9051 9826
mp 9041 9042 9827
intro 9828
mp 9038 1324 9829
intro 9830
gen 9831
mp 9033 1324 9832
intro 9833
dne 9834
mp 9030 1324 9835
intro 9836
gen 9837
mp 317 9026 9838
intro 9839
dne 9840
mp 553 9020 9841
intro 9842
intro 9843
intro 9844
gen 9845
gen 9846
gen 9847
gen 9848
gen 9849
mp 563 9013 9850
intro 9851
* 127 112
+ 9853 17
* 666 9854
+ 112 9855
= 9856 1
* 5 112
* 1 9858
* 17 112
* 1 9860
* 112 112
* 17 9862
* 1 9863
+ 17 9860
+ 5 9865
+ 9864 9866
+ 9861 9867
+ 9859 9868
+ 64 9869
* 5 9854
+ 9871 112
* 9872 223
+ 9873 17
= 1 9874
= 9874 1
+ 9864 9865
+ 9861 9877
+ 9859 9878
+ 64 9879
+ 9880 5
* 5 17
* 17 127
* 5 9883
* 112 127
* 5 9885
* 127 127
* 112 9887
* 5 9888
+ 112 9885
+ 9889 9890
+ 9886 9891
+ 9884 9892
+ 9882 9893
+ 9894 17
= 9895 1
+ 9879 5
+ 64 9897
+ 9893 17
+ 9882 9899
+ 9882 1
= 9900 9901
= 9899 1
+ 9878 5
+ 9859 9904
+ 9892 17
+ 9884 9906
+ 9884 1
= 9907 9908
= 9906 1
+ 9877 5
+ 9861 9911
+ 9891 17
+ 9886 9913
+ 9886 1
= 9914 9915
= 9913 1
+ 9865 5
+ 9864 9918
+ 9890 17
+ 9889 9920
+ 9889 1
= 9921 9922
= 9920 1
+ 5 9860
+ 17 9925
+ 112 25
+ 17 113
= 9927 9928
all 9643
spec 34 17 1324
spec 9930 5 9931
spec 9929 9860 9932
+ 9860 5
+ 17 9934
+ 9885 17
+ 112 9936
= 9937 113
+ 9885 1
+ 1 9885
= 9939 9940
spec 15 9860 1324
spec 9941 5 9942
refl 9935
law 9944
subst 9938 9934 9925 9943 9945
+ 9890 1
+ 112 9939
= 9947 9948
+ 7380 1
= 9950 9641
all 9951
spec 23 17 1324
spec 9952 9860 9953
spec 9949 5 9954
subst 9924 9935 9926 9946 9955
subst 9924 9926 9866 9933 9956
refl 9919
law 9958
subst 9923 9918 9866 9957 9959
+ 9891 1
+ 9889 9947
= 9961 9962
* 225 225
* 127 9964
* 17 9965
+ 9966 5
+ 9967 1
+ 9966 8
= 9968 9969
all 9970
spec 23 9864 1324
spec 9971 9865 9972
spec 9963 5 9973
subst 9917 9919 9867 9960 9974
refl 9912
law 9976
subst 9916 9911 9867 9975 9977
+ 9892 1
+ 9886 9961
= 9979 9980
* 17 9064
+ 9982 5
+ 9983 1
+ 9982 8
= 9984 9985
all 9986
spec 23 9861 1324
spec 9987 9877 9988
spec 9981 5 9989
subst 9910 9912 9868 9978 9990
refl 9905
law 9992
subst 9909 9904 9868 9991 9993
+ 9893 1
+ 9884 9979
= 9995 9996
* 112 225
* 17 9998
+ 9999 5
+ 10000 1
+ 9999 8
= 10001 10002
all 10003
spec 23 9859 1324
spec 10004 9878 10005
spec 9997 5 10006
subst 9903 9905 9869 9994 10007
refl 9898
law 10009
subst 9902 9897 9869 10008 10010
+ 9894 1
+ 9882 9995
= 10012 10013
+ 9934 1
+ 9860 8
= 10015 10016
all 10017
spec 23 64 1324
spec 10018 9879 10019
spec 10014 5 10020
subst 9896 9898 9870 10011 10021
= 9874 42
= 9873 1
+ 9861 17
+ 64 10025
* 10026 6798
+ 9886 112
+ 9882 10028
* 10029 9373
= 10030 1
+ 64 9859
+ 10032 9878
+ 9882 9884
+ 10034 1
+ 9882 9908
= 10035 10036
spec 10018 9859 10019
spec 10037 9878 10038
* 64 6798
* 10025 6798
+ 10040 10041
* 9882 9373
* 10028 9373
+ 10043 10044
= 10045 1
+ 10032 10041
+ 10034 10044
= 10048 10035
= 10044 1
+ 9861 9864
+ 10051 9865
+ 9886 9889
+ 10053 1
+ 9886 9922
= 10054 10055
spec 9987 9864 9988
spec 10056 9865 10057
* 9861 6798
* 17 6798
+ 10059 10060
* 9886 9373
* 112 9373
+ 10062 10063
= 10064 1
+ 10051 10060
+ 10053 10063
= 10067 10054
= 10063 1
+ 9234 9860
* 112 51
+ 10071 9885
= 10072 9940
spec 53 17 1324
refl 10070
law 10075
subst 10073 9234 17 10074 10076
* 112 341
+ 10071 386
= 10078 10079
* 127 8
* 127 5
+ 10082 9729
= 10081 10083
all 10084
spec 74 17 1324
spec 10085 51 10086
spec 10080 112 10087
subst 10069 10070 9865 10077 10088
refl 10066
law 10090
subst 10068 10060 9865 10089 10091
+ 1 10063
= 10064 10093
= 10062 1
* 9861 51
* 9861 112
+ 10096 10097
* 9886 51
* 9886 127
+ 10099 10100
= 10101 1
+ 9861 10097
+ 9886 10100
= 10104 9915
= 10100 1
* 9860 112
* 1 10107
* 9885 127
* 5 10109
= 10110 59
* 9885 1
* 112 9729
= 10112 10113
* 10082 1
* 127 59
= 10115 10116
all 10117
spec 86 17 1324
spec 10118 112 10119
spec 10114 112 10120
refl 10108
law 10122
subst 10111 10107 9863 10121 10123
* 9886 1
* 5 10112
= 10125 10126
spec 85 9860 9726
spec 10127 112 10128
subst 10106 10108 9864 10124 10129
refl 10103
law 10131
subst 10105 10097 9864 10130 10132
+ 1 10100
= 10101 10134
spec 53 9861 1324
refl 10098
law 10137
subst 10135 10096 9861 10136 10138
subst 10102 10103 10051 10133 10139
* 9886 341
+ 10099 10125
= 10141 10142
* 9982 8
* 9982 5
* 9982 1
+ 10145 10146
= 10144 10147
all 10148
spec 74 9861 1324
spec 10149 51 10150
spec 10143 112 10151
subst 10095 10098 10051 10140 10152
refl 10061
law 10154
subst 10094 10059 10051 10153 10155
subst 10065 10066 10052 10092 10156
* 10028 1
+ 10125 386
= 10158 10159
* 9983 1
+ 10146 59
= 10161 10162
all 10163
spec 80 9861 1324
spec 10164 17 10165
spec 10160 6798 10166
subst 10050 10061 10052 10157 10167
subst 10050 10052 9878 10058 10168
refl 10047
law 10170
subst 10049 10041 9878 10169 10171
+ 1 10044
= 10045 10173
= 10043 1
* 64 51
* 64 112
+ 10176 10177
* 9882 51
* 9882 127
+ 10179 10180
= 10181 1
+ 64 10177
+ 9882 10180
= 10184 9901
* 9882 1
* 5 70
= 10186 10187
spec 85 5 9726
spec 10188 112 10189
refl 10183
law 10191
subst 10185 10177 9859 10190 10192
+ 1 10180
= 10181 10194
spec 53 64 1324
refl 10178
law 10197
subst 10195 10176 64 10196 10198
subst 10182 10183 10032 10193 10199
* 9882 341
+ 10179 10186
= 10201 10202
* 9860 8
* 9860 5
* 9860 1
+ 10205 10206
= 10204 10207
all 10208
spec 74 64 1324
spec 10209 51 10210
spec 10203 112 10211
subst 10175 10178 10032 10200 10212
refl 10042
law 10214
subst 10174 10040 10032 10213 10215
subst 10046 10047 10033 10172 10216
* 10029 1
+ 10186 10158
= 10218 10219
* 9934 1
+ 10206 59
= 10221 10222
all 10223
spec 80 64 1324
spec 10224 10025 10225
spec 10220 6798 10226
subst 10031 10042 10033 10217 10227
subst 10031 10033 9880 10039 10228
* 10026 246
* 10029 223
= 10231 10218
refl 10230
law 10233
subst 10232 246 6798 6819 10234
* 1 223
= 9873 10236
= 9872 1
+ 64 9861
+ 10239 17
+ 9882 9886
+ 10241 1
+ 9882 9915
= 10242 10243
spec 10018 9861 10019
spec 10244 17 10245
= 9872 2664
= 9871 1
* 1 9925
* 5 25
+ 9882 59
= 10250 10251
spec 73 5 9285
spec 10252 9860 10253
= 9871 59
= 9854 1
= 9854 42
= 9729 9721
spec 66 112 1324
spec 10258 17 10259
refl 532
law 10261
subst 10257 442 9860 10260 10262
subst 10256 9934 9925 9943 10263
refl 535
law 10265
subst 10255 532 9925 10264 10266
subst 10248 10249 10239 10254 10267
refl 536
law 10269
subst 10247 535 10239 10268 10270
subst 10238 10240 10026 10246 10271
refl 537
law 10273
subst 10237 536 10026 10272 10274
subst 10024 10230 10027 10235 10275
subst 10024 10027 9880 10229 10276
refl 538
law 10278
subst 10023 537 9880 10277 10279
subst 9876 9881 9870 10022 10280
subst 9875 538 9870 10281 10279
+ 9864 9925
+ 9861 10283
+ 9859 10284
+ 64 10285
+ 17 10286
+ 17 9885
+ 9889 10288
+ 9886 10289
+ 9884 10290
+ 9882 10291
+ 112 10292
= 10293 1
+ 17 10285
+ 64 10295
+ 112 10291
+ 9882 10297
= 10298 9901
= 10297 1
+ 17 10284
+ 9859 10301
+ 112 10290
+ 9884 10303
= 10304 9908
= 10303 1
+ 17 10283
+ 9861 10307
+ 112 10289
+ 9886 10309
= 10310 9915
= 10309 1
+ 9864 9926
+ 112 10288
+ 9889 10314
= 10315 9922
refl 10313
law 10317
subst 10316 9926 9866 9933 10318
+ 112 9922
+ 9889 113
= 10320 10321
spec 9930 9864 9931
spec 10322 9925 10323
subst 10312 10313 9867 10319 10324
refl 10308
law 10326
subst 10311 10307 9867 10325 10327
+ 112 9915
+ 9886 113
= 10329 10330
spec 9930 9861 9931
spec 10331 10283 10332
subst 10306 10308 9868 10328 10333
refl 10302
law 10335
subst 10305 10301 9868 10334 10336
+ 112 9908
+ 9884 113
= 10338 10339
spec 9930 9859 9931
spec 10340 10284 10341
subst 10300 10302 9869 10337 10342
refl 10296
law 10344
subst 10299 10295 9869 10343 10345
+ 112 9901
+ 9882 113
= 10347 10348
spec 9930 64 9931
spec 10349 10285 10350
subst 10294 10296 9870 10346 10351
= 9856 113
= 9855 1
* 1 112
+ 1 10355
+ 51 10356
* 10357 9925
* 5 127
+ 5 10359
+ 51 10360
* 10361 10288
= 10362 1
+ 9859 10051
+ 64 10364
+ 9925 10365
+ 9884 10053
+ 9882 10367
+ 10288 10368
= 10369 1
+ 9864 9860
+ 9861 10371
+ 9859 10372
+ 64 10373
+ 5 10374
+ 9889 9885
+ 9886 10376
+ 9884 10377
+ 9882 10378
+ 17 10379
= 10380 1
+ 5 10373
+ 64 10382
+ 17 10378
+ 9882 10384
= 10385 9901
= 10384 1
+ 5 10372
+ 9859 10388
+ 17 10377
+ 9884 10390
= 10391 9908
= 10390 1
+ 5 10371
+ 9861 10394
+ 17 10376
+ 9886 10396
= 10397 9915
+ 17 9922
+ 9889 25
= 10399 10400
spec 9476 9864 9477
spec 10401 9860 10402
refl 10395
law 10404
subst 10398 10394 10283 10403 10405
+ 17 9915
+ 9886 25
= 10407 10408
spec 9476 9861 9477
spec 10409 10371 10410
subst 10393 10395 10284 10406 10411
refl 10389
law 10413
subst 10392 10388 10284 10412 10414
+ 17 9908
+ 9884 25
= 10416 10417
spec 9476 9859 9477
spec 10418 10372 10419
subst 10387 10389 10285 10415 10420
refl 10383
law 10422
subst 10386 10382 10285 10421 10423
+ 17 9901
+ 9882 25
= 10425 10426
spec 9476 64 9477
spec 10427 10373 10428
subst 10381 10383 10286 10424 10429
+ 9860 10365
+ 5 10431
+ 9885 10368
+ 17 10433
= 10434 25
= 10433 1
+ 9860 10364
+ 64 10437
+ 9885 10367
+ 9882 10439
= 10440 9901
= 10439 1
+ 9860 10051
+ 9859 10443
+ 9885 10053
+ 9884 10445
= 10446 9908
= 10445 1
+ 9860 9864
+ 9861 10449
+ 9885 9889
+ 9886 10451
= 10452 9915
spec 9941 9864 9942
refl 10450
law 10455
subst 10453 10449 10371 10454 10456
+ 9885 9915
+ 9886 9939
= 10458 10459
+ 9064 8
+ 9064 1
+ 5 10462
= 10461 10463
all 10464
spec 34 9860 1324
spec 10465 9861 10466
spec 10460 9864 10467
subst 10448 10450 10372 10457 10468
refl 10444
law 10470
subst 10447 10443 10372 10469 10471
+ 9885 9908
+ 9884 9939
= 10473 10474
spec 10465 9859 10466
spec 10475 10051 10476
subst 10442 10444 10373 10472 10477
refl 10438
law 10479
subst 10441 10437 10373 10478 10480
+ 9885 9901
+ 9882 9939
= 10482 10483
spec 10465 64 10466
spec 10484 10364 10485
subst 10436 10438 10374 10481 10486
refl 10432
law 10488
subst 10435 10431 10374 10487 10489
+ 10288 1
+ 17 9939
= 10491 10492
spec 5463 9860 5464
spec 10493 10365 10494
subst 10370 10432 10375 10490 10495
subst 10370 10375 10286 10430 10496
* 51 9925
* 10356 9925
+ 10498 10499
* 51 10288
* 10360 10288
+ 10501 10502
= 10503 1
+ 9925 10499
+ 10288 10502
= 10506 10491
= 10502 1
+ 9859 9864
+ 10239 10509
+ 9884 9889
+ 10241 10511
= 10512 1
+ 9861 10509
+ 64 10514
+ 9886 10511
+ 9882 10516
= 10517 9901
+ 9886 9908
+ 9884 9915
= 10519 10520
+ 9982 1
+ 5 10522
= 9985 10523
all 10524
spec 34 9861 1324
spec 10525 9859 10526
spec 10521 9864 10527
refl 10515
law 10529
subst 10518 10514 10364 10528 10530
spec 10244 10509 10245
subst 10513 10515 10365 10531 10532
* 10355 9925
+ 10249 10534
* 5 10288
* 10359 10288
+ 10536 10537
= 10538 1
+ 10239 10534
+ 10241 10537
= 10541 10242
= 10537 1
* 10355 5
* 10355 9860
+ 10544 10545
* 10359 17
* 10359 9885
+ 10547 10548
= 10549 1
+ 9859 10545
+ 9884 10548
= 10552 9908
= 10548 1
* 112 9860
* 1 10555
* 127 9885
* 5 10557
= 10558 59
= 10557 1
* 442 112
* 9853 127
= 10562 9721
refl 10561
law 10564
subst 10563 442 9860 10260 10565
= 1 10562
* 9853 1
* 127 386
= 10568 10569
all 9743
spec 86 112 1324
spec 10571 17 10572
spec 10570 112 10573
subst 10567 10561 10555 10574 10565
subst 10560 10561 10107 10566 10575
subst 10560 10107 9863 10121 10576
refl 10556
law 10578
subst 10559 10555 9863 10577 10579
* 10359 1
* 5 9729
= 10581 10582
spec 85 112 9726
spec 10583 9860 10584
subst 10554 10556 9864 10580 10585
refl 10551
law 10587
subst 10553 10545 9864 10586 10588
+ 1 10548
= 10549 10590
= 10547 1
* 1 148
* 5 146
= 10594 59
spec 10258 5 10259
refl 10593
law 10597
subst 10595 148 9858 10596 10598
spec 10583 5 10584
subst 10592 10593 9859 10599 10600
refl 10546
law 10602
subst 10591 10544 9859 10601 10603
subst 10550 10551 10509 10589 10604
* 10359 25
+ 10547 10581
= 10606 10607
* 17 225
* 10609 8
* 10609 5
* 10609 1
+ 10611 10612
= 10610 10613
all 10614
spec 74 10355 1324
spec 10615 5 10616
spec 10608 9860 10617
subst 10543 10546 10509 10605 10618
refl 10540
law 10620
subst 10542 10534 10509 10619 10621
+ 1 10537
= 10538 10623
refl 10535
law 10625
subst 10624 10249 10239 10254 10626
subst 10539 10540 10510 10622 10627
* 10360 1
+ 59 10581
= 10629 10630
spec 79 10355 9311
spec 10631 9925 10632
subst 10508 10535 10510 10628 10633
subst 10508 10510 10365 10533 10634
refl 10505
law 10636
subst 10507 10499 10365 10635 10637
+ 1 10502
= 10503 10639
= 10501 1
* 51 9860
+ 9691 10642
* 51 9885
+ 914 10644
= 10645 1
+ 5 10642
+ 17 10644
= 10648 25
spec 56 9860 1324
refl 10647
law 10651
subst 10649 10642 9860 10650 10652
+ 1 10644
= 10645 10654
spec 56 5 1324
refl 10643
law 10657
subst 10655 9691 5 10656 10658
subst 10646 10647 9925 10653 10659
* 51 25
+ 914 55
= 10661 10662
* 51 8
+ 9691 55
= 10664 10665
all 10666
spec 74 51 1324
spec 10667 5 10668
spec 10663 9860 10669
subst 10641 10643 9925 10660 10670
refl 10500
law 10672
subst 10640 10498 9925 10671 10673
subst 10504 10505 10366 10638 10674
* 10361 1
+ 55 10629
= 10676 10677
spec 9395 10356 9396
spec 10678 9925 10679
subst 10363 10500 10366 10675 10680
subst 10363 10366 10286 10497 10681
* 10357 532
* 10361 9854
= 10684 10676
refl 10683
law 10686
subst 10685 532 9925 10264 10687
* 1 9854
= 9855 10689
= 666 1
+ 10356 51
+ 10360 51
= 10693 1
+ 51 10355
+ 1 10695
+ 5 341
+ 51 8
= 10697 10698
spec 34 1 1324
spec 33 51 10700
spec 10699 10355 10701
+ 10355 51
+ 1 10703
+ 10359 51
+ 5 10705
= 10706 8
+ 10359 1
+ 1 10359
= 10708 10709
spec 15 10355 1324
spec 10710 51 10711
refl 10704
law 10713
subst 10707 10703 10695 10712 10714
+ 10360 1
+ 5 10708
= 10716 10717
spec 22 10355 9181
spec 10718 51 10719
subst 10694 10704 10696 10715 10720
subst 10694 10696 10357 10702 10721
s 10356
= 1 10693
+ 10356 0
s 10725
+ 10360 0
s 10727
= 10728 193
add0 10356
law 10730
refl 10726
law 10732
subst 10729 10725 10356 10731 10733
addS 10356 0
law 10735
subst 10694 10726 10723 10734 10736
refl 10692
law 10738
subst 10724 10692 10723 10737 10739
= 666 193
= 231 1
* 6798 1
* 9373 5
= 10744 1
+ 55 386
+ 9691 10082
= 10747 1
+ 1 386
+ 5 10082
= 10750 8
spec 10258 1 10259
refl 10749
law 10753
subst 10751 386 10355 10752 10754
+ 1 10082
= 10747 10756
refl 10746
law 10758
subst 10757 55 1 9788 10759
subst 10748 10749 10356 10755 10760
* 9373 1
+ 55 9729
= 10762 10763
spec 9395 112 9396
spec 10764 1 10765
subst 10745 10746 10356 10761 10766
= 231 64
refl 251
law 10769
subst 10768 246 6798 6819 10770
subst 10742 10743 10356 10767 10771
refl 531
law 10773
subst 10741 251 10356 10772 10774
subst 10691 10723 10692 10740 10775
subst 10691 10692 10357 10722 10776
refl 533
law 10778
subst 10690 531 10357 10777 10779
subst 10354 10683 10358 10688 10780
subst 10354 10358 10286 10682 10781
refl 534
law 10783
subst 10353 533 10286 10782 10784
subst 9857 10287 9870 10352 10785
subst 9857 9870 538 10282 10786
gen 10787
gen 10788
gen 10789
gen 10790
mp 543 9852 10791
intro 10792
imp 512 8629
all 10794
imp 10795 89
all 10796
imp 10797 89
imp 204 10798
all 10799
spec 10799 1 1324
spec 92 1 1324
mp 92 10801 10802
intro 10803
imp 263 8629
all 10805
imp 10806 89
all 10807
imp 10808 89
imp 219 10809
imp 10799 10810
all 10811
imp 1387 521
all 10813
imp 10814 89
all 10815
imp 10816 89
imp 97 10817
ind 10799
* 6 112
s 10820
* 10821 1
* 279 0
s 10823
= 10822 10824
imp 10825 89
all 10826
imp 10827 89
imp 1387 10828
all 10829
spec 10815 0 1324
mp 10830 10831 1464
intro 10832
intro 10833
mp 10818 10819 10834
spec 8570 5 8571
mp 102 10836 8573
mp 219 10837 1324
mp 204 1324 10838
* 8088 17
s 10840
= 8637 10841
imp 10842 89
all 10843
imp 10844 89
imp 1630 10845
all 10846
imp 10847 89
all 10848
imp 10849 89
* 473 5
= 10851 8842
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
= 113 112
imp 10858 89
all 10859
imp 10860 89
* 588 5
= 10862 8854
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 1680 10869
imp 8780 10870
imp 8086 10871
imp 8079 10872
imp 3491 8136
imp 377 10874
all 10875
* 685 5
s 8880
= 10877 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 219 10885
imp 6831 10886
imp 10876 10887
imp 8132 10888
all 10889
= 341 593
imp 10891 89
all 10892
imp 10893 89
= 59 690
imp 10895 89
all 10896
imp 10897 89
imp 457 10898
imp 377 10899
all 10900
* 1239 5
* 1205 1
s 10903
= 10902 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 219 10911
imp 468 10912
imp 10901 10913
imp 10894 10914
all 10915
all 10916
spec 489 112 1324
spec 10917 17 10918
spec 10890 17 10919
spec 10873 5 10920
mp 453 10921 1324
mp 464 10922 1324
spec 92 17 1324
mp 10861 10923 10924
mp 932 10925 1324
* 8951 17
s 10927
= 8981 10928
imp 10929 89
all 10930
imp 10931 89
imp 1993 10932
all 10933
imp 10934 89
all 10935
imp 10936 89
= 7 2165
imp 10938 89
all 10939
imp 10940 89
* 1632 1
* 8380 17
s 10943
= 10942 10944
imp 10945 89
all 10946
imp 10947 89
imp 10941 10948
all 10949
imp 10950 89
all 10951
imp 10952 89
* 127 10928
+ 10954 17
* 8951 10955
s 10956
= 8981 10957
imp 10958 89
all 10959
imp 10960 89
imp 1993 10961
all 10962
* 17 8842
+ 10964 1
spec 10951 10965 1324
* 1239 1
= 10967 5
imp 10968 89
all 10969
imp 10970 89
s 9056
* 8691 10972
* 112 10972
+ 10974 5
* 8088 10975
s 10976
= 1 10957
* 8951 1
s 10979
* 127 10980
+ 10981 1
* 8951 10982
s 10983
* 8953 10980
= 10984 10985
* 8380 1
s 10987
* 5 10988
+ 10989 1
* 8380 10990
s 10991
* 8380 5
s 10993
* 10994 10988
= 10992 10995
all 10996
spec 500 8088 1324
spec 10997 112 10998
spec 10986 5 10999
refl 10977
law 11001
subst 10978 10977 10973 11000 11002
imp 5415 89
* 8953 10928
= 8981 11005
imp 11006 89
all 11007
imp 11008 89
* 8380 225
s 11010
= 10967 11011
imp 11012 89
all 11013
imp 11014 89
* 11011 5
= 10967 11016
imp 11017 89
all 11018
imp 11019 89
imp 11015 11020
= 8911 17
imp 11022 89
all 11023
imp 11024 89
= 8911 69
imp 11026 89
all 11027
imp 11028 89
imp 11025 11029
all 11030
* 193 586
s 11032
spec 397 11033 1324
spec 11031 8691 11034
spec 11021 10972 11035
= 10942 11011
imp 11037 89
all 11038
imp 11039 89
imp 8980 11040
spec 11041 1 1324
spec 209 127 1938
spec 399 127 1940
mp 1993 11044 1324
mp 6874 11043 11045
mp 11004 11046 1324
mp 1920 11042 11047
mp 8985 11036 11048
mp 11009 1324 11049
intro 11050
* 8380 112
s 11052
* 11011 11053
= 10942 11054
imp 11055 89
all 11056
imp 11057 89
subst 993 1 127 1324 1949
* 2187 1
= 11060 5
imp 11061 89
all 11062
imp 11063 89
* 10972 8691
= 1 11005
* 8953 1
* 1 8953
= 11067 11068
spec 66 8691 1324
spec 11069 10972 11070
refl 10973
law 11072
subst 11066 10973 11065 11071 11073
* 2121 1
= 11075 10928
imp 11076 89
all 11077
imp 11078 89
= 11060 11053
imp 11080 89
all 11081
imp 11082 89
* 11053 5
= 11060 11084
imp 11085 89
all 11086
imp 11087 89
imp 11083 11088
* 3463 1
= 11090 17
imp 11091 89
all 11092
imp 11093 89
= 11090 69
imp 11095 89
all 11096
imp 11097 89
imp 11094 11098
all 11099
spec 397 816 1324
spec 11100 10972 11101
spec 11089 8691 11102
* 816 17
= 11104 10972
spec 11077 17 1324
mp 11105 11106 1324
intro 11107
mp 11079 11103 11108
subst 11064 11065 10973 11074 11109
subst 11058 127 1 11059 11110
mp 11009 1324 11111
intro 11112
mp 11004 11051 11113
intro 11114
dne 11115
subst 10971 10973 10977 11003 11116
intro 11117
gen 11118
mp 10963 10966 11119
intro 11120
mp 10953 1324 11121
intro 11122
gen 11123
mp 10854 1324 11124
intro 11125
dne 11126
mp 10937 1324 11127
intro 11128
gen 11129
mp 10857 10926 11130
intro 11131
dne 11132
mp 10850 1324 11133
intro 11134
gen 11135
mp 10797 10839 11136
intro 11137
dne 11138
intro 11139
intro 11140
gen 11141
mp 10812 10835 11142
mp 10800 10804 11143
intro 11144
intro 11145
gen 11146
gen 11147
mp 530 10793 11148
intro 11149
s 148
* 17 11151
+ 11152 5
* 112 11153
s 11154
= 11155 1
* 17 17
* 5 11157
* 1 11158
* 1 17
+ 11160 9882
+ 11159 11161
+ 51 11162
s 442
* 11164 11151
= 1 11165
= 11165 1
+ 51 9882
+ 51 11160
* 11168 11169
+ 51 9860
+ 51 9858
* 11171 11172
= 11173 1
+ 11159 9882
+ 11169 11175
* 5 9863
+ 11177 9860
+ 11172 11178
= 11179 1
+ 11160 11175
+ 51 11181
+ 9858 11178
+ 51 11183
= 11184 341
+ 11177 1
+ 9858 11186
+ 9858 1
+ 11177 11188
= 11187 11189
+ 9883 8
+ 9883 1
+ 5 11192
= 11191 11193
all 11194
spec 34 11160 1324
spec 11195 11159 11196
spec 11190 9882 11197
refl 11182
law 11199
subst 11185 11181 11162 11198 11200
+ 11172 1
+ 51 11188
= 11202 11203
+ 9391 1
= 11205 10698
all 11206
spec 23 51 1324
spec 11207 11160 11208
spec 11204 11175 11209
subst 11180 11182 11163 11201 11210
* 51 11169
* 9882 11169
+ 11212 11213
* 51 11172
* 9860 11172
+ 11215 11216
= 11217 1
+ 11169 11213
+ 11172 11216
= 11220 11202
= 11216 1
+ 9882 11159
+ 9860 1
+ 1 9860
= 11224 11225
spec 15 9882 1324
spec 11226 11159 11227
* 9882 11160
+ 10179 11229
* 9860 51
* 9860 9858
+ 11231 11232
= 11233 1
+ 9882 11229
+ 9860 11232
= 11236 11224
= 11232 1
* 1 11157
* 5 11239
* 5 9862
* 17 11241
= 11242 1
* 64 11157
spec 10188 11157 10189
* 59 11157
* 69 9862
* 1 9862
= 11247 11248
= 70 11160
spec 66 5 1324
spec 11250 1 11251
refl 11246
law 11253
subst 11249 59 64 11252 11254
= 1 11247
* 148 1
* 112 59
= 11257 11258
all 11259
spec 86 5 1324
spec 11260 1 11261
spec 84 11157 11262
subst 11256 11246 11240 11263 11254
subst 11243 11246 11244 11255 11264
subst 11243 11244 11159 11245 11265
* 17 11160
* 5 11267
* 112 9858
* 17 11269
= 11270 70
= 11269 1
* 11160 17
* 9858 1
* 5 386
= 11274 11275
spec 85 17 9726
spec 11276 17 11277
* 70 17
* 148 112
= 11280 10355
= 386 10355
spec 66 17 1324
spec 11282 1 11283
refl 11279
law 11285
subst 11281 70 11160 11284 11286
= 1 11280
spec 10118 1 10119
spec 11259 17 11289
subst 11288 11279 11267 11290 11286
subst 11272 11279 11273 11287 11291
subst 11272 11273 11239 11278 11292
refl 11268
law 11294
subst 11271 11267 11239 11293 11295
* 17 386
= 10206 11297
spec 11260 17 11261
spec 11298 11160 11299
subst 11238 11268 11240 11296 11300
subst 11238 11240 11159 11266 11301
refl 11235
law 11303
subst 11237 11229 11159 11302 11304
+ 1 11232
= 11233 11306
spec 53 9882 1324
refl 11230
law 11309
subst 11307 10179 9882 11308 11310
subst 11234 11235 11223 11305 11311
* 9860 341
+ 11231 10206
= 11313 11314
* 9885 8
* 9885 5
+ 11317 10112
= 11316 11318
all 11319
spec 74 9882 1324
spec 11320 51 11321
spec 11315 11160 11322
subst 11222 11230 11223 11312 11323
subst 11222 11223 11175 11228 11324
refl 11219
law 11326
subst 11221 11213 11175 11325 11327
+ 1 11216
= 11217 11329
= 11215 1
* 51 51
* 51 11160
+ 11332 11333
* 51 9858
+ 11332 11335
= 11336 1
+ 51 11333
+ 51 11335
= 11339 341
spec 56 11160 1324
refl 11338
law 11342
subst 11340 11333 11160 11341 11343
+ 1 11335
= 11336 11345
spec 56 51 1324
refl 11334
law 11348
subst 11346 11332 51 11347 11349
subst 11337 11338 11169 11344 11350
* 51 341
+ 11332 55
= 11352 11353
spec 10667 51 10668
spec 11354 11160 11355
subst 11331 11334 11169 11351 11356
refl 11214
law 11358
subst 11330 11212 11169 11357 11359
subst 11218 11219 11176 11328 11360
* 11171 1
+ 55 10206
= 11362 11363
spec 9395 9882 9396
spec 11364 11169 11365
subst 11174 11214 11176 11361 11366
subst 11174 11176 11163 11211 11367
* 11168 491
* 11171 11151
= 11370 11362
= 11151 1
+ 11160 51
+ 1 9858
= 11188 11374
spec 15 11160 1324
spec 11375 51 11376
s 11160
+ 9858 51
= 1 11379
= 11379 1
+ 11160 0
s 11382
+ 9858 0
s 11384
= 11385 193
add0 11160
law 11387
refl 11383
law 11389
subst 11386 11382 11160 11388 11390
addS 11160 0
law 11392
subst 11381 11383 11378 11391 11393
refl 11373
law 11395
subst 11380 11373 11378 11394 11396
= 11151 193
refl 491
law 11399
subst 11398 70 11160 11284 11400
subst 11372 11378 11373 11397 11401
subst 11372 11373 11169 11377 11402
refl 11369
law 11404
subst 11371 491 11169 11403 11405
* 1 11151
= 11165 11407
= 11164 1
+ 9882 51
spec 11226 51 11227
s 9882
+ 9860 51
= 1 11413
= 11413 1
+ 9882 0
s 11416
+ 9860 0
s 11418
= 11419 193
add0 9882
law 11421
refl 11417
law 11423
subst 11420 11416 9882 11422 11424
addS 9882 0
law 11426
subst 11415 11417 11412 11425 11427
refl 11410
law 11429
subst 11414 11410 11412 11428 11430
= 11164 193
spec 11282 5 11283
refl 496
law 11434
subst 11432 69 9882 11433 11435
subst 11409 11412 11410 11431 11436
subst 11409 11410 11168 11411 11437
refl 497
law 11439
subst 11408 496 11168 11438 11440
subst 11167 11369 11170 11406 11441
subst 11167 11170 11163 11368 11442
subst 11166 497 11163 11443 11440
+ 11162 51
+ 9858 9860
+ 11177 11446
+ 11447 51
= 11448 1
+ 51 11161
+ 11159 11450
+ 11177 341
+ 51 11186
= 11452 11453
* 17 9888
+ 11455 8
+ 11455 1
+ 5 11457
= 11456 11458
all 11459
spec 34 11159 1324
spec 11460 51 11461
spec 11454 11161 11462
+ 11161 51
+ 11159 11464
+ 11446 51
+ 11177 11466
= 11467 11186
= 11466 1
+ 11160 11168
+ 9858 341
= 11471 11203
spec 11195 51 11196
spec 11472 9882 11473
+ 11160 11410
+ 9858 11413
= 11476 11188
refl 11475
law 11478
subst 11477 11410 11168 11411 11479
+ 11446 1
+ 9858 11224
= 11481 11482
+ 9883 5
+ 11484 1
= 11485 11191
all 11486
spec 23 11160 1324
spec 11487 9882 11488
spec 11483 51 11489
subst 11469 11475 11470 11480 11490
subst 11469 11470 11450 11474 11491
refl 11465
law 11493
subst 11468 11464 11450 11492 11494
+ 11447 1
+ 11177 11481
= 11496 11497
+ 11455 5
+ 11499 1
= 11500 11456
all 11501
spec 23 11159 1324
spec 11502 11161 11503
spec 11498 51 11504
subst 11449 11465 11451 11495 11505
subst 11449 11451 11163 11463 11506
s 11162
= 1 11448
+ 11162 0
s 11510
+ 11447 0
s 11512
= 11513 193
add0 11162
law 11515
refl 11511
law 11517
subst 11514 11510 11162 11516 11518
addS 11162 0
law 11520
subst 11449 11511 11508 11519 11521
refl 11445
law 11523
subst 11509 11445 11508 11522 11524
= 11155 193
= 11154 1
* 1 9882
+ 11528 5
+ 1 11529
* 17 11530
* 5 9860
+ 11532 17
+ 5 11533
* 112 11534
= 11535 1
* 17 11529
+ 70 11537
* 112 11533
+ 148 11539
= 11540 1
+ 11160 11537
+ 9858 11539
= 11543 11188
= 11539 1
* 17 11528
+ 11546 69
* 112 11532
+ 11548 442
= 11549 1
+ 11159 69
+ 11177 442
= 11552 11186
refl 11551
law 11554
subst 11553 69 9882 11433 11555
+ 1 442
= 11549 11557
= 11548 1
* 17 9882
* 1 11560
* 5 10555
= 11562 59
= 10555 1
* 9882 17
spec 11298 17 11299
* 69 17
= 10561 10355
refl 11567
law 11569
subst 11568 69 9882 11433 11570
= 1 10561
* 442 1
* 112 70
= 11573 11574
spec 10118 5 10119
spec 11575 17 11576
subst 11572 11567 11560 11577 11570
subst 11564 11567 11565 11571 11578
subst 11564 11565 11158 11566 11579
refl 11561
law 11581
subst 11563 11560 11158 11580 11582
* 11160 9882
spec 11276 9882 11277
* 70 9882
* 148 9860
= 11587 9861
refl 11586
law 11589
subst 11588 70 11160 11284 11590
= 1 11587
spec 11259 9882 11289
subst 11592 11586 11546 11593 11590
subst 11559 11586 11584 11591 11594
subst 11559 11584 11561 11585 11595
subst 11559 11561 11159 11583 11596
refl 11547
law 11598
subst 11558 11546 11159 11597 11599
subst 11550 11551 11175 11556 11600
+ 11532 1
* 112 11602
+ 11548 386
= 11603 11604
spec 10085 11528 10086
spec 11605 5 11606
subst 11545 11547 11175 11601 11607
refl 11542
law 11609
subst 11544 11537 11175 11608 11610
+ 1 11539
= 11540 11612
refl 11538
law 11614
subst 11613 70 11160 11284 11615
subst 11541 11542 11181 11611 11616
spec 10085 1 10086
spec 9247 11529 11618
subst 11536 11538 11181 11617 11619
subst 11536 11181 11162 11198 11620
= 11154 386
= 11153 1
+ 11529 1
+ 11533 5
= 11625 1
+ 11528 13
+ 11532 8
+ 5 11602
= 11628 11629
* 17 9885
+ 11631 8
+ 11631 1
+ 5 11633
= 11632 11634
all 11635
spec 34 11528 1324
spec 11636 1 11637
spec 11630 5 11638
+ 11528 8
+ 11532 18
= 11641 11602
refl 11640
law 11643
subst 11642 8 13 9434 11644
+ 11533 1
+ 11532 25
= 11646 11647
+ 11631 5
+ 11649 1
= 11650 11632
all 11651
spec 23 11528 1324
spec 11652 5 11653
spec 11648 1 11654
subst 11626 11640 11627 11645 11655
subst 11626 11627 11530 11639 11656
= 11153 13
= 11152 1
* 5 11169
* 17 11172
= 11661 1
+ 5 11528
spec 8604 11528 8605
* 5 11160
+ 9231 11665
* 17 9858
+ 9234 11667
= 11668 1
+ 5 11665
+ 17 11667
= 11671 25
= 11667 1
* 64 17
spec 10188 17 10189
* 59 17
* 69 112
= 11677 10355
refl 11676
law 11679
subst 11678 59 64 11252 11680
= 1 11677
spec 84 17 11262
subst 11682 11676 11665 11683 11680
subst 11673 11676 11674 11681 11684
subst 11673 11674 11528 11675 11685
refl 11670
law 11687
subst 11672 11665 11528 11686 11688
+ 1 11667
= 11668 11690
refl 11666
law 11692
subst 11691 9231 5 9257 11693
subst 11669 11670 11663 11689 11694
spec 9264 11160 9265
subst 11662 11666 11663 11695 11696
subst 11662 11663 11529 11664 11697
= 11152 70
refl 492
law 11700
subst 11699 491 11169 11403 11701
subst 11659 11660 11529 11698 11702
refl 493
law 11704
subst 11658 492 11529 11703 11705
subst 11623 11624 11530 11657 11706
refl 494
law 11708
subst 11622 493 11530 11707 11709
subst 11527 11531 11162 11621 11710
refl 495
law 11712
subst 11526 494 11162 11711 11713
subst 11156 11508 11445 11525 11714
subst 11156 11445 11163 11507 11715
subst 11156 11163 497 11444 11716
gen 11717
gen 11718
gen 11719
mp 501 11150 11720
intro 11721
* 1546 5
* 816 1
s 11724
= 11723 11725
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
= 58 225
imp 11733 89
all 11734
spec 8085 193 1324
mp 345 11736 2774
imp 635 186
imp 1237 11738
spec 1453 17 1454
spec 11739 112 11740
+ 193 5
= 11742 17
spec 510 5 1324
+ 6 17
= 11745 1
+ 51 13
+ 168 5
= 1 11748
= 11748 1
+ 2661 5
= 11751 1
+ 51 18
= 11753 341
refl 10698
law 11755
subst 11754 8 13 9434 11756
+ 2661 1
+ 51 25
= 11758 11759
spec 11207 5 11208
spec 11760 1 11761
subst 11752 10698 11747 11757 11762
= 11748 13
= 168 1
spec 8604 51 8605
= 1 2649
= 2649 1
= 2673 193
add0 5
law 11770
refl 2763
law 11772
subst 11769 1761 5 11771 11773
addS 5 0
law 11775
subst 11768 2763 6 11774 11776
refl 2657
law 11778
subst 11767 2657 6 11777 11779
subst 11765 2657 9391 11766 11780
refl 7
law 11782
subst 11764 6 9391 11781 11783
subst 11750 11205 11747 11763 11784
subst 11749 7 11747 11785 11783
+ 341 5
spec 11207 1 11208
spec 11206 5 11788
= 11745 42
refl 11742
law 11791
subst 11790 193 341 2772 11792
subst 11746 11787 11747 11789 11793
subst 11746 11747 7 11786 11794
subst 11746 7 17 1324 11795
mp 11743 11744 11796
intro 11797
mp 512 11741 11798
mp 1091 11799 1324
mp 1680 11737 11800
* 8239 5
s 11075
= 11802 11803
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
* 1546 1
* 1545 1545
* 1545 11812
s 11813
= 11811 11814
imp 11815 89
all 11816
= 341 1545
imp 11818 89
all 11819
imp 11820 89
spec 440 469 1324
= 341 231
imp 11823 89
all 11824
imp 11825 89
imp 377 11826
imp 8788 11827
spec 384 168 1324
spec 11828 225 11829
mp 8784 11830 8819
mp 8132 11831 1324
mp 11821 11822 11832
* 226 690
s 11834
* 11835 5
s 11060
= 11836 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
* 223 17
* 223 8238
* 11845 11846
+ 11847 5
* 8239 11848
= 11849 11803
imp 11850 89
all 11851
imp 11852 89
* 246 5
* 246 1545
* 11854 11855
+ 11856 1
spec 11842 11857 1324
* 1546 11857
* 816 11856
s 11860
= 11859 11861
spec 11851 11856 1324
= 11849 1
* 1546 11856
+ 11865 11811
* 8239 11847
+ 11867 11802
= 11868 1
+ 11865 11814
* 8238 8238
* 8238 11871
s 11872
+ 11867 11873
= 11874 1
* 587 11856
s 11876
+ 11865 11877
* 865 11847
s 11879
+ 11867 11880
= 11881 1
+ 1546 587
* 11883 11856
s 11884
+ 8239 865
* 11886 11847
s 11887
* 1 11847
s 11889
= 11888 11890
= 1 2121
= 2121 1
+ 246 168
* 11894 586
s 11895
+ 223 246
* 11897 593
s 11898
= 11899 1
+ 1545 587
s 11901
= 1 11886
+ 8239 1
+ 8238 1
s 11905
= 11904 11906
spec 11 1545 1324
spec 11907 587 11908
refl 11883
law 11910
subst 11903 11883 11902 11909 11911
= 11899 193
* 11897 1
+ 234 251
= 11914 11915
+ 226 5
* 11917 1
* 226 1
+ 11919 59
= 11918 11920
all 11921
spec 80 246 1324
spec 11922 168 11923
spec 11916 586 11924
refl 11896
law 11926
subst 11913 11895 11901 11925 11927
subst 11900 11902 11883 11912 11928
* 1 593
s 11930
= 2121 11931
+ 246 17
s 11933
= 1 11897
addS 246 17
law 11936
refl 11894
law 11938
subst 11935 11894 11934 11937 11939
= 226 193
+ 223 112
= 1 11942
refl 11933
law 11944
subst 11943 11933 127 1324 11945
refl 223
law 11947
subst 11941 127 11933 11946 11948
subst 9403 11934 11894 11940 11949
refl 816
law 11951
subst 11932 223 11894 11950 11952
subst 11893 11896 11883 11929 11953
subst 11892 816 11883 11954 11952
refl 11885
law 11956
subst 11891 11883 816 11955 11957
+ 11865 11876
s 11959
+ 11867 11879
s 11961
= 11962 193
= 1 11887
* 11886 1
* 8239 1
* 865 1
+ 11966 11967
= 11965 11968
+ 11835 5
* 11970 1
* 11835 1
+ 11972 59
= 11971 11973
all 11974
spec 80 1546 1324
spec 11975 587 11976
spec 11969 11856 11977
refl 11884
law 11979
subst 11964 11884 11959 11978 11980
refl 11960
law 11982
subst 11963 11959 11884 11981 11983
addS 11865 11876
law 11985
subst 11882 11960 11885 11984 11986
subst 11882 11885 11861 11958 11987
+ 11867 193
= 11874 11989
= 1 11879
= 11879 1
* 168 11854
* 586 11855
* 11993 11994
* 593 11846
* 1 11996
= 11997 11872
* 246 11845
= 1 11999
= 11999 1
* 168 5
* 246 12002
* 246 17
* 223 12004
= 12005 234
refl 12003
law 12007
subst 12006 12002 586 1324 12008
+ 11532 9858
+ 9882 12010
+ 5 12011
= 1 12005
= 12005 1
+ 5 9882
* 6798 12015
* 9373 9865
= 12017 1
+ 12015 12010
+ 9865 1
+ 17 11224
= 12020 12021
spec 5463 9882 5464
spec 12022 12010 12023
* 51 12015
* 112 12015
+ 12025 12026
* 51 9865
* 127 9865
+ 12028 12029
= 12030 1
+ 12015 12026
+ 9865 12029
= 12033 12020
= 12029 1
+ 9858 11532
+ 1 9883
= 11192 12037
spec 15 9858 1324
spec 12038 11532 12039
* 112 9882
+ 148 12041
* 127 9860
+ 146 12043
= 12044 1
+ 9858 12041
+ 9883 12043
= 12047 11192
= 12043 1
* 5 442
* 17 9853
= 12051 70
refl 12050
law 12053
subst 12052 442 9860 10260 12054
* 9858 17
* 9883 1
* 17 9729
= 12057 12058
spec 11260 112 11261
spec 12059 17 12060
* 148 17
* 146 112
= 12063 10355
refl 12062
law 12065
subst 12064 148 9858 10596 12066
= 1 12063
* 146 1
* 127 70
= 12069 12070
spec 10571 5 10572
spec 12071 17 12072
subst 12068 12062 12041 12073 12066
subst 12049 12062 12056 12067 12074
subst 12049 12056 12050 12061 12075
subst 12049 12050 11532 12055 12076
refl 12046
law 12078
subst 12048 12041 11532 12077 12079
+ 1 12043
= 12044 12081
refl 12042
law 12083
subst 12082 148 9858 10596 12084
subst 12045 12046 12036 12080 12085
* 127 25
+ 146 9729
= 12087 12088
* 225 8
+ 9731 9388
= 12090 12091
all 12092
spec 74 112 1324
spec 12093 5 12094
spec 12089 9882 12095
subst 12035 12042 12036 12086 12096
subst 12035 12036 12010 12040 12097
refl 12032
law 12099
subst 12034 12026 12010 12098 12100
+ 1 12029
= 12030 12102
= 12028 1
* 51 9882
+ 9691 12105
+ 914 10642
= 12107 1
+ 5 12105
+ 17 10642
= 12110 25
spec 56 9882 1324
refl 12109
law 12113
subst 12111 12105 9882 12112 12114
+ 1 10642
= 12107 12116
refl 12106
law 12118
subst 12117 9691 5 10656 12119
subst 12108 12109 12015 12115 12120
spec 10663 9882 10669
subst 12104 12106 12015 12121 12122
refl 12027
law 12124
subst 12103 12025 12015 12123 12125
subst 12031 12032 12019 12101 12126
spec 10764 12015 10765
subst 12018 12027 12019 12127 12128
subst 12018 12019 12012 12024 12129
* 6798 12002
* 9373 12004
= 12132 10762
= 12004 1
* 2661 5
* 6798 17
= 12136 1
+ 9691 69
+ 914 442
= 12139 1
+ 5 69
+ 17 442
= 12142 25
refl 12141
law 12144
subst 12143 69 9882 11433 12145
= 12139 11557
refl 12138
law 12148
subst 12147 9691 5 10656 12149
subst 12140 12141 12015 12146 12150
= 10743 10746
spec 9395 17 9396
spec 12152 5 12153
subst 12137 12138 12015 12151 12154
= 12004 11160
refl 12002
law 12157
subst 12156 168 2661 2686 12158
subst 12134 12135 12015 12155 12159
refl 12131
law 12161
subst 12133 12002 12015 12160 12162
* 1 12004
= 12005 12164
subst 12165 246 6798 6819 12008
subst 12014 12131 12016 12163 12166
subst 12014 12016 12012 12130 12167
subst 12013 12003 12012 12168 12008
+ 5 9858
* 2661 12170
+ 17 9883
* 6798 12172
= 12173 1
+ 9882 11532
+ 12170 12175
+ 9860 11631
+ 12172 12177
= 12178 1
+ 9858 12175
+ 5 12180
+ 9883 12177
+ 17 12182
= 12183 25
= 12182 1
+ 9882 12036
+ 9883 11631
+ 9860 12187
= 12188 11224
refl 12186
law 12190
subst 12189 12036 12010 12040 12191
+ 9883 11224
+ 9860 11192
= 12193 12194
+ 9998 8
+ 9998 1
+ 5 12197
= 12196 12198
all 12199
spec 34 9858 1324
spec 12200 9882 12201
spec 12195 11532 12202
subst 12185 12186 12011 12192 12203
refl 12181
law 12205
subst 12184 12180 12011 12204 12206
+ 12172 1
+ 17 11192
= 12208 12209
spec 5463 9858 5464
spec 12210 12175 12211
subst 12179 12181 12012 12207 12212
* 51 12170
* 17 12170
+ 12214 12215
* 51 12172
* 112 12172
+ 12217 12218
= 12219 1
+ 12170 12215
+ 12172 12218
= 12222 12208
= 12218 1
+ 69 11667
* 112 9883
+ 442 12226
= 12227 1
+ 9882 11667
+ 9860 12226
= 12230 11224
= 12226 1
* 9882 112
spec 11298 112 11299
* 442 127
= 12235 9721
refl 11677
law 12237
subst 12236 69 9882 11433 12238
= 1 12235
spec 11575 112 11576
subst 12240 11677 11667 12241 12238
subst 12232 11677 12233 12239 12242
subst 12232 12233 11532 12234 12243
refl 12229
law 12245
subst 12231 11667 11532 12244 12246
+ 1 12226
= 12227 12248
refl 12225
law 12250
subst 12249 69 9882 11433 12251
subst 12228 12229 12175 12247 12252
* 112 25
+ 442 386
= 12254 12255
spec 10085 5 10086
spec 12256 9858 12257
subst 12224 12225 12175 12253 12258
refl 12221
law 12260
subst 12223 12215 12175 12259 12261
+ 1 12218
= 12219 12263
= 12217 1
+ 9691 11335
* 51 9883
+ 914 12267
= 12268 1
+ 5 11335
+ 17 12267
= 12271 25
spec 56 9858 1324
refl 12270
law 12274
subst 12272 11335 9858 12273 12275
+ 1 12267
= 12268 12277
refl 12266
law 12279
subst 12278 9691 5 10656 12280
subst 12269 12270 12170 12276 12281
spec 10663 9858 10669
subst 12265 12266 12170 12282 12283
refl 12216
law 12285
subst 12264 12214 12170 12284 12286
subst 12220 12221 12176 12262 12287
spec 12152 12170 12153
subst 12174 12216 12176 12288 12289
subst 12174 12176 12012 12213 12290
* 2661 11854
* 6798 11845
= 12293 10743
= 11845 1
* 6798 5
* 9373 17
= 12297 1
+ 9691 148
+ 914 146
= 12300 1
+ 5 148
+ 17 146
= 12303 25
refl 12302
law 12305
subst 12304 148 9858 10596 12306
+ 1 146
= 12300 12308
refl 12299
law 12310
subst 12309 9691 5 10656 12311
subst 12301 12302 12170 12307 12312
spec 10764 5 10765
subst 12298 12299 12170 12313 12314
= 11845 11160
refl 11854
law 12317
subst 12316 246 6798 6819 12318
subst 12295 12296 12170 12315 12319
refl 12292
law 12321
subst 12294 11854 12170 12320 12322
* 1 11845
= 11999 12324
refl 11993
law 12326
subst 12325 168 2661 2686 12327
subst 12001 12292 12171 12323 12328
subst 12001 12171 12012 12291 12329
subst 12001 12012 12003 12169 12330
subst 12001 12003 1545 12009 12331
subst 12000 11993 1545 12332 12327
* 8238 1
= 12334 11872
= 1 11996
= 11996 1
* 586 246
* 12338 1545
* 593 223
* 12340 8238
* 1 8238
= 12341 12342
* 593 1
= 12344 11930
spec 66 586 1324
spec 12345 246 12346
refl 12339
law 12348
subst 12343 12338 1545 12347 12349
= 1 12341
* 12340 1
* 593 234
= 12352 12353
* 690 5
* 12355 1
* 690 59
= 12356 12357
all 12358
spec 86 586 1324
spec 12359 246 12360
spec 12354 1545 12361
subst 12351 12339 11994 12362 12349
subst 12337 12339 11812 12350 12363
refl 11994
law 12365
subst 12336 11994 11812 12364 12366
refl 11813
law 12368
subst 12335 11812 11994 12367 12369
subst 11998 1545 11993 12333 12370
* 11845 1
* 865 12372
* 11999 12344
= 12373 12374
* 800 59
* 690 1
* 231 12377
= 12376 12378
all 12379
* 226 17
* 12381 59
* 7460 70
= 12382 12383
all 12384
all 12385
spec 448 168 1324
spec 12386 586 12387
spec 12380 11854 12388
spec 12375 11855 12389
subst 11992 11995 11813 12371 12390
refl 11876
law 12392
subst 11991 11876 11813 12391 12393
refl 11870
law 12395
subst 11990 11813 11876 12394 12396
subst 11875 11878 11861 11988 12397
+ 11867 1
= 11868 12399
refl 11866
law 12401
subst 12400 11811 11814 1324 12402
subst 11869 11870 11861 12398 12403
+ 11847 1
* 8239 12405
+ 11867 11966
= 12406 12407
* 11835 8
+ 11836 11972
= 12409 12410
all 12411
spec 74 1546 1324
spec 12412 11856 12413
spec 12408 1 12414
subst 11864 11866 11861 12404 12415
mp 11862 11863 12416
intro 12417
mp 11853 11858 12418
intro 12419
mp 11844 1324 12420
intro 12421
gen 12422
mp 11817 11833 12423
intro 12424
dne 12425
mp 11810 1324 12426
intro 12427
gen 12428
mp 11735 11801 12429
intro 12430
dne 12431
mp 11732 1324 12432
intro 12433
gen 12434
mp 218 1324 12435
intro 12436
dne 12437
intro 12438
intro 12439
intro 12440
intro 12441
gen 12442
gen 12443
gen 12444
gen 12445
mp 490 11722 12446
intro 12447
* 9853 69
= 12449 1
* 112 83
* 112 69
* 127 12452
= 12453 1
* 112 10187
* 146 148
= 1 12456
spec 12071 70 12072
refl 444
law 12459
subst 12457 444 12455 12458 12460
= 12453 9729
= 12452 1
* 17 148
= 1 12464
= 12464 1
= 12464 70
refl 10187
law 12468
subst 12467 70 11160 11284 12469
subst 12466 11665 11528 11686 12470
subst 12465 10187 11528 12471 12469
* 17 64
= 12041 1
* 1 69
= 12050 59
refl 12475
law 12477
subst 12476 69 9882 11433 12478
* 11160 5
spec 11276 5 11277
* 70 5
= 12062 11160
refl 12482
law 12484
subst 12483 70 11160 11284 12485
= 1 12062
spec 11259 5 11289
subst 12487 12482 12473 12488 12485
subst 12474 12482 12480 12486 12489
subst 12474 12480 12475 12481 12490
subst 12474 12475 11528 12479 12491
= 12452 386
refl 83
law 12494
subst 12493 59 64 11252 12495
subst 12463 12473 11528 12492 12496
subst 12463 11528 10187 12472 12497
refl 12451
law 12499
subst 12462 83 10187 12498 12500
subst 12454 12455 444 12461 12501
spec 10570 59 10573
subst 12450 12451 444 12502 12503
gen 12504
gen 12505
gen 12506
gen 12507
mp 449 12448 12508
intro 12509
spec 431 1 1324
mp 377 12511 1324
* 168 1
* 17 11157
s 12514
= 12513 12515
imp 12516 89
all 12517
imp 12518 89
s 59
* 6 12520
= 12521 435
spec 12517 12520 1324
s 64
* 193 12524
* 1 1
* 1 12526
s 12527
= 12525 12528
subst 1676 5 193 1324 1764
s 6
* 6 5
s 12532
* 12531 12533
= 12534 1
+ 12526 12527
+ 12526 12536
+ 12526 12537
+ 1 12538
+ 1 12539
+ 1 12540
+ 51 12541
+ 51 12542
* 193 193
* 193 12544
s 12545
* 6 6
* 6 12547
s 12548
= 1 12549
= 12549 1
+ 12542 51
+ 433 434
+ 433 12553
+ 433 12554
+ 5 12555
+ 5 12556
+ 5 12557
+ 51 12558
+ 12559 51
= 12560 1
+ 12541 51
+ 51 12562
+ 12558 51
+ 51 12564
= 12565 341
= 12564 1
+ 51 12540
+ 1 12568
spec 10699 12540 10701
+ 12540 51
+ 1 12571
+ 12557 51
+ 5 12573
= 12574 8
= 12573 1
+ 51 12539
+ 1 12577
spec 10699 12539 10701
+ 12539 51
+ 1 12580
+ 12556 51
+ 5 12582
= 12583 8
= 12582 1
+ 51 12538
+ 1 12586
spec 10699 12538 10701
+ 12538 51
+ 1 12589
+ 12555 51
+ 5 12591
= 12592 8
= 12591 1
+ 51 12537
+ 12526 12595
+ 433 341
+ 433 1
+ 51 12598
= 12597 12599
+ 11157 8
+ 11157 1
+ 5 12602
= 12601 12603
all 12604
spec 34 12526 1324
spec 12605 51 12606
spec 12600 12537 12607
+ 12537 51
+ 12526 12609
+ 12554 51
+ 433 12611
= 12612 12598
= 12611 1
+ 51 12536
+ 12526 12615
spec 12600 12536 12607
+ 12536 51
+ 12526 12618
+ 12553 51
+ 433 12620
= 12621 12598
= 12620 1
+ 51 12527
+ 12526 12624
spec 12600 12527 12607
+ 12527 51
+ 12526 12627
+ 434 51
+ 433 12629
= 12630 12598
+ 434 1
+ 1 434
= 12632 12633
spec 15 12527 1324
spec 12634 51 12635
refl 12628
law 12637
subst 12631 12627 12624 12636 12638
+ 12553 1
+ 433 12632
= 12640 12641
+ 11157 5
+ 12643 1
= 12644 12601
all 12645
spec 23 12526 1324
spec 12646 12527 12647
spec 12642 51 12648
subst 12623 12628 12625 12639 12649
subst 12623 12625 12615 12626 12650
refl 12619
law 12652
subst 12622 12618 12615 12651 12653
+ 12554 1
+ 433 12640
= 12655 12656
spec 12646 12536 12647
spec 12657 51 12658
subst 12614 12619 12616 12654 12659
subst 12614 12616 12595 12617 12660
refl 12610
law 12662
subst 12613 12609 12595 12661 12663
+ 12555 1
+ 433 12655
= 12665 12666
spec 12646 12537 12647
spec 12667 51 12668
subst 12594 12610 12596 12664 12669
subst 12594 12596 12586 12608 12670
refl 12590
law 12672
subst 12593 12589 12586 12671 12673
+ 12556 1
+ 5 12665
= 12675 12676
spec 22 12538 9181
spec 12677 51 12678
subst 12585 12590 12587 12674 12679
subst 12585 12587 12577 12588 12680
refl 12581
law 12682
subst 12584 12580 12577 12681 12683
+ 12557 1
+ 5 12675
= 12685 12686
spec 22 12539 9181
spec 12687 51 12688
subst 12576 12581 12578 12684 12689
subst 12576 12578 12568 12579 12690
refl 12572
law 12692
subst 12575 12571 12568 12691 12693
+ 12558 1
+ 5 12685
= 12695 12696
spec 22 12540 9181
spec 12697 51 12698
subst 12567 12572 12569 12694 12699
subst 12567 12569 12542 12570 12700
refl 12563
law 12702
subst 12566 12562 12542 12701 12703
+ 12559 1
+ 51 12695
= 12705 12706
spec 11207 12541 11208
spec 12707 51 12708
subst 12561 12563 12543 12704 12709
s 12542
= 1 12560
+ 12542 0
s 12713
+ 12559 0
s 12715
= 12716 193
add0 12542
law 12718
refl 12714
law 12720
subst 12717 12713 12542 12719 12721
addS 12542 0
law 12723
subst 12561 12714 12711 12722 12724
refl 12552
law 12726
subst 12712 12552 12711 12725 12727
= 12549 193
= 12548 1
+ 1 12526
+ 1 12731
+ 51 12732
* 341 12733
+ 5 433
+ 5 12735
+ 51 12736
* 9391 12737
= 12738 1
+ 1 12537
+ 12733 12740
+ 5 12554
+ 12737 12742
= 12743 1
+ 12732 12740
+ 51 12745
+ 12736 12742
+ 51 12747
= 12748 341
= 12747 1
+ 12731 12740
+ 1 12751
+ 12735 12742
+ 5 12753
= 12754 8
= 12753 1
+ 12526 12740
+ 1 12757
+ 433 12742
+ 5 12759
= 12760 8
+ 433 8
+ 5 12598
= 12762 12763
spec 12605 1 12606
spec 12764 12537 12765
refl 12758
law 12767
subst 12761 12757 12539 12766 12768
+ 12735 1
= 12770 12763
spec 22 12526 9181
spec 12771 12740 12772
subst 12756 12758 12540 12769 12773
refl 12752
law 12775
subst 12755 12751 12540 12774 12776
+ 12736 1
+ 5 12770
= 12778 12779
spec 22 12731 9181
spec 12780 12740 12781
subst 12750 12752 12541 12777 12782
refl 12746
law 12784
subst 12749 12745 12541 12783 12785
+ 12737 1
+ 51 12778
= 12787 12788
spec 11207 12732 11208
spec 12789 12740 12790
subst 12744 12746 12542 12786 12791
* 51 12733
* 1 12733
+ 12793 12794
* 51 12737
* 5 12737
+ 12796 12797
= 12798 1
+ 12733 12794
+ 12737 12797
= 12801 12787
= 12797 1
* 1 12732
+ 52 12804
* 5 12736
+ 9231 12806
= 12807 1
+ 1 12804
+ 5 12806
= 12810 8
= 12806 1
* 1 12731
+ 12526 12813
* 5 12735
+ 433 12815
= 12816 12598
* 5 8
+ 433 59
= 12818 12819
spec 73 1 9285
spec 12820 12526 12821
refl 12814
law 12823
subst 12817 12813 12536 12822 12824
spec 12820 12731 12821
subst 12812 12814 12537 12825 12826
refl 12809
law 12828
subst 12811 12804 12537 12827 12829
+ 1 12806
= 12807 12831
refl 12805
law 12833
subst 12832 52 1 9293 12834
subst 12808 12809 12740 12830 12835
spec 9300 12732 9301
subst 12803 12805 12740 12836 12837
refl 12800
law 12839
subst 12802 12794 12740 12838 12840
+ 1 12797
= 12798 12842
= 12796 1
* 51 12732
+ 11332 12845
* 51 12736
+ 11332 12847
= 12848 1
+ 51 12845
+ 51 12847
= 12851 341
= 12847 1
* 51 12731
+ 55 12854
* 51 12735
+ 9691 12856
= 12857 1
+ 1 12854
+ 5 12856
= 12860 8
= 12856 1
* 51 12526
+ 55 12863
* 51 433
+ 9691 12865
= 12866 1
+ 1 12863
+ 5 12865
= 12869 8
spec 56 12526 1324
refl 12868
law 12872
subst 12870 12863 12526 12871 12873
+ 1 12865
= 12866 12875
refl 12864
law 12877
subst 12876 55 1 9788 12878
subst 12867 12868 12731 12874 12879
spec 10667 1 10668
spec 10666 12526 12881
subst 12862 12864 12731 12880 12882
refl 12859
law 12884
subst 12861 12854 12731 12883 12885
+ 1 12856
= 12857 12887
refl 12855
law 12889
subst 12888 55 1 9788 12890
subst 12858 12859 12732 12886 12891
spec 10666 12731 12881
subst 12853 12855 12732 12892 12893
refl 12850
law 12895
subst 12852 12845 12732 12894 12896
+ 1 12847
= 12848 12898
refl 12846
law 12900
subst 12899 11332 51 11347 12901
subst 12849 12850 12733 12897 12902
spec 11354 12732 11355
subst 12844 12846 12733 12903 12904
refl 12795
law 12906
subst 12843 12793 12733 12905 12907
subst 12799 12800 12741 12841 12908
spec 9395 1 9396
spec 9394 12733 12910
subst 12739 12795 12741 12909 12911
subst 12739 12741 12542 12792 12912
* 341 12544
* 9391 12547
= 12915 9392
= 12547 1
* 341 341
* 9391 9391
= 12919 1
+ 341 12731
spec 11206 12731 11788
* 1 341
+ 11352 12923
* 51 9391
* 5 9391
+ 12925 12926
= 12927 1
+ 341 12923
+ 9391 12926
= 12930 11205
= 12926 1
+ 52 12526
+ 9231 433
+ 1 433
= 12934 12935
refl 12933
law 12937
subst 12936 52 1 9293 12938
spec 9300 1 9301
subst 12932 12933 12731 12939 12940
refl 12929
law 12942
subst 12931 12923 12731 12941 12943
+ 1 12926
= 12927 12945
= 12925 1
+ 11332 9691
= 12948 1
+ 51 55
+ 51 9691
= 12951 341
refl 12950
law 12953
subst 12952 55 1 9788 12954
+ 1 9691
= 12948 12956
refl 11353
law 12958
subst 12957 11332 51 11347 12959
subst 12949 12950 341 12955 12960
spec 11354 1 11355
subst 12947 11353 341 12961 12962
refl 12924
law 12964
subst 12946 11352 341 12963 12965
subst 12928 12929 12921 12944 12966
spec 9394 341 12910
subst 12920 12924 12921 12967 12968
subst 12920 12921 12733 12922 12969
* 341 193
* 9391 6
= 12972 9392
refl 12971
law 12974
subst 12973 193 341 2772 12975
* 1 6
= 12547 12977
refl 12544
law 12979
subst 12978 193 341 2772 12980
subst 12917 12971 12918 12976 12981
subst 12917 12918 12733 12970 12982
refl 12914
law 12984
subst 12916 12544 12733 12983 12985
* 1 12547
= 12548 12987
refl 12545
law 12989
subst 12988 193 341 2772 12990
subst 12730 12914 12734 12986 12991
subst 12730 12734 12542 12913 12992
refl 12546
law 12994
subst 12729 12545 12542 12993 12995
subst 12551 12711 12552 12728 12996
subst 12551 12552 12543 12710 12997
subst 12550 12546 12543 12998 12995
+ 51 341
+ 51 12731
* 13000 13001
+ 51 9391
+ 51 12735
* 13003 13004
= 13005 1
+ 1 12740
+ 51 13007
+ 13001 13008
+ 5 12742
+ 51 13010
+ 13004 13011
= 13012 1
+ 12731 13008
+ 51 13014
+ 12735 13011
+ 51 13016
= 13017 341
= 13016 1
+ 12526 13008
+ 1 13020
+ 433 13011
+ 5 13022
= 13023 8
= 13022 1
+ 12526 13007
+ 51 13026
+ 433 13010
+ 51 13028
= 13029 341
= 13028 1
spec 12764 12740 12765
subst 13031 12758 12540 12769 13032
refl 13027
law 13034
subst 13030 13026 12540 13033 13035
spec 12600 13007 12607
subst 13025 13027 12568 13036 13037
refl 13021
law 13039
subst 13024 13020 12568 13038 13040
spec 12771 13008 12772
subst 13019 13021 12569 13041 13042
subst 13019 12569 12542 12570 13043
refl 13015
law 13045
subst 13018 13014 12542 13044 13046
+ 13004 1
+ 51 12770
= 13048 13049
spec 11207 12731 11208
spec 13050 13008 13051
subst 13013 13015 12543 13047 13052
* 51 13001
* 341 13001
+ 13054 13055
* 51 13004
* 9391 13004
+ 13057 13058
= 13059 1
+ 13001 13055
+ 13004 13058
= 13062 13048
= 13058 1
+ 1 12536
+ 13001 13065
+ 5 12553
+ 13004 13067
= 13068 1
+ 12731 13065
+ 51 13070
+ 12735 13067
+ 51 13072
= 13073 341
= 13072 1
+ 12526 13065
+ 1 13076
+ 433 13067
+ 5 13078
= 13079 8
spec 12764 12536 12765
refl 13077
law 13082
subst 13080 13076 12740 13081 13083
spec 12771 13065 12772
subst 13075 13077 13007 13084 13085
refl 13071
law 13087
subst 13074 13070 13007 13086 13088
spec 13050 13065 13051
subst 13069 13071 13008 13089 13090
* 1 13001
+ 13054 13092
* 5 13004
+ 13057 13094
= 13095 1
+ 13001 13092
+ 13004 13094
= 13098 13048
= 13094 1
+ 52 12813
+ 9231 12815
= 13102 1
+ 1 12813
+ 5 12815
= 13105 8
refl 13104
law 13107
subst 13106 12813 12536 12822 13108
+ 1 12815
= 13102 13110
refl 13101
law 13112
subst 13111 52 1 9293 13113
subst 13103 13104 13065 13109 13114
spec 9300 12731 9301
subst 13100 13101 13065 13115 13116
refl 13097
law 13118
subst 13099 13092 13065 13117 13119
+ 1 13094
= 13095 13121
= 13057 1
+ 11332 12854
+ 11332 12856
= 13125 1
+ 51 12854
+ 51 12856
= 13128 341
refl 13127
law 13130
subst 13129 12854 12731 12883 13131
= 13125 12887
refl 13124
law 13134
subst 13133 11332 51 11347 13135
subst 13126 13127 13001 13132 13136
spec 11354 12731 11355
subst 13123 13124 13001 13137 13138
refl 13093
law 13140
subst 13122 13054 13001 13139 13141
subst 13096 13097 13066 13120 13142
spec 9394 13001 12910
subst 13064 13093 13066 13143 13144
subst 13064 13066 13008 13091 13145
refl 13061
law 13147
subst 13063 13055 13008 13146 13148
+ 1 13058
= 13059 13150
refl 13056
law 13152
subst 13151 13054 13001 13139 13153
subst 13060 13061 13009 13149 13154
* 13003 1
+ 55 9392
= 13156 13157
spec 9395 341 9396
spec 13158 13001 13159
subst 13006 13056 13009 13155 13160
subst 13006 13009 12543 13053 13161
* 193 1
s 13163
* 13000 13164
* 13003 12533
= 13166 13156
= 12533 1
+ 12731 51
+ 12735 51
= 13170 1
+ 51 12526
+ 1 13172
spec 10699 12526 10701
+ 12526 51
+ 1 13175
+ 433 51
+ 5 13177
= 13178 8
= 12598 12935
spec 15 12526 1324
spec 13180 51 13181
refl 13176
law 13183
subst 13179 13175 13172 13182 13184
spec 12771 51 12772
subst 13171 13176 13173 13185 13186
subst 13171 13173 13001 13174 13187
s 12731
= 1 13170
+ 12731 0
s 13191
+ 12735 0
s 13193
= 13194 193
add0 12731
law 13196
refl 13192
law 13198
subst 13195 13191 12731 13197 13199
addS 12731 0
law 13201
subst 13171 13192 13189 13200 13202
refl 13169
law 13204
subst 13190 13169 13189 13203 13205
= 12533 193
= 12532 1
* 341 1
* 9391 5
= 13210 1
+ 55 12526
+ 9691 433
= 13213 12935
refl 13212
law 13215
subst 13214 55 1 9788 13216
spec 9394 1 12910
subst 13211 13212 12731 13217 13218
= 12532 64
refl 13163
law 13221
subst 13220 193 341 2772 13222
subst 13208 13209 12731 13219 13223
refl 13164
law 13225
subst 13207 13163 12731 13224 13226
subst 13168 13189 13169 13206 13227
subst 13168 13169 13001 13188 13228
refl 13165
law 13230
subst 13167 13164 13001 13229 13231
* 1 12533
= 12534 13233
s 193
= 12531 1
+ 341 51
+ 9391 51
= 13238 1
+ 51 2612
+ 51 2657
= 13241 341
refl 13240
law 13243
subst 13242 2612 341 2758 13244
spec 11206 51 11788
subst 13239 13240 13000 13245 13246
s 341
= 1 13238
+ 341 0
s 13250
+ 9391 0
s 13252
= 13253 193
add0 341
law 13255
refl 13251
law 13257
subst 13254 13250 341 13256 13258
addS 341 0
law 13260
subst 13239 13251 13248 13259 13261
refl 13237
law 13263
subst 13249 13237 13248 13262 13264
= 12531 193
refl 13235
law 13267
subst 13266 193 341 2772 13268
subst 13236 13248 13237 13265 13269
subst 13236 13237 13000 13247 13270
* 13235 13164
refl 13272
law 13273
subst 13234 13235 13000 13271 13274
subst 12535 13165 13002 13232 13275
subst 12535 13002 12543 13162 13276
subst 12535 12543 12546 12999 13277
subst 12529 193 5 12530 13278
mp 12522 12523 13279
intro 13280
mp 12519 1324 13281
intro 13282
gen 13283
mp 196 12512 13284
intro 13285
dne 13286
intro 13287
gen 13288
mp 441 12510 13289
intro 13290
spec 198 1 1324
spec 1788 1 1789
mp 377 13293 1324
mp 1786 13294 1975
intro 13295
mp 192 13292 13296
intro 13297
gen 13298
mp 432 13291 13299
intro 13300
= 8 246
imp 13302 89
all 13303
imp 13304 89
imp 13305 416
imp 377 13306
all 13307
imp 13308 420
imp 13309 89
imp 13310 89
imp 377 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 428 13316
all 13317
imp 6725 416
imp 377 13319
all 13320
imp 13321 200
imp 13322 89
imp 13323 89
imp 377 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
ind 428
= 59 168
imp 13331 89
all 13332
imp 13333 89
imp 6725 13334
imp 377 13335
all 13336
imp 102 89
imp 13337 13338
imp 13339 89
imp 13340 89
imp 345 13341
imp 13342 89
spec 13327 193 1324
mp 345 1324 2774
spec 2751 1 2752
spec 2750 0 13346
mp 377 13347 1324
mp 6725 13348 1324
mp 2727 2728 13349
intro 13350
dne 13351
intro 13352
intro 13353
gen 13354
mp 13337 1324 13355
mp 102 13356 8573
intro 13357
mp 13340 13345 13358
intro 13359
mp 13343 13344 13360
intro 13361
mp 13329 13330 13362
= 8 223
imp 13364 89
all 13365
imp 13366 89
imp 13367 416
imp 377 13368
all 13369
imp 635 89
imp 13370 13371
imp 13372 89
imp 13373 89
imp 377 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
* 5 168
= 341 13380
imp 13381 89
all 13382
imp 13383 89
* 17 246
= 59 13385
imp 13386 89
all 13387
imp 13388 89
imp 13305 13389
imp 377 13390
all 13391
= 113 13380
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
imp 13392 13397
imp 13398 89
imp 13399 89
imp 13384 13400
imp 13401 89
spec 13377 12977 1324
= 341 168
imp 13404 89
all 13405
imp 13406 89
spec 384 1 1324
spec 383 6 13408
mp 377 13409 1324
spec 345 5 1324
mp 13407 13410 13411
mp 13384 1324 13412
= 1 168
imp 13414 89
= 70 112
imp 13416 89
all 13417
imp 13418 89
= 70 148
imp 13420 89
all 13421
imp 13422 89
imp 13419 13423
spec 397 1 1324
spec 396 5 13425
spec 13424 168 13426
imp 457 505
imp 377 13428
spec 13429 1 1324
mp 377 13430 1324
spec 399 17 1940
spec 209 168 1938
mp 13305 13433 1324
mp 13415 13434 1324
mp 263 13432 13435
mp 412 13431 13436
mp 416 13427 13437
mp 13389 1324 13438
intro 13439
= 64 13380
spec 13387 5 1324
= 11160 13385
subst 993 1 168 1324 1949
* 1 246
= 251 13445
spec 66 168 1324
spec 13446 5 13447
subst 13443 168 1 13444 13448
mp 13441 13442 13449
intro 13450
mp 13389 1324 13451
intro 13452
mp 13415 13440 13453
intro 13454
dne 13455
intro 13456
intro 13457
gen 13458
mp 13392 1324 13459
= 8 13380
imp 13461 89
all 13462
imp 13463 89
spec 2914 1 2915
spec 8738 12977 13465
mp 121 13466 1324
spec 407 1 1324
spec 406 6 13468
mp 13407 13469 13411
mp 13464 13467 13470
mp 13396 13460 13471
intro 13472
mp 13399 13413 13473
intro 13474
mp 13402 13403 13475
intro 13476
intro 13477
mp 121 1324 1324
intro 13479
intro 13480
mp 421 1324 13481
intro 13482
dne 13483
mp 121 13478 13484
intro 13485
mp 419 1324 1324
intro 13487
intro 13488
mp 421 1324 13489
intro 13490
dne 13491
mp 419 13486 13492
intro 13493
mp 422 1324 1324
intro 13495
intro 13496
mp 424 1324 13497
intro 13498
dne 13499
mp 422 13494 13500
intro 13501
mp 424 1324 7915
intro 13503
dne 13504
mp 377 13502 13505
intro 13506
mp 425 13507 1324
mp 13379 1324 13508
intro 13509
gen 13510
mp 427 1324 13511
intro 13512
dne 13513
intro 13514
gen 13515
mp 13318 13363 13516
gen 13517
mp 430 13301 13518
intro 13519
+ 9234 1
= 13521 69
imp 13522 89
all 13523
imp 13524 89
= 25 9234
imp 13526 89
all 13527
imp 13528 89
= 113 10071
imp 13530 89
all 13531
imp 13532 89
+ 10071 1
= 13534 5
imp 13535 89
all 13536
imp 13537 89
imp 13538 121
imp 13533 13539
spec 8739 9231 8740
spec 13540 59 13541
= 5 9231
spec 3201 9231 3202
= 1 9234
refl 9231
law 13546
subst 13545 9231 5 9257 13547
mp 13543 13544 13548
mp 13529 13542 13549
= 13534 148
imp 13551 89
all 13552
imp 13553 89
imp 377 13554
imp 10861 13555
= 147 10082
imp 13557 89
all 13558
imp 13559 89
imp 108 13560
imp 8780 13561
all 13562
* 225 17
+ 13564 1
= 13565 148
imp 13566 89
all 13567
imp 13568 89
imp 108 13569
imp 3515 13570
all 13571
all 13572
spec 157 5 1324
spec 13573 5 13574
spec 13563 51 13575
spec 13556 1 13576
mp 7946 13577 7948
mp 377 13578 1324
mp 13525 13550 13579
intro 13580
gen 13581
gen 13582
mp 408 13520 13583
intro 13584
= 2742 2657
imp 13586 89
all 13587
imp 13588 89
= 9950 18
imp 13590 89
all 13591
imp 13592 89
imp 13593 8736
all 13594
spec 166 5 1324
spec 13595 1 13596
spec 164 51 13597
= 169 2657
imp 13599 89
all 13600
imp 13601 89
= 2742 168
imp 13603 89
all 13604
imp 13605 89
+ 2662 1
= 13607 246
imp 13608 89
all 13609
imp 13610 89
= 13607 5
imp 13612 89
all 13613
imp 13614 89
imp 1450 13615
imp 13611 13616
+ 6796 1
= 13618 17
imp 13619 89
all 13620
imp 13621 89
= 13618 5
imp 13623 89
all 13624
imp 13625 89
imp 108 13626
imp 13622 13627
all 13628
spec 125 2657 1324
spec 13629 6 13630
spec 13617 2612 13631
= 2657 6
imp 11768 13615
spec 110 2657 1324
spec 13634 6 13635
refl 6
law 13637
subst 13414 6 9391 11781 13638
subst 11768 9391 6 13639 11766
mp 13633 13636 13640
mp 13606 13632 13641
= 7 2657
imp 13643 89
all 13644
imp 13645 89
= 665 168
imp 13647 89
all 13648
imp 13649 89
imp 186 1450
imp 13650 13651
spec 8008 193 8009
spec 13652 2612 13653
mp 173 13654 1324
= 193 2612
imp 2755 186
spec 110 193 1324
spec 13657 2612 13658
mp 13656 13659 2773
mp 13646 13655 13660
mp 13602 13642 13661
mp 13589 13598 13662
intro 13663
gen 13664
gen 13665
mp 401 13585 13666
intro 13667
= 9729 442
imp 13669 89
all 13670
imp 13671 89
* 112 64
= 13673 69
spec 13670 64 1324
* 127 9882
= 13676 1
* 386 5
* 10082 17
= 13679 11160
refl 13678
law 13681
subst 13680 386 17 1324 13682
= 1 13679
spec 10571 1 10572
spec 10117 5 13685
subst 13684 13678 13673 13686 13682
subst 13677 13678 69 13683 13687
mp 13674 13675 13688
intro 13689
mp 13672 1324 13690
intro 13691
gen 13692
mp 389 1324 13693
intro 13694
dne 13695
intro 13696
gen 13697
gen 13698
gen 13699
mp 398 13668 13700
intro 13701
+ 11332 1
= 13703 69
imp 13704 89
all 13705
imp 13706 89
= 341 11332
imp 13708 89
all 13709
imp 13710 89
= 13703 5
imp 13712 89
all 13713
imp 13714 89
imp 13715 377
imp 13711 13716
spec 2751 11332 2752
spec 13717 59 13718
= 51 11332
= 51 1
imp 13721 377
spec 110 51 1324
spec 13722 11332 13723
= 1 11332
refl 11332
law 13726
subst 13725 11332 51 11347 13727
mp 13720 13724 13728
mp 13711 13719 13729
= 13703 148
imp 13731 89
all 13732
imp 13733 89
imp 377 13734
imp 567 13735
= 8799 10082
imp 13737 89
all 13738
imp 13739 89
imp 108 13740
imp 453 13741
all 13742
spec 8814 5 8815
spec 13743 51 13744
spec 13736 1 13745
mp 373 13746 1324
mp 377 13747 1324
mp 13707 13730 13748
intro 13749
intro 13750
gen 13751
gen 13752
mp 385 13702 13753
intro 13754
imp 301 89
all 13756
+ 544 5
= 13758 17
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 325 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
* 193 5
spec 357 13769 1324
spec 13768 17 13770
imp 333 89
all 13772
imp 13773 89
spec 13772 1 1324
= 13758 225
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 325 13780
imp 13781 89
imp 13782 333
* 470 1
+ 13784 5
= 13785 586
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 7622 13790
imp 13791 89
imp 13792 7978
all 13793
= 294 593
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 283 13799
imp 13800 89
= 593 285
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 283 13806
imp 13807 89
imp 13801 13808
all 13809
all 13810
spec 362 112 1324
spec 13811 17 13812
spec 13794 5 13813
spec 13783 1 13814
mp 301 13815 1324
mp 292 13775 13816
intro 13817
mp 13774 1324 13818
intro 13819
gen 13820
mp 13757 13771 13821
intro 13822
dne 13823
gen 13824
gen 13825
gen 13826
mp 369 13755 13827
intro 13828
mp 283 1324 1324
intro 13830
intro 13831
mp 300 1324 13832
intro 13833
dne 13834
mp 283 1324 13835
mp 298 1324 1324
intro 13837
intro 13838
mp 300 1324 13839
intro 13840
dne 13841
spec 316 1 1324
= 225 1
+ 8677 17
= 13845 42
= 544 313
spec 66 279 1324
spec 13847 1 13848
refl 294
law 13850
subst 13846 293 284 13849 13851
= 1 13845
subst 13853 294 127 1324 13851
subst 13844 294 285 13852 13854
mp 286 13843 13855
intro 13856
mp 318 1324 13857
intro 13858
gen 13859
mp 297 13842 13860
intro 13861
dne 13862
mp 289 13836 13863
intro 13864
intro 13865
gen 13866
gen 13867
gen 13868
gen 13869
mp 363 13829 13870
intro 13871
= 264 168
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 263 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 356 13882
all 13883
= 7 168
imp 13885 89
all 13886
imp 13887 89
+ 12513 5
= 13889 0
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 13888 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
ind 356
+ 58 0
= 13901 0
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 345 13906
imp 13907 89
spec 13897 0 1324
* 193 0
+ 13910 0
= 13911 0
spec 13903 0 1324
* 6 0
+ 13914 0
= 13915 1
mul0 193
law 13917
add0 13910
law 13919
subst 13916 13910 0 13918 13920
mp 13912 13913 13921
intro 13922
mp 13905 13345 13923
intro 13924
mp 13908 13909 13925
intro 13926
mp 13899 13900 13927
+ 234 5
= 13929 246
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 1630 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
mp 350 1324 1324
intro 13940
intro 13941
mp 352 1324 13942
intro 13943
dne 13944
+ 11919 5
= 13946 223
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 1993 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
= 6 246
imp 13957 89
+ 1326 1
= 13959 223
imp 13960 89
all 13961
imp 13962 89
+ 234 168
= 13964 246
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
imp 13963 13969
imp 13970 89
spec 13954 6 1324
imp 11765 89
+ 774 1
= 13974 5
imp 13975 89
all 13976
imp 13977 89
imp 13973 13978
imp 1450 13979
spec 210 6 1324
spec 13980 246 13981
mp 7954 13982 1324
mp 13958 13983 1324
mp 13963 1324 13984
+ 251 6
= 13986 168
spec 13966 1 1324
+ 231 168
= 13989 1
s 264
+ 231 17
s 13992
= 13993 193
refl 13991
law 13995
subst 13994 264 17 1324 13996
addS 251 5
law 13998
subst 13990 13991 168 13997 13999
mp 13987 13988 14000
intro 14001
mp 13968 13985 14002
intro 14003
mp 13971 13972 14004
intro 14005
mp 13956 1324 14006
intro 14007
+ 234 0
= 14009 246
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
imp 8788 14014
imp 14015 89
spec 13954 0 1324
spec 345 112 1324
mp 8788 1324 14018
* 246 193
+ 14020 0
= 14021 168
spec 14011 193 1324
* 223 6
+ 14024 0
= 14025 1
+ 251 246
+ 231 223
= 14028 1
+ 64 1
+ 64 168
= 14030 14031
subst 13414 6 246 1324 13638
subst 6799 246 6 14033 6821
+ 58 6
refl 14035
law 14036
subst 14032 6 246 14034 14037
subst 14029 13986 168 14000 14038
mulS 246 1
law 14040
add0 14020
law 14042
subst 14026 14020 14027 14041 14043
subst 14026 14027 168 14039 14044
mp 14022 14023 14045
intro 14046
mp 14013 14019 14047
intro 14048
mp 14016 14017 14049
intro 14050
mp 13956 1324 14051
intro 14052
mp 13958 14008 14053
intro 14054
dne 14055
mp 13956 1324 14056
intro 14057
gen 14058
mp 349 13945 14059
intro 14060
dne 14061
intro 14062
mp 263 1324 1324
intro 14064
intro 14065
mp 352 1324 14066
intro 14067
dne 14068
mp 263 14063 14069
mp 13939 1324 14070
intro 14071
gen 14072
mp 355 1324 14073
intro 14074
dne 14075
intro 14076
gen 14077
mp 13884 13928 14078
gen 14079
mp 358 13872 14080
intro 14081
imp 97 345
spec 175 0 1324
spec 14083 1 14084
mp 97 14085 1458
gen 14086
mp 346 14082 14087
intro 14088
+ 544 17
= 14090 225
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 312 14095
imp 14096 89
+ 8841 112
= 14098 586
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 8658 14103
imp 14104 89
= 7 8053
imp 14106 89
all 14107
imp 14108 89
+ 8841 5
= 14110 586
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 14109 14115
imp 14116 89
imp 14117 2659
imp 14105 14118
+ 8853 17
= 14120 593
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 8092 14125
imp 14126 89
= 7 8088
imp 14128 89
all 14129
imp 14130 89
+ 8853 5
= 14132 593
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 14131 14137
imp 14138 89
imp 14139 104
imp 14127 14140
all 14141
= 252 690
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 250 14147
imp 14148 89
= 264 690
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
imp 263 14154
imp 14155 89
imp 14156 104
imp 14149 14157
all 14158
all 14159
spec 276 127 1324
spec 14160 278 14161
spec 14142 5 14162
spec 14119 1 14163
+ 8058 5
= 586 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 14109 14170
imp 14171 89
imp 14172 14117
+ 8875 5
= 14174 593
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 592 14179
imp 14180 89
imp 602 14181
all 14182
= 294 690
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
imp 283 14188
imp 14189 89
imp 1618 14190
all 14191
all 14192
spec 305 127 1324
spec 14193 112 14194
spec 14183 17 14195
spec 14173 5 14196
mp 321 14197 1324
mp 14097 14164 14198
spec 14173 1 14196
mp 333 14200 1324
mp 13782 14199 14201
intro 14202
intro 14203
gen 14204
gen 14205
gen 14206
gen 14207
gen 14208
mp 340 14089 14209
intro 14210
mp 291 1324 13832
intro 14212
dne 14213
mp 283 1324 14214
spec 14092 1 1324
= 13845 1
subst 14217 285 127 8603 13852
mp 295 14216 14218
intro 14219
mp 14094 1324 14220
intro 14221
gen 14222
mp 288 8596 14223
intro 14224
dne 14225
mp 298 14215 14226
intro 14227
intro 14228
gen 14229
gen 14230
gen 14231
gen 14232
mp 306 14211 14233
intro 14234
imp 236 89
all 14236
= 112 17
= 232 13992
= 6801 2664
= 127 112
imp 14240 14241
= 9404 13
= 225 5
imp 14243 14244
all 14245
spec 46 112 1324
spec 14246 17 14247
spec 14242 231 14248
+ 12381 127
= 14250 1
= 586 1
+ 11919 112
+ 12381 112
= 14253 14254
imp 412 2659
imp 121 14256
spec 214 5 1324
spec 14257 1 14258
= 665 226
imp 14260 89
all 14261
imp 14262 89
= 224 2165
imp 14264 89
all 14265
imp 14266 89
+ 7460 112
= 14268 586
+ 11919 127
= 14270 586
imp 14271 204
imp 14269 14272
imp 14267 14273
= 1744 3461
imp 14275 89
all 14276
imp 14277 89
+ 7572 127
= 14279 593
* 2165 1
+ 14281 225
= 14282 593
imp 14283 204
imp 14280 14284
imp 14278 14285
all 14286
= 2166 3554
imp 14288 89
all 14289
imp 14290 89
+ 7768 225
= 14292 690
* 3461 1
+ 14294 17
= 14295 690
imp 14296 204
imp 14293 14297
imp 14291 14298
all 14299
all 14300
= 224 3593
imp 14302 89
all 14303
imp 14304 89
* 3554 5
+ 14306 112
= 14307 754
* 3554 1
+ 14309 17
= 14310 754
imp 14311 204
imp 14308 14312
imp 14305 14313
all 14314
all 14315
all 14316
= 232 761
= 235 761
imp 14319 204
imp 14318 14320
imp 230 14321
all 14322
all 14323
all 14324
all 14325
spec 244 225 1324
spec 14326 127 14327
spec 14317 17 14328
spec 14301 112 14329
spec 14287 1 14330
spec 14274 5 14331
mp 14263 14332 1324
mp 236 14333 1324
mp 233 14334 1324
mp 108 14259 14335
= 1744 2165
imp 14337 89
all 14338
imp 14339 89
= 14250 586
= 14253 586
imp 14342 412
imp 14341 14343
imp 14340 14344
= 2166 3461
imp 14346 89
all 14347
imp 14348 89
+ 7572 225
= 14350 593
+ 14281 127
= 14352 593
imp 14353 204
imp 14351 14354
imp 14349 14355
all 14356
= 3630 3554
imp 14358 89
all 14359
imp 14360 89
+ 7768 586
= 14362 690
imp 14363 14297
imp 14361 14364
all 14365
all 14366
spec 14317 112 14328
spec 14367 17 14368
spec 14357 5 14369
spec 14345 1 14370
mp 230 14371 1324
mp 233 14372 1324
mp 236 14373 1324
mp 204 14336 14374
subst 1676 5 1 14375 1764
subst 993 1 5 14376 1949
refl 13992
law 14378
subst 14255 5 1 14377 14379
= 1 14268
refl 235
law 14382
subst 14381 235 225 1324 14383
subst 14252 235 13992 14380 14384
subst 14251 225 13992 14385 1324
mp 14239 14249 14386
mp 14238 1324 14387
intro 14388
gen 14389
mp 14237 1324 14390
intro 14391
dne 14392
mp 37 1324 14393
intro 14394
gen 14395
mp 255 1324 14396
intro 14397
dne 14398
intro 14399
mp 268 1324 1324
intro 14401
intro 14402
mp 270 1324 14403
intro 14404
dne 14405
mp 268 14400 14406
intro 14407
mp 270 1324 14066
intro 14409
dne 14410
mp 263 14408 14411
intro 14412
mp 271 14413 1324
intro 14414
mp 256 1324 1324
intro 14416
intro 14417
mp 258 1324 14418
intro 14419
dne 14420
mp 256 14415 14421
intro 14422
mp 250 1324 1324
intro 14424
intro 14425
mp 258 1324 14426
intro 14427
dne 14428
mp 250 14423 14429
intro 14430
mp 259 14431 1324
intro 14432
intro 14433
gen 14434
gen 14435
gen 14436
gen 14437
mp 277 14235 14438
intro 14439
s 14250
+ 14441 1
= 14442 14250
imp 14443 89
all 14444
imp 14445 89
spec 181 232 1324
+ 14268 1
= 14448 14250
imp 14449 89
all 14450
imp 14451 89
= 14442 14268
imp 14453 89
all 14454
imp 14455 89
* 2165 112
+ 14457 225
s 14458
+ 14459 1
* 2165 17
+ 14461 127
= 14460 14462
imp 14463 89
all 14464
imp 14465 89
+ 14462 1
= 14467 5
imp 14468 89
all 14469
imp 14470 89
= 14460 5
imp 14472 89
all 14473
imp 14474 89
imp 14471 14475
imp 14466 14476
* 3461 127
+ 14478 586
s 14479
+ 14480 1
= 14481 17
imp 14482 89
all 14483
imp 14484 89
= 14481 5
imp 14486 89
all 14487
imp 14488 89
imp 108 14489
imp 14485 14490
all 14491
s 232
spec 125 14493 1324
spec 14492 235 14494
spec 14477 232 14495
+ 12381 226
+ 14497 1
= 14498 14268
imp 14499 89
all 14500
imp 14501 89
= 14442 14497
imp 14503 89
all 14504
imp 14505 89
+ 14457 2165
= 14460 14507
imp 14508 89
all 14509
imp 14510 89
+ 14507 1
= 14512 5
imp 14513 89
all 14514
imp 14515 89
imp 14516 14475
imp 14511 14517
spec 14492 14028 14494
spec 14518 235 14519
+ 12381 223
+ 14521 1
= 14522 14497
imp 14523 89
all 14524
imp 14525 89
= 14442 14521
imp 14527 89
all 14528
imp 14529 89
+ 14457 226
= 14460 14531
imp 14532 89
all 14533
imp 14534 89
+ 14531 1
= 14536 5
imp 14537 89
all 14538
imp 14539 89
imp 14540 14475
imp 14535 14541
+ 231 246
spec 14492 14543 14494
spec 14542 14028 14544
= 14493 14543
= 14441 1
imp 14547 14475
spec 110 14493 1324
spec 14548 14543 14549
= 1 14521
addS 231 112
law 14552
refl 14543
law 14554
subst 14551 14543 14493 14553 14555
mp 14546 14550 14556
mp 14530 14545 14557
+ 12381 1
= 14559 12381
imp 14560 89
all 14561
imp 14562 89
+ 14457 1
= 14564 14457
imp 14565 89
all 14566
imp 14567 89
+ 14457 5
= 14536 14569
imp 14570 89
all 14571
imp 14572 89
imp 1752 14573
imp 14568 14574
+ 14478 1
= 14576 14478
imp 14577 89
all 14578
imp 14579 89
+ 14478 17
+ 14581 1
+ 14478 5
= 14582 14583
imp 14584 89
all 14585
imp 14586 89
imp 108 14587
imp 14580 14588
all 14589
* 3554 225
+ 14591 1
= 14592 112
imp 14593 89
all 14594
imp 14595 89
+ 14591 17
+ 14597 1
= 14598 135
imp 14599 89
all 14600
imp 14601 89
imp 108 14602
imp 14596 14603
all 14604
all 14605
spec 144 231 1324
spec 14606 231 14607
spec 14590 246 14608
spec 14575 223 14609
spec 92 231 1324
mp 14563 14610 14611
mp 230 14612 1324
mp 14526 14558 14613
mp 14506 14520 14614
+ 7460 1
= 14616 14268
imp 14617 89
all 14618
imp 14619 89
= 14498 7460
imp 14621 89
all 14622
imp 14623 89
= 14512 14461
imp 14625 89
all 14626
imp 14627 89
+ 14461 1
= 14629 5
imp 14630 89
all 14631
imp 14632 89
imp 14633 14516
imp 14628 14634
+ 14478 3461
+ 14636 1
= 14637 17
imp 14638 89
all 14639
imp 14640 89
= 14637 5
imp 14642 89
all 14643
imp 14644 89
imp 108 14645
imp 14641 14646
all 14647
spec 125 14028 1324
spec 14648 234 14649
spec 14635 235 14650
* 226 168
+ 14652 1
= 14653 7460
imp 14654 89
all 14655
imp 14656 89
= 14498 14652
imp 14658 89
all 14659
imp 14660 89
* 2165 246
= 14512 14662
imp 14663 89
all 14664
imp 14665 89
+ 14662 1
= 14667 5
imp 14668 89
all 14669
imp 14670 89
imp 14671 14516
imp 14666 14672
spec 14648 14024 14649
spec 14673 234 14674
= 14028 14024
= 14497 1
imp 14677 14516
spec 110 14028 1324
spec 14678 14024 14679
= 1 14652
mulS 223 5
law 14682
refl 14024
law 14684
subst 14681 14024 14028 14683 14685
mp 14676 14680 14686
mp 14661 14675 14687
= 1744 226
imp 14689 89
all 14690
imp 14691 89
= 2166 2165
imp 14693 89
all 14694
imp 14695 89
= 14667 7572
imp 14697 89
all 14698
imp 14699 89
imp 1450 14700
imp 14696 14701
= 3630 3461
imp 14703 89
all 14704
imp 14705 89
* 3461 17
+ 14707 1
= 14708 7768
imp 14709 89
all 14710
imp 14711 89
imp 108 14712
imp 14706 14713
all 14714
= 3643 112
imp 14716 89
all 14717
imp 14718 89
* 3554 17
+ 14720 1
= 14721 148
imp 14722 89
all 14723
imp 14724 89
imp 108 14725
imp 14719 14726
all 14727
all 14728
spec 157 223 1324
spec 14729 223 14730
spec 14715 6 14731
spec 14702 1 14732
spec 92 223 1324
mp 14692 14733 14734
mp 186 14735 1324
mp 14657 14688 14736
mp 14624 14651 14737
= 235 235
spec 14618 17 1324
mp 14739 14740 14383
intro 14741
mp 14620 14738 14742
mp 14502 14615 14743
mp 14456 14496 14744
= 235 232
= 14268 1
imp 14747 14471
spec 110 235 1324
spec 14748 232 14749
= 1 14250
refl 232
law 14752
subst 14751 232 225 1324 14753
subst 14747 225 232 14754 1324
mp 14746 14750 14755
mp 14452 14745 14756
mp 14446 14447 14757
intro 14758
imp 204 89
spec 221 1 1324
spec 220 5 14761
mp 14760 14762 1324
mp 186 14759 14763
intro 14764
dne 14765
intro 14766
intro 14767
intro 14768
gen 14769
gen 14770
gen 14771
gen 14772
gen 14773
gen 14774
mp 245 14440 14775
intro 14776
imp 993 89
spec 209 5 1938
imp 420 412
spec 206 5 1324
spec 14780 1 14781
mp 200 14782 1324
mp 204 14779 14783
subst 993 1 5 1324 1949
mp 104 3203 14785
mp 108 1324 14786
intro 14787
mp 14778 14784 14788
intro 14789
gen 14790
gen 14791
mp 222 14777 14792
intro 14793
spec 8008 1 8009
spec 1452 5 14795
spec 8335 1 8336
mp 108 14797 1324
mp 187 14798 1324
mp 186 14796 14799
mp 204 14800 1324
mp 7994 7995 14801
intro 14802
dne 14803
intro 14804
intro 14805
gen 14806
gen 14807
mp 215 14794 14808
intro 14809
mp 192 13292 1324
spec 718 1 1324
+ 223 5
= 14813 1
= 1 133
refl 135
law 14816
subst 14815 135 17 1324 14817
subst 1915 17 135 14818 6789
= 14813 128
+ 51 2664
+ 112 193
+ 127 6
= 1 14823
= 14823 1
+ 112 341
+ 127 9391
= 14827 1
+ 51 113
+ 51 7380
= 14830 341
spec 6802 1 6803
refl 14829
law 14833
subst 14831 113 2664 14832 14834
+ 127 341
+ 51 128
= 14836 14837
spec 9633 51 9634
spec 14838 1 14839
subst 14828 14829 14821 14835 14840
= 14823 128
refl 14822
law 14843
subst 14842 193 341 2772 14844
subst 14825 14826 14821 14841 14845
subst 14824 14822 14821 14846 14844
+ 6798 1
+ 9373 5
= 14849 1
+ 9373 1
= 14851 14837
spec 11207 112 11208
spec 14852 1 14853
subst 14850 14829 14821 14835 14854
= 14813 13
refl 665
law 14857
subst 14856 246 6798 6819 14858
subst 14814 14848 14821 14855 14859
subst 14814 14821 14822 14847 14860
subst 14820 193 5 12530 14861
subst 14814 135 17 14819 14862
mp 1443 14812 14863
intro 14864
mp 720 1324 14865
intro 14866
gen 14867
mp 196 14811 14868
intro 14869
dne 14870
mp 1446 1324 14871
intro 14872
= 112 1
= 112 113
subst 14875 0 1 1975 5096
subst 14874 25 5 1324 14876
mp 37 1324 14877
intro 14878
dne 14879
mp 1446 1324 14880
intro 14881
mp 192 14873 14882
intro 14883
dne 14884
mp 1446 1324 14885
intro 14886
gen 14887
mp 107 1324 14888
intro 14889
dne 14890
intro 14891
intro 14892
gen 14893
gen 14894
mp 211 14810 14895
intro 14896
imp 186 89
imp 14898 6716
all 14899
imp 206 14900
all 14901
imp 97 89
imp 14903 6725
all 14904
ind 206
mp 97 1324 1458
intro 14907
dne 14908
intro 14909
gen 14910
mp 14905 14906 14911
spec 175 1 1324
spec 174 17 14913
imp 13371 457
spec 14915 1 1324
= 224 6
imp 14917 89
all 14918
imp 14919 89
imp 635 14920
spec 175 17 1324
spec 14921 1 14922
mp 121 14923 1324
subst 1741 193 5 12530 14924
mp 1446 1324 14925
intro 14926
mp 420 14916 14927
mp 412 14914 14928
subst 13367 193 5 12530 14929
mp 6759 1324 14930
intro 14931
gen 14932
mp 196 14811 14933
intro 14934
dne 14935
mp 6716 1324 14936
intro 14937
spec 97 6 1324
subst 13305 0 1 1975 14939
mp 6716 1324 14940
intro 14941
mp 192 14938 14942
intro 14943
dne 14944
intro 14945
gen 14946
intro 14947
gen 14948
mp 14902 14912 14949
mp 207 14897 14950
intro 14951
= 193 0
imp 14953 89
= 6 193
imp 14955 89
all 14956
imp 14957 89
imp 14954 14958
imp 198 14959
all 14960
= 0 0
imp 14962 89
= 0 193
imp 14964 89
all 14965
imp 14966 89
imp 14963 14967
ind 198
refl 0
law 14970
mp 14962 1324 14971
intro 14972
dne 14973
intro 14974
mp 14968 14969 14975
= 193 193
spec 14956 1 1324
refl 193
law 14979
mp 14977 14978 14980
intro 14981
intro 14982
intro 14983
gen 14984
mp 14961 14976 14985
mp 199 14952 14986
intro 14987
mp 186 14796 1324
spec 109 5 6730
subst 1676 5 1 1324 1764
mp 993 14990 14991
mp 204 14989 14992
mp 7994 7995 14993
intro 14994
intro 14995
gen 14996
gen 14997
mp 190 14988 14998
intro 14999
nz 1
law 15001
+ 5 193
= 15003 1761
+ 1 6
= 15005 1723
= 6 0
imp 15006 15007
+ 1 168
= 15009 13
= 168 5
imp 15010 15011
all 15012
spec 46 193 1324
spec 15013 0 15014
spec 15008 5 15015
+ 17 6
= 15017 1
= 1 2672
refl 1761
law 15020
subst 15019 1761 5 11771 15021
subst 11750 5 1761 15022 1324
+ 17 9391
= 15024 1
+ 17 341
= 15026 11759
spec 9476 51 9477
spec 15027 1 15028
subst 15025 10698 11747 11757 15029
= 15017 25
refl 15003
law 15032
subst 15031 193 341 2772 15033
subst 15018 10697 11747 15030 15034
subst 15018 11747 7 11786 15035
subst 15018 7 1761 15023 15036
mp 15004 15016 15037
mp 14953 15002 15038
mp 89 1324 15039
intro 15040
gen 15041
mp 179 1324 15042
intro 15043
dne 15044
intro 15045
gen 15046
mp 182 15000 15047
intro 15048
spec 13648 1 1324
= 7356 193
refl 25
law 15052
subst 1295 25 5 1324 15053
subst 1676 5 25 15054 1764
= 7356 1
+ 51 42
s 25
= 1 7357
= 7357 1
+ 42 51
+ 3485 51
= 15062 1
+ 1 2661
spec 10699 17 10701
+ 1 2649
+ 5 2662
= 15067 8
refl 15066
law 15069
subst 15068 2649 2661 2667 15070
+ 3485 1
= 15072 9474
spec 22 17 9181
spec 15073 51 15074
subst 15063 15066 15064 15071 15075
subst 15063 15064 15057 15065 15076
s 42
= 1 15062
+ 42 0
s 15080
+ 3485 0
s 15082
= 15083 193
add0 42
law 15085
refl 15081
law 15087
subst 15084 15080 42 15086 15088
addS 42 0
law 15090
subst 15063 15081 15078 15089 15091
refl 15061
law 15093
subst 15079 15061 15078 15092 15094
= 7357 193
spec 2665 1 2666
refl 15058
law 15098
subst 15096 25 42 15097 15099
subst 15060 15078 15061 15095 15100
subst 15060 15061 15057 15077 15101
subst 15059 15058 15057 15102 15099
+ 6798 5
= 15104 1
+ 51 135
= 15106 341
refl 11759
law 15108
subst 15107 25 42 15097 15109
= 14848 14829
spec 11207 17 11208
spec 15111 1 15112
subst 15105 11759 15057 15110 15113
= 7356 13
refl 169
law 15116
subst 15115 168 2661 2686 15117
subst 15056 11758 15057 15114 15118
subst 15056 15057 15058 15103 15119
subst 15051 25 5 15055 15120
mp 170 15050 15121
intro 15122
mp 13650 1324 15123
intro 15124
gen 15125
mp 107 1324 15126
intro 15127
dne 15128
intro 15129
gen 15130
gen 15131
mp 176 15049 15132
intro 15133
spec 130 1 1324
+ 113 5
= 15136 18
= 9950 113
= 7380 112
imp 15138 15139
= 3516 8
= 1253 5
imp 15141 15142
all 15143
spec 40 113 1324
spec 15144 17 15145
spec 15140 5 15146
+ 7380 17
= 15148 1
+ 1 3485
+ 133 5
= 1 15151
= 15151 1
+ 4457 5
= 15154 1
+ 5 2664
spec 32 112 9492
+ 17 7380
= 15158 25
refl 9474
law 15160
subst 15159 113 2664 14832 15161
+ 4457 1
+ 17 128
= 15163 15164
spec 5463 112 5464
spec 15165 1 15166
subst 15155 9474 15156 15162 15167
subst 15155 15156 15150 15157 15168
= 15151 13
spec 6802 5 6803
refl 159
law 15172
subst 15170 135 3485 15171 15173
subst 15153 15072 15150 15169 15174
subst 15152 159 15150 15175 15173
+ 2664 5
+ 3958 17
= 15178 1
+ 1 135
+ 5 133
= 15181 8
refl 15180
law 15183
subst 15182 135 3485 15171 15184
+ 3958 1
= 15186 9642
spec 22 112 9181
spec 15187 5 15188
subst 15179 15180 15150 15185 15189
= 15148 42
refl 15136
law 15192
subst 15191 113 2664 14832 15193
subst 15149 15177 15150 15190 15194
subst 15149 15150 159 15176 15195
subst 15149 159 18 1324 15196
mp 15137 15147 15197
mp 114 15135 15198
intro 15199
mp 132 1324 15200
intro 15201
gen 15202
mp 162 1324 15203
intro 15204
dne 15205
intro 15206
gen 15207
gen 15208
gen 15209
mp 167 15134 15210
intro 15211
* 225 112
+ 15213 1
= 15214 146
imp 15215 89
all 15216
imp 15217 89
* 586 127
+ 15219 1
= 15220 15213
imp 15221 89
all 15222
imp 15223 89
+ 9858 9729
+ 15213 15225
= 15226 146
spec 15222 15225 1324
+ 9883 64
+ 15219 15229
= 15230 10355
= 1 5428
refl 549
law 15233
subst 15232 549 127 1324 15234
subst 3502 127 549 15235 3504
* 5428 5
+ 9883 15237
+ 15219 15238
* 5428 1
= 15239 15240
= 1 7380
refl 113
law 15243
subst 15242 113 17 1324 15244
subst 1915 17 113 15245 6789
= 15239 1
+ 9858 9998
+ 9066 15248
+ 64 15249
* 549 113
* 5428 7380
= 1 15252
= 15252 1
* 4524 2664
* 5424 3958
= 15256 1
+ 64 9858
+ 9066 9998
+ 15258 15259
+ 9882 9883
* 127 586
+ 9085 15262
+ 15261 15263
= 15264 1
+ 9858 15259
+ 64 15266
+ 9883 15263
+ 9882 15268
= 15269 9901
+ 9883 9112
+ 9085 11192
= 15271 15272
spec 12200 9066 12201
spec 15273 9998 15274
refl 15267
law 15276
subst 15270 15266 15249 15275 15277
+ 15261 1
+ 9882 11192
= 15279 15280
spec 10018 9858 10019
spec 15281 15259 15282
subst 15265 15267 15250 15278 15283
* 5 2664
* 225 2664
+ 15285 15286
* 17 3958
* 586 3958
+ 15288 15289
= 15290 1
+ 15258 15286
+ 15261 15289
= 15293 15279
= 15289 1
+ 9388 15213
+ 9702 15219
= 15297 1
+ 9066 15213
+ 9085 15219
= 15300 9112
spec 9709 112 9710
refl 15299
law 15303
subst 15301 15213 9998 15302 15304
+ 1 15219
= 15297 15306
refl 15296
law 15308
subst 15307 9388 9066 9711 15309
subst 15298 15299 15259 15305 15310
* 586 8
+ 9702 9708
= 15312 15313
* 593 8
* 593 5
+ 15316 12344
= 15315 15317
all 15318
spec 74 225 1324
spec 15319 1 15320
spec 15314 112 15321
subst 15295 15296 15259 15311 15322
refl 15292
law 15324
subst 15294 15286 15259 15323 15325
+ 1 15289
= 15290 15327
= 15288 1
+ 59 9858
+ 69 9883
= 15331 12037
refl 15330
law 15333
subst 15332 59 64 11252 15334
spec 9248 1 9249
spec 72 112 15336
subst 15329 15330 15258 15335 15337
refl 15287
law 15339
subst 15328 15285 15258 15338 15340
subst 15291 15292 15260 15326 15341
* 5424 1
+ 70 9708
= 15343 15344
* 135 1
+ 386 59
= 15346 15347
all 15348
spec 80 5 1324
spec 15349 225 15350
spec 15345 2664 15351
subst 15257 15287 15260 15342 15352
subst 15257 15260 15250 15284 15353
* 4524 113
* 5424 7380
= 15356 15343
refl 15355
law 15358
subst 15357 113 2664 14832 15359
* 1 7380
= 15252 15361
spec 6232 5 6233
refl 15251
law 15364
subst 15362 549 4524 15363 15365
subst 15254 15355 15255 15360 15366
subst 15254 15255 15250 15354 15367
subst 15253 15251 15250 15368 15365
+ 9066 9858
+ 64 15370
+ 9998 15371
+ 9085 9883
+ 9882 15373
+ 15262 15374
= 15375 1
+ 9998 15370
+ 64 15377
+ 15262 15373
+ 9882 15379
= 15380 9901
= 15379 1
+ 9998 9858
+ 9066 15383
+ 15262 9883
+ 9085 15385
= 15386 9112
+ 15262 1
+ 1 15262
= 15388 15389
spec 15 9998 1324
spec 15390 9858 15391
refl 15384
law 15393
subst 15387 15383 15248 15392 15394
+ 15262 9112
+ 9085 15388
= 15396 15397
* 225 593
+ 15399 8
+ 15399 1
+ 5 15401
= 15400 15402
all 15403
spec 34 9998 1324
spec 15404 9066 15405
spec 15398 9858 15406
subst 15382 15384 15249 15395 15407
refl 15378
law 15409
subst 15381 15377 15249 15408 15410
+ 15262 9901
+ 9882 15388
= 15412 15413
spec 15404 64 15405
spec 15414 15370 15415
subst 15376 15378 15250 15411 15416
* 549 1
+ 9858 15418
+ 9998 15419
+ 15262 15238
= 15421 15388
= 15238 1
+ 64 9066
+ 9858 15424
+ 9882 9085
+ 9883 15426
= 15427 1
+ 9858 9066
+ 64 15429
+ 9883 9085
+ 9882 15431
= 15432 9901
spec 12038 9066 12039
refl 15430
law 15435
subst 15433 15429 15370 15434 15436
+ 9883 9901
= 15438 15280
spec 12200 64 12201
spec 15439 9066 15440
subst 15428 15430 15371 15437 15441
= 15238 11192
= 15237 1
* 4524 1
* 5424 5
= 15446 1
+ 59 9388
+ 69 9702
= 15449 1
+ 64 9388
+ 9882 9702
= 15452 9901
refl 15451
law 15454
subst 15453 9388 9066 9711 15455
= 15449 9715
refl 15448
law 15458
subst 15457 59 64 11252 15459
subst 15450 15451 15424 15456 15460
spec 15345 1 15351
subst 15447 15448 15424 15461 15462
= 15237 64
refl 15418
law 15465
subst 15464 549 4524 15363 15466
subst 15444 15445 15424 15463 15467
refl 15419
law 15469
subst 15443 15418 15424 15468 15470
subst 15423 15425 15371 15442 15471
refl 15420
law 15473
subst 15422 15419 15371 15472 15474
+ 1 15238
= 15239 15476
+ 15213 15419
refl 15478
law 15479
subst 15477 15213 9998 15302 15480
subst 15247 15420 15372 15475 15481
subst 15247 15372 15250 15417 15482
subst 15247 15250 15251 15369 15483
subst 15241 113 17 15246 15484
subst 15231 549 127 15236 15485
mp 15227 15228 15486
intro 15487
mp 15224 1324 15488
intro 15489
gen 15490
mp 116 1324 15491
intro 15492
dne 15493
mp 15218 1324 15494
intro 15495
gen 15496
mp 131 1324 15497
intro 15498
dne 15499
intro 15500
intro 15501
gen 15502
gen 15503
gen 15504
gen 15505
mp 158 15212 15506
intro 15507
+ 5350 1
= 15509 133
imp 15510 89
all 15511
imp 15512 89
+ 5404 1
= 15514 5350
imp 15515 89
all 15516
imp 15517 89
+ 5350 8
= 15519 133
spec 15516 8 1324
+ 5404 18
= 15522 2664
+ 5428 1
= 15522 15524
= 15522 1
+ 5 3496
+ 1 15527
+ 549 113
+ 5428 7380
= 1 15530
= 15530 1
+ 4524 2664
+ 5424 3958
= 15534 1
+ 1 3496
+ 5 15536
spec 32 3496 9492
+ 225 2664
+ 5 15539
+ 586 3958
+ 17 15541
= 15542 25
= 15541 1
+ 1 5350
+ 5 5404
= 15546 8
spec 6232 112 6233
refl 15545
law 15549
subst 15547 5350 3496 15548 15550
+ 586 8
+ 5 3480
= 15552 15553
spec 6156 1 6157
spec 15554 112 15555
subst 15544 15545 15536 15551 15556
refl 15540
law 15558
subst 15543 15539 15536 15557 15559
+ 5424 1
+ 17 3480
= 15561 15562
spec 5463 225 5464
spec 15563 2664 15564
subst 15535 15540 15537 15560 15565
subst 15535 15537 15528 15538 15566
+ 4524 113
+ 5424 7380
= 15569 15561
refl 15568
law 15571
subst 15570 113 2664 14832 15572
+ 1 7380
= 15530 15574
refl 15529
law 15576
subst 15575 549 4524 15363 15577
subst 15532 15568 15533 15573 15578
subst 15532 15533 15528 15567 15579
subst 15531 15529 15528 15580 15577
+ 3496 13
+ 127 586
+ 15583 771
= 15584 1
+ 1 4524
+ 112 15586
+ 127 5425
= 15588 1
+ 112 4524
+ 1 15590
+ 127 5424
+ 5 15592
= 15593 8
+ 127 25
= 15595 15164
spec 9633 5 9634
spec 15596 225 15597
refl 15591
law 15599
subst 15594 15590 15527 15598 15600
spec 9643 4524 9644
subst 15589 15591 15528 15601 15602
+ 225 13
+ 112 15604
+ 127 5426
= 15606 128
= 5426 1
+ 1 549
= 5429 8
refl 15609
law 15611
subst 15610 549 4524 15363 15612
spec 15554 5 15555
subst 15608 15609 15586 15613 15614
refl 15605
law 15616
subst 15607 15604 15586 15615 15617
+ 15583 1
+ 127 3480
= 15619 15620
+ 549 1
= 15622 9630
all 15623
spec 23 112 1324
spec 15624 225 15625
spec 15621 13 15626
subst 15585 15605 15587 15618 15627
subst 15585 15587 15528 15603 15628
+ 3496 8
+ 15583 18
= 15631 15619
refl 15630
law 15633
subst 15632 8 13 9434 15634
+ 1 18
= 15522 15636
refl 15519
law 15638
subst 15637 5350 3496 15548 15639
subst 15526 15630 15582 15635 15640
subst 15526 15582 15528 15629 15641
subst 15526 15528 15529 15581 15642
subst 15525 113 17 15246 15643
subst 15523 549 127 15236 15644
mp 15520 15521 15645
intro 15646
mp 15518 1324 15647
intro 15648
gen 15649
mp 116 1324 15650
intro 15651
dne 15652
mp 15513 1324 15653
intro 15654
gen 15655
mp 131 1324 15656
intro 15657
dne 15658
intro 15659
intro 15660
gen 15661
gen 15662
gen 15663
gen 15664
mp 145 15508 15665
intro 15666
= 9641 17
spec 3513 8 1324
+ 225 18
= 15670 1
= 15670 13
= 1 1253
subst 15673 7380 112 1324 7566
subst 5415 112 7380 15674 5417
+ 1 3958
+ 1253 5
= 1 15677
= 15677 1
+ 7759 5
= 15680 1
+ 5 6801
spec 32 127 9492
+ 17 549
= 15684 25
spec 9405 1 9406
refl 9642
law 15687
subst 15685 128 6801 15686 15688
+ 7759 1
+ 17 2000
= 15690 15691
spec 5463 127 5464
spec 15692 1 15693
subst 15681 9642 15682 15689 15694
subst 15681 15682 15676 15683 15695
= 15677 13
spec 9405 5 9406
refl 9950
law 15699
subst 15697 7380 3958 15698 15700
subst 15679 15186 15676 15696 15701
subst 15678 9950 15676 15702 15700
+ 127 13
+ 225 771
= 15705 1
+ 5 1253
= 15707 8
refl 15574
law 15709
subst 15708 7380 3958 15698 15710
all 15554
spec 34 127 1324
spec 15712 1 15713
spec 9632 5 15714
subst 15706 15574 15676 15711 15715
= 15670 2000
refl 9641
law 15718
subst 15717 8 13 9434 15719
subst 15671 15704 15676 15716 15720
subst 15671 15676 9950 15703 15721
subst 15672 7380 112 15675 15722
subst 15671 113 17 15246 15723
mp 15668 15669 15724
intro 15725
mp 3515 1324 15726
intro 15727
gen 15728
mp 116 1324 15729
intro 15730
dne 15731
mp 8736 1324 15732
intro 15733
gen 15734
mp 116 1324 15735
intro 15736
dne 15737
intro 15738
intro 15739
gen 15740
gen 15741
gen 15742
mp 126 15667 15743
intro 15744
spec 106 0 1324
= 2672 1
subst 15747 5 1 1324 11771
mp 1762 15746 15748
intro 15749
intro 15750
gen 15751
gen 15752
mp 111 15745 15753
intro 15754
= 2612 193
spec 100 51 1324
subst 1342 193 341 2772 14980
subst 2658 341 193 15758 2758
mp 15756 15757 15759
intro 15760
gen 15761
mp 103 15755 15762
intro 15763
spec 95 1 1324
spec 3 1 1324
mp 3 15765 15766
intro 15767
gen 15768
mp 98 15764 15769
intro 15770
= 1723 1
spec 90 0 1324
mp 15772 15773 1769
intro 15774
gen 15775
mp 93 15771 15776
intro 15777
* 69 193
* 5 193
* 17 15780
= 15779 15781
imp 84 15782
all 15783
* 59 0
* 1 0
* 5 15786
= 15785 15787
ind 84
* 69 0
= 15790 1
* 5 0
* 17 0
= 15793 70
= 1 15792
mul0 1
law 15796
refl 15786
law 15798
subst 15795 15786 0 15797 15799
refl 15792
law 15801
subst 15794 0 15786 15800 15802
= 1 15793
mul0 5
law 15805
subst 15804 15792 0 15806 15802
subst 1786 15792 15787 15803 15807
mul0 59
law 15809
subst 15791 0 15787 15808 15810
mp 15788 15789 15811
* 442 6
= 15813 1
+ 82 69
* 442 5
+ 15816 442
= 15817 1
+ 83 69
+ 12452 442
= 15820 1
+ 59 5
* 17 15822
+ 69 17
* 112 15824
= 15825 386
* 17 6
= 1 15827
mulS 5 1
law 15829
refl 15780
law 15831
subst 15828 15780 15822 15830 15832
refl 15823
law 15834
subst 15826 15822 15780 15833 15835
= 1 15825
+ 69 1
* 112 15838
+ 12452 386
= 15839 15840
spec 10085 59 10086
spec 15841 5 15842
subst 15837 15823 15819 15843 15835
subst 15821 15823 15781 15836 15844
= 15817 11557
refl 15815
law 15847
subst 15846 82 83 1324 15848
subst 15818 15819 15781 15845 15849
mulS 69 1
law 15851
subst 15814 15815 15781 15850 15852
intro 15853
gen 15854
mp 15784 15812 15855
gen 15856
gen 15857
mp 87 15778 15858
intro 15859
* 6842 5
= 15861 1
* 1 18
* 5 6842
= 15864 1
+ 11160 64
+ 9858 9882
= 15867 1
+ 70 64
+ 148 9882
+ 148 1
= 15870 15871
spec 66 1 1324
spec 65 5 15873
refl 15869
law 15875
subst 15872 64 59 15874 15876
+ 1 9882
= 15867 15878
spec 65 17 15873
refl 15866
law 15881
subst 15879 11160 70 15880 15882
subst 15868 15869 77 15877 15883
* 5 113
+ 9858 59
= 15885 15886
spec 73 17 9285
spec 15887 5 15888
subst 15865 15866 77 15884 15889
* 6842 1
* 1 6842
= 15891 15892
spec 66 18 1324
spec 15893 1 15894
subst 15862 15863 77 15890 15895
gen 15896
gen 15897
gen 15898
mp 81 15860 15899
intro 15900
* 17 15003
* 17 193
+ 69 15903
= 15902 15904
imp 72 15905
all 15906
* 5 1723
+ 59 15792
= 15908 15909
ind 72
* 17 1761
= 15912 1
= 69 1
+ 59 0
+ 69 0
= 15916 15838
refl 15915
law 15918
subst 15917 0 15792 15807 15919
= 1 15916
add0 59
law 15922
subst 15921 15915 59 15923 15919
subst 15914 15915 15909 15920 15924
= 15912 70
refl 15908
law 15927
subst 15926 1723 1 1769 15928
subst 15913 59 15909 15925 15929
mp 15910 15911 15930
* 112 15017
= 15932 1
* 17 9
s 18
* 112 15935
= 15936 1
+ 68 17
* 112 18
+ 15939 112
= 15940 1
+ 71 17
+ 442 148
+ 15943 112
= 15944 1
+ 70 17
+ 69 15946
+ 148 112
+ 442 15948
+ 442 1
= 15949 15950
* 112 6
= 1 15952
mulS 17 1
law 15954
refl 15903
law 15956
subst 15953 15903 15946 15955 15957
refl 15947
law 15959
subst 15951 15946 15903 15958 15960
+ 15943 1
+ 442 15871
= 15962 15963
+ 9853 5
+ 15965 1
+ 9853 8
= 15966 15967
all 15968
spec 23 69 1324
spec 15969 70 15970
spec 15964 17 15971
subst 15945 15947 15904 15961 15972
= 15940 2664
refl 15938
law 15975
subst 15974 68 71 1324 15976
subst 15941 15942 15904 15973 15977
mulS 17 8
law 15979
subst 15937 15938 15904 15978 15980
= 15932 386
addS 5 1
law 15983
refl 15902
law 15985
subst 15982 15003 9 15984 15986
subst 15933 15934 15904 15981 15987
intro 15988
gen 15989
mp 15907 15931 15990
gen 15991
gen 15992
mp 75 15901 15993
intro 15994
= 15780 13769
imp 65 15996
all 15997
= 15786 48
ind 65
= 15792 1
* 0 5
= 1 16002
spec 49 1 1324
refl 48
law 16005
subst 16003 48 0 16004 16006
subst 16001 0 48 16007 15797
mp 15999 16000 16008
= 15827 1
= 15824 1
+ 64 5
* 6 17
= 1 16013
spec 62 1 1324
spec 61 5 16015
refl 13769
law 16017
subst 16014 13769 16012 16016 16018
= 15824 42
refl 15822
law 16021
subst 16020 59 64 1324 16022
subst 16011 16012 13769 16019 16023
subst 16010 15822 13769 16024 15830
intro 16025
gen 16026
mp 15998 16009 16027
gen 16028
mp 67 15995 16029
intro 16030
* 6 193
+ 15780 193
= 16032 16033
imp 61 16034
all 16035
+ 15786 0
= 13910 16037
ind 61
= 13914 1
+ 15792 0
= 1 16041
add0 15786
law 16043
refl 16037
law 16045
subst 16042 16037 15786 16044 16046
subst 1786 15786 16037 16047 15800
subst 16040 0 16037 16048 13918
mp 16038 16039 16049
* 168 6
= 16051 1
+ 12002 168
= 16053 1
+ 60 6
+ 69 5
+ 16056 168
= 16057 1
+ 60 5
s 16059
+ 16056 17
s 16061
= 16062 1
+ 15822 1
s 16064
+ 15824 5
s 16066
= 16067 1
+ 15822 193
+ 15824 6
= 16070 15005
refl 16069
law 16072
subst 16071 15822 15780 15833 16073
= 1 16070
addS 15822 1
law 16076
subst 16075 16069 16065 16077 16073
subst 16068 16069 16033 16074 16078
= 16062 193
+ 16056 1
+ 15838 5
= 16081 16082
+ 532 1
+ 15950 5
= 16084 16085
all 16086
spec 29 59 1324
spec 16087 1 16088
spec 16083 5 16089
refl 16060
law 16091
subst 16080 16059 16064 16090 16092
subst 16063 16065 16033 16079 16093
addS 60 5
law 16095
subst 16058 16060 16033 16094 16096
= 16053 15009
subst 16098 58 60 1324 14037
subst 16054 16055 16033 16097 16099
mulS 6 1
law 16101
subst 16052 14035 16033 16100 16102
intro 16103
gen 16104
mp 16036 16050 16105
gen 16106
mp 63 16031 16107
intro 16108
* 51 193
= 16110 193
imp 56 16111
all 16112
* 51 0
= 16114 0
ind 56
mul0 51
law 16117
mp 16115 16116 16118
* 51 6
= 16120 1
+ 55 51
+ 9691 51
= 16123 1
+ 55 0
s 16125
+ 9691 0
s 16127
= 16128 1
s 55
s 9691
= 16131 193
refl 16130
law 16133
subst 16132 55 1 1324 16134
= 16128 193
add0 55
law 16137
refl 16126
law 16139
subst 16136 16125 55 16138 16140
subst 16129 16130 193 16135 16141
addS 55 0
law 16143
subst 16124 16126 193 16142 16144
mulS 51 1
law 16146
subst 16121 16122 193 16145 16147
intro 16148
gen 16149
mp 16113 16119 16150
mp 57 16109 16151
intro 16152
= 9231 1
+ 15786 1
+ 15792 5
= 16156 1
= 16156 13
refl 16155
law 16159
subst 16158 15786 0 15797 16160
subst 16157 2 1 15766 16161
mulS 1 0
law 16163
subst 16154 16155 1 16162 16164
gen 16165
mp 54 16153 16166
intro 16167
* 0 193
= 16169 0
imp 49 16170
all 16171
* 0 0
= 16173 0
ind 49
mul0 0
law 16176
mp 16174 16175 16177
* 0 6
= 16179 1
+ 48 0
+ 16002 0
= 16182 1
add0 48
law 16184
subst 16183 48 0 1324 16185
mulS 0 1
law 16187
subst 16180 16181 0 16186 16188
intro 16189
gen 16190
mp 16172 16178 16191
mp 50 16168 16192
intro 16193
= 113 25
imp 16195 14238
= 128 8
= 127 5
imp 16197 16198
all 16199
spec 40 17 1324
spec 16200 5 16201
spec 16196 1 16202
= 135 1
= 3485 1
spec 14 5 2757
subst 16205 13 8 16206 1324
subst 16204 42 8 16207 15097
mp 36 16203 16208
intro 16209
gen 16210
gen 16211
gen 16212
mp 47 16194 16213
intro 16214
+ 17 193
= 16216 15003
imp 16217 37
imp 38 16218
all 16219
= 1761 1723
imp 16221 104
ind 38
subst 15747 1723 1 1769 1324
subst 2659 1761 1 16224 15022
intro 16225
mp 16222 16223 16226
= 15058 9
inj 25 8
law 16229
+ 112 6
= 16231 1
subst 16232 15003 9 15984 1324
= 1 16231
addS 17 1
law 16235
refl 16216
law 16237
subst 16234 16216 15058 16236 16238
subst 15060 16216 9 16233 16239
mp 16228 16230 16240
mp 36 1324 16241
intro 16242
intro 16243
gen 16244
mp 16220 16227 16245
gen 16246
gen 16247
mp 41 16215 16248
intro 16249
+ 112 18
= 16251 1
+ 6842 5
= 16253 1
+ 771 1
= 6791 9928
spec 5463 17 5464
spec 16256 1 16257
= 16253 13
spec 2665 5 2666
refl 19
law 16261
subst 16259 18 771 16260 16262
subst 16254 16255 31 16258 16263
= 1 16253
= 6843 9927
spec 9952 5 9953
spec 16266 1 16267
subst 16265 19 20 16268 16262
subst 16252 19 31 16264 16269
gen 16270
gen 16271
gen 16272
mp 35 16250 16273
intro 16274
+ 17 13
+ 135 17
= 1 16277
spec 9952 1 9953
spec 5462 5 16279
refl 26
law 16281
subst 16278 26 16276 16280 16282
= 16251 113
refl 20
law 16285
subst 16284 8 13 9434 16286
subst 16252 16276 26 16283 16287
subst 16254 20 26 16288 16268
gen 16289
gen 16290
gen 16291
mp 30 16275 16292
intro 16293
+ 18 193
+ 17 15003
= 16295 16296
imp 21 16297
all 16298
+ 8 0
+ 5 1723
= 16300 16301
ind 21
+ 18 0
= 16304 1
= 18 25
refl 8
law 16307
subst 16306 1 1723 1772 16308
add0 8
law 16310
subst 16305 8 16301 16309 16311
mp 16302 16303 16312
+ 6842 6
= 16314 1
s 19
s 16253
= 16317 1
s 20
s 16251
= 16320 1
+ 17 9
+ 112 15935
= 16323 113
= 1 15017
subst 16325 15003 9 15984 15033
refl 16322
law 16327
subst 16324 9 15003 16326 16328
= 1 16323
addS 17 8
law 16331
subst 16330 16322 16319 16332 16328
subst 16321 16322 16296 16329 16333
= 16317 193
refl 16316
law 16336
subst 16335 19 20 1324 16337
subst 16318 16319 16296 16334 16338
addS 18 1
law 16340
subst 16315 16316 16296 16339 16341
intro 16342
gen 16343
mp 16299 16313 16344
gen 16345
gen 16346
mp 24 16294 16347
intro 16348
= 15003 11742
imp 14 16350
all 16351
= 1723 2
ind 14
+ 0 5
= 1 16355
refl 2
law 16357
subst 16356 2 1 15766 16358
subst 1762 1 2 16359 1769
mp 16353 16354 16360
= 15935 1
s 13
= 1 11745
spec 11 1 1324
spec 10 5 16365
subst 16364 11742 16363 16366 11792
= 15935 193
refl 9
law 16369
subst 16368 8 13 1324 16370
subst 16362 16363 11742 16367 16371
subst 15018 9 11742 16372 15984
intro 16373
gen 16374
mp 16352 16361 16375
gen 16376
mp 16 16349 16377
intro 16378
+ 6 193
s 15003
= 16380 16381
imp 10 16382
all 16383
+ 193 0
= 16385 2762
ind 10
+ 6 0
= 16388 1
subst 14955 1 1723 1772 14980
add0 193
law 16391
subst 16389 193 2762 16390 16392
mp 16386 16387 16393
+ 168 6
= 16395 1
s 7
s 11748
= 16398 1
s 9
s 15935
= 16401 193
refl 16400
law 16403
subst 16402 9 15003 16326 16404
= 16398 193
refl 16397
law 16407
subst 16406 7 9 1324 16408
subst 16399 16400 16381 16405 16409
addS 6 1
law 16411
subst 16396 16397 16381 16410 16412
intro 16413
gen 16414
mp 16384 16394 16415
gen 16416
mp 12 16379 16417
intro 16418
+ 0 193
= 16420 193
imp 3 16421
all 16422
+ 0 0
= 16424 0
ind 3
mp 16425 16426 1977
+ 0 6
= 16428 1
s 2
s 16355
= 16431 193
refl 16430
law 16433
subst 16432 2 1 1324 16434
addS 0 1
law 16436
subst 16429 16430 193 16435 16437
intro 16438
gen 16439
mp 16423 16427 16440
mp 4 16419 16441"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (Nat.succ 0)) → False)) → False))))) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False)))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((((((n6 = n5) → (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False)))) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False))) → (n6 = n5)) → False)) → False) → (((((n6 = 0) → (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)) → False)) → False) → False)) → False)))) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)) → False)) → False) → False)) → False))) → (n6 = 0)) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n11 + n10))) → False)) → False) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + (n11 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n10 + n12) = n11) → False)) → False))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n10 + n12) = n11) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (n8 + n9)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n9) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n9) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (n8 + n11)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (n8 + n11)) * n1))) + n12)) → False)) → False) → False)) → False))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + n14) = n9) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (n8 + n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (n8 + n11)) * n3))) + n13)) → False)) → False) → False)) → False) → (n13 = (n10 + n12)))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = (Nat.succ 0))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → ((((n6 = n5) → (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0)))))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))))) → (n6 = n5))) ∧ (((n6 = 0) → (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0))))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)))))) → (n6 = 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n11 + n10))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + (n11 + n10))))))))))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → (∃ n12 : Nat, ((n10 + n12) = n11)))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → (∃ n12 : Nat, ((n10 + n12) = n11)))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (n8 + n9))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n9)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))))))))))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n9)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (n8 + n11)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (n8 + n11)) * n1))) + n12)))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n11 + n14) = n9)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (n8 + n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (n8 + n11)) * n3))) + n13)))) → (n13 = (n10 + n12))))))))))))))))))))))))))) :=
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
