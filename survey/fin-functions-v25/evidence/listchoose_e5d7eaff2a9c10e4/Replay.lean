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
  peanis_table% "v n1
s 0
v n0
+ 1 2
z
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
= 10 4
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n3
+ 4 18
v n4
= 19 20
s 10
+ 22 2
* 10 0
s 24
= 23 25
imp 26 6
all 27
imp 28 6
v n2
* 2 25
+ 31 10
= 30 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 29 37
imp 38 6
s 30
+ 40 2
v n9
= 41 42
imp 43 6
all 44
imp 45 6
* 40 18
s 47
= 3 48
imp 49 6
all 50
imp 51 6
* 2 48
+ 53 0
= 20 54
imp 55 6
all 56
imp 57 6
imp 58 6
imp 52 59
imp 60 6
* 40 0
s 62
+ 63 2
s 40
* 65 18
s 66
= 64 67
imp 68 6
all 69
imp 70 6
* 2 67
+ 72 62
= 20 73
imp 74 6
all 75
imp 76 6
imp 77 6
imp 71 78
imp 79 6
imp 61 80
imp 46 81
all 82
all 83
v n5
s 85
+ 86 2
v n7
s 88
* 89 0
s 90
= 87 91
imp 92 6
all 93
imp 94 6
* 2 91
+ 96 85
= 30 97
imp 98 6
all 99
imp 100 6
imp 101 6
imp 95 102
imp 103 6
imp 104 6
imp 84 105
imp 106 6
imp 107 6
imp 39 108
imp 109 6
imp 110 6
all 111
imp 112 6
imp 113 6
all 114
imp 115 6
= 41 4
imp 117 6
all 118
imp 119 6
imp 120 81
all 121
all 122
s 20
+ 124 2
= 125 25
imp 126 6
all 127
imp 128 6
+ 31 20
= 30 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 129 135
imp 136 6
imp 137 6
imp 123 138
imp 139 6
imp 140 6
imp 39 141
imp 142 6
imp 143 6
all 144
imp 145 6
imp 146 6
all 147
imp 148 6
v n8
= 41 150
imp 151 6
all 152
imp 153 6
imp 154 81
all 155
all 156
s 18
+ 158 2
v n6
s 160
* 161 0
s 162
= 159 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 18
= 30 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
imp 176 6
imp 157 177
imp 178 6
imp 179 6
imp 39 180
imp 181 6
imp 182 6
all 183
imp 184 6
imp 185 6
all 186
imp 187 6
* 0 2
* 189 10
= 190 30
imp 191 6
imp 188 192
imp 193 6
imp 194 6
imp 149 195
imp 196 6
imp 197 6
imp 116 198
imp 199 6
imp 200 6
imp 21 201
imp 202 6
imp 203 6
all 204
imp 205 6
imp 206 6
all 207
imp 208 6
imp 209 6
all 210
imp 211 6
imp 212 6
all 213
imp 214 6
imp 17 215
imp 216 6
imp 12 217
imp 218 6
all 219
= 41 0
imp 221 6
all 222
imp 223 6
= 4 4
imp 224 225
+ 0 2
= 227 30
imp 228 6
all 229
imp 230 6
+ 20 18
= 232 85
v n10
= 41 234
imp 235 6
all 236
imp 237 6
imp 238 81
all 239
all 240
s 150
* 242 0
s 243
= 87 244
imp 245 6
all 246
imp 247 6
* 2 244
+ 249 85
= 30 250
imp 251 6
all 252
imp 253 6
imp 254 6
imp 248 255
imp 256 6
imp 257 6
imp 241 258
imp 259 6
imp 260 6
imp 39 261
imp 262 6
imp 263 6
all 264
imp 265 6
imp 266 6
all 267
imp 268 6
= 125 91
imp 270 6
all 271
imp 272 6
+ 96 20
= 30 274
imp 275 6
all 276
imp 277 6
imp 278 6
imp 273 279
imp 280 6
imp 281 6
imp 84 282
imp 283 6
imp 284 6
imp 39 285
imp 286 6
imp 287 6
all 288
imp 289 6
imp 290 6
all 291
imp 292 6
* 189 4
= 294 30
imp 295 6
imp 188 296
imp 297 6
imp 298 6
imp 293 299
imp 300 6
imp 301 6
imp 269 302
imp 303 6
imp 304 6
imp 233 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 310 6
all 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
all 317
imp 318 6
imp 231 319
imp 320 6
imp 226 321
imp 322 6
imp 224 323
all 324
all 325
= 125 18
imp 327 6
all 328
imp 329 6
= 0 4
imp 330 331
+ 18 2
= 333 20
imp 334 6
all 335
imp 336 6
+ 160 18
= 338 88
v n12
= 41 340
imp 341 6
all 342
imp 343 6
imp 344 81
all 345
all 346
s 234
* 348 0
s 349
= 87 350
imp 351 6
all 352
imp 353 6
* 2 350
+ 355 85
= 30 356
imp 357 6
all 358
imp 359 6
imp 360 6
imp 354 361
imp 362 6
imp 363 6
imp 347 364
imp 365 6
imp 366 6
imp 39 367
imp 368 6
imp 369 6
all 370
imp 371 6
imp 372 6
all 373
imp 374 6
v n11
= 41 376
imp 377 6
all 378
imp 379 6
imp 380 81
all 381
all 382
s 42
* 384 0
s 385
= 125 386
imp 387 6
all 388
imp 389 6
* 2 386
+ 391 20
= 30 392
imp 393 6
all 394
imp 395 6
imp 396 6
imp 390 397
imp 398 6
imp 399 6
imp 383 400
imp 401 6
imp 402 6
imp 39 403
imp 404 6
imp 405 6
all 406
imp 407 6
imp 408 6
all 409
imp 410 6
* 189 85
= 412 30
imp 413 6
imp 188 414
imp 415 6
imp 416 6
imp 411 417
imp 418 6
imp 419 6
imp 375 420
imp 421 6
imp 422 6
imp 339 423
imp 424 6
imp 425 6
all 426
imp 427 6
imp 428 6
all 429
imp 430 6
imp 431 6
all 432
imp 433 6
imp 434 6
all 435
imp 436 6
imp 337 437
imp 438 6
imp 332 439
imp 440 6
= 125 158
imp 442 6
all 443
imp 444 6
= 2 4
imp 445 446
= 159 20
imp 448 6
all 449
imp 450 6
+ 161 18
= 452 88
s 376
= 41 454
imp 455 6
all 456
imp 457 6
imp 458 81
all 459
all 460
s 384
* 462 0
s 463
= 125 464
imp 465 6
all 466
imp 467 6
* 2 464
+ 469 20
= 30 470
imp 471 6
all 472
imp 473 6
imp 474 6
imp 468 475
imp 476 6
imp 477 6
imp 461 478
imp 479 6
imp 480 6
imp 39 481
imp 482 6
imp 483 6
all 484
imp 485 6
imp 486 6
all 487
imp 488 6
* 189 20
= 490 30
imp 491 6
imp 188 492
imp 493 6
imp 494 6
imp 489 495
imp 496 6
imp 497 6
imp 375 498
imp 499 6
imp 500 6
imp 453 501
imp 502 6
imp 503 6
all 504
imp 505 6
imp 506 6
all 507
imp 508 6
imp 509 6
all 510
imp 511 6
imp 512 6
all 513
imp 514 6
imp 451 515
imp 516 6
imp 447 517
imp 518 6
s 124
+ 520 2
= 521 158
imp 522 6
all 523
imp 524 6
= 227 4
imp 525 526
= 159 124
imp 528 6
all 529
imp 530 6
= 452 89
s 340
= 41 533
imp 534 6
all 535
imp 536 6
imp 537 81
all 538
all 539
s 348
* 541 0
s 542
= 87 543
imp 544 6
all 545
imp 546 6
* 2 543
+ 548 85
= 30 549
imp 550 6
all 551
imp 552 6
imp 553 6
imp 547 554
imp 555 6
imp 556 6
imp 540 557
imp 558 6
imp 559 6
imp 39 560
imp 561 6
imp 562 6
all 563
imp 564 6
imp 565 6
all 566
imp 567 6
+ 85 20
* 189 569
= 570 30
imp 571 6
imp 188 572
imp 573 6
imp 574 6
imp 489 575
imp 576 6
imp 577 6
imp 568 578
imp 579 6
imp 580 6
imp 532 581
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 6
all 590
imp 591 6
imp 592 6
all 593
imp 594 6
imp 531 595
imp 596 6
imp 527 597
imp 598 6
imp 519 599
imp 441 600
all 601
all 602
all 603
all 604
imp 330 446
imp 411 495
imp 607 6
imp 608 6
imp 375 609
imp 610 6
imp 611 6
imp 339 612
imp 613 6
imp 614 6
all 615
imp 616 6
imp 617 6
all 618
imp 619 6
imp 620 6
all 621
imp 622 6
imp 623 6
all 624
imp 625 6
imp 337 626
imp 627 6
imp 606 628
imp 629 6
= 0 2
imp 630 631
imp 441 632
all 633
all 634
all 635
all 636
imp 637 6
imp 605 638
imp 639 6
imp 640 6
imp 326 641
imp 642 6
imp 643 6
imp 220 644
imp 645 6"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
+ 435 112
= 890 583
v n11
= 169 892
imp 893 89
all 894
imp 895 89
imp 896 286
all 897
all 898
+ 634 1
s 794
* 901 5
s 902
= 900 903
imp 904 89
all 905
imp 906 89
* 1 903
+ 908 435
= 17 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 907 914
imp 915 89
imp 916 89
imp 899 917
imp 918 89
imp 919 89
imp 247 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
v n10
= 169 929
imp 930 89
all 931
imp 932 89
imp 933 286
all 934
all 935
s 761
* 937 5
s 938
= 633 939
imp 940 89
all 941
imp 942 89
* 1 939
+ 944 127
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 943 950
imp 951 89
imp 952 89
imp 936 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 761
imp 965 89
all 966
imp 967 89
imp 968 286
all 969
all 970
* 844 5
s 972
= 736 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 112
= 17 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 89
imp 971 987
imp 988 89
imp 989 89
imp 247 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
* 59 127
= 999 17
s 590
+ 1001 1
= 1002 583
imp 1003 89
all 1004
imp 1005 89
= 127 0
imp 1006 1007
+ 583 1
= 1009 590
imp 1010 89
all 1011
imp 1012 89
+ 794 112
= 1014 929
v n15
= 169 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 286
all 1021
all 1022
v n13
s 1024
* 1025 5
s 1026
= 900 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 435
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
imp 1040 89
imp 1023 1041
imp 1042 89
imp 1043 89
imp 247 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
v n14
= 169 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 286
all 1058
all 1059
v n12
s 1061
* 1062 5
s 1063
= 633 1064
imp 1065 89
all 1066
imp 1067 89
* 1 1064
+ 1069 127
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1068 1075
imp 1076 89
imp 1077 89
imp 1060 1078
imp 1079 89
imp 1080 89
imp 247 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
* 59 761
= 1090 17
imp 1091 89
imp 998 1092
imp 1093 89
imp 1094 89
imp 1089 1095
imp 1096 89
imp 1097 89
imp 1052 1098
imp 1099 89
imp 1100 89
imp 1015 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1013 1115
imp 1116 89
imp 1008 1117
imp 1118 89
imp 1000 1119
imp 998 1120
imp 964 1121
imp 928 1122
imp 891 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129
all 1130
= 7 0
imp 1132 89
all 1133
imp 1134 89
= 51 0
imp 1135 1136
+ 0 112
= 1138 127
= 169 794
imp 1140 89
all 1141
imp 1142 89
imp 1143 286
all 1144
all 1145
* 1001 5
s 1147
= 900 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 435
= 17 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 89
imp 1146 1162
imp 1163 89
imp 1164 89
imp 247 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
= 633 234
imp 1174 89
all 1175
imp 1176 89
+ 239 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1177 1183
imp 1184 89
imp 1185 89
imp 289 1186
imp 1187 89
imp 1188 89
imp 247 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
* 59 51
= 1198 17
imp 1199 89
imp 998 1200
imp 1201 89
imp 1202 89
imp 1197 1203
imp 1204 89
imp 1205 89
imp 1173 1206
imp 1207 89
imp 1208 89
imp 1139 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 97 1223
imp 1224 89
imp 1137 1225
imp 1226 89
all 1227
= 0 0
imp 186 1229
+ 127 112
= 1231 435
= 900 939
imp 1233 89
all 1234
imp 1235 89
+ 944 435
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1236 1242
imp 1243 89
imp 1244 89
imp 936 1245
imp 1246 89
imp 1247 89
imp 247 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
= 633 1148
imp 1257 89
all 1258
imp 1259 89
+ 1153 127
= 17 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
imp 1268 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 247 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
* 59 0
= 1281 17
imp 1282 89
imp 998 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 1256 1289
imp 1290 89
imp 1291 89
imp 1232 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 204 1306
imp 1307 89
imp 1230 1308
imp 1309 89
imp 186 1310
all 1311
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 998 1000
imp 964 1443
imp 928 1444
imp 891 1445
imp 1119 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 900 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1024
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 892
* 1476 5
s 1477
= 900 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1061
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 929
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 998 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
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
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 900 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 1001 112
= 1578 761
= 169 1062
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1000 89
imp 998 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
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
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 937
= 169 1025
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 900 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 998 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 964 1618
imp 1733 89
imp 1734 89
imp 928 1735
imp 1736 89
imp 1737 89
imp 891 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 900 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 903
imp 1797 89
all 1798
imp 1799 89
+ 908 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 899 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1136
= 1231 127
imp 1280 1203
imp 1878 89
imp 1879 89
imp 1173 1880
imp 1881 89
imp 1882 89
imp 1877 1883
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
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 901
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 1001
= 900 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1875 89
imp 2037 2038
imp 2039 89
imp 2040 89
imp 1313 2041
imp 2042 89
hyp
mp 1228 2044 2044
mp 1313 2044 2044
mp 2037 2044 2044
mp 1875 2047 2044
intro 2048
mp 2040 2046 2049
intro 2050
mp 2043 2045 2051
intro 2052
intro 2053
imp 1765 89
= 112 17
imp 2056 89
= 17 112
imp 2058 89
= 112 1
imp 2060 89
= 633 5
imp 2062 89
all 2063
imp 2064 89
imp 2061 2065
imp 706 2066
spec 210 17 2044
spec 2067 112 2068
= 900 5
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
= 8 435
imp 2075 89
all 2076
imp 2077 89
imp 2074 2078
spec 1316 112 2044
spec 2079 17 2080
mp 2055 2081 2044
mp 1770 2069 2082
= 1 112
refl 17
law 2085
subst 2084 17 112 2044 2086
mp 2056 2044 2087
intro 2088
mp 2059 2083 2089
= 18 0
imp 1648 2091
+ 583 435
* 59 2093
= 2094 17
imp 2095 89
imp 998 2096
imp 2097 89
imp 2098 89
imp 1614 2099
imp 2100 89
imp 2101 89
imp 1685 2102
imp 2103 89
imp 2104 89
imp 1650 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 638 2119
imp 2120 89
imp 2092 2121
imp 2122 89
imp 1572 1461
imp 1614 1544
imp 2125 89
imp 2126 89
imp 1503 2127
imp 2128 89
imp 2129 89
imp 1579 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 1577 2144
imp 2145 89
imp 2124 2146
imp 2147 89
= 17 0
imp 1460 2149
* 59 583
= 2151 17
imp 2152 89
imp 998 2153
imp 2154 89
imp 2155 89
imp 1538 2156
imp 2157 89
imp 2158 89
imp 1503 2159
imp 2160 89
imp 2161 89
imp 1468 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 1466 2176
imp 2177 89
imp 2150 2178
imp 2179 89
+ 632 5
= 2181 435
+ 844 1
= 2183 435
imp 2184 89
all 2185
imp 2186 89
= 112 0
imp 2187 2188
+ 435 1
= 2190 583
imp 2191 89
all 2192
imp 2193 89
+ 761 112
= 2195 794
= 900 1064
imp 2197 89
all 2198
imp 2199 89
+ 1069 435
= 17 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2200 2206
imp 2207 89
imp 2208 89
imp 1060 2209
imp 2210 89
imp 2211 89
imp 247 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
= 633 1478
imp 2221 89
all 2222
imp 2223 89
+ 1483 127
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 89
imp 1475 2233
imp 2234 89
imp 2235 89
imp 247 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
* 59 590
= 2245 17
imp 2246 89
imp 998 2247
imp 2248 89
imp 2249 89
imp 2244 2250
imp 2251 89
imp 2252 89
imp 2220 2253
imp 2254 89
imp 2255 89
imp 2196 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2194 2270
imp 2271 89
imp 2189 2272
imp 2273 89
= 2183 634
imp 2275 89
all 2276
imp 2277 89
imp 2278 191
= 900 583
imp 2280 89
all 2281
imp 2282 89
+ 937 112
= 2284 794
= 633 1660
imp 2286 89
all 2287
imp 2288 89
+ 1665 127
= 17 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
imp 2297 89
imp 1657 2298
imp 2299 89
imp 2300 89
imp 247 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 1618
imp 2310 89
imp 2311 89
imp 2220 2312
imp 2313 89
imp 2314 89
imp 2285 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2283 2329
imp 2330 89
imp 2279 2331
imp 2332 89
s 844
+ 2334 1
= 2335 634
imp 2336 89
all 2337
imp 2338 89
= 113 0
imp 2339 2340
= 900 844
imp 2342 89
all 2343
imp 2344 89
= 2284 901
s 1053
= 169 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 286
all 2352
all 2353
s 1062
* 2355 5
s 2356
= 900 2357
imp 2358 89
all 2359
imp 2360 89
* 1 2357
+ 2362 435
= 17 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2361 2368
imp 2369 89
imp 2370 89
imp 2354 2371
imp 2372 89
imp 2373 89
imp 247 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
+ 590 127
* 59 2383
= 2384 17
imp 2385 89
imp 998 2386
imp 2387 89
imp 2388 89
imp 2309 2389
imp 2390 89
imp 2391 89
imp 2382 2392
imp 2393 89
imp 2394 89
imp 2346 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2345 2409
imp 2410 89
imp 2341 2411
imp 2412 89
imp 2333 2413
imp 2274 2414
imp 2182 2415
+ 634 17
= 2417 583
imp 1006 1461
imp 1089 1544
imp 2420 89
imp 2421 89
imp 1052 2422
imp 2423 89
imp 2424 89
imp 1015 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 1013 2439
imp 2440 89
imp 2419 2441
imp 2442 89
= 1002 844
imp 2444 89
all 2445
imp 2446 89
imp 2447 191
= 2183 590
imp 2449 89
all 2450
imp 2451 89
+ 901 112
= 2453 929
= 633 2357
imp 2455 89
all 2456
imp 2457 89
+ 2362 127
= 17 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2458 2464
imp 2465 89
imp 2466 89
imp 2354 2467
imp 2468 89
imp 2469 89
imp 247 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 1618
imp 2479 89
imp 2480 89
imp 1052 2481
imp 2482 89
imp 2483 89
imp 2454 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2452 2498
imp 2499 89
imp 2448 2500
imp 2501 89
s 1001
+ 2503 1
= 2504 844
imp 2505 89
all 2506
imp 2507 89
imp 2508 216
= 2183 1001
imp 2510 89
all 2511
imp 2512 89
= 2453 1511
s 1016
= 169 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 286
all 2520
all 2521
s 1025
* 2523 5
s 2524
= 900 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 435
= 17 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
imp 2538 89
imp 2522 2539
imp 2540 89
imp 2541 89
imp 247 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2478 1692
imp 2551 89
imp 2552 89
imp 2550 2553
imp 2554 89
imp 2555 89
imp 2514 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2513 2570
imp 2571 89
imp 2509 2572
imp 2573 89
imp 2502 2574
imp 2443 2575
imp 2418 2576
all 2577
+ 844 17
= 2579 590
+ 937 1
= 2581 590
imp 2582 89
all 2583
imp 2584 89
imp 2585 1461
+ 590 1
= 2587 761
imp 2588 89
all 2589
imp 2590 89
+ 929 112
= 2592 892
v n16
= 169 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 286
all 2599
all 2600
* 2347 5
s 2602
= 900 2603
imp 2604 89
all 2605
imp 2606 89
* 1 2603
+ 2608 435
= 17 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2607 2614
imp 2615 89
imp 2616 89
imp 2601 2617
imp 2618 89
imp 2619 89
imp 247 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
= 633 1027
imp 2629 89
all 2630
imp 2631 89
+ 1032 127
= 17 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2632 2638
imp 2639 89
imp 2640 89
imp 1023 2641
imp 2642 89
imp 2643 89
imp 247 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 1544
imp 2653 89
imp 2654 89
imp 2628 2655
imp 2656 89
imp 2657 89
imp 2593 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2591 2672
imp 2673 89
imp 2586 2674
imp 2675 89
= 2581 1001
imp 2677 89
all 2678
imp 2679 89
imp 2680 191
= 1002 761
imp 2682 89
all 2683
imp 2684 89
+ 1511 112
= 2686 892
= 633 2525
imp 2688 89
all 2689
imp 2690 89
+ 2530 127
= 17 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2691 2697
imp 2698 89
imp 2699 89
imp 2522 2700
imp 2701 89
imp 2702 89
imp 247 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 1618
imp 2712 89
imp 2713 89
imp 2628 2714
imp 2715 89
imp 2716 89
imp 2687 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2685 2731
imp 2732 89
imp 2681 2733
imp 2734 89
s 937
+ 2736 1
= 2737 1001
imp 2738 89
all 2739
imp 2740 89
imp 2741 216
= 1002 937
imp 2743 89
all 2744
imp 2745 89
= 2686 1476
s 2594
= 169 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 286
all 2753
all 2754
s 2347
* 2756 5
s 2757
= 900 2758
imp 2759 89
all 2760
imp 2761 89
* 1 2758
+ 2763 435
= 17 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2762 2769
imp 2770 89
imp 2771 89
imp 2755 2772
imp 2773 89
imp 2774 89
imp 247 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2711 1692
imp 2784 89
imp 2785 89
imp 2783 2786
imp 2787 89
imp 2788 89
imp 2747 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2746 2803
imp 2804 89
imp 2742 2805
imp 2806 89
imp 2735 2807
imp 2676 2808
imp 2580 2809
all 2810
all 2811
= 1455 761
+ 901 1
= 2814 127
imp 2815 89
all 2816
imp 2817 89
imp 2818 1461
= 128 794
imp 2820 89
all 2821
imp 2822 89
= 1467 1061
v n17
= 169 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 286
all 2830
all 2831
* 2515 5
s 2833
= 900 2834
imp 2835 89
all 2836
imp 2837 89
* 1 2834
+ 2839 435
= 17 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
imp 2847 89
imp 2832 2848
imp 2849 89
imp 2850 89
imp 247 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 1547
imp 2860 89
imp 2861 89
imp 2824 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2823 2876
imp 2877 89
imp 2819 2878
imp 2879 89
= 2814 632
imp 2881 89
all 2882
imp 2883 89
imp 2884 191
= 633 794
imp 2886 89
all 2887
imp 2888 89
= 1578 1061
imp 2859 1621
imp 2891 89
imp 2892 89
imp 2890 2893
imp 2894 89
imp 2895 89
all 2896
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
imp 2889 2907
imp 2908 89
imp 2885 2909
imp 2910 89
+ 1921 1
= 2912 632
imp 2913 89
all 2914
imp 2915 89
imp 2916 216
= 633 901
imp 2918 89
all 2919
imp 2920 89
= 1578 1062
s 2825
= 169 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 286
all 2928
all 2929
s 2515
* 2931 5
s 2932
= 900 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 435
= 17 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
imp 2946 89
imp 2930 2947
imp 2948 89
imp 2949 89
imp 247 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 1695
imp 2959 89
imp 2960 89
imp 2922 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2921 2975
imp 2976 89
imp 2917 2977
imp 2978 89
imp 2911 2979
imp 2880 2980
imp 2813 2981
all 2982
all 2983
all 2984
spec 1723 127 2044
spec 2985 112 2986
spec 2812 1 2987
spec 2578 17 2988
spec 2416 5 2989
mp 1908 2990 2044
mp 2180 2991 2044
mp 2148 2992 2044
mp 2123 2044 2993
intro 2994
gen 2995
mp 1910 2090 2996
intro 2997
dne 2998
mp 2031 2044 2999
intro 3000
imp 1648 191
imp 1685 1621
imp 3003 89
imp 3004 89
imp 1650 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 638 3019
imp 3020 89
imp 3002 3021
imp 3022 89
= 1 18
= 13 51
= 1 17
= 736 112
imp 3027 89
all 3028
imp 3029 89
imp 3030 1136
= 113 112
imp 3032 89
all 3033
imp 3034 89
= 1771 583
imp 1820 1203
imp 3037 89
imp 3038 89
imp 928 3039
imp 3040 89
imp 3041 89
imp 3036 3042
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
imp 3053 89
all 3054
imp 3055 89
imp 3035 3056
imp 3057 89
imp 3031 3058
imp 3059 89
imp 3030 1461
imp 928 1823
imp 3062 89
imp 3063 89
imp 3036 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3035 3078
imp 3079 89
imp 3061 3080
imp 3081 89
= 633 127
imp 3083 89
all 3084
imp 3085 89
imp 3086 2149
= 128 127
imp 3088 89
all 3089
imp 3090 89
= 1467 590
imp 1796 2159
imp 3093 89
imp 3094 89
imp 3092 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3091 3109
imp 3110 89
imp 3087 3111
imp 3112 89
imp 3086 191
imp 1538 1618
imp 3115 89
imp 3116 89
imp 1796 3117
imp 3118 89
imp 3119 89
imp 3092 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3091 3134
imp 3135 89
imp 3114 3136
imp 3137 89
= 17 1
imp 3138 3139
imp 3113 3140
= 900 435
imp 3142 89
all 3143
imp 3144 89
imp 3145 1461
= 2190 435
imp 3147 89
all 3148
imp 3149 89
= 2195 761
imp 2244 1544
imp 3152 89
imp 3153 89
imp 1503 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3150 3171
imp 3172 89
imp 3146 3173
imp 3174 89
imp 3145 191
imp 2244 1618
imp 3177 89
imp 3178 89
imp 1503 3179
imp 3180 89
imp 3181 89
imp 3151 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3150 3196
imp 3197 89
imp 3176 3198
imp 3199 89
imp 3200 104
imp 3175 3201
all 3202
= 2183 112
imp 3204 89
all 3205
imp 3206 89
imp 3207 1461
= 113 583
imp 3209 89
all 3210
imp 3211 89
= 1771 794
imp 2220 1823
imp 3214 89
imp 3215 89
imp 3213 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3212 3230
imp 3231 89
imp 3208 3232
imp 3233 89
imp 3207 191
imp 2220 1848
imp 3236 89
imp 3237 89
imp 3213 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3212 3252
imp 3253 89
imp 3235 3254
imp 3255 89
imp 3256 104
imp 3234 3257
all 3258
all 3259
spec 1874 17 2044
spec 3260 17 3261
spec 3203 5 3262
spec 3141 51 3263
= 7 127
imp 3265 89
all 3266
imp 3267 89
imp 3268 2149
= 1467 127
imp 1173 2159
imp 3271 89
imp 3272 89
imp 3270 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 706 3287
imp 3288 89
imp 3269 3289
imp 3290 89
subst 3291 112 17 2044 2044
mp 3082 3264 3292
spec 1901 17 2044
mp 3060 3293 3294
refl 5
law 3296
subst 3026 5 51 3295 3297
= 302 51
= 1 5
imp 1642 191
imp 1572 3301
= 2183 17
imp 3303 89
all 3304
imp 3305 89
imp 3306 191
= 25 583
imp 3308 89
all 3309
imp 3310 89
= 890 794
imp 2220 1735
imp 3313 89
imp 3314 89
imp 3312 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3311 3329
imp 3330 89
imp 3307 3331
imp 3332 89
imp 3333 191
imp 3306 3334
all 3335
spec 1760 112 2044
spec 3336 168 3337
spec 3302 1 3338
= 7 632
imp 3340 89
all 3341
imp 3342 89
= 1 127
refl 112
law 3345
subst 3344 112 17 2044 3346
spec 92 168 2044
subst 3343 17 112 3347 3348
mp 1906 3339 3349
mp 1972 3350 2044
refl 1
law 3352
subst 3300 1 0 3351 3353
add0 51
law 3355
subst 3299 0 1 3354 3356
subst 3025 51 5 3298 3357
refl 8
law 3359
subst 3024 8 51 3358 3360
imp 3343 1136
= 1578 127
imp 1614 1203
imp 3364 89
imp 3365 89
imp 1173 3366
imp 3367 89
imp 3368 89
imp 3363 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 2065 3383
imp 3384 89
imp 3362 3385
imp 3386 89
= 369 193
refl 168
law 3389
subst 3388 17 112 3347 3390
spec 1901 168 2044
subst 3387 168 369 3391 3392
subst 3023 51 8 3361 3393
mp 2031 2044 3394
intro 3395
mp 2057 3001 3396
intro 3397
dne 3398
mp 2031 2044 3399
intro 3400
= 13 0
imp 1460 191
imp 1503 3117
imp 3404 89
imp 3405 89
imp 1468 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 1466 3420
imp 3421 89
imp 3403 3422
imp 3423 89
imp 3424 191
imp 1460 3425
spec 3336 17 3337
spec 3426 5 3427
mp 1765 3428 2044
mp 1844 3429 2044
subst 3026 5 0 3430 3297
= 2 0
= 113 369
imp 3433 89
all 3434
imp 3435 89
imp 706 2073
imp 1460 3437
= 2183 5
imp 3439 89
all 3440
imp 3441 89
imp 108 3442
imp 3306 3443
all 3444
spec 125 369 2044
spec 3445 17 3446
spec 3438 168 3447
mp 1765 3448 2044
spec 102 17 2044
mp 3436 3449 3450
mp 1906 3339 3451
mp 1972 3452 2044
subst 3300 1 0 3453 3353
add0 0
law 3455
subst 3432 0 1 3454 3456
subst 3402 0 5 3431 3457
subst 3024 8 0 3458 3360
= 1644 5
imp 3460 89
all 3461
imp 3462 89
imp 3463 1229
= 8 634
imp 3465 89
all 3466
imp 3467 89
= 1231 937
imp 1685 1289
imp 3470 89
imp 3471 89
imp 3469 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3468 3486
imp 3487 89
imp 3464 3488
imp 3489 89
imp 3463 3490
spec 1312 369 2044
spec 3491 168 3492
= 1644 6
imp 3494 89
all 3495
imp 3496 89
imp 2073 3497
spec 175 369 2044
spec 3498 17 3499
mp 1765 3500 2044
mp 1977 3493 3501
subst 3023 0 8 3459 3502
mp 2031 2044 3503
intro 3504
mp 2055 3401 3505
intro 3506
dne 3507
intro 3508
intro 3509
gen 3510
gen 3511
gen 3512
gen 3513
mp 2037 2054 3514
intro 3515
spec 888 1 2044
= 169 17
imp 3518 89
all 3519
imp 3520 89
imp 3521 1136
= 25 17
imp 3523 89
all 3524
imp 3525 89
= 890 435
imp 964 1203
imp 3528 89
imp 3529 89
imp 1256 3530
imp 3531 89
imp 3532 89
imp 3527 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3526 3547
imp 3548 89
imp 3522 3549
imp 3550 89
* 52 51
= 3552 1
+ 5 0
= 3554 5
+ 17 0
= 3556 17
= 1198 5
imp 3558 3060
imp 1341 3559
imp 1437 3560
imp 1437 3561
imp 3557 3562
+ 112 0
= 3564 112
= 900 973
imp 3566 89
all 3567
imp 3568 89
+ 978 435
= 17 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3569 3575
imp 3576 89
imp 3577 89
imp 971 3578
imp 3579 89
imp 3580 89
imp 247 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
= 633 973
imp 3590 89
all 3591
imp 3592 89
+ 978 127
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 89
imp 971 3602
imp 3603 89
imp 3604 89
imp 247 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3086 1136
imp 1538 1203
imp 3615 89
imp 3616 89
imp 1796 3617
imp 3618 89
imp 3619 89
imp 3092 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3091 3634
imp 3635 89
imp 3614 3636
imp 3637 89
imp 1199 3638
imp 1341 3639
imp 3613 3640
imp 3589 3641
imp 3565 3642
all 3643
+ 127 0
= 3645 127
imp 3145 1136
imp 2244 1203
imp 3648 89
imp 3649 89
imp 1503 3650
imp 3651 89
imp 3652 89
imp 3151 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3150 3667
imp 3668 89
imp 3647 3669
imp 3670 89
imp 1199 3671
imp 1341 3672
imp 1280 3673
imp 1173 3674
imp 3646 3675
all 3676
all 3677
= 2183 583
imp 3679 89
all 3680
imp 3681 89
imp 3682 1136
= 1009 583
imp 3684 89
all 3685
imp 3686 89
= 1014 794
imp 1089 1203
imp 3689 89
imp 3690 89
imp 2220 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3687 3708
imp 3709 89
imp 3683 3710
imp 3711 89
imp 1199 3712
imp 998 3713
imp 964 3714
imp 1256 3715
imp 3527 3716
all 3717
all 3718
all 3719
= 1002 590
imp 3721 89
all 3722
imp 3723 89
imp 3724 1007
= 2587 590
imp 3726 89
all 3727
imp 3728 89
= 2592 929
imp 2652 1095
imp 3731 89
imp 3732 89
imp 1052 3733
imp 3734 89
imp 3735 89
imp 3730 3736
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
imp 3729 3750
imp 3751 89
imp 3725 3752
imp 3753 89
imp 1000 3754
imp 998 3755
imp 1820 3756
imp 928 3757
imp 3036 3758
all 3759
all 3760
all 3761
all 3762
= 890 590
= 2581 583
imp 3765 89
all 3766
imp 3767 89
imp 3768 1007
= 1009 761
imp 3770 89
all 3771
imp 3772 89
= 1014 892
imp 2628 1098
imp 3775 89
imp 3776 89
imp 3774 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3773 3791
imp 3792 89
imp 3769 3793
imp 3794 89
imp 1000 3795
imp 998 3796
imp 964 3797
imp 1796 3798
imp 3764 3799
all 3800
all 3801
all 3802
all 3803
all 3804
spec 1130 5 2044
spec 3805 5 3806
spec 3763 51 3807
spec 3720 0 3808
spec 3678 1 3809
spec 3644 1 3810
spec 3563 51 3811
add0 5
law 3813
mp 3555 3812 3814
mp 843 3815 2044
mp 843 3816 2044
mp 301 3817 2044
* 5 51
* 3819 51
= 3820 1
spec 53 1 2044
= 3820 52
refl 3552
law 3824
subst 3823 52 1 3822 3825
subst 3821 52 1 3822 3826
mp 3553 3818 3827
mp 3551 2044 3828
intro 3829
gen 3830
mp 887 3517 3831
intro 3832
dne 3833
gen 3834
mp 1902 3516 3835
intro 3836
= 736 939
imp 3838 89
all 3839
imp 3840 89
+ 944 112
= 17 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
imp 3849 89
imp 936 3850
imp 3851 89
imp 3852 89
imp 247 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
spec 888 127 2044
= 127 112
imp 998 89
all 3866
spec 888 17 2044
= 435 127
= 69 193
imp 3870 89
all 3871
= 59 0
imp 3873 89
spec 198 59 2044
= 0 59
= 0 1
imp 3877 89
imp 315 3878
spec 189 0 2044
spec 3879 59 3880
= 302 148
imp 3882 89
all 3883
imp 3884 89
imp 315 3885
imp 564 3886
spec 322 5 2044
spec 3887 1 3888
= 736 1513
imp 3890 89
all 3891
imp 3892 89
+ 1518 112
= 17 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3893 3899
imp 3900 89
imp 3901 89
imp 1510 3902
imp 3903 89
imp 3904 89
imp 247 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 315
spec 1726 583 2044
spec 3914 5 3915
mp 1820 3916 2044
mp 311 3889 3917
= 736 1148
imp 3919 89
all 3920
imp 3921 89
+ 1153 112
= 17 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3922 3928
imp 3929 89
imp 3930 89
imp 1146 3931
imp 3932 89
imp 3933 89
imp 247 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 315
spec 1726 112 2044
spec 3943 1 3944
mp 998 3945 2044
mp 315 3918 3946
mp 319 3881 3947
= 1 69
refl 59
law 3950
subst 3949 59 0 2044 3951
mp 3876 3948 3952
intro 3953
mp 3874 3875 3954
= 583 435
* 583 193
* 435 193
= 3957 3958
* 590 193
= 3960 3957
= 590 583
imp 3961 3962
* 761 193
= 3964 221
= 761 5
imp 3965 3966
all 3967
spec 229 583 2044
spec 3968 435 3969
spec 3963 1 3970
* 590 1
* 583 1
= 3972 3973
* 590 419
= 3975 1
* 69 583
* 435 69
* 419 590
= 3979 1
= 127 1
* 69 435
* 419 583
= 3983 1
* 17 435
* 5 3985
* 583 419
= 1 3987
= 3987 1
* 5 17
* 435 3990
* 17 112
* 583 3992
= 3993 1
* 435 17
* 5 3995
* 583 112
* 17 3997
= 3998 70
* 1 583
= 3973 4000
spec 66 435 2044
spec 4001 17 4002
refl 3996
law 4004
subst 3999 3995 3985 4003 4005
* 5 435
* 4007 17
* 17 583
* 4009 1
* 17 3973
= 4010 4011
* 148 1
* 112 59
= 4013 4014
all 4015
spec 86 5 2044
spec 4016 435 4017
spec 4012 17 4018
* 435 5
* 4020 17
* 583 17
* 4022 112
* 1 112
= 4023 4024
spec 4001 5 4002
refl 4021
law 4027
subst 4025 4020 4007 4026 4028
= 1 4023
* 4022 1
* 583 70
= 4031 4032
* 590 5
* 4034 1
* 590 59
= 4035 4036
all 4037
spec 86 435 2044
spec 4038 5 4039
spec 4033 17 4040
subst 4030 4021 3991 4041 4028
subst 3994 4021 4008 4029 4042
subst 3994 4008 3996 4019 4043
subst 3994 3996 3986 4006 4044
= 3987 3973
= 324 4024
spec 66 17 2044
spec 4047 5 4048
refl 3978
law 4050
subst 4046 69 3990 4049 4051
subst 3989 3991 3986 4045 4052
subst 3988 3978 3986 4053 4051
* 3990 435
* 3992 1
* 17 324
= 4056 4057
spec 4016 17 4017
spec 4058 435 4059
= 3983 4000
refl 3982
law 4062
subst 4061 69 3990 4049 4063
subst 3984 4055 3986 4060 4064
subst 3984 3986 3978 4054 4065
= 1 3983
= 2183 1478
imp 4068 89
all 4069
imp 4070 89
+ 1483 583
= 17 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
imp 4079 89
imp 1475 4080
imp 4081 89
imp 4082 89
imp 247 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
= 2383 761
= 2814 761
imp 4093 89
all 4094
imp 4095 89
= 435 0
imp 4096 4097
+ 761 1
= 4099 794
imp 4100 89
all 4101
imp 4102 89
+ 892 112
= 4104 1061
= 633 2603
imp 4106 89
all 4107
imp 4108 89
+ 2608 127
= 17 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4109 4115
imp 4116 89
imp 4117 89
imp 2601 4118
imp 4119 89
imp 4120 89
imp 247 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
* 59 794
= 4130 17
imp 4131 89
imp 998 4132
imp 4133 89
imp 4134 89
imp 4129 4135
imp 4136 89
imp 4137 89
imp 2859 4138
imp 4139 89
imp 4140 89
imp 4105 4141
imp 4142 89
imp 4143 89
all 4144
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
imp 4103 4155
imp 4156 89
imp 4098 4157
imp 4158 89
+ 1511 1
= 4160 794
imp 4161 89
all 4162
imp 4163 89
= 583 0
imp 4164 4165
+ 794 1
= 4167 929
imp 4168 89
all 4169
imp 4170 89
+ 1061 112
= 4172 1024
v n18
= 169 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 286
all 4179
all 4180
* 2748 5
s 4182
= 900 4183
imp 4184 89
all 4185
imp 4186 89
* 1 4183
+ 4188 435
= 17 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4187 4194
imp 4195 89
imp 4196 89
imp 4181 4197
imp 4198 89
imp 4199 89
imp 247 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
= 633 2834
imp 4209 89
all 4210
imp 4211 89
+ 2839 127
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 4220 89
imp 2832 4221
imp 4222 89
imp 4223 89
imp 247 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
* 59 929
= 4233 17
imp 4234 89
imp 998 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
imp 4208 4241
imp 4242 89
imp 4243 89
imp 4173 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4171 4258
imp 4259 89
imp 4166 4260
imp 4261 89
+ 761 435
= 4263 794
= 1002 1064
imp 4265 89
all 4266
imp 4267 89
+ 1069 590
= 17 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4268 4274
imp 4275 89
imp 4276 89
imp 1060 4277
imp 4278 89
imp 4279 89
imp 247 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
* 324 583
= 4289 127
imp 3861 4290
imp 4091 4291
imp 4288 4292
imp 4264 4293
imp 4262 4294
+ 1476 1
= 4296 929
imp 4297 89
all 4298
imp 4299 89
= 590 0
imp 4300 4301
+ 929 1
= 4303 892
imp 4304 89
all 4305
imp 4306 89
+ 1024 112
= 4308 1053
v n19
= 169 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 286
all 4315
all 4316
* 2923 5
s 4318
= 900 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 435
= 17 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
imp 4332 89
imp 4317 4333
imp 4334 89
imp 4335 89
imp 247 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
= 633 4183
imp 4345 89
all 4346
imp 4347 89
+ 4188 127
= 17 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
imp 4356 89
imp 4181 4357
imp 4358 89
imp 4359 89
imp 247 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
* 59 892
= 4369 17
imp 4370 89
imp 998 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4376 89
imp 4344 4377
imp 4378 89
imp 4379 89
imp 4309 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4307 4394
imp 4395 89
imp 4302 4396
imp 4397 89
+ 794 583
= 4399 929
= 2581 1027
imp 4401 89
all 4402
imp 4403 89
+ 1032 761
= 17 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4404 4410
imp 4411 89
imp 4412 89
imp 1023 4413
imp 4414 89
imp 4415 89
imp 247 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
= 736 903
imp 4425 89
all 4426
imp 4427 89
+ 908 112
= 17 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4428 4434
imp 4435 89
imp 4436 89
imp 899 4437
imp 4438 89
imp 4439 89
imp 247 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
= 2245 435
imp 4448 4449
imp 1089 4450
imp 4424 4451
imp 4400 4452
imp 4398 4453
all 4454
+ 1062 1
= 4456 892
imp 4457 89
all 4458
imp 4459 89
= 761 0
imp 4460 4461
+ 892 1
= 4463 1061
imp 4464 89
all 4465
imp 4466 89
+ 1053 112
= 4468 1016
v n20
= 169 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 286
all 4475
all 4476
s 4174
* 4478 5
s 4479
= 900 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 435
= 17 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
imp 4493 89
imp 4477 4494
imp 4495 89
imp 4496 89
imp 247 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
= 633 4319
imp 4506 89
all 4507
imp 4508 89
+ 4324 127
= 17 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4509 4515
imp 4516 89
imp 4517 89
imp 4317 4518
imp 4519 89
imp 4520 89
imp 247 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
* 59 1061
= 4530 17
imp 4531 89
imp 998 4532
imp 4533 89
imp 4534 89
imp 4529 4535
imp 4536 89
imp 4537 89
imp 4505 4538
imp 4539 89
imp 4540 89
imp 4469 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4467 4555
imp 4556 89
imp 4462 4557
imp 4558 89
+ 929 590
= 4560 892
imp 3913 1091
imp 2652 4562
imp 2628 4563
imp 4561 4564
imp 4559 4565
all 4566
all 4567
+ 1025 1
= 4569 1061
imp 4570 89
all 4571
imp 4572 89
= 794 0
imp 4573 4574
+ 1061 1
= 4576 1024
imp 4577 89
all 4578
imp 4579 89
+ 1016 112
= 4581 2594
v n21
= 169 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 286
all 4588
all 4589
s 4310
* 4591 5
s 4592
= 900 4593
imp 4594 89
all 4595
imp 4596 89
* 1 4593
+ 4598 435
= 17 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4597 4604
imp 4605 89
imp 4606 89
imp 4590 4607
imp 4608 89
imp 4609 89
imp 247 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
= 633 4480
imp 4619 89
all 4620
imp 4621 89
+ 4485 127
= 17 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4622 4628
imp 4629 89
imp 4630 89
imp 4477 4631
imp 4632 89
imp 4633 89
imp 247 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
* 59 1024
= 4643 17
imp 4644 89
imp 998 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 4650 89
imp 4618 4651
imp 4652 89
imp 4653 89
imp 4582 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4580 4668
imp 4669 89
imp 4575 4670
imp 4671 89
imp 998 4131
imp 4129 4673
imp 2859 4674
imp 4105 4675
imp 4672 4676
all 4677
all 4678
all 4679
+ 2347 1
= 4681 1024
imp 4682 89
all 4683
imp 4684 89
imp 4685 1007
+ 1024 1
= 4687 1053
imp 4688 89
all 4689
imp 4690 89
+ 2594 112
= 4692 2825
v n22
= 169 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 286
all 4699
all 4700
s 4470
* 4702 5
s 4703
= 900 4704
imp 4705 89
all 4706
imp 4707 89
* 1 4704
+ 4709 435
= 17 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4708 4715
imp 4716 89
imp 4717 89
imp 4701 4718
imp 4719 89
imp 4720 89
imp 247 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
= 633 4593
imp 4730 89
all 4731
imp 4732 89
+ 4598 127
= 17 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 4733 4739
imp 4740 89
imp 4741 89
imp 4590 4742
imp 4743 89
imp 4744 89
imp 247 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 1095
imp 4754 89
imp 4755 89
imp 4729 4756
imp 4757 89
imp 4758 89
imp 4693 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4691 4773
imp 4774 89
imp 4686 4775
imp 4776 89
imp 4232 1443
imp 4208 4778
imp 4173 4779
imp 4777 4780
all 4781
all 4782
all 4783
all 4784
+ 2515 1
= 4786 583
imp 4787 89
all 4788
imp 4789 89
imp 4790 1007
= 1009 1016
imp 4792 89
all 4793
imp 4794 89
= 1014 4174
v n23
= 169 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 286
all 4802
all 4803
s 4583
* 4805 5
s 4806
= 900 4807
imp 4808 89
all 4809
imp 4810 89
* 1 4807
+ 4812 435
= 17 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4811 4818
imp 4819 89
imp 4820 89
imp 4804 4821
imp 4822 89
imp 4823 89
imp 247 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 1098
imp 4833 89
imp 4834 89
imp 4796 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4795 4849
imp 4850 89
imp 4791 4851
imp 4852 89
= 890 1053
imp 4344 1444
imp 4854 4855
imp 4853 4856
all 4857
all 4858
all 4859
all 4860
all 4861
spec 1453 761 2044
spec 4862 590 4863
spec 4785 435 4864
spec 4680 127 4865
spec 4568 112 4866
spec 4455 17 4867
spec 4295 5 4868
mp 4159 4869 2044
mp 4092 4870 2044
mp 4091 4871 2044
mp 1796 4872 2044
mp 1280 4873 2044
subst 4067 3982 112 4874 4063
subst 3981 3982 3978 4066 4875
imp 4096 4165
imp 4129 4238
imp 4878 89
imp 4879 89
imp 2859 4880
imp 4881 89
imp 4882 89
imp 4105 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4103 4897
imp 4898 89
imp 4877 4899
imp 4900 89
imp 4164 4301
imp 4232 4374
imp 4903 89
imp 4904 89
imp 4208 4905
imp 4906 89
imp 4907 89
imp 4173 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4171 4922
imp 4923 89
imp 4902 4924
imp 4925 89
* 324 590
= 4927 127
imp 3861 4928
imp 4091 4929
imp 4288 4930
imp 4264 4931
imp 4926 4932
imp 4300 4461
imp 4368 4535
imp 4935 89
imp 4936 89
imp 4344 4937
imp 4938 89
imp 4939 89
imp 4309 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4307 4954
imp 4955 89
imp 4934 4956
imp 4957 89
= 1090 435
imp 4448 4959
imp 1089 4960
imp 4424 4961
imp 4400 4962
imp 4958 4963
all 4964
imp 4460 4574
imp 4529 4648
imp 4967 89
imp 4968 89
imp 4505 4969
imp 4970 89
imp 4971 89
imp 4469 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4467 4986
imp 4987 89
imp 4966 4988
imp 4989 89
imp 3913 4131
imp 2652 4991
imp 2628 4992
imp 4561 4993
imp 4990 4994
all 4995
all 4996
= 929 0
imp 4573 4998
* 59 1053
= 5000 17
imp 5001 89
imp 998 5002
imp 5003 89
imp 5004 89
imp 4642 5005
imp 5006 89
imp 5007 89
imp 4618 5008
imp 5009 89
imp 5010 89
imp 4582 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 4580 5025
imp 5026 89
imp 4999 5027
imp 5028 89
imp 998 4234
imp 4129 5030
imp 2859 5031
imp 4105 5032
imp 5029 5033
all 5034
all 5035
all 5036
spec 4785 583 4864
spec 5037 127 5038
spec 4997 112 5039
spec 4965 17 5040
spec 4933 5 5041
mp 4901 5042 2044
mp 4092 5043 2044
mp 4091 5044 2044
mp 1796 5045 2044
mp 1280 5046 2044
subst 3980 112 3978 4876 5047
* 5 4009
= 1 3979
* 3990 583
spec 4058 583 4059
* 1 590
= 3979 5053
refl 3977
law 5055
subst 5054 69 3990 4049 5056
subst 3980 5051 5049 5052 5057
subst 5050 3977 5049 5058 5056
* 583 3990
* 590 3992
= 5061 1
* 5 4022
* 590 112
* 17 5064
= 5065 70
= 3972 5053
spec 66 583 2044
spec 5067 17 5068
refl 5063
law 5070
subst 5066 4022 4009 5069 5071
* 5 583
* 5073 17
* 17 590
* 5075 1
* 17 3972
= 5076 5077
spec 4016 583 4017
spec 5078 17 5079
* 583 5
* 5081 17
* 590 17
* 5083 112
= 5084 4024
spec 5067 5 5068
refl 5082
law 5087
subst 5085 5081 5073 5086 5088
= 1 5084
* 5083 1
* 590 70
= 5091 5092
* 761 5
* 5094 1
* 761 59
= 5095 5096
all 5097
spec 86 583 2044
spec 5098 5 5099
spec 5093 17 5100
subst 5090 5082 5060 5101 5088
subst 5062 5082 5074 5089 5102
subst 5062 5074 5063 5080 5103
subst 5062 5063 5049 5072 5104
= 3975 3972
* 583 69
refl 5107
law 5108
subst 5106 69 3990 4049 5109
subst 3976 5060 5049 5105 5110
subst 3976 5049 3977 5059 5111
subst 3976 3977 3978 5048 5112
subst 3974 69 193 2044 5113
mp 3959 3971 5114
mp 3956 2044 5115
intro 5116
gen 5117
mp 3872 3955 5118
intro 5119
dne 5120
mp 3869 2044 5121
intro 5122
gen 5123
mp 3867 3868 5124
intro 5125
dne 5126
mp 3865 2044 5127
intro 5128
gen 5129
mp 3863 3864 5130
intro 5131
dne 5132
mp 2056 2044 5133
intro 5134
gen 5135
mp 3863 3864 5136
intro 5137
dne 5138
mp 37 2044 5139
intro 5140
gen 5141
mp 1769 2082 5142
intro 5143
dne 5144
mp 104 2044 5145
intro 5146
spec 3426 1 3427
mp 1765 5148 2044
mp 1869 5149 2044
subst 3300 1 0 5150 3353
subst 3139 0 1 5151 3430
mp 104 2044 5152
intro 5153
mp 2055 5147 5154
intro 5155
dne 5156
intro 5157
intro 5158
gen 5159
gen 5160
gen 5161
gen 5162
mp 1875 3837 5163
intro 5164
mp 1732 2044 2044
intro 5166
intro 5167
mp 1755 2044 5168
intro 5169
dne 5170
mp 1731 5171 2044
intro 5172
intro 5173
gen 5174
gen 5175
gen 5176
mp 1761 5165 5177
intro 5178
imp 1368 315
all 5180
imp 1726 5181
all 5182
imp 1341 315
all 5184
ind 1726
spec 1343 1 2044
mp 1341 5187 2044
subst 3300 1 51 5188 3353
spec 306 0 2044
subst 315 51 1 5189 5190
intro 5191
gen 5192
mp 5185 5186 5193
= 169 1001
imp 5195 89
all 5196
imp 5197 89
imp 5198 286
all 5199
all 5200
* 1643 5
s 5202
= 736 5203
imp 5204 89
all 5205
imp 5206 89
* 1 5203
+ 5208 112
= 17 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5207 5214
imp 5215 89
imp 5216 89
imp 5201 5217
imp 5218 89
imp 5219 89
imp 247 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
= 5 374
imp 5229 89
imp 998 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5228 5235
spec 1412 5 2044
spec 5236 1 5237
mp 1368 5238 2044
subst 3026 5 1403 2044 3297
= 302 369
imp 5241 89
all 5242
imp 5243 89
= 302 632
imp 5245 89
all 5246
imp 5247 89
= 302 639
imp 5249 89
all 5250
imp 5251 89
imp 315 5252
imp 5248 5253
spec 322 168 2044
spec 5254 1 5255
spec 306 17 2044
mp 5244 5256 5257
imp 998 315
spec 5259 1 2044
mp 1402 5260 2044
mp 315 5258 5261
subst 315 1403 5 5240 5262
intro 5263
mp 1404 2044 2044
intro 5265
intro 5266
mp 1406 2044 5267
intro 5268
dne 5269
mp 1404 5264 5270
intro 5271
mp 1402 2044 2044
intro 5273
intro 5274
mp 1406 2044 5275
intro 5276
dne 5277
mp 1402 5272 5278
intro 5279
mp 1407 5280 2044
mp 311 2044 5281
intro 5282
gen 5283
mp 1409 5239 5284
intro 5285
dne 5286
intro 5287
gen 5288
intro 5289
gen 5290
mp 5183 5194 5291
mp 1727 5179 5292
intro 5293
imp 2339 2091
imp 2309 2099
imp 5296 89
imp 5297 89
imp 2382 5298
imp 5299 89
imp 5300 89
imp 2346 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 2345 5315
imp 5316 89
imp 5295 5317
imp 5318 89
+ 112 17
= 5320 0
imp 2508 5321
+ 590 583
* 59 5323
= 5324 17
imp 5325 89
imp 998 5326
imp 5327 89
imp 5328 89
imp 2478 5329
imp 5330 89
imp 5331 89
imp 2550 5332
imp 5333 89
imp 5334 89
imp 2514 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 2513 5349
imp 5350 89
imp 5322 5351
imp 5352 89
= 1231 0
imp 2741 5354
+ 761 590
* 59 5356
= 5357 17
imp 5358 89
imp 998 5359
imp 5360 89
imp 5361 89
imp 2711 5362
imp 5363 89
imp 5364 89
imp 2783 5365
imp 5366 89
imp 5367 89
imp 2747 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 2746 5382
imp 5383 89
imp 5355 5384
imp 5385 89
* 634 1
* 972 5387
* 5388 1231
* 1001 17
= 5389 5390
= 169 1511
imp 5392 89
all 5393
imp 5394 89
imp 5395 286
all 5396
all 5397
* 937 112
s 5399
+ 5400 1
* 2736 5
s 5402
= 5401 5403
imp 5404 89
all 5405
imp 5406 89
* 1 5403
+ 5408 5399
= 17 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5407 5414
imp 5415 89
imp 5416 89
imp 5398 5417
imp 5418 89
imp 5419 89
imp 247 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
* 901 127
s 5429
+ 5430 1
= 5431 1923
imp 5432 89
all 5433
imp 5434 89
+ 1928 5429
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5435 5441
imp 5442 89
imp 5443 89
imp 1920 5444
imp 5445 89
imp 5446 89
imp 247 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
* 1511 435
s 5456
+ 5457 1
= 5458 1589
imp 5459 89
all 5460
imp 5461 89
+ 1594 5456
= 17 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5462 5468
imp 5469 89
imp 5470 89
imp 1586 5471
imp 5472 89
imp 5473 89
imp 247 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
+ 844 634
= 5483 1001
+ 1001 844
= 5485 937
* 1476 583
s 5487
+ 5488 1
= 5489 1660
imp 5490 89
all 5491
imp 5492 89
+ 1665 5487
= 17 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 89
imp 1657 5502
imp 5503 89
imp 5504 89
imp 247 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
= 736 1923
imp 5514 89
all 5515
imp 5516 89
+ 1928 112
= 17 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5517 5523
imp 5524 89
imp 5525 89
imp 1920 5526
imp 5527 89
imp 5528 89
imp 247 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
* 5390 1
* 5538 1686
= 5539 5399
= 2912 937
imp 5541 89
all 5542
imp 5543 89
= 1686 0
imp 5544 5545
= 2581 901
imp 5547 89
all 5548
imp 5549 89
+ 1476 112
= 5551 1062
= 633 2758
imp 5553 89
all 5554
imp 5555 89
+ 2763 127
= 17 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5556 5562
imp 5563 89
imp 5564 89
imp 2755 5565
imp 5566 89
imp 5567 89
imp 247 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
+ 794 761
* 59 5577
= 5578 17
imp 5579 89
imp 998 5580
imp 5581 89
imp 5582 89
imp 5576 5583
imp 5584 89
imp 5585 89
imp 2958 5586
imp 5587 89
imp 5588 89
imp 5552 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5550 5603
imp 5604 89
imp 5546 5605
imp 5606 89
imp 5540 5607
imp 5537 5608
imp 5482 5609
imp 5513 5610
imp 5486 5611
+ 937 1001
= 5613 901
* 1062 590
s 5615
+ 5616 1
= 5617 2357
imp 5618 89
all 5619
imp 5620 89
+ 2362 5615
= 17 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5621 5627
imp 5628 89
imp 5629 89
imp 2354 5630
imp 5631 89
imp 5632 89
imp 247 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
= 736 1589
imp 5642 89
all 5643
imp 5644 89
+ 1594 112
= 17 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5645 5651
imp 5652 89
imp 5653 89
imp 1586 5654
imp 5655 89
imp 5656 89
imp 247 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
= 2094 5429
+ 1587 1
= 5667 901
imp 5668 89
all 5669
imp 5670 89
= 2093 0
imp 5671 5672
= 2814 1511
imp 5674 89
all 5675
imp 5676 89
+ 1062 112
= 5678 1025
= 169 4478
imp 5680 89
all 5681
imp 5682 89
imp 5683 286
all 5684
all 5685
s 2748
* 5687 5
s 5688
= 900 5689
imp 5690 89
all 5691
imp 5692 89
* 1 5689
+ 5694 435
= 17 5695
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
imp 5693 5700
imp 5701 89
imp 5702 89
imp 5686 5703
imp 5704 89
imp 5705 89
imp 247 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
= 633 2933
imp 5715 89
all 5716
imp 5717 89
+ 2938 127
= 17 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5718 5724
imp 5725 89
imp 5726 89
imp 2930 5727
imp 5728 89
imp 5729 89
imp 247 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
+ 929 794
* 59 5739
= 5740 17
imp 5741 89
imp 998 5742
imp 5743 89
imp 5744 89
imp 5738 5745
imp 5746 89
imp 5747 89
imp 5714 5748
imp 5749 89
imp 5750 89
imp 5679 5751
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
imp 5677 5765
imp 5766 89
imp 5673 5767
imp 5768 89
imp 5666 5769
imp 5665 5770
imp 2309 5771
imp 5641 5772
imp 5614 5773
all 5774
+ 901 937
= 5776 1511
= 736 1660
imp 5778 89
all 5779
imp 5780 89
+ 1665 112
= 17 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5781 5787
imp 5788 89
imp 5789 89
imp 1657 5790
imp 5791 89
imp 5792 89
imp 247 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
+ 1658 1
= 5802 1511
imp 5803 89
all 5804
imp 5805 89
= 5323 0
imp 5806 5807
= 4160 1476
imp 5809 89
all 5810
imp 5811 89
+ 1025 112
= 5813 2347
= 169 4591
imp 5815 89
all 5816
imp 5817 89
imp 5818 286
all 5819
all 5820
s 2923
* 5822 5
s 5823
= 900 5824
imp 5825 89
all 5826
imp 5827 89
* 1 5824
+ 5829 435
= 17 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
imp 5837 89
imp 5821 5838
imp 5839 89
imp 5840 89
imp 247 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
= 633 5689
imp 5850 89
all 5851
imp 5852 89
+ 5694 127
= 17 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5853 5859
imp 5860 89
imp 5861 89
imp 5686 5862
imp 5863 89
imp 5864 89
imp 247 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
+ 892 929
* 59 5874
= 5875 17
imp 5876 89
imp 998 5877
imp 5878 89
imp 5879 89
imp 5873 5880
imp 5881 89
imp 5882 89
imp 5849 5883
imp 5884 89
imp 5885 89
imp 5814 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5812 5900
imp 5901 89
imp 5808 5902
imp 5903 89
imp 5325 5904
imp 5801 5905
imp 2478 5906
imp 2550 5907
imp 5777 5908
all 5909
all 5910
+ 2355 1
= 5912 1476
imp 5913 89
all 5914
imp 5915 89
= 5356 0
imp 5916 5917
= 4296 1062
imp 5919 89
all 5920
imp 5921 89
+ 2347 112
= 5923 2515
= 169 4702
imp 5925 89
all 5926
imp 5927 89
imp 5928 286
all 5929
all 5930
s 4478
* 5932 5
s 5933
= 900 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 435
= 17 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
imp 5947 89
imp 5931 5948
imp 5949 89
imp 5950 89
imp 247 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
= 633 5824
imp 5960 89
all 5961
imp 5962 89
+ 5829 127
= 17 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5963 5969
imp 5970 89
imp 5971 89
imp 5821 5972
imp 5973 89
imp 5974 89
imp 247 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
+ 1061 892
* 59 5984
= 5985 17
imp 5986 89
imp 998 5987
imp 5988 89
imp 5989 89
imp 5983 5990
imp 5991 89
imp 5992 89
imp 5959 5993
imp 5994 89
imp 5995 89
imp 5924 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 5922 6010
imp 6011 89
imp 5918 6012
imp 6013 89
imp 5358 6014
imp 998 6015
imp 2711 6016
imp 2783 6017
imp 2747 6018
all 6019
all 6020
all 6021
+ 2523 1
= 6023 1062
imp 6024 89
all 6025
imp 6026 89
imp 6027 1007
= 4456 1025
imp 6029 89
all 6030
imp 6031 89
+ 2515 112
= 6033 2748
= 169 4805
imp 6035 89
all 6036
imp 6037 89
imp 6038 286
all 6039
all 6040
s 4591
* 6042 5
s 6043
= 900 6044
imp 6045 89
all 6046
imp 6047 89
* 1 6044
+ 6049 435
= 17 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6048 6055
imp 6056 89
imp 6057 89
imp 6041 6058
imp 6059 89
imp 6060 89
imp 247 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
= 633 5934
imp 6070 89
all 6071
imp 6072 89
+ 5939 127
= 17 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6073 6079
imp 6080 89
imp 6081 89
imp 5931 6082
imp 6083 89
imp 6084 89
imp 247 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 1095
imp 6094 89
imp 6095 89
imp 6069 6096
imp 6097 89
imp 6098 89
imp 6034 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6032 6113
imp 6114 89
imp 6028 6115
imp 6116 89
imp 1000 6117
imp 998 6118
imp 5576 6119
imp 2958 6120
imp 5552 6121
all 6122
all 6123
all 6124
all 6125
= 890 1025
+ 2756 1
= 6128 583
imp 6129 89
all 6130
imp 6131 89
imp 6132 1007
= 1009 2347
imp 6134 89
all 6135
imp 6136 89
= 1014 2923
s 4694
= 169 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 286
all 6144
all 6145
s 4702
* 6147 5
s 6148
= 900 6149
imp 6150 89
all 6151
imp 6152 89
* 1 6149
+ 6154 435
= 17 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6153 6160
imp 6161 89
imp 6162 89
imp 6146 6163
imp 6164 89
imp 6165 89
imp 247 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 1098
imp 6175 89
imp 6176 89
imp 6138 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
imp 6137 6191
imp 6192 89
imp 6133 6193
imp 6194 89
imp 1000 6195
imp 998 6196
imp 964 6197
imp 5714 6198
imp 6127 6199
all 6200
all 6201
all 6202
all 6203
all 6204
spec 1130 1001 2044
spec 6205 844 6206
spec 6126 1231 6207
spec 6022 634 6208
spec 5911 5390 6209
spec 5775 972 6210
spec 5612 5387 6211
= 5485 1
+ 844 435
s 6214
+ 1001 583
s 6216
= 6217 193
refl 6215
law 6219
subst 6218 6214 590 2044 6220
+ 435 583
+ 51 6222
+ 51 6223
= 1 6217
= 6217 1
+ 6223 51
+ 583 590
+ 51 6228
+ 6229 51
= 6230 1
+ 6222 51
+ 51 6232
+ 6228 51
+ 51 6234
= 6235 302
= 6234 1
+ 51 583
+ 435 6238
+ 583 302
+ 51 1009
= 6240 6241
+ 590 8
+ 5 2587
= 6243 6244
all 6245
spec 34 435 2044
spec 6246 51 6247
spec 6242 583 6248
+ 583 51
+ 435 6250
+ 590 51
+ 583 6252
= 6253 1009
+ 1 590
= 2587 6255
spec 15 583 2044
spec 6256 51 6257
refl 6251
law 6259
subst 6254 6250 6238 6258 6260
+ 6228 1
+ 583 2587
= 6262 6263
+ 590 5
+ 6265 1
= 6266 6243
all 6267
spec 23 435 2044
spec 6268 583 6269
spec 6264 51 6270
subst 6237 6251 6239 6261 6271
subst 6237 6239 6223 6249 6272
refl 6233
law 6274
subst 6236 6232 6223 6273 6275
+ 6229 1
+ 51 6262
= 6277 6278
+ 51 5
+ 6280 1
+ 51 8
= 6281 6282
all 6283
spec 23 51 2044
spec 6284 6222 6285
spec 6279 51 6286
subst 6231 6233 6224 6276 6287
s 6223
= 1 6230
+ 6223 0
s 6291
+ 6229 0
s 6293
= 6294 193
add0 6223
law 6296
refl 6292
law 6298
subst 6295 6291 6223 6297 6299
addS 6223 0
law 6301
subst 6231 6292 6289 6300 6302
refl 6227
law 6304
subst 6290 6227 6289 6303 6305
= 6216 1
+ 6238 435
+ 51 590
+ 6309 583
= 6310 1
+ 51 2093
+ 51 5323
= 6313 302
spec 6256 435 6257
refl 6312
law 6316
subst 6314 2093 6222 6315 6317
+ 6309 1
+ 51 2587
= 6319 6320
spec 6284 583 6285
spec 6321 435 6322
subst 6311 6312 6223 6318 6323
+ 1 583
= 6216 6325
= 1001 1
= 1 6252
= 6252 1
+ 583 0
s 6330
+ 590 0
s 6332
= 6333 193
add0 583
law 6335
refl 6331
law 6337
subst 6334 6330 583 6336 6338
addS 583 0
law 6340
subst 6329 6331 844 6339 6341
refl 6250
law 6343
subst 6328 6250 844 6342 6344
subst 6327 6250 6238 6258 6345
refl 6214
law 6347
subst 6326 844 6238 6346 6348
subst 6307 6308 6223 6324 6349
subst 6218 6214 6223 6350 6220
subst 6226 6289 6227 6306 6351
subst 6226 6227 6224 6288 6352
subst 6225 6215 6224 6353 6220
+ 51 435
+ 6238 6355
+ 6309 6238
= 6357 1
+ 583 6355
+ 51 6359
+ 590 6238
+ 51 6361
= 6362 302
= 6361 1
+ 590 302
= 6365 6320
+ 761 8
+ 5 4099
= 6367 6368
all 6369
spec 34 583 2044
spec 6370 51 6371
spec 6366 435 6372
subst 6364 6312 6223 6318 6373
refl 6360
law 6375
subst 6363 6359 6223 6374 6376
spec 6321 6355 6322
subst 6358 6360 6224 6377 6378
+ 6238 634
+ 6309 844
= 6381 6319
= 844 1
+ 435 51
= 1009 6325
spec 15 435 2044
spec 6385 51 6386
= 1 6250
= 6250 1
+ 435 0
s 6390
= 6331 193
add0 435
law 6393
refl 6391
law 6395
subst 6392 6390 435 6394 6396
addS 435 0
law 6398
subst 6389 6391 634 6397 6399
refl 6384
law 6401
subst 6388 6384 634 6400 6402
subst 6383 6384 6355 6387 6403
refl 6380
law 6405
subst 6382 634 6355 6404 6406
+ 1 844
= 5485 6408
refl 5483
law 6410
subst 6409 844 6238 6346 6411
subst 6213 6380 6356 6407 6412
subst 6213 6356 6224 6379 6413
subst 6213 6224 6215 6354 6414
subst 6213 6215 1001 6221 6415
mp 5484 6212 6416
= 736 1478
imp 6418 89
all 6419
imp 6420 89
+ 1483 112
= 17 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6421 6427
imp 6428 89
imp 6429 89
imp 1475 6430
imp 6431 89
imp 6432 89
imp 247 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
* 1476 112
s 6442
+ 6443 1
= 6444 1660
imp 6445 89
all 6446
imp 6447 89
+ 1665 6442
= 17 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 6448 6454
imp 6455 89
imp 6456 89
imp 1657 6457
imp 6458 89
imp 6459 89
imp 247 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6441 6468
spec 884 590 2044
spec 6469 17 6470
mp 1796 6471 2044
mp 5482 6417 6472
* 1511 112
s 6474
+ 6475 1
= 6476 1589
imp 6477 89
all 6478
imp 6479 89
+ 1594 6474
= 17 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6480 6486
imp 6487 89
imp 6488 89
imp 1586 6489
imp 6490 89
imp 6491 89
imp 247 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 3913 6500
spec 884 583 2044
spec 6501 5 6502
mp 1820 6503 2044
mp 5455 6473 6504
* 901 112
s 6506
+ 6507 1
= 6508 1923
imp 6509 89
all 6510
imp 6511 89
+ 1928 6506
= 17 6513
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 6512 6518
imp 6519 89
imp 6520 89
imp 1920 6521
imp 6522 89
imp 6523 89
imp 247 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 4448 6532
spec 884 435 2044
spec 6533 1 6534
mp 3861 6535 2044
mp 5428 6505 6536
* 5390 972
* 6538 1686
= 6539 1
* 5 5387
* 6541 127
* 844 6542
* 972 1
* 6544 112
* 634 6545
+ 6543 6546
* 17 972
* 6548 435
* 1001 6549
* 5390 5
* 6551 127
* 844 6552
+ 6550 6553
= 6554 1
* 844 17
* 634 17
+ 6556 6557
* 1001 112
* 844 112
+ 6559 6560
* 193 112
= 6561 6562
= 1 761
= 1 6216
subst 6565 6214 590 2044 6348
refl 590
law 6567
subst 6564 590 6214 6566 6568
= 6561 1
+ 3985 4009
+ 17 6571
+ 17 6572
* 6215 17
* 6217 112
= 1 6575
= 6575 1
* 6224 17
+ 51 6229
* 6579 112
= 6580 1
* 51 17
* 6223 17
+ 6582 6583
* 51 112
* 6229 112
+ 6585 6586
= 6587 1
+ 17 6583
+ 112 6586
= 6590 113
= 6586 1
* 6222 17
+ 6582 6593
* 6228 112
+ 6585 6595
= 6596 1
+ 17 6593
+ 112 6595
= 6599 113
= 6595 1
+ 3995 4022
+ 3997 5064
= 6603 1
+ 3985 4022
* 112 583
+ 6606 5064
+ 6606 1
= 6607 6608
refl 6605
law 6610
subst 6609 4022 4009 5069 6611
+ 1 5064
= 6603 6613
refl 6602
law 6615
subst 6614 3995 3985 4003 6616
subst 6604 6605 6571 6612 6617
* 6228 1
+ 3973 3972
= 6619 6620
* 6265 1
+ 3972 59
= 6622 6623
all 6624
spec 80 435 2044
spec 6625 583 6626
spec 6621 17 6627
subst 6601 6602 6571 6618 6628
refl 6598
law 6630
subst 6600 6593 6571 6629 6631
+ 1 6595
= 6596 6633
spec 56 17 2044
refl 6594
law 6636
subst 6634 6582 17 6635 6637
subst 6597 6598 6572 6632 6638
* 6229 1
+ 55 6619
= 6640 6641
* 6280 1
+ 55 59
= 6643 6644
all 6645
spec 80 51 2044
spec 6646 6222 6647
spec 6642 17 6648
subst 6592 6594 6572 6639 6649
refl 6589
law 6651
subst 6591 6583 6572 6650 6652
+ 1 6586
= 6587 6654
refl 6584
law 6656
subst 6655 6582 17 6635 6657
subst 6588 6589 6573 6653 6658
* 6579 1
+ 55 6640
= 6660 6661
spec 6646 6223 6647
spec 6662 17 6663
subst 6581 6584 6573 6659 6664
= 6575 4024
refl 6574
law 6667
subst 6666 6215 6224 6353 6668
subst 6577 6578 6573 6665 6669
subst 6576 6574 6573 6670 6668
+ 17 4009
+ 17 3985
+ 6672 6673
* 112 590
+ 112 6675
+ 112 6606
+ 6676 6677
= 6678 1
+ 4009 6673
+ 17 6680
+ 6675 6677
+ 112 6682
= 6683 113
= 6682 1
+ 4009 3985
+ 17 6686
+ 6675 6606
+ 112 6688
= 6689 113
+ 6675 1
+ 1 6675
= 6691 6692
spec 15 4009 2044
spec 6693 3985 6694
refl 6687
law 6696
subst 6690 6686 6571 6695 6697
+ 6675 113
+ 112 6691
= 6699 6700
* 127 761
+ 6702 8
+ 6702 1
+ 5 6704
= 6703 6705
all 6706
spec 34 4009 2044
spec 6707 17 6708
spec 6701 3985 6709
subst 6685 6687 6572 6698 6710
refl 6681
law 6712
subst 6684 6680 6572 6711 6713
+ 6676 1
= 6715 6700
+ 127 5
+ 6717 1
+ 127 8
= 6718 6719
all 6720
spec 23 17 2044
spec 6721 4009 6722
spec 6716 6673 6723
subst 6679 6681 6573 6714 6724
+ 6672 6557
+ 6676 6560
= 6727 6715
= 6560 1
* 6355 17
* 6238 112
= 6731 1
+ 6582 3995
+ 6585 3997
= 6734 1
+ 17 3995
+ 112 3997
= 6737 113
refl 6736
law 6739
subst 6738 3995 3985 4003 6740
+ 1 3997
= 6734 6742
refl 6733
law 6744
subst 6743 6582 17 6635 6745
subst 6735 6736 6673 6741 6746
* 6238 1
+ 55 3973
= 6748 6749
spec 6646 435 6647
spec 6750 17 6751
subst 6732 6733 6673 6747 6752
= 6560 4024
refl 6557
law 6755
subst 6754 634 6355 6404 6756
subst 6729 6730 6673 6753 6757
refl 6726
law 6759
subst 6728 6557 6673 6758 6760
+ 1 6560
= 6561 6762
= 6559 1
* 6238 17
* 6309 112
= 6766 1
+ 6582 4022
+ 6585 5064
= 6769 1
+ 17 4022
+ 112 5064
= 6772 113
refl 6771
law 6774
subst 6773 4022 4009 5069 6775
= 6769 6613
refl 6768
law 6778
subst 6777 6582 17 6635 6779
subst 6770 6771 6672 6776 6780
* 6309 1
+ 55 3972
= 6782 6783
spec 6646 583 6647
spec 6784 17 6785
subst 6767 6768 6672 6781 6786
= 6559 4024
refl 6556
law 6789
subst 6788 844 6238 6346 6790
subst 6764 6765 6672 6787 6791
refl 6558
law 6793
subst 6763 6556 6672 6792 6794
subst 6570 6726 6674 6761 6795
subst 6570 6674 6573 6725 6796
subst 6570 6573 6574 6671 6797
subst 6563 6214 590 6569 6798
* 1001 1
+ 6800 6553
= 6801 6561
= 1 6549
+ 583 634
= 6804 590
imp 2585 1007
imp 2628 3733
imp 6807 89
imp 6808 89
imp 2593 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 2591 6823
imp 6824 89
imp 6806 6825
imp 6826 89
+ 590 844
= 6828 761
* 70 435
= 6830 112
imp 5537 6831
imp 1796 6832
imp 4091 6833
imp 6829 6834
imp 4159 6835
+ 761 1001
= 6837 794
= 2151 127
imp 5665 6839
imp 2244 6840
imp 4288 6841
imp 6838 6842
imp 4262 6843
all 6844
+ 794 937
= 6846 929
imp 5801 2246
imp 1089 6848
imp 1052 6849
imp 6847 6850
imp 4398 6851
all 6852
all 6853
imp 998 1091
imp 2652 6855
imp 2628 6856
imp 2593 6857
imp 4559 6858
all 6859
all 6860
all 6861
imp 4573 1007
imp 4642 1095
imp 6864 89
imp 6865 89
imp 4618 6866
imp 6867 89
imp 6868 89
imp 4582 6869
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
imp 4580 6883
imp 6884 89
imp 6863 6885
imp 6886 89
imp 4129 1443
imp 2859 6888
imp 4105 6889
imp 6887 6890
all 6891
all 6892
all 6893
all 6894
= 4681 583
imp 6896 89
all 6897
imp 6898 89
imp 6899 1007
= 1009 1053
imp 6901 89
all 6902
imp 6903 89
= 1014 2825
imp 4729 1098
imp 6906 89
imp 6907 89
imp 6905 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6904 6922
imp 6923 89
imp 6900 6924
imp 6925 89
= 890 1024
imp 4208 1444
imp 6927 6928
imp 6926 6929
all 6930
all 6931
all 6932
all 6933
all 6934
spec 1453 590 2044
spec 6935 583 6936
spec 6895 127 6937
spec 6862 634 6938
spec 6854 17 6939
spec 6845 5 6940
spec 6836 5387 6941
mp 6827 6942 2044
= 6828 1
subst 6565 6214 6223 6350 6348
= 6828 2587
refl 6804
law 6947
subst 6946 634 6355 6404 6948
subst 6944 6359 6223 6374 6949
subst 6944 6223 6214 6945 6950
subst 6944 6214 590 2044 6951
mp 6805 6943 6952
mp 1796 6953 2044
mp 1820 6954 2044
mp 5428 6955 6536
refl 6542
law 6957
subst 6803 6542 17 6956 6958
* 844 1
+ 6559 6960
= 6961 6561
= 1 6552
= 6214 590
imp 2680 2188
imp 2711 2250
imp 6966 89
imp 6967 89
imp 2628 6968
imp 6969 89
imp 6970 89
imp 2687 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 2685 6985
imp 6986 89
imp 6965 6987
imp 6988 89
= 2814 937
imp 6990 89
all 6991
imp 6992 89
imp 6993 1007
= 2581 794
imp 6995 89
all 6996
imp 6997 89
= 5551 1061
imp 5576 1095
imp 7000 89
imp 7001 89
imp 2859 7002
imp 7003 89
imp 7004 89
imp 6999 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 6998 7019
imp 7020 89
imp 6994 7021
imp 7022 89
= 6216 761
* 5538 127
= 7025 112
imp 4448 7026
imp 5482 7027
imp 4091 7028
imp 7024 7029
imp 7023 7030
= 4160 901
imp 7032 89
all 7033
imp 7034 89
imp 7035 4097
= 2814 929
imp 7037 89
all 7038
imp 7039 89
= 5678 1024
imp 5738 4135
imp 7042 89
imp 7043 89
imp 4208 7044
imp 7045 89
imp 7046 89
imp 7041 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7040 7061
imp 7062 89
imp 7036 7063
imp 7064 89
+ 937 590
= 7066 794
= 1539 127
imp 3913 7068
imp 2309 7069
imp 4288 7070
imp 7067 7071
imp 7065 7072
all 7073
= 4296 1511
imp 7075 89
all 7076
imp 7077 89
imp 7078 4165
= 4160 892
imp 7080 89
all 7081
imp 7082 89
= 5813 1053
imp 5873 4238
imp 7085 89
imp 7086 89
imp 4344 7087
imp 7088 89
imp 7089 89
imp 7084 7090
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
imp 7083 7104
imp 7105 89
imp 7079 7106
imp 7107 89
+ 901 761
= 7109 929
imp 6441 2152
imp 2478 7111
imp 1052 7112
imp 7110 7113
imp 7108 7114
all 7115
all 7116
= 4456 1476
imp 7118 89
all 7119
imp 7120 89
imp 7121 4301
= 4296 1061
imp 7123 89
all 7124
imp 7125 89
= 5923 1016
imp 5983 4374
imp 7128 89
imp 7129 89
imp 4505 7130
imp 7131 89
imp 7132 89
imp 7127 7133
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
imp 7126 7147
imp 7148 89
imp 7122 7149
imp 7150 89
imp 998 2246
imp 2711 7152
imp 2628 7153
imp 2687 7154
imp 7151 7155
all 7156
all 7157
all 7158
= 4569 1062
imp 7160 89
all 7161
imp 7162 89
imp 7163 1007
= 4456 1024
imp 7165 89
all 7166
imp 7167 89
= 6033 2594
imp 4618 6096
imp 7170 89
imp 7171 89
imp 7169 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7168 7186
imp 7187 89
imp 7164 7188
imp 7189 89
imp 5576 1443
imp 2859 7191
imp 6999 7192
imp 7190 7193
all 7194
all 7195
all 7196
all 7197
spec 6935 844 6936
spec 7198 112 7199
spec 7159 435 7200
spec 7117 17 7201
spec 7074 972 7202
spec 7031 1 7203
mp 6989 7204 2044
mp 6964 7205 2044
mp 1796 7206 2044
mp 5455 7207 6504
mp 3861 7208 2044
refl 6545
law 7210
subst 6963 6545 17 7209 7211
subst 6962 17 6545 7212 6794
subst 6802 17 6542 6959 7213
subst 6555 6558 5390 6799 7214
* 5 112
* 1 7216
* 112 435
* 5 7218
* 1 7219
* 435 583
* 112 7221
* 5 7222
* 1 7223
* 5 6606
* 1 7225
* 5 127
* 1 7227
* 127 435
* 5 7229
* 1 7230
* 127 7221
* 5 7232
* 1 7233
* 127 583
* 5 7235
* 1 7236
+ 7234 7237
+ 7231 7238
+ 7228 7239
+ 7226 7240
+ 7224 7241
+ 7220 7242
+ 7217 7243
= 1 6554
+ 7224 7226
+ 7220 7246
+ 7217 7247
+ 7240 7248
* 17 7221
* 5 7250
* 583 590
* 435 7252
* 17 7253
* 5 7254
* 435 590
* 17 7256
* 5 7257
+ 7255 7258
+ 7251 7259
+ 3986 7260
* 17 127
* 5 7262
* 17 7235
* 5 7264
* 127 7252
* 17 7266
* 5 7267
* 127 590
* 17 7269
* 5 7270
+ 7268 7271
+ 7265 7272
+ 7263 7273
+ 7261 7274
= 7275 1
+ 7226 7239
+ 7224 7277
+ 7220 7278
+ 7217 7279
+ 7228 7280
+ 7271 7260
+ 7268 7282
+ 7265 7283
+ 7263 7284
+ 3986 7285
= 7286 1
+ 7228 7279
+ 7217 7288
+ 3986 7284
+ 7263 7290
+ 7263 1
= 7291 7292
= 7290 1
+ 7228 7278
+ 7220 7295
+ 3986 7283
+ 7265 7297
+ 7265 1
= 7298 7299
= 7297 1
+ 7228 7277
+ 7224 7302
+ 3986 7282
+ 7268 7304
+ 7268 1
= 7305 7306
+ 7271 1
+ 3986 7308
+ 3986 1
+ 7271 7310
= 7309 7311
* 17 6606
+ 7313 8
+ 7313 1
+ 5 7315
= 7314 7316
all 7317
spec 34 7228 2044
spec 7318 7226 7319
spec 7312 7239 7320
refl 7303
law 7322
subst 7307 7302 7241 7321 7323
+ 3986 7306
+ 7268 7310
= 7325 7326
spec 7318 7224 7319
spec 7327 7277 7328
subst 7301 7303 7242 7324 7329
refl 7296
law 7331
subst 7300 7295 7242 7330 7332
+ 3986 7299
+ 7265 7310
= 7334 7335
spec 7318 7220 7319
spec 7336 7278 7337
subst 7294 7296 7243 7333 7338
refl 7289
law 7340
subst 7293 7288 7243 7339 7341
+ 3986 7292
+ 7263 7310
= 7343 7344
spec 7318 7217 7319
spec 7345 7279 7346
subst 7287 7289 7244 7342 7347
+ 7239 7248
+ 7228 7349
+ 7260 7274
+ 3986 7351
= 7352 7310
= 7351 1
+ 7226 7238
+ 7224 7355
+ 7220 7356
+ 7217 7357
+ 7231 7358
+ 7271 7259
+ 7268 7360
+ 7265 7361
+ 7263 7362
+ 7251 7363
= 7364 1
+ 7231 7357
+ 7217 7366
+ 7251 7362
+ 7263 7368
= 7369 7292
= 7368 1
+ 7231 7356
+ 7220 7372
+ 7251 7361
+ 7265 7374
= 7375 7299
= 7374 1
+ 7231 7355
+ 7224 7378
+ 7251 7360
+ 7268 7380
= 7381 7306
+ 7251 7308
+ 7251 1
+ 7271 7384
= 7383 7385
* 112 7252
* 17 7387
+ 7388 8
+ 7388 1
+ 5 7390
= 7389 7391
all 7392
spec 34 7231 2044
spec 7393 7226 7394
spec 7386 7238 7395
refl 7379
law 7397
subst 7382 7378 7277 7396 7398
+ 7251 7306
+ 7268 7384
= 7400 7401
spec 7393 7224 7394
spec 7402 7355 7403
subst 7377 7379 7278 7399 7404
refl 7373
law 7406
subst 7376 7372 7278 7405 7407
+ 7251 7299
+ 7265 7384
= 7409 7410
spec 7393 7220 7394
spec 7411 7356 7412
subst 7371 7373 7279 7408 7413
refl 7367
law 7415
subst 7370 7366 7279 7414 7416
+ 7251 7292
+ 7263 7384
= 7418 7419
spec 7393 7217 7394
spec 7420 7357 7421
subst 7365 7367 7280 7417 7422
+ 7238 7248
+ 7231 7424
+ 7259 7274
+ 7251 7426
= 7427 7384
= 7426 1
+ 7226 7237
+ 7224 7430
+ 7220 7431
+ 7217 7432
+ 7234 7433
+ 7271 7258
+ 7268 7435
+ 7265 7436
+ 7263 7437
+ 7255 7438
= 7439 1
+ 7234 7432
+ 7217 7441
+ 7255 7437
+ 7263 7443
= 7444 7292
= 7443 1
+ 7234 7431
+ 7220 7447
+ 7255 7436
+ 7265 7449
= 7450 7299
= 7449 1
+ 7234 7430
+ 7224 7453
+ 7255 7435
+ 7268 7455
= 7456 7306
+ 7255 7308
+ 7255 1
+ 7271 7459
= 7458 7460
* 590 761
* 583 7462
* 112 7463
* 17 7464
+ 7465 8
+ 7465 1
+ 5 7467
= 7466 7468
all 7469
spec 34 7234 2044
spec 7470 7226 7471
spec 7461 7237 7472
refl 7454
law 7474
subst 7457 7453 7355 7473 7475
+ 7255 7306
+ 7268 7459
= 7477 7478
spec 7470 7224 7471
spec 7479 7430 7480
subst 7452 7454 7356 7476 7481
refl 7448
law 7483
subst 7451 7447 7356 7482 7484
+ 7255 7299
+ 7265 7459
= 7486 7487
spec 7470 7220 7471
spec 7488 7431 7489
subst 7446 7448 7357 7485 7490
refl 7442
law 7492
subst 7445 7441 7357 7491 7493
+ 7255 7292
+ 7263 7459
= 7495 7496
spec 7470 7217 7471
spec 7497 7432 7498
subst 7440 7442 7358 7494 7499
+ 7237 7248
+ 7234 7501
+ 7258 7274
+ 7255 7503
= 7504 7459
= 7503 1
+ 7237 7247
+ 7217 7507
+ 7258 7273
+ 7263 7509
= 7510 7292
= 7509 1
+ 7237 7246
+ 7220 7513
+ 7258 7272
+ 7265 7515
= 7516 7299
= 7515 1
+ 7237 7226
+ 7224 7519
+ 7258 7271
+ 7268 7521
= 7522 7306
+ 7258 1
+ 1 7258
= 7524 7525
spec 15 7237 2044
spec 7526 7226 7527
refl 7520
law 7529
subst 7523 7519 7430 7528 7530
+ 7258 7306
+ 7268 7524
= 7532 7533
* 583 761
* 112 7535
* 17 7536
+ 7537 8
+ 7537 1
+ 5 7539
= 7538 7540
all 7541
spec 34 7237 2044
spec 7542 7224 7543
spec 7534 7226 7544
subst 7518 7520 7431 7531 7545
refl 7514
law 7547
subst 7517 7513 7431 7546 7548
+ 7258 7299
+ 7265 7524
= 7550 7551
spec 7542 7220 7543
spec 7552 7246 7553
subst 7512 7514 7432 7549 7554
refl 7508
law 7556
subst 7511 7507 7432 7555 7557
+ 7258 7292
+ 7263 7524
= 7559 7560
spec 7542 7217 7543
spec 7561 7247 7562
subst 7506 7508 7433 7558 7563
refl 7502
law 7565
subst 7505 7501 7433 7564 7566
+ 7259 1
+ 7255 7524
= 7568 7569
+ 7465 5
+ 7571 1
= 7572 7466
all 7573
spec 23 7234 2044
spec 7574 7237 7575
spec 7570 7248 7576
subst 7429 7502 7434 7567 7577
subst 7429 7434 7358 7500 7578
refl 7425
law 7580
subst 7428 7424 7358 7579 7581
+ 7260 1
+ 7251 7568
= 7583 7584
+ 7388 5
+ 7586 1
= 7587 7389
all 7588
spec 23 7231 2044
spec 7589 7238 7590
spec 7585 7248 7591
subst 7354 7425 7359 7582 7592
subst 7354 7359 7280 7423 7593
refl 7350
law 7595
subst 7353 7349 7280 7594 7596
+ 7261 1
+ 3986 7583
= 7598 7599
+ 7313 5
+ 7601 1
= 7602 7314
all 7603
spec 23 7228 2044
spec 7604 7239 7605
spec 7600 7248 7606
subst 7276 7350 7281 7597 7607
subst 7276 7281 7244 7348 7608
+ 7240 6546
+ 7261 6553
= 7611 7598
= 6553 1
+ 7217 7226
* 6355 7614
+ 7263 7271
* 6238 7616
= 7617 1
+ 7220 7224
+ 7614 7619
+ 7265 7268
+ 7616 7621
= 7622 1
+ 7226 7619
+ 7217 7624
+ 7271 7621
+ 7263 7626
= 7627 7292
= 7626 1
+ 7226 7224
+ 7220 7630
+ 7271 7268
+ 7265 7632
= 7633 7299
+ 1 7271
= 7308 7635
spec 15 7226 2044
spec 7636 7224 7637
refl 7631
law 7639
subst 7634 7630 7246 7638 7640
+ 7271 7299
+ 7265 7308
= 7642 7643
* 435 761
* 112 7645
* 17 7646
+ 7647 8
+ 7647 1
+ 5 7649
= 7648 7650
all 7651
spec 34 7226 2044
spec 7652 7220 7653
spec 7644 7224 7654
subst 7629 7631 7247 7641 7655
refl 7625
law 7657
subst 7628 7624 7247 7656 7658
+ 7616 1
+ 7263 7308
= 7660 7661
* 17 7218
+ 7663 5
+ 7664 1
+ 7663 8
= 7665 7666
all 7667
spec 23 7217 2044
spec 7668 7226 7669
spec 7662 7619 7670
subst 7623 7625 7248 7659 7671
* 51 7614
* 435 7614
+ 7673 7674
* 51 7616
* 583 7616
+ 7676 7677
= 7678 1
+ 7614 7674
+ 7616 7677
= 7681 7660
= 7677 1
* 435 7217
* 435 7226
+ 7684 7685
* 583 7263
* 583 7271
+ 7687 7688
= 7689 1
+ 7220 7685
+ 7265 7688
= 7692 7299
= 7688 1
* 435 7225
* 1 7695
* 583 7270
* 5 7697
= 7698 59
= 7697 1
* 435 6606
* 5 7701
* 583 7269
* 17 7703
= 7704 70
= 7703 1
* 7218 583
* 7235 1
* 127 3973
= 7708 7709
* 4020 1
* 435 59
= 7711 7712
all 7713
spec 86 112 2044
spec 7714 435 7715
spec 7710 583 7716
* 435 112
* 7718 583
* 583 127
* 7720 590
= 7721 5053
spec 4001 112 4002
refl 7719
law 7724
subst 7722 7718 7218 7723 7725
= 1 7721
* 7720 1
* 127 1
* 583 7729
= 7728 7730
spec 4038 112 4039
spec 7731 583 7732
subst 7727 7719 7701 7733 7725
subst 7706 7719 7707 7726 7734
subst 7706 7707 7222 7717 7735
refl 7702
law 7737
subst 7705 7701 7222 7736 7738
* 4007 6606
spec 4012 6606 4018
* 4020 6606
* 4022 7269
* 1 7269
= 7743 7744
refl 7742
law 7746
subst 7745 4020 4007 4026 7747
= 1 7743
spec 4033 6606 4040
subst 7749 7742 7695 7750 7747
subst 7700 7742 7740 7748 7751
subst 7700 7740 7702 7741 7752
subst 7700 7702 7223 7739 7753
refl 7696
law 7755
subst 7699 7695 7223 7754 7756
* 1 435
* 7758 7225
* 5073 1
* 5 3973
= 7760 7761
spec 86 1 2044
spec 85 435 7763
spec 7762 7225 7764
* 435 1
* 7766 7225
* 5081 7270
* 1 7270
= 7768 7769
spec 4001 1 4002
refl 7767
law 7772
subst 7770 7766 7758 7771 7773
= 1 7768
* 5081 1
* 583 59
= 7776 7777
spec 4038 1 4039
spec 7778 7225 7779
subst 7775 7767 7685 7780 7773
subst 7694 7767 7759 7774 7781
subst 7694 7759 7696 7765 7782
subst 7694 7696 7224 7757 7783
refl 7691
law 7785
subst 7693 7685 7224 7784 7786
+ 1 7688
= 7689 7788
= 7687 1
* 435 7216
* 1 7791
* 583 7262
* 5 7793
= 7794 59
= 7793 1
* 5 7718
* 17 7720
= 7798 70
refl 7797
law 7800
subst 7799 7718 7218 7723 7801
* 4007 112
spec 4012 112 4018
* 4020 112
* 4022 127
* 1 127
= 7806 7807
refl 7805
law 7809
subst 7808 4020 4007 4026 7810
= 1 7806
spec 4033 112 4040
subst 7812 7805 7791 7813 7810
subst 7796 7805 7803 7811 7814
subst 7796 7803 7797 7804 7815
subst 7796 7797 7219 7802 7816
refl 7792
law 7818
subst 7795 7791 7219 7817 7819
* 7758 7216
spec 7762 7216 7764
* 7766 7216
* 5081 7262
* 1 7262
= 7824 7825
refl 7823
law 7827
subst 7826 7766 7758 7771 7828
= 1 7824
spec 7778 7216 7779
subst 7830 7823 7684 7831 7828
subst 7790 7823 7821 7829 7832
subst 7790 7821 7792 7822 7833
subst 7790 7792 7220 7820 7834
refl 7686
law 7836
subst 7789 7684 7220 7835 7837
subst 7690 7691 7619 7787 7838
* 583 7292
+ 7687 3973
= 7840 7841
* 590 8
+ 4034 3972
= 7843 7844
all 7845
spec 74 435 2044
spec 7846 7217 7847
spec 7842 7226 7848
subst 7683 7686 7619 7839 7849
refl 7680
law 7851
subst 7682 7674 7619 7850 7852
+ 1 7677
= 7678 7854
= 7676 1
* 51 7217
* 51 7226
+ 7857 7858
* 51 7263
* 51 7271
+ 7860 7861
= 7862 1
+ 7217 7858
+ 7263 7861
= 7865 7292
spec 56 7226 2044
refl 7864
law 7868
subst 7866 7858 7226 7867 7869
+ 1 7861
= 7862 7871
spec 56 7217 2044
refl 7859
law 7874
subst 7872 7857 7217 7873 7875
subst 7863 7864 7614 7870 7876
* 51 7292
+ 7860 55
= 7878 7879
* 51 8
+ 233 55
= 7881 7882
all 7883
spec 74 51 2044
spec 7884 7217 7885
spec 7880 7226 7886
subst 7856 7859 7614 7877 7887
refl 7675
law 7889
subst 7855 7673 7614 7888 7890
subst 7679 7680 7620 7853 7891
spec 6750 7614 6751
subst 7618 7675 7620 7892 7893
subst 7618 7620 7248 7672 7894
* 6355 6545
* 6238 6552
= 7897 6748
= 6552 1
* 1 5073
+ 64 7900
* 7901 112
* 5 5075
+ 3990 7903
* 7904 127
= 7905 1
* 64 112
* 7900 112
+ 7907 7908
* 3990 127
* 7903 127
+ 7910 7911
= 7912 1
+ 7217 7908
+ 7263 7911
= 7915 7292
= 7911 1
* 5073 112
* 1 7918
* 5075 127
* 5 7920
= 7921 59
= 7920 1
* 5 3997
* 590 127
* 17 7925
= 7926 70
spec 5067 112 5068
refl 7924
law 7929
subst 7927 3997 6606 7928 7930
spec 5078 112 5079
subst 7923 7924 7225 7931 7932
refl 7919
law 7934
subst 7922 7918 7225 7933 7935
* 7903 1
* 5 5076
= 7937 7938
spec 85 5073 7763
spec 7939 112 7940
subst 7917 7919 7226 7936 7941
refl 7914
law 7943
subst 7916 7908 7226 7942 7944
+ 1 7911
= 7912 7946
* 3990 1
* 5 70
= 7948 7949
spec 85 5 7763
spec 7950 112 7951
refl 7909
law 7953
subst 7947 7907 7217 7952 7954
subst 7913 7914 7614 7945 7955
* 7904 1
+ 7948 7937
= 7957 7958
+ 3992 5
* 7960 1
+ 4056 59
= 7961 7962
all 7963
spec 80 64 2044
spec 7964 7900 7965
spec 7959 112 7966
subst 7906 7909 7614 7956 7967
= 6552 7807
= 6551 1
+ 5 5073
* 7971 1
+ 17 5075
* 7973 5
= 7974 1
+ 59 7760
* 5075 5
+ 69 7977
= 7978 1
+ 64 7760
+ 3990 7977
+ 3990 1
= 7981 7982
= 7977 1
* 5 4000
* 5 590
* 17 7986
= 7987 1
* 64 583
spec 7950 583 7951
* 69 590
= 7991 5053
* 1 17
= 70 7993
spec 66 5 2044
spec 7994 1 7995
refl 2151
law 7997
subst 7992 59 64 7996 7998
= 1 7991
spec 4016 1 4017
spec 84 583 8001
subst 8000 2151 7985 8002 7998
subst 7988 2151 7989 7999 8003
subst 7988 7989 7900 7990 8004
* 17 4034
= 8006 70
spec 5067 1 5068
refl 7761
law 8009
subst 8007 3973 4000 8008 8010
spec 5078 1 5079
subst 7984 7761 7985 8011 8012
subst 7984 7985 7900 8005 8013
refl 7980
law 8015
subst 7983 7760 7900 8014 8016
+ 1 7977
= 7978 8018
refl 7976
law 8020
subst 8019 59 64 7996 8021
subst 7979 7980 7901 8017 8022
* 7973 1
+ 70 5076
= 8024 8025
* 135 1
+ 324 59
= 8027 8028
all 8029
spec 80 5 2044
spec 8030 5073 8031
spec 8026 1 8032
subst 7975 7976 7901 8023 8033
= 6551 64
= 5390 1
* 6238 5
* 6309 17
= 8038 1
+ 233 5081
+ 6582 5083
= 8041 1
+ 5 5081
+ 17 5083
= 8044 25
refl 8043
law 8046
subst 8045 5081 5073 5086 8047
+ 1 5083
= 8041 8049
spec 56 5 2044
refl 8040
law 8052
subst 8050 233 5 8051 8053
subst 8042 8043 7971 8048 8054
spec 6784 5 6785
subst 8039 8040 7971 8055 8056
= 5390 7993
refl 972
law 8059
subst 8058 844 6238 6346 8060
subst 8036 8037 7971 8057 8061
refl 6544
law 8063
subst 8035 972 7971 8062 8064
subst 7970 7972 7901 8034 8065
subst 7969 6544 7901 8066 7211
subst 7899 7902 7614 7968 8067
refl 7896
law 8069
subst 7898 6545 7614 8068 8070
* 1 6552
= 6553 8072
refl 6546
law 8074
subst 8073 634 6355 6404 8075
subst 7613 7896 7615 8071 8076
subst 7613 7615 7248 7895 8077
refl 7610
law 8079
subst 7612 6546 7248 8078 8080
+ 1 6553
= 6554 8082
= 6550 1
+ 7228 7231
* 6238 8085
+ 3986 7251
* 6309 8087
= 8088 1
+ 8085 7238
+ 8087 1
+ 3986 7384
= 8091 8092
spec 7604 7231 7605
spec 8093 7238 8094
* 51 8085
* 583 8085
+ 8096 8097
* 51 8087
* 590 8087
+ 8099 8100
= 8101 1
+ 8085 8097
+ 8087 8100
= 8104 8091
= 8100 1
+ 7237 7234
spec 7526 7234 7527
* 583 7228
* 583 7231
+ 8109 8110
* 590 3986
* 590 7251
+ 8112 8113
= 8114 1
+ 7237 8110
+ 7258 8113
= 8117 7524
= 8113 1
* 583 7230
* 1 8120
* 590 7250
* 5 8122
= 8123 59
= 8122 1
* 583 7229
* 5 8126
* 590 7221
* 17 8128
= 8129 70
= 8128 1
* 583 435
* 127 8132
* 590 583
* 435 8134
= 8135 7766
spec 5067 435 5068
refl 8133
law 8138
subst 8136 8132 7221 8137 8139
* 7235 435
* 7256 1
* 435 3972
= 8142 8143
all 7778
spec 86 127 2044
spec 8145 583 8146
spec 8144 435 8147
* 7720 435
* 590 435
* 8150 583
= 8151 4000
spec 5067 127 5068
refl 8149
law 8154
subst 8152 7720 7235 8153 8155
= 1 8151
* 8150 1
* 590 7766
= 8158 8159
spec 5098 127 5099
spec 8160 435 8161
subst 8157 8149 8126 8162 8155
subst 8131 8149 8141 8156 8163
subst 8131 8141 8133 8148 8164
subst 8131 8133 7232 8140 8165
refl 8127
law 8167
subst 8130 8126 7232 8166 8168
* 5073 7229
spec 5078 7229 5079
* 5081 7229
* 5083 7221
* 1 7221
= 8173 8174
refl 8172
law 8176
subst 8175 5081 5073 5086 8177
= 1 8173
spec 5093 7229 5100
subst 8179 8172 8120 8180 8177
subst 8125 8172 8170 8178 8181
subst 8125 8170 8127 8171 8182
subst 8125 8127 7233 8169 8183
refl 8121
law 8185
subst 8124 8120 7233 8184 8186
* 4000 7230
* 7986 1
* 5 3972
= 8189 8190
spec 85 583 7763
spec 8191 7230 8192
* 3973 7230
* 4034 7250
* 1 7250
= 8195 8196
refl 8194
law 8198
subst 8197 3973 4000 8008 8199
= 1 8195
spec 5098 1 5099
spec 4037 7230 8202
subst 8201 8194 8110 8203 8199
subst 8119 8194 8188 8200 8204
subst 8119 8188 8121 8193 8205
subst 8119 8121 7234 8187 8206
refl 8116
law 8208
subst 8118 8110 7234 8207 8209
+ 1 8113
= 8114 8211
= 8112 1
* 583 7227
* 1 8214
* 590 3985
* 5 8216
= 8217 59
= 8216 1
* 5 7720
* 17 8150
= 8221 70
refl 8220
law 8223
subst 8222 7720 7235 8153 8224
* 5073 127
spec 5078 127 5079
* 5081 127
* 5083 435
= 8229 7758
refl 8228
law 8231
subst 8230 5081 5073 5086 8232
= 1 8229
spec 5093 127 5100
subst 8234 8228 8214 8235 8232
subst 8219 8228 8226 8233 8236
subst 8219 8226 8220 8227 8237
subst 8219 8220 7236 8225 8238
refl 8215
law 8240
subst 8218 8214 7236 8239 8241
* 4000 7227
spec 8191 7227 8192
* 3973 7227
* 4034 3985
* 1 3985
= 8246 8247
refl 8245
law 8249
subst 8248 3973 4000 8008 8250
= 1 8246
spec 4037 7227 8202
subst 8252 8245 8109 8253 8250
subst 8213 8245 8243 8251 8254
subst 8213 8243 8215 8244 8255
subst 8213 8215 7237 8242 8256
refl 8111
law 8258
subst 8212 8109 7237 8257 8259
subst 8115 8116 8107 8210 8260
* 590 7310
+ 8112 3972
= 8262 8263
* 761 8
* 761 1
+ 5094 8266
= 8265 8267
all 8268
spec 74 583 2044
spec 8269 7228 8270
spec 8264 7231 8271
subst 8106 8111 8107 8261 8272
subst 8106 8107 7238 8108 8273
refl 8103
law 8275
subst 8105 8097 7238 8274 8276
+ 1 8100
= 8101 8278
= 8099 1
* 51 7228
* 51 7231
+ 8281 8282
* 51 3986
* 51 7251
+ 8284 8285
= 8286 1
+ 7228 8282
+ 3986 8285
= 8289 7310
spec 56 7231 2044
refl 8288
law 8292
subst 8290 8282 7231 8291 8293
+ 1 8285
= 8286 8295
spec 56 7228 2044
refl 8283
law 8298
subst 8296 8281 7228 8297 8299
subst 8287 8288 8085 8294 8300
* 51 7310
+ 8284 55
= 8302 8303
spec 7884 7228 7885
spec 8304 7231 8305
subst 8280 8283 8085 8301 8306
refl 8098
law 8308
subst 8279 8096 8085 8307 8309
subst 8102 8103 8090 8277 8310
spec 6784 8085 6785
subst 8089 8098 8090 8311 8312
subst 8089 8090 7240 8095 8313
* 6238 6542
* 6309 6549
= 8316 6782
= 6549 1
* 1 4007
+ 64 8319
* 8320 127
+ 3990 5049
* 8322 435
= 8323 1
* 64 127
* 8319 127
+ 8325 8326
* 5049 435
+ 4055 8328
= 8329 1
+ 7228 8326
+ 3986 8328
= 8332 7310
= 8328 1
* 4007 127
* 1 8335
* 4009 435
* 5 8337
= 8338 59
= 8337 1
* 435 127
* 5 8341
* 17 8132
= 8343 70
spec 4001 127 4002
refl 8342
law 8346
subst 8344 8341 7229 8345 8347
spec 4012 127 4018
subst 8340 8342 7230 8348 8349
refl 8336
law 8351
subst 8339 8335 7230 8350 8352
* 5049 1
* 5 4010
= 8354 8355
spec 85 4007 7763
spec 8356 127 8357
subst 8334 8336 7231 8353 8358
refl 8331
law 8360
subst 8333 8326 7231 8359 8361
+ 1 8328
= 8329 8363
spec 7950 127 7951
refl 8327
law 8366
subst 8364 8325 7228 8365 8367
subst 8330 8331 8085 8362 8368
* 8322 1
+ 7948 8354
= 8370 8371
spec 7964 8319 7965
spec 8372 127 8373
subst 8324 8327 8085 8369 8374
= 6549 7758
= 6548 1
+ 1 7758
* 5 8378
* 17 7971
= 8380 1
* 5 7758
+ 59 8382
* 17 5073
+ 69 8384
= 8385 1
+ 64 8382
+ 3990 8384
= 8388 7982
= 8384 1
* 64 435
spec 7950 435 7951
= 3977 4000
refl 1539
law 8394
subst 8393 59 64 7996 8395
= 1 3977
spec 84 435 8001
subst 8397 1539 8382 8398 8395
subst 8390 1539 8391 8396 8399
subst 8390 8391 8319 8392 8400
refl 8387
law 8402
subst 8389 8382 8319 8401 8403
+ 1 8384
= 8385 8405
refl 8383
law 8407
subst 8406 59 64 7996 8408
subst 8386 8387 8320 8404 8409
* 112 8
+ 148 324
= 8411 8412
all 8413
spec 74 5 2044
spec 8414 1 8415
spec 72 7758 8416
subst 8381 8383 8320 8410 8417
= 6548 70
= 972 1
* 6355 1
= 8037 1
+ 55 7766
= 8040 1
+ 1 7766
= 8043 8
refl 8425
law 8427
subst 8426 7766 7758 7771 8428
+ 1 5081
= 8040 8430
spec 56 1 2044
refl 8423
law 8433
subst 8431 55 1 8432 8434
subst 8424 8425 8378 8429 8435
spec 6750 1 6751
subst 8422 8423 8378 8436 8437
= 972 64
refl 5387
law 8440
subst 8439 634 6355 6404 8441
subst 8420 8421 8378 8438 8442
refl 6541
law 8444
subst 8419 5387 8378 8443 8445
subst 8377 8379 8320 8418 8446
subst 8376 6541 8320 8447 6958
subst 8318 8321 8085 8375 8448
refl 8315
law 8450
subst 8317 6542 8085 8449 8451
* 1 6549
= 6550 8453
refl 6543
law 8455
subst 8454 844 6238 6346 8456
subst 8084 8315 8086 8452 8457
subst 8084 8086 7240 8314 8458
refl 6547
law 8460
subst 8083 6543 7240 8459 8461
subst 6555 7610 7249 8081 8462
subst 6555 7249 7244 7609 8463
subst 7245 6547 7244 8464 8461
* 5 7221
* 1 8466
+ 8467 7900
+ 8319 8468
+ 64 8469
+ 112 127
* 8470 8471
* 17 7252
* 5 8473
+ 8474 7903
+ 5049 8475
+ 3990 8476
+ 127 435
* 8477 8478
= 8479 1
+ 7217 7228
+ 8481 7279
+ 7263 3986
+ 8483 7284
= 8484 1
+ 8483 1
= 8486 7344
spec 7668 7228 7669
spec 8487 7279 8488
subst 8485 7289 7244 7342 8489
* 64 8471
* 8469 8471
+ 8491 8492
* 3990 8478
* 8476 8478
+ 8494 8495
= 8496 1
+ 8481 8492
+ 8483 8495
= 8499 8486
= 8495 1
+ 7220 7231
+ 8502 7356
+ 7265 7251
+ 8504 7361
= 8505 1
+ 8504 1
= 8507 7410
* 112 7256
* 17 8509
+ 8510 5
+ 8511 1
+ 8510 8
= 8512 8513
all 8514
spec 23 7220 2044
spec 8515 7231 8516
spec 8508 7356 8517
subst 8506 7373 7279 7408 8518
* 8319 8471
* 8468 8471
+ 8520 8521
* 5049 8478
* 8475 8478
+ 8523 8524
= 8525 1
+ 8502 8521
+ 8504 8524
= 8528 8507
= 8524 1
+ 7224 7234
+ 8531 7430
+ 7268 7255
+ 8533 7435
= 8534 1
+ 8533 1
= 8536 7478
* 435 7462
* 112 8538
* 17 8539
+ 8540 5
+ 8541 1
+ 8540 8
= 8542 8543
all 8544
spec 23 7224 2044
spec 8545 7234 8546
spec 8537 7430 8547
subst 8535 7454 7356 7476 8548
* 8467 8471
* 7900 8471
+ 8550 8551
* 8474 8478
* 7903 8478
+ 8553 8554
= 8555 1
+ 8531 8551
+ 8533 8554
= 8558 8536
= 8554 1
* 7900 127
+ 7908 8561
* 7903 435
+ 7911 8563
= 8564 1
+ 7226 8561
+ 7271 8563
= 8567 7308
= 8563 1
* 1 8226
* 5075 435
* 5 8571
= 8572 59
= 8571 1
subst 8574 8220 7236 8225 8227
refl 8570
law 8576
subst 8573 8226 7236 8575 8577
spec 7939 127 7940
subst 8569 8570 7237 8578 8579
refl 8566
law 8581
subst 8568 8561 7237 8580 8582
+ 1 8563
= 8564 8584
refl 8562
law 8586
subst 8585 7908 7226 7942 8587
subst 8565 8566 7430 8583 8588
* 7903 128
+ 7911 7937
= 8590 8591
* 112 761
* 17 8593
* 8594 8
* 8594 5
* 8594 1
+ 8596 8597
= 8595 8598
all 8599
spec 74 7900 2044
spec 8600 112 8601
spec 8592 127 8602
subst 8560 8562 7430 8589 8603
refl 8557
law 8605
subst 8559 8551 7430 8604 8606
+ 1 8554
= 8555 8608
= 8553 1
* 8467 112
* 8467 127
+ 8611 8612
* 8474 127
* 8474 435
+ 8614 8615
= 8616 1
+ 7224 8612
+ 7268 8615
= 8619 7306
= 8615 1
* 8466 127
* 1 8622
* 8473 435
* 5 8624
= 8625 59
= 8624 1
* 7221 127
* 5 8628
* 7252 435
* 17 8630
= 8631 70
= 8630 1
* 435 7235
* 583 7256
= 8635 1
* 7229 583
* 7221 1
* 435 3973
= 8638 8639
spec 8145 435 8146
spec 8640 583 8641
* 8341 583
* 8132 590
= 8644 5053
refl 8643
law 8646
subst 8645 8341 7229 8345 8647
= 1 8644
* 8132 1
* 583 7766
= 8650 8651
spec 4038 127 4039
spec 8652 583 8653
subst 8649 8643 8634 8654 8647
subst 8636 8643 8637 8648 8655
subst 8636 8637 7232 8642 8656
* 435 7720
* 583 8150
= 8659 3973
refl 8658
law 8661
subst 8660 7720 7235 8153 8662
* 7252 1
* 583 3972
= 8664 8665
spec 4038 583 4039
spec 8666 127 8667
subst 8633 8658 8634 8663 8668
subst 8633 8634 7232 8657 8669
refl 8629
law 8671
subst 8632 8628 7232 8670 8672
* 8473 1
* 17 8664
= 8674 8675
spec 4016 7221 4017
spec 8676 127 8677
subst 8627 8629 7233 8673 8678
refl 8623
law 8680
subst 8626 8622 7233 8679 8681
* 8474 1
* 5 8674
= 8683 8684
spec 85 8466 7763
spec 8685 127 8686
subst 8621 8623 7234 8682 8687
refl 8618
law 8689
subst 8620 8612 7234 8688 8690
+ 1 8615
= 8616 8692
= 8614 1
* 8466 112
* 1 8695
* 8473 127
* 5 8697
= 8698 59
= 8697 1
* 7221 112
* 5 8701
* 7252 127
* 17 8703
= 8704 70
= 8703 1
* 435 3997
* 583 7925
= 8708 3973
refl 8707
law 8710
subst 8709 3997 6606 7928 8711
spec 8666 112 8667
subst 8706 8707 7701 8712 8713
subst 8706 7701 7222 7736 8714
refl 8702
law 8716
subst 8705 8701 7222 8715 8717
spec 8676 112 8677
subst 8700 8702 7223 8718 8719
refl 8696
law 8721
subst 8699 8695 7223 8720 8722
spec 8685 112 8686
subst 8694 8696 7224 8723 8724
refl 8613
law 8726
subst 8693 8611 7224 8725 8727
subst 8617 8618 8531 8691 8728
* 8474 128
+ 8614 8683
= 8730 8731
* 112 7462
* 17 8733
* 8734 8
* 8734 5
* 8734 1
+ 8736 8737
= 8735 8738
all 8739
spec 74 8467 2044
spec 8740 112 8741
spec 8732 127 8742
subst 8610 8613 8531 8729 8743
refl 8552
law 8745
subst 8609 8550 8531 8744 8746
subst 8556 8557 8532 8607 8747
* 8475 1
+ 8683 7937
= 8749 8750
+ 8734 5
* 8752 1
+ 8737 59
= 8753 8754
all 8755
spec 80 8467 2044
spec 8756 7900 8757
spec 8751 8471 8758
subst 8530 8552 8532 8748 8759
subst 8530 8532 7356 8549 8760
refl 8527
law 8762
subst 8529 8521 7356 8761 8763
+ 1 8524
= 8525 8765
= 8523 1
* 8319 112
+ 8768 8326
* 5049 127
+ 8770 8328
= 8771 1
+ 7220 8326
+ 7265 8328
= 8774 7299
refl 8773
law 8776
subst 8775 8326 7231 8359 8777
= 8771 8363
= 8770 1
* 1 7803
* 4009 127
* 5 8782
= 8783 59
= 8782 1
subst 8785 7797 7219 7802 7804
refl 8781
law 8787
subst 8784 7803 7219 8786 8788
spec 8356 112 8357
subst 8780 8781 7220 8789 8790
refl 8769
law 8792
subst 8779 8768 7220 8791 8793
subst 8772 8773 8502 8778 8794
* 5049 128
+ 8770 8354
= 8796 8797
* 17 6675
* 8799 8
* 8799 5
* 8799 1
+ 8801 8802
= 8800 8803
all 8804
spec 74 8319 2044
spec 8805 112 8806
spec 8798 127 8807
subst 8767 8769 8502 8795 8808
refl 8522
law 8810
subst 8766 8520 8502 8809 8811
subst 8526 8527 8503 8764 8812
* 8476 1
+ 8354 8749
= 8814 8815
+ 8799 5
* 8817 1
+ 8802 59
= 8818 8819
all 8820
spec 80 8319 2044
spec 8821 8468 8822
spec 8816 8471 8823
subst 8501 8522 8503 8813 8824
subst 8501 8503 7279 8519 8825
refl 8498
law 8827
subst 8500 8492 7279 8826 8828
+ 1 8495
= 8496 8830
= 8494 1
+ 7907 8325
+ 7910 4055
= 8834 1
+ 7217 8325
+ 7263 4055
= 8837 7292
refl 8836
law 8839
subst 8838 8325 7228 8365 8840
+ 1 4055
= 8834 8842
refl 8833
law 8844
subst 8843 7907 7217 7952 8845
subst 8835 8836 8481 8841 8846
* 3990 128
+ 7910 7948
= 8848 8849
* 3992 8
* 3992 5
+ 8852 4056
= 8851 8853
all 8854
spec 74 64 2044
spec 8855 112 8856
spec 8850 127 8857
subst 8832 8833 8481 8847 8858
refl 8493
law 8860
subst 8831 8491 8481 8859 8861
subst 8497 8498 8482 8829 8862
* 8477 1
+ 7948 8814
= 8864 8865
spec 7964 8469 7965
spec 8866 8471 8867
subst 8480 8493 8482 8863 8868
subst 8480 8482 7244 8490 8869
* 8470 1231
* 8477 1686
= 8872 8864
+ 1 435
= 2190 8874
spec 15 127 2044
spec 8875 112 8876
refl 8871
law 8878
subst 8873 1231 8471 8877 8879
* 1 1686
= 6539 8881
= 6538 1
* 7971 8378
* 7973 7971
= 8885 1
+ 8320 8468
+ 8322 1
+ 5049 1
+ 3990 8889
= 8888 8890
+ 7960 1
+ 3992 8
= 8892 8893
all 8894
spec 23 64 2044
spec 8895 8319 8896
spec 8891 8468 8897
* 5073 8378
+ 8379 8899
* 5075 7971
+ 8380 8901
= 8902 1
+ 8320 8899
+ 8322 8901
= 8905 8888
= 8901 1
+ 7900 8467
+ 7903 1
+ 1 7903
= 8909 8910
spec 15 7900 2044
spec 8911 8467 8912
* 5073 7758
+ 7760 8914
* 5075 5073
+ 7977 8916
= 8917 1
+ 7900 8914
+ 7903 8916
= 8920 8909
= 8916 1
* 5 8174
* 5 7252
* 17 8924
= 8925 1
* 64 7221
spec 7950 7221 7951
* 59 7221
* 69 7252
* 1 7252
= 8930 8931
refl 8929
law 8933
subst 8932 59 64 7996 8934
= 1 8930
spec 84 7221 8001
subst 8936 8929 8923 8937 8934
subst 8926 8929 8927 8935 8938
subst 8926 8927 8467 8928 8939
* 583 7758
* 5 8941
* 590 5073
* 17 8943
= 8944 70
= 8943 1
* 1 8132
* 5 8134
= 8948 59
refl 8947
law 8950
subst 8949 8132 7221 8137 8951
* 4000 435
spec 8191 435 8192
* 3973 435
* 4034 583
= 8956 4000
refl 8955
law 8958
subst 8957 3973 4000 8008 8959
= 1 8956
spec 4037 435 8202
subst 8961 8955 8941 8962 8959
subst 8946 8955 8953 8960 8963
subst 8946 8953 8947 8954 8964
subst 8946 8947 8174 8952 8965
refl 8942
law 8967
subst 8945 8941 8174 8966 8968
spec 5078 7758 5079
subst 8922 8942 8923 8969 8970
subst 8922 8923 8467 8940 8971
refl 8919
law 8973
subst 8921 8914 8467 8972 8974
+ 1 8916
= 8917 8976
refl 8915
law 8978
subst 8977 7760 7900 8014 8979
subst 8918 8919 8908 8975 8980
* 5075 8
+ 7977 5076
= 8982 8983
* 8593 8
* 8593 5
* 8593 1
+ 8986 8987
= 8985 8988
all 8989
spec 74 5073 2044
spec 8990 1 8991
spec 8984 7758 8992
subst 8907 8915 8908 8981 8993
subst 8907 8908 8468 8913 8994
refl 8904
law 8996
subst 8906 8899 8468 8995 8997
+ 1 8901
= 8902 8999
refl 8900
law 9001
subst 9000 8379 8320 8418 9002
subst 8903 8904 8887 8998 9003
spec 8026 8378 8032
subst 8886 8900 8887 9004 9005
subst 8886 8887 8470 8898 9006
* 7971 5387
* 7973 972
= 9009 8024
refl 9008
law 9011
subst 9010 5387 8378 8443 9012
* 1 972
= 6538 9014
refl 5388
law 9016
subst 9015 972 7971 8062 9017
subst 8883 9008 8884 9013 9018
subst 8883 8884 8470 9007 9019
refl 5389
law 9021
subst 8882 5388 8470 9020 9022
subst 6540 8871 8472 8880 9023
subst 6540 8472 7244 8870 9024
subst 6540 7244 6547 8465 9025
subst 6540 6547 5390 7215 9026
mp 5391 6537 9027
mp 5386 2044 9028
intro 9029
gen 9030
mp 3863 3864 9031
intro 9032
dne 9033
mp 5353 2044 9034
intro 9035
gen 9036
mp 3863 3864 9037
intro 9038
dne 9039
mp 5319 2044 9040
intro 9041
gen 9042
mp 3863 3864 9043
intro 9044
dne 9045
intro 9046
intro 9047
intro 9048
gen 9049
gen 9050
gen 9051
gen 9052
gen 9053
mp 1724 5294 9054
intro 9055
mp 1116 2044 2044
intro 9057
intro 9058
mp 1118 2044 9059
intro 9060
dne 9061
spec 1011 112 2044
mp 891 9063 2044
intro 9064
mp 1013 9062 9065
= 3982 112
= 3983 127
* 127 112
* 9069 590
= 9070 435
* 8341 761
= 9072 583
* 8132 794
= 9074 1
= 1 590
= 2814 1027
imp 9077 89
all 9078
imp 9079 89
+ 1032 794
= 17 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 9080 9086
imp 9087 89
imp 9088 89
imp 1023 9089
imp 9090 89
imp 9091 89
imp 247 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
= 4160 2603
imp 9101 89
all 9102
imp 9103 89
+ 2608 929
= 17 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9104 9110
imp 9111 89
imp 9112 89
imp 2601 9113
imp 9114 89
imp 9115 89
imp 247 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
= 736 2603
imp 9125 89
all 9126
imp 9127 89
+ 2608 112
= 17 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 9128 9134
imp 9135 89
imp 9136 89
imp 2601 9137
imp 9138 89
imp 9139 89
imp 247 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
= 590 1
imp 9148 9149
imp 9124 9150
= 736 2834
imp 9152 89
all 9153
imp 9154 89
+ 2839 112
= 17 9156
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9155 9161
imp 9162 89
imp 9163 89
imp 2832 9164
imp 9165 89
imp 9166 89
imp 247 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 104
imp 4232 9176
all 9177
spec 1441 929 2044
spec 9178 583 9179
spec 9151 17 9180
mp 9100 9181 2044
mp 1052 9182 2044
refl 583
law 9184
subst 9076 583 17 9183 9185
* 7758 794
= 9187 112
= 1 583
= 2581 1064
imp 9190 89
all 9191
imp 9192 89
+ 1069 761
= 17 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
imp 9201 89
imp 1060 9202
imp 9203 89
imp 9204 89
imp 247 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
= 736 1027
imp 9214 89
all 9215
imp 9216 89
+ 1032 112
= 17 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9217 9223
imp 9224 89
imp 9225 89
imp 1023 9226
imp 9227 89
imp 9228 89
imp 247 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
= 583 1
imp 9237 9238
imp 9100 9239
imp 9148 104
imp 4129 9241
all 9242
spec 1441 794 2044
spec 9243 435 9244
spec 9240 5 9245
mp 9213 9246 2044
mp 1089 9247 2044
refl 435
law 9249
subst 9189 435 5 9248 9250
* 70 794
= 9252 112
= 1 435
= 1002 1513
imp 9255 89
all 9256
imp 9257 89
+ 1518 590
= 17 9259
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 9258 9264
imp 9265 89
imp 9266 89
imp 1510 9267
imp 9268 89
imp 9269 89
imp 247 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
= 2581 1478
imp 9279 89
all 9280
imp 9281 89
+ 1483 761
= 17 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 9282 9288
imp 9289 89
imp 9290 89
imp 1475 9291
imp 9292 89
imp 9293 89
imp 247 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
= 435 1
imp 6441 9303
imp 9302 9304
= 736 1064
imp 9306 89
all 9307
imp 9308 89
+ 1069 112
= 17 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9309 9315
imp 9316 89
imp 9317 89
imp 1060 9318
imp 9319 89
imp 9320 89
imp 247 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 104
imp 1089 9330
all 9331
spec 1441 590 2044
spec 9332 127 9333
spec 9305 1 9334
mp 9278 9335 2044
imp 582 286
all 9337
all 9338
* 369 5
s 9340
= 633 9341
imp 9342 89
all 9343
imp 9344 89
* 1 9341
+ 9346 127
= 17 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 9345 9352
imp 9353 89
imp 9354 89
imp 9339 9355
imp 9356 89
imp 9357 89
imp 247 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
+ 794 590
= 1014 9367
+ 1 127
+ 1 761
= 9369 9370
= 127 761
imp 9371 9372
= 8874 13
= 435 5
imp 9374 9375
all 9376
spec 46 112 2044
spec 9377 590 9378
spec 9373 794 9379
+ 929 127
= 9381 1
+ 929 761
= 1 9383
refl 9367
law 9385
subst 9384 9367 929 2044 9386
subst 9382 929 9367 9387 2044
mp 9368 9380 9388
subst 9366 112 590 9389 2044
mp 3913 9336 9390
refl 127
law 9392
subst 9254 127 1 9391 9393
subst 9253 1 127 9394 2044
subst 9188 5 435 9251 9395
subst 9075 17 583 9186 9396
intro 9397
mp 1091 2044 2044
intro 9399
intro 9400
mp 1093 2044 9401
intro 9402
dne 9403
mp 1091 9398 9404
intro 9405
mp 998 2044 2044
intro 9407
intro 9408
mp 1093 2044 9409
intro 9410
dne 9411
mp 998 9406 9412
intro 9413
mp 1094 2044 2044
intro 9415
intro 9416
mp 1096 2044 9417
intro 9418
dne 9419
mp 1094 9414 9420
intro 9421
mp 1089 2044 2044
intro 9423
intro 9424
mp 1096 2044 9425
intro 9426
dne 9427
mp 1089 9422 9428
intro 9429
mp 1097 2044 2044
intro 9431
intro 9432
mp 1099 2044 9433
intro 9434
dne 9435
mp 1097 9430 9436
intro 9437
mp 1052 2044 2044
intro 9439
intro 9440
mp 1099 2044 9441
intro 9442
dne 9443
mp 1052 9438 9444
intro 9445
mp 1100 2044 2044
intro 9447
intro 9448
mp 1102 2044 9449
intro 9450
dne 9451
mp 1100 9446 9452
intro 9453
mp 1015 2044 2044
intro 9455
intro 9456
mp 1102 2044 9457
intro 9458
dne 9459
mp 1015 9454 9460
intro 9461
mp 1103 9462 2044
mp 9073 2044 9463
intro 9464
gen 9465
mp 1105 2044 9466
intro 9467
dne 9468
mp 9071 2044 9469
intro 9470
gen 9471
mp 1108 2044 9472
intro 9473
dne 9474
mp 9068 2044 9475
intro 9476
gen 9477
mp 1111 2044 9478
intro 9479
dne 9480
mp 9067 2044 9481
intro 9482
gen 9483
mp 1114 9066 9484
intro 9485
dne 9486
intro 9487
intro 9488
intro 9489
intro 9490
intro 9491
gen 9492
gen 9493
gen 9494
gen 9495
gen 9496
gen 9497
gen 9498
mp 1454 9056 9499
intro 9500
= 633 5203
imp 9502 89
all 9503
imp 9504 89
+ 5208 127
= 17 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9505 9511
imp 9512 89
imp 9513 89
imp 5201 9514
imp 9515 89
imp 9516 89
imp 247 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 5228 104
imp 9525 9526
all 9527
all 9528
imp 1441 9529
all 9530
imp 1341 104
imp 1197 9532
all 9533
all 9534
ind 1441
spec 1343 5 2044
mp 1197 9537 2044
subst 3139 51 1 5189 9538
intro 9539
intro 9540
gen 9541
gen 9542
mp 9535 9536 9543
= 17 374
imp 9545 89
imp 998 9546
imp 9547 89
imp 9548 89
all 9549
= 169 937
imp 9551 89
all 9552
imp 9553 89
imp 9554 286
all 9555
all 9556
* 2334 5
s 9558
= 736 9559
imp 9560 89
all 9561
imp 9562 89
* 1 9559
+ 9564 112
= 17 9565
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 9563 9570
imp 9571 89
imp 9572 89
imp 9557 9573
imp 9574 89
imp 9575 89
imp 247 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
= 5 642
imp 9585 89
imp 3942 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9584 9591
spec 1412 17 2044
spec 9592 5 9593
mp 9525 9594 2044
= 17 642
imp 9596 89
imp 3942 9597
imp 9598 89
imp 9599 89
all 9600
= 633 9559
imp 9602 89
all 9603
imp 9604 89
+ 9564 127
= 17 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9605 9611
imp 9612 89
imp 9613 89
imp 9557 9614
imp 9615 89
imp 9616 89
imp 247 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
= 169 901
imp 9626 89
all 9627
imp 9628 89
imp 9629 286
all 9630
all 9631
* 2503 5
s 9633
= 736 9634
imp 9635 89
all 9636
imp 9637 89
* 1 9634
+ 9639 112
= 17 9640
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 9638 9645
imp 9646 89
imp 9647 89
imp 9632 9648
imp 9649 89
imp 9650 89
imp 247 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
= 5 5387
imp 9660 89
imp 3861 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9659 9666
spec 1412 112 2044
spec 9667 5 9668
mp 9625 9669 2044
= 6557 1
mp 9596 2044 2044
intro 9672
intro 9673
mp 9598 2044 9674
intro 9675
dne 9676
subst 2084 17 642 9677 2086
= 6557 5387
imp 3861 3139
imp 1256 9680
imp 4448 104
imp 1820 9682
all 9683
spec 9684 5 2044
spec 9681 1 9685
= 112 639
imp 9687 89
imp 1280 9688
mp 1280 2044 2044
intro 9690
intro 9691
mp 9689 2044 9692
intro 9693
dne 9694
mp 1280 9686 9695
mp 3942 2044 2044
intro 9697
intro 9698
mp 9598 2044 9699
intro 9700
dne 9701
mp 3942 9696 9702
refl 639
law 9704
subst 9679 5 1 9703 9705
subst 9671 642 17 9678 9706
mp 9687 2044 2044
intro 9708
intro 9709
mp 9689 2044 9710
intro 9711
dne 9712
subst 3981 639 17 9707 9713
mp 2056 2044 9714
intro 9715
gen 9716
mp 9601 9670 9717
intro 9718
dne 9719
mp 37 2044 9720
intro 9721
gen 9722
mp 9550 9595 9723
intro 9724
dne 9725
intro 9726
intro 9727
gen 9728
gen 9729
intro 9730
gen 9731
mp 9531 9544 9732
mp 1442 9501 9733
intro 9734
imp 9550 89
= 112 642
imp 9737 89
imp 3942 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
s 6557
= 7 9744
imp 9745 89
all 9746
imp 9747 89
* 1 9744
+ 9749 5
= 112 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9748 9755
imp 9756 89
imp 9757 89
all 9758
= 435 259
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
imp 257 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
all 9769
spec 406 5 2044
spec 9770 1 9771
spec 404 112 9772
= 127 5387
imp 9774 89
imp 3861 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
spec 9778 1 2044
= 127 240
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 238 9786
imp 9787 89
= 583 259
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 257 9793
imp 9794 89
= 583 278
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 276 9800
imp 9801 89
imp 9795 9802
imp 968 9803
all 9804
all 9805
= 169 973
imp 9807 89
all 9808
imp 9809 89
+ 978 17
= 127 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9810 9816
imp 9817 89
imp 9818 89
imp 9806 9819
imp 9820 89
imp 9821 89
imp 9788 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
spec 3940 17 2044
s 6582
= 232 9829
imp 9830 89
all 9831
imp 9832 89
* 1 9829
+ 9834 51
= 112 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9833 9840
imp 9841 89
* 270 127
s 9843
= 269 9844
imp 9845 89
all 9846
imp 9847 89
* 1 9844
+ 9849 267
= 435 9850
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 9848 9855
imp 9856 89
imp 818 9857
imp 1372 9858
all 9859
all 9860
imp 9861 9758
imp 9862 89
imp 9863 89
imp 9842 9864
imp 9865 89
spec 9825 5 2044
mp 9842 2044 2044
= 736 937
imp 9869 89
all 9870
imp 9871 89
= 7 455
imp 9873 89
all 9874
imp 9875 89
* 1 455
+ 9877 5
= 583 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9876 9883
imp 9884 89
+ 9341 1
s 369
* 9887 435
s 9888
= 9886 9889
imp 9890 89
all 9891
imp 9892 89
* 1 9889
+ 9894 9340
= 583 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9893 9900
imp 9901 89
imp 9885 9902
imp 9872 9903
* 270 583
s 9905
= 269 9906
imp 9907 89
all 9908
imp 9909 89
* 1 9906
+ 9911 267
= 590 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9910 9917
imp 9918 89
imp 599 9919
imp 9629 9920
all 9921
spec 9922 5 2044
spec 9904 1 9923
= 2587 1001
imp 9925 89
all 9926
imp 9927 89
= 736 761
imp 9929 89
all 9930
imp 9931 89
= 4099 5
imp 9933 89
all 9934
imp 9935 89
= 736 5
imp 9937 89
all 9938
imp 9939 89
imp 9936 9940
imp 9932 9941
= 633 17
imp 9943 89
all 9944
imp 9945 89
imp 108 2065
imp 9946 9947
all 9948
spec 125 6 2044
spec 9949 583 9950
spec 9942 844 9951
mp 1372 9952 2044
spec 102 583 2044
mp 9928 9953 9954
mp 5198 9924 9955
mp 818 9956 2044
intro 9957
intro 9958
gen 9959
gen 9960
mp 9861 2044 9961
mp 9757 9962 2044
intro 9963
mp 9863 9868 9964
intro 9965
mp 9866 9867 9966
intro 9967
mp 9827 9828 9968
intro 9969
mp 3942 2044 9970
+ 1377 1
* 1643 17
s 9973
= 9972 9974
imp 9975 89
all 9976
imp 9977 89
* 1 9974
+ 9979 1376
= 112 9980
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 9978 9985
imp 9986 89
= 633 9974
imp 9988 89
all 9989
imp 9990 89
+ 9979 127
= 112 9992
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
imp 9991 9997
imp 9998 89
* 2334 112
s 10000
= 900 10001
imp 10002 89
all 10003
imp 10004 89
* 1 10001
+ 10006 435
= 127 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 10005 10012
imp 10013 89
= 7 10001
imp 10015 89
all 10016
imp 10017 89
+ 10006 5
= 127 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10018 10024
imp 10025 89
imp 10026 3981
imp 10014 10027
* 2503 127
s 10029
= 169 10030
imp 10031 89
all 10032
imp 10033 89
* 1 10030
+ 10035 17
= 435 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10034 10041
imp 10042 89
= 7 10030
imp 10044 89
all 10045
imp 10046 89
+ 10035 5
= 435 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10047 10053
imp 10054 89
imp 10055 104
imp 10043 10056
all 10057
= 169 455
imp 10059 89
all 10060
imp 10061 89
+ 9877 17
= 583 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
imp 10062 10068
imp 10069 89
imp 9885 104
imp 10070 10071
all 10072
all 10073
= 590 533
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 531 10079
imp 10080 89
= 590 688
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 687 10086
imp 10087 89
imp 10088 104
imp 10081 10089
all 10090
all 10091
all 10092
spec 701 17 2044
spec 10093 5 10094
spec 10074 632 10095
spec 10058 112 10096
spec 10028 642 10097
mp 9999 10098 2044
= 900 634
imp 10100 89
all 10101
imp 10102 89
= 2183 844
imp 10104 89
all 10105
imp 10106 89
s 6560
= 7 10108
imp 10109 89
all 10110
imp 10111 89
* 1 10108
+ 10113 5
= 127 10114
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 10112 10119
imp 10120 89
+ 973 1
= 10122 10001
imp 10123 89
all 10124
imp 10125 89
+ 10006 972
= 127 10127
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
imp 10126 10132
imp 10133 89
imp 10121 10134
imp 10107 10135
imp 5198 9858
all 10137
spec 10138 127 2044
spec 10136 1 10139
spec 92 632 2044
mp 10103 10140 10141
mp 9757 10142 2044
mp 9987 10099 10143
mp 9737 9971 10144
intro 10145
mp 9740 9781 10146
intro 10147
mp 9780 2044 10148
intro 10149
gen 10150
mp 9759 9773 10151
intro 10152
dne 10153
intro 10154
mp 1356 2044 2044
intro 10156
intro 10157
mp 1358 2044 10158
intro 10159
dne 10160
mp 1356 10155 10161
intro 10162
mp 851 2044 2044
intro 10164
intro 10165
mp 1358 2044 10166
intro 10167
dne 10168
mp 851 10163 10169
intro 10170
mp 1359 2044 2044
intro 10172
intro 10173
mp 1361 2044 10174
intro 10175
dne 10176
mp 1359 10171 10177
intro 10178
mp 247 2044 2044
intro 10180
intro 10181
mp 1361 2044 10182
intro 10183
dne 10184
mp 247 10179 10185
intro 10186
mp 1362 10187 2044
mp 9743 2044 10188
intro 10189
gen 10190
mp 1364 2044 10191
intro 10192
dne 10193
mp 9736 2044 10194
intro 10195
gen 10196
mp 1367 2044 10197
intro 10198
dne 10199
intro 10200
gen 10201
gen 10202
mp 1413 9735 10203
intro 10204
= 5 51
= 17 51
= 633 9829
imp 10208 89
all 10209
imp 10210 89
+ 9834 127
= 112 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
imp 10211 10217
imp 10218 89
= 7 9829
imp 10220 89
all 10221
imp 10222 89
+ 9834 5
= 112 10224
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10223 10229
imp 10230 89
imp 10231 2060
imp 10219 10232
s 6585
= 169 10234
imp 10235 89
all 10236
imp 10237 89
* 1 10234
+ 10239 17
= 127 10240
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10238 10245
imp 10246 89
= 7 10234
imp 10248 89
all 10249
imp 10250 89
+ 10239 5
= 127 10252
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 10251 10257
imp 10258 89
imp 10259 104
imp 10247 10260
all 10261
= 583 533
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 531 10267
imp 10268 89
= 583 688
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 687 10274
imp 10275 89
imp 10276 104
imp 10269 10277
all 10278
all 10279
all 10280
spec 701 5 2044
spec 10281 1 10282
spec 699 0 10283
spec 10262 17 10284
spec 10233 51 10285
mp 1329 10286 2044
mp 247 10287 2044
intro 10288
mp 1329 2044 2044
intro 10290
intro 10291
mp 1331 2044 10292
intro 10293
dne 10294
mp 1329 10289 10295
intro 10296
mp 289 2044 2044
intro 10298
intro 10299
mp 1331 2044 10300
intro 10301
dne 10302
mp 289 10297 10303
intro 10304
mp 1332 2044 2044
intro 10306
intro 10307
mp 1334 2044 10308
intro 10309
dne 10310
mp 1332 10305 10311
intro 10312
mp 1334 2044 10182
intro 10314
dne 10315
mp 247 10313 10316
intro 10317
mp 1335 10318 2044
mp 10207 2044 10319
intro 10320
gen 10321
mp 1337 2044 10322
intro 10323
dne 10324
mp 10206 2044 10325
intro 10326
gen 10327
mp 1340 2044 10328
intro 10329
dne 10330
intro 10331
gen 10332
mp 1344 10205 10333
intro 10334
imp 204 89
spec 630 1 2044
spec 629 5 10337
mp 10336 10338 2044
mp 186 2044 10339
intro 10340
dne 10341
intro 10342
gen 10343
gen 10344
mp 1317 10335 10345
intro 10346
refl 0
law 10348
intro 10349
mp 1230 2044 10350
spec 181 5 2044
imp 108 9940
imp 1731 10353
spec 9949 1 9950
spec 10354 5 10355
mp 186 10356 2044
mp 204 10357 2044
mp 3521 10352 10358
intro 10359
dne 10360
intro 10361
mp 1307 10351 10362
intro 10363
intro 10364
gen 10365
gen 10366
mp 1313 10347 10367
intro 10368
imp 251 1136
= 2 17
imp 10371 89
all 10372
imp 10373 89
= 1138 435
imp 1256 1206
imp 10376 89
imp 10377 89
imp 10375 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10374 10392
imp 10393 89
imp 10370 10394
imp 10395 89
* 55 51
= 10397 1
+ 0 5
= 10399 5
+ 0 17
= 10401 17
= 10397 5
= 736 0
imp 10404 89
all 10405
imp 10406 89
imp 10407 1136
= 2 112
imp 10409 89
all 10410
imp 10411 89
= 1138 583
imp 928 1206
imp 10414 89
imp 10415 89
imp 10413 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10412 10430
imp 10431 89
imp 10408 10432
imp 10433 89
imp 10403 10434
imp 1402 10435
imp 301 10436
imp 1437 10437
imp 10402 10438
= 1138 112
= 633 0
imp 10441 89
all 10442
imp 10443 89
imp 10444 1136
= 2 127
imp 10446 89
all 10447
imp 10448 89
= 1138 590
imp 1796 1206
imp 10451 89
imp 10452 89
imp 10450 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10449 10467
imp 10468 89
imp 10445 10469
imp 10470 89
imp 1199 10471
imp 998 10472
imp 1197 10473
imp 3589 10474
imp 10440 10475
all 10476
+ 0 127
= 10478 127
= 900 0
imp 10480 89
all 10481
imp 10482 89
imp 10483 1136
= 2 435
imp 10485 89
all 10486
imp 10487 89
= 1138 761
imp 1503 1206
imp 10490 89
imp 10491 89
imp 10489 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10488 10506
imp 10507 89
imp 10484 10508
imp 10509 89
imp 1199 10510
imp 3942 10511
imp 1197 10512
imp 1173 10513
imp 10479 10514
all 10515
all 10516
= 2183 0
imp 10518 89
all 10519
imp 10520 89
imp 10521 1136
= 2 583
imp 10523 89
all 10524
imp 10525 89
= 1138 794
imp 2220 1206
imp 10528 89
imp 10529 89
imp 10527 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10526 10544
imp 10545 89
imp 10522 10546
imp 10547 89
imp 1199 10548
imp 998 10549
imp 1197 10550
imp 1256 10551
imp 10375 10552
all 10553
all 10554
all 10555
= 1002 0
imp 10557 89
all 10558
imp 10559 89
imp 10560 1007
= 2 590
imp 10562 89
all 10563
imp 10564 89
= 1138 929
imp 1197 1095
imp 10567 89
imp 10568 89
imp 1052 10569
imp 10570 89
imp 10571 89
imp 10566 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10565 10586
imp 10587 89
imp 10561 10588
imp 10589 89
imp 1000 10590
imp 998 10591
imp 1197 10592
imp 928 10593
imp 10413 10594
all 10595
all 10596
all 10597
all 10598
spec 3805 0 3806
spec 10599 51 10600
spec 10556 5 10601
spec 10517 1 10602
spec 10477 51 10603
spec 10439 1 10604
spec 3 5 2044
mp 10400 10605 10606
mp 843 10607 2044
mp 301 10608 2044
mp 843 10609 2044
* 233 51
= 10611 1
= 10611 52
refl 10397
law 10614
subst 10613 55 1 8432 10615
subst 10612 52 1 3822 10616
mp 10398 10610 10617
mp 10396 2044 10618
intro 10619
gen 10620
mp 887 3517 10621
intro 10622
dne 10623
gen 10624
mp 1228 10369 10625
intro 10626
spec 181 583 2044
= 2587 5
imp 10629 89
all 10630
imp 10631 89
= 2581 5
imp 10633 89
all 10634
imp 10635 89
imp 10632 10636
imp 2585 10637
= 2814 17
imp 10639 89
all 10640
imp 10641 89
= 2814 5
imp 10643 89
all 10644
imp 10645 89
imp 108 10646
imp 10642 10647
all 10648
spec 125 844 2044
spec 10649 435 10650
spec 10638 583 10651
mp 1006 10652 2044
mp 1013 10653 9065
mp 3724 10628 10654
intro 10655
dne 10656
intro 10657
mp 1008 2044 10658
+ 761 583
= 10660 794
imp 4448 2247
imp 10662 89
imp 10663 89
imp 2244 10664
imp 10665 89
imp 10666 89
imp 2220 10667
imp 10668 89
imp 10669 89
imp 10661 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
spec 1113 112 2044
+ 590 435
= 10683 761
= 1002 1478
imp 10685 89
all 10686
imp 10687 89
+ 1483 590
= 17 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10688 10694
imp 10695 89
imp 10696 89
imp 1475 10697
imp 10698 89
imp 10699 89
imp 247 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 6839 89
imp 3861 10709
imp 10710 89
imp 10711 89
imp 1538 10712
imp 10713 89
imp 10714 89
imp 10708 10715
imp 10716 89
imp 10717 89
imp 10684 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
spec 10679 17 2044
+ 583 127
= 10728 590
= 2183 1513
imp 10730 89
all 10731
imp 10732 89
+ 1518 583
= 17 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10733 10739
imp 10740 89
imp 10741 89
imp 1510 10742
imp 10743 89
imp 10744 89
imp 247 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 6831 89
imp 3942 10754
imp 10755 89
imp 10756 89
imp 928 10757
imp 10758 89
imp 10759 89
imp 10753 10760
imp 10761 89
imp 10762 89
imp 10729 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
spec 10724 5 2044
spec 10766 1 2044
mp 891 2044 2044
mp 928 2044 2044
mp 964 2044 2044
mp 1000 9407 2044
intro 10774
mp 1617 10773 10775
intro 10776
mp 1734 10772 10777
intro 10778
mp 1737 10771 10779
intro 10780
mp 1740 10770 10781
intro 10782
mp 10768 10769 10783
intro 10784
mp 10726 10727 10785
intro 10786
mp 10681 10682 10787
intro 10788
intro 10789
mp 1116 10659 10790
intro 10791
intro 10792
intro 10793
intro 10794
intro 10795
intro 10796
gen 10797
gen 10798
gen 10799
gen 10800
gen 10801
gen 10802
gen 10803
mp 1131 10627 10804
intro 10805
imp 1368 89
all 10807
imp 10808 89
imp 888 10809
all 10810
imp 1341 89
all 10812
imp 10813 89
ind 888
spec 10812 51 2044
mp 301 10816 2044
intro 10817
mp 10814 10815 10818
imp 5228 89
all 10820
imp 10821 89
spec 10820 58 2044
* 634 112
s 10824
+ 10825 1
= 10826 5203
imp 10827 89
all 10828
imp 10829 89
+ 5208 10824
= 17 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10830 10836
imp 10837 89
imp 10838 89
imp 5201 10839
imp 10840 89
imp 10841 89
imp 247 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 1402 10850
spec 884 5 2044
spec 10851 1 10852
mp 843 10853 2044
mp 882 10823 10854
intro 10855
mp 10822 2044 10856
intro 10857
gen 10858
mp 887 2044 10859
intro 10860
dne 10861
intro 10862
gen 10863
mp 10811 10819 10864
mp 889 10806 10865
intro 10866
* 634 127
s 10868
+ 10869 1
= 10870 5203
imp 10871 89
all 10872
imp 10873 89
+ 5208 10868
= 17 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10874 10880
imp 10881 89
imp 10882 89
imp 5201 10883
imp 10884 89
imp 10885 89
imp 247 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
* 844 435
s 10895
+ 10896 1
= 10897 9559
imp 10898 89
all 10899
imp 10900 89
+ 9564 10895
= 17 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10901 10907
imp 10908 89
imp 10909 89
imp 9557 10910
imp 10911 89
imp 10912 89
imp 247 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
= 7 452
imp 10922 89
all 10923
imp 10924 89
* 1 452
+ 10926 5
= 583 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10925 10932
imp 10933 89
imp 10934 266
imp 9554 10935
all 10936
all 10937
imp 10938 89
imp 10909 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
all 10945
imp 599 266
imp 9629 10947
all 10948
all 10949
imp 10950 89
imp 9647 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
* 369 17
= 794 763
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
imp 760 10965
imp 10966 89
imp 10967 266
imp 754 10968
all 10969
all 10970
imp 10971 89
imp 750 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
all 10980
all 10981
spec 786 5 2044
spec 10982 1 10983
spec 784 369 10984
spec 10959 10960 10985
* 1001 583
s 10987
+ 10988 1
= 10989 9634
imp 10990 89
all 10991
imp 10992 89
+ 9639 10987
= 17 10994
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
imp 10993 10999
imp 11000 89
imp 11001 89
imp 9632 11002
imp 11003 89
imp 11004 89
imp 247 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
* 937 590
s 11014
+ 11015 1
= 11016 5403
imp 11017 89
all 11018
imp 11019 89
+ 5408 11014
= 17 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 11020 11026
imp 11027 89
imp 11028 89
imp 5398 11029
imp 11030 89
imp 11031 89
imp 247 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
= 112 240
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
imp 238 11045
imp 11046 89
= 435 278
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 276 11052
imp 11053 89
imp 9766 11054
imp 9629 11055
all 11056
all 11057
= 112 10994
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 10993 11063
imp 11064 89
imp 11065 89
imp 11058 11066
imp 11067 89
imp 11068 89
imp 11047 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
spec 11038 5 2044
spec 11072 1 2044
= 232 10234
imp 11077 89
all 11078
imp 11079 89
+ 10239 51
= 127 11081
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 11080 11086
imp 11087 89
= 302 844
imp 11089 89
all 11090
imp 11091 89
= 302 1001
imp 11093 89
all 11094
imp 11095 89
* 51 127
s 11097
= 7 11098
imp 11099 89
all 11100
imp 11101 89
* 1 11098
+ 11103 5
= 435 11104
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 11102 11109
imp 11110 89
imp 11111 10231
imp 11096 11112
spec 10937 0 2044
spec 11113 51 11114
spec 306 435 2044
mp 11092 11115 11116
mp 11088 11117 2044
mp 247 2044 11118
= 5 590
imp 11120 89
* 270 435
s 11122
= 269 11123
imp 11124 89
all 11125
imp 11126 89
* 1 11123
+ 11128 267
= 583 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 11127 11134
imp 11135 89
+ 270 1
= 11137 937
imp 11138 89
all 11139
imp 11140 89
+ 9887 1
= 11142 901
imp 11143 89
all 11144
imp 11145 89
* 9887 583
s 11147
= 7 11148
imp 11149 89
all 11150
imp 11151 89
* 1 11148
+ 11153 5
= 590 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11152 11159
imp 11160 89
* 9887 127
s 11162
= 7 11163
imp 11164 89
all 11165
imp 11166 89
* 1 11163
+ 11168 5
= 435 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 11167 11174
imp 11175 89
imp 11161 11176
imp 11146 11177
imp 770 10934
imp 5395 11179
all 11180
spec 11181 6 2044
spec 11178 58 11182
= 11142 6
imp 11184 89
all 11185
imp 11186 89
imp 9940 11187
spec 175 6 2044
spec 11188 590 11189
mp 968 11190 2044
mp 11141 11183 11191
= 736 794
imp 11193 89
all 11194
imp 11195 89
* 369 583
s 11197
= 7 11198
imp 11199 89
all 11200
imp 11201 89
* 1 11198
+ 11203 5
= 590 11204
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
imp 11202 11209
imp 11210 89
= 9886 11148
imp 11212 89
all 11213
imp 11214 89
+ 11153 9340
= 590 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 11215 11221
imp 11222 89
imp 11211 11223
imp 11196 11224
* 270 590
s 11226
= 269 11227
imp 11228 89
all 11229
imp 11230 89
* 1 11227
+ 11232 267
= 761 11233
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 11231 11238
imp 11239 89
imp 770 11240
imp 933 11241
all 11242
spec 11243 5 2044
spec 11225 1 11244
mp 968 11245 2044
all 11181
imp 1917 804
all 11248
all 11249
= 736 901
imp 11251 89
all 11252
imp 11253 89
imp 695 11211
imp 11254 11255
imp 11250 11256
* 168 794
s 11258
= 7 11259
imp 11260 89
all 11261
imp 11262 89
* 1 11259
+ 11264 5
= 929 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 11263 11270
imp 11271 89
imp 11272 770
imp 1583 11273
all 11274
all 11275
imp 10934 770
imp 5395 11277
imp 11276 11278
all 11279
* 168 929
s 11281
= 7 11282
imp 11283 89
all 11284
imp 11285 89
* 1 11282
+ 11287 5
= 892 11288
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 11286 11293
imp 11294 89
imp 11295 803
imp 582 11296
all 11297
all 11298
imp 599 803
imp 811 11300
imp 11299 11301
all 11302
all 11303
* 168 892
s 11305
= 7 11306
imp 11307 89
all 11308
imp 11309 89
* 1 11306
+ 11311 5
= 1061 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 11310 11317
imp 11318 89
= 929 592
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 589 11324
imp 11325 89
imp 11319 11326
imp 582 11327
all 11328
all 11329
= 761 714
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 712 11335
imp 11336 89
imp 11337 11272
imp 811 11338
imp 11330 11339
all 11340
all 11341
all 11342
* 168 1061
s 11344
= 7 11345
imp 11346 89
all 11347
imp 11348 89
* 1 11345
+ 11350 5
= 1024 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11349 11356
imp 11357 89
imp 11358 599
imp 582 11359
all 11360
all 11361
imp 818 11295
imp 811 11363
imp 11362 11364
all 11365
all 11366
all 11367
all 11368
= 1053 796
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 793 11374
imp 11375 89
imp 11376 599
imp 582 11377
all 11378
all 11379
= 1061 592
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 589 11385
imp 11386 89
imp 818 11387
imp 811 11388
imp 11380 11389
all 11390
all 11391
all 11392
all 11393
all 11394
spec 827 435 2044
spec 11395 127 11396
spec 11369 112 11397
spec 11343 17 11398
spec 11304 1001 11399
spec 11280 5 11400
spec 11257 1 11401
mp 11247 11402 2044
mp 9554 11403 2044
mp 266 11404 2044
mp 10934 11246 11405
mp 11136 11192 11406
intro 11407
= 25 761
imp 11409 89
all 11410
imp 11411 89
imp 3139 89
imp 11413 9940
imp 121 11414
spec 210 5 2044
spec 11415 590 11416
= 736 6
imp 11418 89
all 11419
imp 11420 89
imp 11421 121
spec 338 5 2044
spec 11422 590 11423
mp 9554 11424 2044
mp 11412 11417 11425
mp 11121 11426 2044
mp 968 11408 11427
mp 285 2044 11428
intro 11429
* 6 17
s 11431
+ 11432 1
s 6
* 11434 127
s 11435
= 11433 11436
imp 11437 89
all 11438
imp 11439 89
* 1 11436
+ 11441 11431
= 435 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11440 11447
imp 11448 89
subst 3026 5 590 2044 3297
+ 903 1
* 1921 127
s 11452
= 11451 11453
imp 11454 89
all 11455
imp 11456 89
* 1 11453
+ 11458 902
= 435 11459
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 11457 11464
imp 11465 89
= 7 5400
imp 11467 89
all 11468
imp 11469 89
* 1 5400
+ 11471 5
= 127 11472
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11470 11477
imp 11478 89
= 1002 5400
imp 11480 89
all 11481
imp 11482 89
+ 11471 590
= 127 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11483 11489
imp 11490 89
= 2581 5430
imp 11492 89
all 11493
imp 11494 89
* 1 5430
+ 11496 761
= 435 11497
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 11495 11502
imp 11503 89
= 7 5430
imp 11505 89
all 11506
imp 11507 89
+ 11496 5
= 435 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11508 11514
imp 11515 89
imp 11516 9149
imp 11504 11517
= 169 5457
imp 11519 89
all 11520
imp 11521 89
* 1 5457
+ 11523 17
= 583 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11522 11529
imp 11530 89
= 7 5457
imp 11532 89
all 11533
imp 11534 89
+ 11523 5
= 583 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 11535 11541
imp 11542 89
imp 11543 104
imp 11531 11544
all 11545
= 169 11198
imp 11547 89
all 11548
imp 11549 89
+ 11203 17
= 590 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 11550 11556
imp 11557 89
imp 11211 104
imp 11558 11559
all 11560
all 11561
= 761 533
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
imp 531 11567
imp 11568 89
= 761 688
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 687 11574
imp 11575 89
imp 11576 104
imp 11569 11577
all 11578
all 11579
all 11580
spec 701 112 2044
spec 11581 17 11582
spec 11562 590 11583
spec 11546 583 11584
spec 11518 1 11585
* 937 435
s 11587
= 1002 11588
imp 11589 89
all 11590
imp 11591 89
* 1 11588
+ 11593 590
= 583 11594
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
imp 11592 11599
imp 11600 89
= 2581 937
imp 11602 89
all 11603
imp 11604 89
= 2814 901
imp 11606 89
all 11607
imp 11608 89
* 901 583
s 11610
= 7 11611
imp 11612 89
all 11613
imp 11614 89
* 1 11611
+ 11616 5
= 590 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 11615 11622
imp 11623 89
imp 11624 11516
imp 11609 11625
spec 11181 590 2044
spec 11626 583 11627
spec 92 1001 2044
mp 11605 11628 11629
mp 11601 11630 2044
mp 11491 11586 11631
= 169 496
imp 11633 89
all 11634
imp 11635 89
* 1 496
+ 11637 17
= 435 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 11636 11643
imp 11644 89
subst 11645 5 590 2044 2044
mp 11479 11632 11646
subst 11466 583 1 11647 2044
subst 11449 590 5 11450 11648
mp 285 2044 11649
intro 11650
mp 11121 11430 11651
intro 11652
dne 11653
intro 11654
intro 11655
gen 11656
gen 11657
mp 9557 2044 11658
mp 10909 11659 2044
intro 11660
mp 10912 11119 11661
intro 11662
mp 10915 11076 11663
intro 11664
mp 11074 11075 11665
intro 11666
intro 11667
mp 10938 2044 2044
intro 11669
intro 11670
mp 10940 2044 11671
intro 11672
dne 11673
mp 10938 11668 11674
intro 11675
mp 10909 2044 2044
intro 11677
intro 11678
mp 10940 2044 11679
intro 11680
dne 11681
mp 10909 11676 11682
intro 11683
mp 10941 11684 2044
mp 11040 2044 11685
intro 11686
gen 11687
mp 10943 2044 11688
intro 11689
dne 11690
mp 11013 2044 11691
intro 11692
gen 11693
mp 10946 10986 11694
intro 11695
dne 11696
intro 11697
mp 750 2044 2044
intro 11699
intro 11700
mp 833 2044 11701
intro 11702
dne 11703
mp 750 11698 11704
intro 11705
mp 831 2044 2044
intro 11707
intro 11708
mp 833 2044 11709
intro 11710
dne 11711
mp 831 11706 11712
intro 11713
mp 834 2044 2044
intro 11715
intro 11716
mp 836 2044 11717
intro 11718
dne 11719
mp 834 11714 11720
intro 11721
mp 836 2044 10182
intro 11723
dne 11724
mp 247 11722 11725
intro 11726
mp 837 11727 2044
mp 10921 2044 11728
intro 11729
gen 11730
mp 839 2044 11731
intro 11732
dne 11733
mp 10894 2044 11734
intro 11735
gen 11736
mp 842 2044 11737
intro 11738
dne 11739
intro 11740
gen 11741
gen 11742
mp 885 10867 11743
intro 11744
* 369 590
s 11746
= 7 11747
imp 11748 89
all 11749
imp 11750 89
* 1 11747
+ 11752 5
= 761 11753
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 11751 11758
imp 11759 89
imp 11760 89
all 11761
imp 803 89
all 11763
imp 11764 89
= 929 259
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 257 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
all 11775
spec 406 583 2044
spec 11776 435 11777
spec 11765 5 11778
= 169 11747
imp 11780 89
all 11781
imp 11782 89
+ 11752 17
= 761 11784
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
imp 11783 11789
imp 11790 89
* 632 761
s 11792
= 7 11793
imp 11794 89
all 11795
imp 11796 89
* 1 11793
+ 11798 5
= 794 11799
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 11797 11804
imp 11805 89
* 632 583
s 11807
= 169 11808
imp 11809 89
all 11810
imp 11811 89
* 1 11808
+ 11813 17
= 590 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11812 11819
imp 11820 89
= 7 11808
imp 11822 89
all 11823
imp 11824 89
+ 11813 5
= 590 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11825 11831
imp 11832 89
imp 11833 104
imp 11821 11834
* 634 590
s 11836
= 169 11837
imp 11838 89
all 11839
imp 11840 89
* 1 11837
+ 11842 17
= 761 11843
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
imp 11841 11848
imp 11849 89
= 7 11837
imp 11851 89
all 11852
imp 11853 89
+ 11842 5
= 761 11855
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11854 11860
imp 11861 89
imp 11862 104
imp 11850 11863
all 11864
* 369 761
s 11866
= 169 11867
imp 11868 89
all 11869
imp 11870 89
* 1 11867
+ 11872 17
= 794 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11871 11878
imp 11879 89
= 7 11867
imp 11881 89
all 11882
imp 11883 89
+ 11872 5
= 794 11885
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 11884 11890
imp 11891 89
imp 11892 104
imp 11880 11893
all 11894
all 11895
= 929 533
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 531 11901
imp 11902 89
= 929 688
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
imp 687 11908
imp 11909 89
imp 11910 104
imp 11903 11911
all 11912
all 11913
all 11914
spec 701 435 2044
spec 11915 127 11916
spec 11896 17 11917
spec 11865 1 11918
spec 11835 5 11919
imp 11806 11833
imp 1577 11921
imp 754 11273
all 11923
spec 11924 17 2044
spec 11922 1 11925
mp 1911 11926 2044
mp 11760 11927 2044
mp 9885 11920 11928
mp 10070 11929 2044
subst 11806 1 5 11930 2044
mp 11791 2044 11931
intro 11932
gen 11933
mp 11762 11779 11934
intro 11935
dne 11936
intro 11937
intro 11938
intro 11939
gen 11940
gen 11941
gen 11942
gen 11943
gen 11944
gen 11945
gen 11946
mp 828 11745 11947
intro 11948
imp 434 354
imp 315 11950
all 11951
+ 435 17
+ 11953 1
= 11954 5
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 11952 11959
imp 11960 89
imp 11961 89
imp 315 11962
imp 11963 89
imp 11964 89
all 11965
+ 1771 1
= 11967 5
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 357 11972
imp 11973 89
imp 11974 89
imp 315 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
spec 367 113 2044
spec 11980 5 11981
imp 803 266
imp 1372 11983
all 11984
all 11985
imp 11986 89
imp 1425 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 770 721
imp 754 11996
all 11997
all 11998
imp 11999 89
all 12000
= 2190 5
imp 12002 89
all 12003
imp 12004 89
imp 2078 354
imp 315 12006
all 12007
= 1009 5
imp 12009 89
all 12010
imp 12011 89
imp 803 721
imp 1372 12013
all 12014
all 12015
imp 12016 89
all 12017
imp 12018 89
imp 12012 12019
imp 12008 12020
imp 315 12021
imp 11272 721
imp 582 12023
all 12024
all 12025
imp 12026 89
all 12027
imp 12028 89
imp 10632 12029
imp 357 12030
imp 315 12031
all 12032
= 892 592
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 589 12038
imp 12039 89
imp 12040 721
imp 582 12041
all 12042
all 12043
imp 12044 89
all 12045
imp 12046 89
imp 9936 12047
imp 357 12048
imp 315 12049
all 12050
all 12051
spec 734 127 2044
spec 12052 112 12053
spec 12033 17 12054
spec 12022 1 12055
mp 315 12056 2044
mp 11952 12057 2044
= 2190 11953
imp 12059 89
all 12060
imp 12061 89
= 1009 1771
imp 12063 89
all 12064
imp 12065 89
imp 11971 12012
imp 12066 12067
= 2587 17
imp 12069 89
all 12070
imp 12071 89
imp 108 10632
imp 12072 12073
all 12074
spec 125 127 2044
spec 12075 6717 12076
spec 12068 1 12077
= 6717 6717
spec 12060 5 2044
refl 6717
law 12081
mp 12079 12080 12082
intro 12083
mp 12062 12078 12084
mp 11958 12085 2044
mp 12005 12058 12086
imp 11272 266
imp 968 12088
all 12089
all 12090
imp 12091 89
imp 3577 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
= 633 10825
imp 12101 89
all 12102
imp 12103 89
* 1 10825
+ 12105 127
= 5 12106
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
imp 12104 12111
imp 12112 89
= 127 10927
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 10925 12118
imp 12119 89
= 112 10927
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 10925 12125
imp 12126 89
imp 12120 12127
imp 1372 12128
all 12129
all 12130
imp 12131 89
imp 12113 12132
imp 12133 89
imp 12134 89
all 12135
imp 2078 487
imp 315 12137
all 12138
= 8 583
imp 12140 89
all 12141
imp 12142 89
imp 12143 568
imp 315 12144
all 12145
* 844 127
s 12147
= 169 12148
imp 12149 89
all 12150
imp 12151 89
* 1 12148
+ 12153 17
= 5 12154
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 12152 12159
imp 12160 89
= 435 592
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 589 12166
imp 12167 89
imp 12168 606
imp 968 12169
all 12170
all 12171
imp 12172 89
imp 12161 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 350 12178
imp 12146 12179
imp 564 12180
imp 350 439
imp 315 12182
all 12183
= 5 10063
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
imp 10062 12189
imp 12190 89
= 583 763
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 760 12196
imp 12197 89
= 112 763
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
imp 760 12203
imp 12204 89
imp 12198 12205
imp 582 12206
all 12207
all 12208
imp 12209 89
imp 12191 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 434 12215
imp 12184 12216
imp 430 12217
all 12218
spec 622 1 2044
spec 621 5 12220
spec 12219 112 12221
spec 12181 17 12222
mp 311 12223 2044
mp 12139 12224 2044
= 11967 17
imp 12226 89
all 12227
imp 12228 89
= 113 1771
imp 12230 89
all 12231
imp 12232 89
= 128 2383
imp 12234 89
all 12235
imp 12236 89
+ 2383 1
= 12238 5
imp 12239 89
all 12240
imp 12241 89
imp 12242 706
imp 12237 12243
= 2190 17
imp 12245 89
all 12246
imp 12247 89
imp 108 12005
imp 12248 12249
all 12250
spec 125 17 2044
spec 12251 11953 12252
spec 12244 5 12253
+ 17 435
= 12255 11953
spec 12231 435 2044
+ 1 112
= 113 12258
spec 15 17 2044
spec 12259 435 12260
mp 12256 12257 12261
intro 12262
mp 12233 12254 12263
mp 12229 12264 2044
mp 117 12225 12265
= 2183 1148
imp 12267 89
all 12268
imp 12269 89
+ 1153 583
= 17 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12270 12276
imp 12277 89
imp 11295 266
imp 1143 12279
all 12280
all 12281
imp 12282 89
imp 12278 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
spec 12289 1 2044
imp 803 12127
imp 1372 12293
all 12294
all 12295
imp 12296 89
imp 12113 12297
imp 12298 89
spec 12095 17 2044
mp 12113 2044 2044
= 435 11204
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 11202 12306
imp 12307 89
= 127 11204
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 11202 12313
imp 12314 89
imp 12308 12315
imp 9932 12316
= 435 763
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 760 12322
imp 12323 89
imp 12198 12324
imp 1143 12325
all 12326
spec 12327 5 2044
spec 12317 1 12328
mp 1372 12329 2044
* 369 794
s 12331
= 7 12332
imp 12333 89
all 12334
imp 12335 89
* 1 12332
+ 12337 5
= 929 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12336 12343
imp 12344 89
imp 12345 12308
imp 9932 12346
imp 11295 12198
imp 1143 12348
all 12349
spec 12350 5 2044
spec 12347 1 12351
mp 1372 12352 2044
mp 803 12353 2044
mp 12120 12330 12354
intro 12355
intro 12356
gen 12357
gen 12358
mp 12296 12301 12359
intro 12360
mp 12299 12300 12361
intro 12362
mp 12097 12292 12363
intro 12364
intro 12365
mp 12131 2044 2044
intro 12367
intro 12368
mp 12133 2044 12369
intro 12370
dne 12371
mp 12131 12366 12372
intro 12373
intro 12301
intro 12375
mp 12133 2044 12376
intro 12377
dne 12378
mp 12113 12374 12379
intro 12380
mp 12134 12381 2044
mp 12291 2044 12382
intro 12383
gen 12384
mp 12136 12266 12385
intro 12386
dne 12387
mp 12100 2044 12388
intro 12389
gen 12390
mp 12001 12087 12391
intro 12392
dne 12393
intro 12394
mp 11958 2044 2044
intro 12396
intro 12397
mp 11960 2044 12398
intro 12399
dne 12400
mp 11958 12395 12401
intro 12402
mp 11952 2044 2044
intro 12404
intro 12405
mp 11960 2044 12406
intro 12407
dne 12408
mp 11952 12403 12409
intro 12410
mp 11961 2044 2044
intro 12412
intro 12413
mp 11963 2044 12414
intro 12415
dne 12416
mp 11961 12411 12417
intro 12418
mp 315 2044 2044
intro 12420
intro 12421
mp 11963 2044 12422
intro 12423
dne 12424
mp 315 12419 12425
intro 12426
mp 11964 12427 2044
mp 11995 2044 12428
intro 12429
gen 12430
mp 11966 11982 12431
intro 12432
dne 12433
gen 12434
gen 12435
gen 12436
gen 12437
mp 787 11949 12438
intro 12439
= 169 127
imp 12441 89
all 12442
imp 12443 89
imp 770 12127
imp 12444 12445
all 12446
all 12447
imp 12448 89
all 12449
imp 12450 89
imp 350 12451
all 12452
spec 12452 5 2044
spec 92 5 2044
mp 3526 12454 12455
intro 12456
= 169 632
imp 12458 89
all 12459
imp 12460 89
imp 12461 12445
all 12462
all 12463
imp 12464 89
all 12465
imp 12466 89
imp 494 12467
imp 12452 12468
all 12469
imp 251 722
all 12471
all 12472
imp 12473 89
all 12474
imp 12475 89
imp 10374 12476
ind 12452
= 0 259
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
imp 257 12483
imp 12484 89
imp 10934 12485
imp 251 12486
all 12487
all 12488
spec 12474 0 2044
imp 97 9940
imp 10407 12491
spec 9949 0 9950
spec 12492 5 12493
mp 251 12494 2044
spec 97 5 2044
mp 10374 12495 12496
mp 3521 10352 12497
intro 12498
dne 12499
intro 12500
intro 12501
gen 12502
gen 12503
mp 12489 12490 12504
intro 12505
intro 12506
mp 12477 12478 12507
mp 350 2044 2044
= 169 634
imp 12510 89
all 12511
imp 12512 89
imp 803 606
imp 12513 12514
all 12515
all 12516
imp 12517 89
all 12518
imp 12519 89
imp 11211 89
all 12521
imp 770 89
all 12523
imp 12524 89
= 794 259
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 257 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
all 12535
spec 406 435 2044
spec 12536 127 12537
spec 12525 5 12538
imp 11272 12205
imp 848 12540
all 12541
all 12542
imp 12543 89
all 12544
imp 12545 89
* 632 435
s 12547
= 169 12548
imp 12549 89
all 12550
imp 12551 89
* 1 12548
+ 12553 17
= 5 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 12552 12559
imp 12560 89
imp 12324 12205
imp 754 12562
all 12563
all 12564
imp 12565 89
imp 12561 12566
imp 12567 89
imp 12568 89
all 12569
= 302 435
imp 12571 89
all 12572
imp 12573 89
= 59 583
imp 12575 89
all 12576
imp 12577 89
imp 2078 12578
imp 315 12579
all 12580
* 634 583
s 12582
= 169 12583
imp 12584 89
all 12585
imp 12586 89
* 1 12583
+ 12588 17
= 5 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 12587 12594
imp 12595 89
= 583 796
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 793 12601
imp 12602 89
= 112 796
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 793 12608
imp 12609 89
imp 12603 12610
imp 1372 12611
all 12612
all 12613
imp 12614 89
imp 12596 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 2078 12620
imp 12581 12621
imp 12574 12622
= 302 583
imp 12624 89
all 12625
imp 12626 89
= 59 590
imp 12628 89
all 12629
imp 12630 89
imp 350 12631
imp 315 12632
all 12633
= 5 11784
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 11783 12639
imp 12640 89
= 590 11265
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 11263 12646
imp 12647 89
= 112 11265
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
imp 11263 12653
imp 12654 89
imp 12648 12655
imp 582 12656
all 12657
all 12658
imp 12659 89
imp 12641 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 12143 12665
imp 12634 12666
imp 12627 12667
all 12668
= 761 592
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 589 12674
imp 12675 89
imp 12676 606
imp 582 12677
all 12678
all 12679
imp 12680 89
imp 578 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 350 12686
imp 571 12687
imp 564 12688
all 12689
all 12690
spec 622 5 2044
spec 12691 112 12692
spec 12669 17 12693
spec 12623 1 12694
mp 430 12695 2044
= 8 590
imp 12697 89
all 12698
imp 12699 89
imp 12700 12578
imp 315 12701
spec 12702 1 2044
mp 315 12703 2044
= 128 583
imp 12705 89
all 12706
imp 12707 89
= 25 435
imp 12709 89
all 12710
imp 12711 89
imp 12005 108
imp 12712 12713
spec 125 1 2044
spec 124 112 12715
spec 12714 435 12716
mp 434 12717 2044
mp 12708 12718 2044
mp 12143 12704 12719
intro 12720
intro 12721
gen 12722
mp 442 12696 12723
= 2587 127
imp 12725 89
all 12726
imp 12727 89
imp 9936 108
imp 11412 12729
spec 124 583 12715
spec 12730 112 12731
* 632 590
s 12733
= 7 12734
imp 12735 89
all 12736
imp 12737 89
* 1 12734
+ 12739 5
= 761 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 12738 12745
imp 12746 89
= 8 761
imp 12748 89
all 12749
imp 12750 89
imp 12747 12751
= 8 794
imp 12753 89
all 12754
imp 12755 89
imp 803 12756
all 12757
= 8 929
imp 12759 89
all 12760
imp 12761 89
imp 11772 12762
all 12763
all 12764
spec 627 583 2044
spec 12765 435 12766
spec 12758 17 12767
spec 12752 1 12768
mp 11211 12769 2044
mp 12700 12732 12770
mp 12728 12771 2044
mp 434 12724 12772
imp 11295 12610
imp 5198 12774
all 12775
all 12776
imp 12777 89
all 12778
imp 12779 89
spec 12778 1 2044
= 5 435
imp 12782 89
= 736 590
imp 12784 89
all 12785
imp 12786 89
= 583 11885
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 11884 12792
imp 12793 89
= 127 11885
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 11884 12799
imp 12800 89
imp 12794 12801
imp 12787 12802
= 435 11265
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 11263 12808
imp 12809 89
imp 12648 12810
imp 968 12811
all 12812
spec 12813 5 2044
spec 12803 1 12814
mp 754 12815 2044
* 369 929
s 12817
= 7 12818
imp 12819 89
all 12820
imp 12821 89
* 1 12818
+ 12823 5
= 892 12824
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 12822 12829
imp 12830 89
imp 12831 12794
imp 12787 12832
imp 11319 12648
imp 968 12834
all 12835
spec 12836 5 2044
spec 12833 1 12837
mp 754 12838 2044
mp 11272 12839 2044
mp 12324 12816 12840
intro 12841
spec 11415 435 11416
spec 11422 435 11423
mp 848 12844 2044
mp 3311 12843 12845
mp 12783 12846 2044
mp 754 12842 12847
mp 12205 2044 12848
intro 12849
* 6 761
s 12851
= 169 12852
imp 12853 89
all 12854
imp 12855 89
* 1 12852
+ 12857 17
= 127 12858
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
imp 12856 12863
imp 12864 89
subst 3026 5 435 2044 3297
* 844 794
s 12867
= 7 12868
imp 12869 89
all 12870
imp 12871 89
* 1 12868
+ 12873 5
= 929 12874
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
imp 12872 12879
imp 12880 89
* 1001 761
s 12882
= 7 12883
imp 12884 89
all 12885
imp 12886 89
* 1 12883
+ 12888 5
= 127 12889
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
imp 12887 12894
imp 12895 89
= 633 12868
imp 12897 89
all 12898
imp 12899 89
+ 12873 127
= 929 12901
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
imp 12900 12906
imp 12907 89
* 1001 929
s 12909
= 900 12910
imp 12911 89
all 12912
imp 12913 89
* 1 12910
+ 12915 435
= 892 12916
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 12914 12921
imp 12922 89
= 7 12910
imp 12924 89
all 12925
imp 12926 89
+ 12915 5
= 892 12928
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
imp 12927 12933
imp 12934 89
imp 12935 3981
imp 12923 12936
* 937 892
s 12938
= 169 12939
imp 12940 89
all 12941
imp 12942 89
* 1 12939
+ 12944 17
= 1061 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12943 12950
imp 12951 89
= 7 12939
imp 12953 89
all 12954
imp 12955 89
+ 12944 5
= 1061 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 12956 12962
imp 12963 89
imp 12964 104
imp 12952 12965
all 12966
* 369 1061
s 12968
= 169 12969
imp 12970 89
all 12971
imp 12972 89
* 1 12969
+ 12974 17
= 1024 12975
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
imp 12973 12980
imp 12981 89
= 7 12969
imp 12983 89
all 12984
imp 12985 89
+ 12974 5
= 1024 12987
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
imp 12986 12992
imp 12993 89
imp 12994 104
imp 12982 12995
all 12996
all 12997
= 1053 533
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 531 13003
imp 13004 89
= 1053 688
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 687 13010
imp 13011 89
imp 13012 104
imp 13005 13013
all 13014
all 13015
all 13016
spec 701 794 2044
spec 13017 761 13018
spec 12998 435 13019
spec 12967 112 13020
spec 12937 1 13021
mp 12908 13022 2044
mp 12881 13023 2044
subst 12896 112 1 13024 2044
intro 13025
* 6 929
s 13027
= 169 13028
imp 13029 89
all 13030
imp 13031 89
* 1 13028
+ 13033 17
= 892 13034
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
imp 13032 13039
imp 13040 89
subst 9189 435 5 12866 9250
subst 13041 5 435 13042 2044
mp 12881 13026 13043
subst 12865 435 5 12866 13044
mp 12205 2044 13045
intro 13046
mp 12783 12850 13047
intro 13048
dne 13049
intro 13050
intro 13051
gen 13052
gen 13053
mp 12543 12781 13054
intro 13055
intro 13056
mp 12565 2044 2044
intro 13058
intro 13059
mp 12567 2044 13060
intro 13061
dne 13062
mp 12565 13057 13063
intro 13064
mp 12561 2044 2044
intro 13066
intro 13067
mp 12567 2044 13068
intro 13069
dne 13070
mp 12561 13065 13071
intro 13072
mp 12568 13073 2044
mp 12780 2044 13074
intro 13075
gen 13076
mp 12570 12773 13077
intro 13078
dne 13079
mp 12546 2044 13080
intro 13081
gen 13082
mp 12522 12539 13083
intro 13084
dne 13085
mp 12520 2044 13086
intro 13087
gen 13088
mp 12450 12509 13089
intro 13090
dne 13091
intro 13092
= 25 168
imp 13094 89
all 13095
imp 13096 89
imp 186 108
imp 13097 13098
spec 124 193 12715
spec 13099 17 13100
spec 102 1 2044
mp 102 13101 13102
mp 494 13103 2044
mp 350 13093 13104
intro 13105
intro 13106
gen 13107
mp 12470 12508 13108
mp 12453 12457 13109
intro 13110
intro 13111
intro 13112
gen 13113
gen 13114
gen 13115
gen 13116
mp 735 12440 13117
intro 13118
+ 541 5
= 13120 435
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
imp 687 13125
imp 13126 89
+ 541 17
= 13128 435
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 531 13133
imp 13134 89
= 736 12548
imp 13136 89
all 13137
imp 13138 89
* 12548 1
+ 13140 112
= 13141 583
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13139 13146
imp 13147 89
= 7 12548
imp 13149 89
all 13150
imp 13151 89
+ 13140 5
= 13153 583
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13152 13158
imp 13159 89
imp 13160 3139
imp 13148 13161
* 12583 1
+ 13163 17
= 13164 590
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 12587 13169
imp 13170 89
= 7 12583
imp 13172 89
all 13173
imp 13174 89
+ 13163 5
= 13176 590
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
imp 13175 13181
imp 13182 89
imp 13183 104
imp 13171 13184
all 13185
= 658 761
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 657 13191
imp 13192 89
= 375 761
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
imp 373 13198
imp 13199 89
imp 13200 104
imp 13193 13201
all 13202
all 13203
spec 677 127 2044
spec 13204 252 13205
spec 13186 5 13206
spec 13162 1 13207
+ 12553 5
= 583 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13152 13214
imp 13215 89
imp 13216 13160
* 585 1
+ 13218 5
= 13219 590
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 589 13224
imp 13225 89
imp 599 13226
all 13227
= 761 259
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 257 13233
imp 13234 89
= 389 761
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 257 13240
imp 13241 89
imp 13235 13242
all 13243
all 13244
spec 682 127 2044
spec 13245 112 13246
spec 13228 17 13247
spec 13217 5 13248
mp 540 13249 2044
mp 13135 13208 13250
spec 13217 1 13248
mp 695 13252 2044
mp 13127 13251 13253
intro 13254
intro 13255
gen 13256
gen 13257
gen 13258
gen 13259
gen 13260
mp 702 13119 13261
intro 13262
mp 257 2044 2044
intro 13264
intro 13265
mp 265 2044 13266
intro 13267
dne 13268
mp 257 2044 13269
mp 263 2044 2044
intro 13271
intro 13272
mp 265 2044 13273
intro 13274
dne 13275
spec 13130 1 2044
* 499 5
+ 13278 17
= 13279 1
subst 9254 127 259 2044 9393
= 13279 42
= 541 532
spec 66 253 2044
spec 13283 1 13284
refl 389
law 13286
subst 13282 388 258 13285 13287
subst 13280 259 127 13281 13288
mp 390 13277 13289
intro 13290
mp 13132 2044 13291
intro 13292
gen 13293
mp 262 13276 13294
intro 13295
dne 13296
mp 393 13270 13297
intro 13298
intro 13299
gen 13300
gen 13301
gen 13302
gen 13303
mp 683 13263 13304
intro 13305
imp 644 89
all 13307
+ 639 17
= 640 13309
= 9369 12258
imp 13311 3865
spec 9377 17 9378
spec 13312 639 13313
+ 6557 127
= 13315 1
+ 5387 112
+ 6557 112
= 13317 13318
imp 350 3139
imp 121 13320
spec 214 5 2044
spec 13321 1 13322
= 736 634
imp 13324 89
all 13325
imp 13326 89
= 633 844
imp 13328 89
all 13329
imp 13330 89
+ 1376 112
= 13332 583
+ 5387 127
= 13334 583
imp 13335 204
imp 13333 13336
imp 13331 13337
= 900 1001
imp 13339 89
all 13340
imp 13341 89
+ 972 127
= 13343 590
+ 6960 435
= 13345 590
imp 13346 204
imp 13344 13347
imp 13342 13348
all 13349
= 2183 937
imp 13351 89
all 13352
imp 13353 89
+ 1147 435
= 13355 761
+ 6800 17
= 13357 761
imp 13358 204
imp 13356 13359
imp 13354 13360
all 13361
all 13362
+ 938 112
= 13364 794
* 937 1
+ 13366 17
= 13367 794
imp 13368 204
imp 13365 13369
imp 2921 13370
all 13371
all 13372
all 13373
= 640 929
= 643 929
imp 13376 204
imp 13375 13377
imp 638 13378
all 13379
all 13380
all 13381
all 13382
spec 652 435 2044
spec 13383 127 13384
spec 13374 17 13385
spec 13363 112 13386
spec 13350 1 13387
spec 13338 5 13388
mp 13327 13389 2044
mp 644 13390 2044
mp 641 13391 2044
mp 108 13323 13392
= 13315 583
= 13317 583
imp 13395 350
imp 13394 13396
imp 2345 13397
+ 972 435
= 13399 590
+ 6960 127
= 13401 590
imp 13402 204
imp 13400 13403
imp 2513 13404
all 13405
+ 1147 583
= 13407 761
imp 13408 13359
imp 2746 13409
all 13410
all 13411
spec 13374 112 13385
spec 13412 17 13413
spec 13406 5 13414
spec 13398 1 13415
mp 638 13416 2044
mp 641 13417 2044
mp 644 13418 2044
mp 204 13393 13419
subst 3026 5 1 13420 3297
subst 3300 1 5 13421 3353
refl 13309
law 13423
subst 13319 5 1 13422 13424
= 1 13332
refl 643
law 13427
subst 13426 643 435 2044 13428
subst 9238 643 13309 13425 13429
subst 13316 435 13309 13430 2044
mp 13310 13314 13431
mp 2056 2044 13432
intro 13433
gen 13434
mp 13308 2044 13435
intro 13436
dne 13437
mp 37 2044 13438
intro 13439
gen 13440
mp 661 2044 13441
intro 13442
dne 13443
intro 13444
mp 669 2044 2044
intro 13446
intro 13447
mp 671 2044 13448
intro 13449
dne 13450
mp 669 13445 13451
intro 13452
mp 373 2044 2044
intro 13454
intro 13455
mp 671 2044 13456
intro 13457
dne 13458
mp 373 13453 13459
intro 13460
mp 672 13461 2044
intro 13462
mp 662 2044 2044
intro 13464
intro 13465
mp 664 2044 13466
intro 13467
dne 13468
mp 662 13463 13469
intro 13470
mp 657 2044 2044
intro 13472
intro 13473
mp 664 2044 13474
intro 13475
dne 13476
mp 657 13471 13477
intro 13478
mp 665 13479 2044
intro 13480
intro 13481
gen 13482
gen 13483
gen 13484
gen 13485
mp 678 13306 13486
intro 13487
s 13315
+ 13489 1
= 13490 13315
imp 13491 89
all 13492
imp 13493 89
spec 181 640 2044
+ 13332 1
= 13496 13315
imp 13497 89
all 13498
imp 13499 89
= 13490 13332
imp 13501 89
all 13502
imp 13503 89
+ 6560 435
s 13505
+ 13506 1
+ 6556 127
= 13507 13508
imp 13509 89
all 13510
imp 13511 89
+ 13508 1
= 13513 5
imp 13514 89
all 13515
imp 13516 89
= 13507 5
imp 13518 89
all 13519
imp 13520 89
imp 13517 13521
imp 13512 13522
* 1001 127
+ 13524 583
s 13525
+ 13526 1
= 13527 17
imp 13528 89
all 13529
imp 13530 89
= 13527 5
imp 13532 89
all 13533
imp 13534 89
imp 108 13535
imp 13531 13536
all 13537
s 640
spec 125 13539 2044
spec 13538 643 13540
spec 13523 640 13541
+ 6557 634
+ 13543 1
= 13544 13332
imp 13545 89
all 13546
imp 13547 89
= 13490 13543
imp 13549 89
all 13550
imp 13551 89
+ 6560 844
= 13507 13553
imp 13554 89
all 13555
imp 13556 89
+ 13553 1
= 13558 5
imp 13559 89
all 13560
imp 13561 89
imp 13562 13521
imp 13557 13563
+ 639 632
spec 13538 13565 13540
spec 13564 643 13566
+ 6557 632
+ 13568 1
= 13569 13543
imp 13570 89
all 13571
imp 13572 89
= 13490 13568
imp 13574 89
all 13575
imp 13576 89
+ 6560 634
= 13507 13578
imp 13579 89
all 13580
imp 13581 89
+ 13578 1
= 13583 5
imp 13584 89
all 13585
imp 13586 89
imp 13587 13521
imp 13582 13588
+ 639 369
spec 13538 13590 13540
spec 13589 13565 13591
= 13539 13590
= 13489 1
imp 13594 13521
spec 110 13539 2044
spec 13595 13590 13596
= 1 13568
addS 639 112
law 13599
refl 13590
law 13601
subst 13598 13590 13539 13600 13602
mp 13593 13597 13603
mp 13577 13592 13604
+ 6557 1
= 13606 6557
imp 13607 89
all 13608
imp 13609 89
+ 6560 1
= 13611 6560
imp 13612 89
all 13613
imp 13614 89
+ 6560 5
= 13583 13616
imp 13617 89
all 13618
imp 13619 89
imp 2073 13620
imp 13615 13621
+ 13524 1
= 13623 13524
imp 13624 89
all 13625
imp 13626 89
+ 13524 17
+ 13628 1
+ 13524 5
= 13629 13630
imp 13631 89
all 13632
imp 13633 89
imp 108 13634
imp 13627 13635
all 13636
+ 11587 1
= 13638 112
imp 13639 89
all 13640
imp 13641 89
+ 11587 17
+ 13643 1
= 13644 135
imp 13645 89
all 13646
imp 13647 89
imp 108 13648
imp 13642 13649
all 13650
all 13651
spec 144 639 2044
spec 13652 639 13653
spec 13637 369 13654
spec 13622 632 13655
spec 92 639 2044
mp 13610 13656 13657
mp 638 13658 2044
mp 13573 13605 13659
mp 13552 13567 13660
+ 1376 1
= 13662 13332
imp 13663 89
all 13664
imp 13665 89
= 13544 1376
imp 13667 89
all 13668
imp 13669 89
= 13558 6556
imp 13671 89
all 13672
imp 13673 89
+ 6556 1
= 13675 5
imp 13676 89
all 13677
imp 13678 89
imp 13679 13562
imp 13674 13680
+ 13524 1001
+ 13682 1
= 13683 17
imp 13684 89
all 13685
imp 13686 89
= 13683 5
imp 13688 89
all 13689
imp 13690 89
imp 108 13691
imp 13687 13692
all 13693
spec 125 13565 2044
spec 13694 642 13695
spec 13681 643 13696
* 634 168
+ 13698 1
= 13699 1376
imp 13700 89
all 13701
imp 13702 89
= 13544 13698
imp 13704 89
all 13705
imp 13706 89
* 844 369
= 13558 13708
imp 13709 89
all 13710
imp 13711 89
+ 13708 1
= 13713 5
imp 13714 89
all 13715
imp 13716 89
imp 13717 13562
imp 13712 13718
* 632 6
spec 13694 13720 13695
spec 13719 642 13721
= 13565 13720
= 13543 1
imp 13724 13562
spec 110 13565 2044
spec 13725 13720 13726
= 1 13698
mulS 632 5
law 13729
refl 13720
law 13731
subst 13728 13720 13565 13730 13732
mp 13723 13727 13733
mp 13707 13722 13734
= 13713 972
imp 13736 89
all 13737
imp 13738 89
imp 9940 13739
imp 10107 13740
= 1002 1001
imp 13742 89
all 13743
imp 13744 89
+ 5390 1
= 13746 1147
imp 13747 89
all 13748
imp 13749 89
imp 108 13750
imp 13745 13751
all 13752
= 2581 112
imp 13754 89
all 13755
imp 13756 89
* 937 17
+ 13758 1
= 13759 148
imp 13760 89
all 13761
imp 13762 89
imp 108 13763
imp 13757 13764
all 13765
all 13766
spec 157 632 2044
spec 13767 632 13768
spec 13753 6 13769
spec 13741 1 13770
mp 10103 13771 10141
mp 186 13772 2044
mp 13703 13735 13773
mp 13670 13697 13774
= 643 643
spec 13664 17 2044
mp 13776 13777 13428
intro 13778
mp 13666 13775 13779
mp 13548 13661 13780
mp 13504 13542 13781
= 643 640
= 13332 1
imp 13784 13517
spec 110 643 2044
spec 13785 640 13786
= 1 13315
refl 640
law 13789
subst 13788 640 435 2044 13790
subst 13784 435 640 13791 2044
mp 13783 13787 13792
mp 13500 13782 13793
mp 13494 13495 13794
intro 13795
mp 186 13796 10339
intro 13797
dne 13798
intro 13799
intro 13800
intro 13801
gen 13802
gen 13803
gen 13804
gen 13805
gen 13806
gen 13807
mp 653 13488 13808
intro 13809
imp 3300 89
spec 210 1 2044
spec 209 5 13812
imp 358 350
spec 206 5 2044
spec 13814 1 13815
mp 200 13816 2044
mp 204 13813 13817
imp 3139 121
spec 110 5 2044
spec 13819 1 13820
subst 3300 1 5 2044 3353
mp 104 13821 13822
mp 108 2044 13823
intro 13824
mp 13811 13818 13825
intro 13826
gen 13827
gen 13828
mp 631 13810 13829
intro 13830
+ 5 258
= 13832 127
spec 12710 258 2044
* 5 499
+ 17 13835
= 13836 1
= 25 42
spec 15 5 2044
spec 13838 258 13839
subst 13837 259 127 13281 13840
mp 13833 13834 13841
intro 13842
mp 12712 2044 13843
intro 13844
gen 13845
mp 262 13276 13846
intro 13847
dne 13848
intro 13849
gen 13850
gen 13851
gen 13852
gen 13853
mp 628 13831 13854
intro 13855
* 6 435
s 13857
* 13858 1
* 12548 17
s 13860
= 13859 13861
imp 13862 89
all 13863
imp 13864 89
imp 3268 13865
all 13866
imp 13867 89
all 13868
imp 204 439
imp 315 13870
all 13871
* 6 583
s 13873
* 13874 1
* 11198 17
s 13876
= 13875 13877
imp 13878 89
all 13879
imp 13880 89
imp 494 13881
all 13882
imp 13883 89
all 13884
imp 13885 89
imp 13872 13886
imp 430 13887
spec 513 17 2044
spec 13888 5 13889
mp 564 13890 2044
mp 571 13891 2044
+ 12553 112
= 5 13893
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
imp 13139 13898
imp 13899 89
imp 770 12205
imp 754 13901
all 13902
all 13903
imp 13904 89
imp 13900 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
s 13278
* 498 435
+ 13912 17
* 13911 13913
+ 435 13914
= 13915 533
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 531 13920
imp 13921 89
* 12583 112
s 13923
* 12582 590
+ 13925 127
* 13924 13926
+ 590 13927
= 13928 592
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 589 13933
imp 13934 89
imp 599 13935
imp 582 13936
all 13937
all 13938
imp 13939 89
imp 13922 13940
imp 13941 89
s 388
* 252 127
+ 13944 5
* 13943 13945
+ 127 13946
spec 13908 13947 2044
= 25 498
imp 13949 89
all 13950
imp 13951 89
imp 121 11421
spec 175 5 2044
spec 13953 252 13954
= 128 498
imp 13956 89
all 13957
imp 13958 89
= 25 127
imp 13960 89
all 13961
imp 13962 89
= 113 435
imp 13964 89
all 13965
imp 13966 89
imp 12005 121
imp 13967 13968
= 128 17
imp 13970 89
all 13971
imp 13972 89
imp 108 706
imp 13973 13974
all 13975
spec 125 5 2044
spec 13976 112 13977
spec 13969 252 13978
mp 13963 13979 2044
+ 11097 1
= 13981 498
imp 13982 89
all 13983
imp 13984 89
= 128 11097
imp 13986 89
all 13987
imp 13988 89
* 51 435
= 2190 13990
imp 13991 89
all 13992
imp 13993 89
+ 13990 1
= 13995 5
imp 13996 89
all 13997
imp 13998 89
imp 13999 12005
imp 13994 14000
= 1009 17
imp 14002 89
all 14003
imp 14004 89
imp 108 12012
imp 14005 14006
all 14007
spec 125 112 2044
spec 14008 6585 14009
spec 14001 252 14010
= 112 6585
imp 3981 12005
spec 110 112 2044
spec 14013 6585 14014
= 1 11097
spec 56 112 2044
refl 6585
law 14018
subst 14016 6585 112 14017 14019
mp 14012 14015 14020
mp 13989 14011 14021
= 13995 639
imp 14023 89
all 14024
imp 14025 89
imp 12005 14026
imp 5248 14027
= 302 634
imp 14029 89
all 14030
imp 14031 89
+ 6582 1
= 14033 1376
imp 14034 89
all 14035
imp 14036 89
imp 108 14037
imp 14032 14038
all 14039
= 14033 148
imp 14041 89
all 14042
imp 14043 89
imp 108 14044
imp 564 14045
all 14046
all 14047
spec 157 51 2044
spec 14048 168 14049
spec 14040 112 14050
spec 14028 112 14051
mp 5244 14052 5257
spec 92 112 2044
mp 3091 14053 14054
mp 13985 14022 14055
mp 13959 13980 14056
mp 13952 13955 14057
mp 531 2044 14058
* 1 13945
+ 14060 127
* 14061 253
+ 14062 5
= 13947 14063
spec 13917 14061 2044
s 541
* 14066 13913
+ 435 14067
* 1 13913
+ 14069 435
* 14070 499
+ 14071 17
= 14068 14072
s 13140
* 12547 583
+ 14075 5
* 14074 14076
+ 583 14077
* 1 14076
+ 14079 583
* 14080 12548
+ 14081 5
= 14078 14082
all 14083
s 13163
* 12582 17
+ 14086 5
* 14085 14087
+ 17 14088
* 1 14087
+ 14090 17
* 14091 12583
+ 14092 5
= 14089 14093
all 14094
all 14095
spec 526 252 2044
spec 14096 127 14097
spec 14084 5 14098
spec 14073 1 14099
mp 14064 14065 14100
intro 14101
mp 13919 14059 14102
intro 14103
mp 13922 2044 14104
= 13218 13927
imp 14106 89
all 14107
imp 14108 89
* 11747 1
= 14110 5
imp 14111 89
all 14112
imp 14113 89
+ 761 5
= 14115 11784
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 11783 14120
imp 14121 89
imp 14114 14122
imp 11791 14123
+ 14075 112
* 13861 14125
= 169 11793
imp 14127 89
all 14128
imp 14129 89
+ 11798 17
= 794 14131
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
imp 14130 14136
imp 14137 89
* 11793 1
= 14139 5
imp 14140 89
all 14141
imp 14142 89
+ 794 5
= 14144 14131
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
imp 14130 14149
imp 14150 89
imp 14143 14151
imp 14138 14152
all 14153
= 169 12332
imp 14155 89
all 14156
imp 14157 89
+ 12337 17
= 929 14159
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
imp 14158 14164
imp 14165 89
* 12332 1
= 14167 5
imp 14168 89
all 14169
imp 14170 89
+ 929 5
= 14172 14159
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14158 14177
imp 14178 89
imp 14171 14179
imp 14166 14180
all 14181
all 14182
= 892 533
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
imp 531 14188
imp 14189 89
+ 892 5
= 14191 533
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
imp 531 14196
imp 14197 89
imp 545 14198
imp 14190 14199
all 14200
all 14201
all 14202
spec 559 583 2044
spec 14203 435 14204
spec 14183 5 14205
spec 14154 1 14206
spec 14124 14126 14207
mp 599 14208 2044
= 13218 13924
imp 14210 89
all 14211
imp 14212 89
* 844 590
s 14214
* 14215 127
s 14216
= 14110 14217
imp 14218 89
all 14219
imp 14220 89
* 14217 5
= 14110 14222
imp 14223 89
all 14224
imp 14225 89
imp 14221 14226
= 14139 17
imp 14228 89
all 14229
imp 14230 89
= 14139 69
imp 14232 89
all 14233
imp 14234 89
imp 14231 14235
all 14236
spec 335 13858 2044
spec 14237 13861 14238
spec 14227 14125 14239
= 7 583
imp 14241 89
all 14242
imp 14243 89
* 6 590
s 14245
* 14246 1
= 14247 14217
imp 14248 89
all 14249
imp 14250 89
imp 14244 14251
spec 14252 5 2044
mp 582 14253 2044
mp 14213 14240 14254
mp 14109 14209 14255
intro 14256
intro 14257
gen 14258
gen 14259
mp 13939 14105 14260
intro 14261
mp 13942 13948 14262
intro 14263
mp 13910 2044 14264
intro 14265
gen 14266
mp 13869 13892 14267
intro 14268
dne 14269
intro 14270
intro 14271
intro 14272
gen 14273
gen 14274
gen 14275
gen 14276
mp 623 13856 14277
intro 14278
mp 531 2044 2044
intro 14280
intro 14281
mp 539 2044 14282
intro 14283
dne 14284
mp 531 2044 14285
mp 537 2044 2044
intro 14287
intro 14288
mp 539 2044 14289
intro 14290
dne 14291
+ 583 17
= 14293 13893
imp 14294 89
all 14295
imp 14296 89
= 13140 17
imp 14298 89
all 14299
+ 12588 127
= 1467 14301
imp 14302 89
all 14303
imp 14304 89
* 8 12548
+ 14306 112
= 14293 14307
spec 14303 8 2044
* 18 12583
+ 14310 127
= 12258 14311
* 5 12548
+ 14313 112
subst 9076 583 14314 2044 9185
* 17 12583
+ 14316 127
+ 14317 1
= 14318 14311
* 12583 5
= 1 14320
refl 13140
law 14322
subst 14321 13140 17 2044 14323
subst 2084 17 13140 14324 2086
+ 14317 14320
= 14326 1
* 1 7229
+ 4007 112
+ 7230 14329
+ 5 14330
+ 7758 14331
+ 14328 14332
+ 1 14333
= 1 14311
= 14311 1
+ 7230 4007
+ 5 14337
+ 7758 14338
+ 14328 14339
+ 1 14340
+ 14341 112
+ 7250 4009
+ 17 14343
+ 5073 14344
+ 8466 14345
+ 5 14346
+ 14347 127
= 14348 1
+ 14340 112
+ 1 14350
+ 14346 127
+ 5 14352
= 14353 8
= 14352 1
+ 14339 112
+ 14328 14356
+ 14345 127
+ 8466 14358
+ 8466 1
= 14359 14360
= 14358 1
+ 14338 112
+ 7758 14363
+ 14344 127
+ 5073 14365
+ 5073 1
= 14366 14367
= 14365 1
+ 14337 112
+ 5 14370
+ 14343 127
+ 17 14372
= 14373 25
+ 14343 1
+ 4009 1
+ 7250 14376
= 14375 14377
+ 7387 5
+ 14379 1
+ 7387 8
= 14380 14381
all 14382
spec 23 7230 2044
spec 14383 4007 14384
spec 14378 112 14385
refl 14371
law 14387
subst 14374 14370 14330 14386 14388
+ 14344 1
+ 17 14375
= 14390 14391
+ 112 8
= 159 14393
all 14394
spec 23 5 2044
spec 14395 14337 14396
spec 14392 112 14397
subst 14369 14371 14331 14389 14398
refl 14364
law 14400
subst 14368 14363 14331 14399 14401
+ 14345 1
+ 5073 14390
= 14403 14404
+ 5075 5
+ 14406 1
+ 5075 8
= 14407 14408
all 14409
spec 23 7758 2044
spec 14410 14338 14411
spec 14405 112 14412
subst 14362 14364 14332 14402 14413
refl 14357
law 14415
subst 14361 14356 14332 14414 14416
+ 14346 1
+ 8466 14403
= 14418 14419
+ 8473 5
+ 14421 1
+ 8473 8
= 14422 14423
all 14424
spec 23 14328 2044
spec 14425 14339 14426
spec 14420 112 14427
subst 14355 14357 14333 14417 14428
refl 14351
law 14430
subst 14354 14350 14333 14429 14431
+ 14347 1
+ 5 14418
= 14433 14434
spec 23 1 2044
spec 22 14340 14436
spec 14435 112 14437
subst 14349 14351 14334 14432 14438
= 14311 9369
= 14310 1
+ 7229 435
+ 51 14442
* 13 14443
+ 5 17
+ 7221 583
+ 51 14446
* 14445 14447
= 14448 1
+ 14328 7758
+ 1 14450
+ 14451 14338
+ 8466 5073
+ 5 14453
+ 14454 14344
= 14455 1
+ 14450 14338
+ 1 14457
+ 14453 14344
+ 5 14459
= 14460 8
+ 14453 1
+ 8466 14367
= 14462 14463
spec 14425 7758 14426
spec 14464 14338 14465
refl 14458
law 14467
subst 14461 14457 14340 14466 14468
+ 14454 1
+ 5 14462
= 14470 14471
spec 22 14450 14436
spec 14472 14338 14473
subst 14456 14458 14341 14469 14474
* 1 14443
* 5 14443
+ 14476 14477
* 5 14447
* 17 14447
+ 14479 14480
= 14481 1
+ 14451 14477
+ 14454 14480
= 14484 14470
= 14480 1
* 5 14442
+ 3819 14487
* 17 51
* 17 14446
+ 14489 14490
= 14491 1
+ 5 14487
+ 17 14490
= 14494 25
+ 7221 1
* 17 14496
+ 7250 70
= 14497 14498
spec 8414 7229 8415
spec 14499 435 14500
refl 14493
law 14502
subst 14495 14487 14337 14501 14503
+ 1 14490
= 14491 14505
spec 53 5 2044
refl 14488
law 14508
subst 14506 3819 5 14507 14509
subst 14492 14493 14338 14504 14510
* 17 302
+ 14489 70
= 14512 14513
spec 8414 51 8415
spec 14514 14442 14515
subst 14486 14488 14338 14511 14516
refl 14483
law 14518
subst 14485 14477 14338 14517 14519
+ 1 14480
= 14481 14521
= 14479 1
* 1 14442
+ 52 14524
* 5 14446
+ 3819 14526
= 14527 1
+ 1 14524
+ 5 14526
= 14530 8
* 5 14496
+ 8466 59
= 14532 14533
spec 74 1 2044
spec 73 7229 14535
spec 14534 435 14536
refl 14529
law 14538
subst 14531 14524 14450 14537 14539
+ 1 14526
= 14527 14541
refl 14525
law 14543
subst 14542 52 1 3822 14544
subst 14528 14529 14451 14540 14545
* 5 302
+ 3819 59
= 14547 14548
spec 73 51 14535
spec 14549 14442 14550
subst 14523 14525 14451 14546 14551
refl 14478
law 14553
subst 14522 14476 14451 14552 14554
subst 14482 14483 14452 14520 14555
* 14445 1
+ 59 70
= 14557 14558
spec 80 1 2044
spec 79 5 14560
spec 14559 14443 14561
subst 14449 14478 14452 14556 14562
subst 14449 14452 14341 14475 14563
* 13 12548
* 14445 12583
= 14566 14557
= 12583 1
+ 14442 51
+ 14446 51
= 14570 1
+ 7229 6355
+ 7221 302
+ 51 14496
= 14573 14574
+ 7252 8
+ 7252 1
+ 5 14577
= 14576 14578
all 14579
spec 34 7229 2044
spec 14580 51 14581
spec 14575 435 14582
+ 7229 6384
+ 7221 6250
= 14585 14496
refl 14584
law 14587
subst 14586 6384 6355 6387 14588
+ 14446 1
+ 7221 1009
= 14590 14591
+ 7252 5
+ 14593 1
= 14594 14576
all 14595
spec 23 7229 2044
spec 14596 435 14597
spec 14592 51 14598
subst 14571 14584 14572 14589 14599
subst 14571 14572 14443 14583 14600
s 14442
= 1 14570
+ 14442 0
s 14604
+ 14446 0
s 14606
= 14607 193
add0 14442
law 14609
refl 14605
law 14611
subst 14608 14604 14442 14610 14612
addS 14442 0
law 14614
subst 14571 14605 14602 14613 14615
refl 14569
law 14617
subst 14603 14569 14602 14616 14618
= 12583 193
= 12582 1
+ 51 127
* 14622 435
* 6355 583
= 14624 1
+ 435 7229
spec 6385 7229 6386
+ 13990 7229
* 51 583
+ 14629 7221
+ 1 7221
= 14630 14631
spec 56 435 2044
refl 14628
law 14634
subst 14632 13990 435 14633 14635
= 8421 8423
spec 6646 127 6647
spec 14637 435 14638
subst 14625 14628 14626 14636 14639
subst 14625 14626 14442 14627 14640
= 12582 4000
= 634 1
+ 127 51
spec 8875 51 8876
= 1 6384
= 6384 1
s 3645
= 6391 193
add0 127
law 14650
refl 14648
law 14652
subst 14649 3645 127 14651 14653
addS 127 0
law 14655
subst 14647 14648 632 14654 14656
refl 14644
law 14658
subst 14646 14644 632 14657 14659
subst 14643 14644 14622 14645 14660
refl 12547
law 14662
subst 14642 632 14622 14661 14663
subst 14621 14623 14442 14641 14664
refl 12548
law 14666
subst 14620 12547 14442 14665 14667
subst 14568 14602 14569 14619 14668
subst 14568 14569 14443 14601 14669
refl 14565
law 14671
subst 14567 12548 14443 14670 14672
= 14310 12588
spec 13838 1 13839
refl 14306
law 14676
subst 14674 8 13 14675 14677
subst 14441 14565 14444 14673 14678
subst 14441 14444 14341 14564 14679
refl 14307
law 14681
subst 14440 14306 14341 14680 14682
subst 14336 14342 14334 14439 14683
subst 14335 14307 14334 14684 14682
+ 14331 14451
+ 4009 127
+ 7250 14687
+ 17 14688
+ 14689 14454
= 14690 1
+ 7758 14330
+ 14328 14692
+ 1 14693
+ 5 14694
+ 5073 14688
+ 8466 14696
+ 5 14697
+ 17 14698
= 14699 1
+ 5 14693
+ 1 14701
+ 17 14697
+ 5 14703
= 14704 8
= 14703 1
+ 5 14692
+ 14328 14707
+ 17 14696
+ 8466 14709
= 14710 14360
+ 17 14367
+ 5073 25
= 14712 14713
+ 5 113
= 14393 14715
all 14716
spec 34 5 2044
spec 14717 7758 14718
spec 14714 14330 14719
refl 14708
law 14721
subst 14711 14707 14332 14720 14722
+ 17 14360
+ 8466 25
= 14724 14725
spec 14717 14328 14718
spec 14726 14692 14727
subst 14706 14708 14333 14723 14728
refl 14702
law 14730
subst 14705 14701 14333 14729 14731
spec 14717 1 14718
spec 32 14693 14733
subst 14700 14702 14334 14732 14734
+ 14330 14451
+ 5 14736
+ 14688 14454
+ 17 14738
= 14739 25
= 14738 1
+ 7758 14329
+ 14328 14742
+ 1 14743
+ 7230 14744
+ 5073 14687
+ 8466 14746
+ 5 14747
+ 7250 14748
= 14749 1
+ 7230 14743
+ 1 14751
+ 7250 14747
+ 5 14753
= 14754 8
= 14753 1
+ 7230 14742
+ 14328 14757
+ 7250 14746
+ 8466 14759
= 14760 14360
+ 7250 14367
+ 7250 1
+ 5073 14763
= 14762 14764
+ 7387 1
+ 5 14766
= 14381 14767
all 14768
spec 34 7230 2044
spec 14769 7758 14770
spec 14765 14329 14771
refl 14758
law 14773
subst 14761 14757 14692 14772 14774
+ 7250 14360
+ 8466 14763
= 14776 14777
spec 14769 14328 14770
spec 14778 14742 14779
subst 14756 14758 14693 14775 14780
refl 14752
law 14782
subst 14755 14751 14693 14781 14783
+ 7250 8
+ 5 14763
= 14785 14786
spec 14769 1 14770
spec 14787 14743 14788
subst 14750 14752 14694 14784 14789
+ 14329 14451
+ 7230 14791
+ 14687 14454
+ 7250 14793
= 14794 14763
= 14793 1
+ 7758 112
+ 14328 14797
+ 1 14798
+ 4007 14799
+ 5073 127
+ 8466 14801
+ 5 14802
+ 4009 14803
= 14804 1
+ 4007 14798
+ 1 14806
+ 4009 14802
+ 5 14808
= 14809 8
= 14808 1
+ 4007 14797
+ 14328 14812
+ 4009 14801
+ 8466 14814
= 14815 14360
+ 4009 14367
+ 5073 14376
= 14817 14818
+ 6675 8
+ 5 6691
= 14820 14821
all 14822
spec 34 4007 2044
spec 14823 7758 14824
spec 14819 112 14825
refl 14813
law 14827
subst 14816 14812 14742 14826 14828
+ 4009 14360
+ 8466 14376
= 14830 14831
spec 14823 14328 14824
spec 14832 14797 14833
subst 14811 14813 14743 14829 14834
refl 14807
law 14836
subst 14810 14806 14743 14835 14837
+ 4009 8
+ 5 14376
= 14839 14840
spec 14823 1 14824
spec 14841 14798 14842
subst 14805 14807 14744 14838 14843
+ 112 14451
+ 4007 14845
+ 127 14454
+ 4009 14847
= 14848 14376
= 14847 1
+ 112 14450
+ 1 14851
+ 127 14453
+ 5 14853
= 14854 8
= 14853 1
+ 112 7758
+ 14328 14857
+ 127 5073
+ 8466 14859
= 14860 14360
= 128 9369
spec 15 112 2044
spec 14862 7758 14863
refl 14858
law 14865
subst 14861 14857 14797 14864 14866
+ 127 14360
+ 8466 128
= 14868 14869
+ 435 8
+ 5 2190
= 14871 14872
all 14873
spec 34 112 2044
spec 14874 14328 14875
spec 14870 7758 14876
subst 14856 14858 14798 14867 14877
refl 14852
law 14879
subst 14855 14851 14798 14878 14880
+ 5 128
= 6719 14882
spec 14874 1 14875
spec 14883 14450 14884
subst 14850 14852 14799 14881 14885
refl 14846
law 14887
subst 14849 14845 14799 14886 14888
+ 14687 1
+ 4009 128
= 14890 14891
+ 6675 5
+ 14893 1
= 14894 14820
all 14895
spec 23 4007 2044
spec 14896 112 14897
spec 14892 14451 14898
subst 14796 14846 14800 14889 14899
subst 14796 14800 14744 14844 14900
refl 14792
law 14902
subst 14795 14791 14744 14901 14903
+ 14688 1
+ 7250 14890
= 14905 14906
spec 14383 14329 14384
spec 14907 14451 14908
subst 14741 14792 14745 14904 14909
subst 14741 14745 14694 14790 14910
refl 14737
law 14912
subst 14740 14736 14694 14911 14913
+ 14689 1
+ 17 14905
= 14915 14916
spec 14395 14330 14396
spec 14917 14451 14918
subst 14691 14737 14695 14914 14919
subst 14691 14695 14334 14735 14920
+ 14331 13140
+ 14689 14320
= 14923 14915
= 14320 1
* 14443 1
* 14447 5
= 14927 1
* 14442 1
+ 55 14929
* 14446 5
+ 233 14931
= 14932 1
+ 1 14929
+ 5 14931
= 14935 8
= 14931 1
* 7229 1
+ 14938 7766
* 7221 5
+ 14940 5081
= 14941 1
+ 14328 7766
+ 8466 5081
= 14944 14360
refl 14943
law 14946
subst 14945 7766 7758 7771 14947
= 14941 8430
= 14940 1
* 127 7758
* 435 5073
= 14952 1
* 7807 435
* 4007 1
* 5 7766
= 14955 14956
spec 85 127 7763
spec 14957 435 14958
* 7729 435
* 4020 583
= 14961 4000
= 7766 7758
spec 66 127 2044
spec 14963 1 14964
refl 14960
law 14966
subst 14962 7729 7807 14965 14967
= 1 14961
spec 8145 1 8146
spec 7713 435 14970
subst 14969 14960 14951 14971 14967
subst 14953 14960 14954 14968 14972
subst 14953 14954 14328 14959 14973
* 127 7766
* 435 5081
= 14976 7766
refl 14975
law 14978
subst 14977 7766 7758 7771 14979
spec 8640 1 8641
subst 14950 14975 14951 14980 14981
subst 14950 14951 14328 14974 14982
refl 14939
law 14984
subst 14949 14938 14328 14983 14985
subst 14942 14943 14450 14948 14986
* 14446 1
+ 8638 3973
= 14988 14989
* 14593 1
+ 8664 59
= 14991 14992
all 14993
spec 80 7229 2044
spec 14994 435 14995
spec 14990 1 14996
subst 14937 14939 14450 14987 14997
refl 14934
law 14999
subst 14936 14929 14450 14998 15000
+ 1 14931
= 14932 15002
refl 14930
law 15004
subst 15003 55 1 8432 15005
subst 14933 14934 14451 15001 15006
* 14447 1
+ 55 14988
= 15008 15009
spec 6646 14442 6647
spec 15010 1 15011
subst 14928 14930 14451 15007 15012
= 14320 64
subst 15014 12548 14443 14670 14323
subst 14925 14926 14451 15013 15015
refl 14922
law 15017
subst 14924 13140 14451 15016 15018
+ 1 14320
= 14326 15020
= 14317 1
= 14317 9369
= 14316 1
= 14316 70
refl 14313
law 15026
subst 15025 12548 14443 14670 15027
subst 15024 14477 14338 14517 15028
refl 14314
law 15030
subst 15023 14313 14338 15029 15031
subst 15022 14363 14331 14399 15032
+ 14314 13140
refl 15034
law 15035
subst 15021 14314 14331 15033 15036
subst 14327 14922 14686 15019 15037
subst 14327 14686 14334 14921 15038
subst 14327 14334 14307 14685 15039
subst 14319 13140 17 14325 15040
subst 14312 14314 583 14315 15041
mp 14308 14309 15042
intro 15043
mp 14305 2044 15044
intro 15045
gen 15046
mp 14300 2044 15047
intro 15048
dne 15049
mp 14297 2044 15050
intro 15051
gen 15052
mp 536 14292 15053
intro 15054
dne 15055
mp 550 14286 15056
intro 15057
intro 15058
intro 15059
gen 15060
gen 15061
gen 15062
gen 15063
gen 15064
mp 560 14279 15065
intro 15066
+ 9069 17
* 737 15068
+ 112 15069
= 15070 1
* 1 3992
* 112 112
* 17 15073
* 1 15074
+ 17 3992
+ 5 15076
+ 15075 15077
+ 15072 15078
+ 7217 15079
+ 64 15080
* 5 15068
+ 15082 112
* 15083 632
+ 15084 17
= 1 15085
= 15085 1
+ 15075 15076
+ 15072 15088
+ 7217 15089
+ 64 15090
+ 15091 5
* 112 127
* 5 15093
* 127 127
* 112 15095
* 5 15096
+ 112 15093
+ 15097 15098
+ 15094 15099
+ 7263 15100
+ 3990 15101
+ 15102 17
= 15103 1
+ 15090 5
+ 64 15105
+ 15101 17
+ 3990 15107
= 15108 7982
= 15107 1
+ 15089 5
+ 7217 15111
+ 15100 17
+ 7263 15113
= 15114 7292
= 15113 1
+ 15088 5
+ 15072 15117
+ 15099 17
+ 15094 15119
+ 15094 1
= 15120 15121
= 15119 1
+ 15076 5
+ 15075 15124
+ 15098 17
+ 15097 15126
+ 15097 1
= 15127 15128
= 15126 1
+ 5 3992
+ 17 15131
+ 112 25
+ 17 113
= 15133 15134
all 14883
spec 34 17 2044
spec 15136 5 15137
spec 15135 3992 15138
+ 17 7960
+ 15093 17
+ 112 15141
= 15142 113
+ 15093 1
+ 1 15093
= 15144 15145
spec 15 3992 2044
spec 15146 5 15147
refl 15140
law 15149
subst 15143 7960 15131 15148 15150
+ 15098 1
+ 112 15144
= 15152 15153
spec 6721 3992 6722
spec 15154 5 15155
subst 15130 15140 15132 15151 15156
subst 15130 15132 15077 15139 15157
refl 15125
law 15159
subst 15129 15124 15077 15158 15160
+ 15099 1
+ 15097 15152
= 15162 15163
* 435 435
* 127 15165
* 17 15166
+ 15167 5
+ 15168 1
+ 15167 8
= 15169 15170
all 15171
spec 23 15075 2044
spec 15172 15076 15173
spec 15164 5 15174
subst 15123 15125 15078 15161 15175
refl 15118
law 15177
subst 15122 15117 15078 15176 15178
+ 15100 1
+ 15094 15162
= 15180 15181
* 17 7229
+ 15183 5
+ 15184 1
+ 15183 8
= 15185 15186
all 15187
spec 23 15072 2044
spec 15188 15088 15189
spec 15182 5 15190
subst 15116 15118 15079 15179 15191
refl 15112
law 15193
subst 15115 15111 15079 15192 15194
+ 15101 1
+ 7263 15180
= 15196 15197
spec 7668 15089 7669
spec 15198 5 15199
subst 15110 15112 15080 15195 15200
refl 15106
law 15202
subst 15109 15105 15080 15201 15203
+ 15102 1
+ 3990 15196
= 15205 15206
spec 8895 15090 8896
spec 15207 5 15208
subst 15104 15106 15081 15204 15209
= 15085 42
= 15084 1
+ 15072 17
+ 64 15213
+ 51 112
* 15214 15215
+ 15094 112
+ 3990 15217
* 15218 14622
= 15219 1
+ 64 7217
+ 15221 15089
+ 3990 7263
+ 15223 1
+ 3990 7292
= 15224 15225
spec 8895 7217 8896
spec 15226 15089 15227
* 64 15215
* 15213 15215
+ 15229 15230
* 3990 14622
* 15217 14622
+ 15232 15233
= 15234 1
+ 15221 15230
+ 15223 15233
= 15237 15224
= 15233 1
+ 15072 15075
+ 15240 15076
+ 15094 15097
+ 15242 1
+ 15094 15128
= 15243 15244
spec 15188 15075 15189
spec 15245 15076 15246
* 15072 15215
* 17 15215
+ 15248 15249
* 15094 14622
* 112 14622
+ 15251 15252
= 15253 1
+ 15240 15249
+ 15242 15252
= 15256 15243
= 15252 1
+ 14489 3992
* 112 51
+ 15260 15093
= 15261 15145
spec 53 17 2044
refl 15259
law 15264
subst 15262 14489 17 15263 15265
* 112 302
+ 15260 324
= 15267 15268
* 127 8
* 127 5
+ 15271 7729
= 15270 15272
all 15273
spec 74 17 2044
spec 15274 51 15275
spec 15269 112 15276
subst 15258 15259 15076 15266 15277
refl 15255
law 15279
subst 15257 15249 15076 15278 15280
+ 1 15252
= 15253 15282
= 15251 1
* 15072 51
* 15072 112
+ 15285 15286
* 15094 51
* 15094 127
+ 15288 15289
= 15290 1
+ 15072 15286
+ 15094 15289
= 15293 15121
= 15289 1
* 3992 112
* 1 15296
* 15093 127
* 5 15298
= 15299 59
* 15093 1
* 112 7729
= 15301 15302
* 15271 1
* 127 59
= 15304 15305
all 15306
spec 86 17 2044
spec 15307 112 15308
spec 15303 112 15309
refl 15297
law 15311
subst 15300 15296 15074 15310 15312
* 15094 1
* 5 15301
= 15314 15315
spec 85 3992 7763
spec 15316 112 15317
subst 15295 15297 15075 15313 15318
refl 15292
law 15320
subst 15294 15286 15075 15319 15321
+ 1 15289
= 15290 15323
spec 53 15072 2044
refl 15287
law 15326
subst 15324 15285 15072 15325 15327
subst 15291 15292 15240 15322 15328
* 15094 302
+ 15288 15314
= 15330 15331
* 15183 8
* 15183 5
* 15183 1
+ 15334 15335
= 15333 15336
all 15337
spec 74 15072 2044
spec 15338 51 15339
spec 15332 112 15340
subst 15284 15287 15240 15329 15341
refl 15250
law 15343
subst 15283 15248 15240 15342 15344
subst 15254 15255 15241 15281 15345
* 15217 1
+ 15314 324
= 15347 15348
* 15184 1
+ 15335 59
= 15350 15351
all 15352
spec 80 15072 2044
spec 15353 17 15354
spec 15349 15215 15355
subst 15239 15250 15241 15346 15356
subst 15239 15241 15089 15247 15357
refl 15236
law 15359
subst 15238 15230 15089 15358 15360
+ 1 15233
= 15234 15362
= 15232 1
* 64 51
+ 15365 7907
* 3990 51
+ 15367 7910
= 15368 1
+ 64 7907
+ 3990 7910
= 15371 7982
refl 15370
law 15373
subst 15372 7907 7217 7952 15374
+ 1 7910
= 15368 15376
spec 53 64 2044
refl 15366
law 15379
subst 15377 15365 64 15378 15380
subst 15369 15370 15221 15375 15381
* 3990 302
+ 15367 7948
= 15383 15384
spec 8855 51 8856
spec 15385 112 15386
subst 15364 15366 15221 15382 15387
refl 15231
law 15389
subst 15363 15229 15221 15388 15390
subst 15235 15236 15222 15361 15391
* 15218 1
+ 7948 15347
= 15393 15394
spec 7964 15213 7965
spec 15395 15215 15396
subst 15220 15231 15222 15392 15397
subst 15220 15222 15091 15228 15398
* 15214 369
* 15218 632
= 15401 15393
= 632 1
+ 112 51
spec 14862 51 14863
= 1 14644
= 14644 1
s 3564
= 14648 193
add0 112
law 15410
refl 15408
law 15412
subst 15409 3564 112 15411 15413
addS 112 0
law 15415
subst 15407 15408 369 15414 15416
refl 15404
law 15418
subst 15406 15404 369 15417 15419
subst 15403 15404 15215 15405 15420
refl 15400
law 15422
subst 15402 369 15215 15421 15423
* 1 632
= 15084 15425
= 15083 1
+ 64 15072
+ 15428 17
+ 3990 15094
+ 15430 1
+ 3990 15121
= 15431 15432
spec 8895 15072 8896
spec 15433 17 15434
= 15083 12258
= 15082 1
* 1 15131
* 5 25
+ 3990 59
= 15439 15440
spec 73 5 14535
spec 15441 3992 15442
= 15082 59
= 15068 1
= 15068 42
= 7729 7807
spec 66 112 2044
spec 15447 17 15448
refl 516
law 15450
subst 15446 419 3992 15449 15451
subst 15445 7960 15131 15148 15452
refl 519
law 15454
subst 15444 516 15131 15453 15455
subst 15437 15438 15428 15443 15456
refl 520
law 15458
subst 15436 519 15428 15457 15459
subst 15427 15429 15214 15435 15460
refl 521
law 15462
subst 15426 520 15214 15461 15463
subst 15212 15400 15216 15424 15464
subst 15212 15216 15091 15399 15465
refl 522
law 15467
subst 15211 521 15091 15466 15468
subst 15087 15092 15081 15210 15469
subst 15086 522 15081 15470 15468
+ 15075 15131
+ 15072 15472
+ 7217 15473
+ 64 15474
+ 17 15475
+ 17 15093
+ 15097 15477
+ 15094 15478
+ 7263 15479
+ 3990 15480
+ 112 15481
= 15482 1
+ 17 15474
+ 64 15484
+ 112 15480
+ 3990 15486
= 15487 7982
= 15486 1
+ 17 15473
+ 7217 15490
+ 112 15479
+ 7263 15492
= 15493 7292
= 15492 1
+ 17 15472
+ 15072 15496
+ 112 15478
+ 15094 15498
= 15499 15121
= 15498 1
+ 15075 15132
+ 112 15477
+ 15097 15503
= 15504 15128
refl 15502
law 15506
subst 15505 15132 15077 15139 15507
+ 112 15128
+ 15097 113
= 15509 15510
spec 15136 15075 15137
spec 15511 15131 15512
subst 15501 15502 15078 15508 15513
refl 15497
law 15515
subst 15500 15496 15078 15514 15516
+ 112 15121
+ 15094 113
= 15518 15519
spec 15136 15072 15137
spec 15520 15472 15521
subst 15495 15497 15079 15517 15522
refl 15491
law 15524
subst 15494 15490 15079 15523 15525
+ 112 7292
+ 7263 113
= 15527 15528
spec 15136 7217 15137
spec 15529 15473 15530
subst 15489 15491 15080 15526 15531
refl 15485
law 15533
subst 15488 15484 15080 15532 15534
+ 112 7982
+ 3990 113
= 15536 15537
spec 15136 64 15137
spec 15538 15474 15539
subst 15483 15485 15081 15535 15540
= 15070 113
= 15069 1
+ 1 4024
+ 51 15544
* 15545 15131
+ 5 7227
+ 51 15547
* 15548 15477
= 15549 1
+ 7217 15240
+ 64 15551
+ 15131 15552
+ 7263 15242
+ 3990 15554
+ 15477 15555
= 15556 1
+ 15075 3992
+ 15072 15558
+ 7217 15559
+ 64 15560
+ 5 15561
+ 15097 15093
+ 15094 15563
+ 7263 15564
+ 3990 15565
+ 17 15566
= 15567 1
+ 5 15560
+ 64 15569
+ 17 15565
+ 3990 15571
= 15572 7982
= 15571 1
+ 5 15559
+ 7217 15575
+ 17 15564
+ 7263 15577
= 15578 7292
= 15577 1
+ 5 15558
+ 15072 15581
+ 17 15563
+ 15094 15583
= 15584 15121
+ 17 15128
+ 15097 25
= 15586 15587
spec 14717 15075 14718
spec 15588 3992 15589
refl 15582
law 15591
subst 15585 15581 15472 15590 15592
+ 17 15121
+ 15094 25
= 15594 15595
spec 14717 15072 14718
spec 15596 15558 15597
subst 15580 15582 15473 15593 15598
refl 15576
law 15600
subst 15579 15575 15473 15599 15601
+ 17 7292
+ 7263 25
= 15603 15604
spec 14717 7217 14718
spec 15605 15559 15606
subst 15574 15576 15474 15602 15607
refl 15570
law 15609
subst 15573 15569 15474 15608 15610
+ 17 7982
+ 3990 25
= 15612 15613
spec 14717 64 14718
spec 15614 15560 15615
subst 15568 15570 15475 15611 15616
+ 3992 15552
+ 5 15618
+ 15093 15555
+ 17 15620
= 15621 25
= 15620 1
+ 3992 15551
+ 64 15624
+ 15093 15554
+ 3990 15626
= 15627 7982
= 15626 1
+ 3992 15240
+ 7217 15630
+ 15093 15242
+ 7263 15632
= 15633 7292
= 15632 1
+ 3992 15075
+ 15072 15636
+ 15093 15097
+ 15094 15638
= 15639 15121
spec 15146 15075 15147
refl 15637
law 15642
subst 15640 15636 15558 15641 15643
+ 15093 15121
+ 15094 15144
= 15645 15646
+ 7229 8
+ 7229 1
+ 5 15649
= 15648 15650
all 15651
spec 34 3992 2044
spec 15652 15072 15653
spec 15647 15075 15654
subst 15635 15637 15559 15644 15655
refl 15631
law 15657
subst 15634 15630 15559 15656 15658
+ 15093 7292
+ 7263 15144
= 15660 15661
spec 15652 7217 15653
spec 15662 15240 15663
subst 15629 15631 15560 15659 15664
refl 15625
law 15666
subst 15628 15624 15560 15665 15667
+ 15093 7982
+ 3990 15144
= 15669 15670
spec 15652 64 15653
spec 15671 15551 15672
subst 15623 15625 15561 15668 15673
refl 15619
law 15675
subst 15622 15618 15561 15674 15676
+ 15477 1
+ 17 15144
= 15678 15679
spec 14395 3992 14396
spec 15680 15552 15681
subst 15557 15619 15562 15677 15682
subst 15557 15562 15475 15617 15683
* 51 15131
* 15544 15131
+ 15685 15686
* 51 15477
* 15547 15477
+ 15688 15689
= 15690 1
+ 15131 15686
+ 15477 15689
= 15693 15678
= 15689 1
+ 7217 15075
+ 15428 15696
+ 7263 15097
+ 15430 15698
= 15699 1
+ 15072 15696
+ 64 15701
+ 15094 15698
+ 3990 15703
= 15704 7982
+ 15094 7292
+ 7263 15121
= 15706 15707
+ 15183 1
+ 5 15709
= 15186 15710
all 15711
spec 34 15072 2044
spec 15712 7217 15713
spec 15708 15075 15714
refl 15702
law 15716
subst 15705 15701 15551 15715 15717
spec 15433 15696 15434
subst 15700 15702 15552 15718 15719
* 4024 15131
+ 15438 15721
* 5 15477
* 7227 15477
+ 15723 15724
= 15725 1
+ 15428 15721
+ 15430 15724
= 15728 15431
= 15724 1
* 4024 5
* 4024 3992
+ 15731 15732
* 7227 17
* 7227 15093
+ 15734 15735
= 15736 1
+ 7217 15732
+ 7263 15735
= 15739 7292
= 15735 1
* 112 3992
* 1 15742
* 127 15093
* 5 15744
= 15745 59
= 15744 1
* 419 112
* 9069 127
= 15749 7807
refl 15748
law 15751
subst 15750 419 3992 15449 15752
= 1 15749
* 9069 1
* 127 324
= 15755 15756
spec 7714 17 7715
spec 15757 112 15758
subst 15754 15748 15742 15759 15752
subst 15747 15748 15296 15753 15760
subst 15747 15296 15074 15310 15761
refl 15743
law 15763
subst 15746 15742 15074 15762 15764
* 7227 1
* 5 7729
= 15766 15767
spec 85 112 7763
spec 15768 3992 15769
subst 15741 15743 15075 15765 15770
refl 15738
law 15772
subst 15740 15732 15075 15771 15773
+ 1 15735
= 15736 15775
= 15734 1
* 1 148
* 5 146
= 15779 59
spec 15447 5 15448
refl 15778
law 15782
subst 15780 148 7216 15781 15783
spec 15768 5 15769
subst 15777 15778 7217 15784 15785
refl 15733
law 15787
subst 15776 15731 7217 15786 15788
subst 15737 15738 15696 15774 15789
* 7227 25
+ 15734 15766
= 15791 15792
* 3985 8
* 3985 5
* 3985 1
+ 15795 15796
= 15794 15797
all 15798
spec 74 4024 2044
spec 15799 5 15800
spec 15793 3992 15801
subst 15730 15733 15696 15790 15802
refl 15727
law 15804
subst 15729 15721 15696 15803 15805
+ 1 15724
= 15725 15807
refl 15722
law 15809
subst 15808 15438 15428 15443 15810
subst 15726 15727 15697 15806 15811
* 15547 1
+ 59 15766
= 15813 15814
spec 79 4024 14560
spec 15815 15131 15816
subst 15695 15722 15697 15812 15817
subst 15695 15697 15552 15720 15818
refl 15692
law 15820
subst 15694 15686 15552 15819 15821
+ 1 15689
= 15690 15823
= 15688 1
* 51 3992
+ 233 15826
* 51 15093
+ 6582 15828
= 15829 1
+ 5 15826
+ 17 15828
= 15832 25
spec 56 3992 2044
refl 15831
law 15835
subst 15833 15826 3992 15834 15836
+ 1 15828
= 15829 15838
refl 15827
law 15840
subst 15839 233 5 8051 15841
subst 15830 15831 15131 15837 15842
* 51 25
+ 6582 55
= 15844 15845
spec 7884 5 7885
spec 15846 3992 15847
subst 15825 15827 15131 15843 15848
refl 15687
law 15850
subst 15824 15685 15131 15849 15851
subst 15691 15692 15553 15822 15852
* 15548 1
+ 55 15813
= 15854 15855
spec 6646 15544 6647
spec 15856 15131 15857
subst 15550 15687 15553 15853 15858
subst 15550 15553 15475 15684 15859
* 15545 516
* 15548 15068
= 15862 15854
refl 15861
law 15864
subst 15863 516 15131 15453 15865
* 1 15068
= 15069 15867
= 737 1
+ 15544 51
+ 15547 51
= 15871 1
+ 51 4024
+ 1 15873
+ 5 302
= 15875 6282
spec 34 1 2044
spec 33 51 15877
spec 15876 4024 15878
+ 4024 51
+ 1 15880
+ 7227 51
+ 5 15882
= 15883 8
+ 7227 1
+ 1 7227
= 15885 15886
spec 15 4024 2044
spec 15887 51 15888
refl 15881
law 15890
subst 15884 15880 15873 15889 15891
+ 15547 1
+ 5 15885
= 15893 15894
spec 22 4024 14436
spec 15895 51 15896
subst 15872 15881 15874 15892 15897
subst 15872 15874 15545 15879 15898
s 15544
= 1 15871
+ 15544 0
s 15902
+ 15547 0
s 15904
= 15905 193
add0 15544
law 15907
refl 15903
law 15909
subst 15906 15902 15544 15908 15910
addS 15544 0
law 15912
subst 15872 15903 15900 15911 15913
refl 15870
law 15915
subst 15901 15870 15900 15914 15916
= 737 193
= 639 1
* 15215 1
* 14622 5
= 15921 1
+ 55 324
+ 233 15271
= 15924 1
+ 1 324
+ 5 15271
= 15927 8
spec 15447 1 15448
refl 15926
law 15930
subst 15928 324 4024 15929 15931
+ 1 15271
= 15924 15933
refl 15923
law 15935
subst 15934 55 1 8432 15936
subst 15925 15926 15544 15932 15937
* 14622 1
+ 55 7729
= 15939 15940
spec 6646 112 6647
spec 15941 1 15942
subst 15922 15923 15544 15938 15943
= 639 64
refl 374
law 15946
subst 15945 369 15215 15421 15947
subst 15919 15920 15544 15944 15948
refl 515
law 15950
subst 15918 374 15544 15949 15951
subst 15869 15900 15870 15917 15952
subst 15869 15870 15545 15899 15953
refl 517
law 15955
subst 15868 515 15545 15954 15956
subst 15543 15861 15546 15866 15957
subst 15543 15546 15475 15860 15958
refl 518
law 15960
subst 15542 517 15475 15959 15961
subst 15071 15476 15081 15541 15962
subst 15071 15081 522 15471 15963
gen 15964
gen 15965
gen 15966
gen 15967
mp 527 15067 15968
intro 15969
imp 494 13865
all 15971
imp 15972 89
all 15973
imp 15974 89
imp 204 15975
all 15976
spec 15976 1 2044
spec 92 1 2044
mp 92 15978 15979
intro 15980
imp 373 13865
all 15982
imp 15983 89
all 15984
imp 15985 89
imp 450 15986
imp 15976 15987
all 15988
imp 1135 505
all 15990
imp 15991 89
all 15992
imp 15993 89
imp 97 15994
ind 15976
* 6 112
s 15997
* 15998 1
* 253 0
s 16000
= 15999 16001
imp 16002 89
all 16003
imp 16004 89
imp 1135 16005
all 16006
spec 15992 0 2044
spec 181 1 2044
imp 97 186
imp 251 16010
all 10354
spec 125 193 2044
spec 16012 0 16013
spec 16011 1 16014
mp 1135 16015 2044
spec 97 1 2044
mp 97 16016 16017
mp 180 16009 16018
intro 16019
dne 16020
intro 16021
gen 16022
mp 16007 16008 16023
intro 16024
intro 16025
mp 15995 15996 16026
spec 13099 5 13100
mp 102 16028 13102
mp 450 16029 2044
mp 204 2044 16030
* 12583 17
s 16032
= 13875 16033
imp 16034 89
all 16035
imp 16036 89
imp 3343 16037
all 16038
imp 16039 89
all 16040
imp 16041 89
* 455 5
= 16043 14074
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
all 16048
* 585 5
= 16050 14085
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 3268 16057
imp 3091 16058
imp 12581 16059
imp 12574 16060
imp 12143 12631
imp 315 16062
all 16063
* 756 5
s 14110
= 16065 16066
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 450 16073
imp 12712 16074
imp 16064 16075
imp 12627 16076
all 16077
= 302 590
imp 16079 89
all 16080
imp 16081 89
= 59 761
imp 16083 89
all 16084
imp 16085 89
imp 434 16086
imp 315 16087
all 16088
* 789 5
* 11867 1
s 16091
= 16090 16092
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 450 16099
imp 446 16100
imp 16089 16101
imp 16082 16102
all 16103
all 16104
spec 471 112 2044
spec 16105 17 16106
spec 16078 17 16107
spec 16061 5 16108
mp 430 16109 2044
mp 442 16110 2044
spec 92 17 2044
mp 3035 16111 16112
mp 811 16113 2044
= 7 634
imp 16115 89
all 16116
imp 16117 89
* 14215 17
s 16119
= 14247 16120
imp 16121 89
all 16122
imp 16123 89
imp 16118 16124
all 16125
imp 16126 89
all 16127
imp 16128 89
= 7 844
imp 16130 89
all 16131
imp 16132 89
* 12852 1
* 12883 17
s 16135
= 16134 16136
imp 16137 89
all 16138
imp 16139 89
imp 16133 16140
all 16141
imp 16142 89
all 16143
imp 16144 89
* 127 16120
+ 16146 17
* 14215 16147
s 16148
= 14247 16149
imp 16150 89
all 16151
imp 16152 89
imp 16118 16153
all 16154
* 17 14074
+ 16156 1
spec 16143 16157 2044
* 789 1
= 16159 5
imp 16160 89
all 16161
imp 16162 89
s 14320
* 13924 16164
* 112 16164
+ 16166 5
* 12583 16167
s 16168
= 1 16149
* 14215 1
s 16171
* 127 16172
+ 16173 1
* 14215 16174
s 16175
* 14217 16172
= 16176 16177
* 12883 1
s 16179
* 5 16180
+ 16181 1
* 12883 16182
s 16183
* 12883 5
s 16185
* 16186 16180
= 16184 16187
all 16188
spec 482 12583 2044
spec 16189 112 16190
spec 16178 5 16191
refl 16169
law 16193
subst 16170 16169 16165 16192 16194
imp 3344 89
* 14217 16120
= 14247 16197
imp 16198 89
all 16199
imp 16200 89
* 12883 435
s 16202
= 16159 16203
imp 16204 89
all 16205
imp 16206 89
* 16203 5
= 16159 16208
imp 16209 89
all 16210
imp 16211 89
imp 16207 16212
= 14167 17
imp 16214 89
all 16215
imp 16216 89
= 14167 69
imp 16218 89
all 16219
imp 16220 89
imp 16217 16221
all 16222
* 193 583
s 16224
spec 335 16225 2044
spec 16223 13924 16226
spec 16213 16164 16227
= 7 435
imp 16229 89
all 16230
imp 16231 89
= 16134 16203
imp 16233 89
all 16234
imp 16235 89
imp 14244 16236
spec 16237 1 2044
spec 209 127 13812
spec 338 1 2044
spec 337 127 16240
mp 16118 16241 2044
mp 2078 16239 16242
mp 16196 16243 2044
mp 16232 16238 16244
mp 14251 16228 16245
mp 16201 2044 16246
intro 16247
* 12883 112
s 16249
* 16203 16250
= 16134 16251
imp 16252 89
all 16253
imp 16254 89
subst 3300 1 127 2044 3353
* 844 761
s 16257
* 16258 1
= 16259 5
imp 16260 89
all 16261
imp 16262 89
* 16164 13924
= 1 16197
* 14217 1
* 1 14217
= 16266 16267
spec 66 13924 2044
spec 16268 16164 16269
refl 16165
law 16271
subst 16265 16165 16264 16270 16272
* 11837 1
= 16274 16120
imp 16275 89
all 16276
imp 16277 89
= 16259 16250
imp 16279 89
all 16280
imp 16281 89
* 16250 5
= 16259 16283
imp 16284 89
all 16285
imp 16286 89
imp 16282 16287
* 1001 794
s 16289
* 16290 1
= 16291 17
imp 16292 89
all 16293
imp 16294 89
= 16291 69
imp 16296 89
all 16297
imp 16298 89
imp 16295 16299
all 16300
spec 335 11808 2044
spec 16301 16164 16302
spec 16288 13924 16303
* 11808 17
= 16305 16164
spec 16276 17 2044
mp 16306 16307 2044
intro 16308
mp 16278 16304 16309
subst 16263 16264 16165 16273 16310
subst 16255 127 1 16256 16311
mp 16201 2044 16312
intro 16313
mp 16196 16248 16314
intro 16315
dne 16316
subst 16163 16165 16169 16195 16317
intro 16318
gen 16319
mp 16155 16158 16320
intro 16321
mp 16145 2044 16322
intro 16323
gen 16324
mp 16046 2044 16325
intro 16326
dne 16327
mp 16129 2044 16328
intro 16329
gen 16330
mp 16049 16114 16331
intro 16332
dne 16333
mp 16042 2044 16334
intro 16335
gen 16336
mp 15974 16031 16337
intro 16338
dne 16339
intro 16340
intro 16341
gen 16342
mp 15989 16027 16343
mp 15977 15981 16344
intro 16345
intro 16346
gen 16347
gen 16348
mp 514 15970 16349
intro 16350
s 148
* 17 16352
+ 16353 5
* 112 16354
s 16355
= 16356 1
* 17 17
* 5 16358
* 1 16359
+ 7993 3990
+ 16360 16361
+ 51 16362
s 419
* 16364 16352
= 1 16365
= 16365 1
+ 51 3990
+ 51 7993
* 16368 16369
+ 51 3992
+ 51 7216
* 16371 16372
= 16373 1
+ 16360 3990
+ 16369 16375
* 5 15074
+ 16377 3992
+ 16372 16378
= 16379 1
+ 7993 16375
+ 51 16381
+ 7216 16378
+ 51 16383
= 16384 302
+ 16377 1
+ 7216 16386
+ 7216 1
+ 16377 16388
= 16387 16389
+ 7262 8
+ 7262 1
+ 5 16392
= 16391 16393
all 16394
spec 34 7993 2044
spec 16395 16360 16396
spec 16390 3990 16397
refl 16382
law 16399
subst 16385 16381 16362 16398 16400
+ 16372 1
+ 51 16388
= 16402 16403
spec 6284 7993 6285
spec 16404 16375 16405
subst 16380 16382 16363 16401 16406
* 51 16369
* 3990 16369
+ 16408 16409
* 51 16372
* 3992 16372
+ 16411 16412
= 16413 1
+ 16369 16409
+ 16372 16412
= 16416 16402
= 16412 1
+ 3990 16360
+ 3992 1
+ 1 3992
= 16420 16421
spec 15 3990 2044
spec 16422 16360 16423
* 3990 7993
+ 15367 16425
* 3992 51
* 3992 7216
+ 16427 16428
= 16429 1
+ 3990 16425
+ 3992 16428
= 16432 16420
= 16428 1
* 1 16358
* 5 16435
* 5 15073
* 17 16437
= 16438 1
* 64 16358
spec 7950 16358 7951
* 59 16358
* 69 15073
* 1 15073
= 16443 16444
refl 16442
law 16446
subst 16445 59 64 7996 16447
= 1 16443
spec 84 16358 8001
subst 16449 16442 16436 16450 16447
subst 16439 16442 16440 16448 16451
subst 16439 16440 16360 16441 16452
* 17 7993
* 5 16454
* 112 7216
* 17 16456
= 16457 70
= 16456 1
* 7993 17
* 7216 1
* 5 324
= 16461 16462
spec 85 17 7763
spec 16463 17 16464
* 70 17
* 148 112
= 16467 4024
spec 4047 1 4048
refl 16466
law 16470
subst 16468 70 7993 16469 16471
= 1 16467
spec 15307 1 15308
spec 4015 17 16474
subst 16473 16466 16454 16475 16471
subst 16459 16466 16460 16472 16476
subst 16459 16460 16435 16465 16477
refl 16455
law 16479
subst 16458 16454 16435 16478 16480
spec 4058 7993 4059
subst 16434 16455 16436 16481 16482
subst 16434 16436 16360 16453 16483
refl 16431
law 16485
subst 16433 16425 16360 16484 16486
+ 1 16428
= 16429 16488
spec 53 3990 2044
refl 16426
law 16491
subst 16489 15367 3990 16490 16492
subst 16430 16431 16419 16487 16493
* 3992 302
+ 16427 4056
= 16495 16496
* 15093 8
* 15093 5
+ 16499 15301
= 16498 16500
all 16501
spec 74 3990 2044
spec 16502 51 16503
spec 16497 7993 16504
subst 16418 16426 16419 16494 16505
subst 16418 16419 16375 16424 16506
refl 16415
law 16508
subst 16417 16409 16375 16507 16509
+ 1 16412
= 16413 16511
= 16411 1
* 51 51
* 51 7993
+ 16514 16515
* 51 7216
+ 16514 16517
= 16518 1
+ 51 16515
+ 51 16517
= 16521 302
spec 56 7993 2044
refl 16520
law 16524
subst 16522 16515 7993 16523 16525
+ 1 16517
= 16518 16527
spec 56 51 2044
refl 16516
law 16530
subst 16528 16514 51 16529 16531
subst 16519 16520 16369 16526 16532
* 51 302
+ 16514 55
= 16534 16535
spec 7884 51 7885
spec 16536 7993 16537
subst 16513 16516 16369 16533 16538
refl 16410
law 16540
subst 16512 16408 16369 16539 16541
subst 16414 16415 16376 16510 16542
* 16371 1
+ 55 4056
= 16544 16545
spec 6646 3990 6647
spec 16546 16369 16547
subst 16374 16410 16376 16543 16548
subst 16374 16376 16363 16407 16549
* 16368 473
* 16371 16352
= 16552 16544
= 16352 1
+ 7993 51
+ 1 7216
= 16388 16556
spec 15 7993 2044
spec 16557 51 16558
s 7993
+ 7216 51
= 1 16561
= 16561 1
+ 7993 0
s 16564
+ 7216 0
s 16566
= 16567 193
add0 7993
law 16569
refl 16565
law 16571
subst 16568 16564 7993 16570 16572
addS 7993 0
law 16574
subst 16563 16565 16560 16573 16575
refl 16555
law 16577
subst 16562 16555 16560 16576 16578
= 16352 193
refl 473
law 16581
subst 16580 70 7993 16469 16582
subst 16554 16560 16555 16579 16583
subst 16554 16555 16369 16559 16584
refl 16551
law 16586
subst 16553 473 16369 16585 16587
* 1 16352
= 16365 16589
= 16364 1
+ 3990 51
spec 16422 51 16423
s 3990
+ 3992 51
= 1 16595
= 16595 1
+ 3990 0
s 16598
+ 3992 0
s 16600
= 16601 193
add0 3990
law 16603
refl 16599
law 16605
subst 16602 16598 3990 16604 16606
addS 3990 0
law 16608
subst 16597 16599 16594 16607 16609
refl 16592
law 16611
subst 16596 16592 16594 16610 16612
= 16364 193
refl 478
law 16615
subst 16614 69 3990 4049 16616
subst 16591 16594 16592 16613 16617
subst 16591 16592 16368 16593 16618
refl 479
law 16620
subst 16590 478 16368 16619 16621
subst 16367 16551 16370 16588 16622
subst 16367 16370 16363 16550 16623
subst 16366 479 16363 16624 16621
+ 16362 51
+ 7216 3992
+ 16377 16627
+ 16628 51
= 16629 1
+ 51 16361
+ 16360 16631
+ 16377 302
+ 51 16386
= 16633 16634
* 17 15096
+ 16636 8
+ 16636 1
+ 5 16638
= 16637 16639
all 16640
spec 34 16360 2044
spec 16641 51 16642
spec 16635 16361 16643
+ 16361 51
+ 16360 16645
+ 16627 51
+ 16377 16647
= 16648 16386
= 16647 1
+ 7993 16368
+ 7216 302
= 16652 16403
spec 16395 51 16396
spec 16653 3990 16654
+ 7993 16592
+ 7216 16595
= 16657 16388
refl 16656
law 16659
subst 16658 16592 16368 16593 16660
+ 16627 1
+ 7216 16420
= 16662 16663
+ 7262 5
+ 16665 1
= 16666 16391
all 16667
spec 23 7993 2044
spec 16668 3990 16669
spec 16664 51 16670
subst 16650 16656 16651 16661 16671
subst 16650 16651 16631 16655 16672
refl 16646
law 16674
subst 16649 16645 16631 16673 16675
+ 16628 1
+ 16377 16662
= 16677 16678
+ 16636 5
+ 16680 1
= 16681 16637
all 16682
spec 23 16360 2044
spec 16683 16361 16684
spec 16679 51 16685
subst 16630 16646 16632 16676 16686
subst 16630 16632 16363 16644 16687
s 16362
= 1 16629
+ 16362 0
s 16691
+ 16628 0
s 16693
= 16694 193
add0 16362
law 16696
refl 16692
law 16698
subst 16695 16691 16362 16697 16699
addS 16362 0
law 16701
subst 16630 16692 16689 16700 16702
refl 16626
law 16704
subst 16690 16626 16689 16703 16705
= 16356 193
= 16355 1
* 1 3990
+ 16709 5
+ 1 16710
* 17 16711
* 5 3992
+ 16713 17
+ 5 16714
* 112 16715
= 16716 1
* 17 16710
+ 70 16718
* 112 16714
+ 148 16720
= 16721 1
+ 7993 16718
+ 7216 16720
= 16724 16388
= 16720 1
* 17 16709
+ 16727 69
* 112 16713
+ 16729 419
= 16730 1
+ 16360 69
+ 16377 419
= 16733 16386
refl 16732
law 16735
subst 16734 69 3990 4049 16736
+ 1 419
= 16730 16738
= 16729 1
* 17 3990
* 1 16741
* 5 15742
= 16743 59
= 15742 1
* 3990 17
spec 4058 17 4059
* 69 17
= 15748 4024
refl 16748
law 16750
subst 16749 69 3990 4049 16751
= 1 15748
* 419 1
* 112 70
= 16754 16755
spec 15307 5 15308
spec 16756 17 16757
subst 16753 16748 16741 16758 16751
subst 16745 16748 16746 16752 16759
subst 16745 16746 16359 16747 16760
refl 16742
law 16762
subst 16744 16741 16359 16761 16763
* 7993 3990
spec 16463 3990 16464
* 70 3990
* 148 3992
= 16768 15072
refl 16767
law 16770
subst 16769 70 7993 16469 16771
= 1 16768
spec 4015 3990 16474
subst 16773 16767 16727 16774 16771
subst 16740 16767 16765 16772 16775
subst 16740 16765 16742 16766 16776
subst 16740 16742 16360 16764 16777
refl 16728
law 16779
subst 16739 16727 16360 16778 16780
subst 16731 16732 16375 16737 16781
+ 16713 1
* 112 16783
+ 16729 324
= 16784 16785
spec 15274 16709 15275
spec 16786 5 16787
subst 16726 16728 16375 16782 16788
refl 16723
law 16790
subst 16725 16718 16375 16789 16791
+ 1 16720
= 16721 16793
refl 16719
law 16795
subst 16794 70 7993 16469 16796
subst 16722 16723 16381 16792 16797
spec 15274 1 15275
spec 8413 16710 16799
subst 16717 16719 16381 16798 16800
subst 16717 16381 16362 16398 16801
= 16355 324
= 16354 1
+ 16710 1
+ 16714 5
= 16806 1
+ 16709 13
+ 16713 8
+ 5 16783
= 16809 16810
* 17 15093
+ 16812 8
+ 16812 1
+ 5 16814
= 16813 16815
all 16816
spec 34 16709 2044
spec 16817 1 16818
spec 16811 5 16819
+ 16709 8
+ 16713 18
= 16822 16783
refl 16821
law 16824
subst 16823 8 13 14675 16825
+ 16714 1
+ 16713 25
= 16827 16828
+ 16812 5
+ 16830 1
= 16831 16813
all 16832
spec 23 16709 2044
spec 16833 5 16834
spec 16829 1 16835
subst 16807 16821 16808 16826 16836
subst 16807 16808 16711 16820 16837
= 16354 13
= 16353 1
* 5 16369
* 17 16372
= 16842 1
+ 5 16709
spec 13838 16709 13839
* 5 7993
+ 3819 16846
* 17 7216
+ 14489 16848
= 16849 1
+ 5 16846
+ 17 16848
= 16852 25
= 16848 1
* 64 17
spec 7950 17 7951
* 59 17
* 69 112
= 16858 4024
refl 16857
law 16860
subst 16859 59 64 7996 16861
= 1 16858
spec 84 17 8001
subst 16863 16857 16846 16864 16861
subst 16854 16857 16855 16862 16865
subst 16854 16855 16709 16856 16866
refl 16851
law 16868
subst 16853 16846 16709 16867 16869
+ 1 16848
= 16849 16871
refl 16847
law 16873
subst 16872 3819 5 14507 16874
subst 16850 16851 16844 16870 16875
spec 14514 7993 14515
subst 16843 16847 16844 16876 16877
subst 16843 16844 16710 16845 16878
= 16353 70
refl 474
law 16881
subst 16880 473 16369 16585 16882
subst 16840 16841 16710 16879 16883
refl 475
law 16885
subst 16839 474 16710 16884 16886
subst 16804 16805 16711 16838 16887
refl 476
law 16889
subst 16803 475 16711 16888 16890
subst 16708 16712 16362 16802 16891
refl 477
law 16893
subst 16707 476 16362 16892 16894
subst 16357 16689 16626 16706 16895
subst 16357 16626 16363 16688 16896
subst 16357 16363 479 16625 16897
gen 16898
gen 16899
gen 16900
mp 483 16351 16901
intro 16902
* 11198 5
* 11808 1
s 16905
= 16904 16906
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
= 58 435
imp 16914 89
all 16915
spec 12580 193 2044
spec 306 1 2044
mp 306 16917 16918
imp 706 186
imp 12444 16920
spec 16012 17 16013
spec 16921 112 16922
+ 193 5
= 16924 17
spec 492 5 2044
+ 6 17
= 16927 1
+ 51 13
+ 168 5
= 1 16930
= 16930 1
+ 51 17
+ 16933 5
= 16934 1
+ 51 18
= 16936 302
refl 6282
law 16938
subst 16937 8 13 14675 16939
+ 16933 1
+ 51 25
= 16941 16942
spec 6284 5 6285
spec 16943 1 16944
subst 16935 6282 16929 16940 16945
= 16930 13
= 168 1
+ 5 51
spec 13838 51 13839
+ 17 51
= 1 16951
= 16951 1
s 3554
s 3556
= 16955 193
refl 16954
law 16957
subst 16956 3554 5 3814 16958
addS 5 0
law 16960
subst 16953 16954 6 16959 16961
refl 16949
law 16963
subst 16952 16949 6 16962 16964
subst 16948 16949 6280 16950 16965
refl 7
law 16967
subst 16947 6 6280 16966 16968
subst 16932 6281 16929 16946 16969
subst 16931 7 16929 16970 16968
+ 302 5
spec 6284 1 6285
spec 6283 5 16973
= 16927 42
= 6 1
+ 1 51
spec 15 1 2044
spec 14 51 16978
= 1 16949
= 16949 1
+ 1 0
s 16982
= 16954 193
add0 1
law 16985
refl 16983
law 16987
subst 16984 16982 1 16986 16988
addS 1 0
law 16990
subst 16981 16983 193 16989 16991
refl 16977
law 16993
subst 16980 16977 193 16992 16994
subst 16976 16977 302 16979 16995
refl 16924
law 16997
subst 16975 193 302 16996 16998
subst 16928 16972 16929 16974 16999
subst 16928 16929 7 16971 17000
subst 16928 7 17 2044 17001
mp 16925 16926 17002
intro 17003
mp 494 16923 17004
mp 1770 17005 2044
mp 3268 16919 17006
* 12734 5
s 16274
= 17008 17009
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
all 17014
imp 17015 89
* 11198 1
* 11197 11197
* 11197 17018
s 17019
= 17017 17020
imp 17021 89
all 17022
= 302 11197
imp 17024 89
all 17025
imp 17026 89
spec 417 451 2044
spec 5254 435 5255
mp 5244 17029 5257
mp 12627 17030 2044
mp 17027 17028 17031
* 634 761
s 17033
* 17034 5
s 16259
= 17035 17036
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
* 632 17
* 632 12733
* 17044 17045
+ 17046 5
* 12734 17047
= 17048 17009
imp 17049 89
all 17050
imp 17051 89
* 369 11197
* 9340 17053
+ 17054 1
spec 17041 17055 2044
* 11198 17055
* 11808 17054
s 17058
= 17057 17059
spec 17050 17054 2044
= 17048 1
* 11198 17054
+ 17063 17017
* 12734 17046
+ 17065 17008
= 17066 1
+ 17063 17020
* 12733 12733
* 12733 17069
s 17070
+ 17065 17071
= 17072 1
* 584 17054
s 17074
+ 17063 17075
* 11746 17046
s 17077
+ 17065 17078
= 17079 1
+ 11198 584
* 17081 17054
s 17082
+ 12734 11746
* 17084 17046
s 17085
* 1 17046
s 17087
= 17086 17088
= 1 11837
= 11837 1
+ 369 168
* 17092 583
s 17093
+ 632 369
* 17095 590
s 17096
= 17097 1
+ 11197 584
s 17099
= 1 17084
+ 12734 1
+ 12733 1
s 17103
= 17102 17104
spec 11 11197 2044
spec 17105 584 17106
refl 17081
law 17108
subst 17101 17081 17100 17107 17109
= 17097 193
* 17095 1
+ 642 374
= 17112 17113
+ 634 5
* 17115 1
+ 5387 59
= 17116 17117
all 17118
spec 80 369 2044
spec 17119 168 17120
spec 17114 583 17121
refl 17094
law 17123
subst 17111 17093 17099 17122 17124
subst 17098 17100 17081 17110 17125
s 5053
= 11837 17127
s 1455
= 1 17095
addS 369 17
law 17131
refl 17092
law 17133
subst 17130 17092 17129 17132 17134
= 634 193
+ 632 112
= 1 17137
refl 1455
law 17139
subst 17138 1455 127 2044 17140
refl 632
law 17142
subst 17136 127 1455 17141 17143
subst 14643 17129 17092 17135 17144
refl 11808
law 17146
subst 17128 632 17092 17145 17147
subst 17091 17094 17081 17126 17148
subst 17090 11808 17081 17149 17147
refl 17083
law 17151
subst 17089 17081 11808 17150 17152
+ 17063 17074
s 17154
+ 17065 17077
s 17156
= 17157 193
= 1 17085
* 17084 1
* 12734 1
* 11746 1
+ 17161 17162
= 17160 17163
+ 17034 5
* 17165 1
* 17034 1
+ 17167 59
= 17166 17168
all 17169
spec 80 11198 2044
spec 17170 584 17171
spec 17164 17054 17172
refl 17082
law 17174
subst 17159 17082 17154 17173 17175
refl 17155
law 17177
subst 17158 17154 17082 17176 17178
addS 17063 17074
law 17180
subst 17080 17155 17083 17179 17181
subst 17080 17083 17059 17153 17182
+ 17065 193
= 17072 17184
= 1 17077
= 17077 1
* 168 9340
* 583 17053
* 17188 17189
* 590 17045
* 1 17191
= 17192 17070
* 369 17044
= 1 17194
= 17194 1
* 369 267
* 632 10960
= 17198 642
refl 17197
law 17200
subst 17199 267 583 2044 17201
+ 16713 7216
+ 3990 17203
+ 5 17204
= 1 17198
= 17198 1
+ 5 3990
* 15215 17208
* 14622 15076
= 17210 1
+ 17208 17203
+ 15076 1
+ 17 16420
= 17213 17214
spec 14395 3990 14396
spec 17215 17203 17216
* 51 17208
* 112 17208
+ 17218 17219
* 51 15076
* 127 15076
+ 17221 17222
= 17223 1
+ 17208 17219
+ 15076 17222
= 17226 17213
= 17222 1
+ 7216 16713
+ 1 7262
= 16392 17230
spec 15 7216 2044
spec 17231 16713 17232
* 112 3990
+ 148 17234
* 127 3992
+ 146 17236
= 17237 1
+ 7216 17234
+ 7262 17236
= 17240 16392
= 17236 1
* 5 419
* 17 9069
= 17244 70
refl 17243
law 17246
subst 17245 419 3992 15449 17247
* 7216 17
* 7262 1
* 17 7729
= 17250 17251
spec 4016 112 4017
spec 17252 17 17253
* 148 17
* 146 112
= 17256 4024
refl 17255
law 17258
subst 17257 148 7216 15781 17259
= 1 17256
* 146 1
* 127 70
= 17262 17263
spec 7714 5 7715
spec 17264 17 17265
subst 17261 17255 17234 17266 17259
subst 17242 17255 17249 17260 17267
subst 17242 17249 17243 17254 17268
subst 17242 17243 16713 17248 17269
refl 17239
law 17271
subst 17241 17234 16713 17270 17272
+ 1 17236
= 17237 17274
refl 17235
law 17276
subst 17275 148 7216 15781 17277
subst 17238 17239 17229 17273 17278
* 127 25
+ 146 7729
= 17280 17281
* 435 8
+ 4020 7766
= 17283 17284
all 17285
spec 74 112 2044
spec 17286 5 17287
spec 17282 3990 17288
subst 17228 17235 17229 17279 17289
subst 17228 17229 17203 17233 17290
refl 17225
law 17292
subst 17227 17219 17203 17291 17293
+ 1 17222
= 17223 17295
= 17221 1
* 51 3990
+ 233 17298
+ 6582 15826
= 17300 1
+ 5 17298
+ 17 15826
= 17303 25
spec 56 3990 2044
refl 17302
law 17306
subst 17304 17298 3990 17305 17307
+ 1 15826
= 17300 17309
refl 17299
law 17311
subst 17310 233 5 8051 17312
subst 17301 17302 17208 17308 17313
spec 15846 3990 15847
subst 17297 17299 17208 17314 17315
refl 17220
law 17317
subst 17296 17218 17208 17316 17318
subst 17224 17225 17212 17294 17319
spec 15941 17208 15942
subst 17211 17220 17212 17320 17321
subst 17211 17212 17205 17217 17322
* 15215 267
* 14622 10960
= 17325 15939
= 10960 1
* 16933 5
* 15215 17
= 17329 1
+ 233 69
+ 6582 419
= 17332 1
+ 5 69
+ 17 419
= 17335 25
refl 17334
law 17337
subst 17336 69 3990 4049 17338
= 17332 16738
refl 17331
law 17341
subst 17340 233 5 8051 17342
subst 17333 17334 17208 17339 17343
= 15920 15923
spec 6646 17 6647
spec 17345 5 17346
subst 17330 17331 17208 17344 17347
= 10960 7993
= 369 1
spec 12259 51 12260
= 1 15404
= 15404 1
= 15408 193
add0 17
law 17355
refl 16955
law 17357
subst 17354 3556 17 17356 17358
addS 17 0
law 17360
subst 17353 16955 168 17359 17361
refl 16951
law 17363
subst 17352 16951 168 17362 17364
subst 17350 16951 16933 17351 17365
refl 267
law 17367
subst 17349 168 16933 17366 17368
subst 17327 17328 17208 17348 17369
refl 17324
law 17371
subst 17326 267 17208 17370 17372
* 1 10960
= 17198 17374
subst 17375 369 15215 15421 17201
subst 17207 17324 17209 17373 17376
subst 17207 17209 17205 17323 17377
subst 17206 17197 17205 17378 17201
+ 5 7216
* 16933 17380
+ 17 7262
* 15215 17382
= 17383 1
+ 3990 16713
+ 17380 17385
+ 3992 16812
+ 17382 17387
= 17388 1
+ 7216 17385
+ 5 17390
+ 7262 17387
+ 17 17392
= 17393 25
= 17392 1
+ 3990 17229
+ 7262 16812
+ 3992 17397
= 17398 16420
refl 17396
law 17400
subst 17399 17229 17203 17233 17401
+ 7262 16420
+ 3992 16392
= 17403 17404
+ 7218 8
+ 7218 1
+ 5 17407
= 17406 17408
all 17409
spec 34 7216 2044
spec 17410 3990 17411
spec 17405 16713 17412
subst 17395 17396 17204 17402 17413
refl 17391
law 17415
subst 17394 17390 17204 17414 17416
+ 17382 1
+ 17 16392
= 17418 17419
spec 14395 7216 14396
spec 17420 17385 17421
subst 17389 17391 17205 17417 17422
* 51 17380
* 17 17380
+ 17424 17425
* 51 17382
* 112 17382
+ 17427 17428
= 17429 1
+ 17380 17425
+ 17382 17428
= 17432 17418
= 17428 1
+ 69 16848
* 112 7262
+ 419 17436
= 17437 1
+ 3990 16848
+ 3992 17436
= 17440 16420
= 17436 1
* 3990 112
spec 4058 112 4059
* 419 127
= 17445 7807
refl 16858
law 17447
subst 17446 69 3990 4049 17448
= 1 17445
spec 16756 112 16757
subst 17450 16858 16848 17451 17448
subst 17442 16858 17443 17449 17452
subst 17442 17443 16713 17444 17453
refl 17439
law 17455
subst 17441 16848 16713 17454 17456
+ 1 17436
= 17437 17458
refl 17435
law 17460
subst 17459 69 3990 4049 17461
subst 17438 17439 17385 17457 17462
* 112 25
+ 419 324
= 17464 17465
spec 15274 5 15275
spec 17466 7216 17467
subst 17434 17435 17385 17463 17468
refl 17431
law 17470
subst 17433 17425 17385 17469 17471
+ 1 17428
= 17429 17473
= 17427 1
+ 233 16517
* 51 7262
+ 6582 17477
= 17478 1
+ 5 16517
+ 17 17477
= 17481 25
spec 56 7216 2044
refl 17480
law 17484
subst 17482 16517 7216 17483 17485
+ 1 17477
= 17478 17487
refl 17476
law 17489
subst 17488 233 5 8051 17490
subst 17479 17480 17380 17486 17491
spec 15846 7216 15847
subst 17475 17476 17380 17492 17493
refl 17426
law 17495
subst 17474 17424 17380 17494 17496
subst 17430 17431 17386 17472 17497
spec 17345 17380 17346
subst 17384 17426 17386 17498 17499
subst 17384 17386 17205 17423 17500
* 16933 9340
* 15215 17044
= 17503 15920
= 17044 1
* 15215 5
* 14622 17
= 17507 1
+ 233 148
+ 6582 146
= 17510 1
+ 5 148
+ 17 146
= 17513 25
refl 17512
law 17515
subst 17514 148 7216 15781 17516
+ 1 146
= 17510 17518
refl 17509
law 17520
subst 17519 233 5 8051 17521
subst 17511 17512 17380 17517 17522
spec 15941 5 15942
subst 17508 17509 17380 17523 17524
= 17044 7993
refl 9340
law 17527
subst 17526 369 15215 15421 17528
subst 17505 17506 17380 17525 17529
refl 17502
law 17531
subst 17504 9340 17380 17530 17532
* 1 17044
= 17194 17534
refl 17188
law 17536
subst 17535 168 16933 17366 17537
subst 17196 17502 17381 17533 17538
subst 17196 17381 17205 17501 17539
subst 17196 17205 17197 17379 17540
subst 17196 17197 11197 17202 17541
subst 17195 17188 11197 17542 17537
* 12733 1
= 17544 17070
= 1 17191
= 17191 1
* 583 369
* 17548 11197
* 590 632
* 17550 12733
* 1 12733
= 17551 17552
spec 5067 369 5068
refl 17549
law 17555
subst 17553 17548 11197 17554 17556
= 1 17551
* 17550 1
* 590 642
= 17559 17560
spec 5098 369 5099
spec 17561 11197 17562
subst 17558 17549 17189 17563 17556
subst 17547 17549 17018 17557 17564
refl 17189
law 17566
subst 17546 17189 17018 17565 17567
refl 17019
law 17569
subst 17545 17018 17189 17568 17570
subst 17193 11197 17188 17543 17571
* 17044 1
* 11746 17573
* 17194 3972
= 17574 17575
* 11792 59
* 639 8266
= 17577 17578
all 17579
* 6557 59
* 1376 70
= 17581 17582
all 17583
all 17584
spec 425 168 2044
spec 17585 583 17586
spec 17580 9340 17587
spec 17576 17053 17588
subst 17187 17190 17019 17572 17589
refl 17074
law 17591
subst 17186 17074 17019 17590 17592
refl 17068
law 17594
subst 17185 17019 17074 17593 17595
subst 17073 17076 17059 17183 17596
+ 17065 1
= 17066 17598
refl 17064
law 17600
subst 17599 17017 17020 2044 17601
subst 17067 17068 17059 17597 17602
+ 17046 1
* 12734 17604
+ 17065 17161
= 17605 17606
* 17034 8
+ 17035 17167
= 17608 17609
all 17610
spec 74 11198 2044
spec 17611 17054 17612
spec 17607 1 17613
subst 17062 17064 17059 17603 17614
mp 17060 17061 17615
intro 17616
mp 17052 17056 17617
intro 17618
mp 17043 2044 17619
intro 17620
gen 17621
mp 17023 17032 17622
intro 17623
dne 17624
mp 17016 2044 17625
intro 17626
gen 17627
mp 16916 17007 17628
intro 17629
dne 17630
mp 16913 2044 17631
intro 17632
gen 17633
mp 449 2044 17634
intro 17635
dne 17636
intro 17637
intro 17638
intro 17639
intro 17640
gen 17641
gen 17642
gen 17643
gen 17644
mp 472 16903 17645
intro 17646
* 9069 69
= 17648 1
* 112 83
* 112 69
* 127 17651
= 17652 1
* 112 7949
* 146 148
= 1 17655
spec 17264 70 17265
refl 421
law 17658
subst 17656 421 17654 17657 17659
= 17652 7729
= 17651 1
* 17 148
= 1 17663
= 17663 1
= 17663 70
refl 7949
law 17667
subst 17666 70 7993 16469 17668
subst 17665 16846 16709 16867 17669
subst 17664 7949 16709 17670 17668
* 17 64
= 17234 1
* 1 69
= 17243 59
refl 17674
law 17676
subst 17675 69 3990 4049 17677
* 7993 5
spec 16463 5 16464
* 70 5
= 17255 7993
refl 17681
law 17683
subst 17682 70 7993 16469 17684
= 1 17255
spec 4015 5 16474
subst 17686 17681 17672 17687 17684
subst 17673 17681 17679 17685 17688
subst 17673 17679 17674 17680 17689
subst 17673 17674 16709 17678 17690
= 17651 324
refl 83
law 17693
subst 17692 59 64 7996 17694
subst 17662 17672 16709 17691 17695
subst 17662 16709 7949 17671 17696
refl 17650
law 17698
subst 17661 83 7949 17697 17699
subst 17653 17654 421 17660 17700
spec 15757 59 15758
subst 17649 17650 421 17701 17702
gen 17703
gen 17704
gen 17705
gen 17706
mp 426 17647 17707
intro 17708
spec 408 1 2044
mp 315 17710 2044
* 17 16358
s 17712
= 1403 17713
imp 17714 89
all 17715
imp 17716 89
s 59
* 6 17718
= 17719 412
spec 17715 17718 2044
s 64
* 193 17722
* 1 1
* 1 17724
s 17725
= 17723 17726
subst 3026 5 193 2044 3297
* 6 5
s 17729
* 11434 17730
= 17731 1
+ 17724 17725
+ 17724 17733
+ 17724 17734
+ 1 17735
+ 1 17736
+ 1 17737
+ 51 17738
+ 51 17739
* 193 193
* 193 17741
s 17742
* 6 6
* 6 17744
s 17745
= 1 17746
= 17746 1
+ 17739 51
+ 410 411
+ 410 17750
+ 410 17751
+ 5 17752
+ 5 17753
+ 5 17754
+ 51 17755
+ 17756 51
= 17757 1
+ 17738 51
+ 51 17759
+ 17755 51
+ 51 17761
= 17762 302
= 17761 1
+ 51 17737
+ 1 17765
spec 15876 17737 15878
+ 17737 51
+ 1 17768
+ 17754 51
+ 5 17770
= 17771 8
= 17770 1
+ 51 17736
+ 1 17774
spec 15876 17736 15878
+ 17736 51
+ 1 17777
+ 17753 51
+ 5 17779
= 17780 8
= 17779 1
+ 51 17735
+ 1 17783
spec 15876 17735 15878
+ 17735 51
+ 1 17786
+ 17752 51
+ 5 17788
= 17789 8
= 17788 1
+ 51 17734
+ 17724 17792
+ 410 302
+ 410 1
+ 51 17795
= 17794 17796
+ 16358 8
+ 16358 1
+ 5 17799
= 17798 17800
all 17801
spec 34 17724 2044
spec 17802 51 17803
spec 17797 17734 17804
+ 17734 51
+ 17724 17806
+ 17751 51
+ 410 17808
= 17809 17795
= 17808 1
+ 51 17733
+ 17724 17812
spec 17797 17733 17804
+ 17733 51
+ 17724 17815
+ 17750 51
+ 410 17817
= 17818 17795
= 17817 1
+ 51 17725
+ 17724 17821
spec 17797 17725 17804
+ 17725 51
+ 17724 17824
+ 411 51
+ 410 17826
= 17827 17795
+ 411 1
+ 1 411
= 17829 17830
spec 15 17725 2044
spec 17831 51 17832
refl 17825
law 17834
subst 17828 17824 17821 17833 17835
+ 17750 1
+ 410 17829
= 17837 17838
+ 16358 5
+ 17840 1
= 17841 17798
all 17842
spec 23 17724 2044
spec 17843 17725 17844
spec 17839 51 17845
subst 17820 17825 17822 17836 17846
subst 17820 17822 17812 17823 17847
refl 17816
law 17849
subst 17819 17815 17812 17848 17850
+ 17751 1
+ 410 17837
= 17852 17853
spec 17843 17733 17844
spec 17854 51 17855
subst 17811 17816 17813 17851 17856
subst 17811 17813 17792 17814 17857
refl 17807
law 17859
subst 17810 17806 17792 17858 17860
+ 17752 1
+ 410 17852
= 17862 17863
spec 17843 17734 17844
spec 17864 51 17865
subst 17791 17807 17793 17861 17866
subst 17791 17793 17783 17805 17867
refl 17787
law 17869
subst 17790 17786 17783 17868 17870
+ 17753 1
+ 5 17862
= 17872 17873
spec 22 17735 14436
spec 17874 51 17875
subst 17782 17787 17784 17871 17876
subst 17782 17784 17774 17785 17877
refl 17778
law 17879
subst 17781 17777 17774 17878 17880
+ 17754 1
+ 5 17872
= 17882 17883
spec 22 17736 14436
spec 17884 51 17885
subst 17773 17778 17775 17881 17886
subst 17773 17775 17765 17776 17887
refl 17769
law 17889
subst 17772 17768 17765 17888 17890
+ 17755 1
+ 5 17882
= 17892 17893
spec 22 17737 14436
spec 17894 51 17895
subst 17764 17769 17766 17891 17896
subst 17764 17766 17739 17767 17897
refl 17760
law 17899
subst 17763 17759 17739 17898 17900
+ 17756 1
+ 51 17892
= 17902 17903
spec 6284 17738 6285
spec 17904 51 17905
subst 17758 17760 17740 17901 17906
s 17739
= 1 17757
+ 17739 0
s 17910
+ 17756 0
s 17912
= 17913 193
add0 17739
law 17915
refl 17911
law 17917
subst 17914 17910 17739 17916 17918
addS 17739 0
law 17920
subst 17758 17911 17908 17919 17921
refl 17749
law 17923
subst 17909 17749 17908 17922 17924
= 17746 193
= 17745 1
+ 1 17724
+ 1 17928
+ 51 17929
* 302 17930
+ 5 410
+ 5 17932
+ 51 17933
* 6280 17934
= 17935 1
+ 1 17734
+ 17930 17937
+ 5 17751
+ 17934 17939
= 17940 1
+ 17929 17937
+ 51 17942
+ 17933 17939
+ 51 17944
= 17945 302
= 17944 1
+ 17928 17937
+ 1 17948
+ 17932 17939
+ 5 17950
= 17951 8
= 17950 1
+ 17724 17937
+ 1 17954
+ 410 17939
+ 5 17956
= 17957 8
+ 410 8
+ 5 17795
= 17959 17960
spec 17802 1 17803
spec 17961 17734 17962
refl 17955
law 17964
subst 17958 17954 17736 17963 17965
+ 17932 1
= 17967 17960
spec 22 17724 14436
spec 17968 17937 17969
subst 17953 17955 17737 17966 17970
refl 17949
law 17972
subst 17952 17948 17737 17971 17973
+ 17933 1
+ 5 17967
= 17975 17976
spec 22 17928 14436
spec 17977 17937 17978
subst 17947 17949 17738 17974 17979
refl 17943
law 17981
subst 17946 17942 17738 17980 17982
+ 17934 1
+ 51 17975
= 17984 17985
spec 6284 17929 6285
spec 17986 17937 17987
subst 17941 17943 17739 17983 17988
* 51 17930
* 1 17930
+ 17990 17991
* 51 17934
* 5 17934
+ 17993 17994
= 17995 1
+ 17930 17991
+ 17934 17994
= 17998 17984
= 17994 1
* 1 17929
+ 52 18001
* 5 17933
+ 3819 18003
= 18004 1
+ 1 18001
+ 5 18003
= 18007 8
= 18003 1
* 1 17928
+ 17724 18010
* 5 17932
+ 410 18012
= 18013 17795
* 5 8
+ 410 59
= 18015 18016
spec 73 1 14535
spec 18017 17724 18018
refl 18011
law 18020
subst 18014 18010 17733 18019 18021
spec 18017 17928 18018
subst 18009 18011 17734 18022 18023
refl 18006
law 18025
subst 18008 18001 17734 18024 18026
+ 1 18003
= 18004 18028
refl 18002
law 18030
subst 18029 52 1 3822 18031
subst 18005 18006 17937 18027 18032
spec 14549 17929 14550
subst 18000 18002 17937 18033 18034
refl 17997
law 18036
subst 17999 17991 17937 18035 18037
+ 1 17994
= 17995 18039
= 17993 1
* 51 17929
+ 16514 18042
* 51 17933
+ 16514 18044
= 18045 1
+ 51 18042
+ 51 18044
= 18048 302
= 18044 1
* 51 17928
+ 55 18051
* 51 17932
+ 233 18053
= 18054 1
+ 1 18051
+ 5 18053
= 18057 8
= 18053 1
* 51 17724
+ 55 18060
* 51 410
+ 233 18062
= 18063 1
+ 1 18060
+ 5 18062
= 18066 8
spec 56 17724 2044
refl 18065
law 18069
subst 18067 18060 17724 18068 18070
+ 1 18062
= 18063 18072
refl 18061
law 18074
subst 18073 55 1 8432 18075
subst 18064 18065 17928 18071 18076
spec 7884 1 7885
spec 7883 17724 18078
subst 18059 18061 17928 18077 18079
refl 18056
law 18081
subst 18058 18051 17928 18080 18082
+ 1 18053
= 18054 18084
refl 18052
law 18086
subst 18085 55 1 8432 18087
subst 18055 18056 17929 18083 18088
spec 7883 17928 18078
subst 18050 18052 17929 18089 18090
refl 18047
law 18092
subst 18049 18042 17929 18091 18093
+ 1 18044
= 18045 18095
refl 18043
law 18097
subst 18096 16514 51 16529 18098
subst 18046 18047 17930 18094 18099
spec 16536 17929 16537
subst 18041 18043 17930 18100 18101
refl 17992
law 18103
subst 18040 17990 17930 18102 18104
subst 17996 17997 17938 18038 18105
spec 6646 1 6647
spec 6645 17930 18107
subst 17936 17992 17938 18106 18108
subst 17936 17938 17739 17989 18109
* 302 17741
* 6280 17744
= 18112 6643
= 17744 1
* 302 302
* 6280 6280
= 18116 1
+ 302 17928
spec 6283 17928 16973
* 1 302
+ 16534 18120
* 51 6280
* 5 6280
+ 18122 18123
= 18124 1
+ 302 18120
+ 6280 18123
= 18127 6281
= 18123 1
+ 52 17724
+ 3819 410
+ 1 410
= 18131 18132
refl 18130
law 18134
subst 18133 52 1 3822 18135
spec 14549 1 14550
subst 18129 18130 17928 18136 18137
refl 18126
law 18139
subst 18128 18120 17928 18138 18140
+ 1 18123
= 18124 18142
= 18122 1
+ 16514 233
= 18145 1
+ 51 55
+ 51 233
= 18148 302
refl 18147
law 18150
subst 18149 55 1 8432 18151
+ 1 233
= 18145 18153
refl 16535
law 18155
subst 18154 16514 51 16529 18156
subst 18146 18147 302 18152 18157
spec 16536 1 16537
subst 18144 16535 302 18158 18159
refl 18121
law 18161
subst 18143 16534 302 18160 18162
subst 18125 18126 18118 18141 18163
spec 6645 302 18107
subst 18117 18121 18118 18164 18165
subst 18117 18118 17930 18119 18166
* 302 193
* 6280 6
= 18169 6643
refl 18168
law 18171
subst 18170 193 302 16996 18172
* 1 6
= 17744 18174
refl 17741
law 18176
subst 18175 193 302 16996 18177
subst 18114 18168 18115 18173 18178
subst 18114 18115 17930 18167 18179
refl 18111
law 18181
subst 18113 17741 17930 18180 18182
* 1 17744
= 17745 18184
refl 17742
law 18186
subst 18185 193 302 16996 18187
subst 17927 18111 17931 18183 18188
subst 17927 17931 17739 18110 18189
refl 17743
law 18191
subst 17926 17742 17739 18190 18192
subst 17748 17908 17749 17925 18193
subst 17748 17749 17740 17907 18194
subst 17747 17743 17740 18195 18192
+ 51 302
+ 51 17928
* 18197 18198
+ 51 6280
+ 51 17932
* 18200 18201
= 18202 1
+ 1 17937
+ 51 18204
+ 18198 18205
+ 5 17939
+ 51 18207
+ 18201 18208
= 18209 1
+ 17928 18205
+ 51 18211
+ 17932 18208
+ 51 18213
= 18214 302
= 18213 1
+ 17724 18205
+ 1 18217
+ 410 18208
+ 5 18219
= 18220 8
= 18219 1
+ 17724 18204
+ 51 18223
+ 410 18207
+ 51 18225
= 18226 302
= 18225 1
spec 17961 17937 17962
subst 18228 17955 17737 17966 18229
refl 18224
law 18231
subst 18227 18223 17737 18230 18232
spec 17797 18204 17804
subst 18222 18224 17765 18233 18234
refl 18218
law 18236
subst 18221 18217 17765 18235 18237
spec 17968 18205 17969
subst 18216 18218 17766 18238 18239
subst 18216 17766 17739 17767 18240
refl 18212
law 18242
subst 18215 18211 17739 18241 18243
+ 18201 1
+ 51 17967
= 18245 18246
spec 6284 17928 6285
spec 18247 18205 18248
subst 18210 18212 17740 18244 18249
* 51 18198
* 302 18198
+ 18251 18252
* 51 18201
* 6280 18201
+ 18254 18255
= 18256 1
+ 18198 18252
+ 18201 18255
= 18259 18245
= 18255 1
+ 1 17733
+ 18198 18262
+ 5 17750
+ 18201 18264
= 18265 1
+ 17928 18262
+ 51 18267
+ 17932 18264
+ 51 18269
= 18270 302
= 18269 1
+ 17724 18262
+ 1 18273
+ 410 18264
+ 5 18275
= 18276 8
spec 17961 17733 17962
refl 18274
law 18279
subst 18277 18273 17937 18278 18280
spec 17968 18262 17969
subst 18272 18274 18204 18281 18282
refl 18268
law 18284
subst 18271 18267 18204 18283 18285
spec 18247 18262 18248
subst 18266 18268 18205 18286 18287
* 1 18198
+ 18251 18289
* 5 18201
+ 18254 18291
= 18292 1
+ 18198 18289
+ 18201 18291
= 18295 18245
= 18291 1
+ 52 18010
+ 3819 18012
= 18299 1
+ 1 18010
+ 5 18012
= 18302 8
refl 18301
law 18304
subst 18303 18010 17733 18019 18305
+ 1 18012
= 18299 18307
refl 18298
law 18309
subst 18308 52 1 3822 18310
subst 18300 18301 18262 18306 18311
spec 14549 17928 14550
subst 18297 18298 18262 18312 18313
refl 18294
law 18315
subst 18296 18289 18262 18314 18316
+ 1 18291
= 18292 18318
= 18254 1
+ 16514 18051
+ 16514 18053
= 18322 1
+ 51 18051
+ 51 18053
= 18325 302
refl 18324
law 18327
subst 18326 18051 17928 18080 18328
= 18322 18084
refl 18321
law 18331
subst 18330 16514 51 16529 18332
subst 18323 18324 18198 18329 18333
spec 16536 17928 16537
subst 18320 18321 18198 18334 18335
refl 18290
law 18337
subst 18319 18251 18198 18336 18338
subst 18293 18294 18263 18317 18339
spec 6645 18198 18107
subst 18261 18290 18263 18340 18341
subst 18261 18263 18205 18288 18342
refl 18258
law 18344
subst 18260 18252 18205 18343 18345
+ 1 18255
= 18256 18347
refl 18253
law 18349
subst 18348 18251 18198 18336 18350
subst 18257 18258 18206 18346 18351
* 18200 1
+ 55 6643
= 18353 18354
spec 6646 302 6647
spec 18355 18198 18356
subst 18203 18253 18206 18352 18357
subst 18203 18206 17740 18250 18358
* 193 1
s 18360
* 18197 18361
* 18200 17730
= 18363 18353
= 17730 1
+ 17928 51
+ 17932 51
= 18367 1
+ 51 17724
+ 1 18369
spec 15876 17724 15878
+ 17724 51
+ 1 18372
+ 410 51
+ 5 18374
= 18375 8
= 17795 18132
spec 15 17724 2044
spec 18377 51 18378
refl 18373
law 18380
subst 18376 18372 18369 18379 18381
spec 17968 51 17969
subst 18368 18373 18370 18382 18383
subst 18368 18370 18198 18371 18384
s 17928
= 1 18367
+ 17928 0
s 18388
+ 17932 0
s 18390
= 18391 193
add0 17928
law 18393
refl 18389
law 18395
subst 18392 18388 17928 18394 18396
addS 17928 0
law 18398
subst 18368 18389 18386 18397 18399
refl 18366
law 18401
subst 18387 18366 18386 18400 18402
= 17730 193
= 17729 1
* 302 1
* 6280 5
= 18407 1
+ 55 17724
+ 233 410
= 18410 18132
refl 18409
law 18412
subst 18411 55 1 8432 18413
spec 6645 1 18107
subst 18408 18409 17928 18414 18415
= 17729 64
refl 18360
law 18418
subst 18417 193 302 16996 18419
subst 18405 18406 17928 18416 18420
refl 18361
law 18422
subst 18404 18360 17928 18421 18423
subst 18365 18386 18366 18403 18424
subst 18365 18366 18198 18385 18425
refl 18362
law 18427
subst 18364 18361 18198 18426 18428
* 1 17730
= 17731 18430
s 193
= 11434 1
+ 302 51
+ 6280 51
= 18435 1
+ 51 16977
+ 51 16949
= 18438 302
refl 18437
law 18440
subst 18439 16977 302 16979 18441
spec 6283 51 16973
subst 18436 18437 18197 18442 18443
s 302
= 1 18435
+ 302 0
s 18447
+ 6280 0
s 18449
= 18450 193
add0 302
law 18452
refl 18448
law 18454
subst 18451 18447 302 18453 18455
addS 302 0
law 18457
subst 18436 18448 18445 18456 18458
refl 18434
law 18460
subst 18446 18434 18445 18459 18461
= 11434 193
refl 18432
law 18464
subst 18463 193 302 16996 18465
subst 18433 18445 18434 18462 18466
subst 18433 18434 18197 18444 18467
* 18432 18361
refl 18469
law 18470
subst 18431 18432 18197 18468 18471
subst 17732 18362 18199 18429 18472
subst 17732 18199 17740 18359 18473
subst 17732 17740 17743 18196 18474
subst 17727 193 5 17728 18475
mp 17720 17721 18476
intro 18477
mp 17717 2044 18478
intro 18479
gen 18480
mp 196 17711 18481
intro 18482
dne 18483
intro 18484
gen 18485
mp 418 17709 18486
intro 18487
spec 198 1 2044
spec 3879 1 3880
mp 315 18490 2044
subst 3300 1 0 2044 3353
mp 3877 18491 18492
intro 18493
mp 192 18489 18494
intro 18495
gen 18496
mp 409 18488 18497
intro 18498
imp 396 89
all 18500
= 13120 17
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
imp 687 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
* 193 5
spec 386 18512 2044
spec 18511 17 18513
imp 695 89
all 18515
imp 18516 89
spec 18515 1 2044
imp 13127 695
* 452 1
+ 18520 5
= 18521 583
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
imp 10925 18526
imp 18527 89
imp 18528 10934
all 18529
= 389 590
imp 18531 89
all 18532
imp 18533 89
imp 18534 89
imp 257 18535
imp 18536 89
= 590 259
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 257 18542
imp 18543 89
imp 18537 18544
all 18545
all 18546
spec 400 112 2044
spec 18547 17 18548
spec 18530 5 18549
spec 18519 1 18550
mp 396 18551 2044
mp 266 18518 18552
intro 18553
mp 18517 2044 18554
intro 18555
gen 18556
mp 18501 18514 18557
intro 18558
dne 18559
gen 18560
gen 18561
gen 18562
mp 407 18499 18563
intro 18564
mp 395 2044 13266
intro 18566
dne 18567
mp 257 2044 18568
mp 393 2044 2044
intro 18570
intro 18571
mp 395 2044 18572
intro 18573
dne 18574
spec 535 1 2044
= 1 13279
subst 18577 389 127 2044 13287
subst 9303 389 259 13288 18578
mp 260 18576 18579
intro 18580
mp 537 2044 18581
intro 18582
gen 18583
mp 392 18575 18584
intro 18585
dne 18586
mp 263 18569 18587
intro 18588
intro 18589
gen 18590
gen 18591
gen 18592
gen 18593
mp 401 18565 18594
intro 18595
= 375 168
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
imp 373 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
imp 385 18606
all 18607
= 7 168
imp 18609 89
all 18610
imp 18611 89
+ 1403 5
= 18613 0
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
imp 18612 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
ind 385
+ 58 0
= 18625 0
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
imp 306 18630
imp 18631 89
spec 18621 0 2044
mp 306 2044 16918
* 193 0
+ 18635 0
= 18636 0
spec 18627 0 2044
* 6 0
+ 18639 0
= 18640 1
mul0 193
law 18642
add0 18635
law 18644
subst 18641 18635 0 18643 18645
mp 18637 18638 18646
intro 18647
mp 18629 18634 18648
intro 18649
mp 18632 18633 18650
intro 18651
mp 18623 18624 18652
+ 642 5
= 18654 369
imp 18655 89
all 18656
imp 18657 89
imp 18658 89
imp 3343 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
mp 379 2044 2044
intro 18665
intro 18666
mp 381 2044 18667
intro 18668
dne 18669
+ 5387 5
= 18671 632
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
imp 16118 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
= 6 369
imp 18682 89
= 11137 632
imp 18684 89
all 18685
imp 18686 89
+ 642 168
= 18688 369
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
imp 18687 18693
imp 18694 89
spec 18679 6 2044
imp 16948 89
= 11142 5
imp 18698 89
all 18699
imp 18700 89
imp 18697 18701
imp 9940 18702
spec 210 6 2044
spec 18703 369 18704
mp 12461 18705 2044
mp 18683 18706 2044
mp 18687 2044 18707
+ 374 6
= 18709 168
spec 18690 1 2044
+ 639 168
= 18712 1
s 375
s 13309
= 18715 193
refl 18714
law 18717
subst 18716 375 17 2044 18718
addS 374 5
law 18720
subst 18713 18714 168 18719 18721
mp 18710 18711 18722
intro 18723
mp 18692 18708 18724
intro 18725
mp 18695 18696 18726
intro 18727
mp 18681 2044 18728
intro 18729
+ 642 0
= 18731 369
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
imp 5248 18736
imp 18737 89
spec 18679 0 2044
spec 306 112 2044
mp 5248 2044 18740
* 369 193
+ 18742 0
= 18743 168
spec 18733 193 2044
+ 13720 0
= 18746 1
+ 374 369
= 13565 1
+ 64 1
+ 64 168
= 18750 18751
= 1 632
= 1 168
refl 6
law 18755
subst 18754 6 369 2044 18756
refl 369
law 18758
subst 18753 369 6 18757 18759
+ 58 6
refl 18761
law 18762
subst 18752 6 369 18760 18763
subst 18749 18709 168 18722 18764
mulS 369 1
law 18766
add0 18742
law 18768
subst 18747 18742 18748 18767 18769
subst 18747 18748 168 18765 18770
mp 18744 18745 18771
intro 18772
mp 18735 18741 18773
intro 18774
mp 18738 18739 18775
intro 18776
mp 18681 2044 18777
intro 18778
mp 18683 18730 18779
intro 18780
dne 18781
mp 18681 2044 18782
intro 18783
gen 18784
mp 378 18670 18785
intro 18786
dne 18787
intro 18788
mp 381 2044 13456
intro 18790
dne 18791
mp 373 18789 18792
mp 18664 2044 18793
intro 18794
gen 18795
mp 384 2044 18796
intro 18797
dne 18798
intro 18799
gen 18800
mp 18608 18653 18801
gen 18802
mp 387 18596 18803
intro 18804
= 8 369
imp 18806 89
all 18807
imp 18808 89
imp 18809 354
imp 315 18810
all 18811
imp 18812 358
imp 18813 89
imp 18814 89
imp 315 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
imp 366 18820
all 18821
imp 216 89
all 18823
imp 18824 89
imp 18825 354
imp 315 18826
all 18827
imp 18828 200
imp 18829 89
imp 18830 89
imp 315 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
ind 366
= 59 168
imp 18838 89
all 18839
imp 18840 89
imp 18825 18841
imp 315 18842
all 18843
imp 102 89
imp 18844 18845
imp 18846 89
imp 18847 89
imp 306 18848
imp 18849 89
spec 18834 193 2044
= 302 0
imp 18852 89
all 18853
imp 18854 89
spec 181 0 2044
imp 108 315
imp 311 18857
all 18858
spec 125 51 2044
spec 18859 1 18860
spec 18858 0 18861
mp 315 18862 2044
mp 18825 18863 2044
mp 18855 18856 18864
intro 18865
dne 18866
intro 18867
intro 18868
gen 18869
mp 18844 2044 18870
mp 102 18871 13102
intro 18872
mp 18847 18634 18873
intro 18874
mp 18850 18851 18875
intro 18876
mp 18836 18837 18877
= 8 632
imp 18879 89
all 18880
imp 18881 89
imp 18882 354
imp 315 18883
all 18884
imp 706 89
imp 18885 18886
imp 18887 89
imp 18888 89
imp 315 18889
imp 18890 89
imp 18891 89
all 18892
imp 18893 89
* 5 168
= 302 18895
imp 18896 89
all 18897
imp 18898 89
* 17 369
= 59 18900
imp 18901 89
all 18902
imp 18903 89
imp 18809 18904
imp 315 18905
all 18906
= 113 18895
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
imp 18907 18912
imp 18913 89
imp 18914 89
imp 18899 18915
imp 18916 89
spec 18892 18174 2044
= 302 168
imp 18919 89
all 18920
imp 18921 89
spec 322 1 2044
spec 321 6 18923
mp 315 18924 2044
spec 306 5 2044
mp 18922 18925 18926
mp 18899 2044 18927
imp 18754 89
= 70 112
imp 18930 89
all 18931
imp 18932 89
= 70 148
imp 18934 89
all 18935
imp 18936 89
imp 18933 18937
spec 335 1 2044
spec 334 5 18939
spec 18938 168 18940
imp 434 487
imp 315 18942
spec 18943 1 2044
mp 315 18944 2044
spec 337 17 16240
spec 209 168 13812
mp 18809 18947 2044
mp 18929 18948 2044
mp 373 18946 18949
mp 350 18945 18950
mp 354 18941 18951
mp 18904 2044 18952
intro 18953
= 64 18895
spec 18902 5 2044
= 7993 18900
subst 3300 1 168 2044 3353
* 1 369
= 374 18959
spec 66 168 2044
spec 18960 5 18961
subst 18957 168 1 18958 18962
mp 18955 18956 18963
intro 18964
mp 18904 2044 18965
intro 18966
mp 18929 18954 18967
intro 18968
dne 18969
intro 18970
intro 18971
gen 18972
mp 18907 2044 18973
= 8 18895
imp 18975 89
all 18976
imp 18977 89
spec 12251 1 12252
spec 13975 18174 18979
mp 121 18980 2044
spec 345 1 2044
spec 344 6 18982
mp 18922 18983 18926
mp 18978 18981 18984
mp 18911 18974 18985
intro 18986
mp 18914 18928 18987
intro 18988
mp 18917 18918 18989
intro 18990
intro 18991
mp 121 2044 2044
intro 18993
intro 18994
mp 359 2044 18995
intro 18996
dne 18997
mp 121 18992 18998
intro 18999
mp 357 2044 2044
intro 19001
intro 19002
mp 359 2044 19003
intro 19004
dne 19005
mp 357 19000 19006
intro 19007
mp 360 2044 2044
intro 19009
intro 19010
mp 362 2044 19011
intro 19012
dne 19013
mp 360 19008 19014
intro 19015
mp 362 2044 12422
intro 19017
dne 19018
mp 315 19016 19019
intro 19020
mp 363 19021 2044
mp 18894 2044 19022
intro 19023
gen 19024
mp 365 2044 19025
intro 19026
dne 19027
intro 19028
gen 19029
mp 18822 18878 19030
gen 19031
mp 368 18805 19032
intro 19033
+ 14489 1
= 19035 69
imp 19036 89
all 19037
imp 19038 89
= 25 14489
imp 19040 89
all 19041
imp 19042 89
= 113 15260
imp 19044 89
all 19045
imp 19046 89
+ 15260 1
= 19048 5
imp 19049 89
all 19050
imp 19051 89
imp 19052 121
imp 19047 19053
spec 13976 3819 13977
spec 19054 59 19055
= 5 3819
spec 13819 3819 13820
= 1 14489
refl 3819
law 19060
subst 19059 3819 5 14507 19061
mp 19057 19058 19062
mp 19043 19056 19063
= 19048 148
imp 19065 89
all 19066
imp 19067 89
imp 315 19068
imp 3035 19069
= 147 15271
imp 19071 89
all 19072
imp 19073 89
imp 108 19074
imp 3091 19075
all 19076
= 2190 112
imp 19078 89
all 19079
imp 19080 89
+ 3995 1
= 19082 148
imp 19083 89
all 19084
imp 19085 89
imp 108 19086
imp 19081 19087
all 19088
all 19089
spec 157 5 2044
spec 19090 5 19091
spec 19077 51 19092
spec 19070 1 19093
mp 3526 19094 12455
mp 315 19095 2044
mp 19039 19064 19096
intro 19097
gen 19098
gen 19099
mp 346 19034 19100
intro 19101
+ 16951 1
= 19103 16949
imp 19104 89
all 19105
imp 19106 89
= 6718 18
imp 19108 89
all 19109
imp 19110 89
imp 19111 13973
all 19112
spec 166 5 2044
spec 19113 1 19114
spec 164 51 19115
= 169 16949
imp 19117 89
all 19118
imp 19119 89
= 19103 168
imp 19121 89
all 19122
imp 19123 89
+ 15404 1
= 19125 369
imp 19126 89
all 19127
imp 19128 89
= 19125 5
imp 19130 89
all 19131
imp 19132 89
imp 9940 19133
imp 19129 19134
+ 14644 1
= 19136 17
imp 19137 89
all 19138
imp 19139 89
= 19136 5
imp 19141 89
all 19142
imp 19143 89
imp 108 19144
imp 19140 19145
all 19146
spec 125 16949 2044
spec 19147 6 19148
spec 19135 16977 19149
= 16949 6
imp 16953 19133
spec 110 16949 2044
spec 19152 6 19153
subst 18754 6 6280 16966 18756
subst 16953 6280 6 19155 16950
mp 19151 19154 19156
mp 19124 19150 19157
= 7 16949
imp 19159 89
all 19160
imp 19161 89
= 736 168
imp 19163 89
all 19164
imp 19165 89
imp 186 9940
imp 19166 19167
spec 9949 193 9950
spec 19168 16977 19169
mp 173 19170 2044
= 193 16977
imp 16976 186
spec 110 193 2044
spec 19173 16977 19174
subst 16980 16977 302 16979 16994
subst 16976 302 16977 19176 16996
mp 19172 19175 19177
mp 19162 19171 19178
mp 19120 19158 19179
mp 19107 19116 19180
intro 19181
gen 19182
gen 19183
mp 339 19102 19184
intro 19185
= 7729 419
imp 19187 89
all 19188
imp 19189 89
* 112 64
= 19191 69
spec 19188 64 2044
* 127 3990
= 19194 1
* 324 5
* 15271 17
= 19197 7993
refl 19196
law 19199
subst 19198 324 17 2044 19200
= 1 19197
spec 7714 1 7715
spec 15306 5 19203
subst 19202 19196 19191 19204 19200
subst 19195 19196 69 19201 19205
mp 19192 19193 19206
intro 19207
mp 19190 2044 19208
intro 19209
gen 19210
mp 327 2044 19211
intro 19212
dne 19213
intro 19214
gen 19215
gen 19216
gen 19217
mp 336 19186 19218
intro 19219
+ 16514 1
= 19221 69
imp 19222 89
all 19223
imp 19224 89
= 302 16514
imp 19226 89
all 19227
imp 19228 89
= 19221 5
imp 19230 89
all 19231
imp 19232 89
imp 19233 315
imp 19229 19234
spec 18859 16514 18860
spec 19235 59 19236
= 51 16514
= 51 1
imp 19239 315
spec 110 51 2044
spec 19240 16514 19241
= 1 16514
refl 16514
law 19244
subst 19243 16514 51 16529 19245
mp 19238 19242 19246
mp 19229 19237 19247
= 19221 148
imp 19249 89
all 19250
imp 19251 89
imp 315 19252
imp 564 19253
= 14033 15271
imp 19255 89
all 19256
imp 19257 89
imp 108 19258
imp 430 19259
all 19260
spec 14048 5 14049
spec 19261 51 19262
spec 19254 1 19263
mp 311 19264 2044
mp 315 19265 2044
mp 19225 19248 19266
intro 19267
intro 19268
gen 19269
gen 19270
mp 323 19220 19271
intro 19272
imp 97 306
spec 175 0 2044
spec 19274 1 19275
mp 97 19276 16017
gen 19277
mp 307 19273 19278
intro 19279
= 51 240
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
imp 238 19285
imp 19286 89
= 51 259
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
imp 257 19292
imp 19293 89
= 51 278
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
imp 276 19299
imp 19300 89
imp 19294 19301
imp 251 19302
all 19303
all 19304
imp 19287 89
imp 19305 19306
imp 19307 89
imp 19308 89
imp 19287 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
spec 299 51 2044
s 16514
= 232 19316
imp 19317 89
all 19318
imp 19319 89
* 1 19316
+ 19321 51
= 51 19322
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
imp 19320 19327
imp 19328 89
* 168 51
s 19330
= 7 19331
imp 19332 89
all 19333
imp 19334 89
* 1 19331
+ 19336 5
= 51 19337
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
imp 19335 19342
imp 19343 89
* 270 51
s 19345
= 269 19346
imp 19347 89
all 19348
imp 19349 89
* 1 19346
+ 19351 267
= 51 19352
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
imp 19350 19357
imp 19358 89
imp 19344 19359
imp 251 19360
all 19361
all 19362
imp 19329 89
imp 19363 19364
imp 19365 89
imp 19366 89
imp 19329 19367
imp 19368 89
spec 19312 51 2044
+ 231 0
= 19371 19316
spec 19318 0 2044
= 19371 1
+ 51 51
= 1 19316
= 19316 1
= 1 19375
= 19375 1
+ 51 0
s 19380
= 19381 193
refl 19381
law 19383
subst 19382 19380 51 3356 19384
addS 51 0
law 19386
subst 19379 19381 231 19385 19387
refl 19375
law 19389
subst 19378 19375 231 19388 19390
= 19316 193
refl 19316
law 19393
subst 19392 16514 51 16529 19394
subst 19377 231 19375 19391 19395
subst 19376 19316 19375 19396 19394
+ 19375 0
add0 19375
law 19399
= 19371 16982
refl 19371
law 19402
subst 19401 231 19375 19391 19403
subst 19374 19398 19375 19400 19404
subst 19374 19375 19316 19397 19405
mp 19372 19373 19406
intro 19407
mp 19320 2044 19408
* 0 19316
+ 19410 51
= 51 19411
spec 19324 0 2044
= 1 19411
= 19411 1
+ 0 51
spec 3 51 2044
= 19411 16977
= 19410 1
* 0 19375
spec 49 19375 2044
= 19410 48
refl 19410
law 19423
subst 19422 19316 19375 19396 19424
subst 19419 19420 0 19421 19425
refl 19411
law 19427
subst 19418 19410 0 19426 19428
subst 19415 19416 51 19417 19429
subst 19414 19411 51 19430 19428
mp 19412 19413 19431
intro 19432
mp 19326 19409 19433
intro 19434
mp 19329 2044 19435
mp 19363 2044 12504
mp 19329 19437 19435
intro 19438
mp 19366 19436 19439
intro 19440
mp 19369 19370 19441
intro 19442
mp 19314 19315 19443
intro 19444
mp 301 19280 19445
intro 19446
imp 117 89
= 221 220
* 112 193
= 220 19450
imp 19451 2058
imp 1770 19452
= 19450 221
= 112 5
imp 19454 19455
imp 13973 19456
all 19457
spec 226 5 2044
spec 19458 17 19459
spec 19453 1 19460
imp 18886 434
spec 206 17 2044
spec 19462 5 19463
mp 19448 19464 2044
mp 446 19461 19465
* 112 6
= 1 19467
refl 220
law 19469
subst 19468 220 221 2044 19470
mp 19449 19466 19471
subst 3026 5 17 19472 3297
mp 37 2044 19473
intro 19474
= 19450 220
imp 19476 2056
imp 132 19477
* 127 193
= 19479 221
= 127 5
imp 19480 19481
imp 12248 19482
all 19483
spec 226 17 2044
spec 19484 5 19485
spec 19478 1 19486
mp 117 19487 2044
mp 222 19488 2044
mp 37 2044 19489
intro 19490
mp 19448 19475 19491
intro 19492
dne 19493
intro 19494
gen 19495
gen 19496
gen 19497
mp 230 19447 19498
intro 19499
= 18174 0
= 127 128
= 1 3645
refl 3564
law 19504
subst 19503 3564 112 15411 19505
subst 19502 0 1 18492 19506
subst 3981 113 17 2044 19507
intro 19508
= 18750 0
= 7982 0
imp 19511 191
spec 218 64 2044
spec 19512 1 19513
+ 3990 5
= 19515 1
= 1 18895
mulS 1 5
law 19518
refl 18174
law 19520
subst 19517 18174 18750 19519 19521
subst 19516 18174 0 2044 19522
mp 19510 19514 19523
mp 191 19509 19524
intro 19525
+ 19467 18174
+ 19467 0
= 19527 19528
+ 1 18895
= 19530 16982
= 18895 0
imp 19531 19532
+ 1 18900
= 19534 13
= 18900 5
imp 19535 19536
all 19537
spec 46 18174 2044
spec 19538 0 19539
spec 19533 19467 19540
* 127 168
+ 19542 18895
= 19543 1
* 113 6
* 6717 168
= 19546 1
* 17 6
* 112 168
= 19549 1
+ 19542 0
= 1 19551
add0 19467
law 19553
refl 19528
law 19555
subst 19552 19528 19467 19554 19556
= 1 19542
refl 19467
law 19559
subst 19558 19467 19548 2044 19560
subst 19550 19467 19528 19557 19561
* 1 168
= 19546 19563
refl 19545
law 19565
subst 19564 113 17 2044 19566
subst 19547 19548 19528 19562 19567
+ 7216 112
+ 64 19569
+ 1 19570
= 1 19546
* 12258 6280
+ 5 127
* 19574 16933
= 19575 1
+ 1 64
+ 19577 19569
+ 17208 1
+ 5 7982
= 19579 19580
spec 22 64 14436
spec 19581 19569 19582
* 1 6280
* 112 6280
+ 19584 19585
* 5 16933
* 127 16933
+ 19587 19588
= 19589 1
+ 19577 19585
+ 17208 19588
= 19592 19579
= 19588 1
+ 112 7216
spec 14862 7216 14863
+ 15260 148
* 127 51
+ 19598 146
= 19599 1
+ 112 148
+ 127 146
= 19602 128
refl 19601
law 19604
subst 19603 148 7216 15781 19605
= 19599 17518
spec 53 112 2044
refl 19597
law 19609
subst 19607 15260 112 19608 19610
subst 19600 19601 19595 19606 19611
* 127 302
+ 19598 7729
= 19613 19614
spec 17286 51 17287
spec 19615 5 19616
subst 19594 19597 19595 19612 19617
subst 19594 19595 19569 19596 19618
refl 19591
law 19620
subst 19593 19585 19569 19619 19621
+ 1 19588
= 19589 19623
= 19587 1
+ 52 64
+ 3819 3990
+ 1 3990
= 19627 19628
refl 19626
law 19630
subst 19629 52 1 3822 19631
spec 14549 5 14550
subst 19625 19626 19577 19632 19633
refl 19586
law 19635
subst 19624 19584 19577 19634 19636
subst 19590 19591 19578 19622 19637
* 19574 1
+ 59 7729
= 19639 19640
spec 79 112 14560
spec 19641 6280 19642
subst 19576 19586 19578 19638 19643
subst 19576 19578 19571 19583 19644
* 12258 6
* 19574 168
= 19647 19639
refl 19646
law 19649
subst 19648 6 6280 16966 19650
spec 14862 1 14863
subst 19564 113 12258 19652 19566
subst 19547 19646 19573 19651 19653
subst 19547 19573 19571 19645 19654
subst 19572 19545 19571 19655 19566
+ 19569 19577
+ 7262 127
+ 19658 17208
= 19659 1
+ 64 112
+ 1 19661
+ 7216 19662
+ 3990 127
+ 5 19664
+ 7262 19665
= 19666 1
+ 7216 19661
+ 1 19668
+ 7262 19664
+ 5 19670
= 19671 8
+ 7262 7982
+ 3990 16392
= 19673 19674
spec 17410 64 17411
spec 19675 112 19676
refl 19669
law 19678
subst 19672 19668 19570 19677 19679
spec 17410 1 17411
spec 16394 19661 19681
subst 19667 19669 19571 19680 19682
+ 112 19577
+ 7216 19684
+ 127 17208
+ 7262 19686
= 19687 16392
= 19686 1
+ 112 64
+ 1 19690
+ 127 3990
+ 5 19692
= 19693 8
spec 14862 64 14863
refl 19691
law 19696
subst 19694 19690 19661 19695 19697
spec 14883 64 14884
subst 19689 19691 19662 19698 19699
refl 19685
law 19701
subst 19688 19684 19662 19700 19702
+ 19658 1
+ 7262 128
= 19704 19705
+ 7218 5
+ 19707 1
= 19708 17406
all 19709
spec 23 7216 2044
spec 19710 112 19711
spec 19706 19577 19712
subst 19660 19685 19663 19703 19713
subst 19660 19663 19571 19683 19714
+ 19569 18174
+ 19658 18895
= 19717 19704
= 18895 1
= 18895 59
subst 19720 6 6280 16966 19521
subst 19719 19584 19577 19634 19721
refl 19716
law 19723
subst 19718 18174 19577 19722 19724
= 19543 19530
= 19542 1
= 19542 7729
subst 19728 6 6280 16966 19560
subst 19727 19585 19569 19619 19729
refl 19527
law 19731
subst 19726 19467 19569 19730 19732
subst 19544 19716 19657 19725 19733
subst 19544 19657 19571 19715 19734
subst 19544 19571 19545 19656 19735
subst 19544 19545 19528 19568 19736
mp 19529 19541 19737
mp 19501 19526 19738
mp 2056 2044 19739
intro 19740
gen 19741
mp 116 2044 19742
intro 19743
dne 19744
intro 19745
intro 19746
gen 19747
gen 19748
gen 19749
mp 227 19500 19750
intro 19751
+ 5 193
= 19753 0
= 193 0
imp 19754 19755
imp 217 19756
all 19757
= 16982 0
imp 19759 1229
ind 217
mp 19760 19761 10350
= 9 0
nz 8
law 19764
s 18
= 19766 1
+ 17 6
= 1 19768
addS 5 1
law 19770
refl 19753
law 19772
subst 19769 19753 9 19771 19773
subst 19767 19753 0 2044 19774
mp 19763 19765 19775
intro 19776
dne 19777
intro 19778
intro 19779
gen 19780
mp 19758 19762 19781
gen 19782
mp 219 19752 19783
intro 19784
spec 11415 1 11416
mp 108 19786 2044
mp 187 19787 2044
mp 186 10356 19788
mp 204 19789 2044
mp 3521 10352 19790
intro 19791
dne 19792
intro 19793
intro 19794
gen 19795
gen 19796
mp 215 19785 19797
intro 19798
mp 192 18489 2044
spec 1763 1 2044
= 2181 1
= 1 133
refl 135
law 19804
subst 19803 135 17 2044 19805
subst 2084 17 135 19806 2086
= 2181 128
+ 51 12258
+ 112 193
+ 127 6
= 1 19811
= 19811 1
+ 112 302
+ 127 6280
= 19815 1
+ 51 113
+ 51 6717
= 19818 302
refl 19817
law 19820
subst 19819 113 12258 19652 19821
+ 127 302
+ 51 128
= 19823 19824
spec 14874 51 14875
spec 19825 1 19826
subst 19816 19817 19809 19822 19827
= 19811 128
refl 19810
law 19830
subst 19829 193 302 16996 19831
subst 19813 19814 19809 19828 19832
subst 19812 19810 19809 19833 19831
+ 15215 1
+ 14622 5
= 19836 1
+ 14622 1
= 19838 19824
spec 6284 112 6285
spec 19839 1 19840
subst 19837 19817 19809 19822 19841
= 2181 13
refl 736
law 19844
subst 19843 369 15215 15421 19845
subst 19802 19835 19809 19842 19846
subst 19802 19809 19810 19834 19847
subst 19808 193 5 17728 19848
subst 19802 135 17 19807 19849
mp 1728 19801 19850
intro 19851
mp 1765 2044 19852
intro 19853
gen 19854
mp 196 19800 19855
intro 19856
dne 19857
mp 1731 2044 19858
intro 19859
= 112 113
= 1 3564
refl 3556
law 19863
subst 19862 3556 17 17356 19864
subst 19861 0 1 18492 19865
subst 2060 25 5 2044 19866
mp 37 2044 19867
intro 19868
dne 19869
mp 1731 2044 19870
intro 19871
mp 192 19860 19872
intro 19873
dne 19874
mp 1731 2044 19875
intro 19876
gen 19877
mp 107 2044 19878
intro 19879
dne 19880
intro 19881
intro 19882
gen 19883
gen 19884
mp 211 19799 19885
intro 19886
= 8 168
imp 19888 89
all 19889
imp 19890 89
imp 1314 19891
all 19892
imp 206 19893
all 19894
imp 97 89
imp 19896 18825
all 19897
ind 206
mp 97 2044 16017
intro 19900
dne 19901
intro 19902
gen 19903
mp 19898 19899 19904
= 25 369
imp 19906 89
all 19907
imp 19908 89
spec 175 1 2044
spec 174 17 19910
spec 19462 1 2044
= 633 6
imp 19913 89
all 19914
imp 19915 89
imp 706 19916
spec 175 17 2044
spec 19917 1 19918
mp 121 19919 2044
subst 2065 193 5 17728 19920
mp 1731 2044 19921
intro 19922
mp 358 19912 19923
mp 350 19911 19924
subst 18882 193 5 17728 19925
mp 19909 2044 19926
intro 19927
gen 19928
mp 196 19800 19929
intro 19930
dne 19931
mp 19891 2044 19932
intro 19933
spec 97 6 2044
subst 18809 0 1 18492 19935
mp 19891 2044 19936
intro 19937
mp 192 19934 19938
intro 19939
dne 19940
intro 19941
gen 19942
intro 19943
gen 19944
mp 19895 19905 19945
mp 207 19887 19946
intro 19947
imp 19755 89
= 6 193
imp 19950 89
all 19951
imp 19952 89
imp 19949 19953
imp 198 19954
all 19955
imp 1229 89
= 0 193
imp 19958 89
all 19959
imp 19960 89
imp 19957 19961
ind 198
mp 1229 2044 10349
intro 19964
dne 19965
intro 19966
mp 19962 19963 19967
= 193 193
spec 19951 1 2044
refl 193
law 19971
mp 19969 19970 19972
intro 19973
intro 19974
intro 19975
gen 19976
mp 19956 19968 19977
mp 199 19948 19978
intro 19979
spec 110 1 2044
spec 109 5 19981
subst 3026 5 1 2044 3297
mp 3300 19982 19983
mp 204 10357 19984
mp 3521 10352 19985
intro 19986
intro 19987
gen 19988
gen 19989
mp 190 19980 19990
intro 19991
nz 1
law 19993
= 19753 3554
+ 1 6
= 19996 16982
= 6 0
imp 19997 19998
+ 1 168
= 20000 13
= 168 5
imp 20001 20002
all 20003
spec 46 193 2044
spec 20004 0 20005
spec 19999 5 20006
= 19768 1
= 1 3556
refl 3554
law 20010
subst 20009 3554 5 3814 20011
subst 16932 5 3554 20012 2044
+ 17 6280
= 20014 1
+ 17 302
= 20016 16942
spec 14717 51 14718
spec 20017 1 20018
subst 20015 6282 16929 16940 20019
= 19768 25
subst 20021 193 302 16996 19773
subst 20008 15875 16929 20020 20022
subst 20008 16929 7 16971 20023
subst 20008 7 3554 20013 20024
mp 19995 20007 20025
mp 19755 19994 20026
mp 89 2044 20027
intro 20028
gen 20029
mp 179 2044 20030
intro 20031
dne 20032
intro 20033
gen 20034
mp 182 19992 20035
intro 20036
spec 19164 1 2044
+ 369 5
= 20039 193
= 1 135
refl 25
law 20042
subst 20041 25 5 2044 20043
subst 3026 5 25 20044 3297
= 20039 1
+ 51 42
s 25
s 135
= 1 20049
= 20049 1
+ 42 51
+ 5 112
+ 20053 51
= 20054 1
+ 1 16933
spec 15876 17 15878
+ 1 16951
+ 5 15404
= 20059 8
refl 20058
law 20061
subst 20060 16951 16933 17351 20062
+ 20053 1
= 20064 14715
spec 22 17 14436
spec 20065 51 20066
subst 20055 20058 20056 20063 20067
subst 20055 20056 20047 20057 20068
s 42
= 1 20054
+ 42 0
s 20072
+ 20053 0
s 20074
= 20075 193
add0 42
law 20077
refl 20073
law 20079
subst 20076 20072 42 20078 20080
addS 42 0
law 20082
subst 20055 20073 20070 20081 20083
refl 20052
law 20085
subst 20071 20052 20070 20084 20086
= 20049 193
spec 12259 1 12260
refl 20048
law 20090
subst 20088 25 42 20089 20091
subst 20051 20070 20052 20087 20092
subst 20051 20052 20047 20069 20093
subst 20050 20048 20047 20094 20091
+ 15215 5
= 20096 1
+ 51 135
= 20098 302
refl 16942
law 20100
subst 20099 25 42 20089 20101
= 19835 19817
spec 6284 17 6285
spec 20103 1 20104
subst 20097 16942 20047 20102 20105
= 20039 13
refl 169
law 20108
subst 20107 168 16933 17366 20109
subst 20046 16941 20047 20106 20110
subst 20046 20047 20048 20095 20111
subst 20040 25 5 20045 20112
mp 170 20038 20113
intro 20114
mp 19166 2044 20115
intro 20116
gen 20117
mp 107 2044 20118
intro 20119
dne 20120
intro 20121
gen 20122
gen 20123
mp 176 20037 20124
intro 20125
spec 130 1 2044
+ 113 5
= 20128 18
= 6718 113
= 6717 112
imp 20130 20131
= 11954 8
= 11953 5
imp 20133 20134
all 20135
spec 40 113 2044
spec 20136 17 20137
spec 20132 5 20138
+ 6717 17
= 20140 1
+ 1 20053
+ 133 5
= 1 20143
= 20143 1
+ 17 127
+ 20146 5
= 20147 1
+ 5 12258
spec 32 112 14733
+ 17 6717
= 20151 25
refl 14715
law 20153
subst 20152 113 12258 19652 20154
+ 20146 1
+ 17 128
= 20156 20157
spec 14395 112 14396
spec 20158 1 20159
subst 20148 14715 20149 20155 20160
subst 20148 20149 20142 20150 20161
= 20143 13
spec 14862 5 14863
refl 159
law 20165
subst 20163 135 20053 20164 20166
subst 20145 20064 20142 20162 20167
subst 20144 159 20142 20168 20166
+ 12258 5
+ 19574 17
= 20171 1
+ 1 135
+ 5 133
= 20174 8
refl 20173
law 20176
subst 20175 135 20053 20164 20177
+ 19574 1
= 20179 14882
spec 22 112 14436
spec 20180 5 20181
subst 20172 20173 20142 20178 20182
= 20140 42
refl 20128
law 20185
subst 20184 113 12258 19652 20186
subst 20141 20170 20142 20183 20187
subst 20141 20142 159 20169 20188
subst 20141 159 18 2044 20189
mp 20129 20139 20190
mp 114 20127 20191
intro 20192
mp 132 2044 20193
intro 20194
gen 20195
mp 162 2044 20196
intro 20197
dne 20198
intro 20199
gen 20200
gen 20201
gen 20202
mp 167 20126 20203
intro 20204
+ 7718 1
= 20206 146
imp 20207 89
all 20208
imp 20209 89
+ 7720 1
= 20211 7718
imp 20212 89
all 20213
imp 20214 89
+ 7216 7729
+ 7718 20216
= 20217 146
spec 20213 20216 2044
+ 7262 64
+ 7720 20220
= 20221 4024
= 1 14293
refl 546
law 20224
subst 20223 546 127 2044 20225
subst 9254 127 546 20226 9393
* 14293 5
+ 7262 20228
+ 7720 20229
* 14293 1
= 20230 20231
= 1 6717
refl 113
law 20234
subst 20233 113 17 2044 20235
subst 2084 17 113 20236 2086
= 20230 1
+ 7216 7218
+ 7758 20239
+ 64 20240
* 546 113
* 14293 6717
= 1 20243
= 20243 1
+ 5 435
* 20246 12258
+ 17 583
* 20248 19574
= 20249 1
+ 64 7216
+ 7758 7218
+ 20251 20252
+ 3990 7262
+ 5073 7235
+ 20254 20255
= 20256 1
+ 7216 20252
+ 64 20258
+ 7262 20255
+ 3990 20260
= 20261 7982
+ 7262 14367
+ 5073 16392
= 20263 20264
spec 17410 7758 17411
spec 20265 7218 20266
refl 20259
law 20268
subst 20262 20258 20240 20267 20269
+ 20254 1
= 20271 19674
spec 8895 7216 8896
spec 20272 20252 20273
subst 20257 20259 20241 20270 20274
* 5 12258
* 435 12258
+ 20276 20277
* 17 19574
* 583 19574
+ 20279 20280
= 20281 1
+ 20251 20277
+ 20254 20280
= 20284 20271
= 20280 1
+ 7766 7718
+ 5081 7720
= 20288 1
+ 7758 7718
+ 5073 7720
= 20291 14367
refl 20290
law 20293
subst 20292 7718 7218 7723 20294
+ 1 7720
= 20288 20296
refl 20287
law 20298
subst 20297 7766 7758 7771 20299
subst 20289 20290 20252 20295 20300
* 583 8
+ 5081 3973
= 20302 20303
spec 7846 1 7847
spec 20304 112 20305
subst 20286 20287 20252 20301 20306
refl 20283
law 20308
subst 20285 20277 20252 20307 20309
+ 1 20280
= 20281 20311
= 20279 1
+ 59 7216
+ 69 7262
= 20315 17230
refl 20314
law 20317
subst 20316 59 64 7996 20318
spec 72 112 8416
subst 20313 20314 20251 20319 20320
refl 20278
law 20322
subst 20312 20276 20251 20321 20323
subst 20282 20283 20253 20310 20324
* 20248 1
+ 70 3973
= 20326 20327
spec 8030 435 8031
spec 20328 12258 20329
subst 20250 20278 20253 20325 20330
subst 20250 20253 20241 20275 20331
* 20246 113
* 20248 6717
= 20334 20326
refl 20333
law 20336
subst 20335 113 12258 19652 20337
* 1 6717
= 20243 20339
spec 6385 5 6386
refl 20242
law 20342
subst 20340 546 20246 20341 20343
subst 20245 20333 20247 20338 20344
subst 20245 20247 20241 20332 20345
subst 20244 20242 20241 20346 20343
+ 7758 7216
+ 64 20348
+ 7218 20349
+ 5073 7262
+ 3990 20351
+ 7235 20352
= 20353 1
+ 7218 20348
+ 64 20355
+ 7235 20351
+ 3990 20357
= 20358 7982
= 20357 1
+ 7218 7216
+ 7758 20361
+ 7235 7262
+ 5073 20363
= 20364 14367
+ 7235 1
+ 1 7235
= 20366 20367
spec 15 7218 2044
spec 20368 7216 20369
refl 20362
law 20371
subst 20365 20361 20239 20370 20372
+ 7235 14367
+ 5073 20366
= 20374 20375
+ 7256 8
+ 7256 1
+ 5 20378
= 20377 20379
all 20380
spec 34 7218 2044
spec 20381 7758 20382
spec 20376 7216 20383
subst 20360 20362 20240 20373 20384
refl 20356
law 20386
subst 20359 20355 20240 20385 20387
+ 7235 7982
+ 3990 20366
= 20389 20390
spec 20381 64 20382
spec 20391 20348 20392
subst 20354 20356 20241 20388 20393
* 546 1
+ 7216 20395
+ 7218 20396
+ 7235 20229
= 20398 20366
= 20229 1
+ 64 7758
+ 7216 20401
+ 3990 5073
+ 7262 20403
= 20404 1
+ 7216 7758
+ 64 20406
+ 7262 5073
+ 3990 20408
= 20409 7982
spec 17231 7758 17232
refl 20407
law 20412
subst 20410 20406 20348 20411 20413
spec 19675 7758 19676
subst 20405 20407 20349 20414 20415
= 20229 16392
= 20228 1
* 20246 1
* 20248 5
= 20420 1
+ 59 7766
+ 69 5081
= 20423 1
+ 64 7766
+ 3990 5081
= 20426 7982
refl 20425
law 20428
subst 20427 7766 7758 7771 20429
= 20423 8430
refl 20422
law 20432
subst 20431 59 64 7996 20433
subst 20424 20425 20401 20430 20434
spec 20328 1 20329
subst 20421 20422 20401 20435 20436
= 20228 64
refl 20395
law 20439
subst 20438 546 20246 20341 20440
subst 20418 20419 20401 20437 20441
refl 20396
law 20443
subst 20417 20395 20401 20442 20444
subst 20400 20402 20349 20416 20445
refl 20397
law 20447
subst 20399 20396 20349 20446 20448
+ 1 20229
= 20230 20450
+ 7718 20396
refl 20452
law 20453
subst 20451 7718 7218 7723 20454
subst 20238 20397 20350 20449 20455
subst 20238 20350 20241 20394 20456
subst 20238 20241 20242 20347 20457
subst 20232 113 17 20237 20458
subst 20222 546 127 20227 20459
mp 20218 20219 20460
intro 20461
mp 20215 2044 20462
intro 20463
gen 20464
mp 116 2044 20465
intro 20466
dne 20467
mp 20210 2044 20468
intro 20469
gen 20470
mp 131 2044 20471
intro 20472
dne 20473
intro 20474
intro 20475
gen 20476
gen 20477
gen 20478
gen 20479
mp 158 20205 20480
intro 20481
+ 890 1
= 20483 133
imp 20484 89
all 20485
imp 20486 89
+ 10728 1
= 20488 890
imp 20489 89
all 20490
imp 20491 89
+ 890 8
= 20493 133
spec 20490 8 2044
+ 10728 18
= 20496 12258
+ 14293 1
= 20496 20498
= 20496 1
+ 112 435
+ 5 20501
+ 1 20502
+ 546 113
+ 14293 6717
= 1 20505
= 20505 1
+ 20246 12258
+ 20248 19574
= 20509 1
+ 1 20501
+ 5 20511
spec 32 20501 14733
+ 435 12258
+ 5 20514
+ 583 19574
+ 17 20516
= 20517 25
= 20516 1
+ 1 890
+ 5 10728
= 20521 8
spec 6385 112 6386
refl 20520
law 20524
subst 20522 890 20501 20523 20525
+ 583 8
+ 5 1009
= 20527 20528
spec 6246 1 6247
spec 20529 112 20530
subst 20519 20520 20511 20526 20531
refl 20515
law 20533
subst 20518 20514 20511 20532 20534
+ 20248 1
+ 17 1009
= 20536 20537
spec 14395 435 14396
spec 20538 12258 20539
subst 20510 20515 20512 20535 20540
subst 20510 20512 20503 20513 20541
+ 20246 113
+ 20248 6717
= 20544 20536
refl 20543
law 20546
subst 20545 113 12258 19652 20547
+ 1 6717
= 20505 20549
refl 20504
law 20551
subst 20550 546 20246 20341 20552
subst 20507 20543 20508 20548 20553
subst 20507 20508 20503 20542 20554
subst 20506 20504 20503 20555 20552
+ 20501 13
+ 127 583
+ 20558 14445
= 20559 1
+ 1 20246
+ 112 20561
+ 5 20248
+ 127 20563
= 20564 1
+ 112 20246
+ 1 20566
+ 127 20248
+ 5 20568
= 20569 8
+ 127 25
= 20571 20157
spec 14874 5 14875
spec 20572 435 20573
refl 20567
law 20575
subst 20570 20566 20502 20574 20576
spec 14883 20246 14884
subst 20565 20567 20503 20577 20578
+ 435 13
+ 112 20580
+ 583 14445
+ 127 20582
= 20583 128
= 20582 1
+ 1 546
+ 5 14293
= 20587 8
refl 20586
law 20589
subst 20588 546 20246 20341 20590
spec 20529 5 20530
subst 20585 20586 20561 20591 20592
refl 20581
law 20594
subst 20584 20580 20561 20593 20595
+ 20558 1
+ 127 1009
= 20597 20598
+ 546 1
= 20600 14871
all 20601
spec 23 112 2044
spec 20602 435 20603
spec 20599 13 20604
subst 20560 20581 20562 20596 20605
subst 20560 20562 20503 20579 20606
+ 20501 8
+ 20558 18
= 20609 20597
refl 20608
law 20611
subst 20610 8 13 14675 20612
+ 1 18
= 20496 20614
refl 20493
law 20616
subst 20615 890 20501 20523 20617
subst 20500 20608 20557 20613 20618
subst 20500 20557 20503 20607 20619
subst 20500 20503 20504 20556 20620
subst 20499 113 17 20237 20621
subst 20497 546 127 20227 20622
mp 20494 20495 20623
intro 20624
mp 20492 2044 20625
intro 20626
gen 20627
mp 116 2044 20628
intro 20629
dne 20630
mp 20487 2044 20631
intro 20632
gen 20633
mp 131 2044 20634
intro 20635
dne 20636
intro 20637
intro 20638
gen 20639
gen 20640
gen 20641
gen 20642
mp 145 20482 20643
intro 20644
= 6719 17
spec 19079 8 2044
+ 435 18
= 20648 1
= 20648 13
= 1 11953
subst 20651 6717 112 2044 12082
subst 3344 112 6717 20652 3346
+ 1 19574
+ 11953 5
= 1 20655
= 20655 1
+ 12255 5
= 20658 1
+ 5 9369
spec 32 127 14733
+ 17 546
= 20662 25
spec 8875 1 8876
refl 14882
law 20665
subst 20663 128 9369 20664 20666
+ 12255 1
+ 17 2190
= 20668 20669
spec 14395 127 14396
spec 20670 1 20671
subst 20659 14882 20660 20667 20672
subst 20659 20660 20654 20661 20673
= 20655 13
spec 8875 5 8876
refl 6718
law 20677
subst 20675 6717 19574 20676 20678
subst 20657 20179 20654 20674 20679
subst 20656 6718 20654 20680 20678
+ 127 13
+ 435 14445
= 20683 1
+ 5 11953
= 20685 8
refl 20549
law 20687
subst 20686 6717 19574 20676 20688
all 20529
spec 34 127 2044
spec 20690 1 20691
spec 14873 5 20692
subst 20684 20549 20654 20689 20693
= 20648 2190
refl 6719
law 20696
subst 20695 8 13 14675 20697
subst 20649 20682 20654 20694 20698
subst 20649 20654 6718 20681 20699
subst 20650 6717 112 20653 20700
subst 20649 113 17 20237 20701
mp 20646 20647 20702
intro 20703
mp 19081 2044 20704
intro 20705
gen 20706
mp 116 2044 20707
intro 20708
dne 20709
mp 13973 2044 20710
intro 20711
gen 20712
mp 116 2044 20713
intro 20714
dne 20715
intro 20716
intro 20717
gen 20718
gen 20719
gen 20720
mp 126 20645 20721
intro 20722
= 3554 1
spec 106 0 2044
= 3556 1
subst 20726 5 1 2044 3814
mp 20724 20725 20727
intro 20728
intro 20729
gen 20730
gen 20731
mp 111 20723 20732
intro 20733
= 16977 193
spec 100 51 2044
= 1 6
subst 20737 193 302 16996 19972
subst 16981 302 193 20738 16979
mp 20735 20736 20739
intro 20740
gen 20741
mp 103 20734 20742
intro 20743
spec 95 1 2044
spec 3 1 2044
mp 3 20745 20746
intro 20747
gen 20748
mp 98 20744 20749
intro 20750
= 16982 1
spec 90 0 2044
mp 20752 20753 16986
intro 20754
gen 20755
mp 93 20751 20756
intro 20757
* 69 193
* 17 221
= 20759 20760
imp 84 20761
all 20762
* 1 0
* 5 20764
= 1281 20765
ind 84
* 69 0
= 20768 1
* 5 0
* 17 0
= 20771 70
= 1 20770
mul0 1
law 20774
refl 20764
law 20776
subst 20773 20764 0 20775 20777
refl 20770
law 20779
subst 20772 0 20764 20778 20780
= 1 20771
mul0 5
law 20783
subst 20782 20770 0 20784 20780
subst 3877 20770 20765 20781 20785
mul0 59
law 20787
subst 20769 0 20765 20786 20788
mp 20766 20767 20789
* 419 6
= 20791 1
+ 82 69
* 419 5
+ 20794 419
= 20795 1
+ 83 69
+ 17651 419
= 20798 1
+ 59 5
* 17 20800
+ 69 17
* 112 20802
= 20803 324
= 1 19548
mulS 5 1
law 20806
refl 221
law 20808
subst 20805 221 20800 20807 20809
refl 20801
law 20811
subst 20804 20800 221 20810 20812
= 1 20803
+ 69 1
* 112 20815
+ 17651 324
= 20816 20817
spec 15274 59 15275
spec 20818 5 20819
subst 20814 20801 20797 20820 20812
subst 20799 20801 20760 20813 20821
= 20795 16738
refl 20793
law 20824
subst 20823 82 83 2044 20825
subst 20796 20797 20760 20822 20826
mulS 69 1
law 20828
subst 20792 20793 20760 20827 20829
intro 20830
gen 20831
mp 20763 20790 20832
gen 20833
gen 20834
mp 87 20758 20835
intro 20836
* 5320 5
= 20838 1
* 1 18
* 5 5320
= 20841 1
+ 7993 64
+ 7216 3990
= 20844 1
+ 70 64
+ 148 3990
+ 148 1
= 20847 20848
spec 66 1 2044
spec 65 5 20850
refl 20846
law 20852
subst 20849 64 59 20851 20853
= 20844 19628
spec 65 17 20850
refl 20843
law 20857
subst 20855 7993 70 20856 20858
subst 20845 20846 77 20854 20859
* 5 113
+ 7216 59
= 20861 20862
spec 73 17 14535
spec 20863 5 20864
subst 20842 20843 77 20860 20865
* 5320 1
* 1 5320
= 20867 20868
spec 66 18 2044
spec 20869 1 20870
subst 20839 20840 77 20866 20871
gen 20872
gen 20873
gen 20874
mp 81 20837 20875
intro 20876
* 17 19753
+ 69 220
= 20878 20879
imp 72 20880
all 20881
* 5 16982
+ 59 20770
= 20883 20884
ind 72
* 17 3554
= 20887 1
= 69 1
+ 59 0
+ 69 0
= 20891 20815
refl 20890
law 20893
subst 20892 0 20770 20785 20894
= 1 20891
add0 59
law 20897
subst 20896 20890 59 20898 20894
subst 20889 20890 20884 20895 20899
= 20887 70
refl 20883
law 20902
subst 20901 16982 1 16986 20903
subst 20888 59 20884 20900 20904
mp 20885 20886 20905
* 112 19768
= 20907 1
* 17 9
* 112 19766
= 20910 1
+ 68 17
* 112 18
+ 20913 112
= 20914 1
+ 71 17
+ 419 148
+ 20917 112
= 20918 1
+ 70 17
+ 69 20920
+ 148 112
+ 419 20922
+ 419 1
= 20923 20924
mulS 17 1
law 20926
subst 19468 220 20920 20927 19470
refl 20921
law 20929
subst 20925 20920 220 20928 20930
+ 20917 1
+ 419 20848
= 20932 20933
+ 9069 5
+ 20935 1
+ 9069 8
= 20936 20937
all 20938
spec 23 69 2044
spec 20939 70 20940
spec 20934 17 20941
subst 20919 20921 20879 20931 20942
= 20914 12258
refl 20912
law 20945
subst 20944 68 71 2044 20946
subst 20915 20916 20879 20943 20947
mulS 17 8
law 20949
subst 20911 20912 20879 20948 20950
= 20907 324
refl 20878
law 20953
subst 20952 19753 9 19771 20954
subst 20908 20909 20879 20951 20955
intro 20956
gen 20957
mp 20882 20906 20958
gen 20959
gen 20960
mp 75 20877 20961
intro 20962
= 221 18512
imp 65 20964
all 20965
= 20764 48
ind 65
= 20770 1
* 0 5
= 1 20970
spec 49 1 2044
refl 48
law 20973
subst 20971 48 0 20972 20974
subst 20969 0 48 20975 20775
mp 20967 20968 20976
= 19548 1
= 20802 1
+ 64 5
= 1 11431
spec 62 1 2044
spec 61 5 20982
refl 18512
law 20984
subst 20981 18512 20980 20983 20985
= 20802 42
refl 20800
law 20988
subst 20987 59 64 2044 20989
subst 20979 20980 18512 20986 20990
subst 20978 20800 18512 20991 20807
intro 20992
gen 20993
mp 20966 20977 20994
gen 20995
mp 67 20963 20996
intro 20997
* 6 193
+ 221 193
= 20999 21000
imp 61 21001
all 21002
+ 20764 0
= 18635 21004
ind 61
= 18639 1
+ 20770 0
= 1 21008
add0 20764
law 21010
refl 21004
law 21012
subst 21009 21004 20764 21011 21013
subst 3877 20764 21004 21014 20778
subst 21007 0 21004 21015 18643
mp 21005 21006 21016
* 168 6
= 21018 1
+ 267 168
= 21020 1
+ 60 6
+ 69 5
+ 21023 168
= 21024 1
+ 60 5
s 21026
+ 21023 17
s 21028
= 21029 1
+ 20800 1
s 21031
+ 20802 5
s 21033
= 21034 1
+ 20800 193
+ 20802 6
= 21037 19996
refl 21036
law 21039
subst 21038 20800 221 20810 21040
= 1 21037
addS 20800 1
law 21043
subst 21042 21036 21032 21044 21040
subst 21035 21036 21000 21041 21045
= 21029 193
+ 21023 1
+ 20815 5
= 21048 21049
+ 516 1
+ 20924 5
= 21051 21052
all 21053
spec 29 59 2044
spec 21054 1 21055
spec 21050 5 21056
refl 21027
law 21058
subst 21047 21026 21031 21057 21059
subst 21030 21032 21000 21046 21060
addS 60 5
law 21062
subst 21025 21027 21000 21061 21063
= 21020 20000
subst 21065 58 60 2044 18763
subst 21021 21022 21000 21064 21066
mulS 6 1
law 21068
subst 21019 18761 21000 21067 21069
intro 21070
gen 21071
mp 21003 21017 21072
gen 21073
mp 63 20998 21074
intro 21075
* 51 193
= 21077 193
imp 56 21078
all 21079
* 51 0
= 21081 0
ind 56
mul0 51
law 21084
mp 21082 21083 21085
* 51 6
= 21087 1
+ 55 51
+ 233 51
= 21090 1
+ 55 0
s 21092
+ 233 0
s 21094
= 21095 1
s 55
= 234 193
refl 21097
law 21099
subst 21098 55 1 2044 21100
= 21095 193
add0 55
law 21103
refl 21093
law 21105
subst 21102 21092 55 21104 21106
subst 21096 21097 193 21101 21107
addS 55 0
law 21109
subst 21091 21093 193 21108 21110
mulS 51 1
law 21112
subst 21088 21089 193 21111 21113
intro 21114
gen 21115
mp 21080 21086 21116
mp 57 21076 21117
intro 21118
= 3819 1
+ 20764 1
+ 20770 5
= 21122 1
= 21122 13
refl 21121
law 21125
subst 21124 20764 0 20775 21126
subst 21123 2 1 20746 21127
mulS 1 0
law 21129
subst 21120 21121 1 21128 21130
gen 21131
mp 54 21119 21132
intro 21133
* 0 193
= 21135 0
imp 49 21136
all 21137
* 0 0
= 21139 0
ind 49
mul0 0
law 21142
mp 21140 21141 21143
* 0 6
= 21145 1
+ 48 0
+ 20970 0
= 21148 1
add0 48
law 21150
subst 21149 48 0 2044 21151
mulS 0 1
law 21153
subst 21146 21147 0 21152 21154
intro 21155
gen 21156
mp 21138 21144 21157
mp 50 21134 21158
intro 21159
= 113 25
imp 21161 2056
= 128 8
imp 21163 19481
all 21164
spec 40 17 2044
spec 21165 5 21166
spec 21162 1 21167
= 135 1
= 20053 1
spec 14 5 16978
subst 21170 13 8 21171 2044
subst 21169 42 8 21172 20089
mp 36 21168 21173
intro 21174
gen 21175
gen 21176
gen 21177
mp 47 21160 21178
intro 21179
+ 17 193
= 21181 19753
imp 21182 37
imp 38 21183
all 21184
= 3554 16982
imp 21186 104
ind 38
subst 20726 16982 1 16986 2044
subst 3139 3554 1 21189 20012
intro 21190
mp 21187 21188 21191
= 20048 9
inj 25 8
law 21194
+ 112 6
= 21196 1
subst 21197 19753 9 19771 2044
= 1 21196
addS 17 1
law 21200
refl 21181
law 21202
subst 21199 21181 20048 21201 21203
subst 20051 21181 9 21198 21204
mp 21193 21195 21205
mp 36 2044 21206
intro 21207
intro 21208
gen 21209
mp 21185 21192 21210
gen 21211
gen 21212
mp 41 21180 21213
intro 21214
+ 112 18
= 21216 1
+ 5320 5
= 21218 1
+ 14445 1
+ 17 112
+ 21221 1
= 21222 15134
spec 14395 17 14396
spec 21223 1 21224
= 21218 13
spec 12259 5 12260
refl 19
law 21228
subst 21226 18 14445 21227 21229
subst 21219 21220 31 21225 21230
= 1 21218
+ 5320 1
= 21233 15133
spec 6721 5 6722
spec 21234 1 21235
subst 21232 19 20 21236 21229
subst 21217 19 31 21231 21237
gen 21238
gen 21239
gen 21240
mp 35 21215 21241
intro 21242
+ 17 13
+ 135 17
= 1 21245
spec 6721 1 6722
spec 14394 5 21247
refl 26
law 21249
subst 21246 26 21244 21248 21250
= 21216 113
refl 20
law 21253
subst 21252 8 13 14675 21254
subst 21217 21244 26 21251 21255
subst 21219 20 26 21256 21236
gen 21257
gen 21258
gen 21259
mp 30 21243 21260
intro 21261
+ 18 193
+ 17 19753
= 21263 21264
imp 21 21265
all 21266
+ 8 0
+ 5 16982
= 21268 21269
ind 21
+ 18 0
= 21272 1
= 18 25
= 1 3554
refl 16982
law 21276
subst 21275 16982 1 16986 21277
subst 21274 1 16982 21278 3360
add0 8
law 21280
subst 21273 8 21269 21279 21281
mp 21270 21271 21282
+ 5320 6
= 21284 1
s 19
s 21218
= 21287 1
s 20
s 21216
= 21290 1
+ 17 9
+ 112 19766
= 21293 113
refl 21292
law 21295
subst 21294 9 19753 19774 21296
= 1 21293
addS 17 8
law 21299
subst 21298 21292 21289 21300 21296
subst 21291 21292 21264 21297 21301
= 21287 193
refl 21286
law 21304
subst 21303 19 20 2044 21305
subst 21288 21289 21264 21302 21306
addS 18 1
law 21308
subst 21285 21286 21264 21307 21309
intro 21310
gen 21311
mp 21267 21283 21312
gen 21313
gen 21314
mp 24 21262 21315
intro 21316
= 19753 16924
imp 14 21318
all 21319
= 16982 2
ind 14
= 1 10399
refl 2
law 21324
subst 21323 2 1 20746 21325
subst 20724 1 2 21326 16986
mp 21321 21322 21327
s 13
= 1 16927
spec 11 1 2044
spec 10 5 21331
subst 21330 16924 21329 21332 16998
= 19766 193
refl 9
law 21335
subst 21334 8 13 2044 21336
subst 19767 21329 16924 21333 21337
subst 20008 9 16924 21338 19771
intro 21339
gen 21340
mp 21320 21328 21341
gen 21342
mp 16 21317 21343
intro 21344
+ 6 193
s 19753
= 21346 21347
imp 10 21348
all 21349
+ 193 0
= 21351 16983
ind 10
+ 6 0
= 21354 1
subst 19950 1 16982 21278 19972
add0 193
law 21357
subst 21355 193 16983 21356 21358
mp 21352 21353 21359
+ 168 6
= 21361 1
s 7
s 16930
= 21364 1
s 9
s 19766
= 21367 193
refl 21366
law 21369
subst 21368 9 19753 19774 21370
= 21364 193
refl 21363
law 21373
subst 21372 7 9 2044 21374
subst 21365 21366 21347 21371 21375
addS 6 1
law 21377
subst 21362 21363 21347 21376 21378
intro 21379
gen 21380
mp 21350 21360 21381
gen 21382
mp 12 21345 21383
intro 21384
+ 0 193
= 21386 193
imp 3 21387
all 21388
+ 0 0
= 21390 0
ind 3
mp 21391 21392 3456
+ 0 6
= 21394 1
s 2
s 10399
= 21397 193
refl 21396
law 21399
subst 21398 2 1 2044 21400
addS 0 1
law 21402
subst 21395 21396 193 21401 21403
intro 21404
gen 21405
mp 21389 21393 21406
mp 4 21385 21407"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ n0) + n1) = 0) → False)) → False) → ((Nat.succ 0) = 0)) → ((((∀ n1 : Nat, (((0 + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((0 + n1) = n0) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = 0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n3 * n4) * (Nat.succ 0)) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (0 = 0)) → ((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n1 + n2) = n0) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * 0) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ n0) + n1) = 0)) → ((Nat.succ 0) = 0)) ∧ ((∃ n1 : Nat, ((0 + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((0 + n1) = n0) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = 0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (((n3 * n4) * (Nat.succ 0)) = n2)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (0 = 0)) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n1 + n2) = n0) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * 0) = n3)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3)))))))))) :=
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
