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
+ 14 2
= 188 0
imp 189 10
all 190
imp 191 10
* 24 4
s 193
= 32 194
imp 195 10
all 196
imp 197 10
* 2 194
+ 199 6
= 101 200
imp 201 10
all 202
imp 203 10
imp 204 10
imp 198 205
imp 206 10
= 179 14
imp 208 10
all 209
imp 210 10
imp 207 211
imp 192 212
all 213
all 214
imp 187 215
imp 159 216
imp 141 217
all 218
all 219
all 220
all 221
all 222
= 32 14
imp 224 10
all 225
imp 226 10
s 143
+ 228 2
* 31 101
s 230
= 229 231
imp 232 10
all 233
imp 234 10
* 2 231
+ 236 143
= 26 237
imp 238 10
all 239
imp 240 10
imp 241 10
imp 235 242
imp 243 10
imp 244 10
= 144 231
imp 246 10
all 247
imp 248 10
+ 236 142
= 26 250
imp 251 10
all 252
imp 253 10
imp 254 10
imp 249 255
imp 256 10
imp 245 257
imp 227 258
all 259
= 2 6
= 32 0
imp 262 10
all 263
imp 264 10
* 31 33
s 266
= 229 267
imp 268 10
all 269
imp 270 10
* 2 267
+ 272 143
= 40 273
imp 274 10
all 275
imp 276 10
imp 277 10
imp 271 278
imp 279 10
imp 265 280
all 281
imp 261 282
imp 282 261
imp 284 10
imp 283 285
imp 286 10
= 2 142
= 144 267
imp 289 10
all 290
imp 291 10
+ 272 142
= 40 293
imp 294 10
all 295
imp 296 10
imp 297 10
imp 292 298
imp 299 10
imp 265 300
all 301
imp 288 302
imp 302 288
imp 304 10
imp 303 305
imp 306 10
imp 307 10
imp 287 308
imp 309 10
imp 207 310
imp 192 311
all 312
all 313
imp 260 314
imp 187 315
imp 159 316
imp 141 317
all 318
all 319
all 320
all 321
all 322
v n11
* 1 324
s 325
= 25 326
imp 327 10
all 328
imp 329 10
v n12
* 2 326
+ 332 14
= 331 333
imp 334 10
all 335
imp 336 10
imp 337 10
imp 330 338
imp 339 10
v n9
* 1 341
s 342
= 32 343
imp 344 10
all 345
imp 346 10
v n10
* 2 343
+ 349 6
= 348 350
imp 351 10
all 352
imp 353 10
imp 354 10
imp 347 355
imp 356 10
* 120 341
s 358
= 119 359
imp 360 10
all 361
imp 362 10
* 2 359
+ 364 117
= 348 365
imp 366 10
all 367
imp 368 10
imp 369 10
imp 363 370
imp 371 10
imp 357 372
imp 340 373
imp 85 374
all 375
all 376
all 377
* 143 26
s 379
= 144 380
imp 381 10
all 382
imp 383 10
* 2 380
+ 385 142
= 33 386
imp 387 10
all 388
imp 389 10
imp 390 10
imp 384 391
imp 392 10
= 32 87
imp 394 10
all 395
imp 396 10
+ 92 6
= 40 398
imp 399 10
all 400
imp 401 10
imp 402 10
imp 397 403
imp 404 10
imp 405 180
imp 340 406
imp 85 407
all 408
all 409
all 410
+ 0 2
= 412 4
imp 413 10
all 414
imp 415 10
= 25 343
imp 417 10
all 418
imp 419 10
+ 349 14
= 348 421
imp 422 10
all 423
imp 424 10
imp 425 10
imp 420 426
imp 427 10
imp 116 208
imp 428 429
imp 416 430
all 431
all 432
all 433
imp 411 434
imp 159 435
imp 393 436
imp 141 437
imp 378 438
all 439
all 440
all 441
all 442
all 443
all 444
all 445
all 446
all 447
imp 448 10
imp 323 449
imp 450 10
imp 451 10
imp 223 452
imp 453 10
imp 454 10
imp 81 455
imp 456 10"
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
= 665 690
imp 717 89
all 718
imp 719 89
v n11
* 246 721
s 722
= 169 723
imp 724 89
all 725
imp 726 89
v n12
* 1 723
+ 729 17
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
v n9
* 246 738
s 739
= 7 740
imp 741 89
all 742
imp 743 89
v n10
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
s 246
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
= 224 225
imp 780 89
all 781
imp 782 89
* 223 690
s 784
= 665 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 112
= 738 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
* 223 586
s 799
= 169 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 17
= 593 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
s 223
* 814 586
s 815
= 7 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 5
= 593 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
= 1 755
imp 829 830
imp 813 831
imp 798 832
imp 783 833
imp 779 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
= 665 127
imp 845 89
all 846
imp 847 89
* 246 593
s 849
= 169 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 17
= 690 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
= 7 473
imp 864 89
all 865
imp 866 89
* 1 473
+ 868 5
= 586 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 758 225
s 877
= 757 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 755
= 586 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
imp 876 891
imp 863 892
imp 848 893
all 894
all 895
all 896
* 51 17
s 898
= 341 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 0
= 112 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
= 169 112
imp 913 89
all 914
imp 915 89
= 8 51
imp 917 89
all 918
imp 919 89
imp 602 920
imp 916 921
all 922
all 923
= 225 643
imp 925 89
all 926
imp 927 89
imp 928 89
imp 641 929
imp 930 89
imp 931 204
imp 468 932
all 933
all 934
imp 924 935
imp 912 936
imp 897 937
all 938
all 939
all 940
all 941
all 942
s 51
+ 944 1
* 6 225
s 946
= 945 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 51
= 586 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
imp 960 89
= 341 947
imp 962 89
all 963
imp 964 89
+ 952 0
= 586 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
imp 961 973
imp 219 974
all 975
= 1 5
* 6 593
s 978
= 945 979
imp 980 89
all 981
imp 982 89
* 1 979
+ 984 51
= 690 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 983 990
imp 991 89
imp 512 992
all 993
imp 977 994
imp 994 977
imp 996 89
imp 995 997
imp 998 89
= 341 979
imp 1000 89
all 1001
imp 1002 89
+ 984 0
= 690 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 512 1011
all 1012
imp 191 1013
imp 1013 191
imp 1015 89
imp 1014 1016
imp 1017 89
imp 1018 89
imp 999 1019
imp 1020 89
imp 931 1021
imp 468 1022
all 1023
all 1024
imp 976 1025
imp 924 1026
imp 912 1027
imp 897 1028
all 1029
all 1030
all 1031
all 1032
all 1033
imp 848 775
all 1035
all 1036
all 1037
* 51 586
s 1039
= 341 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 0
= 593 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
= 7 850
imp 1054 89
all 1055
imp 1056 89
+ 855 5
= 690 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
imp 1065 917
imp 737 1066
imp 848 1067
all 1068
all 1069
all 1070
= 113 127
imp 1072 89
all 1073
imp 1074 89
= 169 740
imp 1076 89
all 1077
imp 1078 89
+ 746 17
= 745 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1079 1085
imp 1086 89
imp 876 201
imp 1087 1088
imp 1075 1089
all 1090
all 1091
all 1092
imp 1071 1093
imp 912 1094
imp 1053 1095
imp 897 1096
imp 1038 1097
all 1098
all 1099
all 1100
all 1101
all 1102
all 1103
all 1104
all 1105
all 1106
imp 1107 89
imp 1034 1108
imp 1109 89
imp 1110 89
imp 943 1111
imp 1112 89
hyp
mp 716 1114 1114
s 168
* 1116 127
s 1117
= 7 1118
imp 1119 89
all 1120
imp 1121 89
* 1 1118
+ 1123 5
= 225 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
= 8 168
imp 1132 89
all 1133
imp 1134 89
imp 1131 1135
imp 916 1136
all 1137
imp 934 1138
all 1139
= 2 17
imp 1141 89
all 1142
imp 1143 89
* 51 112
s 1145
= 7 1146
imp 1147 89
all 1148
imp 1149 89
* 1 1146
+ 1151 5
= 127 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1150 1157
imp 1158 89
= 8 0
imp 1160 89
all 1161
imp 1162 89
imp 1159 1163
imp 1144 1164
all 1165
ind 934
spec 110 1 1114
spec 109 0 1168
= 341 1146
imp 1170 89
all 1171
imp 1172 89
+ 1151 0
= 127 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1173 1179
imp 1180 89
* 51 127
s 1182
= 169 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 17
= 225 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
= 7 1183
imp 1197 89
all 1198
imp 1199 89
+ 1188 5
= 225 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1200 1206
imp 1207 89
imp 1208 104
imp 1196 1209
* 51 225
s 1211
= 169 1212
imp 1213 89
all 1214
imp 1215 89
* 1 1212
+ 1217 17
= 586 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1216 1223
imp 1224 89
= 7 1212
imp 1226 89
all 1227
imp 1228 89
+ 1217 5
= 586 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1229 1235
imp 1236 89
imp 1237 104
imp 1225 1238
all 1239
* 246 586
s 1241
= 169 1242
imp 1243 89
all 1244
imp 1245 89
* 1 1242
+ 1247 17
= 593 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 1246 1253
imp 1254 89
= 7 1242
imp 1256 89
all 1257
imp 1258 89
+ 1247 5
= 593 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 1267 104
imp 1255 1268
all 1269
all 1270
= 690 314
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 312 1276
imp 1277 89
= 690 326
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 325 1283
imp 1284 89
imp 1285 104
imp 1278 1286
all 1287
all 1288
all 1289
spec 339 112 1114
spec 1290 17 1291
spec 1271 0 1292
spec 1240 1 1293
spec 1210 0 1294
mp 1159 1295 1114
mp 1181 1296 1114
mp 191 1169 1297
intro 1298
intro 1299
gen 1300
mp 1166 1167 1301
imp 1065 89
all 1303
* 168 690
s 1305
= 7 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 5
= 738 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
= 745 285
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 283 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
all 1332
spec 368 586 1114
spec 1333 225 1334
spec 1322 5 1335
= 25 246
imp 1337 89
all 1338
imp 1339 89
= 7 800
imp 1341 89
all 1342
imp 1343 89
+ 805 5
= 593 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1344 1350
imp 1351 89
imp 1352 89
all 1353
imp 699 89
all 1355
imp 1356 89
= 738 285
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 283 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
all 1367
spec 368 225 1114
spec 1368 127 1369
spec 1357 17 1370
= 113 223
imp 1372 89
all 1373
imp 1374 89
= 17 13
= 8 226
imp 1377 89
all 1378
imp 1379 89
= 1 112
refl 17
law 1382
subst 1381 17 13 1114 1383
+ 17 112
+ 1385 1
= 1386 5
imp 1387 89
all 1388
imp 1389 89
+ 112 51
+ 127 51
= 1392 1
+ 51 112
= 1 223
= 223 1
+ 1 127
= 128 1397
spec 15 112 1114
spec 1398 51 1399
= 1 1392
+ 112 0
s 1402
+ 127 0
s 1404
= 1405 193
add0 112
law 1407
refl 1403
law 1409
subst 1406 1402 112 1408 1410
addS 112 0
law 1412
subst 1393 1403 246 1411 1413
refl 1391
law 1415
subst 1401 1391 246 1414 1416
subst 1396 1391 1394 1400 1417
refl 246
law 1419
subst 1395 246 1394 1418 1420
subst 1393 1394 246 1421 1400
= 25 51
imp 1423 89
all 1424
imp 1425 89
= 25 225
imp 1427 89
all 1428
imp 1429 89
= 1386 549
imp 1431 89
all 1432
imp 1433 89
imp 121 1434
imp 1430 1435
= 113 586
imp 1437 89
all 1438
imp 1439 89
+ 112 17
+ 1441 1
+ 586 5
= 1442 1443
imp 1444 89
all 1445
imp 1446 89
imp 108 1447
imp 1440 1448
all 1449
spec 144 1 1114
spec 143 112 1451
spec 1450 5 1452
spec 1436 51 1453
= 128 225
imp 1455 89
all 1456
imp 1457 89
+ 225 1
= 1459 586
imp 1460 89
all 1461
imp 1462 89
* 226 593
s 1464
= 7 1465
imp 1466 89
all 1467
imp 1468 89
* 1 1465
+ 1470 5
= 690 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1469 1476
imp 1477 89
= 8 225
imp 1479 89
all 1480
imp 1481 89
imp 1478 1482
imp 1463 1483
spec 1484 1 1114
= 128 223
imp 1486 89
all 1487
imp 1488 89
= 1459 226
imp 1490 89
all 1491
imp 1492 89
+ 226 1
= 1494 5
imp 1495 89
all 1496
imp 1497 89
= 1459 5
imp 1499 89
all 1500
imp 1501 89
imp 1498 1502
imp 1493 1503
+ 586 1
= 1505 17
imp 1506 89
all 1507
imp 1508 89
= 1505 5
imp 1510 89
all 1511
imp 1512 89
imp 108 1513
imp 1509 1514
all 1515
spec 125 112 1114
spec 1516 246 1517
spec 1504 127 1518
spec 102 112 1114
mp 1489 1519 1520
mp 783 1521 1114
mp 1458 1485 1522
mp 1352 1523 1114
mp 457 1454 1524
= 169 785
imp 1526 89
all 1527
imp 1528 89
+ 790 17
= 738 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1529 1535
imp 1536 89
= 1494 586
imp 1538 89
all 1539
imp 1540 89
* 226 738
s 1542
= 7 1543
imp 1544 89
all 1545
imp 1546 89
* 1 1543
+ 1548 5
= 745 1549
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1547 1554
imp 1555 89
imp 1556 920
imp 1541 1557
= 169 593
imp 1559 89
all 1560
imp 1561 89
* 168 745
s 1563
= 7 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 5
= 721 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
imp 1577 920
imp 1562 1578
all 1579
spec 1580 112 1114
spec 1558 5 1581
mp 783 1582 1114
mp 1537 1583 1114
mp 1426 1525 1584
subst 1390 1391 246 1422 1585
subst 1380 13 17 1384 1586
intro 1587
= 665 816
imp 1589 89
all 1590
imp 1591 89
+ 821 112
= 593 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
= 665 738
imp 1601 89
all 1602
imp 1603 89
* 246 728
s 1605
= 169 1606
imp 1607 89
all 1608
imp 1609 89
v n13
* 1 1606
+ 1612 17
= 1611 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1610 1618
imp 1619 89
* 246 745
s 1621
= 7 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 5
= 721 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
* 758 745
s 1636
= 757 1637
imp 1638 89
all 1639
imp 1640 89
* 1 1637
+ 1642 755
= 721 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1641 1648
imp 1649 89
imp 1635 1650
imp 1620 1651
imp 1604 1652
all 1653
all 1654
all 1655
= 665 1543
imp 1657 89
all 1658
imp 1659 89
+ 1548 112
= 745 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1660 1666
imp 1667 89
= 169 1465
imp 1669 89
all 1670
imp 1671 89
+ 1470 17
= 690 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1672 1678
imp 1679 89
s 226
* 1681 593
s 1682
= 7 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 5
= 690 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 830
imp 1680 1697
imp 1668 1698
imp 1541 1699
imp 1656 1700
= 665 745
imp 1702 89
all 1703
imp 1704 89
* 246 1611
s 1706
= 169 1707
imp 1708 89
all 1709
imp 1710 89
v n14
* 1 1707
+ 1713 17
= 1712 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1711 1719
imp 1720 89
= 7 723
imp 1722 89
all 1723
imp 1724 89
+ 729 5
= 728 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1725 1731
imp 1732 89
* 758 721
s 1734
= 757 1735
imp 1736 89
all 1737
imp 1738 89
* 1 1735
+ 1740 755
= 728 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1739 1746
imp 1747 89
imp 1733 1748
imp 1721 1749
imp 1705 1750
all 1751
all 1752
all 1753
s 586
+ 1755 1
= 1756 593
imp 1757 89
all 1758
imp 1759 89
* 1755 745
s 1761
= 224 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 127
= 721 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
* 1755 690
s 1776
= 169 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 17
= 738 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
s 1755
* 1791 690
s 1792
= 7 1793
imp 1794 89
all 1795
imp 1796 89
* 1 1793
+ 1798 5
= 738 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1797 1804
imp 1805 89
+ 5 112
= 1 1807
imp 1806 1808
imp 1790 1809
imp 1775 1810
imp 1760 1811
imp 1754 1812
all 1813
= 665 721
imp 1815 89
all 1816
imp 1817 89
* 246 1712
s 1819
= 169 1820
imp 1821 89
all 1822
imp 1823 89
v n15
* 1 1820
+ 1826 17
= 1825 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1824 1832
imp 1833 89
= 7 1606
imp 1835 89
all 1836
imp 1837 89
+ 1612 5
= 1611 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
* 758 728
s 1847
= 757 1848
imp 1849 89
all 1850
imp 1851 89
* 1 1848
+ 1853 755
= 1611 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1852 1859
imp 1860 89
imp 1846 1861
imp 1834 1862
imp 1818 1863
all 1864
all 1865
all 1866
s 593
+ 1868 1
= 1869 690
imp 1870 89
all 1871
imp 1872 89
* 1868 721
s 1874
= 665 1875
imp 1876 89
all 1877
imp 1878 89
* 1 1875
+ 1880 112
= 728 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1879 1886
imp 1887 89
* 1868 738
s 1889
= 169 1890
imp 1891 89
all 1892
imp 1893 89
* 1 1890
+ 1895 17
= 745 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1894 1901
imp 1902 89
s 1868
* 1904 738
s 1905
= 7 1906
imp 1907 89
all 1908
imp 1909 89
* 1 1906
+ 1911 5
= 745 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1910 1917
imp 1918 89
imp 1919 830
imp 1903 1920
imp 1888 1921
imp 1873 1922
imp 1867 1923
all 1924
all 1925
= 665 728
imp 1927 89
all 1928
imp 1929 89
* 246 1825
s 1931
= 169 1932
imp 1933 89
all 1934
imp 1935 89
v n16
* 1 1932
+ 1938 17
= 1937 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1936 1944
imp 1945 89
= 7 1707
imp 1947 89
all 1948
imp 1949 89
+ 1713 5
= 1712 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
* 758 1611
s 1959
= 757 1960
imp 1961 89
all 1962
imp 1963 89
* 1 1960
+ 1965 755
= 1712 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1964 1971
imp 1972 89
imp 1958 1973
imp 1946 1974
imp 1930 1975
all 1976
all 1977
all 1978
= 224 738
imp 1980 89
all 1981
imp 1982 89
* 223 728
s 1984
= 665 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 112
= 1611 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
* 223 745
s 1999
= 169 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 17
= 721 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
* 814 745
s 2014
= 7 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 5
= 721 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 2028 830
imp 2013 2029
imp 1998 2030
imp 1983 2031
imp 1979 2032
all 2033
all 2034
all 2035
* 246 1937
s 2037
= 169 2038
imp 2039 89
all 2040
imp 2041 89
v n17
* 1 2038
+ 2044 17
= 2043 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2042 2050
imp 2051 89
= 7 1820
imp 2053 89
all 2054
imp 2055 89
+ 1826 5
= 1825 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2056 2062
imp 2063 89
* 758 1712
s 2065
= 757 2066
imp 2067 89
all 2068
imp 2069 89
* 1 2066
+ 2071 755
= 1825 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2070 2077
imp 2078 89
imp 2064 2079
imp 2052 2080
imp 720 2081
all 2082
all 2083
all 2084
* 223 1611
s 2086
= 665 2087
imp 2088 89
all 2089
imp 2090 89
* 1 2087
+ 2092 112
= 1712 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2091 2098
imp 2099 89
* 223 721
s 2101
= 169 2102
imp 2103 89
all 2104
imp 2105 89
* 1 2102
+ 2107 17
= 728 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2106 2113
imp 2114 89
* 814 721
s 2116
= 7 2117
imp 2118 89
all 2119
imp 2120 89
* 1 2117
+ 2122 5
= 728 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2121 2128
imp 2129 89
imp 2130 830
imp 2115 2131
imp 2100 2132
imp 783 2133
imp 2085 2134
all 2135
all 2136
all 2137
all 2138
* 246 2043
s 2140
= 169 2141
imp 2142 89
all 2143
imp 2144 89
v n18
* 1 2141
+ 2147 17
= 2146 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2145 2153
imp 2154 89
= 1937 747
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 744 2160
imp 2161 89
= 1937 766
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 764 2167
imp 2168 89
imp 2162 2169
imp 2155 2170
imp 720 2171
all 2172
all 2173
all 2174
* 223 1712
s 2176
= 665 2177
imp 2178 89
all 2179
imp 2180 89
* 1 2177
+ 2182 112
= 1825 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2181 2188
imp 2189 89
= 1611 806
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 804 2195
imp 2196 89
= 1611 822
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 820 2202
imp 2203 89
imp 2204 830
imp 2197 2205
imp 2190 2206
imp 783 2207
imp 2175 2208
all 2209
all 2210
all 2211
all 2212
all 2213
* 246 2146
s 2215
= 169 2216
imp 2217 89
all 2218
imp 2219 89
v n19
* 1 2216
+ 2222 17
= 2221 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2220 2228
imp 2229 89
imp 2230 774
imp 720 2231
all 2232
all 2233
all 2234
* 223 1825
s 2236
= 665 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 112
= 1937 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
imp 2250 832
imp 783 2251
imp 2235 2252
all 2253
all 2254
all 2255
all 2256
all 2257
all 2258
v n20
= 2260 730
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 727 2265
imp 2266 89
imp 2267 774
imp 720 2268
all 2269
all 2270
all 2271
= 2043 791
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 789 2277
imp 2278 89
imp 2279 832
imp 783 2280
imp 2272 2281
all 2282
all 2283
all 2284
all 2285
all 2286
all 2287
all 2288
spec 843 690 1114
spec 2289 593 2290
spec 2259 586 2291
spec 2214 225 2292
spec 2139 127 2293
spec 2036 112 2294
spec 1926 5 2295
spec 1814 1 2296
spec 1701 17 2297
mp 779 2298 1114
mp 783 2299 1114
mp 1537 2300 1114
mp 1352 2301 1114
mp 1600 2302 1114
mp 1376 1588 2303
mp 1375 1114 2304
intro 2305
gen 2306
mp 1354 1371 2307
intro 2308
dne 2309
mp 1340 1114 2310
intro 2311
gen 2312
mp 1304 1336 2313
intro 2314
dne 2315
intro 2316
intro 2317
gen 2318
intro 2319
gen 2320
mp 1140 1302 2321
intro 2322
intro 2323
intro 2324
gen 2325
gen 2326
gen 2327
gen 2328
gen 2329
mp 943 1114 2330
= 1 6
imp 263 992
all 2333
imp 2332 2334
imp 2334 2332
imp 2336 89
imp 2335 2337
imp 2338 89
imp 263 1011
all 2340
imp 191 2341
imp 2341 191
imp 2343 89
imp 2342 2344
imp 2345 89
imp 2346 89
imp 2339 2347
imp 2348 89
imp 1131 2349
imp 916 2350
all 2351
imp 1024 2352
all 2353
= 7 0
imp 2355 89
all 2356
imp 2357 89
* 6 586
s 2359
= 945 2360
imp 2361 89
all 2362
imp 2363 89
* 1 2360
+ 2365 51
= 593 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2364 2371
imp 2372 89
imp 2358 2373
all 2374
imp 191 2375
imp 2375 191
imp 2377 89
imp 2376 2378
imp 2379 89
= 341 2360
imp 2381 89
all 2382
imp 2383 89
+ 2365 0
= 593 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2384 2390
imp 2391 89
imp 2358 2392
all 2393
imp 191 2394
imp 2394 191
imp 2396 89
imp 2395 2397
imp 2398 89
imp 2399 89
imp 2380 2400
imp 2401 89
imp 1159 2402
imp 1144 2403
all 2404
ind 1024
spec 181 1 1114
= 169 0
imp 2408 89
all 2409
imp 2410 89
imp 97 186
imp 2411 2412
= 665 17
imp 2414 89
all 2415
imp 2416 89
= 665 5
imp 2418 89
all 2419
imp 2420 89
imp 108 2421
imp 2417 2422
all 2423
spec 125 193 1114
spec 2424 0 2425
spec 2413 1 2426
mp 2358 2427 1114
spec 97 1 1114
mp 97 2428 2429
mp 180 2407 2430
intro 2431
dne 2432
intro 2433
gen 2434
intro 2435
mp 2376 1114 2436
intro 1114
mp 2377 2437 2438
intro 2439
mp 2380 1114 2440
mp 2395 1114 2436
mp 2396 2442 2438
intro 2443
mp 2399 2441 2444
intro 2445
intro 2446
mp 191 2447 1297
intro 2448
intro 2449
gen 2450
mp 2405 2406 2451
imp 876 89
all 2453
imp 602 89
all 2455
imp 2456 89
= 690 285
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 283 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
all 2467
spec 368 127 1114
spec 2468 112 2469
spec 2457 5 2470
= 5 168
= 7 223
imp 2473 89
all 2474
imp 2475 89
* 6 690
s 2477
= 945 2478
imp 2479 89
all 2480
imp 2481 89
* 1 2478
+ 2483 51
= 738 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2482 2489
imp 2490 89
imp 2476 2491
all 2492
imp 2472 2493
imp 2493 2472
imp 2495 89
imp 2494 2496
imp 2497 89
= 5 0
= 341 2478
imp 2500 89
all 2501
imp 2502 89
+ 2483 0
= 738 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 2476 2511
all 2512
imp 2499 2513
imp 2513 2499
imp 2515 89
imp 2514 2516
imp 2517 89
imp 2518 89
imp 2498 2519
imp 2520 89
= 1 17
= 7 127
imp 2523 89
all 2524
imp 2525 89
imp 2526 2491
all 2527
imp 2522 2528
imp 2528 2522
imp 2530 89
imp 2529 2531
imp 2532 89
imp 2526 2511
all 2534
imp 191 2535
imp 2535 191
imp 2537 89
imp 2536 2538
imp 2539 89
imp 2540 89
imp 2533 2541
imp 2542 89
= 945 850
imp 2544 89
all 2545
imp 2546 89
+ 855 51
= 690 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2547 2553
imp 2554 89
imp 2555 89
= 341 850
imp 2557 89
all 2558
imp 2559 89
+ 855 0
= 690 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2560 2566
imp 2567 89
+ 1 0
= 5 2569
= 665 112
imp 2571 89
all 2572
imp 2573 89
spec 181 17 1114
= 665 246
imp 2576 89
all 2577
imp 2578 89
= 224 223
imp 2580 89
all 2581
imp 2582 89
= 224 5
imp 2584 89
all 2585
imp 2586 89
imp 2587 2587
imp 2583 2588
= 1494 17
imp 2590 89
all 2591
imp 2592 89
imp 108 1498
imp 2593 2594
all 2595
spec 125 168 1114
spec 2596 168 2597
spec 2589 17 2598
spec 92 168 1114
mp 2579 2599 2600
+ 5 0
= 2602 1
refl 5
law 2604
subst 2522 5 2569 1114 2605
subst 2603 5 168 1114 2606
= 1 2602
add0 1
law 2609
refl 2569
law 2611
subst 2608 2569 1 2610 2612
subst 104 2569 168 2607 2613
subst 457 1 168 2614 1114
mp 2574 2601 2615
mp 2574 2575 2616
intro 2617
dne 2618
intro 2619
mp 2494 1114 2620
= 0 51
= 341 51
imp 2623 89
all 2624
imp 2625 89
= 0 1
imp 2627 89
imp 377 2628
spec 189 0 1114
spec 2629 51 2630
spec 92 51 1114
mp 2626 2631 2632
= 341 785
imp 2634 89
all 2635
imp 2636 89
+ 790 0
= 738 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2637 2643
imp 2644 89
= 7 785
imp 2646 89
all 2647
imp 2648 89
+ 790 5
= 738 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2649 2655
imp 2656 89
imp 2657 2627
imp 2645 2658
= 169 1543
imp 2660 89
all 2661
imp 2662 89
+ 1548 17
= 745 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 1556 104
imp 2671 2672
all 2673
= 169 1622
imp 2675 89
all 2676
imp 2677 89
+ 1627 17
= 721 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2678 2684
imp 2685 89
imp 1635 104
imp 2686 2687
all 2688
all 2689
= 728 314
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 312 2695
imp 2696 89
= 728 326
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 325 2702
imp 2703 89
imp 2704 104
imp 2697 2705
all 2706
all 2707
all 2708
spec 339 593 1114
spec 2709 586 2710
spec 2690 17 2711
spec 2674 0 2712
spec 2659 51 2713
mp 2568 2714 1114
spec 2492 17 1114
mp 2579 2716 2600
mp 2555 2715 2717
mp 2622 2633 2718
intro 2719
dne 2720
intro 2721
mp 2495 2621 2722
intro 2723
mp 2498 1114 2724
imp 1381 89
= 7 225
imp 2727 89
all 2728
imp 2729 89
* 6 738
s 2731
= 341 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 0
= 745 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
imp 2730 2745
spec 2746 1 1114
spec 210 1 1114
spec 209 112 2748
spec 400 1 1114
spec 399 112 2750
mp 2476 2751 1114
mp 457 2749 2752
mp 2726 2753 1114
mp 2526 2747 2754
mp 2511 1114 2755
intro 2756
refl 1
law 2758
subst 977 1 112 1114 2759
subst 2745 112 1 2760 1114
mp 2511 1114 2761
intro 2762
mp 2726 2757 2763
intro 2764
dne 2765
intro 2766
gen 2767
intro 2768
mp 2536 1114 1114
intro 2770
intro 2771
mp 2539 1114 2772
intro 2773
dne 2774
mp 191 2775 1114
mp 2535 2769 2776
intro 2777
subst 2603 5 0 1114 2606
subst 104 2569 0 2779 2613
mp 191 2778 2780
intro 2781
mp 2514 1114 2782
= 2569 0
subst 977 1 0 1114 2759
add0 0
law 2786
subst 2784 0 1 2785 2787
subst 191 2569 5 2606 2788
intro 2789
mp 2537 1114 1114
intro 2791
intro 2792
mp 2539 1114 2793
intro 2794
dne 2795
mp 2535 2796 1114
mp 191 2790 2797
intro 2798
= 7 226
imp 2800 89
all 2801
imp 2802 89
imp 2803 2745
spec 2804 1 1114
imp 1502 186
imp 585 2806
spec 2424 112 2425
spec 2807 246 2808
mp 2526 2809 1114
mp 1489 2810 1520
mp 2476 2805 2811
intro 2812
gen 2813
mp 2535 2799 2814
intro 2815
mp 2515 2783 2816
intro 2817
mp 2518 2725 2818
intro 2819
intro 2820
= 169 878
imp 2822 89
all 2823
imp 2824 89
+ 883 17
= 586 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2825 2831
imp 2832 89
= 665 593
imp 2834 89
all 2835
imp 2836 89
* 246 690
s 2838
= 7 2839
imp 2840 89
all 2841
imp 2842 89
* 1 2839
+ 2844 5
= 738 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2843 2850
imp 2851 89
* 758 690
s 2853
= 757 2854
imp 2855 89
all 2856
imp 2857 89
* 1 2854
+ 2859 755
= 738 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2858 2865
imp 2866 89
imp 2852 2867
imp 2686 2868
imp 2837 2869
all 2870
all 2871
all 2872
imp 829 2608
imp 813 2874
imp 2645 2875
imp 783 2876
imp 779 2877
= 341 1543
imp 2879 89
all 2880
imp 2881 89
+ 1548 0
= 745 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2882 2888
imp 2889 89
imp 1696 2608
imp 1680 2891
imp 2890 2892
imp 1541 2893
imp 1656 2894
all 2895
= 665 1762
imp 2897 89
all 2898
imp 2899 89
+ 1767 112
= 721 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2900 2906
imp 2907 89
imp 1806 830
imp 1790 2909
imp 2908 2910
imp 1760 2911
imp 1754 2912
all 2913
all 2914
= 224 690
imp 2916 89
all 2917
imp 2918 89
= 665 2102
imp 2920 89
all 2921
imp 2922 89
+ 2107 112
= 728 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
* 223 738
s 2932
= 169 2933
imp 2934 89
all 2935
imp 2936 89
* 1 2933
+ 2938 17
= 745 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2937 2944
imp 2945 89
* 814 738
s 2947
= 7 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 5
= 745 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
imp 2961 830
imp 2946 2962
imp 2931 2963
imp 2919 2964
imp 1867 2965
all 2966
all 2967
all 2968
imp 720 1975
all 2970
all 2971
all 2972
imp 783 2031
imp 2973 2974
all 2975
all 2976
all 2977
all 2978
= 1825 747
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 744 2984
imp 2985 89
= 1825 766
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 764 2991
imp 2992 89
imp 2986 2993
imp 2052 2994
imp 720 2995
all 2996
all 2997
all 2998
= 728 806
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 804 3004
imp 3005 89
= 728 822
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 820 3011
imp 3012 89
imp 3013 830
imp 3006 3014
imp 2100 3015
imp 783 3016
imp 2999 3017
all 3018
all 3019
all 3020
all 3021
all 3022
imp 2155 774
imp 720 3024
all 3025
all 3026
all 3027
imp 2190 832
imp 783 3029
imp 3028 3030
all 3031
all 3032
all 3033
all 3034
all 3035
all 3036
= 2221 730
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 727 3042
imp 3043 89
imp 3044 774
imp 720 3045
all 3046
all 3047
all 3048
= 1937 791
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 789 3054
imp 3055 89
imp 3056 832
imp 783 3057
imp 3049 3058
all 3059
all 3060
all 3061
all 3062
all 3063
all 3064
all 3065
spec 843 593 1114
spec 3066 586 3067
spec 3037 225 3068
spec 3023 127 3069
spec 2979 112 3070
spec 2969 17 3071
spec 2915 0 3072
spec 2896 1 3073
spec 2878 5 3074
mp 2873 3075 1114
mp 848 3076 1114
mp 2568 3077 1114
mp 876 3078 1114
mp 2833 3079 1114
mp 2570 2821 3080
intro 3081
imp 2491 89
imp 3083 2511
imp 2730 3084
spec 3085 17 1114
mp 848 3086 1114
mp 2556 3087 1114
mp 2568 3082 3088
mp 2521 1114 3089
intro 3090
+ 1 51
= 5 3092
= 945 2732
imp 3094 89
all 3095
imp 3096 89
+ 2737 51
= 745 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3097 3103
imp 3104 89
imp 2730 3105
spec 3106 1 1114
mp 2526 3107 2754
mp 2491 1114 3108
intro 3109
subst 3105 112 1 2760 1114
mp 2491 1114 3111
intro 3112
mp 2726 3110 3113
intro 3114
dne 3115
intro 3116
gen 3117
intro 3118
mp 2529 1114 1114
intro 3120
intro 3121
mp 2532 1114 3122
intro 3123
dne 3124
mp 2522 3125 1114
mp 2528 3119 3126
intro 3127
+ 17 51
= 3092 3129
= 8 113
= 5 112
imp 3131 3132
spec 40 1 1114
spec 39 17 3134
spec 3133 51 3135
+ 5 51
= 3137 1
= 17 1
= 246 1
+ 51 17
= 1 1391
+ 1 112
= 113 3143
spec 15 17 1114
spec 3144 51 3145
refl 3129
law 3147
subst 3142 3129 3141 3146 3148
= 1391 1
+ 17 0
s 3151
= 1403 193
add0 17
law 3154
refl 3152
law 3156
subst 3153 3151 17 3155 3157
addS 17 0
law 3159
subst 3150 3152 168 3158 3160
subst 3142 3129 168 3161 3148
subst 3140 3129 3141 3146 3162
subst 3140 3141 3129 3149 3163
subst 3139 168 3129 3164 1114
subst 2522 5 3092 1114 2605
subst 3138 5 3129 3165 3166
mp 3130 3136 3167
mp 2522 3128 3168
intro 3169
mp 2494 1114 3170
= 1 246
= 3092 246
subst 977 1 17 1114 2759
refl 168
law 3175
subst 3172 168 3141 3163 3176
subst 3150 3141 168 3177 3146
subst 3173 17 1 3174 3178
subst 3172 3092 5 3166 3179
intro 3180
mp 2530 1114 1114
intro 3182
intro 3183
mp 2532 1114 3184
intro 3185
dne 3186
mp 2528 3187 1114
mp 2522 3181 3188
intro 3189
imp 2803 3105
spec 3191 1 1114
mp 2476 3192 2811
intro 3193
gen 3194
mp 2528 3190 3195
intro 3196
mp 2495 3171 3197
intro 3198
mp 2498 1114 3199
= 341 0
imp 3201 89
all 3202
imp 3203 89
spec 181 0 1114
+ 3137 1
= 3206 0
imp 3207 89
all 3208
imp 3209 89
= 341 3137
imp 3211 89
all 3212
imp 3213 89
= 341 3129
imp 3215 89
all 3216
imp 3217 89
+ 3129 1
= 3219 5
imp 3220 89
all 3221
imp 3222 89
imp 3223 377
imp 3218 3224
imp 108 377
imp 373 3226
all 3227
spec 125 51 1114
spec 3228 3092 3229
spec 3225 0 3230
= 6 1
= 1 3137
spec 15 1 1114
spec 14 51 3234
refl 3092
law 3236
subst 3233 3092 341 3235 3237
s 2569
s 2602
= 3240 193
refl 3239
law 3242
subst 3241 2569 1 2610 3243
addS 1 0
law 3245
subst 3138 3239 193 3244 3246
subst 3233 3092 193 3247 3237
subst 3232 3092 341 3235 3248
subst 3232 341 3092 3238 3249
spec 345 1 1114
subst 377 193 3092 3250 3251
mp 3214 3231 3252
= 3092 0
imp 3138 3223
spec 110 3092 1114
spec 3255 0 3256
subst 3138 5 0 1114 3166
mp 3254 3257 3258
mp 3210 3253 3259
mp 3204 3205 3260
intro 3261
dne 3262
intro 3263
mp 2514 1114 3264
spec 2512 17 1114
mp 2579 3266 2600
mp 2568 2714 3267
mp 2555 3268 1114
mp 2622 2633 3269
intro 3270
dne 3271
intro 3272
mp 2515 3265 3273
intro 3274
mp 2518 3200 3275
intro 3276
intro 3277
= 945 785
imp 3279 89
all 3280
imp 3281 89
+ 790 51
= 738 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
imp 829 3233
imp 813 3291
imp 3290 3292
imp 783 3293
imp 779 3294
= 945 1543
imp 3296 89
all 3297
imp 3298 89
+ 1548 51
= 745 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3299 3305
imp 3306 89
imp 1696 3233
imp 1680 3308
imp 3307 3309
imp 1541 3310
imp 1656 3311
all 3312
spec 2915 51 3072
spec 3313 1 3314
spec 3295 5 3315
mp 2873 3316 1114
mp 848 3317 1114
mp 2555 3318 1114
mp 876 3319 1114
mp 2833 3320 1114
mp 3093 3278 3321
mp 2521 1114 3322
intro 3323
mp 2556 3091 3324
intro 3325
dne 3326
intro 3327
mp 2540 1114 1114
intro 3329
intro 3330
mp 2542 1114 3331
intro 3332
dne 3333
mp 2540 3328 3334
intro 3335
mp 2533 1114 1114
intro 3337
intro 3338
mp 2542 1114 3339
intro 3340
dne 3341
mp 2533 3336 3342
intro 3343
all 3106
imp 1381 3345
imp 3345 1381
imp 3347 89
imp 3346 3348
imp 3349 89
all 2746
imp 191 3351
imp 3351 191
imp 3353 89
imp 3352 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
imp 1352 3359
imp 1458 3360
spec 3361 1 1114
= 113 246
imp 3363 89
all 3364
imp 3365 89
imp 2587 635
imp 1489 3367
= 1459 17
imp 3369 89
all 3370
imp 3371 89
imp 108 1502
imp 3372 3373
all 3374
spec 125 17 1114
spec 3375 168 3376
spec 3368 112 3377
spec 102 17 1114
mp 3366 3378 3379
mp 848 3380 1114
mp 1075 3362 3381
mp 876 3382 1114
mp 2543 3344 3383
intro 3384
imp 1352 457
imp 1458 3386
= 25 586
imp 3388 89
all 3389
imp 3390 89
imp 699 204
imp 3391 3392
all 3393
* 168 738
s 3395
= 7 3396
imp 3397 89
all 3398
imp 3399 89
* 1 3396
+ 3401 5
= 745 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
imp 3409 920
imp 683 3410
all 3411
all 3412
= 341 1212
imp 3414 89
all 3415
imp 3416 89
+ 1217 0
= 586 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3417 3423
imp 3424 89
imp 916 1578
all 3426
all 3427
imp 1319 204
imp 468 3429
all 3430
all 3431
imp 3428 3432
imp 1053 3433
imp 1038 3434
= 721 869
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 867 3440
imp 3441 89
= 721 884
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 882 3447
imp 3448 89
imp 3442 3449
imp 1620 3450
imp 848 3451
all 3452
all 3453
all 3454
= 690 905
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 903 3460
imp 3461 89
* 168 721
s 3463
= 7 3464
imp 3465 89
all 3466
imp 3467 89
* 1 3464
+ 3469 5
= 728 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
imp 3477 920
imp 916 3478
all 3479
all 3480
= 745 643
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 641 3486
imp 3487 89
imp 3488 204
imp 468 3489
all 3490
all 3491
imp 3481 3492
imp 3462 3493
imp 3455 3494
all 3495
imp 1721 892
imp 848 3497
all 3498
all 3499
all 3500
* 168 728
s 3502
= 7 3503
imp 3504 89
all 3505
imp 3506 89
* 1 3503
+ 3508 5
= 1611 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3507 3514
imp 3515 89
imp 3516 920
imp 916 3517
all 3518
all 3519
imp 3520 935
imp 912 3521
imp 3501 3522
all 3523
all 3524
= 1825 856
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 854 3530
imp 3531 89
imp 3532 892
imp 848 3533
all 3534
all 3535
all 3536
= 1712 595
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 592 3542
imp 3543 89
imp 3544 920
imp 916 3545
all 3546
all 3547
imp 3548 935
imp 912 3549
imp 3537 3550
all 3551
all 3552
all 3553
spec 942 593 1114
spec 3554 586 3555
spec 3525 225 3556
spec 3496 127 3557
spec 3435 112 3558
mp 2873 3559 1114
mp 3425 3560 1114
mp 3413 3561 1114
spec 3394 17 3562
spec 3387 1 3563
mp 1075 3564 3381
mp 876 3565 1114
mp 412 3385 3566
mp 2521 1114 3567
intro 3568
gen 3569
mp 2454 2471 3570
intro 3571
dne 3572
intro 3573
intro 3574
gen 3575
intro 3576
gen 3577
mp 2354 2452 3578
intro 3579
intro 3580
intro 3581
intro 3582
gen 3583
gen 3584
gen 3585
gen 3586
gen 3587
mp 1034 1114 3588
= 169 760
imp 3590 89
all 3591
imp 3592 89
+ 765 17
= 745 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
= 7 878
imp 3602 89
all 3603
imp 3604 89
+ 883 5
= 586 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3605 3611
imp 3612 89
imp 3613 1132
imp 3601 3614
imp 848 3615
all 3616
all 3617
imp 1092 3618
all 3619
= 2 112
imp 3621 89
all 3622
imp 3623 89
* 51 690
s 3625
= 169 3626
imp 3627 89
all 3628
imp 3629 89
* 1 3626
+ 3631 17
= 738 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
imp 1208 1160
imp 3639 3640
imp 3624 3641
all 3642
all 3643
ind 1092
= 13 0
subst 2522 5 0 1114 2605
= 2 0
subst 3648 0 1 2785 2787
subst 3646 0 5 3647 3649
intro 3650
= 341 1183
imp 3652 89
all 3653
imp 3654 89
+ 1188 0
= 225 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
= 169 1040
imp 3664 89
all 3665
imp 3666 89
+ 1045 17
= 593 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
= 7 1040
imp 3676 89
all 3677
imp 3678 89
+ 1045 5
= 593 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
imp 3687 104
imp 3675 3688
all 3689
imp 1065 104
imp 863 3691
all 3692
all 3693
= 738 314
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 312 3699
imp 3700 89
= 738 326
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 325 3706
imp 3707 89
imp 3708 104
imp 3701 3709
all 3710
all 3711
all 3712
spec 339 127 1114
spec 3713 112 3714
spec 3694 0 3715
spec 3690 1 3716
spec 1239 0 3717
mp 1208 3718 1114
mp 3663 3719 1114
mp 191 3651 3720
intro 3721
= 341 3626
imp 3723 89
all 3724
imp 3725 89
+ 3631 0
= 738 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3726 3732
imp 3733 89
* 51 738
s 3735
= 665 3736
imp 3737 89
all 3738
imp 3739 89
* 1 3736
+ 3741 112
= 745 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3740 3747
imp 3748 89
= 7 3736
imp 3750 89
all 3751
imp 3752 89
+ 3741 5
= 745 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 3761 3139
imp 3749 3762
* 51 745
s 3764
= 169 3765
imp 3766 89
all 3767
imp 3768 89
* 1 3765
+ 3770 17
= 721 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3769 3776
imp 3777 89
= 7 3765
imp 3779 89
all 3780
imp 3781 89
+ 3770 5
= 721 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3782 3788
imp 3789 89
imp 3790 104
imp 3778 3791
all 3792
imp 1733 104
imp 737 3794
all 3795
all 3796
= 1611 314
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 312 3802
imp 3803 89
= 1611 326
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 325 3809
imp 3810 89
imp 3811 104
imp 3804 3812
all 3813
all 3814
all 3815
spec 339 690 1114
spec 3816 593 3817
spec 3797 0 3818
spec 3793 5 3819
spec 3763 0 3820
mp 3639 3821 1114
mp 3734 3822 1114
mp 2499 3722 3823
intro 3824
intro 3825
intro 3826
gen 3827
gen 3828
mp 3644 3645 3829
= 7 1985
imp 3831 89
all 3832
imp 3833 89
+ 1990 5
= 1611 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3834 3840
imp 3841 89
imp 3842 89
all 3843
* 168 1611
s 3845
= 7 3846
imp 3847 89
all 3848
imp 3849 89
* 1 3846
+ 3851 5
= 1712 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3850 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
= 1825 285
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 283 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
all 3872
spec 368 721 1114
spec 3873 745 3874
spec 3862 17 3875
= 18 246
imp 1556 89
all 3878
imp 1577 89
all 3880
imp 3881 89
= 728 285
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 283 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
all 3892
spec 368 690 1114
spec 3893 593 3894
spec 3882 112 3895
= 1441 223
* 1755 728
s 3898
= 7 3899
imp 3900 89
all 3901
imp 3902 89
* 1 3899
+ 3904 5
= 1611 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
imp 3912 89
all 3913
spec 3862 127 3875
+ 127 112
= 3916 226
= 7 1890
imp 3918 89
all 3919
imp 3920 89
+ 1895 5
= 745 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3921 3927
imp 3928 89
imp 3929 89
all 3930
spec 3882 225 3895
+ 225 127
= 3933 1755
= 8 586
= 1441 51
= 225 1807
= 127 42
+ 586 225
= 3939 1
+ 1807 42
+ 17 127
+ 3942 1807
= 3943 1
+ 8 1441
+ 18 3916
= 3946 1
+ 586 1441
+ 593 1
= 3949 1868
= 1 3916
refl 1441
law 3952
subst 3951 1441 51 1114 3953
+ 593 51
= 3955 1
+ 51 586
= 1 1868
= 1868 1
+ 586 51
+ 1 593
= 3949 3961
spec 15 586 1114
spec 3962 51 3963
= 1 3955
+ 586 0
s 3966
+ 593 0
s 3968
= 3969 193
add0 586
law 3971
refl 3967
law 3973
subst 3970 3966 586 3972 3974
addS 586 0
law 3976
subst 3956 3967 1755 3975 3977
refl 3960
law 3979
subst 3965 3960 1755 3978 3980
subst 3959 3960 3957 3964 3981
refl 1755
law 3983
subst 3958 1755 3957 3982 3984
subst 3956 3957 1755 3985 3964
subst 3950 51 1441 3954 3986
+ 1 3916
+ 593 3916
= 3988 3989
= 1 18
refl 8
law 3992
subst 3991 8 586 1114 3993
refl 3948
law 3995
subst 3990 586 8 3994 3996
subst 3947 3948 1755 3987 3997
+ 5 1385
+ 1 3999
= 1 3946
+ 13 1385
+ 755 1
= 4003 31
spec 23 1 1114
spec 22 5 4005
spec 4004 1385 4006
+ 13 1441
+ 755 3916
= 4009 4003
spec 1398 17 1399
refl 4008
law 4012
subst 4010 1441 1385 4011 4013
= 3946 3988
= 25 42
spec 15 5 1114
spec 4016 1 4017
refl 3945
law 4019
subst 4015 8 13 4018 4020
subst 3947 4008 4002 4014 4021
subst 3947 4002 4000 4007 4022
subst 4001 3945 4000 4023 4020
+ 1 1385
+ 5 4025
+ 112 8
+ 5 113
= 4027 4028
all 4029
spec 34 5 1114
spec 4030 1 4031
spec 32 1385 4032
+ 112 42
+ 5 4034
+ 127 1807
+ 17 4036
= 4037 25
= 4036 1
+ 1 1441
+ 5 3916
= 4041 8
refl 4040
law 4043
subst 4042 1441 1385 4011 4044
+ 127 8
+ 5 128
= 4046 4047
+ 225 8
+ 5 1459
= 4049 4050
all 4051
spec 34 112 1114
spec 4052 1 4053
spec 4048 17 4054
subst 4039 4040 4025 4045 4055
refl 4035
law 4057
subst 4038 4034 4025 4056 4058
+ 3942 1
+ 17 128
= 4060 4061
= 159 4027
all 4063
spec 23 5 1114
spec 4064 112 4065
spec 4062 42 4066
subst 3944 4035 4026 4059 4067
subst 3944 4026 4000 4033 4068
subst 3944 4000 3945 4024 4069
subst 3944 3945 1755 3998 4070
+ 1 225
= 4072 3943
= 1 586
refl 225
law 4075
subst 4074 225 1807 1114 4076
= 4060 3943
= 1 225
refl 127
law 4080
subst 4079 127 42 1114 4081
refl 3941
law 4083
subst 4078 42 127 4082 4084
subst 4073 1807 225 4077 4085
subst 3940 3941 1755 4071 4086
intro 4087
= 1494 1906
imp 4089 89
all 4090
imp 4091 89
+ 1911 225
= 745 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4092 4098
imp 4099 89
s 690
+ 4101 1
= 4102 738
imp 4103 89
all 4104
imp 4105 89
* 4101 728
s 4107
= 224 4108
imp 4109 89
all 4110
imp 4111 89
* 1 4108
+ 4113 127
= 1611 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4112 4119
imp 4120 89
* 4101 745
s 4122
= 169 4123
imp 4124 89
all 4125
imp 4126 89
* 1 4123
+ 4128 17
= 721 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4127 4134
imp 4135 89
s 4101
* 4137 745
s 4138
= 7 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 5
= 721 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
imp 4152 1808
imp 4136 4153
imp 4121 4154
imp 4106 4155
imp 1979 4156
= 665 1611
imp 4158 89
all 4159
imp 4160 89
imp 4161 2081
all 4162
all 4163
all 4164
s 738
+ 4166 1
= 4167 745
imp 4168 89
all 4169
imp 4170 89
* 4166 1611
s 4172
= 1494 4173
imp 4174 89
all 4175
imp 4176 89
* 1 4173
+ 4178 225
= 1712 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4177 4184
imp 4185 89
* 4166 721
s 4187
= 169 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 17
= 728 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
s 4166
* 4202 721
s 4203
= 7 4204
imp 4205 89
all 4206
imp 4207 89
* 1 4204
+ 4209 5
= 728 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4208 4215
imp 4216 89
+ 5 127
= 1 4218
imp 4217 4219
imp 4201 4220
imp 4186 4221
imp 4171 4222
imp 4165 4223
all 4224
= 665 1712
imp 4226 89
all 4227
imp 4228 89
= 7 1932
imp 4230 89
all 4231
imp 4232 89
+ 1938 5
= 1937 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4233 4239
imp 4240 89
* 758 1825
s 4242
= 757 4243
imp 4244 89
all 4245
imp 4246 89
* 1 4243
+ 4248 755
= 1937 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4247 4254
imp 4255 89
imp 4241 4256
imp 2155 4257
imp 4229 4258
all 4259
all 4260
all 4261
s 745
+ 4263 1
= 4264 721
imp 4265 89
all 4266
imp 4267 89
* 4263 1712
s 4269
= 665 4270
imp 4271 89
all 4272
imp 4273 89
* 1 4270
+ 4275 112
= 1825 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4274 4281
imp 4282 89
* 4263 728
s 4284
= 169 4285
imp 4286 89
all 4287
imp 4288 89
* 1 4285
+ 4290 17
= 1611 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4289 4296
imp 4297 89
s 4263
* 4299 728
s 4300
= 7 4301
imp 4302 89
all 4303
imp 4304 89
* 1 4301
+ 4306 5
= 1611 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4305 4312
imp 4313 89
imp 4314 830
imp 4298 4315
imp 4283 4316
imp 4268 4317
imp 4262 4318
all 4319
all 4320
= 665 1825
imp 4322 89
all 4323
imp 4324 89
= 7 2038
imp 4326 89
all 4327
imp 4328 89
+ 2044 5
= 2043 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
* 758 1937
s 4338
= 757 4339
imp 4340 89
all 4341
imp 4342 89
* 1 4339
+ 4344 755
= 2043 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4343 4350
imp 4351 89
imp 4337 4352
imp 2230 4353
imp 4325 4354
all 4355
all 4356
all 4357
= 224 728
imp 4359 89
all 4360
imp 4361 89
= 169 2087
imp 4363 89
all 4364
imp 4365 89
+ 2092 17
= 1712 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 4366 4372
imp 4373 89
* 814 1611
s 4375
= 7 4376
imp 4377 89
all 4378
imp 4379 89
* 1 4376
+ 4381 5
= 1712 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4380 4387
imp 4388 89
imp 4389 830
imp 4374 4390
imp 2250 4391
imp 4362 4392
imp 4358 4393
all 4394
all 4395
all 4396
* 246 2221
s 4398
= 169 4399
imp 4400 89
all 4401
imp 4402 89
* 1 4399
+ 4404 17
= 2260 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4403 4410
imp 4411 89
= 7 2141
imp 4413 89
all 4414
imp 4415 89
+ 2147 5
= 2146 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4416 4422
imp 4423 89
* 758 2043
s 4425
= 757 4426
imp 4427 89
all 4428
imp 4429 89
* 1 4426
+ 4431 755
= 2146 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4430 4437
imp 4438 89
imp 4424 4439
imp 4412 4440
imp 720 4441
all 4442
all 4443
all 4444
* 223 1937
s 4446
= 665 4447
imp 4448 89
all 4449
imp 4450 89
* 1 4447
+ 4452 112
= 2043 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4451 4458
imp 4459 89
= 169 2177
imp 4461 89
all 4462
imp 4463 89
+ 2182 17
= 1825 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4464 4470
imp 4471 89
* 814 1712
s 4473
= 7 4474
imp 4475 89
all 4476
imp 4477 89
* 1 4474
+ 4479 5
= 1825 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4478 4485
imp 4486 89
imp 4487 830
imp 4472 4488
imp 4460 4489
imp 783 4490
imp 4445 4491
all 4492
all 4493
all 4494
all 4495
* 246 2260
s 4497
= 169 4498
imp 4499 89
all 4500
imp 4501 89
v n21
* 1 4498
+ 4504 17
= 4503 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4502 4510
imp 4511 89
= 2221 747
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 744 4517
imp 4518 89
= 2221 766
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 764 4524
imp 4525 89
imp 4519 4526
imp 4512 4527
imp 720 4528
all 4529
all 4530
all 4531
* 223 2043
s 4533
= 665 4534
imp 4535 89
all 4536
imp 4537 89
* 1 4534
+ 4539 112
= 2146 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4538 4545
imp 4546 89
= 1937 806
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 804 4552
imp 4553 89
= 1937 822
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 820 4559
imp 4560 89
imp 4561 830
imp 4554 4562
imp 4547 4563
imp 783 4564
imp 4532 4565
all 4566
all 4567
all 4568
all 4569
all 4570
* 246 4503
s 4572
= 169 4573
imp 4574 89
all 4575
imp 4576 89
v n22
* 1 4573
+ 4579 17
= 4578 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4577 4585
imp 4586 89
imp 4587 774
imp 720 4588
all 4589
all 4590
all 4591
* 223 2146
s 4593
= 665 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 112
= 2221 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
imp 4607 832
imp 783 4608
imp 4592 4609
all 4610
all 4611
all 4612
all 4613
all 4614
all 4615
v n23
= 4617 730
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 727 4622
imp 4623 89
imp 4624 774
imp 720 4625
all 4626
all 4627
all 4628
= 2260 791
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 789 4634
imp 4635 89
imp 4636 832
imp 783 4637
imp 4629 4638
all 4639
all 4640
all 4641
all 4642
all 4643
all 4644
all 4645
spec 843 721 1114
spec 4646 745 4647
spec 4616 738 4648
spec 4571 690 4649
spec 4496 593 4650
spec 4397 586 4651
spec 4321 17 4652
spec 4225 1 4653
spec 4157 127 4654
mp 1867 4655 1114
mp 1873 4656 1114
mp 1888 4657 1114
mp 3929 4658 1114
mp 4100 4659 1114
mp 3938 4088 4660
intro 4661
* 1904 1611
s 4663
= 1756 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 586
= 1712 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
* 1868 1611
s 4678
= 169 4679
imp 4680 89
all 4681
imp 4682 89
* 1 4679
+ 4684 17
= 1712 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4683 4690
imp 4691 89
* 1868 1825
s 4693
= 224 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 127
= 1937 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
imp 1818 4354
all 4708
all 4709
all 4710
imp 1930 4441
all 4712
all 4713
all 4714
* 4101 1937
s 4716
= 1494 4717
imp 4718 89
all 4719
imp 4720 89
* 1 4717
+ 4722 225
= 2043 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4721 4728
imp 4729 89
* 4101 1712
s 4731
= 665 4732
imp 4733 89
all 4734
imp 4735 89
* 1 4732
+ 4737 112
= 1825 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4736 4743
imp 4744 89
* 4137 1712
s 4746
= 7 4747
imp 4748 89
all 4749
imp 4750 89
* 1 4747
+ 4752 5
= 1825 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4751 4758
imp 4759 89
= 1 3942
imp 4760 4761
imp 4745 4762
imp 4730 4763
imp 4106 4764
imp 4715 4765
= 7 2216
imp 4767 89
all 4768
imp 4769 89
+ 2222 5
= 2221 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4770 4776
imp 4777 89
* 758 2146
s 4779
= 757 4780
imp 4781 89
all 4782
imp 4783 89
* 1 4780
+ 4785 755
= 2221 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4784 4791
imp 4792 89
imp 4778 4793
imp 4512 4794
imp 4161 4795
all 4796
all 4797
all 4798
* 4166 2043
s 4800
= 1756 4801
imp 4802 89
all 4803
imp 4804 89
* 1 4801
+ 4806 586
= 2146 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4805 4812
imp 4813 89
* 4166 1825
s 4815
= 169 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 17
= 1937 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
* 4202 1825
s 4830
= 7 4831
imp 4832 89
all 4833
imp 4834 89
* 1 4831
+ 4836 5
= 1937 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4835 4842
imp 4843 89
+ 5 225
= 1 4845
imp 4844 4846
imp 4829 4847
imp 4814 4848
imp 4171 4849
imp 4799 4850
all 4851
= 7 4399
imp 4853 89
all 4854
imp 4855 89
+ 4404 5
= 2260 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4856 4862
imp 4863 89
* 758 2221
s 4865
= 757 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 755
= 2260 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
imp 4864 4879
imp 4587 4880
imp 4229 4881
all 4882
all 4883
all 4884
* 4263 2146
s 4886
= 665 4887
imp 4888 89
all 4889
imp 4890 89
* 1 4887
+ 4892 112
= 2221 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4891 4898
imp 4899 89
* 4263 1937
s 4901
= 169 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 17
= 2043 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
* 4299 1937
s 4916
= 7 4917
imp 4918 89
all 4919
imp 4920 89
* 1 4917
+ 4922 5
= 2043 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
imp 4930 830
imp 4915 4931
imp 4900 4932
imp 4268 4933
imp 4885 4934
all 4935
all 4936
* 246 4578
s 4938
= 169 4939
imp 4940 89
all 4941
imp 4942 89
* 1 4939
+ 4944 17
= 4617 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4943 4950
imp 4951 89
= 7 4498
imp 4953 89
all 4954
imp 4955 89
+ 4504 5
= 4503 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4956 4962
imp 4963 89
* 758 2260
s 4965
= 757 4966
imp 4967 89
all 4968
imp 4969 89
* 1 4966
+ 4971 755
= 4503 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4970 4977
imp 4978 89
imp 4964 4979
imp 4952 4980
imp 4325 4981
all 4982
all 4983
all 4984
* 223 2221
s 4986
= 665 4987
imp 4988 89
all 4989
imp 4990 89
* 1 4987
+ 4992 112
= 2260 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4991 4998
imp 4999 89
= 169 4534
imp 5001 89
all 5002
imp 5003 89
+ 4539 17
= 2146 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5004 5010
imp 5011 89
* 814 2043
s 5013
= 7 5014
imp 5015 89
all 5016
imp 5017 89
* 1 5014
+ 5019 5
= 2146 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5018 5025
imp 5026 89
imp 5027 830
imp 5012 5028
imp 5000 5029
imp 4362 5030
imp 4985 5031
all 5032
all 5033
all 5034
* 246 4617
s 5036
= 169 5037
imp 5038 89
all 5039
imp 5040 89
v n24
* 1 5037
+ 5043 17
= 5042 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5041 5049
imp 5050 89
= 7 4573
imp 5052 89
all 5053
imp 5054 89
+ 4579 5
= 4578 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
* 758 4503
s 5064
= 757 5065
imp 5066 89
all 5067
imp 5068 89
* 1 5065
+ 5070 755
= 4578 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5069 5076
imp 5077 89
imp 5063 5078
imp 5051 5079
imp 720 5080
all 5081
all 5082
all 5083
* 223 2260
s 5085
= 665 5086
imp 5087 89
all 5088
imp 5089 89
* 1 5086
+ 5091 112
= 4503 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5090 5097
imp 5098 89
= 169 4594
imp 5100 89
all 5101
imp 5102 89
+ 4599 17
= 2221 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
* 814 2146
s 5112
= 7 5113
imp 5114 89
all 5115
imp 5116 89
* 1 5113
+ 5118 5
= 2221 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5117 5124
imp 5125 89
imp 5126 830
imp 5111 5127
imp 5099 5128
imp 783 5129
imp 5084 5130
all 5131
all 5132
all 5133
all 5134
* 246 5042
s 5136
= 169 5137
imp 5138 89
all 5139
imp 5140 89
v n25
* 1 5137
+ 5143 17
= 5142 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5141 5149
imp 5150 89
= 4617 747
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 744 5156
imp 5157 89
= 4617 766
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 764 5163
imp 5164 89
imp 5158 5165
imp 5151 5166
imp 720 5167
all 5168
all 5169
all 5170
* 223 4503
s 5172
= 665 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 112
= 4578 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
= 2260 806
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 804 5191
imp 5192 89
= 2260 822
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 820 5198
imp 5199 89
imp 5200 830
imp 5193 5201
imp 5186 5202
imp 783 5203
imp 5171 5204
all 5205
all 5206
all 5207
all 5208
all 5209
* 246 5142
s 5211
= 169 5212
imp 5213 89
all 5214
imp 5215 89
v n26
* 1 5212
+ 5218 17
= 5217 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5216 5224
imp 5225 89
imp 5226 774
imp 720 5227
all 5228
all 5229
all 5230
* 223 4578
s 5232
= 665 5233
imp 5234 89
all 5235
imp 5236 89
* 1 5233
+ 5238 112
= 4617 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5237 5244
imp 5245 89
imp 5246 832
imp 783 5247
imp 5231 5248
all 5249
all 5250
all 5251
all 5252
all 5253
all 5254
v n27
= 5256 730
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 727 5261
imp 5262 89
imp 5263 774
imp 720 5264
all 5265
all 5266
all 5267
= 5042 791
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 789 5273
imp 5274 89
imp 5275 832
imp 783 5276
imp 5268 5277
all 5278
all 5279
all 5280
all 5281
all 5282
all 5283
all 5284
spec 843 1825 1114
spec 5285 1712 5286
spec 5255 1611 5287
spec 5210 728 5288
spec 5135 593 5289
spec 5035 586 5290
spec 4937 112 5291
spec 4852 5 5292
spec 4766 225 5293
mp 4711 5294 1114
mp 1873 5295 1114
mp 4707 5296 1114
mp 4692 5297 1114
mp 4677 5298 1114
mp 3937 4662 5299
intro 5300
= 7 4108
imp 5302 89
all 5303
imp 5304 89
+ 4113 5
= 1611 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
= 128 51
imp 5313 5314
imp 4730 5315
imp 4106 5316
= 169 4801
imp 5318 89
all 5319
imp 5320 89
+ 4806 17
= 2146 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5321 5327
imp 5328 89
= 7 4173
imp 5330 89
all 5331
imp 5332 89
+ 4178 5
= 1712 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5333 5339
imp 5340 89
imp 5341 917
imp 5329 5342
imp 4171 5343
all 5344
imp 2064 917
imp 2230 5346
imp 1818 5347
all 5348
all 5349
spec 5350 586 1114
spec 5345 112 5351
spec 5317 17 5352
mp 1873 5353 1114
mp 4707 5354 1114
mp 1888 5355 1114
mp 3936 5301 5356
intro 5357
= 3949 690
imp 5359 89
all 5360
imp 5361 89
+ 690 1
= 5363 738
imp 5364 89
all 5365
imp 5366 89
= 7 4123
imp 5368 89
all 5369
imp 5370 89
+ 4128 5
= 721 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
= 25 593
imp 5379 5380
imp 4745 5381
imp 5367 5382
+ 738 1
= 5384 745
imp 5385 89
all 5386
imp 5387 89
= 7 4188
imp 5389 89
all 5390
imp 5391 89
+ 4193 5
= 728 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5392 5398
imp 5399 89
= 8 690
imp 5400 5401
imp 4829 5402
imp 5388 5403
all 5404
spec 5405 5 1114
spec 5383 1 5406
imp 3950 89
all 5408
imp 5409 89
= 5363 4101
imp 5411 89
all 5412
imp 5413 89
= 4102 5
imp 5415 89
all 5416
imp 5417 89
= 5363 5
imp 5419 89
all 5420
imp 5421 89
imp 5418 5422
imp 5414 5423
= 5384 17
imp 5425 89
all 5426
imp 5427 89
= 5384 5
imp 5429 89
all 5430
imp 5431 89
imp 108 5432
imp 5428 5433
all 5434
spec 125 586 1114
spec 5435 1755 5436
spec 5424 593 5437
spec 102 586 1114
mp 5410 5438 5439
mp 1873 5440 1114
mp 5362 5407 5441
mp 4692 5442 1114
mp 3929 5443 1114
mp 3935 5358 5444
mp 3934 1114 5445
intro 5446
gen 5447
mp 3931 3932 5448
intro 5449
dne 5450
mp 3917 1114 5451
intro 5452
gen 5453
mp 3914 3915 5454
intro 5455
dne 5456
mp 3897 1114 5457
intro 5458
gen 5459
mp 3879 3896 5460
intro 5461
dne 5462
mp 3877 1114 5463
intro 5464
gen 5465
mp 3844 3876 5466
intro 5467
dne 5468
intro 5469
intro 5470
intro 5471
gen 5472
gen 5473
intro 5474
gen 5475
mp 3620 3830 5476
intro 5477
intro 5478
intro 5479
intro 5480
intro 5481
gen 5482
gen 5483
gen 5484
gen 5485
gen 5486
gen 5487
gen 5488
gen 5489
gen 5490
mp 1107 3589 5491
intro 5492
mp 1110 2331 5493
intro 5494
mp 1113 1115 5495
intro 5496
intro 5497
mp 943 5498 2330
intro 5499
s 1385
+ 5501 1
= 5502 816
imp 5503 89
all 5504
imp 5505 89
+ 821 1385
= 593 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
= 169 1683
imp 5515 89
all 5516
imp 5517 89
+ 1688 17
= 690 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
imp 1696 104
imp 5526 5527
= 169 1793
imp 5529 89
all 5530
imp 5531 89
+ 1798 17
= 738 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5532 5538
imp 5539 89
imp 1806 104
imp 5540 5541
all 5542
imp 754 104
imp 1087 5544
all 5545
all 5546
= 721 314
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 312 5552
imp 5553 89
= 721 326
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 325 5559
imp 5560 89
imp 5561 104
imp 5554 5562
all 5563
all 5564
all 5565
spec 339 586 1114
spec 5566 225 5567
spec 5547 246 5568
spec 5543 1 5569
spec 5528 755 5570
mp 829 5571 1114
= 224 1543
imp 5573 89
all 5574
imp 5575 89
+ 1548 127
= 745 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
s 4218
+ 5585 1
= 5586 1683
imp 5587 89
all 5588
imp 5589 89
+ 1688 4218
= 690 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5590 5596
imp 5597 89
imp 1478 5598
imp 5584 5599
imp 1541 5600
= 169 1762
imp 5602 89
all 5603
imp 5604 89
+ 1767 17
= 721 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5605 5611
imp 5612 89
= 7 1777
imp 5614 89
all 5615
imp 5616 89
+ 1782 5
= 738 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5617 5623
imp 5624 89
= 757 1793
imp 5626 89
all 5627
imp 5628 89
+ 1798 755
= 738 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5629 5635
imp 5636 89
imp 5625 5637
imp 5613 5638
imp 1760 5639
all 5640
spec 778 112 1114
spec 5641 17 5642
spec 5601 5 5643
mp 783 5644 1114
mp 798 5645 1114
mp 813 5646 1114
mp 5514 5572 5647
intro 5648
intro 5649
intro 5650
intro 5651
intro 5652
gen 5653
gen 5654
gen 5655
gen 5656
gen 5657
gen 5658
gen 5659
gen 5660
gen 5661
mp 844 5500 5662
intro 5663
imp 457 416
imp 377 5665
all 5666
+ 225 17
+ 5668 1
= 5669 5
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
imp 5676 89
imp 377 5677
imp 5678 89
imp 5679 89
all 5680
+ 586 112
+ 5682 1
= 5683 5
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 419 5688
imp 5689 89
imp 5690 89
imp 377 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
spec 429 113 1114
spec 5696 5 5697
* 226 5
s 5699
= 224 5700
imp 5701 89
all 5702
imp 5703 89
* 1 5700
+ 5705 127
= 17 5706
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 5704 5711
imp 5712 89
imp 1319 292
imp 1562 5714
all 5715
all 5716
imp 5717 89
imp 5713 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 699 650
imp 683 5727
all 5728
all 5729
imp 5730 89
all 5731
imp 1482 416
imp 377 5733
all 5734
imp 1319 650
imp 1562 5736
all 5737
all 5738
imp 5739 89
all 5740
imp 5741 89
imp 1513 5742
imp 5735 5743
imp 377 5744
= 3949 5
imp 5746 89
all 5747
imp 5748 89
imp 3409 650
imp 585 5750
all 5751
all 5752
imp 5753 89
all 5754
imp 5755 89
imp 5749 5756
imp 419 5757
imp 377 5758
all 5759
= 721 595
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 592 5765
imp 5766 89
imp 5767 650
imp 585 5768
all 5769
all 5770
imp 5771 89
all 5772
imp 5773 89
imp 5422 5774
imp 419 5775
imp 377 5776
all 5777
all 5778
spec 663 127 1114
spec 5779 112 5780
spec 5760 17 5781
spec 5745 1 5782
mp 377 5783 1114
mp 5667 5784 1114
= 1459 5668
imp 5786 89
all 5787
imp 5788 89
= 1505 5682
imp 5790 89
all 5791
imp 5792 89
imp 5687 1513
imp 5793 5794
= 3949 17
imp 5796 89
all 5797
imp 5798 89
imp 108 5749
imp 5799 5800
all 5801
+ 127 5
spec 125 127 1114
spec 5802 5803 5804
spec 5795 1 5805
= 5803 5803
spec 5787 5 1114
refl 5803
law 5809
mp 5807 5808 5810
intro 5811
mp 5789 5806 5812
mp 5673 5813 1114
mp 1502 5785 5814
* 1755 5
s 5816
= 1494 5817
imp 5818 89
all 5819
imp 5820 89
* 1 5817
+ 5822 225
= 17 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5821 5828
imp 5829 89
= 169 690
imp 5831 89
all 5832
imp 5833 89
imp 3409 292
imp 5834 5835
all 5836
all 5837
imp 5838 89
imp 5830 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
* 226 112
s 5848
= 224 5849
imp 5850 89
all 5851
imp 5852 89
* 1 5849
+ 5854 127
= 5 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5853 5860
imp 5861 89
= 7 470
imp 5863 89
all 5864
imp 5865 89
* 1 470
+ 5867 5
= 127 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
= 112 5868
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 5866 5880
imp 5881 89
imp 5875 5882
imp 1562 5883
all 5884
all 5885
imp 5886 89
imp 5862 5887
imp 5888 89
imp 5889 89
all 5890
imp 1482 505
imp 377 5892
all 5893
imp 3935 89
all 5895
imp 5896 89
imp 5897 571
imp 377 5898
all 5899
* 1755 127
s 5901
= 169 5902
imp 5903 89
all 5904
imp 5905 89
* 1 5902
+ 5907 17
= 5 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5906 5913
imp 5914 89
= 225 595
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 592 5920
imp 5921 89
imp 5922 609
imp 5834 5923
all 5924
all 5925
imp 5926 89
imp 5915 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 412 5932
imp 5900 5933
imp 567 5934
imp 412 461
imp 377 5936
all 5937
= 169 473
imp 5939 89
all 5940
imp 5941 89
+ 868 17
= 5 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5942 5948
imp 5949 89
= 586 692
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 689 5955
imp 5956 89
= 112 692
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 689 5962
imp 5963 89
imp 5957 5964
imp 585 5965
all 5966
all 5967
imp 5968 89
imp 5950 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 457 5974
imp 5938 5975
imp 453 5976
all 5977
spec 625 1 1114
spec 624 5 5979
spec 5978 112 5980
spec 5935 17 5981
mp 373 5982 1114
mp 5894 5983 1114
= 5683 17
imp 5985 89
all 5986
imp 5987 89
= 113 5682
imp 5989 89
all 5990
imp 5991 89
+ 593 127
= 128 5993
imp 5994 89
all 5995
imp 5996 89
+ 5993 1
= 5998 5
imp 5999 89
all 6000
imp 6001 89
imp 6002 635
imp 5997 6003
spec 3375 5668 3376
spec 6004 5 6005
+ 17 225
= 6007 5668
spec 5990 225 1114
spec 3144 225 3145
mp 6008 6009 6010
intro 6011
mp 5992 6006 6012
mp 5988 6013 1114
mp 117 5984 6014
* 1868 5
s 6016
= 1756 6017
imp 6018 89
all 6019
imp 6020 89
* 1 6017
+ 6022 586
= 17 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6021 6028
imp 6029 89
= 169 738
imp 6031 89
all 6032
imp 6033 89
imp 1577 292
imp 6034 6035
all 6036
all 6037
imp 6038 89
imp 6030 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
spec 6045 1 1114
imp 1319 5882
imp 1562 6049
all 6050
all 6051
imp 6052 89
imp 5862 6053
imp 6054 89
spec 5842 17 1114
mp 5862 1114 1114
= 225 1260
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 1259 6062
imp 6063 89
= 127 1260
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 1259 6069
imp 6070 89
imp 6064 6071
imp 720 6072
= 225 692
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 689 6078
imp 6079 89
imp 5957 6080
imp 6034 6081
all 6082
spec 6083 5 1114
spec 6073 1 6084
mp 1562 6085 1114
imp 754 6064
imp 720 6087
imp 1577 5957
imp 6034 6089
all 6090
spec 6091 5 1114
spec 6088 1 6092
mp 1562 6093 1114
mp 1319 6094 1114
mp 5875 6086 6095
intro 6096
intro 6097
gen 6098
gen 6099
mp 6052 6057 6100
intro 6101
mp 6055 6056 6102
intro 6103
mp 5844 6048 6104
intro 6105
intro 6106
mp 5886 1114 1114
intro 6108
intro 6109
mp 5888 1114 6110
intro 6111
dne 6112
mp 5886 6107 6113
intro 6114
intro 6057
intro 6116
mp 5888 1114 6117
intro 6118
dne 6119
mp 5862 6115 6120
intro 6121
mp 5889 6122 1114
mp 6047 1114 6123
intro 6124
gen 6125
mp 5891 6015 6126
intro 6127
dne 6128
mp 5847 1114 6129
intro 6130
gen 6131
mp 5732 5815 6132
intro 6133
dne 6134
intro 6135
mp 5673 1114 1114
intro 6137
intro 6138
mp 5675 1114 6139
intro 6140
dne 6141
mp 5673 6136 6142
intro 6143
mp 5667 1114 1114
intro 6145
intro 6146
mp 5675 1114 6147
intro 6148
dne 6149
mp 5667 6144 6150
intro 6151
mp 5676 1114 1114
intro 6153
intro 6154
mp 5678 1114 6155
intro 6156
dne 6157
mp 5676 6152 6158
intro 6159
mp 377 1114 1114
intro 6161
intro 6162
mp 5678 1114 6163
intro 6164
dne 6165
mp 377 6160 6166
intro 6167
mp 5679 6168 1114
mp 5726 1114 6169
intro 6170
gen 6171
mp 5681 5698 6172
intro 6173
dne 6174
gen 6175
gen 6176
gen 6177
gen 6178
mp 716 5664 6179
intro 6180
= 169 127
imp 6182 89
all 6183
imp 6184 89
imp 699 5882
imp 6185 6186
all 6187
all 6188
imp 6189 89
all 6190
imp 6191 89
imp 412 6192
all 6193
= 25 17
imp 6195 89
all 6196
imp 6197 89
spec 6193 5 1114
spec 92 5 1114
mp 6198 6199 6200
intro 6201
= 169 223
imp 6203 89
all 6204
imp 6205 89
imp 6206 6186
all 6207
all 6208
imp 6209 89
all 6210
imp 6211 89
imp 512 6212
imp 6193 6213
all 6214
imp 2411 651
all 6216
all 6217
imp 6218 89
all 6219
imp 6220 89
imp 1144 6221
ind 6193
= 586 5868
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 5866 6228
imp 6229 89
= 0 285
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 283 6235
imp 6236 89
imp 6230 6237
imp 2411 6238
all 6239
all 6240
spec 6219 0 1114
= 169 17
imp 6243 89
all 6244
imp 6245 89
spec 181 5 1114
= 665 0
imp 6248 89
all 6249
imp 6250 89
imp 97 2421
imp 6251 6252
= 224 17
imp 6254 89
all 6255
imp 6256 89
imp 108 2587
imp 6257 6258
all 6259
spec 125 6 1114
spec 6260 0 6261
spec 6253 5 6262
mp 2411 6263 1114
spec 97 5 1114
mp 1144 6264 6265
mp 6246 6247 6266
intro 6267
dne 6268
intro 6269
intro 6270
gen 6271
gen 6272
mp 6241 6242 6273
intro 6274
intro 6275
mp 6222 6223 6276
mp 412 1114 1114
= 169 226
imp 6279 89
all 6280
imp 6281 89
imp 1319 609
imp 6282 6283
all 6284
all 6285
imp 6286 89
all 6287
imp 6288 89
imp 1267 89
all 6290
spec 1357 5 1370
= 169 1755
imp 6293 89
all 6294
imp 6295 89
imp 3409 5964
imp 6296 6297
all 6298
all 6299
imp 6300 89
all 6301
imp 6302 89
* 223 225
s 6304
= 169 6305
imp 6306 89
all 6307
imp 6308 89
* 1 6305
+ 6310 17
= 5 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
imp 6080 5964
imp 683 6319
all 6320
all 6321
imp 6322 89
imp 6318 6323
imp 6324 89
imp 6325 89
all 6326
= 341 225
imp 6328 89
all 6329
imp 6330 89
= 59 586
imp 6332 89
all 6333
imp 6334 89
imp 1482 6335
imp 377 6336
all 6337
* 226 586
s 6339
= 169 6340
imp 6341 89
all 6342
imp 6343 89
* 1 6340
+ 6345 17
= 5 6346
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
imp 6344 6351
imp 6352 89
= 586 1312
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 1310 6358
imp 6359 89
= 112 1312
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 1310 6365
imp 6366 89
imp 6360 6367
imp 1562 6368
all 6369
all 6370
imp 6371 89
imp 6353 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 1482 6377
imp 6338 6378
imp 6331 6379
= 341 586
imp 6381 89
all 6382
imp 6383 89
= 59 593
imp 6385 89
all 6386
imp 6387 89
imp 412 6388
imp 377 6389
all 6390
= 5 856
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 854 6396
imp 6397 89
= 593 3402
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 3400 6403
imp 6404 89
= 112 3402
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 3400 6410
imp 6411 89
imp 6405 6412
imp 585 6413
all 6414
all 6415
imp 6416 89
imp 6398 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 5897 6422
imp 6391 6423
imp 6384 6424
all 6425
= 690 595
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 592 6431
imp 6432 89
imp 6433 609
imp 585 6434
all 6435
all 6436
imp 6437 89
imp 581 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 412 6443
imp 574 6444
imp 567 6445
all 6446
all 6447
spec 625 5 1114
spec 6448 112 6449
spec 6426 17 6450
spec 6380 1 6451
mp 453 6452 1114
= 8 593
imp 6454 89
all 6455
imp 6456 89
imp 6457 6335
imp 377 6458
spec 6459 1 1114
mp 377 6460 1114
= 128 586
imp 6462 89
all 6463
imp 6464 89
imp 1502 108
imp 1430 6466
spec 125 1 1114
spec 124 112 6468
spec 6467 225 6469
mp 457 6470 1114
mp 6465 6471 1114
mp 5897 6461 6472
intro 6473
intro 6474
gen 6475
mp 464 6453 6476
= 3949 127
imp 6478 89
all 6479
imp 6480 89
= 25 690
imp 6482 89
all 6483
imp 6484 89
imp 5422 108
imp 6485 6486
spec 124 586 6468
spec 6487 112 6488
* 223 593
s 6490
= 7 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 5
= 690 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
imp 5401 89
all 6505
imp 6506 89
imp 6504 6507
= 8 738
imp 6509 89
all 6510
imp 6511 89
imp 1319 6512
all 6513
= 8 745
imp 6515 89
all 6516
imp 6517 89
imp 1329 6518
all 6519
all 6520
spec 630 586 1114
spec 6521 225 6522
spec 6514 17 6523
spec 6508 1 6524
mp 1267 6525 1114
mp 6457 6489 6526
mp 6481 6527 1114
mp 457 6477 6528
= 169 1868
imp 6530 89
all 6531
imp 6532 89
imp 1577 6367
imp 6533 6534
all 6535
all 6536
imp 6537 89
all 6538
imp 6539 89
spec 6538 1 1114
= 5 225
imp 6542 89
= 586 2845
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 2843 6548
imp 6549 89
= 127 2845
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 2843 6555
imp 6556 89
imp 6550 6557
imp 2837 6558
= 225 3402
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 3400 6564
imp 6565 89
imp 6405 6566
imp 5834 6567
all 6568
spec 6569 5 1114
spec 6559 1 6570
mp 683 6571 1114
imp 1635 6550
imp 2837 6573
imp 3477 6405
imp 5834 6575
all 6576
spec 6577 5 1114
spec 6574 1 6578
mp 683 6579 1114
mp 3409 6580 1114
mp 6080 6572 6581
intro 6582
imp 3139 89
imp 6584 2421
imp 121 6585
spec 210 5 1114
spec 6586 225 6587
= 665 6
imp 6589 89
all 6590
imp 6591 89
imp 6592 121
spec 400 5 1114
spec 6593 225 6594
mp 6296 6595 1114
mp 3391 6588 6596
mp 6543 6597 1114
mp 683 6583 6598
mp 5964 1114 6599
intro 6600
= 169 2478
imp 6602 89
all 6603
imp 6604 89
+ 2483 17
= 127 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
subst 2522 5 225 1114 2605
* 1755 738
s 6615
= 7 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 5
= 745 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
* 1868 690
s 6630
= 7 6631
imp 6632 89
all 6633
imp 6634 89
* 1 6631
+ 6636 5
= 127 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6635 6642
imp 6643 89
= 224 6616
imp 6645 89
all 6646
imp 6647 89
+ 6621 127
= 745 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6648 6654
imp 6655 89
* 1868 745
s 6657
= 1494 6658
imp 6659 89
all 6660
imp 6661 89
* 1 6658
+ 6663 225
= 721 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6662 6669
imp 6670 89
= 7 6658
imp 6672 89
all 6673
imp 6674 89
+ 6663 5
= 721 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6675 6681
imp 6682 89
= 127 1
imp 6683 6684
imp 6671 6685
* 4101 721
s 6687
= 169 6688
imp 6689 89
all 6690
imp 6691 89
* 1 6688
+ 6693 17
= 728 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6692 6699
imp 6700 89
= 7 6688
imp 6702 89
all 6703
imp 6704 89
+ 6693 5
= 728 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6705 6711
imp 6712 89
imp 6713 104
imp 6701 6714
all 6715
imp 1846 104
imp 1620 6717
all 6718
all 6719
= 1712 314
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 312 6725
imp 6726 89
= 1712 326
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 325 6732
imp 6733 89
imp 6734 104
imp 6727 6735
all 6736
all 6737
all 6738
spec 339 738 1114
spec 6739 690 6740
spec 6720 225 6741
spec 6716 112 6742
spec 6686 1 6743
mp 6656 6744 1114
mp 6629 6745 1114
subst 6644 112 1 6746 1114
intro 6747
* 6 745
s 6749
= 169 6750
imp 6751 89
all 6752
imp 6753 89
* 1 6750
+ 6755 17
= 721 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6754 6761
imp 6762 89
subst 4074 225 5 6614 4076
subst 6763 5 225 6764 1114
mp 6629 6748 6765
subst 6613 225 5 6614 6766
mp 5964 1114 6767
intro 6768
mp 6543 6601 6769
intro 6770
dne 6771
intro 6772
intro 6773
gen 6774
gen 6775
mp 6300 6541 6776
intro 6777
intro 6778
mp 6322 1114 1114
intro 6780
intro 6781
mp 6324 1114 6782
intro 6783
dne 6784
mp 6322 6779 6785
intro 6786
mp 6318 1114 1114
intro 6788
intro 6789
mp 6324 1114 6790
intro 6791
dne 6792
mp 6318 6787 6793
intro 6794
mp 6325 6795 1114
mp 6540 1114 6796
intro 6797
gen 6798
mp 6327 6529 6799
intro 6800
dne 6801
mp 6303 1114 6802
intro 6803
gen 6804
mp 6291 6292 6805
intro 6806
dne 6807
mp 6289 1114 6808
intro 6809
gen 6810
mp 6191 6278 6811
intro 6812
dne 6813
intro 6814
= 25 168
imp 6816 89
all 6817
imp 6818 89
imp 186 108
imp 6819 6820
spec 124 193 6468
spec 6821 17 6822
spec 102 1 1114
mp 102 6823 6824
mp 512 6825 1114
mp 412 6815 6826
intro 6827
intro 6828
gen 6829
mp 6215 6277 6830
mp 6194 6202 6831
intro 6832
intro 6833
intro 6834
gen 6835
gen 6836
gen 6837
gen 6838
mp 664 6181 6839
intro 6840
mp 289 1114 1114
intro 6842
intro 6843
mp 291 1114 6844
intro 6845
dne 6846
+ 5 284
= 6848 127
spec 1428 284 1114
* 5 308
+ 17 6851
= 6852 1
subst 4079 127 285 1114 4081
spec 4016 284 4017
subst 6853 285 127 6854 6855
mp 6849 6850 6856
intro 6857
mp 1430 1114 6858
intro 6859
gen 6860
mp 288 6847 6861
intro 6862
dne 6863
intro 6864
gen 6865
gen 6866
gen 6867
gen 6868
mp 631 6841 6869
intro 6870
* 947 1
* 6305 17
s 6873
= 6872 6874
imp 6875 89
all 6876
imp 6877 89
imp 2526 6878
all 6879
imp 6880 89
all 6881
imp 204 461
imp 377 6883
all 6884
* 2360 1
* 1242 17
s 6887
= 6886 6888
imp 6889 89
all 6890
imp 6891 89
imp 512 6892
all 6893
imp 6894 89
all 6895
imp 6896 89
imp 6885 6897
imp 453 6898
spec 529 17 1114
spec 6899 5 6900
mp 567 6901 1114
mp 574 6902 1114
= 665 6305
imp 6904 89
all 6905
imp 6906 89
+ 6310 112
= 5 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6907 6913
imp 6914 89
imp 699 5964
imp 683 6916
all 6917
all 6918
imp 6919 89
imp 6915 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
* 308 5
s 6926
* 307 225
+ 6928 17
* 6927 6929
+ 225 6930
= 6931 314
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
imp 312 6936
imp 6937 89
* 6340 112
s 6939
* 6339 593
+ 6941 127
* 6940 6942
+ 593 6943
= 6944 595
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 592 6949
imp 6950 89
imp 602 6951
imp 585 6952
all 6953
all 6954
imp 6955 89
imp 6938 6956
imp 6957 89
s 293
* 278 127
+ 6960 5
* 6959 6961
+ 127 6962
spec 6923 6963 1114
= 25 307
imp 6965 89
all 6966
imp 6967 89
imp 121 6592
spec 175 5 1114
spec 6969 278 6970
= 128 307
imp 6972 89
all 6973
imp 6974 89
= 25 127
imp 6976 89
all 6977
imp 6978 89
= 113 225
imp 6980 89
all 6981
imp 6982 89
imp 1502 121
imp 6983 6984
= 128 17
imp 6986 89
all 6987
imp 6988 89
imp 108 635
imp 6989 6990
all 6991
spec 125 5 1114
spec 6992 112 6993
spec 6985 278 6994
mp 6979 6995 1114
+ 1182 1
= 6997 307
imp 6998 89
all 6999
imp 7000 89
= 128 1182
imp 7002 89
all 7003
imp 7004 89
= 1459 1211
imp 7006 89
all 7007
imp 7008 89
+ 1211 1
= 7010 5
imp 7011 89
all 7012
imp 7013 89
imp 7014 1502
imp 7009 7015
spec 1516 1145 1517
spec 7016 278 7017
= 112 1145
imp 6684 1502
spec 110 112 1114
spec 7020 1145 7021
= 1 1182
spec 56 112 1114
refl 1145
law 7025
subst 7023 1145 112 7024 7026
mp 7019 7022 7027
mp 7005 7018 7028
= 128 127
imp 7030 89
all 7031
imp 7032 89
= 341 246
imp 7034 89
all 7035
imp 7036 89
= 341 223
imp 7038 89
all 7039
imp 7040 89
= 7010 231
imp 7042 89
all 7043
imp 7044 89
imp 1502 7045
imp 7041 7046
= 341 226
imp 7048 89
all 7049
imp 7050 89
+ 898 1
= 7052 5699
imp 7053 89
all 7054
imp 7055 89
imp 108 7056
imp 7051 7057
all 7058
= 7052 148
imp 7060 89
all 7061
imp 7062 89
imp 108 7063
imp 567 7064
all 7065
all 7066
spec 157 51 1114
spec 7067 168 7068
spec 7059 112 7069
spec 7047 112 7070
spec 345 17 1114
mp 7037 7071 7072
spec 92 112 1114
mp 7033 7073 7074
mp 7001 7029 7075
mp 6975 6996 7076
mp 6968 6971 7077
mp 312 1114 7078
* 1 6961
+ 7080 127
* 7081 279
+ 7082 5
= 6963 7083
spec 6933 7081 1114
s 544
* 7086 6929
+ 225 7087
* 1 6929
+ 7089 225
* 7090 308
+ 7091 17
= 7088 7092
* 6305 1
s 7094
* 6304 586
+ 7096 5
* 7095 7097
+ 586 7098
* 1 7097
+ 7100 586
* 7101 6305
+ 7102 5
= 7099 7103
all 7104
* 6340 1
s 7106
* 6339 17
+ 7108 5
* 7107 7109
+ 17 7110
* 1 7109
+ 7112 17
* 7113 6340
+ 7114 5
= 7111 7115
all 7116
all 7117
spec 542 278 1114
spec 7118 127 7119
spec 7105 5 7120
spec 7093 1 7121
mp 7084 7085 7122
intro 7123
mp 6935 7079 7124
intro 7125
mp 6938 1114 7126
* 588 1
= 7128 6943
imp 7129 89
all 7130
imp 7131 89
* 850 1
= 7133 5
imp 7134 89
all 7135
imp 7136 89
+ 690 5
= 7138 856
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 854 7143
imp 7144 89
imp 7137 7145
imp 863 7146
+ 7096 112
* 6874 7148
* 785 1
= 7150 5
imp 7151 89
all 7152
imp 7153 89
+ 738 5
= 7155 1530
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 1529 7160
imp 7161 89
imp 7154 7162
imp 1537 7163
all 7164
* 740 1
= 7166 5
imp 7167 89
all 7168
imp 7169 89
+ 745 5
= 7171 1080
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 1079 7176
imp 7177 89
imp 7170 7178
imp 1087 7179
all 7180
all 7181
+ 721 5
= 7183 314
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 312 7188
imp 7189 89
imp 548 7190
imp 5554 7191
all 7192
all 7193
all 7194
spec 562 586 1114
spec 7195 225 7196
spec 7182 5 7197
spec 7165 1 7198
spec 7147 7149 7199
mp 602 7200 1114
= 7128 6940
imp 7202 89
all 7203
imp 7204 89
* 1755 593
s 7206
* 7207 127
s 7208
= 7133 7209
imp 7210 89
all 7211
imp 7212 89
* 7209 5
= 7133 7214
imp 7215 89
all 7216
imp 7217 89
imp 7213 7218
= 7150 17
imp 7220 89
all 7221
imp 7222 89
= 7150 69
imp 7224 89
all 7225
imp 7226 89
imp 7223 7227
all 7228
spec 397 947 1114
spec 7229 6874 7230
spec 7219 7148 7231
= 7 586
imp 7233 89
all 7234
imp 7235 89
* 979 1
= 7237 7209
imp 7238 89
all 7239
imp 7240 89
imp 7236 7241
spec 7242 5 1114
mp 585 7243 1114
mp 7205 7232 7244
mp 7132 7201 7245
intro 7246
intro 7247
gen 7248
gen 7249
mp 6955 7127 7250
intro 7251
mp 6958 6964 7252
intro 7253
mp 6925 1114 7254
intro 7255
gen 7256
mp 6882 6903 7257
intro 7258
dne 7259
intro 7260
intro 7261
intro 7262
gen 7263
gen 7264
gen 7265
gen 7266
mp 626 6871 7267
intro 7268
mp 312 1114 1114
intro 7270
intro 7271
mp 320 1114 7272
intro 7273
dne 7274
mp 312 1114 7275
mp 318 1114 1114
intro 7277
intro 7278
mp 320 1114 7279
intro 7280
dne 7281
+ 586 17
= 7283 6908
imp 7284 89
all 7285
imp 7286 89
= 7094 17
imp 7288 89
all 7289
+ 593 112
+ 6345 127
= 7291 7292
imp 7293 89
all 7294
imp 7295 89
* 8 6305
+ 7297 112
= 7283 7298
spec 7294 8 1114
* 18 6340
+ 7301 127
= 3143 7302
* 5 6305
+ 7304 112
= 1 593
refl 586
law 7307
subst 7306 586 7305 1114 7308
* 17 6340
+ 7310 127
+ 7311 1
= 7312 7302
* 6340 5
= 1 7314
refl 7094
law 7316
subst 7315 7094 17 1114 7317
subst 1381 17 7094 7318 1383
+ 7311 7314
= 7320 1
* 127 225
* 1 7322
* 1 225
* 5 7322
* 5 225
+ 7326 112
+ 7325 7327
+ 5 7328
+ 7324 7329
+ 7323 7330
+ 1 7331
= 1 7302
= 7302 1
+ 7325 7326
+ 5 7335
+ 7324 7336
+ 7323 7337
+ 1 7338
+ 7339 112
* 225 586
* 5 7341
* 5 586
* 17 7341
* 17 586
+ 7344 7345
+ 17 7346
+ 7343 7347
+ 7342 7348
+ 5 7349
+ 7350 127
= 7351 1
+ 7338 112
+ 1 7353
+ 7349 127
+ 5 7355
= 7356 8
= 7355 1
+ 7337 112
+ 7323 7359
+ 7348 127
+ 7342 7361
+ 7342 1
= 7362 7363
= 7361 1
+ 7336 112
+ 7324 7366
+ 7347 127
+ 7343 7368
+ 7343 1
= 7369 7370
= 7368 1
+ 7335 112
+ 5 7373
+ 7346 127
+ 17 7375
= 7376 25
+ 7346 1
+ 7345 1
+ 7344 7379
= 7378 7380
* 586 593
* 112 7382
+ 7383 5
+ 7384 1
+ 7383 8
= 7385 7386
all 7387
spec 23 7325 1114
spec 7388 7326 7389
spec 7381 112 7390
refl 7374
law 7392
subst 7377 7373 7328 7391 7393
+ 7347 1
+ 17 7378
= 7395 7396
spec 4064 7335 4065
spec 7397 112 7398
subst 7372 7374 7329 7394 7399
refl 7367
law 7401
subst 7371 7366 7329 7400 7402
+ 7348 1
+ 7343 7395
= 7404 7405
* 17 593
+ 7407 5
+ 7408 1
+ 7407 8
= 7409 7410
all 7411
spec 23 7324 1114
spec 7412 7336 7413
spec 7406 112 7414
subst 7365 7367 7330 7403 7415
refl 7360
law 7417
subst 7364 7359 7330 7416 7418
+ 7349 1
+ 7342 7404
= 7420 7421
* 17 7382
+ 7423 5
+ 7424 1
+ 7423 8
= 7425 7426
all 7427
spec 23 7323 1114
spec 7428 7337 7429
spec 7422 112 7430
subst 7358 7360 7331 7419 7431
refl 7354
law 7433
subst 7357 7353 7331 7432 7434
+ 7350 1
+ 5 7420
= 7436 7437
spec 22 7338 4005
spec 7438 112 7439
subst 7352 7354 7332 7435 7440
= 7302 1397
= 7301 1
+ 7322 225
+ 51 7444
* 13 7445
+ 7341 586
+ 51 7447
* 755 7448
= 7449 1
+ 7323 7324
+ 1 7451
+ 7452 7336
+ 7342 7343
+ 5 7454
+ 7455 7347
= 7456 1
+ 7451 7336
+ 1 7458
+ 7454 7347
+ 5 7460
= 7461 8
+ 7454 1
+ 7342 7370
= 7463 7464
spec 7428 7324 7429
spec 7465 7336 7466
refl 7459
law 7468
subst 7462 7458 7338 7467 7469
+ 7455 1
+ 5 7463
= 7471 7472
spec 22 7451 4005
spec 7473 7336 7474
subst 7457 7459 7339 7470 7475
* 1 7445
* 5 7445
+ 7477 7478
* 5 7448
* 17 7448
+ 7480 7481
= 7482 1
+ 7452 7478
+ 7455 7481
= 7485 7471
= 7481 1
* 5 51
* 5 7444
+ 7488 7489
* 17 51
* 17 7447
+ 7491 7492
= 7493 1
+ 5 7489
+ 17 7492
= 7496 25
+ 7341 1
* 17 7498
+ 7344 70
= 7499 7500
* 112 8
+ 148 386
= 7502 7503
all 7504
spec 74 5 1114
spec 7505 7322 7506
spec 7501 225 7507
refl 7495
law 7509
subst 7497 7489 7335 7508 7510
+ 1 7492
= 7493 7512
spec 53 5 1114
refl 7490
law 7515
subst 7513 7488 5 7514 7516
subst 7494 7495 7336 7511 7517
* 17 341
+ 7491 70
= 7519 7520
spec 7505 51 7506
spec 7521 7444 7522
subst 7487 7490 7336 7518 7523
refl 7484
law 7525
subst 7486 7478 7336 7524 7526
+ 1 7481
= 7482 7528
= 7480 1
* 1 7444
+ 52 7531
* 5 7447
+ 7488 7533
= 7534 1
+ 1 7531
+ 5 7533
= 7537 8
* 5 7498
+ 7342 59
= 7539 7540
spec 74 1 1114
spec 73 7322 7542
spec 7541 225 7543
refl 7536
law 7545
subst 7538 7531 7451 7544 7546
+ 1 7533
= 7534 7548
spec 53 1 1114
refl 7532
law 7551
subst 7549 52 1 7550 7552
subst 7535 7536 7452 7547 7553
* 5 341
+ 7488 59
= 7555 7556
spec 73 51 7542
spec 7557 7444 7558
subst 7530 7532 7452 7554 7559
refl 7479
law 7561
subst 7529 7477 7452 7560 7562
subst 7483 7484 7453 7527 7563
* 755 1
+ 59 70
= 7565 7566
spec 80 1 1114
spec 79 5 7568
spec 7567 7445 7569
subst 7450 7479 7453 7564 7570
subst 7450 7453 7339 7476 7571
* 13 6305
* 755 6340
= 7574 7565
= 6340 1
+ 7444 51
+ 7447 51
= 7578 1
+ 51 225
+ 7322 7580
+ 7341 341
+ 51 7498
= 7582 7583
+ 7382 8
+ 7382 1
+ 5 7586
= 7585 7587
all 7588
spec 34 7322 1114
spec 7589 51 7590
spec 7584 225 7591
+ 225 51
+ 7322 7593
+ 7341 3960
= 7595 7498
+ 1 586
= 1505 7597
spec 15 225 1114
spec 7598 51 7599
refl 7594
law 7601
subst 7596 7593 7580 7600 7602
+ 7447 1
+ 7341 1505
= 7604 7605
+ 7382 5
+ 7607 1
= 7608 7585
all 7609
spec 23 7322 1114
spec 7610 225 7611
spec 7606 51 7612
subst 7579 7594 7581 7603 7613
subst 7579 7581 7445 7592 7614
s 7444
= 1 7578
+ 7444 0
s 7618
+ 7447 0
s 7620
= 7621 193
add0 7444
law 7623
refl 7619
law 7625
subst 7622 7618 7444 7624 7626
addS 7444 0
law 7628
subst 7579 7619 7616 7627 7629
refl 7577
law 7631
subst 7617 7577 7616 7630 7632
= 6340 193
= 6339 1
+ 51 127
* 7636 225
* 7580 586
= 7638 1
+ 225 7322
spec 7598 7322 7599
+ 1211 7322
+ 1039 7341
+ 1 7341
= 7643 7644
spec 56 225 1114
refl 7642
law 7647
subst 7645 1211 225 7646 7648
* 7580 1
* 225 1
+ 55 7651
= 7650 7652
+ 51 5
* 7654 1
+ 55 59
= 7655 7656
all 7657
spec 80 51 1114
spec 7658 127 7659
spec 7653 225 7660
subst 7639 7642 7640 7649 7661
subst 7639 7640 7444 7641 7662
* 1 586
= 6339 7664
= 226 1
= 1459 4072
spec 15 127 1114
spec 7667 51 7668
= 1 7593
= 7593 1
+ 225 0
s 7672
= 7673 193
add0 127
law 7675
refl 1405
law 7677
subst 7674 1404 127 7676 7678
addS 127 0
law 7680
subst 7671 1405 223 7679 7681
refl 1392
law 7683
subst 7670 1392 223 7682 7684
subst 7666 1392 7636 7669 7685
refl 6304
law 7687
subst 7665 223 7636 7686 7688
subst 7635 7637 7444 7663 7689
refl 6305
law 7691
subst 7634 6304 7444 7690 7692
subst 7576 7616 7577 7633 7693
subst 7576 7577 7445 7615 7694
refl 7573
law 7696
subst 7575 6305 7445 7695 7697
= 7301 6345
refl 7297
law 7700
subst 7699 8 13 4018 7701
subst 7443 7573 7446 7698 7702
subst 7443 7446 7339 7572 7703
refl 7298
law 7705
subst 7442 7297 7339 7704 7706
subst 7334 7340 7332 7441 7707
subst 7333 7298 7332 7708 7706
+ 7329 7452
+ 7345 127
+ 7344 7711
+ 17 7712
+ 7713 7455
= 7714 1
+ 7324 7328
+ 7323 7716
+ 1 7717
+ 5 7718
+ 7343 7712
+ 7342 7720
+ 5 7721
+ 17 7722
= 7723 1
+ 5 7717
+ 1 7725
+ 17 7721
+ 5 7727
= 7728 8
= 7727 1
+ 5 7716
+ 7323 7731
+ 17 7720
+ 7342 7733
= 7734 7363
+ 17 7370
+ 7343 25
= 7736 7737
spec 4030 7324 4031
spec 7738 7328 7739
refl 7732
law 7741
subst 7735 7731 7330 7740 7742
+ 17 7363
+ 7342 25
= 7744 7745
spec 4030 7323 4031
spec 7746 7716 7747
subst 7730 7732 7331 7743 7748
refl 7726
law 7750
subst 7729 7725 7331 7749 7751
spec 32 7717 4032
subst 7724 7726 7332 7752 7753
+ 7328 7452
+ 5 7755
+ 7712 7455
+ 17 7757
= 7758 25
= 7757 1
+ 7324 7327
+ 7323 7761
+ 1 7762
+ 7325 7763
+ 7343 7711
+ 7342 7765
+ 5 7766
+ 7344 7767
= 7768 1
+ 7325 7762
+ 1 7770
+ 7344 7766
+ 5 7772
= 7773 8
= 7772 1
+ 7325 7761
+ 7323 7776
+ 7344 7765
+ 7342 7778
= 7779 7363
+ 7344 7370
+ 7344 1
+ 7343 7782
= 7781 7783
+ 7383 1
+ 5 7785
= 7386 7786
all 7787
spec 34 7325 1114
spec 7788 7324 7789
spec 7784 7327 7790
refl 7777
law 7792
subst 7780 7776 7716 7791 7793
+ 7344 7363
+ 7342 7782
= 7795 7796
spec 7788 7323 7789
spec 7797 7761 7798
subst 7775 7777 7717 7794 7799
refl 7771
law 7801
subst 7774 7770 7717 7800 7802
+ 7344 8
+ 5 7782
= 7804 7805
spec 7788 1 7789
spec 7806 7762 7807
subst 7769 7771 7718 7803 7808
+ 7327 7452
+ 7325 7810
+ 7711 7455
+ 7344 7812
= 7813 7782
= 7812 1
+ 7324 112
+ 7323 7816
+ 1 7817
+ 7326 7818
+ 7343 127
+ 7342 7820
+ 5 7821
+ 7345 7822
= 7823 1
+ 7326 7817
+ 1 7825
+ 7345 7821
+ 5 7827
= 7828 8
= 7827 1
+ 7326 7816
+ 7323 7831
+ 7345 7820
+ 7342 7833
= 7834 7363
+ 7345 7370
+ 7343 7379
= 7836 7837
* 112 593
+ 7839 8
+ 7839 1
+ 5 7841
= 7840 7842
all 7843
spec 34 7326 1114
spec 7844 7324 7845
spec 7838 112 7846
refl 7832
law 7848
subst 7835 7831 7761 7847 7849
+ 7345 7363
+ 7342 7379
= 7851 7852
spec 7844 7323 7845
spec 7853 7816 7854
subst 7830 7832 7762 7850 7855
refl 7826
law 7857
subst 7829 7825 7762 7856 7858
+ 7345 8
+ 5 7379
= 7860 7861
spec 7844 1 7845
spec 7862 7817 7863
subst 7824 7826 7763 7859 7864
+ 112 7452
+ 7326 7866
+ 127 7455
+ 7345 7868
= 7869 7379
= 7868 1
+ 112 7451
+ 1 7872
+ 127 7454
+ 5 7874
= 7875 8
= 7874 1
+ 112 7324
+ 7323 7878
+ 127 7343
+ 7342 7880
= 7881 7363
spec 1398 7324 1399
refl 7879
law 7884
subst 7882 7878 7816 7883 7885
+ 127 7363
+ 7342 128
= 7887 7888
spec 4052 7323 4053
spec 7889 7324 7890
subst 7877 7879 7817 7886 7891
refl 7873
law 7893
subst 7876 7872 7817 7892 7894
spec 4048 7451 4054
subst 7871 7873 7818 7895 7896
refl 7867
law 7898
subst 7870 7866 7818 7897 7899
+ 7711 1
+ 7345 128
= 7901 7902
+ 7839 5
+ 7904 1
= 7905 7840
all 7906
spec 23 7326 1114
spec 7907 112 7908
spec 7903 7452 7909
subst 7815 7867 7819 7900 7910
subst 7815 7819 7763 7865 7911
refl 7811
law 7913
subst 7814 7810 7763 7912 7914
+ 7712 1
+ 7344 7901
= 7916 7917
spec 7388 7327 7389
spec 7918 7452 7919
subst 7760 7811 7764 7915 7920
subst 7760 7764 7718 7809 7921
refl 7756
law 7923
subst 7759 7755 7718 7922 7924
+ 7713 1
+ 17 7916
= 7926 7927
spec 4064 7328 4065
spec 7928 7452 7929
subst 7715 7756 7719 7925 7930
subst 7715 7719 7332 7754 7931
+ 7329 7094
+ 7713 7314
= 7934 7926
= 7314 1
* 7445 1
* 7448 5
= 7938 1
* 7444 1
+ 55 7940
* 51 5
* 7447 5
+ 7942 7943
= 7944 1
+ 1 7940
+ 5 7943
= 7947 8
= 7943 1
* 7322 1
+ 7950 7651
* 7341 5
* 586 5
+ 7952 7953
= 7954 1
+ 7323 7651
+ 7342 7953
= 7957 7363
* 586 1
= 7959 7664
spec 66 225 1114
spec 7960 1 7961
refl 7956
law 7963
subst 7958 7651 7324 7962 7964
+ 1 7953
= 7954 7966
= 7952 1
* 127 7324
* 225 7343
= 7970 1
* 1 127
* 7972 225
* 7326 1
* 5 7651
= 7974 7975
spec 86 1 1114
spec 85 127 7977
spec 7976 225 7978
* 127 1
* 7980 225
* 225 5
* 7982 586
= 7983 7664
= 7651 7324
spec 66 127 1114
spec 7985 1 7986
refl 7981
law 7988
subst 7984 7980 7972 7987 7989
= 1 7983
* 7982 1
* 225 59
= 7992 7993
* 7953 1
* 586 59
= 7995 7996
all 7997
spec 86 127 1114
spec 7998 1 7999
spec 7994 225 8000
subst 7991 7981 7969 8001 7989
subst 7971 7981 7973 7990 8002
subst 7971 7973 7323 7979 8003
* 127 7651
* 225 7953
= 8006 7651
refl 8005
law 8008
subst 8007 7651 7324 7962 8009
* 7341 1
* 225 7959
= 8011 8012
spec 7998 225 7999
spec 8013 1 8014
subst 7968 8005 7969 8010 8015
subst 7968 7969 7323 8004 8016
refl 7951
law 8018
subst 7967 7950 7323 8017 8019
subst 7955 7956 7451 7965 8020
* 7447 1
+ 8011 7959
= 8022 8023
* 7607 1
* 7382 1
+ 8026 59
= 8025 8027
all 8028
spec 80 7322 1114
spec 8029 225 8030
spec 8024 1 8031
subst 7949 7951 7451 8021 8032
refl 7946
law 8034
subst 7948 7940 7451 8033 8035
+ 1 7943
= 7944 8037
spec 56 1 1114
refl 7941
law 8040
subst 8038 55 1 8039 8041
subst 7945 7946 7452 8036 8042
* 7448 1
+ 55 8022
= 8044 8045
spec 7658 7444 7659
spec 8046 1 8047
subst 7939 7941 7452 8043 8048
= 7314 64
subst 8050 6305 7445 7695 7317
subst 7936 7937 7452 8049 8051
refl 7933
law 8053
subst 7935 7094 7452 8052 8054
+ 1 7314
= 7320 8056
= 7311 1
= 7311 1397
= 7310 1
= 7310 70
refl 7304
law 8062
subst 8061 6305 7445 7695 8063
subst 8060 7478 7336 7524 8064
refl 7305
law 8066
subst 8059 7304 7336 8065 8067
subst 8058 7366 7329 7400 8068
+ 7305 7094
refl 8070
law 8071
subst 8057 7305 7329 8069 8072
subst 7321 7933 7710 8055 8073
subst 7321 7710 7332 7932 8074
subst 7321 7332 7298 7709 8075
subst 7313 7094 17 7319 8076
subst 7303 7305 586 7309 8077
mp 7299 7300 8078
intro 8079
mp 7296 1114 8080
intro 8081
gen 8082
mp 7290 1114 8083
intro 8084
dne 8085
mp 7287 1114 8086
intro 8087
gen 8088
mp 317 7282 8089
intro 8090
dne 8091
mp 553 7276 8092
intro 8093
intro 8094
intro 8095
gen 8096
gen 8097
gen 8098
gen 8099
gen 8100
mp 563 7269 8101
intro 8102
* 127 112
+ 8104 17
* 666 8105
+ 112 8106
= 8107 1
* 5 112
* 1 8109
* 17 112
* 1 8111
* 112 112
* 17 8113
* 1 8114
+ 17 8111
+ 5 8116
+ 8115 8117
+ 8112 8118
+ 8110 8119
+ 64 8120
* 5 8105
+ 8122 112
* 8123 223
+ 8124 17
= 1 8125
= 8125 1
+ 8115 8116
+ 8112 8128
+ 8110 8129
+ 64 8130
+ 8131 5
* 5 17
* 17 127
* 5 8134
* 112 127
* 5 8136
* 127 127
* 112 8138
* 5 8139
+ 112 8136
+ 8140 8141
+ 8137 8142
+ 8135 8143
+ 8133 8144
+ 8145 17
= 8146 1
+ 8130 5
+ 64 8148
+ 8144 17
+ 8133 8150
+ 8133 1
= 8151 8152
= 8150 1
+ 8129 5
+ 8110 8155
+ 8143 17
+ 8135 8157
+ 8135 1
= 8158 8159
= 8157 1
+ 8128 5
+ 8112 8162
+ 8142 17
+ 8137 8164
+ 8137 1
= 8165 8166
= 8164 1
+ 8116 5
+ 8115 8169
+ 8141 17
+ 8140 8171
+ 8140 1
= 8172 8173
= 8171 1
+ 5 8111
+ 17 8176
+ 112 25
+ 17 113
= 8178 8179
all 4048
spec 34 17 1114
spec 8181 5 8182
spec 8180 8111 8183
+ 8111 5
+ 17 8185
+ 8136 17
+ 112 8187
= 8188 113
+ 8136 1
+ 1 8136
= 8190 8191
spec 15 8111 1114
spec 8192 5 8193
refl 8186
law 8195
subst 8189 8185 8176 8194 8196
+ 8141 1
+ 112 8190
= 8198 8199
+ 5803 1
= 8201 4046
all 8202
spec 23 17 1114
spec 8203 8111 8204
spec 8200 5 8205
subst 8175 8186 8177 8197 8206
subst 8175 8177 8117 8184 8207
refl 8170
law 8209
subst 8174 8169 8117 8208 8210
+ 8142 1
+ 8140 8198
= 8212 8213
* 225 225
* 127 8215
* 17 8216
+ 8217 5
+ 8218 1
+ 8217 8
= 8219 8220
all 8221
spec 23 8115 1114
spec 8222 8116 8223
spec 8214 5 8224
subst 8168 8170 8118 8211 8225
refl 8163
law 8227
subst 8167 8162 8118 8226 8228
+ 8143 1
+ 8137 8212
= 8230 8231
* 17 7322
+ 8233 5
+ 8234 1
+ 8233 8
= 8235 8236
all 8237
spec 23 8112 1114
spec 8238 8128 8239
spec 8232 5 8240
subst 8161 8163 8119 8229 8241
refl 8156
law 8243
subst 8160 8155 8119 8242 8244
+ 8144 1
+ 8135 8230
= 8246 8247
* 112 225
* 17 8249
+ 8250 5
+ 8251 1
+ 8250 8
= 8252 8253
all 8254
spec 23 8110 1114
spec 8255 8129 8256
spec 8248 5 8257
subst 8154 8156 8120 8245 8258
refl 8149
law 8260
subst 8153 8148 8120 8259 8261
+ 8145 1
+ 8133 8246
= 8263 8264
+ 8185 1
+ 8111 8
= 8266 8267
all 8268
spec 23 64 1114
spec 8269 8130 8270
spec 8265 5 8271
subst 8147 8149 8121 8262 8272
= 8125 42
= 8124 1
+ 8112 17
+ 64 8276
* 8277 1394
+ 8137 112
+ 8133 8279
* 8280 7636
= 8281 1
+ 64 8110
+ 8283 8129
+ 8133 8135
+ 8285 1
+ 8133 8159
= 8286 8287
spec 8269 8110 8270
spec 8288 8129 8289
* 64 1394
* 8276 1394
+ 8291 8292
* 8133 7636
* 8279 7636
+ 8294 8295
= 8296 1
+ 8283 8292
+ 8285 8295
= 8299 8286
= 8295 1
+ 8112 8115
+ 8302 8116
+ 8137 8140
+ 8304 1
+ 8137 8173
= 8305 8306
spec 8238 8115 8239
spec 8307 8116 8308
* 8112 1394
* 17 1394
+ 8310 8311
* 8137 7636
* 112 7636
+ 8313 8314
= 8315 1
+ 8302 8311
+ 8304 8314
= 8318 8305
= 8314 1
+ 7491 8111
* 112 51
+ 8322 8136
= 8323 8191
spec 53 17 1114
refl 8321
law 8326
subst 8324 7491 17 8325 8327
* 112 341
+ 8322 386
= 8329 8330
* 127 8
* 127 5
+ 8333 7980
= 8332 8334
all 8335
spec 74 17 1114
spec 8336 51 8337
spec 8331 112 8338
subst 8320 8321 8116 8328 8339
refl 8317
law 8341
subst 8319 8311 8116 8340 8342
+ 1 8314
= 8315 8344
= 8313 1
* 8112 51
* 8112 112
+ 8347 8348
* 8137 51
* 8137 127
+ 8350 8351
= 8352 1
+ 8112 8348
+ 8137 8351
= 8355 8166
= 8351 1
* 8111 112
* 1 8358
* 8136 127
* 5 8360
= 8361 59
* 8136 1
* 112 7980
= 8363 8364
* 8333 1
* 127 59
= 8366 8367
all 8368
spec 86 17 1114
spec 8369 112 8370
spec 8365 112 8371
refl 8359
law 8373
subst 8362 8358 8114 8372 8374
* 8137 1
* 5 8363
= 8376 8377
spec 85 8111 7977
spec 8378 112 8379
subst 8357 8359 8115 8375 8380
refl 8354
law 8382
subst 8356 8348 8115 8381 8383
+ 1 8351
= 8352 8385
spec 53 8112 1114
refl 8349
law 8388
subst 8386 8347 8112 8387 8389
subst 8353 8354 8302 8384 8390
* 8137 341
+ 8350 8376
= 8392 8393
* 8233 8
* 8233 5
* 8233 1
+ 8396 8397
= 8395 8398
all 8399
spec 74 8112 1114
spec 8400 51 8401
spec 8394 112 8402
subst 8346 8349 8302 8391 8403
refl 8312
law 8405
subst 8345 8310 8302 8404 8406
subst 8316 8317 8303 8343 8407
* 8279 1
+ 8376 386
= 8409 8410
* 8234 1
+ 8397 59
= 8412 8413
all 8414
spec 80 8112 1114
spec 8415 17 8416
spec 8411 1394 8417
subst 8301 8312 8303 8408 8418
subst 8301 8303 8129 8309 8419
refl 8298
law 8421
subst 8300 8292 8129 8420 8422
+ 1 8295
= 8296 8424
= 8294 1
* 64 51
* 64 112
+ 8427 8428
* 8133 51
* 8133 127
+ 8430 8431
= 8432 1
+ 64 8428
+ 8133 8431
= 8435 8152
* 8133 1
* 5 70
= 8437 8438
spec 85 5 7977
spec 8439 112 8440
refl 8434
law 8442
subst 8436 8428 8110 8441 8443
+ 1 8431
= 8432 8445
spec 53 64 1114
refl 8429
law 8448
subst 8446 8427 64 8447 8449
subst 8433 8434 8283 8444 8450
* 8133 341
+ 8430 8437
= 8452 8453
* 8111 8
* 8111 5
* 8111 1
+ 8456 8457
= 8455 8458
all 8459
spec 74 64 1114
spec 8460 51 8461
spec 8454 112 8462
subst 8426 8429 8283 8451 8463
refl 8293
law 8465
subst 8425 8291 8283 8464 8466
subst 8297 8298 8284 8423 8467
* 8280 1
+ 8437 8409
= 8469 8470
* 8185 1
+ 8457 59
= 8472 8473
all 8474
spec 80 64 1114
spec 8475 8276 8476
spec 8471 1394 8477
subst 8282 8293 8284 8468 8478
subst 8282 8284 8131 8290 8479
* 8277 246
* 8280 223
= 8482 8469
refl 8481
law 8484
subst 8483 246 1394 1418 8485
* 1 223
= 8124 8487
= 8123 1
+ 64 8112
+ 8490 17
+ 8133 8137
+ 8492 1
+ 8133 8166
= 8493 8494
spec 8269 8112 8270
spec 8495 17 8496
= 8123 3143
= 8122 1
* 1 8176
* 5 25
+ 8133 59
= 8501 8502
spec 73 5 7542
spec 8503 8111 8504
= 8122 59
= 8105 1
= 8105 42
= 7980 7972
spec 66 112 1114
spec 8509 17 8510
refl 532
law 8512
subst 8508 442 8111 8511 8513
subst 8507 8185 8176 8194 8514
refl 535
law 8516
subst 8506 532 8176 8515 8517
subst 8499 8500 8490 8505 8518
refl 536
law 8520
subst 8498 535 8490 8519 8521
subst 8489 8491 8277 8497 8522
refl 537
law 8524
subst 8488 536 8277 8523 8525
subst 8275 8481 8278 8486 8526
subst 8275 8278 8131 8480 8527
refl 538
law 8529
subst 8274 537 8131 8528 8530
subst 8127 8132 8121 8273 8531
subst 8126 538 8121 8532 8530
+ 8115 8176
+ 8112 8534
+ 8110 8535
+ 64 8536
+ 17 8537
+ 17 8136
+ 8140 8539
+ 8137 8540
+ 8135 8541
+ 8133 8542
+ 112 8543
= 8544 1
+ 17 8536
+ 64 8546
+ 112 8542
+ 8133 8548
= 8549 8152
= 8548 1
+ 17 8535
+ 8110 8552
+ 112 8541
+ 8135 8554
= 8555 8159
= 8554 1
+ 17 8534
+ 8112 8558
+ 112 8540
+ 8137 8560
= 8561 8166
= 8560 1
+ 8115 8177
+ 112 8539
+ 8140 8565
= 8566 8173
refl 8564
law 8568
subst 8567 8177 8117 8184 8569
+ 112 8173
+ 8140 113
= 8571 8572
spec 8181 8115 8182
spec 8573 8176 8574
subst 8563 8564 8118 8570 8575
refl 8559
law 8577
subst 8562 8558 8118 8576 8578
+ 112 8166
+ 8137 113
= 8580 8581
spec 8181 8112 8182
spec 8582 8534 8583
subst 8557 8559 8119 8579 8584
refl 8553
law 8586
subst 8556 8552 8119 8585 8587
+ 112 8159
+ 8135 113
= 8589 8590
spec 8181 8110 8182
spec 8591 8535 8592
subst 8551 8553 8120 8588 8593
refl 8547
law 8595
subst 8550 8546 8120 8594 8596
+ 112 8152
+ 8133 113
= 8598 8599
spec 8181 64 8182
spec 8600 8536 8601
subst 8545 8547 8121 8597 8602
= 8107 113
= 8106 1
* 1 112
+ 1 8606
+ 51 8607
* 8608 8176
* 5 127
+ 5 8610
+ 51 8611
* 8612 8539
= 8613 1
+ 8110 8302
+ 64 8615
+ 8176 8616
+ 8135 8304
+ 8133 8618
+ 8539 8619
= 8620 1
+ 8115 8111
+ 8112 8622
+ 8110 8623
+ 64 8624
+ 5 8625
+ 8140 8136
+ 8137 8627
+ 8135 8628
+ 8133 8629
+ 17 8630
= 8631 1
+ 5 8624
+ 64 8633
+ 17 8629
+ 8133 8635
= 8636 8152
= 8635 1
+ 5 8623
+ 8110 8639
+ 17 8628
+ 8135 8641
= 8642 8159
= 8641 1
+ 5 8622
+ 8112 8645
+ 17 8627
+ 8137 8647
= 8648 8166
+ 17 8173
+ 8140 25
= 8650 8651
spec 4030 8115 4031
spec 8652 8111 8653
refl 8646
law 8655
subst 8649 8645 8534 8654 8656
+ 17 8166
+ 8137 25
= 8658 8659
spec 4030 8112 4031
spec 8660 8622 8661
subst 8644 8646 8535 8657 8662
refl 8640
law 8664
subst 8643 8639 8535 8663 8665
+ 17 8159
+ 8135 25
= 8667 8668
spec 4030 8110 4031
spec 8669 8623 8670
subst 8638 8640 8536 8666 8671
refl 8634
law 8673
subst 8637 8633 8536 8672 8674
+ 17 8152
+ 8133 25
= 8676 8677
spec 4030 64 4031
spec 8678 8624 8679
subst 8632 8634 8537 8675 8680
+ 8111 8616
+ 5 8682
+ 8136 8619
+ 17 8684
= 8685 25
= 8684 1
+ 8111 8615
+ 64 8688
+ 8136 8618
+ 8133 8690
= 8691 8152
= 8690 1
+ 8111 8302
+ 8110 8694
+ 8136 8304
+ 8135 8696
= 8697 8159
= 8696 1
+ 8111 8115
+ 8112 8700
+ 8136 8140
+ 8137 8702
= 8703 8166
spec 8192 8115 8193
refl 8701
law 8706
subst 8704 8700 8622 8705 8707
+ 8136 8166
+ 8137 8190
= 8709 8710
+ 7322 8
+ 7322 1
+ 5 8713
= 8712 8714
all 8715
spec 34 8111 1114
spec 8716 8112 8717
spec 8711 8115 8718
subst 8699 8701 8623 8708 8719
refl 8695
law 8721
subst 8698 8694 8623 8720 8722
+ 8136 8159
+ 8135 8190
= 8724 8725
spec 8716 8110 8717
spec 8726 8302 8727
subst 8693 8695 8624 8723 8728
refl 8689
law 8730
subst 8692 8688 8624 8729 8731
+ 8136 8152
+ 8133 8190
= 8733 8734
spec 8716 64 8717
spec 8735 8615 8736
subst 8687 8689 8625 8732 8737
refl 8683
law 8739
subst 8686 8682 8625 8738 8740
+ 8539 1
+ 17 8190
= 8742 8743
spec 4064 8111 4065
spec 8744 8616 8745
subst 8621 8683 8626 8741 8746
subst 8621 8626 8537 8681 8747
* 51 8176
* 8607 8176
+ 8749 8750
* 51 8539
* 8611 8539
+ 8752 8753
= 8754 1
+ 8176 8750
+ 8539 8753
= 8757 8742
= 8753 1
+ 8110 8115
+ 8490 8760
+ 8135 8140
+ 8492 8762
= 8763 1
+ 8112 8760
+ 64 8765
+ 8137 8762
+ 8133 8767
= 8768 8152
+ 8137 8159
+ 8135 8166
= 8770 8771
+ 8233 1
+ 5 8773
= 8236 8774
all 8775
spec 34 8112 1114
spec 8776 8110 8777
spec 8772 8115 8778
refl 8766
law 8780
subst 8769 8765 8615 8779 8781
spec 8495 8760 8496
subst 8764 8766 8616 8782 8783
* 8606 8176
+ 8500 8785
* 5 8539
* 8610 8539
+ 8787 8788
= 8789 1
+ 8490 8785
+ 8492 8788
= 8792 8493
= 8788 1
* 8606 5
* 8606 8111
+ 8795 8796
* 8610 17
* 8610 8136
+ 8798 8799
= 8800 1
+ 8110 8796
+ 8135 8799
= 8803 8159
= 8799 1
* 112 8111
* 1 8806
* 127 8136
* 5 8808
= 8809 59
= 8808 1
* 442 112
* 8104 127
= 8813 7972
refl 8812
law 8815
subst 8814 442 8111 8511 8816
= 1 8813
* 8104 1
* 127 386
= 8819 8820
all 7994
spec 86 112 1114
spec 8822 17 8823
spec 8821 112 8824
subst 8818 8812 8806 8825 8816
subst 8811 8812 8358 8817 8826
subst 8811 8358 8114 8372 8827
refl 8807
law 8829
subst 8810 8806 8114 8828 8830
* 8610 1
* 5 7980
= 8832 8833
spec 85 112 7977
spec 8834 8111 8835
subst 8805 8807 8115 8831 8836
refl 8802
law 8838
subst 8804 8796 8115 8837 8839
+ 1 8799
= 8800 8841
= 8798 1
* 1 148
* 5 146
= 8845 59
spec 8509 5 8510
refl 8844
law 8848
subst 8846 148 8109 8847 8849
spec 8834 5 8835
subst 8843 8844 8110 8850 8851
refl 8797
law 8853
subst 8842 8795 8110 8852 8854
subst 8801 8802 8760 8840 8855
* 8610 25
+ 8798 8832
= 8857 8858
* 17 225
* 8860 8
* 8860 5
* 8860 1
+ 8862 8863
= 8861 8864
all 8865
spec 74 8606 1114
spec 8866 5 8867
spec 8859 8111 8868
subst 8794 8797 8760 8856 8869
refl 8791
law 8871
subst 8793 8785 8760 8870 8872
+ 1 8788
= 8789 8874
refl 8786
law 8876
subst 8875 8500 8490 8505 8877
subst 8790 8791 8761 8873 8878
* 8611 1
+ 59 8832
= 8880 8881
spec 79 8606 7568
spec 8882 8176 8883
subst 8759 8786 8761 8879 8884
subst 8759 8761 8616 8784 8885
refl 8756
law 8887
subst 8758 8750 8616 8886 8888
+ 1 8753
= 8754 8890
= 8752 1
* 51 8111
+ 7942 8893
* 51 8136
+ 898 8895
= 8896 1
+ 5 8893
+ 17 8895
= 8899 25
spec 56 8111 1114
refl 8898
law 8902
subst 8900 8893 8111 8901 8903
+ 1 8895
= 8896 8905
spec 56 5 1114
refl 8894
law 8908
subst 8906 7942 5 8907 8909
subst 8897 8898 8176 8904 8910
* 51 25
+ 898 55
= 8912 8913
* 51 8
+ 7942 55
= 8915 8916
all 8917
spec 74 51 1114
spec 8918 5 8919
spec 8914 8111 8920
subst 8892 8894 8176 8911 8921
refl 8751
law 8923
subst 8891 8749 8176 8922 8924
subst 8755 8756 8617 8889 8925
* 8612 1
+ 55 8880
= 8927 8928
spec 7658 8607 7659
spec 8929 8176 8930
subst 8614 8751 8617 8926 8931
subst 8614 8617 8537 8748 8932
* 8608 532
* 8612 8105
= 8935 8927
refl 8934
law 8937
subst 8936 532 8176 8515 8938
* 1 8105
= 8106 8940
= 666 1
+ 8607 51
+ 8611 51
= 8944 1
+ 51 8606
+ 1 8946
+ 5 341
+ 51 8
= 8948 8949
spec 34 1 1114
spec 33 51 8951
spec 8950 8606 8952
+ 8606 51
+ 1 8954
+ 8610 51
+ 5 8956
= 8957 8
+ 8610 1
+ 1 8610
= 8959 8960
spec 15 8606 1114
spec 8961 51 8962
refl 8955
law 8964
subst 8958 8954 8946 8963 8965
+ 8611 1
+ 5 8959
= 8967 8968
spec 22 8606 4005
spec 8969 51 8970
subst 8945 8955 8947 8966 8971
subst 8945 8947 8608 8953 8972
s 8607
= 1 8944
+ 8607 0
s 8976
+ 8611 0
s 8978
= 8979 193
add0 8607
law 8981
refl 8977
law 8983
subst 8980 8976 8607 8982 8984
addS 8607 0
law 8986
subst 8945 8977 8974 8985 8987
refl 8943
law 8989
subst 8975 8943 8974 8988 8990
= 666 193
= 231 1
* 1394 1
* 7636 5
= 8995 1
+ 55 386
+ 7942 8333
= 8998 1
+ 1 386
+ 5 8333
= 9001 8
spec 8509 1 8510
refl 9000
law 9004
subst 9002 386 8606 9003 9005
+ 1 8333
= 8998 9007
refl 8997
law 9009
subst 9008 55 1 8039 9010
subst 8999 9000 8607 9006 9011
* 7636 1
+ 55 7980
= 9013 9014
spec 7658 112 7659
spec 9015 1 9016
subst 8996 8997 8607 9012 9017
= 231 64
refl 251
law 9020
subst 9019 246 1394 1418 9021
subst 8993 8994 8607 9018 9022
refl 531
law 9024
subst 8992 251 8607 9023 9025
subst 8942 8974 8943 8991 9026
subst 8942 8943 8608 8973 9027
refl 533
law 9029
subst 8941 531 8608 9028 9030
subst 8605 8934 8609 8939 9031
subst 8605 8609 8537 8933 9032
refl 534
law 9034
subst 8604 533 8537 9033 9035
subst 8108 8538 8121 8603 9036
subst 8108 8121 538 8533 9037
gen 9038
gen 9039
gen 9040
gen 9041
mp 543 8103 9042
intro 9043
imp 512 6878
all 9045
imp 9046 89
all 9047
imp 9048 89
imp 204 9049
all 9050
spec 9050 1 1114
spec 92 1 1114
mp 92 9052 9053
intro 9054
imp 263 6878
all 9056
imp 9057 89
all 9058
imp 9059 89
imp 219 9060
imp 9050 9061
all 9062
imp 2358 521
all 9064
imp 9065 89
all 9066
imp 9067 89
imp 97 9068
ind 9050
* 6 112
s 9071
* 9072 1
* 279 0
s 9074
= 9073 9075
imp 9076 89
all 9077
imp 9078 89
imp 2358 9079
all 9080
spec 9066 0 1114
mp 9081 9082 2435
intro 9083
intro 9084
mp 9069 9070 9085
spec 6821 5 6822
mp 102 9087 6824
mp 219 9088 1114
mp 204 1114 9089
* 6340 17
s 9091
= 6886 9092
imp 9093 89
all 9094
imp 9095 89
imp 2476 9096
all 9097
imp 9098 89
all 9099
imp 9100 89
* 473 5
= 9102 7095
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
= 113 112
imp 9109 89
all 9110
imp 9111 89
* 588 5
= 9113 7107
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 2526 9120
imp 7033 9121
imp 6338 9122
imp 6331 9123
imp 5897 6388
imp 377 9125
all 9126
* 685 5
s 7133
= 9128 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 219 9136
imp 1430 9137
imp 9127 9138
imp 6384 9139
all 9140
= 341 593
imp 9142 89
all 9143
imp 9144 89
= 59 690
imp 9146 89
all 9147
imp 9148 89
imp 457 9149
imp 377 9150
all 9151
* 1306 5
* 2839 1
s 9154
= 9153 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 219 9162
imp 468 9163
imp 9152 9164
imp 9145 9165
all 9166
all 9167
spec 489 112 1114
spec 9168 17 9169
spec 9141 17 9170
spec 9124 5 9171
mp 453 9172 1114
mp 464 9173 1114
spec 92 17 1114
mp 9112 9174 9175
mp 916 9176 1114
* 7207 17
s 9178
= 7237 9179
imp 9180 89
all 9181
imp 9182 89
imp 2803 9183
all 9184
imp 9185 89
all 9186
imp 9187 89
= 7 1755
imp 9189 89
all 9190
imp 9191 89
* 2478 1
* 6631 17
s 9194
= 9193 9195
imp 9196 89
all 9197
imp 9198 89
imp 9192 9199
all 9200
imp 9201 89
all 9202
imp 9203 89
* 127 9179
+ 9205 17
* 7207 9206
s 9207
= 7237 9208
imp 9209 89
all 9210
imp 9211 89
imp 2803 9212
all 9213
* 17 7095
+ 9215 1
spec 9202 9216 1114
* 1306 1
= 9218 5
imp 9219 89
all 9220
imp 9221 89
s 7314
* 6940 9223
* 112 9223
+ 9225 5
* 6340 9226
s 9227
= 1 9208
* 7207 1
s 9230
* 127 9231
+ 9232 1
* 7207 9233
s 9234
* 7209 9231
= 9235 9236
* 6631 1
s 9238
* 5 9239
+ 9240 1
* 6631 9241
s 9242
* 6631 5
s 9244
* 9245 9239
= 9243 9246
all 9247
spec 500 6340 1114
spec 9248 112 9249
spec 9237 5 9250
refl 9228
law 9252
subst 9229 9228 9224 9251 9253
= 1 127
imp 9255 89
* 7209 9179
= 7237 9257
imp 9258 89
all 9259
imp 9260 89
* 6631 225
s 9262
= 9218 9263
imp 9264 89
all 9265
imp 9266 89
* 9263 5
= 9218 9268
imp 9269 89
all 9270
imp 9271 89
imp 9267 9272
= 7166 17
imp 9274 89
all 9275
imp 9276 89
= 7166 69
imp 9278 89
all 9279
imp 9280 89
imp 9277 9281
all 9282
* 193 586
s 9284
spec 397 9285 1114
spec 9283 6940 9286
spec 9273 9223 9287
= 9193 9263
imp 9289 89
all 9290
imp 9291 89
imp 7236 9292
spec 9293 1 1114
spec 209 127 2748
spec 399 127 2750
mp 2803 9296 1114
mp 1482 9295 9297
mp 9256 9298 1114
mp 2730 9294 9299
mp 7241 9288 9300
mp 9261 1114 9301
intro 9302
* 6631 112
s 9304
* 9263 9305
= 9193 9306
imp 9307 89
all 9308
imp 9309 89
subst 977 1 127 1114 2759
* 1777 1
= 9312 5
imp 9313 89
all 9314
imp 9315 89
* 9223 6940
= 1 9257
* 7209 1
* 1 7209
= 9319 9320
spec 66 6940 1114
spec 9321 9223 9322
refl 9224
law 9324
subst 9318 9224 9317 9323 9325
* 1465 1
= 9327 9179
imp 9328 89
all 9329
imp 9330 89
= 9312 9305
imp 9332 89
all 9333
imp 9334 89
* 9305 5
= 9312 9336
imp 9337 89
all 9338
imp 9339 89
imp 9335 9340
* 1890 1
= 9342 17
imp 9343 89
all 9344
imp 9345 89
= 9342 69
imp 9347 89
all 9348
imp 9349 89
imp 9346 9350
all 9351
spec 397 800 1114
spec 9352 9223 9353
spec 9341 6940 9354
* 800 17
= 9356 9223
spec 9329 17 1114
mp 9357 9358 1114
intro 9359
mp 9331 9355 9360
subst 9316 9317 9224 9326 9361
subst 9310 127 1 9311 9362
mp 9261 1114 9363
intro 9364
mp 9256 9303 9365
intro 9366
dne 9367
subst 9222 9224 9228 9254 9368
intro 9369
gen 9370
mp 9214 9217 9371
intro 9372
mp 9204 1114 9373
intro 9374
gen 9375
mp 9105 1114 9376
intro 9377
dne 9378
mp 9188 1114 9379
intro 9380
gen 9381
mp 9108 9177 9382
intro 9383
dne 9384
mp 9101 1114 9385
intro 9386
gen 9387
mp 9048 9090 9388
intro 9389
dne 9390
intro 9391
intro 9392
gen 9393
mp 9063 9086 9394
mp 9051 9055 9395
intro 9396
intro 9397
gen 9398
gen 9399
mp 530 9044 9400
intro 9401
s 148
* 17 9403
+ 9404 5
* 112 9405
s 9406
= 9407 1
* 17 17
* 5 9409
* 1 9410
* 1 17
+ 9412 8133
+ 9411 9413
+ 51 9414
s 442
* 9416 9403
= 1 9417
= 9417 1
+ 51 8133
+ 51 9412
* 9420 9421
+ 51 8111
+ 51 8109
* 9423 9424
= 9425 1
+ 9411 8133
+ 9421 9427
* 5 8114
+ 9429 8111
+ 9424 9430
= 9431 1
+ 9412 9427
+ 51 9433
+ 8109 9430
+ 51 9435
= 9436 341
+ 9429 1
+ 8109 9438
+ 8109 1
+ 9429 9440
= 9439 9441
+ 8134 8
+ 8134 1
+ 5 9444
= 9443 9445
all 9446
spec 34 9412 1114
spec 9447 9411 9448
spec 9442 8133 9449
refl 9434
law 9451
subst 9437 9433 9414 9450 9452
+ 9424 1
+ 51 9440
= 9454 9455
+ 7654 1
= 9457 8949
all 9458
spec 23 51 1114
spec 9459 9412 9460
spec 9456 9427 9461
subst 9432 9434 9415 9453 9462
* 51 9421
* 8133 9421
+ 9464 9465
* 51 9424
* 8111 9424
+ 9467 9468
= 9469 1
+ 9421 9465
+ 9424 9468
= 9472 9454
= 9468 1
+ 8133 9411
+ 8111 1
+ 1 8111
= 9476 9477
spec 15 8133 1114
spec 9478 9411 9479
* 8133 9412
+ 8430 9481
* 8111 51
* 8111 8109
+ 9483 9484
= 9485 1
+ 8133 9481
+ 8111 9484
= 9488 9476
= 9484 1
* 1 9409
* 5 9491
* 5 8113
* 17 9493
= 9494 1
* 64 9409
spec 8439 9409 8440
* 59 9409
* 69 8113
* 1 8113
= 9499 9500
= 70 9412
spec 66 5 1114
spec 9502 1 9503
refl 9498
law 9505
subst 9501 59 64 9504 9506
= 1 9499
* 148 1
* 112 59
= 9509 9510
all 9511
spec 86 5 1114
spec 9512 1 9513
spec 84 9409 9514
subst 9508 9498 9492 9515 9506
subst 9495 9498 9496 9507 9516
subst 9495 9496 9411 9497 9517
* 17 9412
* 5 9519
* 112 8109
* 17 9521
= 9522 70
= 9521 1
* 9412 17
* 8109 1
* 5 386
= 9526 9527
spec 85 17 7977
spec 9528 17 9529
* 70 17
* 148 112
= 9532 8606
= 386 8606
spec 66 17 1114
spec 9534 1 9535
refl 9531
law 9537
subst 9533 70 9412 9536 9538
= 1 9532
spec 8369 1 8370
spec 9511 17 9541
subst 9540 9531 9519 9542 9538
subst 9524 9531 9525 9539 9543
subst 9524 9525 9491 9530 9544
refl 9520
law 9546
subst 9523 9519 9491 9545 9547
* 17 386
= 8457 9549
spec 9512 17 9513
spec 9550 9412 9551
subst 9490 9520 9492 9548 9552
subst 9490 9492 9411 9518 9553
refl 9487
law 9555
subst 9489 9481 9411 9554 9556
+ 1 9484
= 9485 9558
spec 53 8133 1114
refl 9482
law 9561
subst 9559 8430 8133 9560 9562
subst 9486 9487 9475 9557 9563
* 8111 341
+ 9483 8457
= 9565 9566
* 8136 8
* 8136 5
+ 9569 8363
= 9568 9570
all 9571
spec 74 8133 1114
spec 9572 51 9573
spec 9567 9412 9574
subst 9474 9482 9475 9564 9575
subst 9474 9475 9427 9480 9576
refl 9471
law 9578
subst 9473 9465 9427 9577 9579
+ 1 9468
= 9469 9581
= 9467 1
* 51 51
* 51 9412
+ 9584 9585
* 51 8109
+ 9584 9587
= 9588 1
+ 51 9585
+ 51 9587
= 9591 341
spec 56 9412 1114
refl 9590
law 9594
subst 9592 9585 9412 9593 9595
+ 1 9587
= 9588 9597
spec 56 51 1114
refl 9586
law 9600
subst 9598 9584 51 9599 9601
subst 9589 9590 9421 9596 9602
* 51 341
+ 9584 55
= 9604 9605
spec 8918 51 8919
spec 9606 9412 9607
subst 9583 9586 9421 9603 9608
refl 9466
law 9610
subst 9582 9464 9421 9609 9611
subst 9470 9471 9428 9580 9612
* 9423 1
+ 55 8457
= 9614 9615
spec 7658 8133 7659
spec 9616 9421 9617
subst 9426 9466 9428 9613 9618
subst 9426 9428 9415 9463 9619
* 9420 491
* 9423 9403
= 9622 9614
= 9403 1
+ 9412 51
+ 1 8109
= 9440 9626
spec 15 9412 1114
spec 9627 51 9628
s 9412
+ 8109 51
= 1 9631
= 9631 1
+ 9412 0
s 9634
+ 8109 0
s 9636
= 9637 193
add0 9412
law 9639
refl 9635
law 9641
subst 9638 9634 9412 9640 9642
addS 9412 0
law 9644
subst 9633 9635 9630 9643 9645
refl 9625
law 9647
subst 9632 9625 9630 9646 9648
= 9403 193
refl 491
law 9651
subst 9650 70 9412 9536 9652
subst 9624 9630 9625 9649 9653
subst 9624 9625 9421 9629 9654
refl 9621
law 9656
subst 9623 491 9421 9655 9657
* 1 9403
= 9417 9659
= 9416 1
+ 8133 51
spec 9478 51 9479
s 8133
+ 8111 51
= 1 9665
= 9665 1
+ 8133 0
s 9668
+ 8111 0
s 9670
= 9671 193
add0 8133
law 9673
refl 9669
law 9675
subst 9672 9668 8133 9674 9676
addS 8133 0
law 9678
subst 9667 9669 9664 9677 9679
refl 9662
law 9681
subst 9666 9662 9664 9680 9682
= 9416 193
spec 9534 5 9535
refl 496
law 9686
subst 9684 69 8133 9685 9687
subst 9661 9664 9662 9683 9688
subst 9661 9662 9420 9663 9689
refl 497
law 9691
subst 9660 496 9420 9690 9692
subst 9419 9621 9422 9658 9693
subst 9419 9422 9415 9620 9694
subst 9418 497 9415 9695 9692
+ 9414 51
+ 8109 8111
+ 9429 9698
+ 9699 51
= 9700 1
+ 51 9413
+ 9411 9702
+ 9429 341
+ 51 9438
= 9704 9705
* 17 8139
+ 9707 8
+ 9707 1
+ 5 9709
= 9708 9710
all 9711
spec 34 9411 1114
spec 9712 51 9713
spec 9706 9413 9714
+ 9413 51
+ 9411 9716
+ 9698 51
+ 9429 9718
= 9719 9438
= 9718 1
+ 9412 9420
+ 8109 341
= 9723 9455
spec 9447 51 9448
spec 9724 8133 9725
+ 9412 9662
+ 8109 9665
= 9728 9440
refl 9727
law 9730
subst 9729 9662 9420 9663 9731
+ 9698 1
+ 8109 9476
= 9733 9734
+ 8134 5
+ 9736 1
= 9737 9443
all 9738
spec 23 9412 1114
spec 9739 8133 9740
spec 9735 51 9741
subst 9721 9727 9722 9732 9742
subst 9721 9722 9702 9726 9743
refl 9717
law 9745
subst 9720 9716 9702 9744 9746
+ 9699 1
+ 9429 9733
= 9748 9749
+ 9707 5
+ 9751 1
= 9752 9708
all 9753
spec 23 9411 1114
spec 9754 9413 9755
spec 9750 51 9756
subst 9701 9717 9703 9747 9757
subst 9701 9703 9415 9715 9758
s 9414
= 1 9700
+ 9414 0
s 9762
+ 9699 0
s 9764
= 9765 193
add0 9414
law 9767
refl 9763
law 9769
subst 9766 9762 9414 9768 9770
addS 9414 0
law 9772
subst 9701 9763 9760 9771 9773
refl 9697
law 9775
subst 9761 9697 9760 9774 9776
= 9407 193
= 9406 1
* 1 8133
+ 9780 5
+ 1 9781
* 17 9782
* 5 8111
+ 9784 17
+ 5 9785
* 112 9786
= 9787 1
* 17 9781
+ 70 9789
* 112 9785
+ 148 9791
= 9792 1
+ 9412 9789
+ 8109 9791
= 9795 9440
= 9791 1
* 17 9780
+ 9798 69
* 112 9784
+ 9800 442
= 9801 1
+ 9411 69
+ 9429 442
= 9804 9438
refl 9803
law 9806
subst 9805 69 8133 9685 9807
+ 1 442
= 9801 9809
= 9800 1
* 17 8133
* 1 9812
* 5 8806
= 9814 59
= 8806 1
* 8133 17
spec 9550 17 9551
* 69 17
= 8812 8606
refl 9819
law 9821
subst 9820 69 8133 9685 9822
= 1 8812
* 442 1
* 112 70
= 9825 9826
spec 8369 5 8370
spec 9827 17 9828
subst 9824 9819 9812 9829 9822
subst 9816 9819 9817 9823 9830
subst 9816 9817 9410 9818 9831
refl 9813
law 9833
subst 9815 9812 9410 9832 9834
* 9412 8133
spec 9528 8133 9529
* 70 8133
* 148 8111
= 9839 8112
refl 9838
law 9841
subst 9840 70 9412 9536 9842
= 1 9839
spec 9511 8133 9541
subst 9844 9838 9798 9845 9842
subst 9811 9838 9836 9843 9846
subst 9811 9836 9813 9837 9847
subst 9811 9813 9411 9835 9848
refl 9799
law 9850
subst 9810 9798 9411 9849 9851
subst 9802 9803 9427 9808 9852
+ 9784 1
* 112 9854
+ 9800 386
= 9855 9856
spec 8336 9780 8337
spec 9857 5 9858
subst 9797 9799 9427 9853 9859
refl 9794
law 9861
subst 9796 9789 9427 9860 9862
+ 1 9791
= 9792 9864
refl 9790
law 9866
subst 9865 70 9412 9536 9867
subst 9793 9794 9433 9863 9868
spec 8336 1 8337
spec 7504 9781 9870
subst 9788 9790 9433 9869 9871
subst 9788 9433 9414 9450 9872
= 9406 386
= 9405 1
+ 9781 1
+ 9785 5
= 9877 1
+ 9780 13
+ 9784 8
+ 5 9854
= 9880 9881
* 17 8136
+ 9883 8
+ 9883 1
+ 5 9885
= 9884 9886
all 9887
spec 34 9780 1114
spec 9888 1 9889
spec 9882 5 9890
+ 9780 8
+ 9784 18
= 9893 9854
refl 9892
law 9895
subst 9894 8 13 4018 9896
+ 9785 1
+ 9784 25
= 9898 9899
+ 9883 5
+ 9901 1
= 9902 9884
all 9903
spec 23 9780 1114
spec 9904 5 9905
spec 9900 1 9906
subst 9878 9892 9879 9897 9907
subst 9878 9879 9782 9891 9908
= 9405 13
= 9404 1
* 5 9421
* 17 9424
= 9913 1
+ 5 9780
spec 4016 9780 4017
* 5 9412
+ 7488 9917
* 17 8109
+ 7491 9919
= 9920 1
+ 5 9917
+ 17 9919
= 9923 25
= 9919 1
* 64 17
spec 8439 17 8440
* 59 17
* 69 112
= 9929 8606
refl 9928
law 9931
subst 9930 59 64 9504 9932
= 1 9929
spec 84 17 9514
subst 9934 9928 9917 9935 9932
subst 9925 9928 9926 9933 9936
subst 9925 9926 9780 9927 9937
refl 9922
law 9939
subst 9924 9917 9780 9938 9940
+ 1 9919
= 9920 9942
refl 9918
law 9944
subst 9943 7488 5 7514 9945
subst 9921 9922 9915 9941 9946
spec 7521 9412 7522
subst 9914 9918 9915 9947 9948
subst 9914 9915 9781 9916 9949
= 9404 70
refl 492
law 9952
subst 9951 491 9421 9655 9953
subst 9911 9912 9781 9950 9954
refl 493
law 9956
subst 9910 492 9781 9955 9957
subst 9875 9876 9782 9909 9958
refl 494
law 9960
subst 9874 493 9782 9959 9961
subst 9779 9783 9414 9873 9962
refl 495
law 9964
subst 9778 494 9414 9963 9965
subst 9408 9760 9697 9777 9966
subst 9408 9697 9415 9759 9967
subst 9408 9415 497 9696 9968
gen 9969
gen 9970
gen 9971
mp 501 9402 9972
intro 9973
* 1242 5
* 800 1
s 9976
= 9975 9977
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
= 58 225
imp 9985 89
all 9986
spec 6337 193 1114
mp 345 9988 3251
imp 635 186
imp 6185 9990
spec 2424 17 2425
spec 9991 112 9992
+ 193 5
= 9994 17
spec 510 5 1114
+ 6 17
= 9997 1
+ 51 13
+ 168 5
= 1 10000
= 10000 1
+ 3141 5
= 10003 1
+ 51 18
= 10005 341
refl 8949
law 10007
subst 10006 8 13 4018 10008
+ 3141 1
+ 51 25
= 10010 10011
spec 9459 5 9460
spec 10012 1 10013
subst 10004 8949 9999 10009 10014
= 10000 13
= 168 1
spec 4016 51 4017
= 1 3129
= 3129 1
= 3152 193
add0 5
law 10022
refl 3240
law 10024
subst 10021 2602 5 10023 10025
addS 5 0
law 10027
subst 10020 3240 6 10026 10028
refl 3137
law 10030
subst 10019 3137 6 10029 10031
subst 10017 3137 7654 10018 10032
refl 7
law 10034
subst 10016 6 7654 10033 10035
subst 10002 9457 9999 10015 10036
subst 10001 7 9999 10037 10035
+ 341 5
spec 9459 1 9460
spec 9458 5 10040
= 9997 42
refl 9994
law 10043
subst 10042 193 341 3249 10044
subst 9998 10039 9999 10041 10045
subst 9998 9999 7 10038 10046
subst 9998 7 17 1114 10047
mp 9995 9996 10048
intro 10049
mp 512 9993 10050
mp 1075 10051 1114
mp 2526 9989 10052
* 6491 5
s 9327
= 10054 10055
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
* 1242 1
* 1241 1241
* 1241 10064
s 10065
= 10063 10066
imp 10067 89
all 10068
= 341 1241
imp 10070 89
all 10071
imp 10072 89
spec 440 469 1114
= 341 231
imp 10075 89
all 10076
imp 10077 89
imp 377 10078
imp 7041 10079
spec 384 168 1114
spec 10080 225 10081
mp 7037 10082 7072
mp 6384 10083 1114
mp 10073 10074 10084
* 226 690
s 10086
* 10087 5
s 9312
= 10088 10089
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
* 223 17
* 223 6490
* 10097 10098
+ 10099 5
* 6491 10100
= 10101 10055
imp 10102 89
all 10103
imp 10104 89
* 246 5
* 246 1241
* 10106 10107
+ 10108 1
spec 10094 10109 1114
* 1242 10109
* 800 10108
s 10112
= 10111 10113
spec 10103 10108 1114
= 10101 1
* 1242 10108
+ 10117 10063
* 6491 10099
+ 10119 10054
= 10120 1
+ 10117 10066
* 6490 6490
* 6490 10123
s 10124
+ 10119 10125
= 10126 1
* 587 10108
s 10128
+ 10117 10129
* 849 10099
s 10131
+ 10119 10132
= 10133 1
+ 1242 587
* 10135 10108
s 10136
+ 6491 849
* 10138 10099
s 10139
* 1 10099
s 10141
= 10140 10142
= 1 1465
= 1465 1
+ 246 168
* 10146 586
s 10147
+ 223 246
* 10149 593
s 10150
= 10151 1
+ 1241 587
s 10153
= 1 10138
+ 6491 1
+ 6490 1
s 10157
= 10156 10158
spec 11 1241 1114
spec 10159 587 10160
refl 10135
law 10162
subst 10155 10135 10154 10161 10163
= 10151 193
* 10149 1
+ 234 251
= 10166 10167
+ 226 5
* 10169 1
* 226 1
+ 10171 59
= 10170 10172
all 10173
spec 80 246 1114
spec 10174 168 10175
spec 10168 586 10176
refl 10148
law 10178
subst 10165 10147 10153 10177 10179
subst 10152 10154 10135 10164 10180
* 1 593
s 10182
= 1465 10183
+ 246 17
s 10185
= 1 10149
addS 246 17
law 10188
refl 10146
law 10190
subst 10187 10146 10186 10189 10191
= 226 193
+ 223 112
= 1 10194
refl 10185
law 10196
subst 10195 10185 127 1114 10197
refl 223
law 10199
subst 10193 127 10185 10198 10200
subst 7666 10186 10146 10192 10201
refl 800
law 10203
subst 10184 223 10146 10202 10204
subst 10145 10148 10135 10181 10205
subst 10144 800 10135 10206 10204
refl 10137
law 10208
subst 10143 10135 800 10207 10209
+ 10117 10128
s 10211
+ 10119 10131
s 10213
= 10214 193
= 1 10139
* 10138 1
* 6491 1
* 849 1
+ 10218 10219
= 10217 10220
+ 10087 5
* 10222 1
* 10087 1
+ 10224 59
= 10223 10225
all 10226
spec 80 1242 1114
spec 10227 587 10228
spec 10221 10108 10229
refl 10136
law 10231
subst 10216 10136 10211 10230 10232
refl 10212
law 10234
subst 10215 10211 10136 10233 10235
addS 10117 10128
law 10237
subst 10134 10212 10137 10236 10238
subst 10134 10137 10113 10210 10239
+ 10119 193
= 10126 10241
= 1 10131
= 10131 1
* 168 10106
* 586 10107
* 10245 10246
* 593 10098
* 1 10248
= 10249 10124
* 246 10097
= 1 10251
= 10251 1
* 168 5
* 246 10254
* 246 17
* 223 10256
= 10257 234
refl 10255
law 10259
subst 10258 10254 586 1114 10260
+ 9784 8109
+ 8133 10262
+ 5 10263
= 1 10257
= 10257 1
+ 5 8133
* 1394 10267
* 7636 8116
= 10269 1
+ 10267 10262
+ 8116 1
+ 17 9476
= 10272 10273
spec 4064 8133 4065
spec 10274 10262 10275
* 51 10267
* 112 10267
+ 10277 10278
* 51 8116
* 127 8116
+ 10280 10281
= 10282 1
+ 10267 10278
+ 8116 10281
= 10285 10272
= 10281 1
+ 8109 9784
+ 1 8134
= 9444 10289
spec 15 8109 1114
spec 10290 9784 10291
* 112 8133
+ 148 10293
* 127 8111
+ 146 10295
= 10296 1
+ 8109 10293
+ 8134 10295
= 10299 9444
= 10295 1
* 5 442
* 17 8104
= 10303 70
refl 10302
law 10305
subst 10304 442 8111 8511 10306
* 8109 17
* 8134 1
* 17 7980
= 10309 10310
spec 9512 112 9513
spec 10311 17 10312
* 148 17
* 146 112
= 10315 8606
refl 10314
law 10317
subst 10316 148 8109 8847 10318
= 1 10315
* 146 1
* 127 70
= 10321 10322
spec 8822 5 8823
spec 10323 17 10324
subst 10320 10314 10293 10325 10318
subst 10301 10314 10308 10319 10326
subst 10301 10308 10302 10313 10327
subst 10301 10302 9784 10307 10328
refl 10298
law 10330
subst 10300 10293 9784 10329 10331
+ 1 10295
= 10296 10333
refl 10294
law 10335
subst 10334 148 8109 8847 10336
subst 10297 10298 10288 10332 10337
* 127 25
+ 146 7980
= 10339 10340
* 225 8
+ 7982 7651
= 10342 10343
all 10344
spec 74 112 1114
spec 10345 5 10346
spec 10341 8133 10347
subst 10287 10294 10288 10338 10348
subst 10287 10288 10262 10292 10349
refl 10284
law 10351
subst 10286 10278 10262 10350 10352
+ 1 10281
= 10282 10354
= 10280 1
* 51 8133
+ 7942 10357
+ 898 8893
= 10359 1
+ 5 10357
+ 17 8893
= 10362 25
spec 56 8133 1114
refl 10361
law 10365
subst 10363 10357 8133 10364 10366
+ 1 8893
= 10359 10368
refl 10358
law 10370
subst 10369 7942 5 8907 10371
subst 10360 10361 10267 10367 10372
spec 8914 8133 8920
subst 10356 10358 10267 10373 10374
refl 10279
law 10376
subst 10355 10277 10267 10375 10377
subst 10283 10284 10271 10353 10378
spec 9015 10267 9016
subst 10270 10279 10271 10379 10380
subst 10270 10271 10264 10276 10381
* 1394 10254
* 7636 10256
= 10384 9013
= 10256 1
* 3141 5
* 1394 17
= 10388 1
+ 7942 69
+ 898 442
= 10391 1
+ 5 69
+ 17 442
= 10394 25
refl 10393
law 10396
subst 10395 69 8133 9685 10397
= 10391 9809
refl 10390
law 10400
subst 10399 7942 5 8907 10401
subst 10392 10393 10267 10398 10402
= 8994 8997
spec 7658 17 7659
spec 10404 5 10405
subst 10389 10390 10267 10403 10406
= 10256 9412
refl 10254
law 10409
subst 10408 168 3141 3163 10410
subst 10386 10387 10267 10407 10411
refl 10383
law 10413
subst 10385 10254 10267 10412 10414
* 1 10256
= 10257 10416
subst 10417 246 1394 1418 10260
subst 10266 10383 10268 10415 10418
subst 10266 10268 10264 10382 10419
subst 10265 10255 10264 10420 10260
+ 5 8109
* 3141 10422
+ 17 8134
* 1394 10424
= 10425 1
+ 8133 9784
+ 10422 10427
+ 8111 9883
+ 10424 10429
= 10430 1
+ 8109 10427
+ 5 10432
+ 8134 10429
+ 17 10434
= 10435 25
= 10434 1
+ 8133 10288
+ 8134 9883
+ 8111 10439
= 10440 9476
refl 10438
law 10442
subst 10441 10288 10262 10292 10443
+ 8134 9476
+ 8111 9444
= 10445 10446
+ 8249 8
+ 8249 1
+ 5 10449
= 10448 10450
all 10451
spec 34 8109 1114
spec 10452 8133 10453
spec 10447 9784 10454
subst 10437 10438 10263 10444 10455
refl 10433
law 10457
subst 10436 10432 10263 10456 10458
+ 10424 1
+ 17 9444
= 10460 10461
spec 4064 8109 4065
spec 10462 10427 10463
subst 10431 10433 10264 10459 10464
* 51 10422
* 17 10422
+ 10466 10467
* 51 10424
* 112 10424
+ 10469 10470
= 10471 1
+ 10422 10467
+ 10424 10470
= 10474 10460
= 10470 1
+ 69 9919
* 112 8134
+ 442 10478
= 10479 1
+ 8133 9919
+ 8111 10478
= 10482 9476
= 10478 1
* 8133 112
spec 9550 112 9551
* 442 127
= 10487 7972
refl 9929
law 10489
subst 10488 69 8133 9685 10490
= 1 10487
spec 9827 112 9828
subst 10492 9929 9919 10493 10490
subst 10484 9929 10485 10491 10494
subst 10484 10485 9784 10486 10495
refl 10481
law 10497
subst 10483 9919 9784 10496 10498
+ 1 10478
= 10479 10500
refl 10477
law 10502
subst 10501 69 8133 9685 10503
subst 10480 10481 10427 10499 10504
* 112 25
+ 442 386
= 10506 10507
spec 8336 5 8337
spec 10508 8109 10509
subst 10476 10477 10427 10505 10510
refl 10473
law 10512
subst 10475 10467 10427 10511 10513
+ 1 10470
= 10471 10515
= 10469 1
+ 7942 9587
* 51 8134
+ 898 10519
= 10520 1
+ 5 9587
+ 17 10519
= 10523 25
spec 56 8109 1114
refl 10522
law 10526
subst 10524 9587 8109 10525 10527
+ 1 10519
= 10520 10529
refl 10518
law 10531
subst 10530 7942 5 8907 10532
subst 10521 10522 10422 10528 10533
spec 8914 8109 8920
subst 10517 10518 10422 10534 10535
refl 10468
law 10537
subst 10516 10466 10422 10536 10538
subst 10472 10473 10428 10514 10539
spec 10404 10422 10405
subst 10426 10468 10428 10540 10541
subst 10426 10428 10264 10465 10542
* 3141 10106
* 1394 10097
= 10545 8994
= 10097 1
* 1394 5
* 7636 17
= 10549 1
+ 7942 148
+ 898 146
= 10552 1
+ 5 148
+ 17 146
= 10555 25
refl 10554
law 10557
subst 10556 148 8109 8847 10558
+ 1 146
= 10552 10560
refl 10551
law 10562
subst 10561 7942 5 8907 10563
subst 10553 10554 10422 10559 10564
spec 9015 5 9016
subst 10550 10551 10422 10565 10566
= 10097 9412
refl 10106
law 10569
subst 10568 246 1394 1418 10570
subst 10547 10548 10422 10567 10571
refl 10544
law 10573
subst 10546 10106 10422 10572 10574
* 1 10097
= 10251 10576
refl 10245
law 10578
subst 10577 168 3141 3163 10579
subst 10253 10544 10423 10575 10580
subst 10253 10423 10264 10543 10581
subst 10253 10264 10255 10421 10582
subst 10253 10255 1241 10261 10583
subst 10252 10245 1241 10584 10579
* 6490 1
= 10586 10124
= 1 10248
= 10248 1
* 586 246
* 10590 1241
* 593 223
* 10592 6490
* 1 6490
= 10593 10594
* 593 1
= 10596 10182
spec 66 586 1114
spec 10597 246 10598
refl 10591
law 10600
subst 10595 10590 1241 10599 10601
= 1 10593
* 10592 1
* 593 234
= 10604 10605
* 690 5
* 10607 1
* 690 59
= 10608 10609
all 10610
spec 86 586 1114
spec 10611 246 10612
spec 10606 1241 10613
subst 10603 10591 10246 10614 10601
subst 10589 10591 10064 10602 10615
refl 10246
law 10617
subst 10588 10246 10064 10616 10618
refl 10065
law 10620
subst 10587 10064 10246 10619 10621
subst 10250 1241 10245 10585 10622
* 10097 1
* 849 10624
* 10251 10596
= 10625 10626
* 784 59
* 690 1
* 231 10629
= 10628 10630
all 10631
* 226 17
* 10633 59
* 5699 70
= 10634 10635
all 10636
all 10637
spec 448 168 1114
spec 10638 586 10639
spec 10632 10106 10640
spec 10627 10107 10641
subst 10244 10247 10065 10623 10642
refl 10128
law 10644
subst 10243 10128 10065 10643 10645
refl 10122
law 10647
subst 10242 10065 10128 10646 10648
subst 10127 10130 10113 10240 10649
+ 10119 1
= 10120 10651
refl 10118
law 10653
subst 10652 10063 10066 1114 10654
subst 10121 10122 10113 10650 10655
+ 10099 1
* 6491 10657
+ 10119 10218
= 10658 10659
* 10087 8
+ 10088 10224
= 10661 10662
all 10663
spec 74 1242 1114
spec 10664 10108 10665
spec 10660 1 10666
subst 10116 10118 10113 10656 10667
mp 10114 10115 10668
intro 10669
mp 10105 10110 10670
intro 10671
mp 10096 1114 10672
intro 10673
gen 10674
mp 10069 10085 10675
intro 10676
dne 10677
mp 10062 1114 10678
intro 10679
gen 10680
mp 9987 10053 10681
intro 10682
dne 10683
mp 9984 1114 10684
intro 10685
gen 10686
mp 218 1114 10687
intro 10688
dne 10689
intro 10690
intro 10691
intro 10692
intro 10693
gen 10694
gen 10695
gen 10696
gen 10697
mp 490 9974 10698
intro 10699
* 8104 69
= 10701 1
* 112 83
* 112 69
* 127 10704
= 10705 1
* 112 8438
* 146 148
= 1 10708
spec 10323 70 10324
refl 444
law 10711
subst 10709 444 10707 10710 10712
= 10705 7980
= 10704 1
* 17 148
= 1 10716
= 10716 1
= 10716 70
refl 8438
law 10720
subst 10719 70 9412 9536 10721
subst 10718 9917 9780 9938 10722
subst 10717 8438 9780 10723 10721
* 17 64
= 10293 1
* 1 69
= 10302 59
refl 10727
law 10729
subst 10728 69 8133 9685 10730
* 9412 5
spec 9528 5 9529
* 70 5
= 10314 9412
refl 10734
law 10736
subst 10735 70 9412 9536 10737
= 1 10314
spec 9511 5 9541
subst 10739 10734 10725 10740 10737
subst 10726 10734 10732 10738 10741
subst 10726 10732 10727 10733 10742
subst 10726 10727 9780 10731 10743
= 10704 386
refl 83
law 10746
subst 10745 59 64 9504 10747
subst 10715 10725 9780 10744 10748
subst 10715 9780 8438 10724 10749
refl 10703
law 10751
subst 10714 83 8438 10750 10752
subst 10706 10707 444 10713 10753
spec 8821 59 8824
subst 10702 10703 444 10754 10755
gen 10756
gen 10757
gen 10758
gen 10759
mp 449 10700 10760
intro 10761
spec 431 1 1114
mp 377 10763 1114
* 168 1
* 17 9409
s 10766
= 10765 10767
imp 10768 89
all 10769
imp 10770 89
s 59
* 6 10772
= 10773 435
spec 10769 10772 1114
s 64
* 193 10776
* 1 1
* 1 10778
s 10779
= 10777 10780
subst 2522 5 193 1114 2605
s 6
* 6 5
s 10784
* 10783 10785
= 10786 1
+ 10778 10779
+ 10778 10788
+ 10778 10789
+ 1 10790
+ 1 10791
+ 1 10792
+ 51 10793
+ 51 10794
* 193 193
* 193 10796
s 10797
* 6 6
* 6 10799
s 10800
= 1 10801
= 10801 1
+ 10794 51
+ 433 434
+ 433 10805
+ 433 10806
+ 5 10807
+ 5 10808
+ 5 10809
+ 51 10810
+ 10811 51
= 10812 1
+ 10793 51
+ 51 10814
+ 10810 51
+ 51 10816
= 10817 341
= 10816 1
+ 51 10792
+ 1 10820
spec 8950 10792 8952
+ 10792 51
+ 1 10823
+ 10809 51
+ 5 10825
= 10826 8
= 10825 1
+ 51 10791
+ 1 10829
spec 8950 10791 8952
+ 10791 51
+ 1 10832
+ 10808 51
+ 5 10834
= 10835 8
= 10834 1
+ 51 10790
+ 1 10838
spec 8950 10790 8952
+ 10790 51
+ 1 10841
+ 10807 51
+ 5 10843
= 10844 8
= 10843 1
+ 51 10789
+ 10778 10847
+ 433 341
+ 433 1
+ 51 10850
= 10849 10851
+ 9409 8
+ 9409 1
+ 5 10854
= 10853 10855
all 10856
spec 34 10778 1114
spec 10857 51 10858
spec 10852 10789 10859
+ 10789 51
+ 10778 10861
+ 10806 51
+ 433 10863
= 10864 10850
= 10863 1
+ 51 10788
+ 10778 10867
spec 10852 10788 10859
+ 10788 51
+ 10778 10870
+ 10805 51
+ 433 10872
= 10873 10850
= 10872 1
+ 51 10779
+ 10778 10876
spec 10852 10779 10859
+ 10779 51
+ 10778 10879
+ 434 51
+ 433 10881
= 10882 10850
+ 434 1
+ 1 434
= 10884 10885
spec 15 10779 1114
spec 10886 51 10887
refl 10880
law 10889
subst 10883 10879 10876 10888 10890
+ 10805 1
+ 433 10884
= 10892 10893
+ 9409 5
+ 10895 1
= 10896 10853
all 10897
spec 23 10778 1114
spec 10898 10779 10899
spec 10894 51 10900
subst 10875 10880 10877 10891 10901
subst 10875 10877 10867 10878 10902
refl 10871
law 10904
subst 10874 10870 10867 10903 10905
+ 10806 1
+ 433 10892
= 10907 10908
spec 10898 10788 10899
spec 10909 51 10910
subst 10866 10871 10868 10906 10911
subst 10866 10868 10847 10869 10912
refl 10862
law 10914
subst 10865 10861 10847 10913 10915
+ 10807 1
+ 433 10907
= 10917 10918
spec 10898 10789 10899
spec 10919 51 10920
subst 10846 10862 10848 10916 10921
subst 10846 10848 10838 10860 10922
refl 10842
law 10924
subst 10845 10841 10838 10923 10925
+ 10808 1
+ 5 10917
= 10927 10928
spec 22 10790 4005
spec 10929 51 10930
subst 10837 10842 10839 10926 10931
subst 10837 10839 10829 10840 10932
refl 10833
law 10934
subst 10836 10832 10829 10933 10935
+ 10809 1
+ 5 10927
= 10937 10938
spec 22 10791 4005
spec 10939 51 10940
subst 10828 10833 10830 10936 10941
subst 10828 10830 10820 10831 10942
refl 10824
law 10944
subst 10827 10823 10820 10943 10945
+ 10810 1
+ 5 10937
= 10947 10948
spec 22 10792 4005
spec 10949 51 10950
subst 10819 10824 10821 10946 10951
subst 10819 10821 10794 10822 10952
refl 10815
law 10954
subst 10818 10814 10794 10953 10955
+ 10811 1
+ 51 10947
= 10957 10958
spec 9459 10793 9460
spec 10959 51 10960
subst 10813 10815 10795 10956 10961
s 10794
= 1 10812
+ 10794 0
s 10965
+ 10811 0
s 10967
= 10968 193
add0 10794
law 10970
refl 10966
law 10972
subst 10969 10965 10794 10971 10973
addS 10794 0
law 10975
subst 10813 10966 10963 10974 10976
refl 10804
law 10978
subst 10964 10804 10963 10977 10979
= 10801 193
= 10800 1
+ 1 10778
+ 1 10983
+ 51 10984
* 341 10985
+ 5 433
+ 5 10987
+ 51 10988
* 7654 10989
= 10990 1
+ 1 10789
+ 10985 10992
+ 5 10806
+ 10989 10994
= 10995 1
+ 10984 10992
+ 51 10997
+ 10988 10994
+ 51 10999
= 11000 341
= 10999 1
+ 10983 10992
+ 1 11003
+ 10987 10994
+ 5 11005
= 11006 8
= 11005 1
+ 10778 10992
+ 1 11009
+ 433 10994
+ 5 11011
= 11012 8
+ 433 8
+ 5 10850
= 11014 11015
spec 10857 1 10858
spec 11016 10789 11017
refl 11010
law 11019
subst 11013 11009 10791 11018 11020
+ 10987 1
= 11022 11015
spec 22 10778 4005
spec 11023 10992 11024
subst 11008 11010 10792 11021 11025
refl 11004
law 11027
subst 11007 11003 10792 11026 11028
+ 10988 1
+ 5 11022
= 11030 11031
spec 22 10983 4005
spec 11032 10992 11033
subst 11002 11004 10793 11029 11034
refl 10998
law 11036
subst 11001 10997 10793 11035 11037
+ 10989 1
+ 51 11030
= 11039 11040
spec 9459 10984 9460
spec 11041 10992 11042
subst 10996 10998 10794 11038 11043
* 51 10985
* 1 10985
+ 11045 11046
* 51 10989
* 5 10989
+ 11048 11049
= 11050 1
+ 10985 11046
+ 10989 11049
= 11053 11039
= 11049 1
* 1 10984
+ 52 11056
* 5 10988
+ 7488 11058
= 11059 1
+ 1 11056
+ 5 11058
= 11062 8
= 11058 1
* 1 10983
+ 10778 11065
* 5 10987
+ 433 11067
= 11068 10850
* 5 8
+ 433 59
= 11070 11071
spec 73 1 7542
spec 11072 10778 11073
refl 11066
law 11075
subst 11069 11065 10788 11074 11076
spec 11072 10983 11073
subst 11064 11066 10789 11077 11078
refl 11061
law 11080
subst 11063 11056 10789 11079 11081
+ 1 11058
= 11059 11083
refl 11057
law 11085
subst 11084 52 1 7550 11086
subst 11060 11061 10992 11082 11087
spec 7557 10984 7558
subst 11055 11057 10992 11088 11089
refl 11052
law 11091
subst 11054 11046 10992 11090 11092
+ 1 11049
= 11050 11094
= 11048 1
* 51 10984
+ 9584 11097
* 51 10988
+ 9584 11099
= 11100 1
+ 51 11097
+ 51 11099
= 11103 341
= 11099 1
* 51 10983
+ 55 11106
* 51 10987
+ 7942 11108
= 11109 1
+ 1 11106
+ 5 11108
= 11112 8
= 11108 1
* 51 10778
+ 55 11115
* 51 433
+ 7942 11117
= 11118 1
+ 1 11115
+ 5 11117
= 11121 8
spec 56 10778 1114
refl 11120
law 11124
subst 11122 11115 10778 11123 11125
+ 1 11117
= 11118 11127
refl 11116
law 11129
subst 11128 55 1 8039 11130
subst 11119 11120 10983 11126 11131
spec 8918 1 8919
spec 8917 10778 11133
subst 11114 11116 10983 11132 11134
refl 11111
law 11136
subst 11113 11106 10983 11135 11137
+ 1 11108
= 11109 11139
refl 11107
law 11141
subst 11140 55 1 8039 11142
subst 11110 11111 10984 11138 11143
spec 8917 10983 11133
subst 11105 11107 10984 11144 11145
refl 11102
law 11147
subst 11104 11097 10984 11146 11148
+ 1 11099
= 11100 11150
refl 11098
law 11152
subst 11151 9584 51 9599 11153
subst 11101 11102 10985 11149 11154
spec 9606 10984 9607
subst 11096 11098 10985 11155 11156
refl 11047
law 11158
subst 11095 11045 10985 11157 11159
subst 11051 11052 10993 11093 11160
spec 7658 1 7659
spec 7657 10985 11162
subst 10991 11047 10993 11161 11163
subst 10991 10993 10794 11044 11164
* 341 10796
* 7654 10799
= 11167 7655
= 10799 1
* 341 341
* 7654 7654
= 11171 1
+ 341 10983
spec 9458 10983 10040
* 1 341
+ 9604 11175
* 51 7654
* 5 7654
+ 11177 11178
= 11179 1
+ 341 11175
+ 7654 11178
= 11182 9457
= 11178 1
+ 52 10778
+ 7488 433
+ 1 433
= 11186 11187
refl 11185
law 11189
subst 11188 52 1 7550 11190
spec 7557 1 7558
subst 11184 11185 10983 11191 11192
refl 11181
law 11194
subst 11183 11175 10983 11193 11195
+ 1 11178
= 11179 11197
= 11177 1
+ 9584 7942
= 11200 1
+ 51 55
+ 51 7942
= 11203 341
refl 11202
law 11205
subst 11204 55 1 8039 11206
+ 1 7942
= 11200 11208
refl 9605
law 11210
subst 11209 9584 51 9599 11211
subst 11201 11202 341 11207 11212
spec 9606 1 9607
subst 11199 9605 341 11213 11214
refl 11176
law 11216
subst 11198 9604 341 11215 11217
subst 11180 11181 11173 11196 11218
spec 7657 341 11162
subst 11172 11176 11173 11219 11220
subst 11172 11173 10985 11174 11221
* 341 193
* 7654 6
= 11224 7655
refl 11223
law 11226
subst 11225 193 341 3249 11227
* 1 6
= 10799 11229
refl 10796
law 11231
subst 11230 193 341 3249 11232
subst 11169 11223 11170 11228 11233
subst 11169 11170 10985 11222 11234
refl 11166
law 11236
subst 11168 10796 10985 11235 11237
* 1 10799
= 10800 11239
refl 10797
law 11241
subst 11240 193 341 3249 11242
subst 10982 11166 10986 11238 11243
subst 10982 10986 10794 11165 11244
refl 10798
law 11246
subst 10981 10797 10794 11245 11247
subst 10803 10963 10804 10980 11248
subst 10803 10804 10795 10962 11249
subst 10802 10798 10795 11250 11247
+ 51 341
+ 51 10983
* 11252 11253
+ 51 7654
+ 51 10987
* 11255 11256
= 11257 1
+ 1 10992
+ 51 11259
+ 11253 11260
+ 5 10994
+ 51 11262
+ 11256 11263
= 11264 1
+ 10983 11260
+ 51 11266
+ 10987 11263
+ 51 11268
= 11269 341
= 11268 1
+ 10778 11260
+ 1 11272
+ 433 11263
+ 5 11274
= 11275 8
= 11274 1
+ 10778 11259
+ 51 11278
+ 433 11262
+ 51 11280
= 11281 341
= 11280 1
spec 11016 10992 11017
subst 11283 11010 10792 11021 11284
refl 11279
law 11286
subst 11282 11278 10792 11285 11287
spec 10852 11259 10859
subst 11277 11279 10820 11288 11289
refl 11273
law 11291
subst 11276 11272 10820 11290 11292
spec 11023 11260 11024
subst 11271 11273 10821 11293 11294
subst 11271 10821 10794 10822 11295
refl 11267
law 11297
subst 11270 11266 10794 11296 11298
+ 11256 1
+ 51 11022
= 11300 11301
spec 9459 10983 9460
spec 11302 11260 11303
subst 11265 11267 10795 11299 11304
* 51 11253
* 341 11253
+ 11306 11307
* 51 11256
* 7654 11256
+ 11309 11310
= 11311 1
+ 11253 11307
+ 11256 11310
= 11314 11300
= 11310 1
+ 1 10788
+ 11253 11317
+ 5 10805
+ 11256 11319
= 11320 1
+ 10983 11317
+ 51 11322
+ 10987 11319
+ 51 11324
= 11325 341
= 11324 1
+ 10778 11317
+ 1 11328
+ 433 11319
+ 5 11330
= 11331 8
spec 11016 10788 11017
refl 11329
law 11334
subst 11332 11328 10992 11333 11335
spec 11023 11317 11024
subst 11327 11329 11259 11336 11337
refl 11323
law 11339
subst 11326 11322 11259 11338 11340
spec 11302 11317 11303
subst 11321 11323 11260 11341 11342
* 1 11253
+ 11306 11344
* 5 11256
+ 11309 11346
= 11347 1
+ 11253 11344
+ 11256 11346
= 11350 11300
= 11346 1
+ 52 11065
+ 7488 11067
= 11354 1
+ 1 11065
+ 5 11067
= 11357 8
refl 11356
law 11359
subst 11358 11065 10788 11074 11360
+ 1 11067
= 11354 11362
refl 11353
law 11364
subst 11363 52 1 7550 11365
subst 11355 11356 11317 11361 11366
spec 7557 10983 7558
subst 11352 11353 11317 11367 11368
refl 11349
law 11370
subst 11351 11344 11317 11369 11371
+ 1 11346
= 11347 11373
= 11309 1
+ 9584 11106
+ 9584 11108
= 11377 1
+ 51 11106
+ 51 11108
= 11380 341
refl 11379
law 11382
subst 11381 11106 10983 11135 11383
= 11377 11139
refl 11376
law 11386
subst 11385 9584 51 9599 11387
subst 11378 11379 11253 11384 11388
spec 9606 10983 9607
subst 11375 11376 11253 11389 11390
refl 11345
law 11392
subst 11374 11306 11253 11391 11393
subst 11348 11349 11318 11372 11394
spec 7657 11253 11162
subst 11316 11345 11318 11395 11396
subst 11316 11318 11260 11343 11397
refl 11313
law 11399
subst 11315 11307 11260 11398 11400
+ 1 11310
= 11311 11402
refl 11308
law 11404
subst 11403 11306 11253 11391 11405
subst 11312 11313 11261 11401 11406
* 11255 1
+ 55 7655
= 11408 11409
spec 7658 341 7659
spec 11410 11253 11411
subst 11258 11308 11261 11407 11412
subst 11258 11261 10795 11305 11413
* 193 1
s 11415
* 11252 11416
* 11255 10785
= 11418 11408
= 10785 1
+ 10983 51
+ 10987 51
= 11422 1
+ 51 10778
+ 1 11424
spec 8950 10778 8952
+ 10778 51
+ 1 11427
+ 433 51
+ 5 11429
= 11430 8
= 10850 11187
spec 15 10778 1114
spec 11432 51 11433
refl 11428
law 11435
subst 11431 11427 11424 11434 11436
spec 11023 51 11024
subst 11423 11428 11425 11437 11438
subst 11423 11425 11253 11426 11439
s 10983
= 1 11422
+ 10983 0
s 11443
+ 10987 0
s 11445
= 11446 193
add0 10983
law 11448
refl 11444
law 11450
subst 11447 11443 10983 11449 11451
addS 10983 0
law 11453
subst 11423 11444 11441 11452 11454
refl 11421
law 11456
subst 11442 11421 11441 11455 11457
= 10785 193
= 10784 1
* 341 1
* 7654 5
= 11462 1
+ 55 10778
+ 7942 433
= 11465 11187
refl 11464
law 11467
subst 11466 55 1 8039 11468
spec 7657 1 11162
subst 11463 11464 10983 11469 11470
= 10784 64
refl 11415
law 11473
subst 11472 193 341 3249 11474
subst 11460 11461 10983 11471 11475
refl 11416
law 11477
subst 11459 11415 10983 11476 11478
subst 11420 11441 11421 11458 11479
subst 11420 11421 11253 11440 11480
refl 11417
law 11482
subst 11419 11416 11253 11481 11483
* 1 10785
= 10786 11485
s 193
= 10783 1
+ 341 51
+ 7654 51
= 11490 1
+ 51 3092
+ 51 3137
= 11493 341
refl 11492
law 11495
subst 11494 3092 341 3235 11496
spec 9458 51 10040
subst 11491 11492 11252 11497 11498
s 341
= 1 11490
+ 341 0
s 11502
+ 7654 0
s 11504
= 11505 193
add0 341
law 11507
refl 11503
law 11509
subst 11506 11502 341 11508 11510
addS 341 0
law 11512
subst 11491 11503 11500 11511 11513
refl 11489
law 11515
subst 11501 11489 11500 11514 11516
= 10783 193
refl 11487
law 11519
subst 11518 193 341 3249 11520
subst 11488 11500 11489 11517 11521
subst 11488 11489 11252 11499 11522
* 11487 11416
refl 11524
law 11525
subst 11486 11487 11252 11523 11526
subst 10787 11417 11254 11484 11527
subst 10787 11254 10795 11414 11528
subst 10787 10795 10798 11251 11529
subst 10781 193 5 10782 11530
mp 10774 10775 11531
intro 11532
mp 10771 1114 11533
intro 11534
gen 11535
mp 196 10764 11536
intro 11537
dne 11538
intro 11539
gen 11540
mp 441 10762 11541
intro 11542
spec 198 1 1114
spec 2629 1 2630
mp 377 11545 1114
mp 2627 11546 2785
intro 11547
mp 192 11544 11548
intro 11549
gen 11550
mp 432 11543 11551
intro 11552
= 8 246
imp 11554 89
all 11555
imp 11556 89
imp 11557 416
imp 377 11558
all 11559
imp 11560 420
imp 11561 89
imp 11562 89
imp 377 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 428 11568
all 11569
imp 1163 416
imp 377 11571
all 11572
imp 11573 200
imp 11574 89
imp 11575 89
imp 377 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
ind 428
= 59 168
imp 11583 89
all 11584
imp 11585 89
imp 1163 11586
imp 377 11587
all 11588
imp 102 89
imp 11589 11590
imp 11591 89
imp 11592 89
imp 345 11593
imp 11594 89
spec 11579 193 1114
mp 345 1114 3251
spec 3228 1 3229
spec 3227 0 11598
mp 377 11599 1114
mp 1163 11600 1114
mp 3204 3205 11601
intro 11602
dne 11603
intro 11604
intro 11605
gen 11606
mp 11589 1114 11607
mp 102 11608 6824
intro 11609
mp 11592 11597 11610
intro 11611
mp 11595 11596 11612
intro 11613
mp 11581 11582 11614
= 8 223
imp 11616 89
all 11617
imp 11618 89
imp 11619 416
imp 377 11620
all 11621
imp 635 89
imp 11622 11623
imp 11624 89
imp 11625 89
imp 377 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
* 5 168
= 341 11632
imp 11633 89
all 11634
imp 11635 89
* 17 246
= 59 11637
imp 11638 89
all 11639
imp 11640 89
imp 11557 11641
imp 377 11642
all 11643
= 113 11632
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
imp 11644 11649
imp 11650 89
imp 11651 89
imp 11636 11652
imp 11653 89
spec 11629 11229 1114
= 341 168
imp 11656 89
all 11657
imp 11658 89
spec 384 1 1114
spec 383 6 11660
mp 377 11661 1114
spec 345 5 1114
mp 11659 11662 11663
mp 11636 1114 11664
= 1 168
imp 11666 89
= 70 112
imp 11668 89
all 11669
imp 11670 89
= 70 148
imp 11672 89
all 11673
imp 11674 89
imp 11671 11675
spec 397 1 1114
spec 396 5 11677
spec 11676 168 11678
imp 457 505
imp 377 11680
spec 11681 1 1114
mp 377 11682 1114
spec 399 17 2750
spec 209 168 2748
mp 11557 11685 1114
mp 11667 11686 1114
mp 263 11684 11687
mp 412 11683 11688
mp 416 11679 11689
mp 11641 1114 11690
intro 11691
= 64 11632
spec 11639 5 1114
= 9412 11637
subst 977 1 168 1114 2759
* 1 246
= 251 11697
spec 66 168 1114
spec 11698 5 11699
subst 11695 168 1 11696 11700
mp 11693 11694 11701
intro 11702
mp 11641 1114 11703
intro 11704
mp 11667 11692 11705
intro 11706
dne 11707
intro 11708
intro 11709
gen 11710
mp 11644 1114 11711
= 8 11632
imp 11713 89
all 11714
imp 11715 89
spec 3375 1 3376
spec 6991 11229 11717
mp 121 11718 1114
spec 407 1 1114
spec 406 6 11720
mp 11659 11721 11663
mp 11716 11719 11722
mp 11648 11712 11723
intro 11724
mp 11651 11665 11725
intro 11726
mp 11654 11655 11727
intro 11728
intro 11729
mp 121 1114 1114
intro 11731
intro 11732
mp 421 1114 11733
intro 11734
dne 11735
mp 121 11730 11736
intro 11737
mp 419 1114 1114
intro 11739
intro 11740
mp 421 1114 11741
intro 11742
dne 11743
mp 419 11738 11744
intro 11745
mp 422 1114 1114
intro 11747
intro 11748
mp 424 1114 11749
intro 11750
dne 11751
mp 422 11746 11752
intro 11753
mp 424 1114 6163
intro 11755
dne 11756
mp 377 11754 11757
intro 11758
mp 425 11759 1114
mp 11631 1114 11760
intro 11761
gen 11762
mp 427 1114 11763
intro 11764
dne 11765
intro 11766
gen 11767
mp 11570 11615 11768
gen 11769
mp 430 11553 11770
intro 11771
+ 7491 1
= 11773 69
imp 11774 89
all 11775
imp 11776 89
= 25 7491
imp 11778 89
all 11779
imp 11780 89
= 113 8322
imp 11782 89
all 11783
imp 11784 89
+ 8322 1
= 11786 5
imp 11787 89
all 11788
imp 11789 89
imp 11790 121
imp 11785 11791
spec 6992 7488 6993
spec 11792 59 11793
= 5 7488
imp 3139 121
spec 110 5 1114
spec 11796 7488 11797
= 1 7491
refl 7488
law 11800
subst 11799 7488 5 7514 11801
mp 11795 11798 11802
mp 11781 11794 11803
= 11786 148
imp 11805 89
all 11806
imp 11807 89
imp 377 11808
imp 9112 11809
= 147 8333
imp 11811 89
all 11812
imp 11813 89
imp 108 11814
imp 7033 11815
all 11816
= 1459 112
imp 11818 89
all 11819
imp 11820 89
* 225 17
+ 11822 1
= 11823 148
imp 11824 89
all 11825
imp 11826 89
imp 108 11827
imp 11821 11828
all 11829
all 11830
spec 157 5 1114
spec 11831 5 11832
spec 11817 51 11833
spec 11810 1 11834
mp 6198 11835 6200
mp 377 11836 1114
mp 11777 11804 11837
intro 11838
gen 11839
gen 11840
mp 408 11772 11841
intro 11842
= 3219 3137
imp 11844 89
all 11845
imp 11846 89
= 8201 18
imp 11848 89
all 11849
imp 11850 89
imp 11851 6989
all 11852
spec 166 5 1114
spec 11853 1 11854
spec 164 51 11855
= 169 3137
imp 11857 89
all 11858
imp 11859 89
= 3219 168
imp 11861 89
all 11862
imp 11863 89
+ 1391 1
= 11865 246
imp 11866 89
all 11867
imp 11868 89
= 11865 5
imp 11870 89
all 11871
imp 11872 89
imp 2421 11873
imp 11869 11874
+ 1392 1
= 11876 17
imp 11877 89
all 11878
imp 11879 89
= 11876 5
imp 11881 89
all 11882
imp 11883 89
imp 108 11884
imp 11880 11885
all 11886
spec 125 3137 1114
spec 11887 6 11888
spec 11875 3092 11889
= 3137 6
imp 10020 11873
spec 110 3137 1114
spec 11892 6 11893
refl 6
law 11895
subst 11666 6 7654 10033 11896
subst 10020 7654 6 11897 10018
mp 11891 11894 11898
mp 11864 11890 11899
= 7 3137
imp 11901 89
all 11902
imp 11903 89
= 665 168
imp 11905 89
all 11906
imp 11907 89
imp 186 2421
imp 11908 11909
spec 6260 193 6261
spec 11910 3092 11911
mp 173 11912 1114
= 193 3092
imp 3232 186
spec 110 193 1114
spec 11915 3092 11916
mp 11914 11917 3250
mp 11904 11913 11918
mp 11860 11900 11919
mp 11847 11856 11920
intro 11921
gen 11922
gen 11923
mp 401 11843 11924
intro 11925
= 7980 442
imp 11927 89
all 11928
imp 11929 89
* 112 64
= 11931 69
spec 11928 64 1114
* 127 8133
= 11934 1
* 386 5
* 8333 17
= 11937 9412
refl 11936
law 11939
subst 11938 386 17 1114 11940
= 1 11937
spec 8822 1 8823
spec 8368 5 11943
subst 11942 11936 11931 11944 11940
subst 11935 11936 69 11941 11945
mp 11932 11933 11946
intro 11947
mp 11930 1114 11948
intro 11949
gen 11950
mp 389 1114 11951
intro 11952
dne 11953
intro 11954
gen 11955
gen 11956
gen 11957
mp 398 11926 11958
intro 11959
+ 9584 1
= 11961 69
imp 11962 89
all 11963
imp 11964 89
= 341 9584
imp 11966 89
all 11967
imp 11968 89
= 11961 5
imp 11970 89
all 11971
imp 11972 89
imp 11973 377
imp 11969 11974
spec 3228 9584 3229
spec 11975 59 11976
= 51 9584
= 51 1
imp 11979 377
spec 110 51 1114
spec 11980 9584 11981
= 1 9584
refl 9584
law 11984
subst 11983 9584 51 9599 11985
mp 11978 11982 11986
mp 11969 11977 11987
= 11961 148
imp 11989 89
all 11990
imp 11991 89
imp 377 11992
imp 567 11993
= 7052 8333
imp 11995 89
all 11996
imp 11997 89
imp 108 11998
imp 453 11999
all 12000
spec 7067 5 7068
spec 12001 51 12002
spec 11994 1 12003
mp 373 12004 1114
mp 377 12005 1114
mp 11965 11988 12006
intro 12007
intro 12008
gen 12009
gen 12010
mp 385 11960 12011
intro 12012
imp 301 89
all 12014
+ 544 5
= 12016 17
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 325 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
* 193 5
spec 357 12027 1114
spec 12026 17 12028
imp 333 89
all 12030
imp 12031 89
spec 12030 1 1114
= 12016 225
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 325 12038
imp 12039 89
imp 12040 333
* 470 1
+ 12042 5
= 12043 586
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 5866 12048
imp 12049 89
imp 12050 6230
all 12051
= 294 593
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
imp 283 12057
imp 12058 89
= 593 285
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 283 12064
imp 12065 89
imp 12059 12066
all 12067
all 12068
spec 362 112 1114
spec 12069 17 12070
spec 12052 5 12071
spec 12041 1 12072
mp 301 12073 1114
mp 292 12033 12074
intro 12075
mp 12032 1114 12076
intro 12077
gen 12078
mp 12015 12029 12079
intro 12080
dne 12081
gen 12082
gen 12083
gen 12084
mp 369 12013 12085
intro 12086
mp 283 1114 1114
intro 12088
intro 12089
mp 300 1114 12090
intro 12091
dne 12092
mp 283 1114 12093
mp 298 1114 1114
intro 12095
intro 12096
mp 300 1114 12097
intro 12098
dne 12099
spec 316 1 1114
= 225 1
+ 6926 17
= 12103 42
= 544 313
spec 66 279 1114
spec 12105 1 12106
refl 294
law 12108
subst 12104 293 284 12107 12109
= 1 12103
subst 12111 294 127 1114 12109
subst 12102 294 285 12110 12112
mp 286 12101 12113
intro 12114
mp 318 1114 12115
intro 12116
gen 12117
mp 297 12100 12118
intro 12119
dne 12120
mp 289 12094 12121
intro 12122
intro 12123
gen 12124
gen 12125
gen 12126
gen 12127
mp 363 12087 12128
intro 12129
= 264 168
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 263 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 356 12140
all 12141
= 7 168
imp 12143 89
all 12144
imp 12145 89
+ 10765 5
= 12147 0
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12146 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
ind 356
+ 58 0
= 12159 0
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 345 12164
imp 12165 89
spec 12155 0 1114
* 193 0
+ 12168 0
= 12169 0
spec 12161 0 1114
* 6 0
+ 12172 0
= 12173 1
mul0 193
law 12175
add0 12168
law 12177
subst 12174 12168 0 12176 12178
mp 12170 12171 12179
intro 12180
mp 12163 11597 12181
intro 12182
mp 12166 12167 12183
intro 12184
mp 12157 12158 12185
+ 234 5
= 12187 246
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 2476 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
mp 350 1114 1114
intro 12198
intro 12199
mp 352 1114 12200
intro 12201
dne 12202
+ 10171 5
= 12204 223
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
imp 2803 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
= 6 246
imp 12215 89
+ 1116 1
= 12217 223
imp 12218 89
all 12219
imp 12220 89
+ 234 168
= 12222 246
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
imp 12221 12227
imp 12228 89
spec 12212 6 1114
imp 10017 89
+ 758 1
= 12232 5
imp 12233 89
all 12234
imp 12235 89
imp 12231 12236
imp 2421 12237
spec 210 6 1114
spec 12238 246 12239
mp 6206 12240 1114
mp 12216 12241 1114
mp 12221 1114 12242
+ 251 6
= 12244 168
spec 12224 1 1114
+ 231 168
= 12247 1
s 264
+ 231 17
s 12250
= 12251 193
refl 12249
law 12253
subst 12252 264 17 1114 12254
addS 251 5
law 12256
subst 12248 12249 168 12255 12257
mp 12245 12246 12258
intro 12259
mp 12226 12243 12260
intro 12261
mp 12229 12230 12262
intro 12263
mp 12214 1114 12264
intro 12265
+ 234 0
= 12267 246
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 7041 12272
imp 12273 89
spec 12212 0 1114
spec 345 112 1114
mp 7041 1114 12276
* 246 193
+ 12278 0
= 12279 168
spec 12269 193 1114
* 223 6
+ 12282 0
= 12283 1
+ 251 246
+ 231 223
= 12286 1
+ 64 1
+ 64 168
= 12288 12289
subst 11666 6 246 1114 11896
subst 1395 246 6 12291 1420
+ 58 6
refl 12293
law 12294
subst 12290 6 246 12292 12295
subst 12287 12244 168 12258 12296
mulS 246 1
law 12298
add0 12278
law 12300
subst 12284 12278 12285 12299 12301
subst 12284 12285 168 12297 12302
mp 12280 12281 12303
intro 12304
mp 12271 12277 12305
intro 12306
mp 12274 12275 12307
intro 12308
mp 12214 1114 12309
intro 12310
mp 12216 12266 12311
intro 12312
dne 12313
mp 12214 1114 12314
intro 12315
gen 12316
mp 349 12203 12317
intro 12318
dne 12319
intro 12320
mp 263 1114 1114
intro 12322
intro 12323
mp 352 1114 12324
intro 12325
dne 12326
mp 263 12321 12327
mp 12197 1114 12328
intro 12329
gen 12330
mp 355 1114 12331
intro 12332
dne 12333
intro 12334
gen 12335
mp 12142 12186 12336
gen 12337
mp 358 12130 12338
intro 12339
imp 97 345
spec 175 0 1114
spec 12341 1 12342
mp 97 12343 2429
gen 12344
mp 346 12340 12345
intro 12346
+ 544 17
= 12348 225
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
imp 312 12353
imp 12354 89
+ 7094 112
= 12356 586
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
imp 6907 12361
imp 12362 89
= 7 6305
imp 12364 89
all 12365
imp 12366 89
+ 7094 5
= 12368 586
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 12367 12373
imp 12374 89
imp 12375 3139
imp 12363 12376
+ 7106 17
= 12378 593
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 6344 12383
imp 12384 89
= 7 6340
imp 12386 89
all 12387
imp 12388 89
+ 7106 5
= 12390 593
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12389 12395
imp 12396 89
imp 12397 104
imp 12385 12398
all 12399
= 252 690
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 250 12405
imp 12406 89
= 264 690
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 263 12412
imp 12413 89
imp 12414 104
imp 12407 12415
all 12416
all 12417
spec 276 127 1114
spec 12418 278 12419
spec 12400 5 12420
spec 12377 1 12421
+ 6310 5
= 586 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12367 12428
imp 12429 89
imp 12430 12375
+ 7128 5
= 12432 593
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 592 12437
imp 12438 89
imp 602 12439
all 12440
= 294 690
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
imp 283 12446
imp 12447 89
imp 2464 12448
all 12449
all 12450
spec 305 127 1114
spec 12451 112 12452
spec 12441 17 12453
spec 12431 5 12454
mp 321 12455 1114
mp 12355 12422 12456
spec 12431 1 12454
mp 333 12458 1114
mp 12040 12457 12459
intro 12460
intro 12461
gen 12462
gen 12463
gen 12464
gen 12465
gen 12466
mp 340 12347 12467
intro 12468
mp 291 1114 12090
intro 12470
dne 12471
mp 283 1114 12472
spec 12350 1 1114
= 12103 1
subst 12475 285 127 6854 12110
mp 295 12474 12476
intro 12477
mp 12352 1114 12478
intro 12479
gen 12480
mp 288 6847 12481
intro 12482
dne 12483
mp 298 12473 12484
intro 12485
intro 12486
gen 12487
gen 12488
gen 12489
gen 12490
mp 306 12469 12491
intro 12492
imp 236 89
all 12494
= 112 17
= 232 12250
= 1397 3143
= 127 112
imp 12498 12499
= 4072 13
= 225 5
imp 12501 12502
all 12503
spec 46 112 1114
spec 12504 17 12505
spec 12500 231 12506
+ 10633 127
= 12508 1
= 586 1
+ 10171 112
+ 10633 112
= 12511 12512
imp 412 3139
imp 121 12514
spec 214 5 1114
spec 12515 1 12516
= 665 226
imp 12518 89
all 12519
imp 12520 89
= 224 1755
imp 12522 89
all 12523
imp 12524 89
+ 5699 112
= 12526 586
+ 10171 127
= 12528 586
imp 12529 204
imp 12527 12530
imp 12525 12531
= 1494 1868
imp 12533 89
all 12534
imp 12535 89
+ 5816 127
= 12537 593
* 1755 1
+ 12539 225
= 12540 593
imp 12541 204
imp 12538 12542
imp 12536 12543
all 12544
= 1756 4101
imp 12546 89
all 12547
imp 12548 89
+ 6016 225
= 12550 690
* 1868 1
+ 12552 17
= 12553 690
imp 12554 204
imp 12551 12555
imp 12549 12556
all 12557
all 12558
= 224 4166
imp 12560 89
all 12561
imp 12562 89
* 4101 5
+ 12564 112
= 12565 738
* 4101 1
+ 12567 17
= 12568 738
imp 12569 204
imp 12566 12570
imp 12563 12571
all 12572
all 12573
all 12574
= 232 745
= 235 745
imp 12577 204
imp 12576 12578
imp 230 12579
all 12580
all 12581
all 12582
all 12583
spec 244 225 1114
spec 12584 127 12585
spec 12575 17 12586
spec 12559 112 12587
spec 12545 1 12588
spec 12532 5 12589
mp 12521 12590 1114
mp 236 12591 1114
mp 233 12592 1114
mp 108 12517 12593
= 1494 1755
imp 12595 89
all 12596
imp 12597 89
= 12508 586
= 12511 586
imp 12600 412
imp 12599 12601
imp 12598 12602
= 1756 1868
imp 12604 89
all 12605
imp 12606 89
+ 5816 225
= 12608 593
+ 12539 127
= 12610 593
imp 12611 204
imp 12609 12612
imp 12607 12613
all 12614
= 1869 4101
imp 12616 89
all 12617
imp 12618 89
+ 6016 586
= 12620 690
imp 12621 12555
imp 12619 12622
all 12623
all 12624
spec 12575 112 12586
spec 12625 17 12626
spec 12615 5 12627
spec 12603 1 12628
mp 230 12629 1114
mp 233 12630 1114
mp 236 12631 1114
mp 204 12594 12632
subst 2522 5 1 12633 2605
subst 977 1 5 12634 2759
refl 12250
law 12636
subst 12513 5 1 12635 12637
= 1 12526
refl 235
law 12640
subst 12639 235 225 1114 12641
subst 12510 235 12250 12638 12642
subst 12509 225 12250 12643 1114
mp 12497 12507 12644
mp 12496 1114 12645
intro 12646
gen 12647
mp 12495 1114 12648
intro 12649
dne 12650
mp 37 1114 12651
intro 12652
gen 12653
mp 255 1114 12654
intro 12655
dne 12656
intro 12657
mp 268 1114 1114
intro 12659
intro 12660
mp 270 1114 12661
intro 12662
dne 12663
mp 268 12658 12664
intro 12665
mp 270 1114 12324
intro 12667
dne 12668
mp 263 12666 12669
intro 12670
mp 271 12671 1114
intro 12672
mp 256 1114 1114
intro 12674
intro 12675
mp 258 1114 12676
intro 12677
dne 12678
mp 256 12673 12679
intro 12680
mp 250 1114 1114
intro 12682
intro 12683
mp 258 1114 12684
intro 12685
dne 12686
mp 250 12681 12687
intro 12688
mp 259 12689 1114
intro 12690
intro 12691
gen 12692
gen 12693
gen 12694
gen 12695
mp 277 12493 12696
intro 12697
s 12508
+ 12699 1
= 12700 12508
imp 12701 89
all 12702
imp 12703 89
spec 181 232 1114
+ 12526 1
= 12706 12508
imp 12707 89
all 12708
imp 12709 89
= 12700 12526
imp 12711 89
all 12712
imp 12713 89
* 1755 112
+ 12715 225
s 12716
+ 12717 1
* 1755 17
+ 12719 127
= 12718 12720
imp 12721 89
all 12722
imp 12723 89
+ 12720 1
= 12725 5
imp 12726 89
all 12727
imp 12728 89
= 12718 5
imp 12730 89
all 12731
imp 12732 89
imp 12729 12733
imp 12724 12734
* 1868 127
+ 12736 586
s 12737
+ 12738 1
= 12739 17
imp 12740 89
all 12741
imp 12742 89
= 12739 5
imp 12744 89
all 12745
imp 12746 89
imp 108 12747
imp 12743 12748
all 12749
s 232
spec 125 12751 1114
spec 12750 235 12752
spec 12735 232 12753
+ 10633 226
+ 12755 1
= 12756 12526
imp 12757 89
all 12758
imp 12759 89
= 12700 12755
imp 12761 89
all 12762
imp 12763 89
+ 12715 1755
= 12718 12765
imp 12766 89
all 12767
imp 12768 89
+ 12765 1
= 12770 5
imp 12771 89
all 12772
imp 12773 89
imp 12774 12733
imp 12769 12775
spec 12750 12286 12752
spec 12776 235 12777
+ 10633 223
+ 12779 1
= 12780 12755
imp 12781 89
all 12782
imp 12783 89
= 12700 12779
imp 12785 89
all 12786
imp 12787 89
+ 12715 226
= 12718 12789
imp 12790 89
all 12791
imp 12792 89
+ 12789 1
= 12794 5
imp 12795 89
all 12796
imp 12797 89
imp 12798 12733
imp 12793 12799
+ 231 246
spec 12750 12801 12752
spec 12800 12286 12802
= 12751 12801
= 12699 1
imp 12805 12733
spec 110 12751 1114
spec 12806 12801 12807
= 1 12779
addS 231 112
law 12810
refl 12801
law 12812
subst 12809 12801 12751 12811 12813
mp 12804 12808 12814
mp 12788 12803 12815
+ 10633 1
= 12817 10633
imp 12818 89
all 12819
imp 12820 89
+ 12715 1
= 12822 12715
imp 12823 89
all 12824
imp 12825 89
+ 12715 5
= 12794 12827
imp 12828 89
all 12829
imp 12830 89
imp 1498 12831
imp 12826 12832
+ 12736 1
= 12834 12736
imp 12835 89
all 12836
imp 12837 89
+ 12736 17
+ 12839 1
+ 12736 5
= 12840 12841
imp 12842 89
all 12843
imp 12844 89
imp 108 12845
imp 12838 12846
all 12847
* 4101 225
+ 12849 1
= 12850 112
imp 12851 89
all 12852
imp 12853 89
+ 12849 17
+ 12855 1
= 12856 135
imp 12857 89
all 12858
imp 12859 89
imp 108 12860
imp 12854 12861
all 12862
all 12863
spec 144 231 1114
spec 12864 231 12865
spec 12848 246 12866
spec 12833 223 12867
spec 92 231 1114
mp 12821 12868 12869
mp 230 12870 1114
mp 12784 12816 12871
mp 12764 12778 12872
+ 5699 1
= 12874 12526
imp 12875 89
all 12876
imp 12877 89
= 12756 5699
imp 12879 89
all 12880
imp 12881 89
= 12770 12719
imp 12883 89
all 12884
imp 12885 89
+ 12719 1
= 12887 5
imp 12888 89
all 12889
imp 12890 89
imp 12891 12774
imp 12886 12892
+ 12736 1868
+ 12894 1
= 12895 17
imp 12896 89
all 12897
imp 12898 89
= 12895 5
imp 12900 89
all 12901
imp 12902 89
imp 108 12903
imp 12899 12904
all 12905
spec 125 12286 1114
spec 12906 234 12907
spec 12893 235 12908
* 226 168
+ 12910 1
= 12911 5699
imp 12912 89
all 12913
imp 12914 89
= 12756 12910
imp 12916 89
all 12917
imp 12918 89
* 1755 246
= 12770 12920
imp 12921 89
all 12922
imp 12923 89
+ 12920 1
= 12925 5
imp 12926 89
all 12927
imp 12928 89
imp 12929 12774
imp 12924 12930
spec 12906 12282 12907
spec 12931 234 12932
= 12286 12282
= 12755 1
imp 12935 12774
spec 110 12286 1114
spec 12936 12282 12937
= 1 12910
mulS 223 5
law 12940
refl 12282
law 12942
subst 12939 12282 12286 12941 12943
mp 12934 12938 12944
mp 12919 12933 12945
= 1494 226
imp 12947 89
all 12948
imp 12949 89
= 1756 1755
imp 12951 89
all 12952
imp 12953 89
= 12925 5816
imp 12955 89
all 12956
imp 12957 89
imp 2421 12958
imp 12954 12959
= 1869 1868
imp 12961 89
all 12962
imp 12963 89
* 1868 17
+ 12965 1
= 12966 6016
imp 12967 89
all 12968
imp 12969 89
imp 108 12970
imp 12964 12971
all 12972
= 4102 112
imp 12974 89
all 12975
imp 12976 89
* 4101 17
+ 12978 1
= 12979 148
imp 12980 89
all 12981
imp 12982 89
imp 108 12983
imp 12977 12984
all 12985
all 12986
spec 157 223 1114
spec 12987 223 12988
spec 12973 6 12989
spec 12960 1 12990
spec 92 223 1114
mp 12950 12991 12992
mp 186 12993 1114
mp 12915 12946 12994
mp 12882 12909 12995
= 235 235
spec 12876 17 1114
mp 12997 12998 12641
intro 12999
mp 12878 12996 13000
mp 12760 12873 13001
mp 12714 12754 13002
= 235 232
= 12526 1
imp 13005 12729
spec 110 235 1114
spec 13006 232 13007
= 1 12508
refl 232
law 13010
subst 13009 232 225 1114 13011
subst 13005 225 232 13012 1114
mp 13004 13008 13013
mp 12710 13003 13014
mp 12704 12705 13015
intro 13016
imp 204 89
spec 221 1 1114
spec 220 5 13019
mp 13018 13020 1114
mp 186 13017 13021
intro 13022
dne 13023
intro 13024
intro 13025
intro 13026
gen 13027
gen 13028
gen 13029
gen 13030
gen 13031
gen 13032
mp 245 12698 13033
intro 13034
imp 977 89
spec 209 5 2748
imp 420 412
spec 206 5 1114
spec 13038 1 13039
mp 200 13040 1114
mp 204 13037 13041
spec 11796 1 11797
subst 977 1 5 1114 2759
mp 104 13043 13044
mp 108 1114 13045
intro 13046
mp 13036 13042 13047
intro 13048
gen 13049
gen 13050
mp 222 13035 13051
intro 13052
spec 6260 1 6261
spec 2423 5 13054
spec 6586 1 6587
mp 108 13056 1114
mp 187 13057 1114
mp 186 13055 13058
mp 204 13059 1114
mp 6246 6247 13060
intro 13061
dne 13062
intro 13063
intro 13064
gen 13065
gen 13066
mp 215 13053 13067
intro 13068
mp 192 11544 1114
= 224 112
imp 13071 89
all 13072
imp 13073 89
spec 13072 1 1114
+ 223 5
= 13076 1
= 1 133
refl 135
law 13079
subst 13078 135 17 1114 13080
subst 1381 17 135 13081 1383
= 13076 128
+ 51 3143
+ 112 193
+ 127 6
= 1 13086
= 13086 1
+ 112 341
+ 127 7654
= 13090 1
+ 51 113
+ 51 5803
= 13093 341
spec 1398 1 1399
refl 13092
law 13096
subst 13094 113 3143 13095 13097
+ 127 341
+ 51 128
= 13099 13100
spec 4052 51 4053
spec 13101 1 13102
subst 13091 13092 13084 13098 13103
= 13086 128
refl 13085
law 13106
subst 13105 193 341 3249 13107
subst 13088 13089 13084 13104 13108
subst 13087 13085 13084 13109 13107
+ 1394 1
+ 7636 5
= 13112 1
+ 7636 1
= 13114 13100
spec 9459 112 9460
spec 13115 1 13116
subst 13113 13092 13084 13098 13117
= 13076 13
refl 665
law 13120
subst 13119 246 1394 1418 13121
subst 13077 13111 13084 13118 13122
subst 13077 13084 13085 13110 13123
subst 13083 193 5 10782 13124
subst 13077 135 17 13082 13125
mp 2414 13075 13126
intro 13127
mp 13074 1114 13128
intro 13129
gen 13130
mp 196 13070 13131
intro 13132
dne 13133
mp 2417 1114 13134
intro 13135
= 112 1
= 112 113
= 1 1402
refl 3151
law 13140
subst 13139 3151 17 3155 13141
subst 13138 0 1 2785 13142
subst 13137 25 5 1114 13143
mp 37 1114 13144
intro 13145
dne 13146
mp 2417 1114 13147
intro 13148
mp 192 13136 13149
intro 13150
dne 13151
mp 2417 1114 13152
intro 13153
gen 13154
mp 107 1114 13155
intro 13156
dne 13157
intro 13158
intro 13159
gen 13160
gen 13161
mp 211 13069 13162
intro 13163
imp 186 89
imp 13165 1135
all 13166
imp 206 13167
all 13168
imp 97 89
imp 13170 1163
all 13171
ind 206
mp 97 1114 2429
intro 13174
dne 13175
intro 13176
gen 13177
mp 13172 13173 13178
spec 175 1 1114
spec 174 17 13180
imp 11623 457
spec 13182 1 1114
= 224 6
imp 13184 89
all 13185
imp 13186 89
imp 635 13187
spec 175 17 1114
spec 13188 1 13189
mp 121 13190 1114
subst 2587 193 5 10782 13191
mp 2417 1114 13192
intro 13193
mp 420 13183 13194
mp 412 13181 13195
subst 11619 193 5 10782 13196
mp 1340 1114 13197
intro 13198
gen 13199
mp 196 13070 13200
intro 13201
dne 13202
mp 1135 1114 13203
intro 13204
spec 97 6 1114
subst 11557 0 1 2785 13206
mp 1135 1114 13207
intro 13208
mp 192 13205 13209
intro 13210
dne 13211
intro 13212
gen 13213
intro 13214
gen 13215
mp 13169 13179 13216
mp 207 13164 13217
intro 13218
= 193 0
imp 13220 89
= 6 193
imp 13222 89
all 13223
imp 13224 89
imp 13221 13225
imp 198 13226
all 13227
= 0 0
imp 13229 89
= 0 193
imp 13231 89
all 13232
imp 13233 89
imp 13230 13234
ind 198
refl 0
law 13237
mp 13229 1114 13238
intro 13239
dne 13240
intro 13241
mp 13235 13236 13242
= 193 193
spec 13223 1 1114
refl 193
law 13246
mp 13244 13245 13247
intro 13248
intro 13249
intro 13250
gen 13251
mp 13228 13243 13252
mp 199 13219 13253
intro 13254
mp 186 13055 1114
spec 109 5 1168
subst 2522 5 1 1114 2605
mp 977 13257 13258
mp 204 13256 13259
mp 6246 6247 13260
intro 13261
intro 13262
gen 13263
gen 13264
mp 190 13255 13265
intro 13266
nz 1
law 13268
+ 5 193
= 13270 2602
+ 1 6
= 13272 2569
= 6 0
imp 13273 13274
+ 1 168
= 13276 13
= 168 5
imp 13277 13278
all 13279
spec 46 193 1114
spec 13280 0 13281
spec 13275 5 13282
+ 17 6
= 13284 1
= 1 3151
refl 2602
law 13287
subst 13286 2602 5 10023 13288
subst 10002 5 2602 13289 1114
+ 17 7654
= 13291 1
+ 17 341
= 13293 10011
spec 4030 51 4031
spec 13294 1 13295
subst 13292 8949 9999 10009 13296
= 13284 25
refl 13270
law 13299
subst 13298 193 341 3249 13300
subst 13285 8948 9999 13297 13301
subst 13285 9999 7 10038 13302
subst 13285 7 2602 13290 13303
mp 13271 13283 13304
mp 13220 13269 13305
mp 89 1114 13306
intro 13307
gen 13308
mp 179 1114 13309
intro 13310
dne 13311
intro 13312
gen 13313
mp 182 13267 13314
intro 13315
spec 11906 1 1114
+ 246 5
= 13318 193
= 1 135
refl 25
law 13321
subst 13320 25 5 1114 13322
subst 2522 5 25 13323 2605
= 13318 1
+ 51 42
s 25
s 135
= 1 13328
= 13328 1
+ 42 51
+ 1807 51
= 13332 1
+ 1 3141
spec 8950 17 8952
+ 1 3129
+ 5 1391
= 13337 8
refl 13336
law 13339
subst 13338 3129 3141 3146 13340
+ 1807 1
= 13342 4028
spec 22 17 4005
spec 13343 51 13344
subst 13333 13336 13334 13341 13345
subst 13333 13334 13326 13335 13346
s 42
= 1 13332
+ 42 0
s 13350
+ 1807 0
s 13352
= 13353 193
add0 42
law 13355
refl 13351
law 13357
subst 13354 13350 42 13356 13358
addS 42 0
law 13360
subst 13333 13351 13348 13359 13361
refl 13331
law 13363
subst 13349 13331 13348 13362 13364
= 13328 193
spec 3144 1 3145
refl 13327
law 13368
subst 13366 25 42 13367 13369
subst 13330 13348 13331 13365 13370
subst 13330 13331 13326 13347 13371
subst 13329 13327 13326 13372 13369
+ 1394 5
= 13374 1
+ 51 135
= 13376 341
refl 10011
law 13378
subst 13377 25 42 13367 13379
= 13111 13092
spec 9459 17 9460
spec 13381 1 13382
subst 13375 10011 13326 13380 13383
= 13318 13
refl 169
law 13386
subst 13385 168 3141 3163 13387
subst 13325 10010 13326 13384 13388
subst 13325 13326 13327 13373 13389
subst 13319 25 5 13324 13390
mp 170 13317 13391
intro 13392
mp 11908 1114 13393
intro 13394
gen 13395
mp 107 1114 13396
intro 13397
dne 13398
intro 13399
gen 13400
gen 13401
mp 176 13316 13402
intro 13403
spec 130 1 1114
+ 113 5
= 13406 18
= 8201 113
= 5803 112
imp 13408 13409
= 5669 8
= 5668 5
imp 13411 13412
all 13413
spec 40 113 1114
spec 13414 17 13415
spec 13410 5 13416
+ 5803 17
= 13418 1
+ 1 1807
+ 133 5
= 1 13421
= 13421 1
+ 3942 5
= 13424 1
+ 5 3143
spec 32 112 4032
+ 17 5803
= 13428 25
refl 4028
law 13430
subst 13429 113 3143 13095 13431
spec 4062 1 4066
subst 13425 4028 13426 13432 13433
subst 13425 13426 13420 13427 13434
= 13421 13
spec 1398 5 1399
refl 159
law 13438
subst 13436 135 1807 13437 13439
subst 13423 13342 13420 13435 13440
subst 13422 159 13420 13441 13439
+ 3143 5
+ 4218 17
= 13444 1
+ 1 135
+ 5 133
= 13447 8
refl 13446
law 13449
subst 13448 135 1807 13437 13450
+ 4218 1
= 13452 4047
spec 22 112 4005
spec 13453 5 13454
subst 13445 13446 13420 13451 13455
= 13418 42
refl 13406
law 13458
subst 13457 113 3143 13095 13459
subst 13419 13443 13420 13456 13460
subst 13419 13420 159 13442 13461
subst 13419 159 18 1114 13462
mp 13407 13417 13463
mp 114 13405 13464
intro 13465
mp 132 1114 13466
intro 13467
gen 13468
mp 162 1114 13469
intro 13470
dne 13471
intro 13472
gen 13473
gen 13474
gen 13475
mp 167 13404 13476
intro 13477
* 225 112
+ 13479 1
= 13480 146
imp 13481 89
all 13482
imp 13483 89
* 586 127
+ 13485 1
= 13486 13479
imp 13487 89
all 13488
imp 13489 89
+ 8109 7980
+ 13479 13491
= 13492 146
spec 13488 13491 1114
+ 8134 64
+ 13485 13495
= 13496 8606
= 1 7283
refl 549
law 13499
subst 13498 549 127 1114 13500
subst 4079 127 549 13501 4081
* 7283 5
+ 8134 13503
+ 13485 13504
* 7283 1
= 13505 13506
= 1 5803
refl 113
law 13509
subst 13508 113 17 1114 13510
subst 1381 17 113 13511 1383
= 13505 1
+ 8109 8249
+ 7324 13514
+ 64 13515
* 549 113
* 7283 5803
= 1 13518
= 13518 1
* 4845 3143
+ 17 586
* 13522 4218
= 13523 1
+ 64 8109
+ 7324 8249
+ 13525 13526
+ 8133 8134
* 127 586
+ 7343 13529
+ 13528 13530
= 13531 1
+ 8109 13526
+ 64 13533
+ 8134 13530
+ 8133 13535
= 13536 8152
+ 8134 7370
+ 7343 9444
= 13538 13539
spec 10452 7324 10453
spec 13540 8249 13541
refl 13534
law 13543
subst 13537 13533 13515 13542 13544
+ 13528 1
+ 8133 9444
= 13546 13547
spec 8269 8109 8270
spec 13548 13526 13549
subst 13532 13534 13516 13545 13550
* 5 3143
* 225 3143
+ 13552 13553
* 17 4218
* 586 4218
+ 13555 13556
= 13557 1
+ 13525 13553
+ 13528 13556
= 13560 13546
= 13556 1
+ 7651 13479
+ 7953 13485
= 13564 1
+ 7324 13479
+ 7343 13485
= 13567 7370
spec 7960 112 7961
refl 13566
law 13570
subst 13568 13479 8249 13569 13571
+ 1 13485
= 13564 13573
refl 13563
law 13575
subst 13574 7651 7324 7962 13576
subst 13565 13566 13526 13572 13577
* 586 8
+ 7953 7959
= 13579 13580
* 593 8
* 593 5
+ 13583 10596
= 13582 13584
all 13585
spec 74 225 1114
spec 13586 1 13587
spec 13581 112 13588
subst 13562 13563 13526 13578 13589
refl 13559
law 13591
subst 13561 13553 13526 13590 13592
+ 1 13556
= 13557 13594
= 13555 1
+ 59 8109
+ 69 8134
= 13598 10289
refl 13597
law 13600
subst 13599 59 64 9504 13601
spec 7505 1 7506
spec 72 112 13603
subst 13596 13597 13525 13602 13604
refl 13554
law 13606
subst 13595 13552 13525 13605 13607
subst 13558 13559 13527 13593 13608
* 13522 1
+ 70 7959
= 13610 13611
* 135 1
+ 386 59
= 13613 13614
all 13615
spec 80 5 1114
spec 13616 225 13617
spec 13612 3143 13618
subst 13524 13554 13527 13609 13619
subst 13524 13527 13516 13551 13620
* 4845 113
* 13522 5803
= 13623 13610
refl 13622
law 13625
subst 13624 113 3143 13095 13626
* 1 5803
= 13518 13628
spec 7598 5 7599
refl 13517
law 13631
subst 13629 549 4845 13630 13632
subst 13520 13622 13521 13627 13633
subst 13520 13521 13516 13621 13634
subst 13519 13517 13516 13635 13632
+ 7324 8109
+ 64 13637
+ 8249 13638
+ 7343 8134
+ 8133 13640
+ 13529 13641
= 13642 1
+ 8249 13637
+ 64 13644
+ 13529 13640
+ 8133 13646
= 13647 8152
= 13646 1
+ 8249 8109
+ 7324 13650
+ 13529 8134
+ 7343 13652
= 13653 7370
+ 13529 1
+ 1 13529
= 13655 13656
spec 15 8249 1114
spec 13657 8109 13658
refl 13651
law 13660
subst 13654 13650 13514 13659 13661
+ 13529 7370
+ 7343 13655
= 13663 13664
* 225 593
+ 13666 8
+ 13666 1
+ 5 13668
= 13667 13669
all 13670
spec 34 8249 1114
spec 13671 7324 13672
spec 13665 8109 13673
subst 13649 13651 13515 13662 13674
refl 13645
law 13676
subst 13648 13644 13515 13675 13677
+ 13529 8152
+ 8133 13655
= 13679 13680
spec 13671 64 13672
spec 13681 13637 13682
subst 13643 13645 13516 13678 13683
* 549 1
+ 8109 13685
+ 8249 13686
+ 13529 13504
= 13688 13655
= 13504 1
+ 64 7324
+ 8109 13691
+ 8133 7343
+ 8134 13693
= 13694 1
+ 8109 7324
+ 64 13696
+ 8134 7343
+ 8133 13698
= 13699 8152
spec 10290 7324 10291
refl 13697
law 13702
subst 13700 13696 13637 13701 13703
+ 8134 8152
= 13705 13547
spec 10452 64 10453
spec 13706 7324 13707
subst 13695 13697 13638 13704 13708
= 13504 9444
= 13503 1
* 4845 1
* 13522 5
= 13713 1
+ 59 7651
+ 69 7953
= 13716 1
+ 64 7651
+ 8133 7953
= 13719 8152
refl 13718
law 13721
subst 13720 7651 7324 7962 13722
= 13716 7966
refl 13715
law 13725
subst 13724 59 64 9504 13726
subst 13717 13718 13691 13723 13727
spec 13612 1 13618
subst 13714 13715 13691 13728 13729
= 13503 64
refl 13685
law 13732
subst 13731 549 4845 13630 13733
subst 13711 13712 13691 13730 13734
refl 13686
law 13736
subst 13710 13685 13691 13735 13737
subst 13690 13692 13638 13709 13738
refl 13687
law 13740
subst 13689 13686 13638 13739 13741
+ 1 13504
= 13505 13743
+ 13479 13686
refl 13745
law 13746
subst 13744 13479 8249 13569 13747
subst 13513 13687 13639 13742 13748
subst 13513 13639 13516 13684 13749
subst 13513 13516 13517 13636 13750
subst 13507 113 17 13512 13751
subst 13497 549 127 13502 13752
mp 13493 13494 13753
intro 13754
mp 13490 1114 13755
intro 13756
gen 13757
mp 116 1114 13758
intro 13759
dne 13760
mp 13484 1114 13761
intro 13762
gen 13763
mp 131 1114 13764
intro 13765
dne 13766
intro 13767
intro 13768
gen 13769
gen 13770
gen 13771
gen 13772
mp 158 13478 13773
intro 13774
+ 225 112
+ 13776 1
= 13777 133
imp 13778 89
all 13779
imp 13780 89
+ 586 127
+ 13782 1
= 13783 13776
imp 13784 89
all 13785
imp 13786 89
+ 13776 8
= 13788 133
spec 13785 8 1114
+ 13782 18
= 13791 3143
+ 7283 1
= 13791 13793
= 13791 1
+ 112 225
+ 5 13796
+ 1 13797
+ 549 113
+ 7283 5803
= 1 13800
= 13800 1
+ 4845 3143
+ 13522 4218
= 13804 1
+ 1 13796
+ 5 13806
spec 32 13796 4032
+ 225 3143
+ 5 13809
+ 586 4218
+ 17 13811
= 13812 25
= 13811 1
+ 1 13776
+ 5 13782
= 13816 8
spec 7598 112 7599
refl 13815
law 13819
subst 13817 13776 13796 13818 13820
+ 586 8
+ 5 1505
= 13822 13823
+ 593 8
+ 5 3949
= 13825 13826
all 13827
spec 34 225 1114
spec 13828 1 13829
spec 13824 112 13830
subst 13814 13815 13806 13821 13831
refl 13810
law 13833
subst 13813 13809 13806 13832 13834
+ 13522 1
+ 17 1505
= 13836 13837
spec 4064 225 4065
spec 13838 3143 13839
subst 13805 13810 13807 13835 13840
subst 13805 13807 13798 13808 13841
+ 4845 113
+ 13522 5803
= 13844 13836
refl 13843
law 13846
subst 13845 113 3143 13095 13847
+ 1 5803
= 13800 13849
refl 13799
law 13851
subst 13850 549 4845 13630 13852
subst 13802 13843 13803 13848 13853
subst 13802 13803 13798 13842 13854
subst 13801 13799 13798 13855 13852
+ 13796 13
+ 127 586
+ 13858 755
= 13859 1
+ 1 4845
+ 112 13861
+ 5 13522
+ 127 13863
= 13864 1
+ 112 4845
+ 1 13866
+ 127 13522
+ 5 13868
= 13869 8
+ 127 25
= 13871 4061
spec 4052 5 4053
spec 13872 225 13873
refl 13867
law 13875
subst 13870 13866 13797 13874 13876
spec 4048 4845 4054
subst 13865 13867 13798 13877 13878
+ 225 13
+ 112 13880
+ 586 755
+ 127 13882
= 13883 128
= 13882 1
+ 1 549
+ 5 7283
= 13887 8
refl 13886
law 13889
subst 13888 549 4845 13630 13890
spec 13824 5 13830
subst 13885 13886 13861 13891 13892
refl 13881
law 13894
subst 13884 13880 13861 13893 13895
+ 13858 1
+ 127 1505
= 13897 13898
+ 549 1
= 13900 4049
all 13901
spec 23 112 1114
spec 13902 225 13903
spec 13899 13 13904
subst 13860 13881 13862 13896 13905
subst 13860 13862 13798 13879 13906
+ 13796 8
+ 13858 18
= 13909 13897
refl 13908
law 13911
subst 13910 8 13 4018 13912
+ 1 18
= 13791 13914
refl 13788
law 13916
subst 13915 13776 13796 13818 13917
subst 13795 13908 13857 13913 13918
subst 13795 13857 13798 13907 13919
subst 13795 13798 13799 13856 13920
subst 13794 113 17 13512 13921
subst 13792 549 127 13502 13922
mp 13789 13790 13923
intro 13924
mp 13787 1114 13925
intro 13926
gen 13927
mp 116 1114 13928
intro 13929
dne 13930
mp 13781 1114 13931
intro 13932
gen 13933
mp 131 1114 13934
intro 13935
dne 13936
intro 13937
intro 13938
gen 13939
gen 13940
gen 13941
gen 13942
mp 145 13775 13943
intro 13944
= 4046 17
spec 11819 8 1114
+ 225 18
= 13948 1
= 13948 13
= 1 5668
subst 13951 5803 112 1114 5810
refl 112
law 13953
subst 9255 112 5803 13952 13954
+ 1 4218
+ 5668 5
= 1 13957
= 13957 1
+ 6007 5
= 13960 1
+ 5 1397
spec 32 127 4032
+ 17 549
= 13964 25
spec 7667 1 7668
refl 4047
law 13967
subst 13965 128 1397 13966 13968
+ 6007 1
+ 17 1459
= 13970 13971
spec 4064 127 4065
spec 13972 1 13973
subst 13961 4047 13962 13969 13974
subst 13961 13962 13956 13963 13975
= 13957 13
spec 7667 5 7668
refl 8201
law 13979
subst 13977 5803 4218 13978 13980
subst 13959 13452 13956 13976 13981
subst 13958 8201 13956 13982 13980
+ 127 13
+ 225 755
= 13985 1
+ 5 5668
= 13987 8
refl 13849
law 13989
subst 13988 5803 4218 13978 13990
all 13824
spec 34 127 1114
spec 13992 1 13993
spec 4051 5 13994
subst 13986 13849 13956 13991 13995
= 13948 1459
refl 4046
law 13998
subst 13997 8 13 4018 13999
subst 13949 13984 13956 13996 14000
subst 13949 13956 8201 13983 14001
subst 13950 5803 112 13955 14002
subst 13949 113 17 13512 14003
mp 13946 13947 14004
intro 14005
mp 11821 1114 14006
intro 14007
gen 14008
mp 116 1114 14009
intro 14010
dne 14011
mp 6989 1114 14012
intro 14013
gen 14014
mp 116 1114 14015
intro 14016
dne 14017
intro 14018
intro 14019
gen 14020
gen 14021
gen 14022
mp 126 13945 14023
intro 14024
spec 106 0 1114
= 3151 1
subst 14027 5 1 1114 10023
mp 2603 14026 14028
intro 14029
intro 14030
gen 14031
gen 14032
mp 111 14025 14033
intro 14034
= 3092 193
spec 100 51 1114
subst 2332 193 341 3249 13247
subst 3138 341 193 14038 3235
mp 14036 14037 14039
intro 14040
gen 14041
mp 103 14035 14042
intro 14043
spec 95 1 1114
spec 3 1 1114
mp 3 14045 14046
intro 14047
gen 14048
mp 98 14044 14049
intro 14050
= 2569 1
spec 90 0 1114
mp 14052 14053 2610
intro 14054
gen 14055
mp 93 14051 14056
intro 14057
* 69 193
* 5 193
* 17 14060
= 14059 14061
imp 84 14062
all 14063
* 59 0
* 1 0
* 5 14066
= 14065 14067
ind 84
* 69 0
= 14070 1
* 5 0
* 17 0
= 14073 70
= 1 14072
mul0 1
law 14076
refl 14066
law 14078
subst 14075 14066 0 14077 14079
refl 14072
law 14081
subst 14074 0 14066 14080 14082
= 1 14073
mul0 5
law 14085
subst 14084 14072 0 14086 14082
subst 2627 14072 14067 14083 14087
mul0 59
law 14089
subst 14071 0 14067 14088 14090
mp 14068 14069 14091
* 442 6
= 14093 1
+ 82 69
* 442 5
+ 14096 442
= 14097 1
+ 83 69
+ 10704 442
= 14100 1
+ 59 5
* 17 14102
+ 69 17
* 112 14104
= 14105 386
* 17 6
= 1 14107
mulS 5 1
law 14109
refl 14060
law 14111
subst 14108 14060 14102 14110 14112
refl 14103
law 14114
subst 14106 14102 14060 14113 14115
= 1 14105
+ 69 1
* 112 14118
+ 10704 386
= 14119 14120
spec 8336 59 8337
spec 14121 5 14122
subst 14117 14103 14099 14123 14115
subst 14101 14103 14061 14116 14124
= 14097 9809
refl 14095
law 14127
subst 14126 82 83 1114 14128
subst 14098 14099 14061 14125 14129
mulS 69 1
law 14131
subst 14094 14095 14061 14130 14132
intro 14133
gen 14134
mp 14064 14092 14135
gen 14136
gen 14137
mp 87 14058 14138
intro 14139
* 1441 5
= 14141 1
* 1 18
* 5 1441
= 14144 1
+ 9412 64
+ 8109 8133
= 14147 1
+ 70 64
+ 148 8133
+ 148 1
= 14150 14151
spec 66 1 1114
spec 65 5 14153
refl 14149
law 14155
subst 14152 64 59 14154 14156
+ 1 8133
= 14147 14158
spec 65 17 14153
refl 14146
law 14161
subst 14159 9412 70 14160 14162
subst 14148 14149 77 14157 14163
* 5 113
+ 8109 59
= 14165 14166
spec 73 17 7542
spec 14167 5 14168
subst 14145 14146 77 14164 14169
* 1441 1
* 1 1441
= 14171 14172
spec 66 18 1114
spec 14173 1 14174
subst 14142 14143 77 14170 14175
gen 14176
gen 14177
gen 14178
mp 81 14140 14179
intro 14180
* 17 13270
* 17 193
+ 69 14183
= 14182 14184
imp 72 14185
all 14186
* 5 2569
+ 59 14072
= 14188 14189
ind 72
* 17 2602
= 14192 1
= 69 1
+ 59 0
+ 69 0
= 14196 14118
refl 14195
law 14198
subst 14197 0 14072 14087 14199
= 1 14196
add0 59
law 14202
subst 14201 14195 59 14203 14199
subst 14194 14195 14189 14200 14204
= 14192 70
refl 14188
law 14207
subst 14206 2569 1 2610 14208
subst 14193 59 14189 14205 14209
mp 14190 14191 14210
* 112 13284
= 14212 1
* 17 9
s 18
* 112 14215
= 14216 1
+ 68 17
* 112 18
+ 14219 112
= 14220 1
+ 71 17
+ 442 148
+ 14223 112
= 14224 1
+ 70 17
+ 69 14226
+ 148 112
+ 442 14228
+ 442 1
= 14229 14230
* 112 6
= 1 14232
mulS 17 1
law 14234
refl 14183
law 14236
subst 14233 14183 14226 14235 14237
refl 14227
law 14239
subst 14231 14226 14183 14238 14240
+ 14223 1
+ 442 14151
= 14242 14243
+ 8104 5
+ 14245 1
+ 8104 8
= 14246 14247
all 14248
spec 23 69 1114
spec 14249 70 14250
spec 14244 17 14251
subst 14225 14227 14184 14241 14252
= 14220 3143
refl 14218
law 14255
subst 14254 68 71 1114 14256
subst 14221 14222 14184 14253 14257
mulS 17 8
law 14259
subst 14217 14218 14184 14258 14260
= 14212 386
addS 5 1
law 14263
refl 14182
law 14265
subst 14262 13270 9 14264 14266
subst 14213 14214 14184 14261 14267
intro 14268
gen 14269
mp 14187 14211 14270
gen 14271
gen 14272
mp 75 14181 14273
intro 14274
= 14060 12027
imp 65 14276
all 14277
= 14066 48
ind 65
= 14072 1
* 0 5
= 1 14282
spec 49 1 1114
refl 48
law 14285
subst 14283 48 0 14284 14286
subst 14281 0 48 14287 14077
mp 14279 14280 14288
= 14107 1
= 14104 1
+ 64 5
* 6 17
= 1 14293
spec 62 1 1114
spec 61 5 14295
refl 12027
law 14297
subst 14294 12027 14292 14296 14298
= 14104 42
refl 14102
law 14301
subst 14300 59 64 1114 14302
subst 14291 14292 12027 14299 14303
subst 14290 14102 12027 14304 14110
intro 14305
gen 14306
mp 14278 14289 14307
gen 14308
mp 67 14275 14309
intro 14310
* 6 193
+ 14060 193
= 14312 14313
imp 61 14314
all 14315
+ 14066 0
= 12168 14317
ind 61
= 12172 1
+ 14072 0
= 1 14321
add0 14066
law 14323
refl 14317
law 14325
subst 14322 14317 14066 14324 14326
subst 2627 14066 14317 14327 14080
subst 14320 0 14317 14328 12176
mp 14318 14319 14329
* 168 6
= 14331 1
+ 10254 168
= 14333 1
+ 60 6
+ 69 5
+ 14336 168
= 14337 1
+ 60 5
s 14339
+ 14336 17
s 14341
= 14342 1
+ 14102 1
s 14344
+ 14104 5
s 14346
= 14347 1
+ 14102 193
+ 14104 6
= 14350 13272
refl 14349
law 14352
subst 14351 14102 14060 14113 14353
= 1 14350
addS 14102 1
law 14356
subst 14355 14349 14345 14357 14353
subst 14348 14349 14313 14354 14358
= 14342 193
+ 14336 1
+ 14118 5
= 14361 14362
+ 532 1
+ 14230 5
= 14364 14365
all 14366
spec 29 59 1114
spec 14367 1 14368
spec 14363 5 14369
refl 14340
law 14371
subst 14360 14339 14344 14370 14372
subst 14343 14345 14313 14359 14373
addS 60 5
law 14375
subst 14338 14340 14313 14374 14376
= 14333 13276
subst 14378 58 60 1114 12295
subst 14334 14335 14313 14377 14379
mulS 6 1
law 14381
subst 14332 12293 14313 14380 14382
intro 14383
gen 14384
mp 14316 14330 14385
gen 14386
mp 63 14311 14387
intro 14388
* 51 193
= 14390 193
imp 56 14391
all 14392
* 51 0
= 14394 0
ind 56
mul0 51
law 14397
mp 14395 14396 14398
* 51 6
= 14400 1
+ 55 51
+ 7942 51
= 14403 1
+ 55 0
s 14405
+ 7942 0
s 14407
= 14408 1
s 55
s 7942
= 14411 193
refl 14410
law 14413
subst 14412 55 1 1114 14414
= 14408 193
add0 55
law 14417
refl 14406
law 14419
subst 14416 14405 55 14418 14420
subst 14409 14410 193 14415 14421
addS 55 0
law 14423
subst 14404 14406 193 14422 14424
mulS 51 1
law 14426
subst 14401 14402 193 14425 14427
intro 14428
gen 14429
mp 14393 14399 14430
mp 57 14389 14431
intro 14432
= 7488 1
+ 14066 1
+ 14072 5
= 14436 1
= 14436 13
refl 14435
law 14439
subst 14438 14066 0 14077 14440
subst 14437 2 1 14046 14441
mulS 1 0
law 14443
subst 14434 14435 1 14442 14444
gen 14445
mp 54 14433 14446
intro 14447
* 0 193
= 14449 0
imp 49 14450
all 14451
* 0 0
= 14453 0
ind 49
mul0 0
law 14456
mp 14454 14455 14457
* 0 6
= 14459 1
+ 48 0
+ 14282 0
= 14462 1
add0 48
law 14464
subst 14463 48 0 1114 14465
mulS 0 1
law 14467
subst 14460 14461 0 14466 14468
intro 14469
gen 14470
mp 14452 14458 14471
mp 50 14448 14472
intro 14473
= 113 25
imp 14475 12496
= 128 8
= 127 5
imp 14477 14478
all 14479
spec 40 17 1114
spec 14480 5 14481
spec 14476 1 14482
= 135 1
= 1807 1
spec 14 5 3234
subst 14485 13 8 14486 1114
subst 14484 42 8 14487 13367
mp 36 14483 14488
intro 14489
gen 14490
gen 14491
gen 14492
mp 47 14474 14493
intro 14494
+ 17 193
= 14496 13270
imp 14497 37
imp 38 14498
all 14499
= 2602 2569
imp 14501 104
ind 38
subst 14027 2569 1 2610 1114
subst 3139 2602 1 14504 13289
intro 14505
mp 14502 14503 14506
= 13327 9
inj 25 8
law 14509
+ 112 6
= 14511 1
subst 14512 13270 9 14264 1114
= 1 14511
addS 17 1
law 14515
refl 14496
law 14517
subst 14514 14496 13327 14516 14518
subst 13330 14496 9 14513 14519
mp 14508 14510 14520
mp 36 1114 14521
intro 14522
intro 14523
gen 14524
mp 14500 14507 14525
gen 14526
gen 14527
mp 41 14495 14528
intro 14529
+ 112 18
= 14531 1
+ 1441 5
= 14533 1
= 1386 8179
spec 4064 17 4065
spec 14535 1 14536
= 14533 13
spec 3144 5 3145
refl 19
law 14540
subst 14538 18 755 14539 14541
subst 14534 4003 31 14537 14542
= 1 14533
= 1442 8178
spec 8203 5 8204
spec 14545 1 14546
subst 14544 19 20 14547 14541
subst 14532 19 31 14543 14548
gen 14549
gen 14550
gen 14551
mp 35 14530 14552
intro 14553
+ 17 13
+ 135 17
= 1 14556
spec 8203 1 8204
spec 4063 5 14558
refl 26
law 14560
subst 14557 26 14555 14559 14561
= 14531 113
refl 20
law 14564
subst 14563 8 13 4018 14565
subst 14532 14555 26 14562 14566
subst 14534 20 26 14567 14547
gen 14568
gen 14569
gen 14570
mp 30 14554 14571
intro 14572
+ 18 193
+ 17 13270
= 14574 14575
imp 21 14576
all 14577
+ 8 0
+ 5 2569
= 14579 14580
ind 21
+ 18 0
= 14583 1
= 18 25
subst 14585 1 2569 2613 3993
add0 8
law 14587
subst 14584 8 14580 14586 14588
mp 14581 14582 14589
+ 1441 6
= 14591 1
s 19
s 14533
= 14594 1
s 20
s 14531
= 14597 1
+ 17 9
+ 112 14215
= 14600 113
= 1 13284
subst 14602 13270 9 14264 13300
refl 14599
law 14604
subst 14601 9 13270 14603 14605
= 1 14600
addS 17 8
law 14608
subst 14607 14599 14596 14609 14605
subst 14598 14599 14575 14606 14610
= 14594 193
refl 14593
law 14613
subst 14612 19 20 1114 14614
subst 14595 14596 14575 14611 14615
addS 18 1
law 14617
subst 14592 14593 14575 14616 14618
intro 14619
gen 14620
mp 14578 14590 14621
gen 14622
gen 14623
mp 24 14573 14624
intro 14625
= 13270 9994
imp 14 14627
all 14628
= 2569 2
ind 14
+ 0 5
= 1 14632
refl 2
law 14634
subst 14633 2 1 14046 14635
subst 2603 1 2 14636 2610
mp 14630 14631 14637
= 14215 1
s 13
= 1 9997
spec 11 1 1114
spec 10 5 14642
subst 14641 9994 14640 14643 10044
= 14215 193
refl 9
law 14646
subst 14645 8 13 1114 14647
subst 14639 14640 9994 14644 14648
subst 13285 9 9994 14649 14264
intro 14650
gen 14651
mp 14629 14638 14652
gen 14653
mp 16 14626 14654
intro 14655
+ 6 193
s 13270
= 14657 14658
imp 10 14659
all 14660
+ 193 0
= 14662 3239
ind 10
+ 6 0
= 14665 1
subst 13222 1 2569 2613 13247
add0 193
law 14668
subst 14666 193 3239 14667 14669
mp 14663 14664 14670
+ 168 6
= 14672 1
s 7
s 10000
= 14675 1
s 9
s 14215
= 14678 193
refl 14677
law 14680
subst 14679 9 13270 14603 14681
= 14675 193
refl 14674
law 14684
subst 14683 7 9 1114 14685
subst 14676 14677 14658 14682 14686
addS 6 1
law 14688
subst 14673 14674 14658 14687 14689
intro 14690
gen 14691
mp 14661 14671 14692
gen 14693
mp 12 14656 14694
intro 14695
+ 0 193
= 14697 193
imp 3 14698
all 14699
+ 0 0
= 14701 0
ind 3
mp 14702 14703 2787
+ 0 6
= 14705 1
s 2
s 14632
= 14708 193
refl 14707
law 14710
subst 14709 2 1 1114 14711
addS 0 1
law 14713
subst 14706 14707 193 14712 14714
intro 14715
gen 14716
mp 14700 14704 14717
mp 4 14696 14718"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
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
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (Nat.succ 0)) → False)) → False))))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (Nat.succ 0)) → False)) → False))))) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False)))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((((((n6 = n5) → (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False)))) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False))) → (n6 = n5)) → False)) → False) → (((((n6 = 0) → (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)) → False)) → False) → False)) → False)))) → (((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)) → False)) → False) → False)) → False))) → (n6 = 0)) → False)) → False) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n11 + n10))) → False)) → False) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + (n11 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n9 : Nat, ((n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((n10 + n11) = (Nat.succ 0)))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7))) → False)) → False) → (((∀ n12 : Nat, ((n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)) → False)) → False) → False)) → False) → ((n10 + n11) = n9))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = (Nat.succ 0))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = n5)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n6 + n7) = (Nat.succ 0))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → ((((n6 = n5) → (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0)))))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + (Nat.succ 0))))))) → (n6 = n5))) ∧ (((n6 = 0) → (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0))))))) ∧ ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n7) * n1))) + 0)))))) → (n6 = 0))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n11 + n10))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + n10)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n7))) + (n11 + n10))))))))))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n9 : Nat, (n6 = ((n9 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → ((n10 + n11) = (Nat.succ 0)))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n7)))) ∧ (∃ n12 : Nat, (n6 = ((n12 * (Nat.succ ((Nat.succ n9) * n7))) + n11)))) → ((n10 + n11) = n9)))))))))))))))))))))))) :=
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
