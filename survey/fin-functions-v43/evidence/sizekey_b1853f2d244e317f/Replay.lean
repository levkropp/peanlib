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
v n0
+ 0 1
v n2
+ 3 0
= 2 4
bot
imp 5 6
all 7
imp 8 6
all 9
all 10
+ 3 1
= 12 0
imp 13 6
all 14
imp 15 6
v n3
+ 17 3
+ 18 1
+ 17 0
= 19 20
imp 21 6
all 22
imp 23 6
imp 16 24
all 25
all 26
all 27
+ 17 1
= 29 3
imp 30 6
all 31
imp 32 6
= 29 0
imp 34 6
all 35
imp 36 6
imp 16 37
imp 33 38
all 39
all 40
all 41
imp 42 6
imp 28 43
imp 44 6
imp 45 6
imp 11 46
imp 47 6"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
imp 166 83
imp 178 158
all 179
all 180
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
+ 184 0
= 224 119
imp 225 83
all 226
imp 227 83
imp 92 228
all 229
all 230
all 231
imp 110 83
imp 232 233
imp 234 83
= 11 21
imp 236 83
all 237
imp 238 83
all 239
all 240
hyp
s 21
+ 243 0
= 244 8
imp 245 83
all 246
imp 247 83
imp 248 83
s 184
+ 250 0
= 251 8
imp 252 83
all 253
imp 254 83
imp 255 83
= 11 184
imp 257 83
all 258
imp 259 83
imp 256 260
spec 180 11 242
spec 261 0 262
spec 143 0 242
= 10 243
imp 265 83
all 266
imp 267 83
= 131 250
imp 269 83
all 270
imp 271 83
imp 255 166
imp 272 273
s 96
+ 275 0
= 276 20
imp 277 83
all 278
imp 279 83
= 276 8
imp 281 83
all 282
imp 283 83
imp 92 284
imp 280 285
all 286
spec 109 147 242
spec 287 12 288
spec 274 0 289
+ 147 8
= 291 12
spec 266 8 242
+ 9 20
= 294 0
* 54 8
+ 296 54
+ 55 297
= 0 243
= 243 0
+ 54 11
+ 54 21
= 302 0
* 1 8
+ 304 54
+ 51 305
+ 296 1
+ 55 307
+ 306 308
+ 305 307
= 310 297
+ 1 54
= 312 54
+ 195 54
* 54 20
+ 315 1
+ 314 316
+ 315 54
= 317 318
+ 51 314
+ 55 316
+ 320 321
+ 55 318
= 322 323
imp 319 324
imp 313 325
* 1 96
+ 327 54
* 54 96
+ 329 1
+ 328 330
= 331 8
+ 51 328
+ 55 330
+ 333 334
+ 55 8
= 335 336
imp 332 337
imp 313 338
all 339
= 312 20
* 1 111
+ 342 54
* 54 111
+ 344 1
+ 343 345
= 346 8
+ 51 343
+ 55 345
+ 348 349
= 350 213
imp 347 351
imp 341 352
all 353
all 354
* 1 203
+ 356 54
+ 357 96
= 358 8
+ 51 357
+ 55 96
+ 360 361
= 362 213
imp 359 363
imp 341 364
all 365
all 366
all 367
+ 51 111
+ 369 361
= 370 213
imp 207 371
imp 341 372
all 373
all 374
all 375
all 376
+ 1 203
= 378 20
+ 369 211
= 380 213
imp 207 381
imp 379 382
all 383
all 384
all 385
all 386
all 387
spec 222 1 242
spec 388 54 389
spec 377 305 390
spec 368 307 391
spec 355 54 392
spec 340 297 393
spec 326 0 394
spec 6 54 242
mp 313 395 396
+ 54 1
= 398 54
+ 51 54
+ 55 1
+ 400 401
+ 55 54
= 402 403
imp 399 404
imp 313 405
= 398 8
= 402 336
imp 407 408
imp 313 409
all 410
= 402 213
imp 407 412
imp 341 413
all 414
all 415
+ 54 96
= 417 8
+ 400 361
= 419 213
imp 418 420
imp 341 421
all 422
all 423
all 424
spec 377 54 390
spec 425 1 426
spec 416 54 427
spec 411 54 428
spec 406 8 429
mp 313 430 396
spec 3 54 242
mp 399 431 432
mp 311 397 433
= 11 308
= 54 306
+ 304 314
= 54 437
= 21 0
+ 437 0
= 302 440
imp 439 441
imp 438 442
= 54 8
= 184 0
+ 54 184
= 446 11
imp 445 447
imp 444 448
all 449
+ 54 20
= 451 11
imp 183 452
imp 444 453
all 454
all 455
spec 190 54 242
spec 456 11 457
spec 450 306 458
spec 443 308 459
= 54 305
= 54 0
+ 304 0
= 54 463
imp 462 464
spec 200 0 242
spec 199 54 466
spec 465 305 467
= 54 54
= 54 196
imp 462 470
+ 327 0
= 8 472
imp 88 473
all 474
spec 200 8 242
spec 475 54 476
spec 471 54 477
refl 54
law 479
mp 469 478 480
mp 461 468 481
mp 436 460 482
+ 51 307
+ 304 1
+ 55 485
+ 484 486
+ 307 485
= 488 307
+ 195 1
+ 316 490
= 491 316
+ 51 316
+ 55 490
+ 493 494
= 495 321
imp 492 496
imp 313 497
+ 327 1
+ 330 499
= 500 8
+ 51 330
+ 55 499
+ 502 503
= 504 336
imp 501 505
imp 313 506
all 507
+ 342 1
+ 345 509
= 510 8
+ 51 345
+ 55 509
+ 512 513
= 514 213
imp 511 515
imp 341 516
all 517
all 518
* 54 203
+ 520 1
+ 521 96
= 522 8
+ 51 521
+ 524 361
= 525 213
imp 523 526
imp 341 527
all 528
all 529
all 530
spec 377 307 390
spec 531 485 532
spec 519 54 533
spec 508 307 534
spec 498 0 535
mp 313 536 396
+ 1 1
= 538 1
+ 51 1
+ 401 540
= 541 401
imp 539 542
imp 399 543
= 538 8
= 541 336
imp 545 546
imp 399 547
all 548
= 398 20
= 541 213
imp 545 551
imp 550 552
all 553
all 554
+ 1 96
= 556 8
+ 51 96
+ 401 558
= 559 213
imp 557 560
imp 550 561
all 562
all 563
all 564
+ 55 111
+ 566 558
= 567 213
imp 207 568
imp 550 569
all 570
all 571
all 572
all 573
+ 54 203
= 575 20
+ 566 211
= 577 213
imp 207 578
imp 576 579
all 580
all 581
all 582
all 583
all 584
spec 222 54 242
spec 585 1 586
spec 574 1 587
spec 565 1 588
spec 555 54 589
spec 549 1 590
spec 544 8 591
mp 399 592 432
spec 3 1 242
mp 539 593 594
mp 489 537 595
= 0 486
= 8 484
+ 304 316
= 20 599
+ 599 0
= 21 601
imp 88 602
imp 600 603
= 111 8
= 117 11
imp 183 606
imp 605 607
all 608
all 609
spec 190 8 242
spec 610 0 611
spec 188 484 612
spec 604 486 613
= 0 599
= 599 0
+ 1 8
spec 6 8 242
+ 1 307
+ 1 316
= 620 5
= 316 0
+ 8 1
add0 8
law 624
= 316 2
spec 56 8 242
refl 307
law 628
subst 626 296 8 627 629
subst 622 623 8 625 630
refl 619
law 632
subst 621 307 8 631 633
+ 0 316
= 599 635
spec 52 0 242
refl 484
law 638
subst 636 51 1 637 639
subst 616 619 617 634 640
subst 616 617 8 618 641
subst 615 484 8 642 639
mp 598 614 643
+ 296 490
= 0 645
= 645 0
add0 0
law 648
+ 0 485
+ 8 490
= 651 11
= 490 0
add0 1
law 654
= 490 2
spec 52 8 242
refl 485
law 658
subst 656 304 1 657 659
subst 653 538 1 655 660
refl 650
law 662
subst 652 485 1 661 663
+ 0 490
= 645 665
spec 56 0 242
refl 486
law 668
subst 666 55 0 667 669
subst 647 650 2 664 670
subst 647 2 0 649 671
subst 646 486 0 672 669
mp 597 644 673
subst 439 487 308 596 674
mp 435 483 675
subst 303 309 298 434 676
spec 193 11 242
subst 300 301 298 677 678
refl 12
law 680
subst 299 12 298 679 681
+ 55 305
+ 683 484
+ 55 314
+ 685 493
= 686 323
imp 319 687
imp 399 688
+ 55 328
+ 690 502
= 691 336
imp 332 692
imp 399 693
all 694
+ 55 343
+ 696 512
= 697 213
imp 347 698
imp 550 699
all 700
all 701
+ 55 357
+ 703 558
= 704 213
imp 359 705
imp 550 706
all 707
all 708
all 709
spec 574 305 587
spec 710 307 711
spec 702 54 712
spec 695 297 713
spec 689 0 714
mp 399 715 432
mp 311 716 433
= 147 683
+ 296 314
= 9 719
+ 719 0
= 294 721
imp 183 722
imp 720 723
= 130 8
= 96 0
+ 130 96
= 727 11
imp 726 728
imp 725 729
all 730
= 275 8
+ 275 20
= 733 11
imp 183 734
imp 732 735
all 736
all 737
spec 190 147 242
spec 738 8 739
spec 731 683 740
spec 724 484 741
= 9 0
+ 54 8
= 744 0
+ 306 486
+ 305 485
= 747 305
+ 314 490
= 749 314
+ 320 494
= 751 685
imp 750 752
imp 313 753
+ 328 499
= 755 8
+ 333 503
= 757 336
imp 756 758
imp 313 759
all 760
+ 343 509
= 762 8
+ 348 513
= 764 213
imp 763 765
imp 341 766
all 767
all 768
spec 368 485 391
spec 769 54 770
spec 761 305 771
spec 754 0 772
mp 313 773 396
+ 400 540
= 775 400
imp 399 776
imp 539 777
+ 51 8
= 775 779
imp 407 780
imp 539 781
all 782
= 538 20
= 775 213
imp 407 785
imp 784 786
all 787
all 788
+ 400 558
= 790 213
imp 418 791
imp 784 792
all 793
all 794
all 795
+ 369 558
= 797 213
imp 207 798
imp 784 799
all 800
all 801
all 802
all 803
spec 388 1 389
spec 804 54 805
spec 796 1 806
spec 789 1 807
spec 783 54 808
spec 778 8 809
mp 539 810 594
mp 399 811 432
mp 748 774 812
= 744 440
imp 88 814
imp 438 815
spec 456 0 457
spec 455 306 817
spec 816 486 818
mp 436 819 482
mp 597 820 673
subst 745 746 683 813 821
spec 193 0 242
subst 743 192 683 822 823
mp 718 742 824
mp 598 825 643
subst 295 684 298 717 826
subst 295 298 12 682 827
mp 292 293 828
intro 829
mp 268 290 830
mp 248 831 242
mp 142 264 832
intro 833
mp 249 263 834
gen 835
gen 836
mp 241 242 837
s 119
+ 839 0
= 840 184
imp 841 83
all 842
imp 843 83
imp 844 83
s 117
+ 846 0
= 847 8
imp 848 83
all 849
imp 850 83
imp 851 83
= 11 117
imp 853 83
all 854
imp 855 83
imp 852 856
spec 180 28 242
spec 857 21 858
+ 8 184
s 860
+ 861 0
= 862 860
imp 863 83
all 864
imp 865 83
+ 0 21
spec 143 867 242
+ 20 839
+ 869 0
= 870 860
imp 871 83
all 872
imp 873 83
= 862 869
imp 875 83
all 876
imp 877 83
+ 20 206
s 879
+ 880 0
+ 96 846
= 881 882
imp 883 83
all 884
imp 885 83
+ 882 0
= 887 8
imp 888 83
all 889
imp 890 83
= 881 8
imp 892 83
all 893
imp 894 83
imp 891 895
imp 886 896
+ 203 111
+ 96 898
s 899
+ 900 0
= 901 20
imp 902 83
all 903
imp 904 83
= 901 8
imp 906 83
all 907
imp 908 83
imp 92 909
imp 905 910
all 911
s 28
+ 8 913
s 867
spec 109 915 242
spec 912 914 916
spec 897 867 917
+ 915 1
= 919 914
spec 876 1 242
+ 861 1
= 922 0
+ 296 318
+ 55 924
= 0 869
= 869 0
+ 51 645
+ 304 318
+ 55 929
+ 928 930
+ 645 929
= 932 924
+ 315 499
+ 329 54
+ 195 935
+ 934 936
+ 315 935
= 937 938
+ 51 934
+ 55 936
+ 940 941
+ 55 938
= 942 943
imp 939 944
imp 313 945
+ 329 509
+ 344 54
+ 327 948
+ 947 949
= 950 8
+ 51 947
+ 55 949
+ 952 953
= 954 336
imp 951 955
imp 313 956
all 957
+ 356 1
+ 344 959
+ 520 54
+ 342 961
+ 960 962
= 963 8
+ 51 960
+ 55 962
+ 965 966
= 967 213
imp 964 968
imp 341 969
all 970
all 971
* 1 202
+ 973 1
+ 520 974
+ 975 96
= 976 8
+ 51 975
+ 978 361
= 979 213
imp 977 980
imp 341 981
all 982
all 983
all 984
spec 377 645 390
spec 985 929 986
spec 972 54 987
spec 958 924 988
spec 946 0 989
mp 313 990 396
+ 490 318
= 992 318
+ 499 935
= 994 935
+ 51 935
+ 503 996
+ 55 935
= 997 998
imp 995 999
imp 399 1000
+ 509 948
= 1002 8
+ 51 948
+ 513 1004
= 1005 336
imp 1003 1006
imp 399 1007
all 1008
+ 959 961
= 1010 8
+ 55 959
+ 51 961
+ 1012 1013
= 1014 213
imp 1011 1015
imp 550 1016
all 1017
all 1018
+ 974 96
= 1020 8
+ 55 974
+ 1022 558
= 1023 213
imp 1021 1024
imp 550 1025
all 1026
all 1027
all 1028
spec 574 490 587
spec 1029 318 1030
spec 1019 54 1031
spec 1009 318 1032
spec 1001 8 1033
mp 399 1034 432
+ 540 403
= 1036 403
imp 313 1037
imp 313 1038
= 312 8
= 1036 336
imp 1040 1041
imp 313 1042
all 1043
= 1036 213
imp 1040 1045
imp 341 1046
all 1047
all 1048
+ 540 361
= 1050 213
imp 557 1051
imp 341 1052
all 1053
all 1054
all 1055
spec 377 1 390
spec 1056 54 1057
spec 1049 54 1058
spec 1044 54 1059
spec 1039 20 1060
mp 313 1061 396
mp 313 1062 396
mp 993 1035 1063
mp 933 991 1064
= 913 930
= 8 928
+ 304 934
= 20 1068
= 839 0
+ 1068 0
= 869 1071
imp 1070 1072
imp 1069 1073
= 846 0
= 882 11
imp 1075 1076
imp 182 1077
all 1078
spec 610 913 611
spec 1079 928 1080
spec 1074 930 1081
= 0 1068
= 1068 0
+ 1 645
+ 1 934
= 1086 5
= 934 0
+ 20 499
= 1089 28
= 499 0
= 499 2
spec 52 20 242
refl 490
law 1094
subst 1092 195 1 1093 1095
subst 1091 538 1 655 1096
refl 651
law 1098
subst 1090 490 1 1097 1099
+ 0 499
= 934 1101
refl 645
law 1103
subst 1102 296 8 627 1104
subst 1088 651 623 1100 1105
subst 1088 623 8 625 1106
refl 1085
law 1108
subst 1087 645 8 1107 1109
+ 0 934
= 1068 1111
refl 928
law 1113
subst 1112 51 1 637 1114
subst 1084 1085 617 1110 1115
subst 1084 617 8 618 1116
subst 1083 928 8 1117 1114
mp 1067 1082 1118
+ 54 28
+ 54 119
= 1121 0
+ 51 437
+ 55 599
+ 1123 1124
+ 437 599
= 1126 929
+ 195 328
+ 195 330
+ 1128 1129
= 1130 936
+ 51 1128
+ 55 1129
+ 1132 1133
= 1134 941
imp 1131 1135
imp 313 1136
+ 327 343
+ 327 345
+ 1138 1139
= 1140 8
+ 51 1138
+ 55 1139
+ 1142 1143
= 1144 336
imp 1141 1145
imp 313 1146
all 1147
+ 342 357
+ 342 521
+ 1149 1150
= 1151 8
+ 51 1149
+ 55 1150
+ 1153 1154
= 1155 213
imp 1152 1156
imp 341 1157
all 1158
all 1159
+ 973 54
+ 356 1161
+ 1162 96
= 1163 8
+ 51 1162
+ 1165 361
= 1166 213
imp 1164 1167
imp 341 1168
all 1169
all 1170
all 1171
spec 377 437 390
spec 1172 599 1173
spec 1160 54 1174
spec 1148 929 1175
spec 1137 0 1176
mp 313 1177 396
= 331 935
+ 333 502
= 1180 996
imp 1179 1181
imp 539 1182
+ 348 512
= 1184 779
imp 347 1185
imp 539 1186
all 1187
+ 357 521
= 1189 8
+ 360 524
= 1191 213
imp 1190 1192
imp 784 1193
all 1194
all 1195
+ 1161 96
= 1197 8
+ 51 1161
+ 1199 558
= 1200 213
imp 1198 1201
imp 784 1202
all 1203
all 1204
all 1205
spec 804 314 805
spec 1206 316 1207
spec 1196 1 1208
spec 1188 318 1209
spec 1183 8 1210
mp 539 1211 594
spec 406 20 429
mp 313 1213 396
mp 399 1214 432
mp 319 1212 1215
mp 1127 1178 1216
= 28 1124
= 54 1123
+ 304 1128
= 54 1220
= 119 0
+ 1220 0
= 1121 1223
imp 1222 1224
imp 1221 1225
= 117 0
+ 54 117
= 1228 11
imp 1227 1229
imp 444 1230
all 1231
spec 456 28 457
spec 1232 1123 1233
spec 1226 1124 1234
spec 465 437 467
= 54 314
spec 471 314 477
= 54 472
imp 462 1239
+ 342 0
= 8 1241
imp 88 1242
all 1243
spec 200 20 242
spec 1244 54 1245
spec 1240 54 1246
mp 469 1247 480
mp 1237 1238 1248
mp 438 1236 1249
mp 1219 1235 1250
+ 51 599
+ 304 490
+ 55 1253
+ 1252 1254
+ 599 1253
= 1256 599
+ 195 499
+ 1129 1258
= 1259 1129
+ 51 1129
+ 55 1258
+ 1261 1262
= 1263 1133
imp 1260 1264
imp 313 1265
+ 327 509
+ 1139 1267
= 1268 8
+ 51 1139
+ 55 1267
+ 1270 1271
= 1272 336
imp 1269 1273
imp 313 1274
all 1275
+ 342 959
+ 1150 1277
= 1278 8
+ 51 1150
+ 55 1277
+ 1280 1281
= 1282 213
imp 1279 1283
imp 341 1284
all 1285
all 1286
* 54 202
+ 1288 1
+ 356 1289
+ 1290 96
= 1291 8
+ 51 1290
+ 1293 361
= 1294 213
imp 1292 1295
imp 341 1296
all 1297
all 1298
all 1299
spec 377 599 390
spec 1300 1253 1301
spec 1287 54 1302
spec 1276 599 1303
spec 1266 0 1304
mp 313 1305 396
= 500 330
+ 51 499
+ 502 1308
= 1309 502
imp 1307 1310
imp 539 1311
+ 51 509
+ 512 1313
= 1314 779
imp 511 1315
imp 539 1316
all 1317
+ 521 959
= 1319 8
+ 51 959
+ 524 1321
= 1322 213
imp 1320 1323
imp 784 1324
all 1325
all 1326
+ 1289 96
= 1328 8
+ 51 1289
+ 1330 558
= 1331 213
imp 1329 1332
imp 784 1333
all 1334
all 1335
all 1336
spec 804 316 805
spec 1337 490 1338
spec 1327 1 1339
spec 1318 316 1340
spec 1312 8 1341
mp 539 1342 594
spec 544 20 591
mp 399 1344 432
mp 539 1345 594
mp 492 1343 1346
mp 1257 1306 1347
= 0 1254
= 20 1252
+ 304 1129
= 96 1351
+ 1351 0
= 119 1353
imp 88 1354
imp 1352 1355
= 203 8
+ 203 20
= 1358 11
imp 183 1359
imp 1357 1360
all 1361
all 1362
spec 190 20 242
spec 1363 0 1364
spec 609 1252 1365
spec 1356 1254 1366
= 0 1351
= 1351 0
+ 1 20
spec 6 20 242
+ 1 599
+ 1 1129
= 1373 5
= 1129 0
+ 1 330
= 1376 5
= 330 0
+ 20 1
add0 20
law 1380
= 330 2
spec 56 20 242
refl 316
law 1384
subst 1382 315 20 1383 1385
subst 1378 1379 20 1381 1386
refl 620
law 1388
subst 1377 316 20 1387 1389
+ 0 330
= 1129 1391
refl 599
law 1393
subst 1392 304 1 657 1394
subst 1375 620 1370 1390 1395
subst 1375 1370 20 1371 1396
refl 1372
law 1398
subst 1374 599 20 1397 1399
+ 0 1129
= 1351 1401
refl 1252
law 1403
subst 1402 51 1 637 1404
subst 1369 1372 1370 1400 1405
subst 1369 1370 20 1371 1406
subst 1368 1252 20 1407 1404
mp 1350 1367 1408
+ 296 1258
= 0 1410
= 1410 0
+ 0 1253
+ 8 1258
= 1414 11
= 1258 0
+ 1 490
+ 1 499
= 1418 5
refl 1417
law 1420
subst 1419 490 1 1097 1421
= 1258 1101
refl 1253
law 1424
subst 1423 304 1 657 1425
subst 1416 1417 538 1422 1426
subst 1416 538 1 655 1427
refl 1413
law 1429
subst 1415 1253 1 1428 1430
+ 0 1258
= 1410 1432
refl 1254
law 1434
subst 1433 55 0 667 1435
subst 1412 1413 2 1431 1436
subst 1412 2 0 649 1437
subst 1411 1254 0 1438 1435
mp 1349 1409 1439
subst 1222 1255 1124 1348 1440
mp 1218 1251 1441
subst 1122 1125 930 1217 1442
spec 193 28 242
subst 1070 1120 930 1443 1444
mp 1066 1119 1445
subst 927 931 925 1065 1446
refl 914
law 1448
subst 926 914 925 1447 1449
+ 51 1253
+ 925 1451
+ 924 1253
= 1453 924
+ 938 1258
= 1455 938
+ 51 1258
+ 943 1457
= 1458 943
imp 1456 1459
imp 399 1460
+ 329 948
+ 1462 1267
= 1463 8
+ 55 1462
+ 51 1267
+ 1465 1466
= 1467 336
imp 1464 1468
imp 399 1469
all 1470
+ 344 961
+ 1472 1277
= 1473 8
+ 55 1472
+ 51 1277
+ 1475 1476
= 1477 213
imp 1474 1478
imp 550 1479
all 1480
all 1481
+ 1288 54
+ 520 1483
+ 1484 96
= 1485 8
+ 55 1484
+ 1487 558
= 1488 213
imp 1486 1489
imp 550 1490
all 1491
all 1492
all 1493
spec 574 924 587
spec 1494 1253 1495
spec 1482 54 1496
spec 1471 924 1497
spec 1461 0 1498
mp 399 1499 432
+ 318 490
= 1501 318
+ 935 499
= 1503 935
+ 998 1308
= 1505 998
imp 1504 1506
imp 399 1507
+ 948 509
= 1509 8
+ 55 948
+ 1511 1313
= 1512 336
imp 1510 1513
imp 399 1514
all 1515
+ 961 959
= 1517 8
+ 55 961
+ 1519 1321
= 1520 213
imp 1518 1521
imp 550 1522
all 1523
all 1524
+ 1483 96
= 1526 8
+ 55 1483
+ 1528 558
= 1529 213
imp 1527 1530
imp 550 1531
all 1532
all 1533
all 1534
spec 574 318 587
spec 1535 490 1536
spec 1525 54 1537
spec 1516 318 1538
spec 1508 8 1539
mp 399 1540 432
+ 403 540
= 1542 403
imp 399 1543
imp 399 1544
= 1542 336
imp 407 1546
imp 399 1547
all 1548
= 1542 213
imp 407 1550
imp 550 1551
all 1552
all 1553
+ 403 558
= 1555 213
imp 418 1556
imp 550 1557
all 1558
all 1559
all 1560
spec 574 54 587
spec 1561 1 1562
spec 1554 54 1563
spec 1549 54 1564
spec 1545 20 1565
mp 399 1566 432
mp 399 1567 432
mp 1502 1541 1568
mp 1454 1500 1569
= 1 1451
= 915 925
+ 296 938
= 861 1573
= 1 0
+ 1573 0
= 922 1576
imp 1575 1577
imp 1574 1578
= 880 8
+ 880 1
= 1581 11
imp 1575 1582
imp 1580 1583
all 1584
= 900 8
+ 900 20
= 1587 11
imp 183 1588
imp 1586 1589
all 1590
all 1591
spec 190 915 242
spec 1592 1 1593
spec 1585 925 1594
spec 1579 1451 1595
= 861 0
+ 54 867
+ 54 860
= 1599 0
+ 296 316
+ 55 1601
+ 1123 1602
+ 437 1601
= 1604 924
+ 315 330
+ 1128 1606
= 1607 938
+ 55 1606
+ 1132 1609
= 1610 943
imp 1608 1611
imp 313 1612
+ 329 345
+ 1138 1614
= 1615 8
+ 55 1614
+ 1142 1617
= 1618 336
imp 1616 1619
imp 313 1620
all 1621
+ 344 521
+ 1149 1623
= 1624 8
+ 55 1623
+ 1153 1626
= 1627 213
imp 1625 1628
imp 341 1629
all 1630
all 1631
spec 1172 1601 1173
spec 1632 54 1633
spec 1622 924 1634
spec 1613 0 1635
mp 313 1636 396
= 335 998
imp 1179 1638
imp 313 1639
= 350 336
imp 347 1641
imp 313 1642
all 1643
+ 55 521
+ 360 1645
= 1646 213
imp 1190 1647
imp 341 1648
all 1649
all 1650
+ 1199 361
= 1652 213
imp 1198 1653
imp 341 1654
all 1655
all 1656
all 1657
spec 377 314 390
spec 1658 316 1659
spec 1651 54 1660
spec 1644 318 1661
spec 1640 8 1662
mp 313 1663 396
mp 319 1664 1215
mp 1605 1637 1665
= 867 1602
= 860 0
= 1599 1223
imp 1668 1669
imp 1221 1670
= 879 0
+ 54 879
= 1673 11
imp 1672 1674
imp 444 1675
all 1676
spec 456 867 457
spec 1677 1123 1678
spec 1671 1602 1679
mp 1219 1680 1250
+ 51 1601
+ 1254 1682
+ 1253 1601
= 1684 1601
+ 1258 1606
= 1686 1606
+ 51 1606
+ 1262 1688
= 1689 1609
imp 1687 1690
imp 399 1691
+ 1267 1614
= 1693 8
+ 51 1614
+ 1271 1695
= 1696 336
imp 1694 1697
imp 399 1698
all 1699
+ 1277 1623
= 1701 8
+ 51 1623
+ 1281 1703
= 1704 213
imp 1702 1705
imp 550 1706
all 1707
all 1708
+ 356 974
+ 1710 96
= 1711 8
+ 55 1710
+ 1713 558
= 1714 213
imp 1712 1715
imp 550 1716
all 1717
all 1718
all 1719
spec 574 1253 587
spec 1720 1601 1721
spec 1709 54 1722
spec 1700 1601 1723
spec 1692 0 1724
mp 399 1725 432
+ 490 316
= 1727 316
+ 499 330
= 1729 330
+ 1308 334
= 1731 334
imp 1730 1732
imp 313 1733
+ 509 345
= 1735 8
+ 1313 349
= 1737 336
imp 1736 1738
imp 313 1739
all 1740
+ 959 521
= 1742 8
+ 1321 1645
= 1744 213
imp 1743 1745
imp 341 1746
all 1747
all 1748
+ 51 974
+ 1750 361
= 1751 213
imp 1021 1752
imp 341 1753
all 1754
all 1755
all 1756
spec 377 490 390
spec 1757 316 1758
spec 1749 54 1759
spec 1741 316 1760
spec 1734 8 1761
mp 313 1762 396
+ 540 401
= 1764 401
imp 539 1765
imp 313 1766
= 1764 336
imp 545 1768
imp 313 1769
all 1770
= 1764 213
imp 545 1772
imp 341 1773
all 1774
all 1775
spec 1056 1 1057
spec 1776 54 1777
spec 1771 1 1778
spec 1767 20 1779
mp 313 1780 396
mp 539 1781 594
mp 1728 1763 1782
mp 1685 1726 1783
= 21 1682
= 8 1410
+ 1410 0
= 860 1787
imp 445 1788
imp 1786 1789
= 206 0
= 879 11
imp 1791 1792
imp 40 1793
all 1794
spec 190 0 242
spec 189 21 1796
spec 1795 1254 1797
spec 1790 1682 1798
mp 1349 1799 1439
+ 1252 928
+ 599 645
= 1802 1601
+ 1129 934
= 1804 1606
+ 1261 940
= 1806 1688
imp 1805 1807
imp 539 1808
+ 1139 947
= 1810 8
+ 1270 952
= 1812 779
imp 1811 1813
imp 539 1814
all 1815
+ 1150 960
= 1817 8
+ 1280 965
= 1819 213
imp 1818 1820
imp 784 1821
all 1822
all 1823
+ 1293 558
= 1825 213
imp 1292 1826
imp 784 1827
all 1828
all 1829
all 1830
spec 804 599 805
spec 1831 645 1832
spec 1824 1 1833
spec 1816 1601 1834
spec 1809 0 1835
mp 539 1836 594
= 504 334
imp 1307 1838
imp 313 1839
= 514 336
imp 511 1841
imp 313 1842
all 1843
+ 524 1012
= 1845 213
imp 1320 1846
imp 341 1847
all 1848
all 1849
+ 1330 361
= 1851 213
imp 1329 1852
imp 341 1853
all 1854
all 1855
all 1856
spec 377 316 390
spec 1857 490 1858
spec 1850 54 1859
spec 1844 316 1860
spec 1840 8 1861
mp 313 1862 396
mp 492 1863 1346
mp 1803 1837 1864
= 184 1353
imp 183 1866
imp 1352 1867
= 206 11
imp 726 1869
imp 605 1870
all 1871
spec 1363 8 1364
spec 1872 1252 1873
spec 1868 928 1874
mp 1350 1875 1408
mp 1067 1876 1118
subst 445 1801 1682 1865 1877
mp 1785 1800 1878
subst 1668 1683 1602 1784 1879
mp 1667 1681 1880
subst 1600 1603 925 1666 1881
spec 193 867 242
subst 1597 1598 925 1882 1883
mp 1572 1596 1884
= 1 1253
= 1 463
imp 1575 1887
spec 199 1 466
spec 1888 1253 1889
= 1 490
= 1 196
imp 1575 1892
spec 475 1 476
spec 1893 490 1894
= 1 1
= 1 472
imp 1575 1897
spec 1244 1 1245
spec 1898 1 1899
refl 1
law 1901
mp 1896 1900 1902
mp 1891 1895 1903
mp 1886 1890 1904
mp 1571 1885 1905
subst 923 1452 925 1570 1906
subst 923 925 914 1450 1907
mp 920 921 1908
intro 1909
mp 878 918 1910
= 887 21
imp 1912 83
all 1913
imp 1914 83
imp 851 1915
imp 101 1916
+ 203 0
= 1918 96
imp 1919 83
all 1920
imp 1921 83
+ 1358 0
= 1923 119
imp 1924 83
all 1925
imp 1926 83
imp 92 1927
imp 1922 1928
all 1929
all 1930
spec 128 8 242
spec 1931 0 1932
spec 126 913 1933
spec 1917 21 1934
mp 92 1935 242
mp 844 1936 242
mp 874 1911 1937
mp 866 868 1938
intro 1939
mp 845 859 1940
intro 1941
gen 1942
gen 1943
gen 1944
mp 232 242 1945
= 10 96
imp 1947 83
all 1948
imp 1949 83
imp 1950 83
spec 180 0 242
spec 179 20 1952
+ 21 96
s 1954
+ 1955 0
= 1956 1954
imp 1957 83
all 1958
imp 1959 83
+ 11 20
spec 143 1961 242
+ 184 9
+ 1963 0
= 1964 1954
imp 1965 83
all 1966
imp 1967 83
= 1956 1963
imp 1969 83
all 1970
imp 1971 83
+ 184 111
s 1973
+ 1974 0
+ 206 130
= 1975 1976
imp 1977 83
all 1978
imp 1979 83
+ 1976 0
= 1981 8
imp 1982 83
all 1983
imp 1984 83
= 1975 8
imp 1986 83
all 1987
imp 1988 83
imp 1985 1989
imp 1980 1990
+ 206 203
s 1992
+ 1993 0
= 1994 20
imp 1995 83
all 1996
imp 1997 83
= 1994 8
imp 1999 83
all 2000
imp 2001 83
imp 92 2002
imp 1998 2003
all 2004
+ 21 147
s 1961
spec 109 2007 242
spec 2005 2006 2008
spec 1991 1961 2009
+ 2007 1
= 2011 2006
spec 1970 1 242
+ 1955 1
= 2014 0
= 0 1963
= 1963 0
+ 55 437
+ 1682 2018
+ 1601 437
= 2020 924
+ 1606 1128
= 2022 938
+ 55 1128
+ 1688 2024
= 2025 943
imp 2023 2026
imp 313 2027
+ 1614 1138
= 2029 8
+ 55 1138
+ 1695 2031
= 2032 336
imp 2030 2033
imp 313 2034
all 2035
+ 1623 1149
= 2037 8
+ 55 1149
+ 1703 2039
= 2040 213
imp 2038 2041
imp 341 2042
all 2043
all 2044
+ 520 1289
+ 2046 96
= 2047 8
+ 51 2046
+ 2049 361
= 2050 213
imp 2048 2051
imp 341 2052
all 2053
all 2054
all 2055
spec 377 1601 390
spec 2056 437 2057
spec 2045 54 2058
spec 2036 924 2059
spec 2028 0 2060
mp 313 2061 396
+ 316 314
= 2063 318
+ 330 328
= 2065 935
+ 334 333
= 2067 998
imp 2066 2068
imp 399 2069
+ 345 343
= 2071 8
+ 349 348
= 2073 336
imp 2072 2074
imp 399 2075
all 2076
+ 521 357
= 2078 8
+ 1645 360
= 2080 213
imp 2079 2081
imp 550 2082
all 2083
all 2084
+ 55 1289
+ 2086 558
= 2087 213
imp 1329 2088
imp 550 2089
all 2090
all 2091
all 2092
spec 574 316 587
spec 2093 314 2094
spec 2085 54 2095
spec 2077 318 2096
spec 2070 8 2097
mp 399 2098 432
+ 401 400
= 2100 403
imp 313 2101
imp 399 2102
= 2100 336
imp 1040 2104
imp 399 2105
all 2106
= 2100 213
imp 1040 2108
imp 550 2109
all 2110
all 2111
spec 565 54 588
spec 2112 54 2113
spec 2107 54 2114
spec 2103 20 2115
mp 399 2116 432
mp 313 2117 396
mp 2064 2099 2118
mp 2021 2062 2119
= 147 2018
+ 304 1606
= 184 2122
+ 2122 0
= 1963 2124
imp 743 2125
imp 2123 2126
= 130 0
= 1976 11
imp 2128 2129
imp 207 2130
all 2131
= 898 8
+ 898 20
= 2134 11
imp 183 2135
imp 2133 2136
all 2137
all 2138
spec 190 21 242
spec 2139 147 2140
spec 2132 1682 2141
spec 2127 2018 2142
mp 1785 2143 1878
+ 1123 1254
+ 437 1253
= 2146 437
+ 1128 1258
= 2148 1128
+ 1132 1262
= 2150 2024
imp 2149 2151
imp 313 2152
+ 1138 1267
= 2154 8
+ 1142 1271
= 2156 336
imp 2155 2157
imp 313 2158
all 2159
+ 1149 1277
= 2161 8
+ 1153 1281
= 2163 213
imp 2162 2164
imp 341 2165
all 2166
all 2167
spec 1172 1253 1173
spec 2168 54 2169
spec 2160 437 2170
spec 2153 0 2171
mp 313 2172 396
= 755 328
+ 333 1308
= 2175 333
imp 2174 2176
imp 539 2177
+ 348 1313
= 2179 779
imp 763 2180
imp 539 2181
all 2182
+ 357 959
= 2184 8
+ 360 1321
= 2186 213
imp 2185 2187
imp 784 2188
all 2189
all 2190
spec 1206 490 1207
spec 2191 1 2192
spec 2183 314 2193
spec 2178 8 2194
mp 539 2195 594
spec 778 20 809
mp 539 2197 594
mp 399 2198 432
mp 750 2196 2199
mp 2147 2173 2200
= 744 1223
imp 88 2202
imp 1221 2203
spec 455 1123 817
spec 2204 1254 2205
mp 1219 2206 1250
mp 1349 2207 1439
subst 745 2145 2018 2201 2208
subst 743 192 2018 2209 823
mp 2121 2144 2210
subst 2017 2019 925 2120 2211
refl 2006
law 2213
subst 2016 2006 925 2212 2214
= 2007 925
= 1955 1573
= 2014 1576
imp 1575 2218
imp 2217 2219
= 1974 8
+ 1974 1
= 2222 11
imp 1575 2223
imp 2221 2224
all 2225
= 1993 8
+ 1993 20
= 2228 11
imp 183 2229
imp 2227 2230
all 2231
all 2232
spec 190 2007 242
spec 2233 1 2234
spec 2226 925 2235
spec 2220 1451 2236
= 1955 0
+ 54 1961
+ 54 1954
= 2240 0
= 1961 1602
= 1954 0
= 2240 1223
imp 2243 2244
imp 1221 2245
= 1973 0
+ 54 1973
= 2248 11
imp 2247 2249
imp 444 2250
all 2251
spec 456 1961 457
spec 2252 1123 2253
spec 2246 1602 2254
mp 1219 2255 1250
+ 55 645
+ 2257 1252
+ 645 599
= 2259 1601
+ 934 1129
= 2261 1606
+ 55 934
+ 2263 1261
= 2264 1609
imp 2262 2265
imp 399 2266
+ 947 1139
= 2268 8
+ 55 947
+ 2270 1270
= 2271 336
imp 2269 2272
imp 399 2273
all 2274
+ 960 1150
= 2276 8
+ 55 960
+ 2278 1280
= 2279 213
imp 2277 2280
imp 550 2281
all 2282
all 2283
+ 55 975
+ 2285 558
= 2286 213
imp 977 2287
imp 550 2288
all 2289
all 2290
all 2291
spec 574 645 587
spec 2292 599 2293
spec 2284 54 2294
spec 2275 1601 2295
spec 2267 0 2296
mp 399 2297 432
+ 503 502
= 2299 334
imp 1730 2300
imp 399 2301
+ 513 512
= 2303 336
imp 1736 2304
imp 399 2305
all 2306
+ 1012 524
= 2308 213
imp 1743 2309
imp 550 2310
all 2311
all 2312
spec 1029 316 1030
spec 2313 54 2314
spec 2307 316 2315
spec 2302 8 2316
mp 399 2317 432
mp 1728 2318 1782
mp 2260 2298 2319
= 11 2257
+ 296 934
= 21 2322
+ 2322 0
= 1954 2324
imp 726 2325
imp 2323 2326
= 184 8
= 111 0
= 1973 11
imp 2329 2330
imp 2328 2331
all 2332
+ 206 20
= 2334 11
imp 183 2335
imp 207 2336
all 2337
all 2338
spec 190 11 242
spec 2339 20 2340
spec 2333 2257 2341
spec 2327 1252 2342
+ 928 1254
+ 645 1253
= 2345 645
+ 934 1258
= 2347 934
+ 940 1262
= 2349 2263
imp 2348 2350
imp 313 2351
+ 947 1267
= 2353 8
+ 952 1271
= 2355 336
imp 2354 2356
imp 313 2357
all 2358
+ 960 1277
= 2360 8
+ 965 1281
= 2362 213
imp 2361 2363
imp 341 2364
all 2365
all 2366
spec 985 1253 986
spec 2367 54 2368
spec 2359 645 2369
spec 2352 0 2370
mp 313 2371 396
+ 490 490
= 2373 490
+ 499 499
= 2375 499
+ 503 1308
= 2377 503
imp 2376 2378
imp 399 2379
+ 509 509
= 2381 8
+ 513 1313
= 2383 336
imp 2382 2384
imp 399 2385
all 2386
+ 959 959
= 2388 8
+ 1012 1321
= 2390 213
imp 2389 2391
imp 550 2392
all 2393
all 2394
spec 1029 490 1030
spec 2395 54 2396
spec 2387 490 2397
spec 2380 8 2398
mp 399 2399 432
+ 540 540
= 2401 540
imp 539 2402
imp 539 2403
= 2401 779
imp 545 2405
imp 539 2406
all 2407
= 2401 213
imp 545 2409
imp 784 2410
all 2411
all 2412
+ 540 558
= 2414 213
imp 557 2415
imp 784 2416
all 2417
all 2418
all 2419
spec 804 1 805
spec 2420 1 2421
spec 2413 1 2422
spec 2408 1 2423
spec 2404 20 2424
mp 539 2425 594
mp 539 2426 594
mp 2374 2400 2427
mp 2346 2372 2428
= 21 1071
imp 88 2430
imp 1069 2431
spec 188 928 612
spec 2432 1254 2433
mp 1067 2434 1118
mp 1349 2435 1439
subst 439 2344 2257 2429 2436
mp 2321 2343 2437
mp 1350 2438 1408
subst 2243 2258 1602 2320 2439
mp 2242 2256 2440
subst 2241 1603 925 1666 2441
spec 193 1961 242
subst 2238 2239 925 2442 2443
mp 2216 2237 2444
mp 1571 2445 1905
subst 2015 1452 925 1570 2446
subst 2015 925 2006 2215 2447
mp 2012 2013 2448
intro 2449
mp 1972 2010 2450
= 224 21
imp 2452 83
all 2453
imp 2454 83
+ 206 0
= 2456 184
imp 2457 83
all 2458
imp 2459 83
+ 184 8
= 1981 2461
imp 2462 83
all 2463
imp 2464 83
imp 166 2465
imp 2460 2466
+ 898 0
= 2468 206
imp 2469 83
all 2470
imp 2471 83
+ 2134 0
+ 206 8
= 2473 2474
imp 2475 83
all 2476
imp 2477 83
imp 92 2478
imp 2472 2479
all 2480
+ 204 0
= 2482 96
imp 2483 83
all 2484
imp 2485 83
+ 204 20
+ 2487 0
= 2488 119
imp 2489 83
all 2490
imp 2491 83
imp 92 2492
imp 2486 2493
all 2494
all 2495
spec 128 21 242
spec 2496 11 2497
spec 2481 147 2498
spec 2467 20 2499
= 2456 119
imp 2501 83
all 2502
imp 2503 83
imp 105 2504
imp 116 2505
= 1918 111
imp 2507 83
all 2508
imp 2509 83
+ 111 8
= 1923 2511
imp 2512 83
all 2513
imp 2514 83
imp 92 2515
imp 2510 2516
all 2517
+ 202 0
= 2519 96
imp 2520 83
all 2521
imp 2522 83
+ 202 20
+ 2524 0
= 2525 119
imp 2526 83
all 2527
imp 2528 83
imp 92 2529
imp 2523 2530
all 2531
all 2532
spec 128 20 242
spec 2533 8 2534
spec 2518 8 2535
spec 2506 0 2536
mp 101 2537 242
mp 92 2538 242
mp 2455 2500 2539
mp 1950 2540 242
mp 1968 2451 2541
mp 1960 1962 2542
intro 2543
mp 1951 1953 2544
intro 2545
intro 2546
gen 2547
gen 2548
gen 2549
mp 110 1946 2550
intro 2551
mp 235 838 2552
intro 2553
intro 2554
v n7
* 2556 8
+ 2557 203
* 202 8
+ 2559 111
+ 2558 2560
= 2561 0
* 204 0
+ 2563 206
+ 2556 202
* 2565 8
+ 2566 898
= 2567 0
+ 70 206
* 96 8
+ 2570 898
+ 2570 0
= 2571 2572
refl 2569
law 2574
subst 2573 206 8 242 2575
+ 64 898
= 2567 2577
refl 2564
law 2579
subst 2578 204 20 242 2580
subst 2568 2569 213 2576 2581
* 0 203
* 0 202
+ 96 111
+ 2584 2585
+ 2583 2586
= 0 2567
+ 2583 2584
+ 2589 2585
* 8 202
* 8 2556
+ 2591 2592
+ 2593 0
+ 2592 0
+ 2591 2595
= 2594 2596
* 20 2556
+ 2598 8
+ 2599 0
+ 2598 11
= 2600 2601
all 2602
spec 26 2583 242
spec 2603 2584 2604
spec 2597 2585 2605
+ 2589 206
+ 2593 898
= 2608 2594
+ 0 203
= 1918 2610
spec 18 111 242
spec 2611 96 2612
refl 2607
law 2614
subst 2609 206 2585 2613 2615
+ 0 898
= 2567 2617
= 2566 0
+ 203 202
* 2620 0
+ 202 2556
* 2622 8
= 2623 0
+ 210 208
+ 2559 2557
= 2626 0
+ 2583 208
+ 2591 2557
+ 2591 0
= 2629 2630
* 2556 0
* 0 2556
= 2632 2633
spec 66 202 242
spec 2634 0 2635
refl 2628
law 2637
subst 2631 208 2584 2636 2638
+ 0 2557
= 2626 2640
= 208 2584
spec 66 203 242
spec 2642 0 2643
refl 2625
law 2645
subst 2641 210 2583 2644 2646
subst 2627 2628 2589 2639 2647
* 2622 0
+ 208 2632
= 2649 2650
+ 2556 8
* 2652 0
+ 2632 59
= 2653 2654
all 2655
spec 80 203 242
spec 2656 202 2657
spec 2651 0 2658
subst 2624 2625 2589 2648 2659
= 2566 64
+ 2556 0
+ 0 2556
= 2662 2663
spec 18 202 242
spec 2664 203 2665
refl 2563
law 2667
subst 2661 204 2620 2666 2668
subst 2619 2621 2589 2660 2669
subst 2618 2563 2589 2670 2580
subst 2568 2607 2590 2616 2671
subst 2568 2590 2587 2606 2672
subst 2588 2564 2587 2673 2580
+ 2584 111
+ 2583 96
+ 2675 2676
+ 2592 203
+ 2591 111
+ 2678 2679
= 2680 0
+ 2583 2585
+ 2584 2682
+ 2592 2630
= 2684 2596
v n8
* 20 2686
+ 2687 11
+ 2687 0
+ 8 2689
= 2688 2690
all 2691
spec 37 2584 242
spec 2692 2583 2693
spec 2685 2585 2694
+ 111 2676
+ 2584 2696
+ 203 2679
+ 2592 2698
= 2699 2595
= 2698 0
+ 2583 206
+ 2591 898
= 2703 2630
refl 2702
law 2705
subst 2704 206 2585 2613 2706
+ 203 2630
+ 2591 1918
= 2708 2709
+ 202 11
+ 8 2519
= 2711 2712
all 2713
spec 37 111 242
spec 2714 2583 2715
spec 2710 96 2716
subst 2701 2702 2682 2707 2717
refl 2697
law 2719
subst 2700 2696 2682 2718 2720
+ 2678 0
+ 2592 1918
= 2722 2723
+ 2687 8
+ 2725 0
= 2726 2688
all 2727
spec 26 2584 242
spec 2728 111 2729
spec 2724 2676 2730
subst 2681 2697 2683 2721 2731
subst 2681 2683 2587 2695 2732
+ 2675 211
+ 2678 2560
= 2735 2722
+ 0 111
= 2560 2737
refl 211
law 2739
subst 2738 210 2583 2644 2740
refl 2734
law 2742
subst 2736 211 2676 2741 2743
+ 0 2560
= 2561 2745
= 2558 2610
refl 209
law 2748
subst 2747 208 2584 2636 2749
refl 212
law 2751
subst 2746 209 2675 2750 2752
subst 2562 2734 2677 2744 2753
subst 2562 2677 2587 2733 2754
subst 2562 2587 2564 2674 2755
subst 2562 2564 213 2582 2756
intro 2757
intro 2758
gen 2759
gen 2760
gen 2761
gen 2762
gen 2763
gen 2764
gen 2765
mp 223 2555 2766
intro 2767
+ 327 8
= 0 2769
= 2769 0
spec 6 0 242
= 2769 16
refl 196
law 2774
subst 2773 195 1 1093 2775
subst 2771 5 0 2772 2776
subst 2770 196 0 2777 2775
subst 183 0 196 2778 242
intro 2779
gen 2780
gen 2781
gen 2782
mp 201 2768 2783
intro 2784
+ 0 54
spec 18 0 242
spec 17 54 2787
+ 8 54
= 0 2789
= 2789 0
s 2
s 623
= 2793 147
refl 2792
law 2795
subst 2794 2 0 649 2796
addS 0 1
law 2798
subst 2791 2792 147 2797 2799
refl 2786
law 2801
subst 2790 2786 147 2800 2802
subst 743 2786 192 2788 2803
gen 2804
mp 194 2785 2805
intro 2806
+ 8 20
+ 20 96
= 2809 28
refl 2808
law 2811
subst 2810 20 0 242 2812
+ 0 96
= 206 2814
refl 184
law 2816
subst 2815 96 8 242 2817
subst 1791 2808 11 2813 2818
intro 2819
intro 2820
gen 2821
gen 2822
gen 2823
gen 2824
mp 191 2807 2825
intro 2826
imp 158 83
spec 176 0 242
spec 175 8 2829
mp 2828 2830 242
mp 166 242 2831
intro 2832
dne 2833
intro 2834
gen 2835
gen 2836
mp 181 2827 2837
intro 2838
= 0 8
imp 2840 83
spec 169 0 242
spec 168 8 2842
imp 105 83
= 11 96
imp 2845 83
all 2846
imp 2847 83
imp 2844 2848
spec 160 8 242
spec 2849 0 2850
mp 154 2851 242
mp 158 2843 2852
imp 183 105
spec 94 8 242
spec 2854 0 2855
refl 0
law 2857
subst 2840 0 8 242 2858
mp 88 2856 2859
mp 92 242 2860
intro 2861
mp 2841 2853 2862
intro 2863
gen 2864
gen 2865
mp 177 2839 2866
intro 2867
spec 152 0 242
mp 146 2869 242
s 111
+ 2871 0
= 2872 96
imp 2873 83
all 2874
imp 2875 83
spec 2874 0 242
+ 2871 8
= 2878 0
= 0 96
= 0 117
refl 119
law 2882
subst 2881 119 20 242 2883
refl 20
law 2885
subst 2880 20 119 2884 2886
= 2878 112
= 0 20
refl 8
law 2890
subst 2889 8 147 242 2891
+ 54 2814
+ 96 147
+ 111 9
= 0 2895
= 2895 0
+ 96 192
+ 111 744
= 2899 0
+ 54 97
+ 54 2511
= 2902 192
= 112 2737
spec 18 96 242
spec 2904 0 2905
refl 2901
law 2907
subst 2903 97 2814 2906 2908
+ 111 192
+ 54 112
= 2910 2911
+ 203 11
+ 8 1918
= 2913 2914
all 2915
spec 37 96 242
spec 2916 54 2917
spec 2912 0 2918
subst 2900 2901 2893 2909 2919
= 2895 112
refl 2894
law 2922
subst 2921 147 192 2804 2923
subst 2897 2898 2893 2920 2924
subst 2896 2894 2893 2925 2923
+ 417 0
+ 54 111
+ 2928 8
= 2929 0
+ 2928 0
= 2931 2911
+ 744 0
= 2933 301
all 2934
spec 26 54 242
spec 2935 96 2936
spec 2932 0 2937
subst 2930 2901 2893 2909 2938
= 2878 16
= 2871 0
+ 96 54
spec 2904 54 2905
+ 111 54
= 0 2944
= 2944 0
+ 96 1
s 2947
+ 111 1
s 2949
= 2950 147
add0 96
law 2952
refl 2948
law 2954
subst 2951 2947 96 2953 2955
addS 96 1
law 2957
subst 2946 2948 275 2956 2958
refl 2942
law 2960
subst 2945 2942 275 2959 2961
subst 2941 2942 417 2943 2962
refl 276
law 2964
subst 2940 275 417 2963 2965
subst 2879 2927 2893 2939 2966
subst 2879 2893 2894 2926 2967
subst 2888 147 8 2892 2968
subst 2879 119 20 2887 2969
mp 277 2877 2970
intro 2971
mp 2876 242 2972
intro 2973
gen 2974
mp 150 2870 2975
intro 2976
dne 2977
mp 280 242 2978
intro 2979
= 96 97
subst 2840 0 1 242 2858
= 0 2947
refl 1379
law 2984
subst 2983 1379 20 1381 2985
subst 2981 1 0 2982 2986
subst 726 28 8 242 2987
mp 40 242 2988
intro 2989
dne 2990
mp 280 242 2991
intro 2992
mp 146 2980 2993
intro 2994
dne 2995
mp 280 242 2996
intro 2997
gen 2998
mp 91 242 2999
intro 3000
dne 3001
intro 3002
intro 3003
gen 3004
gen 3005
mp 170 2868 3006
intro 3007
= 11 130
imp 3009 83
all 3010
imp 3011 83
imp 178 3012
all 3013
imp 160 3014
all 3015
imp 86 83
= 11 1
imp 3018 83
all 3019
imp 3020 83
imp 3017 3021
all 3022
ind 160
spec 86 0 242
mp 86 242 3025
intro 3026
dne 3027
intro 3028
gen 3029
mp 3023 3024 3030
= 28 275
imp 3032 83
all 3033
imp 3034 83
= 11 2871
imp 3036 83
all 3037
imp 3038 83
spec 137 0 242
spec 136 20 3040
= 112 8
imp 3042 83
all 3043
imp 3044 83
imp 3045 83
= 11 111
imp 3047 83
all 3048
imp 3049 83
imp 3046 3050
spec 3051 0 242
= 2872 8
imp 3053 83
all 3054
imp 3055 83
= 2872 9
imp 3057 83
all 3058
imp 3059 83
imp 3045 3060
spec 137 20 242
spec 3061 0 3062
mp 105 3063 242
subst 3056 147 8 2892 3064
mp 280 242 3065
intro 3066
mp 2844 3052 3067
mp 2848 3041 3068
subst 3039 147 8 2892 3069
mp 3035 242 3070
intro 3071
gen 3072
mp 150 2870 3073
intro 3074
dne 3075
mp 3012 242 3076
intro 3077
= 11 275
imp 3079 83
all 3080
imp 3081 83
spec 86 9 242
subst 3082 1 0 2982 3083
mp 3012 242 3084
intro 3085
mp 146 3078 3086
intro 3087
dne 3088
intro 3089
gen 3090
intro 3091
gen 3092
mp 3016 3031 3093
mp 161 3008 3094
intro 3095
= 147 1
imp 3097 83
= 9 147
imp 3099 83
all 3100
imp 3101 83
imp 3098 3102
imp 152 3103
all 3104
imp 1896 83
= 1 147
imp 3107 83
all 3108
imp 3109 83
imp 3106 3110
ind 152
mp 1896 242 1902
intro 3113
dne 3114
intro 3115
mp 3111 3112 3116
= 147 147
spec 3100 0 242
refl 147
law 3120
mp 3118 3119 3121
intro 3122
intro 3123
intro 3124
gen 3125
mp 3105 3117 3126
mp 153 3096 3127
intro 3128
nz 0
law 3130
+ 8 147
= 3132 623
+ 0 9
= 3134 2
= 9 1
imp 3135 3136
+ 0 130
= 3138 16
imp 3139 725
all 3140
spec 49 147 242
spec 3141 1 3142
spec 3137 8 3143
+ 20 9
= 3145 0
+ 130 8
= 3147 0
= 0 1379
refl 623
law 3150
subst 3149 623 8 625 3151
subst 3148 8 623 3152 242
+ 54 16
= 0 3147
+ 451 8
= 3156 0
= 302 192
= 28 45
spec 18 8 242
spec 3159 0 3160
refl 301
law 3162
subst 3158 11 16 3161 3163
+ 451 0
= 3165 1120
spec 2935 8 2936
spec 3166 0 3167
subst 3157 301 3154 3164 3168
= 3147 16
spec 3159 54 3160
+ 20 54
= 0 3172
= 3172 0
s 1379
= 3175 147
refl 2793
law 3177
subst 3176 623 8 625 3178
addS 8 1
law 3180
subst 3174 2793 9 3179 3181
refl 2789
law 3183
subst 3173 2789 9 3182 3184
subst 2128 2789 744 3171 3185
refl 10
law 3187
subst 3170 9 744 3186 3188
subst 3148 2933 3154 3169 3189
subst 3155 10 3154 3190 3188
+ 8 192
+ 20 744
= 3193 0
+ 20 192
= 3195 1120
+ 96 11
+ 8 97
= 3197 3198
all 3199
spec 37 8 242
spec 3200 54 3201
spec 3196 0 3202
subst 3194 301 3154 3164 3203
= 3145 28
refl 3132
law 3206
subst 3205 147 192 2804 3207
subst 3146 3192 3154 3204 3208
subst 3146 3154 10 3191 3209
subst 3146 10 623 3153 3210
mp 3133 3144 3211
mp 3097 3131 3212
mp 83 242 3213
intro 3214
gen 3215
mp 141 242 3216
intro 3217
dne 3218
intro 3219
gen 3220
mp 144 3129 3221
intro 3222
= 276 130
imp 3224 83
all 3225
imp 3226 83
spec 3225 0 242
+ 275 8
= 3229 147
= 0 119
refl 28
law 3232
subst 3231 28 8 242 3233
subst 2889 8 28 3234 2891
= 3229 0
+ 54 45
= 0 839
+ 45 54
+ 8 96
+ 3240 54
= 3241 0
+ 0 451
= 3192 301
spec 37 0 242
spec 36 54 3245
spec 3244 20 3246
+ 0 3172
+ 8 2942
= 3249 11
= 97 2814
spec 18 20 242
spec 3251 54 3252
refl 3248
law 3254
subst 3250 3172 451 3253 3255
+ 3240 0
= 3257 3198
spec 26 0 242
spec 25 20 3259
spec 3258 54 3260
subst 3242 3248 3243 3256 3261
subst 3242 3243 3237 3247 3262
s 45
= 0 3241
+ 45 1
s 3266
+ 3240 1
s 3268
= 3269 147
add0 45
law 3271
refl 3267
law 3273
subst 3270 3266 45 3272 3274
addS 45 1
law 3276
subst 3242 3267 3264 3275 3277
refl 3239
law 3279
subst 3265 3239 3264 3278 3280
= 839 147
spec 3251 0 3252
refl 913
law 3284
subst 3282 28 45 3283 3285
subst 1070 3264 3239 3281 3286
subst 1070 3239 3237 3263 3287
subst 3238 913 3237 3288 3285
+ 417 8
= 3290 0
= 1121 192
refl 1120
law 3293
subst 3292 28 45 3283 3294
= 2927 2901
spec 2935 20 2936
spec 3296 0 3297
subst 3291 1120 3237 3295 3298
= 3229 16
= 275 0
= 0 2942
= 2942 0
= 2948 147
refl 3175
law 3305
subst 3304 1379 20 1381 3306
addS 20 1
law 3308
subst 3303 3175 130 3307 3309
refl 3172
law 3311
subst 3302 3172 130 3310 3312
subst 3301 3172 451 3253 3313
refl 131
law 3315
subst 3300 130 451 3314 3316
subst 3236 3165 3237 3299 3317
subst 3236 3237 913 3289 3318
subst 3230 28 8 3235 3319
mp 132 3228 3320
intro 3321
mp 3227 242 3322
intro 3323
gen 3324
mp 91 242 3325
intro 3326
dne 3327
intro 3328
gen 3329
gen 3330
mp 138 3223 3331
intro 3332
+ 203 96
+ 3334 0
= 3335 117
imp 3336 83
all 3337
imp 3338 83
+ 202 111
+ 3340 0
= 3341 3334
imp 3342 83
all 3343
imp 3344 83
+ 3334 11
= 3346 117
spec 3343 11 242
+ 3340 21
= 3349 2814
+ 203 8
= 0 203
= 0 2524
refl 3351
law 3354
subst 3353 3351 111 242 3355
refl 111
law 3357
subst 3352 111 3351 3356 3358
= 3349 2525
= 0 2511
refl 97
law 3362
subst 3361 97 20 242 3363
subst 2880 20 97 3364 2886
= 3349 0
+ 96 203
+ 8 3367
+ 0 3368
+ 3351 97
+ 2524 2511
= 0 3371
= 3371 0
+ 8 203
+ 3374 2814
+ 20 202
+ 8 111
+ 3376 3377
= 3378 0
+ 0 3367
+ 8 3380
spec 3200 0 3201
spec 35 3367 3382
+ 203 2814
+ 8 3384
+ 202 3377
+ 20 3386
= 3387 28
= 3386 0
+ 0 3334
+ 8 3340
= 3391 11
+ 0 202
= 2519 3393
spec 18 203 242
spec 3394 96 3395
refl 3390
law 3397
subst 3392 3334 3367 3396 3398
+ 2556 11
+ 8 2662
= 3400 3401
all 3402
spec 37 203 242
spec 3403 0 3404
spec 2713 96 3405
subst 3389 3390 3380 3399 3406
refl 3385
law 3408
subst 3388 3384 3380 3407 3409
+ 3376 0
+ 20 2519
= 3411 3412
+ 119 0
= 3414 3197
all 3415
spec 26 8 242
spec 3416 203 3417
spec 3413 2814 3418
subst 3379 3385 3381 3410 3419
subst 3379 3381 3369 3383 3420
+ 3374 97
+ 3376 2511
= 3423 3411
refl 3422
law 3425
subst 3424 97 2814 2906 3426
+ 0 2511
= 3371 3428
spec 3394 8 3395
refl 3370
law 3431
subst 3429 3351 3374 3430 3432
subst 3373 3422 3375 3427 3433
subst 3373 3375 3369 3421 3434
subst 3372 3370 3369 3435 3432
+ 3367 16
+ 111 202
+ 3438 2808
= 3439 0
+ 0 3374
+ 96 3441
+ 8 3376
+ 111 3443
= 3444 0
+ 96 3374
+ 0 3446
+ 111 3376
+ 8 3448
= 3449 11
+ 111 28
+ 20 112
= 3451 3452
spec 2916 8 2917
spec 3453 203 3454
refl 3447
law 3456
subst 3450 3446 3368 3455 3457
+ 111 11
+ 8 112
= 3459 3460
spec 2916 0 2917
spec 3461 3374 3462
subst 3445 3447 3369 3458 3463
+ 203 16
+ 96 3465
+ 202 2808
+ 111 3467
= 3468 112
= 3467 0
+ 0 3351
+ 8 2524
= 3472 11
refl 3471
law 3474
subst 3473 3351 3374 3430 3475
spec 2713 8 3405
subst 3470 3471 3441 3476 3477
refl 3466
law 3479
subst 3469 3465 3441 3478 3480
+ 3438 0
+ 111 2519
= 3482 3483
+ 3351 0
= 3485 2913
all 3486
spec 26 96 242
spec 3487 203 3488
spec 3484 16 3489
subst 3440 3466 3442 3481 3490
subst 3440 3442 3369 3464 3491
+ 3367 11
+ 3438 21
= 3494 3482
refl 3493
law 3496
subst 3495 11 16 3161 3497
= 3349 867
refl 3346
law 3500
subst 3499 3334 3367 3396 3501
subst 3366 3493 3437 3498 3502
subst 3366 3437 3369 3492 3503
subst 3366 3369 3370 3436 3504
subst 3360 97 20 3365 3505
subst 3350 3351 111 3359 3506
mp 3347 3348 3507
intro 3508
mp 3345 242 3509
intro 3510
gen 3511
mp 100 242 3512
intro 3513
dne 3514
mp 3339 242 3515
intro 3516
gen 3517
mp 115 242 3518
intro 3519
dne 3520
intro 3521
intro 3522
gen 3523
gen 3524
gen 3525
gen 3526
mp 129 3333 3527
intro 3528
= 112 20
imp 3530 83
all 3531
imp 3532 83
= 3459 20
spec 1920 11 242
+ 203 21
= 3536 0
= 3536 16
= 0 111
= 0 1358
refl 2511
law 3541
subst 3540 2511 96 242 3542
refl 96
law 3544
subst 3539 96 2511 3543 3545
+ 0 3377
+ 2511 0
+ 1358 8
= 0 3549
= 3549 0
+ 3377 0
+ 20 203
+ 3553 8
= 3554 0
+ 8 2737
spec 35 111 3382
+ 20 3351
= 3558 28
spec 2611 0 2612
refl 3460
law 3561
subst 3559 112 2737 3560 3562
+ 3553 0
+ 20 1918
= 3564 3565
spec 3416 111 3417
spec 3566 0 3567
subst 3555 3460 3556 3563 3568
subst 3555 3556 3547 3557 3569
= 3549 16
spec 2611 8 2612
refl 3548
law 3573
subst 3571 2511 3377 3572 3574
subst 3551 3552 3547 3570 3575
subst 3550 3548 3547 3576 3574
+ 111 16
+ 203 2808
= 3579 0
+ 8 1358
= 3581 11
refl 3428
law 3583
subst 3582 2511 3377 3572 3584
spec 2714 0 2715
spec 2915 8 3586
subst 3580 3428 3547 3585 3587
= 3536 1918
refl 3459
law 3590
subst 3589 11 16 3161 3591
subst 3537 3578 3547 3588 3592
subst 3537 3547 3548 3577 3593
subst 3538 2511 96 3546 3594
subst 3537 97 20 3365 3595
mp 3534 3535 3596
intro 3597
mp 1922 242 3598
intro 3599
gen 3600
mp 100 242 3601
intro 3602
dne 3603
mp 3533 242 3604
intro 3605
gen 3606
mp 100 242 3607
intro 3608
dne 3609
intro 3610
intro 3611
gen 3612
gen 3613
gen 3614
mp 110 3529 3615
intro 3616
= 623 0
spec 90 1 242
= 1379 0
subst 3620 8 0 242 625
mp 3618 3619 3621
intro 3622
intro 3623
gen 3624
gen 3625
mp 95 3617 3626
intro 3627
spec 84 0 242
mp 6 3629 2772
intro 3630
gen 3631
mp 87 3628 3632
intro 3633
* 184 8
= 3635 0
* 0 21
* 8 184
= 3638 0
* 0 20
+ 3640 64
* 8 96
* 8 20
+ 3642 3643
= 3644 0
+ 70 64
+ 2570 3643
= 3647 2572
spec 66 0 242
spec 65 8 3649
refl 3646
law 3651
subst 3648 64 59 3650 3652
+ 0 3643
= 3644 3654
spec 65 20 3649
refl 3641
law 3657
subst 3655 3640 70 3656 3658
subst 3645 3646 77 3653 3659
* 8 97
+ 3642 59
= 3661 3662
spec 74 0 242
spec 73 20 3664
spec 3663 8 3665
subst 3639 3641 77 3660 3666
* 184 0
* 0 184
= 3668 3669
spec 66 21 242
spec 3670 0 3671
subst 3636 3637 77 3667 3672
gen 3673
gen 3674
gen 3675
mp 81 3634 3676
intro 3677
* 20 3132
* 20 147
+ 69 3680
= 3679 3681
imp 72 3682
all 3683
* 8 2
* 8 1
+ 59 3686
= 3685 3687
ind 72
* 20 623
= 3690 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3694 3695
* 20 1
= 0 3697
mul0 8
law 3699
refl 3686
law 3701
subst 3698 3686 1 3700 3702
refl 3693
law 3704
subst 3696 1 3686 3703 3705
= 0 3694
add0 59
law 3708
subst 3707 3693 59 3709 3705
subst 3692 3693 3687 3706 3710
= 3690 70
refl 3685
law 3713
subst 3712 2 0 649 3714
subst 3691 59 3687 3711 3715
mp 3688 3689 3716
* 96 3145
= 3718 0
* 20 12
* 96 243
= 3721 0
+ 68 20
* 96 21
+ 3724 96
= 3725 0
+ 71 20
* 96 20
+ 3728 2570
+ 3729 96
= 3730 0
+ 70 20
+ 69 3732
+ 2570 96
+ 3728 3734
+ 3728 0
= 3735 3736
* 96 9
= 0 3738
mulS 20 0
law 3740
refl 3680
law 3742
subst 3739 3680 3732 3741 3743
refl 3733
law 3745
subst 3737 3732 3680 3744 3746
+ 3729 0
+ 3728 2572
= 3748 3749
* 111 96
+ 3751 8
+ 3752 0
+ 3751 11
= 3753 3754
all 3755
spec 26 69 242
spec 3756 70 3757
spec 3750 20 3758
subst 3731 3733 3681 3747 3759
= 3725 2814
refl 3723
law 3762
subst 3761 68 71 242 3763
subst 3726 3727 3681 3760 3764
mulS 20 11
law 3766
subst 3722 3723 3681 3765 3767
* 96 0
= 3718 3769
addS 8 0
law 3771
refl 3679
law 3773
subst 3770 3132 12 3772 3774
subst 3719 3720 3681 3768 3775
intro 3776
gen 3777
mp 3684 3717 3778
gen 3779
gen 3780
mp 75 3678 3781
intro 3782
* 8 147
* 147 8
= 3784 3785
imp 65 3786
all 3787
* 0 1
= 3789 51
ind 65
= 3686 0
= 0 304
refl 51
law 3794
subst 3793 51 1 637 3795
mul0 0
law 3797
subst 3792 1 51 3796 3798
mp 3790 3791 3799
* 20 9
= 3801 0
+ 59 8
+ 69 20
= 3804 0
+ 64 8
* 9 20
= 0 3807
spec 62 0 242
spec 61 8 3809
refl 3785
law 3811
subst 3808 3785 3806 3810 3812
= 3804 45
refl 3803
law 3815
subst 3814 59 64 242 3816
subst 3805 3806 3785 3813 3817
mulS 8 0
law 3819
subst 3802 3803 3785 3818 3820
intro 3821
gen 3822
mp 3788 3800 3823
gen 3824
mp 67 3783 3825
intro 3826
* 9 147
+ 3784 147
= 3828 3829
imp 61 3830
all 3831
* 147 1
+ 3789 1
= 3833 3834
ind 61
* 9 1
= 3837 0
+ 3686 1
= 0 3839
add0 3789
law 3841
refl 3834
law 3843
subst 3840 3834 3789 3842 3844
= 0 3686
refl 3789
law 3847
subst 3846 3789 1 3798 3848
subst 1575 3789 3834 3845 3849
mul0 147
law 3851
subst 3838 1 3834 3850 3852
mp 3835 3836 3853
* 130 9
= 3855 0
+ 58 9
* 130 8
+ 3858 130
= 3859 0
+ 60 9
+ 69 8
+ 3862 130
= 3863 0
+ 60 8
s 3865
+ 3862 20
s 3867
= 3868 0
+ 3803 0
s 3870
+ 3804 8
s 3872
= 3873 0
+ 3803 147
+ 3804 9
= 3876 3134
= 0 3801
refl 3784
law 3879
subst 3878 3784 3803 3820 3880
refl 3875
law 3882
subst 3877 3803 3784 3881 3883
= 0 3876
addS 3803 0
law 3886
subst 3885 3875 3871 3887 3883
subst 3874 3875 3829 3884 3888
= 3868 147
+ 3862 0
+ 3695 8
= 3891 3892
+ 3728 8
+ 3894 0
+ 3736 8
= 3895 3896
all 3897
spec 32 59 242
spec 3898 0 3899
spec 3893 8 3900
refl 3866
law 3902
subst 3890 3865 3870 3901 3903
subst 3869 3871 3829 3889 3904
addS 60 8
law 3906
subst 3864 3866 3829 3905 3907
= 3859 3138
refl 3857
law 3910
subst 3909 58 60 242 3911
subst 3860 3861 3829 3908 3912
mulS 9 0
law 3914
subst 3856 3857 3829 3913 3915
intro 3916
gen 3917
mp 3832 3854 3918
gen 3919
mp 63 3827 3920
intro 3921
* 54 147
= 3923 147
imp 56 3924
all 3925
* 54 1
= 3927 1
ind 56
mul0 54
law 3930
mp 3928 3929 3931
* 54 9
= 3933 0
= 297 0
s 401
s 307
= 3937 0
s 55
s 296
= 3940 147
refl 3939
law 3942
subst 3941 55 0 242 3943
= 3937 147
add0 55
law 3946
refl 3936
law 3948
subst 3945 401 55 3947 3949
subst 3938 3939 147 3944 3950
addS 55 1
law 3952
subst 3935 3936 147 3951 3953
mulS 54 0
law 3955
subst 3934 403 147 3954 3956
intro 3957
gen 3958
mp 3926 3932 3959
mp 57 3922 3960
intro 3961
* 1 147
= 3963 1
imp 52 3964
all 3965
* 1 1
= 3967 1
ind 52
mul0 1
law 3970
mp 3968 3969 3971
* 1 9
= 3973 0
= 485 0
add0 51
law 3976
subst 3975 51 1 242 3977
mulS 1 0
law 3979
subst 3974 540 1 3978 3980
intro 3981
gen 3982
mp 3966 3972 3983
mp 53 3962 3984
intro 3985
= 97 28
= 96 20
imp 3987 3988
= 112 11
imp 3990 605
all 3991
spec 43 20 242
spec 3992 8 3993
spec 3989 0 3994
= 3240 0
spec 17 8 2787
subst 3996 16 11 3997 242
subst 1222 45 11 3998 3283
mp 39 3995 3999
intro 4000
gen 4001
gen 4002
gen 4003
mp 50 3986 4004
intro 4005
+ 20 147
= 4007 3132
imp 4008 40
imp 41 4009
all 4010
= 623 2
imp 4012 88
ind 41
subst 3620 2 0 649 242
subst 183 623 0 4015 3152
intro 4016
mp 4013 4014 4017
= 913 12
inj 28 11
law 4020
+ 96 9
= 4022 0
subst 4023 3132 12 3772 242
= 0 4022
addS 20 0
law 4026
refl 4007
law 4028
subst 4025 4007 913 4027 4029
subst 1070 4007 12 4024 4030
mp 4019 4021 4031
mp 39 242 4032
intro 4033
intro 4034
gen 4035
mp 4011 4018 4036
gen 4037
gen 4038
mp 44 4006 4039
intro 4040
+ 96 21
= 4042 0
= 2461 0
+ 2808 0
+ 2809 0
+ 20 97
= 4046 4047
spec 3416 20 3417
spec 4048 0 4049
= 2461 16
spec 3251 8 3252
refl 22
law 4053
subst 4051 21 2808 4052 4054
subst 4044 4045 34 4050 4055
= 0 2461
+ 96 28
= 224 4058
= 3548 3459
all 4060
spec 26 20 242
spec 4061 8 4062
spec 4059 0 4063
subst 4057 22 23 4064 4054
subst 4043 22 34 4056 4065
gen 4066
gen 4067
gen 4068
mp 38 4041 4069
intro 4070
+ 20 16
+ 119 20
= 0 4073
spec 4061 0 4062
spec 3415 8 4075
refl 29
law 4077
subst 4074 29 4072 4076 4078
= 4042 97
refl 23
law 4081
subst 4080 11 16 3161 4082
subst 4043 4072 29 4079 4083
subst 4044 23 29 4084 4064
gen 4085
gen 4086
gen 4087
mp 33 4071 4088
intro 4089
+ 20 3132
= 2006 4091
imp 24 4092
all 4093
+ 11 1
+ 8 2
= 4095 4096
ind 24
+ 21 1
= 4099 0
= 21 28
= 0 623
refl 2
law 4103
subst 4102 2 0 649 4104
refl 11
law 4106
subst 4101 0 2 4105 4107
add0 11
law 4109
subst 4100 11 4096 4108 4110
mp 4097 4098 4111
s 22
s 2461
= 4114 0
s 23
s 4042
= 4117 0
+ 20 12
+ 96 243
= 4120 97
= 0 3145
subst 4122 3132 12 3772 3207
refl 4119
law 4124
subst 4121 12 3132 4123 4125
= 0 4120
addS 20 11
law 4128
subst 4127 4119 4116 4129 4125
subst 4118 4119 4091 4126 4130
= 4114 147
refl 4113
law 4133
subst 4132 22 23 242 4134
subst 4115 4116 4091 4131 4135
addS 21 0
law 4137
subst 2017 4113 4091 4136 4138
intro 4139
gen 4140
mp 4094 4112 4141
gen 4142
gen 4143
mp 27 4090 4144
intro 4145
= 3132 291
imp 17 4147
all 4148
= 2 5
ind 17
= 0 617
refl 5
law 4153
subst 4152 5 0 2772 4154
subst 3618 0 5 4155 649
mp 4150 4151 4156
s 16
= 0 294
spec 14 0 242
spec 13 8 4160
refl 291
law 4162
subst 4159 291 4158 4161 4163
= 243 147
subst 4165 11 16 242 681
subst 300 4158 291 4164 4166
subst 3146 12 291 4167 3772
intro 4168
gen 4169
mp 4149 4157 4170
gen 4171
mp 19 4146 4172
intro 4173
+ 9 147
s 3132
= 4175 4176
imp 13 4177
all 4178
+ 147 1
= 4180 2792
ind 13
+ 9 1
= 4183 0
subst 3099 0 2 4105 3121
add0 147
law 4186
subst 4184 147 2792 4185 4187
mp 4181 4182 4188
+ 130 9
= 4190 0
s 10
s 3147
= 4193 0
s 12
s 243
= 4196 147
refl 4195
law 4198
subst 4197 12 3132 4123 4199
= 4193 147
refl 4192
law 4202
subst 4201 10 12 242 4203
subst 4194 4195 4176 4200 4204
addS 9 0
law 4206
subst 4191 4192 4176 4205 4207
intro 4208
gen 4209
mp 4179 4189 4210
gen 4211
mp 15 4174 4212
intro 4213
+ 1 147
= 4215 147
imp 6 4216
all 4217
ind 6
mp 539 4219 655
+ 1 9
= 4221 0
s 5
s 617
= 4224 147
refl 4223
law 4226
subst 4225 5 0 242 4227
addS 1 0
law 4229
subst 4222 4223 147 4228 4230
intro 4231
gen 4232
mp 4218 4220 4233
mp 7 4214 4234
intro 4235
gen 649
mp 4 4236 4237"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((n1 + n2) = (n0 + n1)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((n0 + n1) + n3) = (n0 + n2)) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False)))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((n1 + n2) = (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∃ n3 : Nat, (((n0 + n1) + n3) = (n0 + n2))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∃ n3 : Nat, ((n0 + n3) = n2))))))))) :=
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
