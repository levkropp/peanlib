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
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
s 3
+ 9 1
v n4
+ 0 11
= 10 12
imp 13 5
all 14
imp 15 5
v n1
= 2 17
imp 18 5
all 19
imp 20 5
s 17
+ 22 1
= 23 12
imp 24 5
all 25
imp 26 5
v n5
* 28 17
+ 0 29
* 28 1
+ 3 31
= 30 32
imp 33 5
all 34
imp 35 5
imp 36 5
all 37
imp 38 5
= 17 1
imp 39 40
imp 27 41
imp 21 42
imp 16 43
imp 8 44
all 45
all 46
all 47
all 48"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
= 25 66
imp 217 80
all 218
imp 219 80
imp 216 220
all 221
all 222
= 67 5
imp 224 80
all 225
imp 226 80
imp 188 104
imp 227 228
all 229
all 230
= 8 0
imp 232 80
all 233
imp 234 80
imp 235 187
all 236
* 108 1
= 238 17
imp 239 80
all 240
imp 241 80
= 238 18
imp 243 80
all 244
imp 245 80
= 238 5
imp 247 80
all 248
imp 249 80
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 144
+ 0 238
= 261 262
imp 263 80
all 264
imp 265 80
imp 266 80
all 267
imp 268 80
imp 269 227
all 270
all 271
+ 17 123
v n5
* 274 5
+ 273 275
+ 17 108
* 274 1
+ 277 278
= 276 279
imp 280 80
all 281
imp 282 80
imp 283 80
all 284
imp 285 80
+ 123 275
+ 108 278
= 287 288
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
imp 286 295
all 296
all 297
all 298
all 299
* 123 5
+ 108 301
* 123 1
+ 17 303
= 302 304
imp 305 80
all 306
imp 307 80
imp 308 80
all 309
imp 310 80
+ 17 301
+ 108 303
= 312 313
imp 314 80
all 315
imp 316 80
imp 317 80
all 318
imp 319 80
imp 311 320
all 321
all 322
all 323
imp 295 286
all 325
all 326
all 327
all 328
imp 227 269
all 330
all 331
+ 108 17
+ 333 303
= 302 334
imp 335 80
all 336
imp 337 80
imp 338 80
all 339
imp 340 80
imp 341 250
imp 250 341
imp 343 80
imp 342 344
imp 345 80
all 346
all 347
all 348
+ 277 1
= 350 5
imp 351 80
all 352
imp 353 80
imp 182 354
imp 311 355
all 356
all 357
all 358
= 7 17
imp 360 80
all 361
imp 362 80
imp 196 363
all 364
all 365
+ 5 108
= 165 367
imp 368 80
all 369
imp 370 80
imp 371 104
imp 311 372
all 373
all 374
all 375
= 8 108
imp 377 80
all 378
imp 379 80
= 17 1
imp 380 381
imp 117 382
hyp
spec 210 5 384
spec 383 1 385
+ 5 123
= 165 387
imp 388 80
all 389
imp 390 80
+ 108 275
+ 17 278
= 392 393
imp 394 80
all 395
imp 396 80
imp 397 80
all 398
imp 399 80
v n6
* 401 5
+ 123 402
* 401 1
+ 17 404
= 403 405
imp 406 80
all 407
imp 408 80
imp 409 80
all 410
imp 411 80
s 108
+ 413 1
+ 5 274
= 414 415
imp 416 80
all 417
imp 418 80
imp 419 117
imp 412 420
v n7
* 422 5
+ 108 423
* 422 1
+ 17 425
= 424 426
imp 427 80
all 428
imp 429 80
imp 430 80
all 431
imp 432 80
+ 5 401
= 165 434
imp 435 80
all 436
imp 437 80
imp 438 104
imp 433 439
all 440
spec 375 108 384
spec 441 5 442
spec 421 1 443
mp 400 444 384
+ 108 123
+ 446 1
= 447 387
imp 448 80
all 449
imp 450 80
= 165 446
imp 452 80
all 453
imp 454 80
+ 123 274
= 414 456
imp 457 80
all 458
imp 459 80
+ 456 1
= 461 5
imp 462 80
all 463
imp 464 80
= 414 5
imp 466 80
all 467
imp 468 80
imp 465 469
imp 460 470
+ 1 108
s 123
+ 473 1
= 474 17
imp 475 80
all 476
imp 477 80
= 474 5
imp 479 80
all 480
imp 481 80
imp 104 482
imp 478 483
all 484
spec 121 6 384
spec 485 277 486
spec 471 472 487
mp 455 488 384
= 124 123
imp 490 80
all 491
imp 492 80
= 124 17
imp 494 80
all 495
imp 496 80
+ 274 1
= 498 5
imp 499 80
all 500
imp 501 80
= 461 18
imp 503 80
all 504
imp 505 80
imp 502 506
imp 497 507
= 498 108
imp 509 80
all 510
imp 511 80
+ 274 17
+ 513 1
= 514 131
imp 515 80
all 516
imp 517 80
imp 104 518
imp 512 519
all 520
+ 401 1
= 522 108
imp 523 80
all 524
imp 525 80
+ 401 17
+ 527 1
= 528 131
imp 529 80
all 530
imp 531 80
imp 104 532
imp 526 533
all 534
all 535
spec 140 17 384
spec 536 1 537
spec 521 108 538
spec 508 108 539
mp 117 540 384
spec 88 108 384
mp 493 541 542
mp 451 489 543
mp 391 445 544
mp 104 386 545
= 7 273
imp 547 80
all 548
imp 549 80
+ 17 275
= 551 288
imp 552 80
all 553
imp 554 80
imp 555 80
all 556
imp 557 80
+ 108 402
= 559 405
imp 560 80
all 561
imp 562 80
imp 563 80
all 564
imp 565 80
= 165 415
imp 567 80
all 568
imp 569 80
imp 570 104
imp 566 571
spec 441 1 442
spec 572 5 573
+ 17 402
+ 123 404
= 575 576
imp 577 80
all 578
imp 579 80
imp 580 80
all 581
imp 582 80
imp 412 583
+ 17 423
+ 108 425
= 585 586
imp 587 80
all 588
imp 589 80
imp 590 80
all 591
imp 592 80
imp 433 593
all 594
spec 323 108 384
spec 595 5 596
spec 584 1 597
mp 400 598 384
mp 558 574 599
= 447 273
imp 601 80
all 602
imp 603 80
= 7 446
imp 605 80
all 606
imp 607 80
= 165 456
imp 609 80
all 610
imp 611 80
imp 465 182
imp 612 613
= 414 17
imp 615 80
all 616
imp 617 80
imp 104 469
imp 618 619
all 620
spec 121 189 384
spec 621 277 622
spec 614 367 623
mp 608 624 384
= 461 131
imp 626 80
all 627
imp 628 80
imp 502 629
imp 128 630
= 498 123
imp 632 80
all 633
imp 634 80
+ 123 5
= 514 636
imp 637 80
all 638
imp 639 80
imp 104 640
imp 635 641
all 642
spec 536 5 537
spec 643 108 644
spec 631 108 645
mp 113 646 384
mp 493 647 542
mp 604 625 648
mp 550 600 649
mp 200 546 650
intro 651
intro 652
intro 653
intro 654
intro 655
gen 656
gen 657
gen 658
gen 659
intro 660
= 165 17
imp 662 80
all 663
imp 664 80
spec 177 5 384
+ 367 1
= 667 17
imp 668 80
all 669
imp 670 80
= 414 273
imp 672 80
all 673
imp 674 80
+ 273 1
= 676 5
imp 677 80
all 678
imp 679 80
imp 680 469
imp 675 681
spec 485 42 486
spec 682 5 683
mp 371 684 384
imp 182 680
imp 400 686
+ 17 274
+ 688 1
= 689 5
imp 690 80
all 691
imp 692 80
imp 182 693
imp 566 694
all 695
spec 358 17 384
spec 696 1 697
spec 687 5 698
= 287 393
imp 700 80
all 701
imp 702 80
imp 703 80
all 704
imp 705 80
+ 123 278
= 551 707
imp 708 80
all 709
imp 710 80
imp 711 80
all 712
imp 713 80
imp 706 714
+ 108 404
= 575 716
imp 717 80
all 718
imp 719 80
imp 720 80
all 721
imp 722 80
imp 566 723
all 724
spec 323 17 384
spec 725 5 726
spec 715 1 727
mp 311 728 384
mp 320 699 729
imp 117 80
= 7 108
imp 732 80
all 733
imp 734 80
imp 731 735
spec 365 5 384
spec 736 1 737
mp 196 738 384
mp 363 730 739
mp 671 685 740
mp 665 666 741
intro 742
dne 743
intro 744
intro 745
gen 746
gen 747
gen 748
mp 376 661 749
intro 750
= 1 5
imp 752 80
spec 206 1 384
spec 205 5 754
imp 731 380
spec 202 5 384
spec 756 1 757
mp 196 758 384
mp 200 755 759
imp 381 117
spec 106 5 384
spec 761 1 762
refl 1
law 764
subst 752 1 5 384 765
mp 100 763 766
mp 104 384 767
intro 768
mp 753 760 769
intro 770
gen 771
gen 772
mp 366 751 773
intro 774
= 25 164
imp 776 80
all 777
imp 778 80
= 109 413
imp 780 80
all 781
imp 782 80
imp 469 117
imp 783 784
= 124 5
imp 786 80
all 787
imp 788 80
imp 104 789
imp 497 790
all 791
spec 121 5 384
spec 792 6 793
spec 785 1 794
spec 98 5 384
mp 779 795 796
mp 182 797 384
= 447 17
imp 799 80
all 800
imp 801 80
= 155 17
imp 803 80
all 804
imp 805 80
= 447 131
imp 807 80
all 808
imp 809 80
= 461 129
imp 811 80
all 812
imp 813 80
= 130 5
imp 815 80
all 816
imp 817 80
imp 818 465
imp 814 819
+ 274 401
+ 821 1
= 822 17
imp 823 80
all 824
imp 825 80
= 822 5
imp 827 80
all 828
imp 829 80
imp 104 830
imp 826 831
all 832
spec 121 277 384
spec 833 25 834
spec 820 5 835
= 109 108
imp 837 80
all 838
imp 839 80
= 461 636
imp 841 80
all 842
imp 843 80
imp 502 844
imp 493 845
= 498 274
imp 847 80
all 848
imp 849 80
+ 274 5
= 514 851
imp 852 80
all 853
imp 854 80
imp 104 855
imp 850 856
all 857
spec 536 17 537
spec 858 108 859
spec 846 1 860
spec 88 17 384
mp 840 861 862
= 303 5
imp 864 80
all 865
imp 866 80
= 278 5
imp 868 80
all 869
imp 870 80
imp 188 502
imp 871 872
spec 230 108 384
spec 873 1 874
+ 129 278
= 287 876
imp 877 80
all 878
imp 879 80
imp 880 80
all 881
imp 882 80
imp 883 867
imp 867 883
imp 885 80
imp 884 886
+ 274 402
+ 513 404
= 888 889
imp 890 80
all 891
imp 892 80
imp 893 80
all 894
imp 895 80
imp 896 871
imp 871 896
imp 898 80
imp 897 899
imp 900 80
+ 333 425
= 424 902
imp 903 80
all 904
imp 905 80
imp 906 80
all 907
imp 908 80
= 404 5
imp 910 80
all 911
imp 912 80
imp 909 913
imp 913 909
imp 915 80
imp 914 916
imp 917 80
all 918
spec 348 108 384
spec 919 17 920
spec 901 1 921
mp 884 384 384
intro 923
intro 924
mp 887 922 925
intro 926
dne 927
= 888 405
imp 929 80
all 930
imp 931 80
imp 932 80
all 933
imp 934 80
= 1 131
refl 25
law 937
subst 936 25 5 384 938
subst 935 5 25 939 384
mp 883 928 940
mp 867 875 941
mp 188 942 384
mp 789 863 943
mp 810 836 944
= 131 1
imp 946 818
spec 106 25 384
spec 947 5 948
mp 101 949 384
mp 806 945 950
intro 951
= 108 1
imp 953 80
imp 482 954
spec 185 17 384
spec 955 5 956
mp 618 957 384
+ 17 0
+ 108 0
= 960 1
= 960 109
subst 752 1 0 384 765
refl 959
law 964
subst 962 0 1 963 965
subst 961 25 5 384 966
= 1 960
add0 17
law 969
subst 968 959 17 970 965
subst 953 959 5 967 971
mp 37 958 972
intro 973
mp 188 952 974
mp 802 384 975
intro 976
gen 977
mp 103 798 978
intro 979
dne 980
intro 981
intro 982
gen 983
gen 984
gen 985
mp 359 775 986
intro 987
+ 0 303
= 312 989
imp 990 80
all 991
imp 992 80
imp 993 80
all 994
imp 995 80
+ 0 278
= 551 997
imp 998 80
all 999
imp 1000 80
imp 1001 80
all 1002
imp 1003 80
imp 1004 867
spec 271 17 384
spec 1005 1 1006
+ 333 301
+ 960 303
= 1008 1009
imp 1010 80
all 1011
imp 1012 80
imp 1013 80
all 1014
imp 1015 80
+ 277 275
+ 959 278
= 1017 1018
imp 1019 80
all 1020
imp 1021 80
imp 1022 80
all 1023
imp 1024 80
= 392 997
imp 1026 80
all 1027
imp 1028 80
imp 1029 80
all 1030
imp 1031 80
imp 1025 1032
+ 273 402
+ 277 404
= 1034 1035
imp 1036 80
all 1037
imp 1038 80
imp 1039 80
all 1040
imp 1041 80
= 403 716
imp 1043 80
all 1044
imp 1045 80
imp 1046 80
all 1047
imp 1048 80
imp 1042 1049
all 1050
+ 273 423
+ 277 425
= 1052 1053
imp 1054 80
all 1055
imp 1056 80
imp 1057 80
all 1058
imp 1059 80
+ 123 423
= 1061 586
imp 1062 80
all 1063
imp 1064 80
imp 1065 80
all 1066
imp 1067 80
imp 1060 1068
all 1069
all 1070
spec 299 17 384
spec 1071 1 1072
spec 1051 0 1073
spec 1033 5 1074
+ 123 108
+ 1076 275
= 1077 393
imp 1078 80
all 1079
imp 1080 80
imp 1081 80
all 1082
imp 1083 80
+ 5 0
= 1 959
add0 5
law 1087
refl 1085
law 1089
subst 1086 1085 5 1088 1090
refl 8
law 1092
spec 715 8 727
mp 341 1094 384
subst 714 8 8 1093 1095
subst 1084 5 1085 1091 1096
mp 1016 1075 1097
mp 996 1007 1098
intro 1099
mp 342 384 1100
= 1008 313
imp 1102 80
all 1103
imp 1104 80
imp 1105 80
all 1106
imp 1107 80
+ 1076 278
= 551 1109
imp 1110 80
all 1111
imp 1112 80
imp 1113 80
all 1114
imp 1115 80
imp 1084 1116
spec 725 8 726
spec 1117 5 1118
+ 123 0
+ 1120 278
= 551 1121
imp 1122 80
all 1123
imp 1124 80
imp 1125 80
all 1126
imp 1127 80
imp 1032 1025
imp 1049 1042
all 1130
imp 1068 1060
all 1132
all 1133
spec 328 17 384
spec 1134 1 1135
spec 1131 0 1136
spec 1129 5 1137
imp 867 1004
spec 331 17 384
spec 1139 1 1140
mp 250 1141 384
mp 996 1138 1142
subst 1128 8 8 1093 1143
subst 1084 1085 5 1088 1144
mp 1108 1119 1145
intro 1146
mp 343 1101 1147
intro 1148
gen 1149
gen 1150
gen 1151
mp 349 988 1152
intro 1153
= 302 989
imp 1155 80
all 1156
imp 1157 80
imp 1158 80
all 1159
imp 1160 80
* 108 0
+ 17 1162
= 1163 262
imp 1164 80
all 1165
imp 1166 80
spec 1159 0 384
* 17 0
+ 5 1169
+ 0 67
= 1170 1171
spec 1165 1 384
= 1163 1
= 144 1
* 1 17
+ 0 144
= 1 1177
= 1177 1
+ 0 1176
spec 3 1176 384
= 1177 2
* 1 108
= 238 1183
spec 63 17 384
spec 1184 1 1185
refl 1171
law 1187
subst 1182 67 1176 1186 1188
subst 1179 1180 1176 1181 1189
subst 1178 1171 1176 1190 1188
subst 1175 1176 1171 1191 1186
= 1 144
refl 67
law 1194
subst 1193 67 5 384 1195
subst 381 67 1171 1192 1196
= 1163 25
mul0 17
law 1199
refl 1170
law 1201
subst 1198 1169 0 1200 1202
subst 1174 1085 5 1088 1203
subst 1174 5 1171 1197 1204
mp 1172 1173 1205
intro 1206
mp 1167 1168 1207
intro 1208
mp 1161 384 1209
intro 1210
gen 1211
mp 226 384 1212
intro 1213
dne 1214
intro 1215
gen 1216
gen 1217
mp 332 1154 1218
intro 1219
+ 108 274
+ 1221 402
+ 446 404
= 1222 1223
imp 1224 80
all 1225
imp 1226 80
imp 1227 80
all 1228
imp 1229 80
+ 123 401
+ 1231 423
+ 456 425
= 1232 1233
imp 1234 80
all 1235
imp 1236 80
imp 1237 80
all 1238
imp 1239 80
* 401 17
+ 1221 1241
= 1242 1223
imp 1243 80
all 1244
imp 1245 80
spec 1238 5 384
spec 1244 1 384
= 1242 1
+ 17 287
+ 274 1241
+ 108 1251
= 1252 1
+ 17 288
+ 108 403
= 1255 1
* 1 274
+ 1257 277
+ 446 402
= 1 1259
= 1259 1
+ 277 1257
* 5 401
+ 446 1263
= 1264 1
+ 1257 108
+ 17 1266
+ 1263 1
+ 108 1268
+ 1263 109
= 1269 1270
+ 123 8
+ 5 124
= 1272 1273
all 1274
spec 34 17 384
spec 1275 1257 1276
spec 1271 108 1277
+ 108 1257
+ 17 1279
+ 123 1263
+ 108 1281
= 1282 109
+ 1 123
= 124 1284
spec 15 108 384
spec 1285 1257 1286
refl 1280
law 1288
subst 1283 1279 1266 1287 1289
+ 108 124
= 447 1291
+ 636 1
= 1293 1272
all 1294
spec 23 17 384
spec 1295 108 1296
spec 1292 1257 1297
subst 1265 1280 1267 1290 1298
subst 1265 1267 1258 1278 1299
= 1259 447
* 1 401
= 404 1302
spec 63 274 384
spec 1303 1 1304
refl 279
law 1306
subst 1301 278 1257 1305 1307
subst 1261 1262 1258 1300 1308
subst 1260 279 1258 1309 1307
= 1255 109
= 403 1
= 403 124
refl 288
law 1314
subst 1313 278 1257 1305 1315
subst 1312 1279 1266 1287 1316
refl 1254
law 1318
subst 1311 288 1266 1317 1319
subst 1256 1267 1258 1278 1320
subst 1256 1258 279 1310 1321
= 1252 109
refl 1250
law 1324
subst 1323 287 288 384 1325
subst 1253 1254 279 1322 1326
* 5 274
+ 1328 273
= 1 1252
+ 1328 123
+ 17 1331
* 17 401
+ 1333 1
+ 108 1334
+ 1333 109
= 1335 1336
spec 1275 1328 1276
spec 1337 123 1338
= 1251 1
+ 123 1328
+ 1 274
= 498 1342
spec 15 123 384
spec 1343 1328 1344
= 1251 498
spec 1303 5 1304
refl 287
law 1348
subst 1346 275 1328 1347 1349
subst 1340 1341 1331 1345 1350
subst 1323 287 1331 1351 1325
subst 1253 1332 1329 1339 1352
subst 1330 1250 1329 1353 1325
+ 273 1328
+ 1221 1333
= 1356 1
+ 17 1341
+ 274 1333
+ 108 1359
= 1360 109
refl 1358
law 1362
subst 1361 1341 1331 1345 1363
+ 1221 1
+ 108 498
= 1365 1366
spec 1295 123 1296
spec 1367 1328 1368
subst 1357 1358 1332 1364 1369
subst 1357 1332 1329 1339 1370
= 1242 1365
refl 276
law 1373
subst 1372 275 1328 1347 1374
subst 1249 1355 1329 1371 1375
subst 1249 1329 1250 1354 1376
subst 1249 1250 279 1327 1377
mp 280 1248 1378
intro 1379
mp 1246 1247 1380
intro 1381
mp 1240 384 1382
intro 1383
gen 1384
mp 291 384 1385
intro 1386
dne 1387
mp 1230 384 1388
intro 1389
gen 1390
mp 294 384 1391
intro 1392
dne 1393
intro 1394
gen 1395
gen 1396
gen 1397
gen 1398
mp 329 1220 1399
intro 1400
= 392 707
imp 1402 80
all 1403
imp 1404 80
imp 1405 80
all 1406
imp 1407 80
+ 274 404
= 403 1409
imp 1410 80
all 1411
imp 1412 80
imp 1413 80
all 1414
imp 1415 80
spec 1414 1 384
= 304 302
spec 1403 5 384
* 274 17
+ 123 1420
= 1 1421
refl 302
law 1423
subst 1422 302 304 384 1424
mp 1418 1419 1425
intro 1426
mp 1405 1417 1427
intro 1428
mp 1416 384 1429
intro 1430
gen 1431
mp 307 384 1432
intro 1433
dne 1434
mp 1408 384 1435
intro 1436
gen 1437
mp 310 384 1438
intro 1439
dne 1440
intro 1441
gen 1442
gen 1443
gen 1444
mp 324 1401 1445
intro 1446
= 888 576
imp 1448 80
all 1449
imp 1450 80
imp 1451 80
all 1452
imp 1453 80
+ 401 423
+ 274 425
= 1455 1456
imp 1457 80
all 1458
imp 1459 80
imp 1460 80
all 1461
imp 1462 80
= 1251 576
imp 1464 80
all 1465
imp 1466 80
spec 1461 5 384
spec 1465 1 384
= 1250 1254
+ 1 1251
+ 1 403
= 1471 1472
= 1251 403
imp 1473 1474
* 422 108
+ 401 1476
+ 1 1477
= 1478 13
= 1477 5
imp 1479 1480
all 1481
spec 46 287 384
spec 1482 288 1483
spec 1475 17 1484
= 1 1255
subst 1486 1254 1258 1321 1319
subst 1261 1258 1254 1487 1309
subst 1249 279 1254 1488 384
= 1 1242
subst 1490 276 1329 1376 1374
subst 1253 1329 276 1491 1353
subst 1253 276 1254 1489 1492
mp 1470 1485 1493
mp 289 1469 1494
intro 1495
mp 1467 1468 1496
intro 1497
mp 1463 384 1498
intro 1499
gen 1500
mp 282 384 1501
intro 1502
dne 1503
mp 1454 384 1504
intro 1505
gen 1506
mp 285 384 1507
intro 1508
dne 1509
intro 1510
gen 1511
gen 1512
gen 1513
gen 1514
mp 300 1447 1515
intro 1516
= 303 108
imp 1518 80
all 1519
imp 1520 80
+ 108 142
= 303 1522
imp 1523 80
all 1524
imp 1525 80
= 303 142
imp 1527 80
all 1528
imp 1529 80
= 278 636
imp 1531 80
all 1532
imp 1533 80
= 278 123
imp 1535 80
all 1536
imp 1537 80
imp 1534 1538
imp 871 1539
= 404 18
imp 1541 80
all 1542
imp 1543 80
= 404 17
imp 1545 80
all 1546
imp 1547 80
imp 1544 1548
imp 913 1549
all 1550
spec 259 108 384
spec 1551 17 1552
spec 1540 144 1553
= 144 144
spec 1528 5 384
refl 144
law 1557
mp 1555 1556 1558
intro 1559
mp 1530 1554 1560
= 238 261
spec 1524 1 384
= 301 1
= 1 1522
refl 261
law 1566
subst 1565 261 262 384 1567
+ 0 301
= 1 1569
= 1569 1
+ 0 1183
spec 3 1183 384
= 1569 2
* 1 123
= 303 1575
spec 63 108 384
spec 1576 1 1577
refl 262
law 1579
subst 1574 238 1183 1578 1580
subst 1571 1572 1183 1573 1581
subst 1570 262 1183 1582 1580
subst 1564 1183 262 1583 1578
subst 1564 262 261 1568 1584
mp 1562 1563 1585
intro 1586
mp 1526 1561 1587
mp 1521 384 1588
intro 1589
gen 1590
mp 265 384 1591
intro 1592
dne 1593
mp 242 384 1594
intro 1595
gen 1596
mp 268 384 1597
intro 1598
dne 1599
intro 1600
gen 1601
gen 1602
mp 272 1517 1603
intro 1604
+ 5 17
= 238 1606
imp 1607 80
all 1608
imp 1609 80
= 303 17
imp 1611 80
all 1612
imp 1613 80
= 303 18
imp 1615 80
all 1616
imp 1617 80
imp 1618 867
imp 1614 1619
= 278 17
imp 1621 80
all 1622
imp 1623 80
= 278 18
imp 1625 80
all 1626
imp 1627 80
imp 1628 871
imp 1624 1629
all 1630
spec 254 17 384
spec 1631 1 1632
spec 1620 5 1633
mp 250 1634 384
= 25 42
spec 15 5 384
spec 1636 1 1637
subst 867 8 13 1638 384
mp 1610 1635 1639
intro 1640
intro 1641
gen 1642
gen 1643
gen 1644
mp 260 1605 1645
intro 1646
= 303 333
imp 1648 80
all 1649
= 278 108
imp 1651 80
all 1652
imp 1653 80
+ 1076 1
= 1655 123
imp 1656 80
all 1657
imp 1658 80
= 17 0
= 1 108
refl 17
law 1662
subst 1661 17 0 384 1663
spec 83 123 384
subst 913 0 17 1664 1665
intro 1666
= 109 0
imp 1668 80
all 1669
imp 1670 80
spec 236 17 384
+ 0 123
= 447 1673
imp 1674 80
all 1675
imp 1676 80
+ 0 5
= 1293 1678
imp 1679 80
all 1680
imp 1681 80
= 124 0
imp 1683 80
all 1684
imp 1685 80
imp 1682 1686
+ 851 1
= 1688 18
imp 1689 80
all 1690
imp 1691 80
= 498 17
imp 1693 80
all 1694
imp 1695 80
imp 1692 1696
all 1697
spec 162 17 384
spec 1698 0 1699
spec 1687 108 1700
= 1655 1673
imp 1702 80
all 1703
imp 1704 80
= 447 1076
imp 1706 80
all 1707
imp 1708 80
+ 274 123
= 461 1710
imp 1711 80
all 1712
imp 1713 80
+ 1710 1
= 1715 5
imp 1716 80
all 1717
imp 1718 80
imp 1719 465
imp 1714 1720
+ 0 108
spec 833 333 834
spec 1721 1722 1723
= 277 333
= 446 1
imp 1726 465
spec 106 277 384
spec 1727 333 1728
= 1 1076
spec 1285 17 1286
refl 333
law 1732
subst 1730 333 277 1731 1733
mp 1725 1729 1734
mp 1709 1724 1735
= 124 1673
imp 1737 80
all 1738
imp 1739 80
= 1715 274
imp 1741 80
all 1742
imp 1743 80
imp 502 1719
imp 1744 1745
+ 401 274
+ 1747 1
= 1748 17
imp 1749 80
all 1750
imp 1751 80
= 1748 5
imp 1753 80
all 1754
imp 1755 80
imp 104 1756
imp 1752 1757
all 1758
spec 121 333 384
spec 1759 108 1760
spec 1746 1722 1761
mp 1659 1762 384
= 108 1722
= 123 1
imp 1765 502
spec 106 108 384
spec 1766 1722 1767
= 1 1673
spec 3 108 384
refl 1722
law 1771
subst 1769 1722 108 1770 1772
mp 1764 1768 1773
mp 1740 1763 1774
mp 1705 1736 1775
mp 1677 1701 1776
mp 1671 1672 1777
mp 1660 1667 1778
intro 1779
+ 275 1
= 1781 123
imp 1782 80
all 1783
imp 1784 80
= 1655 275
imp 1786 80
all 1787
imp 1788 80
= 1715 1241
imp 1790 80
all 1791
imp 1792 80
+ 1241 1
= 1794 5
imp 1795 80
all 1796
imp 1797 80
imp 1798 1719
imp 1793 1799
spec 1759 303 1760
spec 1800 108 1801
= 333 303
= 1076 1
imp 1804 1719
spec 106 333 384
spec 1805 303 1806
= 1 275
refl 303
law 1809
subst 1808 303 333 384 1810
mp 1803 1807 1811
mp 1789 1802 1812
+ 1420 1
= 1814 123
imp 1815 80
all 1816
imp 1817 80
= 1781 1420
imp 1819 80
all 1820
imp 1821 80
* 401 108
= 1794 1823
imp 1824 80
all 1825
imp 1826 80
+ 1823 1
= 1828 5
imp 1829 80
all 1830
imp 1831 80
imp 1832 1798
imp 1827 1833
+ 1476 1
= 1835 17
imp 1836 80
all 1837
imp 1838 80
= 1835 5
imp 1840 80
all 1841
imp 1842 80
imp 104 1843
imp 1839 1844
all 1845
spec 121 303 384
spec 1846 301 1847
spec 1834 108 1848
= 522 401
imp 1850 80
all 1851
imp 1852 80
= 1794 402
imp 1854 80
all 1855
imp 1856 80
imp 104 1857
imp 1853 1858
+ 422 1
= 1860 422
imp 1861 80
all 1862
imp 1863 80
* 422 17
+ 1865 1
= 1866 423
imp 1867 80
all 1868
imp 1869 80
imp 104 1870
imp 1864 1871
all 1872
v n8
+ 1874 1
= 1875 108
imp 1876 80
all 1877
imp 1878 80
* 1874 17
+ 1880 1
= 1881 144
imp 1882 80
all 1883
imp 1884 80
imp 104 1885
imp 1879 1886
all 1887
all 1888
spec 153 123 384
spec 1889 123 1890
spec 1873 1 1891
spec 1859 5 1892
spec 88 123 384
mp 850 1893 1894
mp 200 1895 759
mp 1822 1849 1896
= 301 108
= 1420 1
imp 1899 1832
spec 106 301 384
spec 1900 108 1901
mp 1898 1902 384
mp 1818 1897 1903
mp 1785 1813 1904
mp 1659 1780 1905
mp 1654 384 1906
intro 1907
= 404 123
imp 1909 80
all 1910
imp 1911 80
spec 1910 1 384
= 707 1076
+ 1 402
= 1915 1284
= 402 123
imp 1916 1917
+ 1 1865
= 1919 13
= 1865 5
imp 1920 1921
all 1922
spec 46 278 384
spec 1923 108 1924
spec 1918 123 1925
= 888 1
+ 1420 278
+ 1823 402
= 1929 1
* 274 25
* 401 131
= 1932 1
= 1932 404
refl 1931
law 1935
subst 1934 25 5 384 1936
subst 1933 275 1076 384 1937
= 1 1932
* 401 109
+ 1823 404
= 1940 1941
* 422 8
+ 423 425
= 1943 1944
all 1945
spec 71 274 384
spec 1946 17 1947
spec 1942 1 1948
subst 1939 1931 1928 1949 1936
subst 1930 1931 1076 1938 1950
= 888 1915
= 1 1823
refl 1420
law 1954
subst 1953 1420 123 384 1955
refl 707
law 1957
subst 1952 123 1420 1956 1958
subst 1927 1928 1076 1951 1959
mp 1914 1926 1960
mp 1651 1913 1961
intro 1962
mp 1912 384 1963
intro 1964
gen 1965
mp 103 384 1966
intro 1967
dne 1968
mp 1654 384 1969
intro 1970
mp 196 1908 1971
intro 1972
dne 1973
mp 1654 384 1974
intro 1975
gen 1976
mp 1650 384 1977
intro 1978
dne 1979
mp 1614 384 1980
intro 1981
gen 1982
mp 241 384 1983
intro 1984
dne 1985
intro 1986
intro 1987
gen 1988
gen 1989
gen 1990
mp 255 1647 1991
intro 1992
spec 210 1 384
spec 209 0 1994
mp 235 1995 384
spec 93 1 384
mp 93 1996 1997
intro 1998
gen 1999
mp 237 1993 2000
intro 2001
+ 144 1
= 2003 17
imp 2004 80
all 2005
imp 2006 80
= 109 144
imp 2008 80
all 2009
imp 2010 80
= 124 142
imp 2012 80
all 2013
imp 2014 80
= 143 5
imp 2016 80
all 2017
imp 2018 80
imp 2019 789
imp 2015 2020
imp 104 502
imp 1696 2022
all 2023
spec 121 17 384
spec 2024 67 2025
spec 2021 5 2026
= 124 301
imp 2028 80
all 2029
imp 2030 80
imp 216 2031
spec 222 17 384
spec 2032 1 2033
= 0 1
imp 2035 80
imp 2036 216
imp 93 2037
spec 206 0 384
spec 2038 1 2039
mp 93 2040 1997
refl 0
law 2042
subst 187 0 1 384 2043
mp 187 384 2044
intro 2045
mp 2036 2041 2046
mp 216 2034 2047
mp 2011 2027 2048
imp 1175 2019
spec 106 67 384
spec 2050 5 2051
mp 224 2052 384
mp 2007 2049 2053
intro 2054
= 5 0
= 144 238
subst 2057 1 0 384 1195
subst 1175 1169 0 1200 2058
subst 381 67 0 2059 1196
mp 2056 384 2060
intro 2061
mp 188 2055 2062
mp 113 384 2063
intro 2064
gen 2065
mp 226 384 2066
intro 2067
dne 2068
intro 2069
intro 2070
gen 2071
gen 2072
mp 231 2002 2073
intro 2074
* 17 51
+ 2076 1
= 2077 66
imp 2078 80
all 2079
imp 2080 80
= 25 2076
imp 2082 80
all 2083
imp 2084 80
* 108 51
= 109 2086
imp 2087 80
all 2088
imp 2089 80
+ 2086 1
= 2091 5
imp 2092 80
all 2093
imp 2094 80
imp 2095 117
imp 2090 2096
* 5 51
spec 792 2098 793
spec 2097 56 2099
= 5 2098
spec 761 2098 762
= 1 2076
spec 53 5 384
refl 2098
law 2105
subst 2103 2098 5 2104 2106
mp 2101 2102 2107
mp 2085 2100 2108
= 25 17
imp 2110 80
all 2111
imp 2112 80
= 2091 144
imp 2114 80
all 2115
imp 2116 80
imp 216 2117
imp 840 2118
= 143 301
imp 2120 80
all 2121
imp 2122 80
imp 104 2123
imp 493 2124
all 2125
= 1814 144
imp 2127 80
all 2128
imp 2129 80
imp 104 2130
imp 512 2131
all 2132
all 2133
spec 153 5 384
spec 2134 5 2135
spec 2126 51 2136
spec 2119 1 2137
spec 88 5 384
mp 2113 2138 2139
mp 216 2140 384
mp 2081 2109 2141
intro 2142
gen 2143
gen 2144
mp 223 2075 2145
intro 2146
spec 485 1 486
spec 620 5 2148
imp 381 80
imp 2150 469
imp 117 2151
spec 206 5 384
spec 2152 1 2153
mp 104 2154 384
mp 183 2155 384
mp 182 2149 2156
mp 200 2157 384
mp 665 666 2158
intro 2159
dne 2160
intro 2161
intro 2162
gen 2163
gen 2164
mp 211 2147 2165
intro 2166
spec 194 1 384
mp 188 2168 384
= 474 108
imp 2170 80
all 2171
imp 2172 80
spec 2171 1 384
+ 473 5
= 2175 1
= 1 129
refl 131
law 2178
subst 2177 131 17 384 2179
subst 1661 17 131 2180 1663
= 2175 124
= 1 17
refl 5
law 2184
subst 2183 5 189 384 2185
+ 51 472
+ 108 189
+ 123 6
= 1 2189
= 2189 1
+ 108 212
+ 51 5
+ 123 2193
= 2194 1
+ 51 109
+ 51 636
= 2197 212
spec 1285 1 1286
refl 2196
law 2200
subst 2198 109 472 2199 2201
+ 123 212
+ 51 124
= 2203 2204
+ 274 8
+ 5 498
= 2206 2207
all 2208
spec 34 108 384
spec 2209 51 2210
spec 2205 1 2211
subst 2195 2196 2187 2202 2212
= 2189 124
= 6 1
+ 1 51
spec 15 1 384
spec 14 51 2217
+ 5 51
= 1 2219
= 2219 1
+ 1 0
s 2222
s 1085
= 2224 189
add0 1
law 2226
refl 2223
law 2228
subst 2225 2222 1 2227 2229
addS 1 0
law 2231
subst 2221 2223 189 2230 2232
refl 2216
law 2234
subst 2220 2216 189 2233 2235
subst 2215 2216 212 2218 2236
refl 2188
law 2238
subst 2214 189 212 2237 2239
subst 2191 2192 2187 2213 2240
subst 2190 2188 2187 2241 2239
+ 51 108
+ 2243 1
+ 51 123
+ 2245 5
= 2246 1
+ 2245 1
= 2248 2204
+ 2193 1
+ 51 8
= 2250 2251
all 2252
spec 23 51 384
spec 2253 108 2254
spec 2249 1 2255
subst 2247 2196 2187 2202 2256
= 2175 13
= 473 1
+ 108 51
spec 1285 51 1286
+ 123 51
= 1 2262
= 2262 1
s 960
s 1120
= 2266 189
add0 108
law 2268
refl 2265
law 2270
subst 2267 960 108 2269 2271
addS 108 0
law 2273
subst 2264 2265 413 2272 2274
refl 2260
law 2276
subst 2263 2260 413 2275 2277
subst 2259 2260 2243 2261 2278
refl 414
law 2280
subst 2258 413 2243 2279 2281
subst 2176 2244 2187 2257 2282
subst 2176 2187 2188 2242 2283
subst 2182 189 5 2186 2284
subst 2176 131 17 2181 2285
mp 615 2174 2286
intro 2287
mp 2173 384 2288
intro 2289
gen 2290
mp 192 2169 2291
intro 2292
dne 2293
mp 618 384 2294
intro 2295
= 108 109
subst 2297 0 1 963 971
subst 953 25 5 384 2298
mp 37 384 2299
intro 2300
dne 2301
mp 618 384 2302
intro 2303
mp 188 2296 2304
intro 2305
dne 2306
mp 618 384 2307
intro 2308
gen 2309
mp 103 384 2310
intro 2311
dne 2312
intro 2313
intro 2314
gen 2315
gen 2316
mp 207 2167 2317
intro 2318
imp 182 80
= 8 164
imp 2321 80
all 2322
imp 2323 80
imp 2320 2324
all 2325
imp 202 2326
all 2327
imp 93 80
imp 2329 235
all 2330
ind 202
mp 93 384 1997
intro 2333
dne 2334
intro 2335
gen 2336
mp 2331 2332 2337
= 25 413
imp 2339 80
all 2340
imp 2341 80
= 8 473
imp 2343 80
all 2344
imp 2345 80
spec 171 1 384
spec 170 17 2347
imp 789 80
= 8 123
imp 2350 80
all 2351
imp 2352 80
imp 2349 2353
spec 2354 1 384
= 474 6
imp 2356 80
all 2357
imp 2358 80
imp 789 2359
spec 171 17 384
spec 2360 1 2361
mp 117 2362 384
subst 482 189 5 2186 2363
mp 618 384 2364
intro 2365
mp 731 2355 2366
mp 380 2348 2367
subst 2346 189 5 2186 2368
mp 2342 384 2369
intro 2370
gen 2371
mp 192 2169 2372
intro 2373
dne 2374
mp 2324 384 2375
intro 2376
= 8 413
imp 2378 80
all 2379
imp 2380 80
spec 93 6 384
subst 2381 0 1 963 2382
mp 2324 384 2383
intro 2384
mp 188 2377 2385
intro 2386
dne 2387
intro 2388
gen 2389
intro 2390
gen 2391
mp 2328 2338 2392
mp 203 2319 2393
intro 2394
= 189 0
imp 2396 80
= 6 189
imp 2398 80
all 2399
imp 2400 80
imp 2397 2401
imp 194 2402
all 2403
= 0 0
imp 2405 80
= 0 189
imp 2407 80
all 2408
imp 2409 80
imp 2406 2410
ind 194
mp 2405 384 2043
intro 2413
dne 2414
intro 2415
mp 2411 2412 2416
= 189 189
spec 2399 1 384
refl 189
law 2420
mp 2418 2419 2421
intro 2422
intro 2423
intro 2424
gen 2425
mp 2404 2417 2426
mp 195 2395 2427
intro 2428
mp 182 2149 384
spec 106 1 384
spec 105 5 2431
subst 2183 5 1 384 2185
mp 752 2432 2433
mp 200 2430 2434
mp 665 666 2435
intro 2436
intro 2437
gen 2438
gen 2439
mp 186 2429 2440
intro 2441
nz 1
law 2443
+ 5 189
= 2445 1085
+ 1 6
= 2447 2222
= 6 0
imp 2448 2449
+ 1 164
= 2451 13
= 164 5
imp 2452 2453
all 2454
spec 46 189 384
spec 2455 0 2456
spec 2450 5 2457
+ 17 6
= 2459 1
+ 164 5
= 2461 1
subst 2462 5 1085 1091 384
+ 51 13
= 1 2461
+ 51 17
+ 2466 5
= 2467 1
+ 51 18
= 2469 212
refl 2251
law 2471
subst 2470 8 13 1638 2472
+ 2466 1
+ 51 25
= 2474 2475
spec 2253 5 2254
spec 2476 1 2477
subst 2468 2251 2464 2473 2478
= 2461 13
= 164 1
spec 1636 51 1637
+ 17 51
= 1 2483
= 2483 1
s 959
= 2486 189
refl 2224
law 2488
subst 2487 1085 5 1088 2489
addS 5 0
law 2491
subst 2485 2224 6 2490 2492
refl 2219
law 2494
subst 2484 2219 6 2493 2495
subst 2481 2219 2193 2482 2496
refl 7
law 2498
subst 2480 6 2193 2497 2499
subst 2462 2250 2464 2479 2500
subst 2465 7 2464 2501 2499
+ 5 212
+ 17 2193
= 2504 1
+ 17 212
= 2506 2475
+ 108 8
+ 5 109
= 2508 2509
all 2510
spec 34 5 384
spec 2511 51 2512
spec 2507 1 2513
subst 2505 2251 2464 2473 2514
= 2459 25
refl 2445
law 2517
subst 2516 189 212 2237 2518
subst 2460 2503 2464 2515 2519
subst 2460 2464 7 2502 2520
subst 2460 7 1085 2463 2521
mp 2446 2458 2522
mp 2396 2444 2523
mp 80 384 2524
intro 2525
gen 2526
mp 175 384 2527
intro 2528
dne 2529
intro 2530
gen 2531
mp 178 2442 2532
intro 2533
= 414 164
imp 2535 80
all 2536
imp 2537 80
spec 2536 1 384
+ 413 5
= 2540 189
subst 2183 5 25 939 2185
= 2540 1
+ 51 42
s 25
s 131
= 1 2546
= 2546 1
+ 42 51
+ 367 51
= 2550 1
+ 1 2466
= 2503 2251
spec 34 1 384
spec 33 51 2554
spec 2553 17 2555
+ 1 2483
+ 5 2260
= 2558 8
= 109 472
spec 15 17 384
spec 2560 51 2561
refl 2557
law 2563
subst 2559 2483 2466 2562 2564
= 667 2509
spec 23 1 384
spec 22 17 2567
spec 2566 51 2568
subst 2551 2557 2552 2565 2569
subst 2551 2552 2544 2556 2570
s 42
= 1 2550
+ 42 0
s 2574
+ 367 0
s 2576
= 2577 189
add0 42
law 2579
refl 2575
law 2581
subst 2578 2574 42 2580 2582
addS 42 0
law 2584
subst 2551 2575 2572 2583 2585
refl 2549
law 2587
subst 2573 2549 2572 2586 2588
= 2546 189
spec 2560 1 2561
refl 2545
law 2592
subst 2590 25 42 2591 2593
subst 2548 2572 2549 2589 2594
subst 2548 2549 2544 2571 2595
subst 2547 2545 2544 2596 2593
+ 2243 5
= 2598 1
+ 51 131
= 2600 212
refl 2475
law 2602
subst 2601 25 42 2591 2603
= 2244 2196
spec 2253 17 2254
spec 2605 1 2606
subst 2599 2475 2544 2604 2607
= 2540 13
= 413 1
= 1 2260
= 2260 1
= 2265 189
refl 2486
law 2614
subst 2613 959 17 970 2615
addS 17 0
law 2617
subst 2612 2486 164 2616 2618
refl 2483
law 2620
subst 2611 2483 164 2619 2621
subst 2610 2483 2466 2562 2622
refl 165
law 2624
subst 2609 164 2466 2623 2625
subst 2543 2474 2544 2608 2626
subst 2543 2544 2545 2597 2627
subst 2541 25 5 2542 2628
mp 166 2539 2629
intro 2630
mp 2538 384 2631
intro 2632
gen 2633
mp 103 384 2634
intro 2635
dne 2636
intro 2637
gen 2638
gen 2639
mp 172 2534 2640
intro 2641
spec 126 1 384
+ 109 5
= 2644 18
= 1293 109
= 636 108
imp 2646 2647
= 514 8
= 513 5
imp 2649 2650
all 2651
spec 40 109 384
spec 2652 17 2653
spec 2648 5 2654
+ 636 17
= 2656 1
+ 1 367
+ 129 5
= 1 2659
= 2659 1
+ 273 5
= 2662 1
+ 5 472
spec 2511 1 2512
spec 32 108 2665
+ 17 636
= 2667 25
refl 2509
law 2669
subst 2668 109 472 2199 2670
+ 17 124
= 676 2672
= 155 2508
all 2674
spec 23 5 384
spec 2675 108 2676
spec 2673 1 2677
subst 2663 2509 2664 2671 2678
subst 2663 2664 2658 2666 2679
= 2659 13
spec 1285 5 1286
refl 155
law 2683
subst 2681 131 367 2682 2684
subst 2661 667 2658 2680 2685
subst 2660 155 2658 2686 2684
+ 472 5
+ 387 17
= 2689 1
+ 1 131
+ 5 129
= 2692 8
refl 2691
law 2694
subst 2693 131 367 2682 2695
+ 387 1
= 2697 1273
spec 22 108 2567
spec 2698 5 2699
subst 2690 2691 2658 2696 2700
= 2656 42
refl 2644
law 2703
subst 2702 109 472 2199 2704
subst 2657 2688 2658 2701 2705
subst 2657 2658 155 2687 2706
subst 2657 155 18 384 2707
mp 2645 2655 2708
mp 110 2643 2709
intro 2710
mp 128 384 2711
intro 2712
gen 2713
mp 158 384 2714
intro 2715
dne 2716
intro 2717
gen 2718
gen 2719
gen 2720
mp 163 2642 2721
intro 2722
* 274 108
+ 2724 1
= 2725 142
imp 2726 80
all 2727
imp 2728 80
* 401 123
+ 2730 1
= 2731 2724
imp 2732 80
all 2733
imp 2734 80
* 5 108
+ 2736 303
+ 2724 2737
= 2738 142
spec 2733 2737 384
* 17 123
+ 2741 61
+ 2730 2742
= 2743 1183
= 1 274
= 1 527
refl 851
law 2747
subst 2746 851 123 384 2748
refl 123
law 2750
subst 2745 123 851 2749 2751
* 527 5
+ 2741 2753
+ 2730 2754
* 527 1
= 2755 2756
= 1 636
refl 109
law 2759
subst 2758 109 17 384 2760
subst 1661 17 109 2761 1663
= 2755 1
* 108 274
+ 2736 2764
+ 1257 2765
+ 61 2766
* 851 109
* 527 636
= 1 2769
= 2769 1
* 415 472
+ 17 401
* 2773 387
= 2774 1
+ 61 2736
+ 1257 2764
+ 2776 2777
* 5 17
+ 2779 2741
* 123 401
+ 1263 2781
+ 2780 2782
= 2783 1
+ 2736 2777
+ 61 2785
+ 2741 2782
+ 2779 2787
+ 2779 1
= 2788 2789
+ 2741 1268
+ 2741 1
+ 1263 2792
= 2791 2793
+ 2764 8
+ 2764 1
+ 5 2796
= 2795 2797
all 2798
spec 34 2736 384
spec 2799 1257 2800
spec 2794 2764 2801
refl 2786
law 2803
subst 2790 2785 2766 2802 2804
+ 2780 1
+ 2779 2792
= 2806 2807
* 17 108
+ 2809 5
+ 2810 1
+ 2809 8
= 2811 2812
all 2813
spec 23 61 384
spec 2814 2736 2815
spec 2808 2777 2816
subst 2784 2786 2767 2805 2817
* 5 472
* 274 472
+ 2819 2820
* 17 387
* 401 387
+ 2822 2823
= 2824 1
+ 2776 2820
+ 2780 2823
= 2827 2806
= 2823 1
+ 278 2724
+ 402 2730
= 2831 1
+ 1257 2724
+ 1263 2730
= 2834 1268
spec 1303 108 1304
refl 2833
law 2837
subst 2835 2724 2764 2836 2838
+ 1 2730
= 2831 2840
refl 2830
law 2842
subst 2841 278 1257 1305 2843
subst 2832 2833 2777 2839 2844
* 401 8
+ 402 404
= 2846 2847
spec 1946 1 1947
spec 2848 108 2849
subst 2829 2830 2777 2845 2850
refl 2826
law 2852
subst 2828 2820 2777 2851 2853
+ 1 2823
= 2824 2855
= 2822 1
+ 56 2736
+ 66 2741
+ 1 2741
= 2859 2860
= 67 1176
spec 63 5 384
spec 2862 1 2863
refl 2858
law 2865
subst 2861 56 61 2864 2866
* 108 8
+ 144 238
= 2868 2869
all 2870
spec 71 5 384
spec 2871 1 2872
spec 69 108 2873
subst 2857 2858 2776 2867 2874
refl 2821
law 2876
subst 2856 2819 2776 2875 2877
subst 2825 2826 2778 2854 2878
* 2773 1
+ 67 404
= 2880 2881
* 131 1
+ 238 56
= 2883 2884
all 2885
spec 77 5 384
spec 2886 274 2887
spec 2882 472 2888
subst 2775 2821 2778 2879 2889
subst 2775 2778 2767 2818 2890
* 415 109
* 2773 636
= 2893 2880
refl 2892
law 2895
subst 2894 109 472 2199 2896
* 1 636
= 2769 2898
+ 1 401
= 522 2900
spec 15 274 384
spec 2901 5 2902
refl 2768
law 2904
subst 2899 851 415 2903 2905
subst 2771 2892 2772 2897 2906
subst 2771 2772 2767 2891 2907
subst 2770 2768 2767 2908 2905
+ 1257 2736
+ 61 2910
+ 2764 2911
+ 1263 2741
+ 2779 2913
+ 2781 2914
= 2915 1
+ 2764 2910
+ 61 2917
+ 2781 2913
+ 2779 2919
= 2920 2789
= 2919 1
+ 2764 2736
+ 1257 2923
+ 2781 2741
+ 1263 2925
= 2926 1268
+ 2781 1
+ 1 2781
= 2928 2929
spec 15 2764 384
spec 2930 2736 2931
refl 2924
law 2933
subst 2927 2923 2765 2932 2934
+ 2781 1268
+ 1263 2928
= 2936 2937
* 274 422
+ 2939 8
+ 2939 1
+ 5 2941
= 2940 2942
all 2943
spec 34 2764 384
spec 2944 1257 2945
spec 2938 2736 2946
subst 2922 2924 2766 2935 2947
refl 2918
law 2949
subst 2921 2917 2766 2948 2950
+ 2781 2789
+ 2779 2928
= 2952 2953
spec 2944 61 2945
spec 2954 2910 2955
subst 2916 2918 2767 2951 2956
* 851 1
+ 2736 2958
+ 2764 2959
+ 2781 2754
= 2961 2928
= 2754 1
+ 61 1257
+ 2736 2964
+ 2779 1263
+ 2741 2966
= 2967 1
+ 2736 1257
+ 61 2969
+ 2741 1263
+ 2779 2971
= 2972 2789
= 2792 2860
spec 15 2736 384
spec 2974 1257 2975
refl 2970
law 2977
subst 2973 2969 2910 2976 2978
+ 2741 2789
= 2980 2807
spec 2799 61 2800
spec 2981 1257 2982
subst 2968 2970 2911 2979 2983
= 2754 2792
= 2753 1
* 415 1
* 2773 5
= 2988 1
+ 56 278
+ 66 402
= 2991 1
+ 61 278
+ 2779 402
= 2994 2789
refl 2993
law 2996
subst 2995 278 1257 1305 2997
= 2991 1915
refl 2990
law 3000
subst 2999 56 61 2864 3001
subst 2992 2993 2964 2998 3002
spec 2882 1 2888
subst 2989 2990 2964 3003 3004
= 2753 61
refl 2958
law 3007
subst 3006 851 415 2903 3008
subst 2986 2987 2964 3005 3009
refl 2959
law 3011
subst 2985 2958 2964 3010 3012
subst 2963 2965 2911 2984 3013
refl 2960
law 3015
subst 2962 2959 2911 3014 3016
+ 1 2754
= 2755 3018
+ 2724 2959
refl 3020
law 3021
subst 3019 2724 2764 2836 3022
subst 2763 2960 2912 3017 3023
subst 2763 2912 2767 2957 3024
subst 2763 2767 2768 2909 3025
subst 2757 109 17 2762 3026
subst 2744 851 123 2752 3027
mp 2739 2740 3028
intro 3029
mp 2735 384 3030
intro 3031
gen 3032
mp 112 384 3033
intro 3034
dne 3035
mp 2729 384 3036
intro 3037
gen 3038
mp 127 384 3039
intro 3040
dne 3041
intro 3042
intro 3043
gen 3044
gen 3045
gen 3046
gen 3047
mp 154 2723 3048
intro 3049
+ 274 108
+ 3051 1
= 3052 129
imp 3053 80
all 3054
imp 3055 80
+ 401 123
+ 3057 1
= 3058 3051
imp 3059 80
all 3060
imp 3061 80
+ 3051 8
= 3063 129
spec 3060 8 384
+ 3057 18
= 3066 472
= 3066 528
= 3066 1
+ 5 1221
+ 1 3070
+ 851 109
+ 527 636
= 1 3073
= 3073 1
+ 415 472
+ 2773 387
= 3077 1
+ 1 1221
+ 5 3079
spec 32 1221 2665
+ 274 472
+ 5 3082
+ 401 387
+ 17 3084
= 3085 25
= 3084 1
+ 1 3051
+ 5 3057
= 3089 8
spec 2901 108 2902
refl 3088
law 3092
subst 3090 3051 1221 3091 3093
+ 401 8
+ 5 522
= 3095 3096
+ 422 8
+ 5 1860
= 3098 3099
all 3100
spec 34 274 384
spec 3101 1 3102
spec 3097 108 3103
subst 3087 3088 3079 3094 3104
refl 3083
law 3106
subst 3086 3082 3079 3105 3107
+ 2773 1
+ 17 522
= 3109 3110
spec 2675 274 2676
spec 3111 472 3112
subst 3078 3083 3080 3108 3113
subst 3078 3080 3071 3081 3114
+ 415 109
+ 2773 636
= 3117 3109
refl 3116
law 3119
subst 3118 109 472 2199 3120
+ 1 636
= 3073 3122
refl 3072
law 3124
subst 3123 851 415 2903 3125
subst 3075 3116 3076 3121 3126
subst 3075 3076 3071 3115 3127
subst 3074 3072 3071 3128 3125
+ 1221 13
+ 1231 1606
= 3131 1
+ 1 415
+ 108 3133
+ 5 2773
+ 123 3135
= 3136 1
+ 108 415
+ 1 3138
+ 123 2773
+ 5 3140
= 3141 8
+ 123 25
= 3143 2672
spec 2209 5 2210
spec 3144 274 3145
refl 3139
law 3147
subst 3142 3138 3070 3146 3148
spec 2209 1 2210
spec 1274 415 3150
subst 3137 3139 3071 3149 3151
+ 274 13
+ 108 3153
+ 401 1606
+ 123 3155
= 3156 124
= 3155 1
+ 1 851
+ 5 527
= 3160 8
refl 3159
law 3162
subst 3161 851 415 2903 3163
spec 3097 5 3103
subst 3158 3159 3133 3164 3165
refl 3154
law 3167
subst 3157 3153 3133 3166 3168
+ 1231 1
+ 123 522
= 3170 3171
= 1688 2206
all 3173
spec 23 108 384
spec 3174 274 3175
spec 3172 13 3176
subst 3132 3154 3134 3169 3177
subst 3132 3134 3071 3152 3178
+ 1221 8
+ 1231 18
= 3181 3170
refl 3180
law 3183
subst 3182 8 13 1638 3184
+ 1 18
= 3066 3186
refl 3063
law 3188
subst 3187 3051 1221 3091 3189
subst 3069 3180 3130 3185 3190
subst 3069 3130 3071 3179 3191
subst 3069 3071 3072 3129 3192
subst 3068 109 17 2762 3193
subst 3067 851 123 2752 3194
mp 3064 3065 3195
intro 3196
mp 3062 384 3197
intro 3198
gen 3199
mp 112 384 3200
intro 3201
dne 3202
mp 3056 384 3203
intro 3204
gen 3205
mp 127 384 3206
intro 3207
dne 3208
intro 3209
intro 3210
gen 3211
gen 3212
gen 3213
gen 3214
mp 141 3050 3215
intro 3216
= 1272 17
spec 510 8 384
+ 274 18
= 3220 1
= 3220 13
= 1 123
= 1 513
refl 636
law 3225
subst 3224 636 108 384 3226
refl 108
law 3228
subst 3223 108 636 3227 3229
+ 1 387
+ 513 5
= 1 3232
= 3232 1
+ 688 5
= 3235 1
+ 5 1284
spec 32 123 2665
+ 17 851
= 3239 25
spec 1343 1 1344
refl 1273
law 3242
subst 3240 124 1284 3241 3243
+ 17 498
= 689 3245
spec 2675 123 2676
spec 3246 1 3247
subst 3236 1273 3237 3244 3248
subst 3236 3237 3231 3238 3249
= 3232 13
spec 1343 5 1344
refl 1293
law 3253
subst 3251 636 387 3252 3254
subst 3234 2697 3231 3250 3255
subst 3233 1293 3231 3256 3254
+ 123 13
+ 274 1606
= 3259 1
+ 5 513
= 3261 8
refl 3122
law 3263
subst 3262 636 387 3252 3264
all 3097
spec 34 123 384
spec 3266 1 3267
spec 2208 5 3268
subst 3260 3122 3231 3265 3269
= 3220 498
refl 1272
law 3272
subst 3271 8 13 1638 3273
subst 3221 3258 3231 3270 3274
subst 3221 3231 1293 3257 3275
subst 3222 636 108 3230 3276
subst 3221 109 17 2762 3277
mp 3218 3219 3278
intro 3279
mp 512 384 3280
intro 3281
gen 3282
mp 112 384 3283
intro 3284
dne 3285
mp 497 384 3286
intro 3287
gen 3288
mp 112 384 3289
intro 3290
dne 3291
intro 3292
intro 3293
gen 3294
gen 3295
gen 3296
mp 122 3217 3297
intro 3298
= 1085 1
spec 102 0 384
= 959 1
subst 3302 5 1 384 1088
mp 3300 3301 3303
intro 3304
intro 3305
gen 3306
gen 3307
mp 107 3299 3308
intro 3309
= 2216 189
spec 96 51 384
= 1 6
subst 3313 189 212 2237 2421
subst 2221 212 189 3314 2218
mp 3311 3312 3315
intro 3316
gen 3317
mp 99 3310 3318
intro 3319
spec 91 1 384
spec 3 1 384
mp 3 3321 3322
intro 3323
gen 3324
mp 94 3320 3325
intro 3326
= 2222 1
spec 86 0 384
mp 3328 3329 2227
intro 3330
gen 3331
mp 89 3327 3332
intro 3333
* 1 0
= 3335 0
spec 81 0 384
mul0 1
law 3338
mp 3336 3337 3339
intro 3340
gen 3341
mp 84 3334 3342
intro 3343
* 333 5
= 3345 1
* 1 18
* 5 333
= 3348 1
+ 1176 61
+ 2736 2779
= 3351 1
+ 67 61
+ 144 2779
= 3354 2003
spec 63 1 384
spec 62 5 3356
refl 3353
law 3358
subst 3355 61 56 3357 3359
+ 1 2779
= 3351 3361
spec 62 17 3356
refl 3350
law 3364
subst 3362 1176 67 3363 3365
subst 3352 3353 74 3360 3366
* 5 109
+ 2736 56
= 3368 3369
spec 71 1 384
spec 70 17 3371
spec 3370 5 3372
subst 3349 3350 74 3367 3373
* 333 1
* 1 333
= 3375 3376
spec 63 18 384
spec 3377 1 3378
subst 3346 3347 74 3374 3379
gen 3380
gen 3381
gen 3382
mp 78 3344 3383
intro 3384
* 17 2445
* 17 189
+ 66 3387
= 3386 3388
imp 69 3389
all 3390
* 5 2222
* 5 0
+ 56 3393
= 3392 3394
ind 69
* 17 1085
= 3397 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 3401 3402
= 1 1169
mul0 5
law 3405
refl 3393
law 3407
subst 3404 3393 0 3406 3408
refl 3400
law 3410
subst 3403 0 3393 3409 3411
= 1 3401
add0 56
law 3414
subst 3413 3400 56 3415 3411
subst 3399 3400 3394 3412 3416
= 3397 67
refl 3392
law 3419
subst 3418 2222 1 2227 3420
subst 3398 56 3394 3417 3421
mp 3395 3396 3422
* 108 2459
= 3424 1
* 17 9
s 18
* 108 3427
= 3428 1
+ 65 17
* 108 18
+ 3431 108
= 3432 1
+ 68 17
* 108 17
+ 3435 144
+ 3436 108
= 3437 1
+ 67 17
+ 66 3439
+ 144 108
+ 3435 3441
+ 3435 1
= 3442 3443
* 108 6
= 1 3445
mulS 17 1
law 3447
refl 3387
law 3449
subst 3446 3387 3439 3448 3450
refl 3440
law 3452
subst 3444 3439 3387 3451 3453
+ 3436 1
+ 3435 2003
= 3455 3456
* 123 108
+ 3458 5
+ 3459 1
+ 3458 8
= 3460 3461
all 3462
spec 23 66 384
spec 3463 67 3464
spec 3457 17 3465
subst 3438 3440 3388 3454 3466
= 3432 472
refl 3430
law 3469
subst 3468 65 68 384 3470
subst 3433 3434 3388 3467 3471
mulS 17 8
law 3473
subst 3429 3430 3388 3472 3474
= 3424 238
addS 5 1
law 3477
refl 3386
law 3479
subst 3476 2445 9 3478 3480
subst 3425 3426 3388 3475 3481
intro 3482
gen 3483
mp 3391 3423 3484
gen 3485
gen 3486
mp 72 3385 3487
intro 3488
* 5 189
* 189 5
= 3490 3491
imp 62 3492
all 3493
= 3335 48
ind 62
= 3393 1
* 0 5
= 1 3498
spec 49 1 384
refl 48
law 3501
subst 3499 48 0 3500 3502
subst 3497 0 48 3503 3339
mp 3495 3496 3504
* 17 6
= 3506 1
+ 56 5
+ 66 17
= 3509 1
+ 61 5
* 6 17
= 1 3512
spec 59 1 384
spec 58 5 3514
refl 3491
law 3516
subst 3513 3491 3511 3515 3517
= 3509 42
refl 3508
law 3520
subst 3519 56 61 384 3521
subst 3510 3511 3491 3518 3522
mulS 5 1
law 3524
subst 3507 3508 3491 3523 3525
intro 3526
gen 3527
mp 3494 3505 3528
gen 3529
mp 64 3489 3530
intro 3531
* 6 189
+ 3490 189
= 3533 3534
imp 58 3535
all 3536
* 189 0
+ 3335 0
= 3538 3539
ind 58
* 6 0
= 3542 1
+ 3393 0
= 1 3544
add0 3335
law 3546
refl 3539
law 3548
subst 3545 3539 3335 3547 3549
= 1 3393
refl 3335
law 3552
subst 3551 3335 0 3339 3553
subst 2035 3335 3539 3550 3554
mul0 189
law 3556
subst 3543 0 3539 3555 3557
mp 3540 3541 3558
* 164 6
= 3560 1
+ 55 6
* 164 5
+ 3563 164
= 3564 1
+ 57 6
+ 66 5
+ 3567 164
= 3568 1
+ 57 5
s 3570
+ 3567 17
s 3572
= 3573 1
+ 3508 1
s 3575
+ 3509 5
s 3577
= 3578 1
+ 3508 189
+ 3509 6
= 3581 2447
= 1 3506
refl 3490
law 3584
subst 3583 3490 3508 3525 3585
refl 3580
law 3587
subst 3582 3508 3490 3586 3588
= 1 3581
addS 3508 1
law 3591
subst 3590 3580 3576 3592 3588
subst 3579 3580 3534 3589 3593
= 3573 189
+ 3567 1
+ 3402 5
= 3596 3597
+ 3435 5
+ 3599 1
+ 3443 5
= 3600 3601
all 3602
spec 29 56 384
spec 3603 1 3604
spec 3598 5 3605
refl 3571
law 3607
subst 3595 3570 3575 3606 3608
subst 3574 3576 3534 3594 3609
addS 57 5
law 3611
subst 3569 3571 3534 3610 3612
= 3564 2451
refl 3562
law 3615
subst 3614 55 57 384 3616
subst 3565 3566 3534 3613 3617
mulS 6 1
law 3619
subst 3561 3562 3534 3618 3620
intro 3621
gen 3622
mp 3537 3559 3623
gen 3624
mp 60 3532 3625
intro 3626
= 2098 1
+ 3335 1
+ 3393 5
= 3630 1
= 3630 13
refl 3629
law 3633
subst 3632 3335 0 3339 3634
subst 3631 2 1 3322 3635
mulS 1 0
law 3637
subst 3628 3629 1 3636 3638
gen 3639
mp 54 3627 3640
intro 3641
* 0 189
= 3643 0
imp 49 3644
all 3645
* 0 0
= 3647 0
ind 49
mul0 0
law 3650
mp 3648 3649 3651
* 0 6
= 3653 1
+ 48 0
+ 3498 0
= 3656 1
add0 48
law 3658
subst 3657 48 0 384 3659
mulS 0 1
law 3661
subst 3654 3655 0 3660 3662
intro 3663
gen 3664
mp 3646 3652 3665
mp 50 3642 3666
intro 3667
= 109 25
= 108 17
imp 3669 3670
= 124 8
= 123 5
imp 3672 3673
all 3674
spec 40 17 384
spec 3675 5 3676
spec 3671 1 3677
= 367 1
spec 14 5 2217
subst 3679 13 8 3680 384
subst 946 42 8 3681 2591
mp 36 3678 3682
intro 3683
gen 3684
gen 3685
gen 3686
mp 47 3668 3687
intro 3688
+ 17 189
= 3690 2445
imp 3691 37
imp 38 3692
all 3693
= 1085 2222
imp 3695 100
ind 38
subst 3302 2222 1 2227 384
subst 381 1085 1 3698 1091
intro 3699
mp 3696 3697 3700
= 2545 9
inj 25 8
law 3703
+ 108 6
= 3705 1
subst 3706 2445 9 3478 384
= 1 3705
addS 17 1
law 3709
refl 3690
law 3711
subst 3708 3690 2545 3710 3712
subst 2548 3690 9 3707 3713
mp 3702 3704 3714
mp 36 384 3715
intro 3716
intro 3717
gen 3718
mp 3694 3701 3719
gen 3720
gen 3721
mp 41 3689 3722
intro 3723
+ 108 18
= 3725 1
+ 333 5
= 3727 1
+ 1606 1
+ 17 109
= 350 3730
spec 2675 17 2676
spec 3731 1 3732
= 3727 13
spec 2560 5 2561
refl 19
law 3736
subst 3734 18 1606 3735 3737
subst 3728 3729 31 3733 3738
= 1 3727
+ 333 1
+ 108 25
= 3741 3742
spec 1295 5 1296
spec 3743 1 3744
subst 3740 19 20 3745 3737
subst 3726 19 31 3739 3746
gen 3747
gen 3748
gen 3749
mp 35 3724 3750
intro 3751
+ 17 13
+ 131 17
= 1 3754
spec 1295 1 1296
spec 2674 5 3756
refl 26
law 3758
subst 3755 26 3753 3757 3759
= 3725 109
refl 20
law 3762
subst 3761 8 13 1638 3763
subst 3726 3753 26 3760 3764
subst 3728 20 26 3765 3745
gen 3766
gen 3767
gen 3768
mp 30 3752 3769
intro 3770
+ 18 189
+ 17 2445
= 3772 3773
imp 21 3774
all 3775
+ 8 0
+ 5 2222
= 3777 3778
ind 21
+ 18 0
= 3781 1
= 18 25
= 1 1085
refl 2222
law 3785
subst 3784 2222 1 2227 3786
subst 3783 1 2222 3787 1093
add0 8
law 3789
subst 3782 8 3778 3788 3790
mp 3779 3780 3791
+ 333 6
= 3793 1
s 19
s 3727
= 3796 1
s 20
s 3725
= 3799 1
+ 17 9
+ 108 3427
= 3802 109
= 1 2459
subst 3804 2445 9 3478 2518
refl 3801
law 3806
subst 3803 9 2445 3805 3807
= 1 3802
addS 17 8
law 3810
subst 3809 3801 3798 3811 3807
subst 3800 3801 3773 3808 3812
= 3796 189
refl 3795
law 3815
subst 3814 19 20 384 3816
subst 3797 3798 3773 3813 3817
addS 18 1
law 3819
subst 3794 3795 3773 3818 3820
intro 3821
gen 3822
mp 3776 3792 3823
gen 3824
gen 3825
mp 24 3771 3826
intro 3827
+ 189 5
= 2445 3829
imp 14 3830
all 3831
= 2222 2
ind 14
= 1 1678
refl 2
law 3836
subst 3835 2 1 3322 3837
subst 3300 1 2 3838 2227
mp 3833 3834 3839
= 3427 1
s 13
+ 6 17
= 1 3843
spec 11 1 384
spec 10 5 3845
refl 3829
law 3847
subst 3844 3829 3842 3846 3848
= 3427 189
refl 9
law 3851
subst 3850 8 13 384 3852
subst 3841 3842 3829 3849 3853
subst 2460 9 3829 3854 3478
intro 3855
gen 3856
mp 3832 3840 3857
gen 3858
mp 16 3828 3859
intro 3860
+ 6 189
s 2445
= 3862 3863
imp 10 3864
all 3865
+ 189 0
= 3867 2223
ind 10
+ 6 0
= 3870 1
subst 2398 1 2222 3787 2421
add0 189
law 3873
subst 3871 189 2223 3872 3874
mp 3868 3869 3875
+ 164 6
= 3877 1
s 7
s 2461
= 3880 1
s 9
s 3427
= 3883 189
refl 3882
law 3885
subst 3884 9 2445 3805 3886
= 3880 189
refl 3879
law 3889
subst 3888 7 9 384 3890
subst 3881 3882 3863 3887 3891
addS 6 1
law 3893
subst 3878 3879 3863 3892 3894
intro 3895
gen 3896
mp 3866 3876 3897
gen 3898
mp 12 3861 3899
intro 3900
+ 0 189
= 3902 189
imp 3 3903
all 3904
+ 0 0
= 3906 0
ind 3
add0 0
law 3909
mp 3907 3908 3910
+ 0 6
= 3912 1
s 2
s 1678
= 3915 189
refl 3914
law 3917
subst 3916 2 1 384 3918
addS 0 1
law 3920
subst 3913 3914 189 3919 3921
intro 3922
gen 3923
mp 3905 3911 3924
mp 4 3901 3925"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 8 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n1 + n0)) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n1 + n0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (n0 * n4)) = (n3 + (n0 * n5))) → False)) → False) → False)) → False) → (n2 = n3)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n2)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n1 + n0))) → ((∃ n4 : Nat, ((n1 + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n1 + n0))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (n0 * n4)) = (n3 + (n0 * n5))))) → (n2 = n3)))))))))) :=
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
