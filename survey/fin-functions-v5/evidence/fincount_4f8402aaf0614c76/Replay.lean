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
v n5
s 82
= 3 83
imp 84 10
all 85
imp 86 10
v n12
* 1 88
s 89
= 25 90
imp 91 10
all 92
imp 93 10
v n13
* 2 90
+ 96 14
= 95 97
imp 98 10
all 99
imp 100 10
imp 101 10
imp 94 102
imp 103 10
v n10
* 1 105
s 106
= 32 107
imp 108 10
all 109
imp 110 10
v n11
* 2 107
+ 113 6
= 112 114
imp 115 10
all 116
imp 117 10
imp 118 10
imp 111 119
imp 120 10
+ 6 14
s 122
+ 123 2
s 1
* 125 105
s 126
= 124 127
imp 128 10
all 129
imp 130 10
* 2 127
+ 132 122
= 112 133
imp 134 10
all 135
imp 136 10
imp 137 10
imp 131 138
imp 139 10
imp 121 140
imp 104 141
imp 87 142
all 143
all 144
all 145
= 3 82
imp 147 10
all 148
imp 149 10
* 1 40
s 151
= 25 152
imp 153 10
all 154
imp 155 10
v n9
* 2 152
+ 158 14
= 157 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 156 164
imp 165 10
* 1 26
s 167
= 32 168
imp 169 10
all 170
imp 171 10
* 2 168
+ 173 6
= 33 174
imp 175 10
all 176
imp 177 10
imp 178 10
imp 172 179
imp 180 10
* 125 26
s 182
= 124 183
imp 184 10
all 185
imp 186 10
* 2 183
+ 188 122
= 33 189
imp 190 10
all 191
imp 192 10
imp 193 10
imp 187 194
imp 195 10
imp 181 196
imp 166 197
imp 150 198
all 199
all 200
all 201
z
s 203
+ 204 2
* 204 33
s 206
= 205 207
imp 208 10
all 209
imp 210 10
* 2 207
+ 212 203
= 40 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 211 218
imp 219 10
* 204 0
s 221
= 205 222
imp 223 10
all 224
imp 225 10
* 2 222
+ 227 203
= 4 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 226 233
imp 234 10
* 204 157
s 236
= 32 237
imp 238 10
all 239
imp 240 10
* 2 237
+ 242 6
= 105 243
imp 244 10
all 245
imp 246 10
imp 247 10
imp 241 248
imp 249 10
= 25 4
imp 251 10
all 252
imp 253 10
s 24
* 255 112
s 256
= 32 257
imp 258 10
all 259
imp 260 10
* 2 257
+ 262 6
= 88 263
imp 264 10
all 265
imp 266 10
imp 267 10
imp 261 268
imp 269 10
imp 49 270
imp 254 271
all 272
all 273
+ 0 2
= 275 82
imp 276 10
all 277
imp 278 10
= 25 168
imp 280 10
all 281
imp 282 10
+ 173 14
= 33 284
imp 285 10
all 286
imp 287 10
imp 288 10
imp 283 289
imp 290 10
= 32 127
imp 292 10
all 293
imp 294 10
+ 132 6
= 112 296
imp 297 10
all 298
imp 299 10
imp 300 10
imp 295 301
imp 302 10
+ 0 6
= 2 304
imp 303 305
imp 291 306
imp 279 307
all 308
all 309
all 310
imp 274 311
imp 250 312
imp 235 313
imp 220 314
imp 202 315
imp 146 316
all 317
all 318
all 319
all 320
all 321
all 322
all 323
all 324
all 325
all 326
imp 327 10
imp 81 328
imp 329 10"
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
= 665 563
imp 717 89
all 718
imp 719 89
v n12
* 283 721
s 722
= 169 723
imp 724 89
all 725
imp 726 89
v n13
* 1 723
+ 729 17
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
v n10
* 283 738
s 739
= 7 740
imp 741 89
all 742
imp 743 89
v n11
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
= 665 364
imp 780 89
all 781
imp 782 89
* 283 690
s 784
= 169 785
imp 786 89
all 787
imp 788 89
v n9
* 1 785
+ 791 17
= 790 792
imp 793 89
all 794
imp 795 89
imp 796 89
imp 789 797
imp 798 89
* 283 512
s 800
= 7 801
imp 802 89
all 803
imp 804 89
* 1 801
+ 806 5
= 519 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 805 812
imp 813 89
* 758 512
s 815
= 757 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 755
= 519 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
imp 814 829
imp 799 830
imp 783 831
all 832
all 833
all 834
* 51 519
s 836
= 216 837
imp 838 89
all 839
imp 840 89
* 1 837
+ 842 0
= 690 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 841 848
imp 849 89
* 51 112
s 851
= 216 852
imp 853 89
all 854
imp 855 89
* 1 852
+ 857 0
= 127 858
imp 859 89
all 860
imp 861 89
imp 862 89
imp 856 863
imp 864 89
* 51 790
s 866
= 7 867
imp 868 89
all 869
imp 870 89
* 1 867
+ 872 5
= 738 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 871 878
imp 879 89
= 169 127
imp 881 89
all 882
imp 883 89
s 168
* 885 745
s 886
= 7 887
imp 888 89
all 889
imp 890 89
* 1 887
+ 892 5
= 721 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 891 898
imp 899 89
imp 699 900
imp 884 901
all 902
all 903
= 113 364
imp 905 89
all 906
imp 907 89
= 169 801
imp 909 89
all 910
imp 911 89
+ 806 17
= 519 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 912 918
imp 919 89
= 7 760
imp 921 89
all 922
imp 923 89
+ 765 5
= 745 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
= 1 135
imp 932 933
imp 920 934
imp 908 935
all 936
all 937
all 938
imp 904 939
imp 880 940
imp 865 941
imp 850 942
imp 835 943
imp 779 944
all 945
all 946
all 947
all 948
all 949
all 950
all 951
all 952
all 953
all 954
hyp
mp 716 956 956
= 169 816
imp 958 89
all 959
imp 960 89
+ 821 17
= 519 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 961 967
imp 968 89
s 758
* 970 738
s 971
= 7 972
imp 973 89
all 974
imp 975 89
* 1 972
+ 977 5
= 745 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 976 983
imp 984 89
imp 985 933
imp 969 986
imp 783 987
all 988
all 989
imp 938 990
all 991
= 2 127
imp 993 89
all 994
imp 995 89
* 51 364
s 997
= 169 998
imp 999 89
all 1000
imp 1001 89
* 1 998
+ 1003 17
= 512 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
s 51
* 1012 790
s 1013
= 7 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 5
= 738 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
= 1 18
imp 1027 1028
imp 1011 1029
imp 996 1030
all 1031
all 1032
ind 938
= 5 0
+ 0 17
= 1 1036
= 5 113
= 1 17
refl 5
law 1040
subst 1039 5 0 956 1041
+ 112 0
= 1 1043
= 1 5
refl 1
law 1046
subst 1045 1 1036 956 1047
+ 0 112
= 1049 1
+ 17 0
add0 17
law 1052
refl 1051
law 1054
subst 1044 1051 17 1053 1055
spec 3 17 956
subst 1050 17 1051 1056 1057
subst 1044 1036 1 1048 1058
subst 1038 0 5 1042 1059
intro 1060
s 1049
+ 1062 1
= 1063 1014
imp 1064 89
all 1065
imp 1066 89
+ 1019 1049
= 738 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1067 1073
imp 1074 89
* 1012 738
s 1076
= 169 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 17
= 745 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
= 7 1077
imp 1091 89
all 1092
imp 1093 89
+ 1082 5
= 745 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 1102 104
imp 1090 1103
* 1012 745
s 1105
= 169 1106
imp 1107 89
all 1108
imp 1109 89
* 1 1106
+ 1111 17
= 721 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1110 1117
imp 1118 89
= 7 1106
imp 1120 89
all 1121
imp 1122 89
+ 1111 5
= 721 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1123 1129
imp 1130 89
imp 1131 104
imp 1119 1132
all 1133
= 7 723
imp 1135 89
all 1136
imp 1137 89
+ 729 5
= 728 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 1146 104
imp 737 1147
all 1148
all 1149
v n14
= 1151 462
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 460 1156
imp 1157 89
= 1151 617
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 616 1163
imp 1164 89
imp 1165 104
imp 1158 1166
all 1167
all 1168
all 1169
spec 630 790 956
spec 1170 690 1171
spec 1150 51 1172
spec 1134 1 1173
spec 1104 1036 1174
mp 1027 1175 956
= 216 867
imp 1177 89
all 1178
imp 1179 89
+ 872 0
= 738 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1180 1186
imp 1187 89
* 51 745
s 1189
= 665 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 112
= 721 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
= 216 561
imp 1204 89
all 1205
imp 1206 89
= 216 563
imp 1208 89
all 1209
imp 1210 89
* 51 721
s 1212
= 562 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 127
= 728 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
* 51 738
s 1227
= 7 1228
imp 1229 89
all 1230
imp 1231 89
* 1 1228
+ 1233 5
= 745 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1232 1239
imp 1240 89
+ 5 127
s 1242
+ 1243 1
= 1244 1077
imp 1245 89
all 1246
imp 1247 89
+ 1082 1242
= 745 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1241 1256
imp 1226 1257
imp 1211 1258
s 512
= 216 1260
imp 1261 89
all 1262
imp 1263 89
* 51 728
s 1265
= 169 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 17
= 1151 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
= 7 1190
imp 1280 89
all 1281
imp 1282 89
+ 1195 5
= 721 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1283 1289
imp 1290 89
= 757 1106
imp 1292 89
all 1293
imp 1294 89
+ 1111 755
= 721 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
imp 1291 1303
imp 1279 1304
imp 1264 1305
all 1306
s 519
= 665 1308
imp 1309 89
all 1310
imp 1311 89
* 283 1151
s 1313
= 169 1314
imp 1315 89
all 1316
imp 1317 89
v n15
* 1 1314
+ 1320 17
= 1319 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1318 1326
imp 1327 89
* 758 721
s 1329
= 757 1330
imp 1331 89
all 1332
imp 1333 89
* 1 1330
+ 1335 755
= 728 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1334 1341
imp 1342 89
imp 1146 1343
imp 1328 1344
imp 1312 1345
all 1346
all 1347
spec 1348 0 956
spec 1307 17 1349
spec 1259 0 1350
= 216 51
imp 1352 89
all 1353
imp 1354 89
imp 229 229
imp 1355 1356
imp 108 229
imp 225 1358
all 1359
spec 125 51 956
spec 1360 51 1361
spec 1357 283 1362
spec 92 51 956
mp 1355 1363 1364
imp 97 220
spec 175 0 956
spec 1366 112 1367
spec 97 112 956
mp 996 1368 1369
mp 1207 1365 1370
mp 1207 1351 1371
mp 1203 1372 956
mp 1188 1373 956
mp 1075 1176 1374
mp 1037 1061 1375
intro 1376
= 216 998
imp 1378 89
all 1379
imp 1380 89
+ 1003 0
= 512 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1381 1387
imp 1388 89
* 51 512
s 1390
= 665 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 112
= 519 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
= 7 1391
imp 1405 89
all 1406
imp 1407 89
+ 1396 5
= 519 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1408 1414
imp 1415 89
= 17 1
imp 1416 1417
imp 1404 1418
= 169 837
imp 1420 89
all 1421
imp 1422 89
+ 842 17
= 690 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1423 1429
imp 1430 89
= 7 837
imp 1432 89
all 1433
imp 1434 89
+ 842 5
= 690 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
imp 1443 104
imp 1431 1444
all 1445
= 7 785
imp 1447 89
all 1448
imp 1449 89
+ 791 5
= 790 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1450 1456
imp 1457 89
imp 1458 104
imp 799 1459
all 1460
all 1461
= 738 462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 460 1467
imp 1468 89
= 738 617
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 616 1474
imp 1475 89
imp 1476 104
imp 1469 1477
all 1478
all 1479
all 1480
spec 630 364 956
spec 1481 127 1482
spec 1462 0 1483
spec 1446 5 1484
spec 1419 0 1485
mp 1011 1486 956
mp 1389 1487 956
mp 1035 1377 1488
intro 1489
intro 1490
intro 1491
gen 1492
gen 1493
mp 1033 1034 1494
* 561 790
s 1496
= 7 1497
imp 1498 89
all 1499
imp 1500 89
* 1 1497
+ 1502 5
= 738 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1501 1508
imp 1509 89
imp 1510 89
all 1511
* 168 738
s 1513
= 7 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 5
= 745 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
= 721 318
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 307 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
all 1540
spec 335 690 956
spec 1541 519 1542
spec 1530 17 1543
= 5 133
* 563 690
s 1546
= 7 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 5
= 790 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
imp 1560 89
all 1561
* 168 790
s 1563
= 7 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 5
= 738 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
= 745 318
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 307 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
all 1590
spec 335 519 956
spec 1591 512 1592
spec 1580 112 1593
+ 364 112
= 17 1595
s 1260
* 1597 728
s 1598
= 7 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 5
= 1151 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
all 1613
* 168 1151
s 1615
= 7 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 5
= 1319 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
v n16
= 1633 318
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 307 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
all 1643
spec 335 721 956
spec 1644 745 1645
spec 1632 561 1646
+ 512 127
= 112 1648
+ 512 5
= 1 1650
= 127 755
= 112 42
+ 519 1
= 127 1654
= 1 364
refl 127
law 1657
subst 1656 127 755 956 1658
+ 17 112
+ 519 1660
= 1 1661
= 1 127
refl 112
law 1664
subst 1663 112 42 956 1665
+ 1 112
= 1667 1661
subst 1045 1 1650 956 1047
+ 519 17
+ 1670 112
= 1671 1
+ 17 512
+ 5 1673
+ 512 755
= 1661 1
+ 512 17
+ 5 1677
+ 519 112
+ 17 1679
= 1680 25
+ 1 519
= 1654 1682
spec 15 512 956
spec 1683 17 1684
refl 1678
law 1686
subst 1681 1677 1673 1685 1687
+ 519 25
+ 17 1654
= 1689 1690
+ 690 8
+ 690 1
+ 5 1693
= 1692 1694
all 1695
spec 34 512 956
spec 1696 5 1697
spec 1691 17 1698
subst 1676 1678 1674 1688 1699
refl 1675
law 1701
subst 1662 1675 1674 1700 1702
+ 5 512
+ 1704 17
+ 17 519
+ 1706 112
= 1707 1
+ 1706 1
= 1709 1690
+ 112 8
= 159 1711
all 1712
spec 23 5 956
spec 1713 512 1714
spec 1710 17 1715
subst 1708 1678 1674 1688 1716
= 1671 1667
spec 1683 5 1684
+ 1650 17
refl 1720
law 1721
subst 1718 1650 1704 1719 1722
subst 1672 1705 1674 1717 1723
subst 1672 1674 1675 1703 1724
subst 1668 1650 1 1669 1725
subst 1662 42 112 1666 1726
subst 1655 755 127 1659 1727
intro 1728
+ 5 112
s 1730
+ 1731 1
s 1597
* 1733 728
s 1734
= 1732 1735
imp 1736 89
all 1737
imp 1738 89
* 1 1735
+ 1740 1730
= 1151 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1739 1746
imp 1747 89
= 562 1735
imp 1749 89
all 1750
imp 1751 89
+ 1740 127
= 1151 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1752 1758
imp 1759 89
+ 563 1
s 1308
s 1762
* 1763 1151
s 1764
= 1761 1765
imp 1766 89
all 1767
imp 1768 89
* 1 1765
+ 1770 364
= 1319 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1769 1776
imp 1777 89
= 7 1765
imp 1779 89
all 1780
imp 1781 89
+ 1770 5
= 1319 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1782 1788
imp 1789 89
= 127 1
imp 1790 1791
imp 1778 1792
s 690
s 1794
s 1795
* 1796 1319
s 1797
= 169 1798
imp 1799 89
all 1800
imp 1801 89
* 1 1798
+ 1803 17
= 1633 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1802 1809
imp 1810 89
= 7 1798
imp 1812 89
all 1813
imp 1814 89
+ 1803 5
= 1633 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1815 1821
imp 1822 89
imp 1823 104
imp 1811 1824
all 1825
* 283 1633
s 1827
= 169 1828
imp 1829 89
all 1830
imp 1831 89
v n17
* 1 1828
+ 1834 17
= 1833 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1832 1840
imp 1841 89
= 7 1828
imp 1843 89
all 1844
imp 1845 89
+ 1834 5
= 1833 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1846 1852
imp 1853 89
imp 1854 104
imp 1842 1855
all 1856
all 1857
s 563
v n18
= 1860 462
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 460 1865
imp 1866 89
= 1860 617
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 616 1872
imp 1873 89
imp 1874 104
imp 1867 1875
all 1876
all 1877
all 1878
spec 630 728 956
spec 1879 721 1880
spec 1858 1859 1881
spec 1826 112 1882
spec 1793 42 1883
mp 1760 1884 956
* 1597 1319
s 1886
= 665 1887
imp 1888 89
all 1889
imp 1890 89
* 1 1887
+ 1892 112
= 1633 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1891 1898
imp 1899 89
+ 1597 1
= 1901 1794
imp 1902 89
all 1903
imp 1904 89
+ 1762 1
s 790
= 1906 1907
imp 1908 89
all 1909
imp 1910 89
* 1762 1633
s 1912
= 562 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 1833 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
* 1762 1151
s 1927
= 7 1928
imp 1929 89
all 1930
imp 1931 89
* 1 1928
+ 1933 5
= 1319 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1932 1939
imp 1940 89
= 1244 1765
imp 1942 89
all 1943
imp 1944 89
+ 1770 1242
= 1319 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1945 1951
imp 1952 89
imp 1941 1953
imp 1926 1954
imp 1911 1955
+ 1795 1
s 738
= 1957 1958
imp 1959 89
all 1960
imp 1961 89
* 1795 1833
s 1963
= 169 1964
imp 1965 89
all 1966
imp 1967 89
* 1 1964
+ 1969 17
= 1860 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1968 1975
imp 1976 89
* 1795 1319
s 1978
= 7 1979
imp 1980 89
all 1981
imp 1982 89
* 1 1979
+ 1984 5
= 1633 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1983 1990
imp 1991 89
= 757 1798
imp 1993 89
all 1994
imp 1995 89
+ 1803 755
= 1633 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1996 2002
imp 2003 89
imp 1992 2004
imp 1977 2005
imp 1962 2006
all 2007
s 745
= 665 2009
imp 2010 89
all 2011
imp 2012 89
* 283 1860
s 2014
= 169 2015
imp 2016 89
all 2017
imp 2018 89
v n19
* 1 2015
+ 2021 17
= 2020 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2019 2027
imp 2028 89
* 758 1633
s 2030
= 757 2031
imp 2032 89
all 2033
imp 2034 89
* 1 2031
+ 2036 755
= 1833 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2035 2042
imp 2043 89
imp 1854 2044
imp 2029 2045
imp 2013 2046
all 2047
all 2048
spec 2049 563 956
spec 2008 17 2050
spec 1956 1 2051
+ 1260 1
= 2053 690
imp 2054 89
all 2055
imp 2056 89
+ 1308 1
= 2058 5
imp 2059 89
all 2060
imp 2061 89
= 1906 6
imp 2063 89
all 2064
imp 2065 89
imp 2062 2066
spec 175 563 956
spec 2067 519 2068
mp 2057 2069 956
mp 1905 2052 2070
* 1260 745
s 2072
= 665 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 112
= 721 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
= 2058 790
imp 2087 89
all 2088
imp 2089 89
* 1308 721
s 2091
= 7 2092
imp 2093 89
all 2094
imp 2095 89
* 1 2092
+ 2097 5
= 728 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2096 2103
imp 2104 89
= 7 1913
imp 2106 89
all 2107
imp 2108 89
+ 1918 5
= 1833 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2105 2117
imp 2090 2118
= 169 738
imp 2120 89
all 2121
imp 2122 89
* 168 728
s 2124
= 7 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 5
= 1151 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
* 885 1833
s 2139
= 7 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 5
= 1860 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
imp 2138 2153
imp 2123 2154
all 2155
spec 2156 364 956
spec 2119 17 2157
mp 2057 2158 956
mp 2086 2159 956
mp 1900 2071 2160
mp 1612 2161 956
mp 1748 1885 2162
mp 1653 1729 2163
intro 2164
s 1660
+ 2166 1
* 1597 790
s 2168
= 2167 2169
imp 2170 89
all 2171
imp 2172 89
* 1 2169
+ 2174 1660
= 738 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
= 1761 2169
imp 2183 89
all 2184
imp 2185 89
+ 2174 364
= 738 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2186 2192
imp 2193 89
* 1762 738
s 2195
= 2053 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 512
= 745 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
= 7 2196
imp 2210 89
all 2211
imp 2212 89
+ 2201 5
= 745 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2213 2219
imp 2220 89
= 364 1
imp 2221 2222
imp 2209 2223
* 1795 745
s 2225
= 169 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 17
= 721 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
= 7 2226
imp 2240 89
all 2241
imp 2242 89
+ 2231 5
= 721 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
imp 2251 104
imp 2239 2252
all 2253
spec 1150 563 1172
spec 2254 127 2255
spec 2224 755 2256
mp 2194 2257 956
* 1260 790
s 2259
= 169 2260
imp 2261 89
all 2262
imp 2263 89
* 1 2260
+ 2265 17
= 738 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2264 2271
imp 2272 89
= 562 2092
imp 2274 89
all 2275
imp 2276 89
+ 2097 127
= 728 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2277 2283
imp 2284 89
* 1308 738
s 2286
= 7 2287
imp 2288 89
all 2289
imp 2290 89
* 1 2287
+ 2292 5
= 745 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2291 2298
imp 2299 89
= 1244 2196
imp 2301 89
all 2302
imp 2303 89
+ 2201 1242
= 745 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2304 2310
imp 2311 89
imp 2300 2312
imp 2285 2313
imp 2090 2314
+ 1794 1
= 2316 738
imp 2317 89
all 2318
imp 2319 89
* 1794 728
s 2321
= 169 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 17
= 1151 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
* 1794 745
s 2336
= 7 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 5
= 721 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
= 757 2226
imp 2351 89
all 2352
imp 2353 89
+ 2231 755
= 721 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
imp 2350 2362
imp 2335 2363
imp 2320 2364
all 2365
= 665 745
imp 2367 89
all 2368
imp 2369 89
imp 2370 1345
all 2371
all 2372
spec 2373 364 956
spec 2366 17 2374
spec 2315 5 2375
mp 2057 2376 956
mp 2086 2377 956
mp 2273 2378 956
mp 2182 2258 2379
mp 1652 2165 2380
intro 2381
+ 512 1
= 2383 690
imp 2384 89
all 2385
imp 2386 89
= 1654 790
imp 2388 89
all 2389
imp 2390 89
= 665 2287
imp 2392 89
all 2393
imp 2394 89
+ 2292 112
= 745 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2395 2401
imp 2402 89
= 1 1670
imp 1941 2404
imp 2403 2405
imp 2391 2406
= 1693 738
imp 2408 89
all 2409
imp 2410 89
= 169 2337
imp 2412 89
all 2413
imp 2414 89
+ 2342 17
= 721 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
+ 690 5
= 1 2424
imp 1992 2425
imp 2423 2426
imp 2411 2427
all 2428
spec 2429 5 956
spec 2407 1 2430
= 2383 1260
imp 2432 89
all 2433
imp 2434 89
= 1654 1308
imp 2436 89
all 2437
imp 2438 89
= 1654 5
imp 2440 89
all 2441
imp 2442 89
imp 2062 2443
imp 2439 2444
= 1693 17
imp 2446 89
all 2447
imp 2448 89
= 1693 5
imp 2450 89
all 2451
imp 2452 89
imp 108 2453
imp 2449 2454
all 2455
spec 125 364 956
spec 2456 563 2457
spec 2445 519 2458
spec 102 364 956
mp 2435 2459 2460
mp 2057 2461 956
mp 2387 2431 2462
mp 2273 2463 956
mp 1612 2464 956
mp 1651 2382 2465
mp 1649 956 2466
intro 2467
gen 2468
mp 1614 1647 2469
intro 2470
dne 2471
mp 1596 956 2472
intro 2473
gen 2474
mp 1562 1594 2475
intro 2476
dne 2477
mp 1545 956 2478
intro 2479
gen 2480
mp 1512 1544 2481
intro 2482
dne 2483
intro 2484
intro 2485
intro 2486
gen 2487
gen 2488
intro 2489
gen 2490
mp 992 1495 2491
intro 2492
intro 2493
intro 2494
intro 2495
intro 2496
intro 2497
gen 2498
gen 2499
gen 2500
gen 2501
gen 2502
gen 2503
gen 2504
gen 2505
gen 2506
gen 2507
mp 955 957 2508
intro 2509
intro 2510
imp 363 268
imp 229 2512
all 2513
+ 364 17
+ 2515 1
= 2516 5
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
imp 2523 89
imp 229 2524
imp 2525 89
imp 2526 89
all 2527
+ 512 112
+ 2529 1
= 2530 5
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 271 2535
imp 2536 89
imp 2537 89
imp 229 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
spec 281 113 956
spec 2543 5 2544
* 563 5
s 2546
= 562 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 127
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
= 169 519
imp 2561 89
all 2562
imp 2563 89
* 168 690
s 2565
= 7 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 5
= 790 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
imp 2579 325
imp 2564 2580
all 2581
all 2582
imp 2583 89
imp 2560 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 699 650
imp 683 2593
all 2594
all 2595
imp 2596 89
all 2597
+ 364 1
= 2599 5
imp 2600 89
all 2601
imp 2602 89
= 8 364
imp 2604 89
all 2605
imp 2606 89
imp 2607 268
imp 229 2608
all 2609
= 2383 5
imp 2611 89
all 2612
imp 2613 89
imp 2579 650
imp 2564 2615
all 2616
all 2617
imp 2618 89
all 2619
imp 2620 89
imp 2614 2621
imp 2610 2622
imp 229 2623
imp 1577 650
imp 511 2625
all 2626
all 2627
imp 2628 89
all 2629
imp 2630 89
imp 2443 2631
imp 271 2632
imp 229 2633
all 2634
= 745 521
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 518 2640
imp 2641 89
imp 2642 650
imp 511 2643
all 2644
all 2645
imp 2646 89
all 2647
imp 2648 89
imp 2453 2649
imp 271 2650
imp 229 2651
all 2652
all 2653
spec 663 127 956
spec 2654 112 2655
spec 2635 17 2656
spec 2624 1 2657
mp 229 2658 956
mp 2514 2659 956
= 2599 2515
imp 2661 89
all 2662
imp 2663 89
= 2383 2529
imp 2665 89
all 2666
imp 2667 89
imp 2534 2614
imp 2668 2669
= 1654 17
imp 2671 89
all 2672
imp 2673 89
imp 108 2443
imp 2674 2675
all 2676
+ 127 5
spec 125 127 956
spec 2677 2678 2679
spec 2670 1 2680
= 2678 2678
spec 2662 5 956
refl 2678
law 2684
mp 2682 2683 2685
intro 2686
mp 2664 2681 2687
mp 2520 2688 956
mp 2603 2660 2689
* 1260 5
s 2691
= 1761 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 364
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
= 169 690
imp 2706 89
all 2707
imp 2708 89
imp 1577 325
imp 2709 2710
all 2711
all 2712
imp 2713 89
imp 2705 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
* 563 112
s 2723
= 562 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 127
= 5 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
= 7 381
imp 2738 89
all 2739
imp 2740 89
* 1 381
+ 2742 5
= 127 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
= 112 2743
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2741 2755
imp 2756 89
imp 2750 2757
imp 2564 2758
all 2759
all 2760
imp 2761 89
imp 2737 2762
imp 2763 89
imp 2764 89
all 2765
imp 2607 416
imp 229 2767
all 2768
= 8 512
imp 2770 89
all 2771
imp 2772 89
imp 2773 497
imp 229 2774
all 2775
* 1260 127
s 2777
= 169 2778
imp 2779 89
all 2780
imp 2781 89
* 1 2778
+ 2783 17
= 5 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
= 364 521
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 518 2796
imp 2797 89
imp 2798 535
imp 2709 2799
all 2800
all 2801
imp 2802 89
imp 2791 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 264 2808
imp 2776 2809
imp 493 2810
imp 264 368
imp 229 2812
all 2813
= 169 384
imp 2815 89
all 2816
imp 2817 89
* 1 384
+ 2819 17
= 5 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2818 2825
imp 2826 89
= 512 692
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 689 2832
imp 2833 89
= 112 692
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 689 2839
imp 2840 89
imp 2834 2841
imp 511 2842
all 2843
all 2844
imp 2845 89
imp 2827 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 363 2851
imp 2814 2852
imp 359 2853
all 2854
spec 551 1 956
spec 550 5 2856
spec 2855 112 2857
spec 2811 17 2858
mp 225 2859 956
mp 2769 2860 956
= 2530 17
imp 2862 89
all 2863
imp 2864 89
= 113 2529
imp 2866 89
all 2867
imp 2868 89
+ 519 127
= 128 2870
imp 2871 89
all 2872
imp 2873 89
+ 2870 1
= 2875 5
imp 2876 89
all 2877
imp 2878 89
imp 2879 635
imp 2874 2880
= 2599 17
imp 2882 89
all 2883
imp 2884 89
imp 108 2603
imp 2885 2886
all 2887
spec 125 17 956
spec 2888 2515 2889
spec 2881 5 2890
+ 17 364
= 2892 2515
spec 2867 364 956
= 113 1667
spec 15 17 956
spec 2895 364 2896
mp 2893 2894 2897
intro 2898
mp 2869 2891 2899
mp 2865 2900 956
mp 117 2861 2901
* 1308 5
s 2903
= 2053 2904
imp 2905 89
all 2906
imp 2907 89
* 1 2904
+ 2909 512
= 17 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
= 169 790
imp 2918 89
all 2919
imp 2920 89
imp 1527 325
imp 2921 2922
all 2923
all 2924
imp 2925 89
imp 2917 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
spec 2932 1 956
imp 2579 2757
imp 2564 2936
all 2937
all 2938
imp 2939 89
imp 2737 2940
imp 2941 89
spec 2717 17 956
mp 2737 956 956
= 665 690
imp 2945 89
all 2946
imp 2947 89
= 364 807
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 805 2953
imp 2954 89
= 127 807
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 805 2960
imp 2961 89
imp 2955 2962
imp 2948 2963
= 364 692
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 689 2969
imp 2970 89
imp 2834 2971
imp 2921 2972
all 2973
spec 2974 5 956
spec 2964 1 2975
mp 2564 2976 956
* 283 790
s 2978
= 7 2979
imp 2980 89
all 2981
imp 2982 89
* 1 2979
+ 2984 5
= 738 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2983 2990
imp 2991 89
imp 2992 2955
imp 2948 2993
imp 1527 2834
imp 2921 2995
all 2996
spec 2997 5 956
spec 2994 1 2998
mp 2564 2999 956
mp 2579 3000 956
mp 2750 2977 3001
intro 3002
intro 3003
gen 3004
gen 3005
mp 2939 2944 3006
intro 3007
mp 2942 2943 3008
intro 3009
mp 2719 2935 3010
intro 3011
intro 3012
mp 2761 956 956
intro 3014
intro 3015
mp 2763 956 3016
intro 3017
dne 3018
mp 2761 3013 3019
intro 3020
intro 2944
intro 3022
mp 2763 956 3023
intro 3024
dne 3025
mp 2737 3021 3026
intro 3027
mp 2764 3028 956
mp 2934 956 3029
intro 3030
gen 3031
mp 2766 2902 3032
intro 3033
dne 3034
mp 2722 956 3035
intro 3036
gen 3037
mp 2598 2690 3038
intro 3039
dne 3040
intro 3041
mp 2520 956 956
intro 3043
intro 3044
mp 2522 956 3045
intro 3046
dne 3047
mp 2520 3042 3048
intro 3049
mp 2514 956 956
intro 3051
intro 3052
mp 2522 956 3053
intro 3054
dne 3055
mp 2514 3050 3056
intro 3057
mp 2523 956 956
intro 3059
intro 3060
mp 2525 956 3061
intro 3062
dne 3063
mp 2523 3058 3064
intro 3065
mp 229 956 956
intro 3067
intro 3068
mp 2525 956 3069
intro 3070
dne 3071
mp 229 3066 3072
intro 3073
mp 2526 3074 956
mp 2592 956 3075
intro 3076
gen 3077
mp 2528 2545 3078
intro 3079
dne 3080
gen 3081
gen 3082
gen 3083
gen 3084
mp 716 2511 3085
intro 3086
imp 699 2757
imp 884 3088
all 3089
all 3090
imp 3091 89
all 3092
imp 3093 89
imp 264 3094
all 3095
= 25 17
imp 3097 89
all 3098
imp 3099 89
spec 3095 5 956
spec 92 5 956
mp 3100 3101 3102
intro 3103
= 169 561
imp 3105 89
all 3106
imp 3107 89
imp 3108 3088
all 3109
all 3110
imp 3111 89
all 3112
imp 3113 89
imp 423 3114
imp 3095 3115
all 3116
= 2 17
imp 3118 89
all 3119
imp 3120 89
= 169 0
imp 3122 89
all 3123
imp 3124 89
imp 3125 651
all 3126
all 3127
imp 3128 89
all 3129
imp 3130 89
imp 3121 3131
ind 3095
= 512 2743
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 2741 3138
imp 3139 89
= 0 318
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 307 3145
imp 3146 89
imp 3140 3147
imp 3125 3148
all 3149
all 3150
spec 3129 0 956
= 169 17
imp 3153 89
all 3154
imp 3155 89
spec 181 5 956
= 665 0
imp 3158 89
all 3159
imp 3160 89
= 665 5
imp 3162 89
all 3163
imp 3164 89
imp 97 3165
imp 3161 3166
= 562 17
imp 3168 89
all 3169
imp 3170 89
= 562 5
imp 3172 89
all 3173
imp 3174 89
imp 108 3175
imp 3171 3176
all 3177
spec 125 6 956
spec 3178 0 3179
spec 3167 5 3180
mp 3125 3181 956
spec 97 5 956
mp 3121 3182 3183
mp 3156 3157 3184
intro 3185
dne 3186
intro 3187
intro 3188
gen 3189
gen 3190
mp 3151 3152 3191
intro 3192
intro 3193
mp 3132 3133 3194
mp 264 956 956
= 169 563
imp 3197 89
all 3198
imp 3199 89
imp 2579 535
imp 3200 3201
all 3202
all 3203
imp 3204 89
all 3205
imp 3206 89
imp 814 89
all 3208
imp 699 89
all 3210
imp 3211 89
= 790 318
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 307 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
all 3222
spec 335 364 956
spec 3223 127 3224
spec 3212 5 3225
= 169 1260
imp 3227 89
all 3228
imp 3229 89
imp 1577 2841
imp 3230 3231
all 3232
all 3233
imp 3234 89
all 3235
imp 3236 89
* 561 364
s 3238
= 169 3239
imp 3240 89
all 3241
imp 3242 89
* 1 3239
+ 3244 17
= 5 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 2971 2841
imp 683 3253
all 3254
all 3255
imp 3256 89
imp 3252 3257
imp 3258 89
imp 3259 89
all 3260
= 216 364
imp 3262 89
all 3263
imp 3264 89
= 59 512
imp 3266 89
all 3267
imp 3268 89
imp 2607 3269
imp 229 3270
all 3271
* 563 512
s 3273
= 169 3274
imp 3275 89
all 3276
imp 3277 89
* 1 3274
+ 3279 17
= 5 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3278 3285
imp 3286 89
= 512 2572
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 2570 3292
imp 3293 89
= 112 2572
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 2570 3299
imp 3300 89
imp 3294 3301
imp 2564 3302
all 3303
all 3304
imp 3305 89
imp 3287 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 2607 3311
imp 3272 3312
imp 3265 3313
= 216 512
imp 3315 89
all 3316
imp 3317 89
= 59 519
imp 3319 89
all 3320
imp 3321 89
imp 264 3322
imp 229 3323
all 3324
* 283 519
s 3326
= 169 3327
imp 3328 89
all 3329
imp 3330 89
* 1 3327
+ 3332 17
= 5 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3331 3338
imp 3339 89
= 519 1570
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 1568 3345
imp 3346 89
= 112 1570
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 1568 3352
imp 3353 89
imp 3347 3354
imp 511 3355
all 3356
all 3357
imp 3358 89
imp 3340 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 2773 3364
imp 3325 3365
imp 3318 3366
all 3367
= 690 521
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 518 3373
imp 3374 89
imp 3375 535
imp 511 3376
all 3377
all 3378
imp 3379 89
imp 507 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 264 3385
imp 500 3386
imp 493 3387
all 3388
all 3389
spec 551 5 956
spec 3390 112 3391
spec 3368 17 3392
spec 3314 1 3393
mp 359 3394 956
= 8 519
imp 3396 89
all 3397
imp 3398 89
imp 3399 3269
imp 229 3400
spec 3401 1 956
mp 229 3402 956
= 128 512
imp 3404 89
all 3405
imp 3406 89
= 25 364
imp 3408 89
all 3409
imp 3410 89
imp 2603 108
imp 3411 3412
spec 125 1 956
spec 124 112 3414
spec 3413 364 3415
mp 363 3416 956
mp 3407 3417 956
mp 2773 3403 3418
intro 3419
intro 3420
gen 3421
mp 371 3395 3422
= 1654 127
imp 3424 89
all 3425
imp 3426 89
= 25 690
imp 3428 89
all 3429
imp 3430 89
imp 2453 108
imp 3431 3432
spec 124 512 3414
spec 3433 112 3434
* 561 519
s 3436
= 7 3437
imp 3438 89
all 3439
imp 3440 89
* 1 3437
+ 3442 5
= 690 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3441 3448
imp 3449 89
= 8 690
imp 3451 89
all 3452
imp 3453 89
imp 3450 3454
= 8 790
imp 3456 89
all 3457
imp 3458 89
imp 2579 3459
all 3460
= 738 318
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 307 3466
imp 3467 89
= 8 738
imp 3469 89
all 3470
imp 3471 89
imp 3468 3472
all 3473
all 3474
spec 556 512 956
spec 3475 364 3476
spec 3461 17 3477
spec 3455 1 3478
mp 814 3479 956
mp 3399 3435 3480
mp 3427 3481 956
mp 363 3423 3482
= 169 1308
imp 3484 89
all 3485
imp 3486 89
imp 1527 3301
imp 3487 3488
all 3489
all 3490
imp 3491 89
all 3492
imp 3493 89
spec 3492 1 956
= 5 364
imp 3496 89
= 665 519
imp 3498 89
all 3499
imp 3500 89
= 512 1451
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 1450 3506
imp 3507 89
= 127 1451
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 1450 3513
imp 3514 89
imp 3508 3515
imp 3501 3516
= 364 1570
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 1568 3522
imp 3523 89
imp 3347 3524
imp 2709 3525
all 3526
spec 3527 5 956
spec 3517 1 3528
mp 683 3529 956
imp 754 3508
imp 3501 3531
* 168 745
s 3533
= 7 3534
imp 3535 89
all 3536
imp 3537 89
* 1 3534
+ 3539 5
= 721 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3538 3545
imp 3546 89
imp 3547 3347
imp 2709 3548
all 3549
spec 3550 5 956
spec 3532 1 3551
mp 683 3552 956
mp 1577 3553 956
mp 2971 3530 3554
intro 3555
= 25 512
imp 3557 89
all 3558
imp 3559 89
imp 1417 89
imp 3561 3165
imp 121 3562
spec 210 5 956
spec 3563 364 3564
= 665 6
imp 3566 89
all 3567
imp 3568 89
imp 3569 121
spec 252 5 956
spec 3570 364 3571
mp 3230 3572 956
mp 3560 3565 3573
mp 3497 3574 956
mp 683 3556 3575
mp 2841 956 3576
intro 3577
* 6 690
s 3579
= 169 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 17
= 127 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
subst 1039 5 364 956 1041
= 7 2260
imp 3595 89
all 3596
imp 3597 89
+ 2265 5
= 738 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3598 3604
imp 3605 89
* 1308 690
s 3607
= 7 3608
imp 3609 89
all 3610
imp 3611 89
* 1 3608
+ 3613 5
= 127 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3612 3619
imp 3620 89
= 562 2260
imp 3622 89
all 3623
imp 3624 89
+ 2265 127
= 738 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
= 1761 2287
imp 3634 89
all 3635
imp 3636 89
+ 2292 364
= 745 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3637 3643
imp 3644 89
imp 2300 1791
imp 3645 3646
imp 2350 104
imp 2423 3648
all 3649
spec 1150 364 1172
spec 3650 112 3651
spec 3647 1 3652
mp 3633 3653 956
mp 3606 3654 956
subst 3621 112 1 3655 956
intro 3656
* 6 738
s 3658
= 169 3659
imp 3660 89
all 3661
imp 3662 89
* 1 3659
+ 3664 17
= 745 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3663 3670
imp 3671 89
= 1 512
refl 364
law 3674
subst 3673 364 5 3594 3675
subst 3672 5 364 3676 956
mp 3606 3657 3677
subst 3593 364 5 3594 3678
mp 2841 956 3679
intro 3680
mp 3497 3578 3681
intro 3682
dne 3683
intro 3684
intro 3685
gen 3686
gen 3687
mp 3234 3495 3688
intro 3689
intro 3690
mp 3256 956 956
intro 3692
intro 3693
mp 3258 956 3694
intro 3695
dne 3696
mp 3256 3691 3697
intro 3698
mp 3252 956 956
intro 3700
intro 3701
mp 3258 956 3702
intro 3703
dne 3704
mp 3252 3699 3705
intro 3706
mp 3259 3707 956
mp 3494 956 3708
intro 3709
gen 3710
mp 3261 3483 3711
intro 3712
dne 3713
mp 3237 956 3714
intro 3715
gen 3716
mp 3209 3226 3717
intro 3718
dne 3719
mp 3207 956 3720
intro 3721
gen 3722
mp 3093 3196 3723
intro 3724
dne 3725
intro 3726
= 25 168
imp 3728 89
all 3729
imp 3730 89
imp 186 108
imp 3731 3732
spec 124 193 3414
spec 3733 17 3734
spec 102 1 956
mp 102 3735 3736
mp 423 3737 956
mp 264 3727 3738
intro 3739
intro 3740
gen 3741
mp 3117 3195 3742
mp 3096 3104 3743
intro 3744
intro 3745
intro 3746
gen 3747
gen 3748
gen 3749
gen 3750
mp 664 3087 3751
intro 3752
+ 470 5
= 3754 364
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 616 3759
imp 3760 89
+ 470 17
= 3762 364
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 460 3767
imp 3768 89
= 665 3239
imp 3770 89
all 3771
imp 3772 89
* 3239 1
+ 3774 112
= 3775 512
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
= 7 3239
imp 3783 89
all 3784
imp 3785 89
+ 3774 5
= 3787 512
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3786 3792
imp 3793 89
imp 3794 1417
imp 3782 3795
* 3274 1
+ 3797 17
= 3798 519
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3278 3803
imp 3804 89
= 7 3274
imp 3806 89
all 3807
imp 3808 89
+ 3797 5
= 3810 519
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 104
imp 3805 3818
all 3819
= 587 690
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 586 3825
imp 3826 89
= 289 690
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 287 3832
imp 3833 89
imp 3834 104
imp 3827 3835
all 3836
all 3837
spec 606 127 956
spec 3838 302 3839
spec 3820 5 3840
spec 3796 1 3841
+ 3244 5
= 512 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3786 3848
imp 3849 89
imp 3850 3794
* 514 1
+ 3852 5
= 3853 519
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 518 3858
imp 3859 89
imp 528 3860
all 3861
= 690 318
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 307 3867
imp 3868 89
= 309 690
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 307 3874
imp 3875 89
imp 3869 3876
all 3877
all 3878
spec 611 127 956
spec 3879 112 3880
spec 3862 17 3881
spec 3851 5 3882
mp 469 3883 956
mp 3769 3842 3884
spec 3851 1 3882
mp 624 3886 956
mp 3761 3885 3887
intro 3888
intro 3889
gen 3890
gen 3891
gen 3892
gen 3893
gen 3894
mp 631 3753 3895
intro 3896
mp 307 956 956
intro 3898
intro 3899
mp 324 956 3900
intro 3901
dne 3902
mp 307 956 3903
mp 322 956 956
intro 3905
intro 3906
mp 324 956 3907
intro 3908
dne 3909
spec 3764 1 956
* 428 5
+ 3912 17
= 3913 1
subst 1656 127 318 956 1658
= 3913 42
= 470 461
spec 66 303 956
spec 3917 1 3918
refl 309
law 3920
subst 3916 308 317 3919 3921
subst 3914 318 127 3915 3922
mp 310 3911 3923
intro 3924
mp 3766 956 3925
intro 3926
gen 3927
mp 321 3910 3928
intro 3929
dne 3930
mp 313 3904 3931
intro 3932
intro 3933
gen 3934
gen 3935
gen 3936
gen 3937
mp 612 3897 3938
intro 3939
imp 573 89
all 3941
= 112 17
+ 568 17
= 569 3944
+ 1 127
= 3946 1667
= 127 112
imp 3947 3948
+ 1 364
= 3950 13
= 364 5
imp 3951 3952
all 3953
spec 46 112 956
spec 3954 17 3955
spec 3949 568 3956
* 563 17
+ 3958 127
= 3959 1
= 512 1
* 563 1
+ 3962 112
+ 3958 112
= 3963 3964
imp 264 1417
imp 121 3966
spec 214 5 956
spec 3967 1 3968
= 562 1260
imp 3970 89
all 3971
imp 3972 89
+ 2546 112
= 3974 512
+ 3962 127
= 3976 512
imp 3977 204
imp 3975 3978
imp 3973 3979
= 1761 1308
imp 3981 89
all 3982
imp 3983 89
+ 2691 127
= 3985 519
* 1260 1
+ 3987 364
= 3988 519
imp 3989 204
imp 3986 3990
imp 3984 3991
all 3992
= 2053 1794
imp 3994 89
all 3995
imp 3996 89
+ 2903 364
= 3998 690
* 1308 1
+ 4000 17
= 4001 690
imp 4002 204
imp 3999 4003
imp 3997 4004
all 4005
all 4006
= 562 1907
imp 4008 89
all 4009
imp 4010 89
* 1794 5
+ 4012 112
= 4013 790
* 1794 1
+ 4015 17
= 4016 790
imp 4017 204
imp 4014 4018
imp 4011 4019
all 4020
all 4021
all 4022
= 569 738
= 572 738
imp 4025 204
imp 4024 4026
imp 567 4027
all 4028
all 4029
all 4030
all 4031
spec 581 364 956
spec 4032 127 4033
spec 4023 17 4034
spec 4007 112 4035
spec 3993 1 4036
spec 3980 5 4037
mp 720 4038 956
mp 573 4039 956
mp 570 4040 956
mp 108 3969 4041
= 1761 1260
imp 4043 89
all 4044
imp 4045 89
= 3959 512
= 3963 512
imp 4048 264
imp 4047 4049
imp 4046 4050
= 2053 1308
imp 4052 89
all 4053
imp 4054 89
+ 2691 364
= 4056 519
+ 3987 127
= 4058 519
imp 4059 204
imp 4057 4060
imp 4055 4061
all 4062
= 2058 1794
imp 4064 89
all 4065
imp 4066 89
+ 2903 512
= 4068 690
imp 4069 4003
imp 4067 4070
all 4071
all 4072
spec 4023 112 4034
spec 4073 17 4074
spec 4063 5 4075
spec 4051 1 4076
mp 567 4077 956
mp 570 4078 956
mp 573 4079 956
mp 204 4042 4080
subst 1039 5 1 4081 1041
subst 1045 1 5 4082 1047
refl 3944
law 4084
subst 3965 5 1 4083 4085
= 1 3974
refl 572
law 4088
subst 4087 572 364 956 4089
subst 3961 572 3944 4086 4090
subst 3960 364 3944 4091 956
mp 3945 3957 4092
mp 3943 956 4093
intro 4094
gen 4095
mp 3942 956 4096
intro 4097
dne 4098
mp 37 956 4099
intro 4100
gen 4101
mp 590 956 4102
intro 4103
dne 4104
intro 4105
mp 598 956 956
intro 4107
intro 4108
mp 600 956 4109
intro 4110
dne 4111
mp 598 4106 4112
intro 4113
mp 287 956 956
intro 4115
intro 4116
mp 600 956 4117
intro 4118
dne 4119
mp 287 4114 4120
intro 4121
mp 601 4122 956
intro 4123
mp 591 956 956
intro 4125
intro 4126
mp 593 956 4127
intro 4128
dne 4129
mp 591 4124 4130
intro 4131
mp 586 956 956
intro 4133
intro 4134
mp 593 956 4135
intro 4136
dne 4137
mp 586 4132 4138
intro 4139
mp 594 4140 956
intro 4141
intro 4142
gen 4143
gen 4144
gen 4145
gen 4146
mp 607 3940 4147
intro 4148
s 3959
+ 4150 1
= 4151 3959
imp 4152 89
all 4153
imp 4154 89
spec 181 569 956
+ 3974 1
= 4157 3959
imp 4158 89
all 4159
imp 4160 89
= 4151 3974
imp 4162 89
all 4163
imp 4164 89
* 1260 112
+ 4166 364
s 4167
+ 4168 1
* 1260 17
+ 4170 127
= 4169 4171
imp 4172 89
all 4173
imp 4174 89
+ 4171 1
= 4176 5
imp 4177 89
all 4178
imp 4179 89
= 4169 5
imp 4181 89
all 4182
imp 4183 89
imp 4180 4184
imp 4175 4185
* 1308 127
+ 4187 512
s 4188
+ 4189 1
= 4190 17
imp 4191 89
all 4192
imp 4193 89
= 4190 5
imp 4195 89
all 4196
imp 4197 89
imp 108 4198
imp 4194 4199
all 4200
s 569
spec 125 4202 956
spec 4201 572 4203
spec 4186 569 4204
+ 3958 563
+ 4206 1
= 4207 3974
imp 4208 89
all 4209
imp 4210 89
= 4151 4206
imp 4212 89
all 4213
imp 4214 89
+ 4166 1260
= 4169 4216
imp 4217 89
all 4218
imp 4219 89
+ 4216 1
= 4221 5
imp 4222 89
all 4223
imp 4224 89
imp 4225 4184
imp 4220 4226
+ 568 561
spec 4201 4228 4203
spec 4227 572 4229
+ 3958 561
+ 4231 1
= 4232 4206
imp 4233 89
all 4234
imp 4235 89
= 4151 4231
imp 4237 89
all 4238
imp 4239 89
+ 4166 563
= 4169 4241
imp 4242 89
all 4243
imp 4244 89
+ 4241 1
= 4246 5
imp 4247 89
all 4248
imp 4249 89
imp 4250 4184
imp 4245 4251
+ 568 283
spec 4201 4253 4203
spec 4252 4228 4254
= 4202 4253
= 4150 1
imp 4257 4184
spec 110 4202 956
spec 4258 4253 4259
= 1 4231
addS 568 112
law 4262
refl 4253
law 4264
subst 4261 4253 4202 4263 4265
mp 4256 4260 4266
mp 4240 4255 4267
+ 3958 1
= 4269 3958
imp 4270 89
all 4271
imp 4272 89
+ 4166 1
= 4274 4166
imp 4275 89
all 4276
imp 4277 89
= 1761 5
imp 4279 89
all 4280
imp 4281 89
+ 4166 5
= 4246 4283
imp 4284 89
all 4285
imp 4286 89
imp 4282 4287
imp 4278 4288
+ 4187 1
= 4290 4187
imp 4291 89
all 4292
imp 4293 89
+ 4187 17
+ 4295 1
+ 4187 5
= 4296 4297
imp 4298 89
all 4299
imp 4300 89
imp 108 4301
imp 4294 4302
all 4303
* 1794 364
+ 4305 1
= 4306 112
imp 4307 89
all 4308
imp 4309 89
+ 4305 17
+ 4311 1
= 4312 135
imp 4313 89
all 4314
imp 4315 89
imp 108 4316
imp 4310 4317
all 4318
all 4319
spec 144 568 956
spec 4320 568 4321
spec 4304 283 4322
spec 4289 561 4323
spec 92 568 956
mp 4273 4324 4325
mp 567 4326 956
mp 4236 4268 4327
mp 4215 4230 4328
+ 2546 1
= 4330 3974
imp 4331 89
all 4332
imp 4333 89
= 4207 2546
imp 4335 89
all 4336
imp 4337 89
= 4221 4170
imp 4339 89
all 4340
imp 4341 89
+ 4170 1
= 4343 5
imp 4344 89
all 4345
imp 4346 89
imp 4347 4225
imp 4342 4348
+ 4187 1308
+ 4350 1
= 4351 17
imp 4352 89
all 4353
imp 4354 89
= 4351 5
imp 4356 89
all 4357
imp 4358 89
imp 108 4359
imp 4355 4360
all 4361
spec 125 4228 956
spec 4362 571 4363
spec 4349 572 4364
* 563 168
+ 4366 1
= 4367 2546
imp 4368 89
all 4369
imp 4370 89
= 4207 4366
imp 4372 89
all 4373
imp 4374 89
* 1260 283
= 4221 4376
imp 4377 89
all 4378
imp 4379 89
+ 4376 1
= 4381 5
imp 4382 89
all 4383
imp 4384 89
imp 4385 4225
imp 4380 4386
* 561 6
spec 4362 4388 4363
spec 4387 571 4389
= 4228 4388
= 4206 1
imp 4392 4225
spec 110 4228 956
spec 4393 4388 4394
= 1 4366
mulS 561 5
law 4397
refl 4388
law 4399
subst 4396 4388 4228 4398 4400
mp 4391 4395 4401
mp 4375 4390 4402
= 1761 563
imp 4404 89
all 4405
imp 4406 89
= 2053 1260
imp 4408 89
all 4409
imp 4410 89
= 4381 2691
imp 4412 89
all 4413
imp 4414 89
imp 3165 4415
imp 4411 4416
= 2058 1308
imp 4418 89
all 4419
imp 4420 89
* 1308 17
+ 4422 1
= 4423 2903
imp 4424 89
all 4425
imp 4426 89
imp 108 4427
imp 4421 4428
all 4429
= 2316 112
imp 4431 89
all 4432
imp 4433 89
* 1794 17
+ 4435 1
= 4436 148
imp 4437 89
all 4438
imp 4439 89
imp 108 4440
imp 4434 4441
all 4442
all 4443
spec 157 561 956
spec 4444 561 4445
spec 4430 6 4446
spec 4417 1 4447
spec 92 561 956
mp 4407 4448 4449
mp 186 4450 956
mp 4371 4403 4451
mp 4338 4365 4452
= 572 572
spec 4332 17 956
mp 4454 4455 4089
intro 4456
mp 4334 4453 4457
mp 4211 4329 4458
mp 4165 4205 4459
= 572 569
= 3974 1
imp 4462 4180
spec 110 572 956
spec 4463 569 4464
= 1 3959
refl 569
law 4467
subst 4466 569 364 956 4468
subst 4462 364 569 4469 956
mp 4461 4465 4470
mp 4161 4460 4471
mp 4155 4156 4472
intro 4473
imp 204 89
spec 559 1 956
spec 558 5 4476
mp 4475 4477 956
mp 186 4474 4478
intro 4479
dne 4480
intro 4481
intro 4482
intro 4483
gen 4484
gen 4485
gen 4486
gen 4487
gen 4488
gen 4489
mp 582 4149 4490
intro 4491
imp 1045 89
spec 210 1 956
spec 209 5 4494
imp 272 264
spec 206 5 956
spec 4496 1 4497
mp 200 4498 956
mp 204 4495 4499
imp 1417 121
spec 110 5 956
spec 4501 1 4502
subst 1045 1 5 956 1047
mp 104 4503 4504
mp 108 956 4505
intro 4506
mp 4493 4500 4507
intro 4508
gen 4509
gen 4510
mp 560 4492 4511
intro 4512
+ 5 317
= 4514 127
spec 3409 317 956
* 5 428
+ 17 4517
= 4518 1
= 25 42
spec 15 5 956
spec 4520 317 4521
subst 4519 318 127 3915 4522
mp 4515 4516 4523
intro 4524
mp 3411 956 4525
intro 4526
gen 4527
mp 321 3910 4528
intro 4529
dne 4530
intro 4531
gen 4532
gen 4533
gen 4534
gen 4535
mp 557 4513 4536
intro 4537
= 7 127
imp 4539 89
all 4540
imp 4541 89
* 6 364
s 4543
* 4544 1
* 3239 17
s 4546
= 4545 4547
imp 4548 89
all 4549
imp 4550 89
imp 4542 4551
all 4552
imp 4553 89
all 4554
imp 204 368
imp 229 4556
all 4557
* 6 512
s 4559
* 4560 1
* 801 17
s 4562
= 4561 4563
imp 4564 89
all 4565
imp 4566 89
imp 423 4567
all 4568
imp 4569 89
all 4570
imp 4571 89
imp 4558 4572
imp 359 4573
spec 442 17 956
spec 4574 5 4575
mp 493 4576 956
mp 500 4577 956
+ 3244 112
= 5 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 3773 4584
imp 4585 89
imp 699 2841
imp 683 4587
all 4588
all 4589
imp 4590 89
imp 4586 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
s 3912
* 427 364
+ 4598 17
* 4597 4599
+ 364 4600
= 4601 462
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 460 4606
imp 4607 89
* 3274 112
s 4609
* 3273 519
+ 4611 127
* 4610 4612
+ 519 4613
= 4614 521
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 518 4619
imp 4620 89
imp 528 4621
imp 511 4622
all 4623
all 4624
imp 4625 89
imp 4608 4626
imp 4627 89
s 308
* 302 127
+ 4630 5
* 4629 4631
+ 127 4632
spec 4594 4633 956
= 25 427
imp 4635 89
all 4636
imp 4637 89
imp 121 3569
spec 175 5 956
spec 4639 302 4640
= 128 427
imp 4642 89
all 4643
imp 4644 89
= 25 127
imp 4646 89
all 4647
imp 4648 89
imp 2603 121
imp 908 4650
= 128 17
imp 4652 89
all 4653
imp 4654 89
imp 108 635
imp 4655 4656
all 4657
spec 125 5 956
spec 4658 112 4659
spec 4651 302 4660
mp 4649 4661 956
* 51 127
+ 4663 1
= 4664 427
imp 4665 89
all 4666
imp 4667 89
= 128 4663
imp 4669 89
all 4670
imp 4671 89
= 2599 997
imp 4673 89
all 4674
imp 4675 89
+ 997 1
= 4677 5
imp 4678 89
all 4679
imp 4680 89
imp 4681 2603
imp 4676 4682
= 2383 17
imp 4684 89
all 4685
imp 4686 89
imp 108 2614
imp 4687 4688
all 4689
spec 125 112 956
spec 4690 851 4691
spec 4683 302 4692
= 112 851
imp 1791 2603
spec 110 112 956
spec 4695 851 4696
= 1 4663
spec 56 112 956
refl 851
law 4700
subst 4698 851 112 4699 4701
mp 4694 4697 4702
mp 4672 4693 4703
= 128 127
imp 4705 89
all 4706
imp 4707 89
= 216 283
imp 4709 89
all 4710
imp 4711 89
= 4677 568
imp 4713 89
all 4714
imp 4715 89
imp 2603 4716
imp 1207 4717
* 51 17
+ 4719 1
= 4720 2546
imp 4721 89
all 4722
imp 4723 89
imp 108 4724
imp 1211 4725
all 4726
= 4720 148
imp 4728 89
all 4729
imp 4730 89
imp 108 4731
imp 493 4732
all 4733
all 4734
spec 157 51 956
spec 4735 168 4736
spec 4727 112 4737
spec 4718 112 4738
spec 220 17 956
mp 4712 4739 4740
spec 92 112 956
mp 4708 4741 4742
mp 4668 4704 4743
mp 4645 4662 4744
mp 4638 4641 4745
mp 460 956 4746
* 1 4631
+ 4748 127
* 4749 303
+ 4750 5
= 4633 4751
spec 4603 4749 956
s 470
* 4754 4599
+ 364 4755
* 1 4599
+ 4757 364
* 4758 428
+ 4759 17
= 4756 4760
s 3774
* 3238 512
+ 4763 5
* 4762 4764
+ 512 4765
* 1 4764
+ 4767 512
* 4768 3239
+ 4769 5
= 4766 4770
all 4771
s 3797
* 3273 17
+ 4774 5
* 4773 4775
+ 17 4776
* 1 4775
+ 4778 17
* 4779 3274
+ 4780 5
= 4777 4781
all 4782
all 4783
spec 455 302 956
spec 4784 127 4785
spec 4772 5 4786
spec 4761 1 4787
mp 4752 4753 4788
intro 4789
mp 4605 4747 4790
intro 4791
mp 4608 956 4792
= 3852 4613
imp 4794 89
all 4795
imp 4796 89
= 690 3333
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 3331 4802
imp 4803 89
* 3327 1
= 4805 5
imp 4806 89
all 4807
imp 4808 89
= 2424 3333
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 3331 4814
imp 4815 89
imp 4809 4816
imp 4804 4817
+ 4763 112
* 4547 4819
* 561 690
s 4821
= 169 4822
imp 4823 89
all 4824
imp 4825 89
* 1 4822
+ 4827 17
= 790 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4826 4833
imp 4834 89
* 4822 1
= 4836 5
imp 4837 89
all 4838
imp 4839 89
+ 790 5
= 4841 4828
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4826 4846
imp 4847 89
imp 4840 4848
imp 4835 4849
all 4850
= 169 2979
imp 4852 89
all 4853
imp 4854 89
+ 2984 17
= 738 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4855 4861
imp 4862 89
* 2979 1
= 4864 5
imp 4865 89
all 4866
imp 4867 89
+ 738 5
= 4869 4856
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4855 4874
imp 4875 89
imp 4868 4876
imp 4863 4877
all 4878
all 4879
= 745 462
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 460 4885
imp 4886 89
+ 745 5
= 4888 462
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 460 4893
imp 4894 89
imp 474 4895
imp 4887 4896
all 4897
all 4898
all 4899
spec 488 512 956
spec 4900 364 4901
spec 4880 5 4902
spec 4851 1 4903
spec 4818 4820 4904
mp 528 4905 956
= 3852 4610
imp 4907 89
all 4908
imp 4909 89
* 1260 519
s 4911
* 4912 127
s 4913
= 4805 4914
imp 4915 89
all 4916
imp 4917 89
* 4914 5
= 4805 4919
imp 4920 89
all 4921
imp 4922 89
imp 4918 4923
= 4836 17
imp 4925 89
all 4926
imp 4927 89
= 4836 69
imp 4929 89
all 4930
imp 4931 89
imp 4928 4932
all 4933
spec 249 4544 956
spec 4934 4547 4935
spec 4924 4819 4936
= 7 512
imp 4938 89
all 4939
imp 4940 89
* 6 519
s 4942
* 4943 1
= 4944 4914
imp 4945 89
all 4946
imp 4947 89
imp 4941 4948
spec 4949 5 956
mp 511 4950 956
mp 4910 4937 4951
mp 4797 4906 4952
intro 4953
intro 4954
gen 4955
gen 4956
mp 4625 4793 4957
intro 4958
mp 4628 4634 4959
intro 4960
mp 4596 956 4961
intro 4962
gen 4963
mp 4555 4578 4964
intro 4965
dne 4966
intro 4967
intro 4968
intro 4969
gen 4970
gen 4971
gen 4972
gen 4973
mp 552 4538 4974
intro 4975
mp 460 956 956
intro 4977
intro 4978
mp 468 956 4979
intro 4980
dne 4981
mp 460 956 4982
mp 466 956 956
intro 4984
intro 4985
mp 468 956 4986
intro 4987
dne 4988
= 1677 4579
imp 4990 89
all 4991
imp 4992 89
= 3774 17
imp 4994 89
all 4995
+ 3279 127
= 1679 4997
imp 4998 89
all 4999
imp 5000 89
* 8 3239
+ 5002 112
= 1677 5003
spec 4999 8 956
* 18 3274
+ 5006 127
= 1667 5007
* 5 3239
+ 5009 112
= 1 519
refl 512
law 5012
subst 5011 512 5010 956 5013
* 17 3274
+ 5015 127
+ 5016 1
= 5017 5007
= 1 112
* 3274 5
= 1 5020
refl 3774
law 5022
subst 5021 3774 17 956 5023
refl 17
law 5025
subst 5019 17 3774 5024 5026
+ 5016 5020
= 5028 1
* 127 364
* 1 5030
* 1 364
* 5 5030
* 5 364
+ 5034 112
+ 5033 5035
+ 5 5036
+ 5032 5037
+ 5031 5038
+ 1 5039
= 1 5007
= 5007 1
+ 5033 5034
+ 5 5043
+ 5032 5044
+ 5031 5045
+ 1 5046
+ 5047 112
* 364 512
* 5 5049
* 5 512
* 17 5049
* 17 512
+ 5052 5053
+ 17 5054
+ 5051 5055
+ 5050 5056
+ 5 5057
+ 5058 127
= 5059 1
+ 5046 112
+ 1 5061
+ 5057 127
+ 5 5063
= 5064 8
= 5063 1
+ 5045 112
+ 5031 5067
+ 5056 127
+ 5050 5069
+ 5050 1
= 5070 5071
= 5069 1
+ 5044 112
+ 5032 5074
+ 5055 127
+ 5051 5076
+ 5051 1
= 5077 5078
= 5076 1
+ 5043 112
+ 5 5081
+ 5054 127
+ 17 5083
= 5084 25
+ 5054 1
+ 5053 1
+ 5052 5087
= 5086 5088
* 512 519
* 112 5090
+ 5091 5
+ 5092 1
+ 5091 8
= 5093 5094
all 5095
spec 23 5033 956
spec 5096 5034 5097
spec 5089 112 5098
refl 5082
law 5100
subst 5085 5081 5036 5099 5101
+ 5055 1
+ 17 5086
= 5103 5104
spec 1713 5043 1714
spec 5105 112 5106
subst 5080 5082 5037 5102 5107
refl 5075
law 5109
subst 5079 5074 5037 5108 5110
+ 5056 1
+ 5051 5103
= 5112 5113
* 17 519
+ 5115 5
+ 5116 1
+ 5115 8
= 5117 5118
all 5119
spec 23 5032 956
spec 5120 5044 5121
spec 5114 112 5122
subst 5073 5075 5038 5111 5123
refl 5068
law 5125
subst 5072 5067 5038 5124 5126
+ 5057 1
+ 5050 5112
= 5128 5129
* 17 5090
+ 5131 5
+ 5132 1
+ 5131 8
= 5133 5134
all 5135
spec 23 5031 956
spec 5136 5045 5137
spec 5130 112 5138
subst 5066 5068 5039 5127 5139
refl 5062
law 5141
subst 5065 5061 5039 5140 5142
+ 5058 1
+ 5 5128
= 5144 5145
spec 23 1 956
spec 22 5046 5147
spec 5146 112 5148
subst 5060 5062 5040 5143 5149
= 5007 3946
= 5006 1
+ 5030 364
+ 51 5153
* 13 5154
+ 5049 512
+ 51 5156
* 755 5157
= 5158 1
+ 5031 5032
+ 1 5160
+ 5161 5044
+ 5050 5051
+ 5 5163
+ 5164 5055
= 5165 1
+ 5160 5044
+ 1 5167
+ 5163 5055
+ 5 5169
= 5170 8
+ 5163 1
+ 5050 5078
= 5172 5173
spec 5136 5032 5137
spec 5174 5044 5175
refl 5168
law 5177
subst 5171 5167 5046 5176 5178
+ 5164 1
+ 5 5172
= 5180 5181
spec 22 5160 5147
spec 5182 5044 5183
subst 5166 5168 5047 5179 5184
* 1 5154
* 5 5154
+ 5186 5187
* 5 5157
* 17 5157
+ 5189 5190
= 5191 1
+ 5161 5187
+ 5164 5190
= 5194 5180
= 5190 1
* 5 51
* 5 5153
+ 5197 5198
* 17 51
* 17 5156
+ 5200 5201
= 5202 1
+ 5 5198
+ 17 5201
= 5205 25
+ 5049 1
* 17 5207
+ 5052 70
= 5208 5209
* 112 8
+ 148 238
= 5211 5212
all 5213
spec 74 5 956
spec 5214 5030 5215
spec 5210 364 5216
refl 5204
law 5218
subst 5206 5198 5043 5217 5219
+ 1 5201
= 5202 5221
spec 53 5 956
refl 5199
law 5224
subst 5222 5197 5 5223 5225
subst 5203 5204 5044 5220 5226
* 17 216
+ 5200 70
= 5228 5229
spec 5214 51 5215
spec 5230 5153 5231
subst 5196 5199 5044 5227 5232
refl 5193
law 5234
subst 5195 5187 5044 5233 5235
+ 1 5190
= 5191 5237
= 5189 1
* 1 5153
+ 52 5240
* 5 5156
+ 5197 5242
= 5243 1
+ 1 5240
+ 5 5242
= 5246 8
* 5 5207
+ 5050 59
= 5248 5249
spec 74 1 956
spec 73 5030 5251
spec 5250 364 5252
refl 5245
law 5254
subst 5247 5240 5160 5253 5255
+ 1 5242
= 5243 5257
spec 53 1 956
refl 5241
law 5260
subst 5258 52 1 5259 5261
subst 5244 5245 5161 5256 5262
* 5 216
+ 5197 59
= 5264 5265
spec 73 51 5251
spec 5266 5153 5267
subst 5239 5241 5161 5263 5268
refl 5188
law 5270
subst 5238 5186 5161 5269 5271
subst 5192 5193 5162 5236 5272
* 755 1
+ 59 70
= 5274 5275
spec 80 1 956
spec 79 5 5277
spec 5276 5154 5278
subst 5159 5188 5162 5273 5279
subst 5159 5162 5047 5185 5280
* 13 3239
* 755 3274
= 5283 5274
= 3274 1
+ 5153 51
+ 5156 51
= 5287 1
+ 51 364
+ 5030 5289
+ 5049 216
+ 51 5207
= 5291 5292
+ 5090 8
+ 5090 1
+ 5 5295
= 5294 5296
all 5297
spec 34 5030 956
spec 5298 51 5299
spec 5293 364 5300
+ 364 51
+ 5030 5302
+ 512 51
+ 5049 5304
= 5305 5207
+ 1 512
= 2383 5307
spec 15 364 956
spec 5308 51 5309
refl 5303
law 5311
subst 5306 5302 5289 5310 5312
+ 5156 1
+ 5049 2383
= 5314 5315
+ 5090 5
+ 5317 1
= 5318 5294
all 5319
spec 23 5030 956
spec 5320 364 5321
spec 5316 51 5322
subst 5288 5303 5290 5313 5323
subst 5288 5290 5154 5301 5324
s 5153
= 1 5287
+ 5153 0
s 5328
+ 5156 0
s 5330
= 5331 193
add0 5153
law 5333
refl 5329
law 5335
subst 5332 5328 5153 5334 5336
addS 5153 0
law 5338
subst 5288 5329 5326 5337 5339
refl 5286
law 5341
subst 5327 5286 5326 5340 5342
= 3274 193
= 3273 1
+ 51 127
* 5346 364
* 5289 512
= 5348 1
+ 364 5030
spec 5308 5030 5309
+ 997 5030
+ 1390 5049
+ 1 5049
= 5353 5354
spec 56 364 956
refl 5352
law 5357
subst 5355 997 364 5356 5358
* 5289 1
* 364 1
+ 55 5361
= 5360 5362
+ 51 5
* 5364 1
+ 55 59
= 5365 5366
all 5367
spec 80 51 956
spec 5368 127 5369
spec 5363 364 5370
subst 5349 5352 5350 5359 5371
subst 5349 5350 5153 5351 5372
* 1 512
= 3273 5374
= 563 1
+ 127 51
= 2599 3950
spec 15 127 956
spec 5378 51 5379
= 1 5302
= 5302 1
+ 127 0
s 5383
+ 364 0
s 5385
= 5386 193
add0 127
law 5388
refl 5384
law 5390
subst 5387 5383 127 5389 5391
addS 127 0
law 5393
subst 5382 5384 561 5392 5394
refl 5377
law 5396
subst 5381 5377 561 5395 5397
subst 5376 5377 5346 5380 5398
refl 3238
law 5400
subst 5375 561 5346 5399 5401
subst 5345 5347 5153 5373 5402
refl 3239
law 5404
subst 5344 3238 5153 5403 5405
subst 5285 5326 5286 5343 5406
subst 5285 5286 5154 5325 5407
refl 5282
law 5409
subst 5284 3239 5154 5408 5410
= 5006 3279
spec 4520 1 4521
refl 5002
law 5414
subst 5412 8 13 5413 5415
subst 5152 5282 5155 5411 5416
subst 5152 5155 5047 5281 5417
refl 5003
law 5419
subst 5151 5002 5047 5418 5420
subst 5042 5048 5040 5150 5421
subst 5041 5003 5040 5422 5420
+ 5037 5161
+ 5053 127
+ 5052 5425
+ 17 5426
+ 5427 5164
= 5428 1
+ 5032 5036
+ 5031 5430
+ 1 5431
+ 5 5432
+ 5051 5426
+ 5050 5434
+ 5 5435
+ 17 5436
= 5437 1
+ 5 5431
+ 1 5439
+ 17 5435
+ 5 5441
= 5442 8
= 5441 1
+ 5 5430
+ 5031 5445
+ 17 5434
+ 5050 5447
= 5448 5071
+ 17 5078
+ 5051 25
= 5450 5451
+ 5 113
= 1711 5453
all 5454
spec 34 5 956
spec 5455 5032 5456
spec 5452 5036 5457
refl 5446
law 5459
subst 5449 5445 5038 5458 5460
+ 17 5071
+ 5050 25
= 5462 5463
spec 5455 5031 5456
spec 5464 5430 5465
subst 5444 5446 5039 5461 5466
refl 5440
law 5468
subst 5443 5439 5039 5467 5469
spec 5455 1 5456
spec 32 5431 5471
subst 5438 5440 5040 5470 5472
+ 5036 5161
+ 5 5474
+ 5426 5164
+ 17 5476
= 5477 25
= 5476 1
+ 5032 5035
+ 5031 5480
+ 1 5481
+ 5033 5482
+ 5051 5425
+ 5050 5484
+ 5 5485
+ 5052 5486
= 5487 1
+ 5033 5481
+ 1 5489
+ 5052 5485
+ 5 5491
= 5492 8
= 5491 1
+ 5033 5480
+ 5031 5495
+ 5052 5484
+ 5050 5497
= 5498 5071
+ 5052 5078
+ 5052 1
+ 5051 5501
= 5500 5502
+ 5091 1
+ 5 5504
= 5094 5505
all 5506
spec 34 5033 956
spec 5507 5032 5508
spec 5503 5035 5509
refl 5496
law 5511
subst 5499 5495 5430 5510 5512
+ 5052 5071
+ 5050 5501
= 5514 5515
spec 5507 5031 5508
spec 5516 5480 5517
subst 5494 5496 5431 5513 5518
refl 5490
law 5520
subst 5493 5489 5431 5519 5521
+ 5052 8
+ 5 5501
= 5523 5524
spec 5507 1 5508
spec 5525 5481 5526
subst 5488 5490 5432 5522 5527
+ 5035 5161
+ 5033 5529
+ 5425 5164
+ 5052 5531
= 5532 5501
= 5531 1
+ 5032 112
+ 5031 5535
+ 1 5536
+ 5034 5537
+ 5051 127
+ 5050 5539
+ 5 5540
+ 5053 5541
= 5542 1
+ 5034 5536
+ 1 5544
+ 5053 5540
+ 5 5546
= 5547 8
= 5546 1
+ 5034 5535
+ 5031 5550
+ 5053 5539
+ 5050 5552
= 5553 5071
+ 5053 5078
+ 5051 5087
= 5555 5556
* 112 519
+ 5558 8
+ 5558 1
+ 5 5560
= 5559 5561
all 5562
spec 34 5034 956
spec 5563 5032 5564
spec 5557 112 5565
refl 5551
law 5567
subst 5554 5550 5480 5566 5568
+ 5053 5071
+ 5050 5087
= 5570 5571
spec 5563 5031 5564
spec 5572 5535 5573
subst 5549 5551 5481 5569 5574
refl 5545
law 5576
subst 5548 5544 5481 5575 5577
+ 5053 8
+ 5 5087
= 5579 5580
spec 5563 1 5564
spec 5581 5536 5582
subst 5543 5545 5482 5578 5583
+ 112 5161
+ 5034 5585
+ 127 5164
+ 5053 5587
= 5588 5087
= 5587 1
+ 112 5160
+ 1 5591
+ 127 5163
+ 5 5593
= 5594 8
= 5593 1
+ 112 5032
+ 5031 5597
+ 127 5051
+ 5050 5599
= 5600 5071
= 128 3946
spec 15 112 956
spec 5602 5032 5603
refl 5598
law 5605
subst 5601 5597 5535 5604 5606
+ 127 5071
+ 5050 128
= 5608 5609
+ 364 8
+ 5 2599
= 5611 5612
all 5613
spec 34 112 956
spec 5614 5031 5615
spec 5610 5032 5616
subst 5596 5598 5536 5607 5617
refl 5592
law 5619
subst 5595 5591 5536 5618 5620
+ 127 8
+ 5 128
= 5622 5623
spec 5614 1 5615
spec 5624 5160 5625
subst 5590 5592 5537 5621 5626
refl 5586
law 5628
subst 5589 5585 5537 5627 5629
+ 5425 1
+ 5053 128
= 5631 5632
+ 5558 5
+ 5634 1
= 5635 5559
all 5636
spec 23 5034 956
spec 5637 112 5638
spec 5633 5161 5639
subst 5534 5586 5538 5630 5640
subst 5534 5538 5482 5584 5641
refl 5530
law 5643
subst 5533 5529 5482 5642 5644
+ 5426 1
+ 5052 5631
= 5646 5647
spec 5096 5035 5097
spec 5648 5161 5649
subst 5479 5530 5483 5645 5650
subst 5479 5483 5432 5528 5651
refl 5475
law 5653
subst 5478 5474 5432 5652 5654
+ 5427 1
+ 17 5646
= 5656 5657
spec 1713 5036 1714
spec 5658 5161 5659
subst 5429 5475 5433 5655 5660
subst 5429 5433 5040 5473 5661
+ 5037 3774
+ 5427 5020
= 5664 5656
= 5020 1
* 5154 1
* 5157 5
= 5668 1
* 5153 1
+ 55 5670
* 51 5
* 5156 5
+ 5672 5673
= 5674 1
+ 1 5670
+ 5 5673
= 5677 8
= 5673 1
* 5030 1
+ 5680 5361
* 5049 5
* 512 5
+ 5682 5683
= 5684 1
+ 5031 5361
+ 5050 5683
= 5687 5071
* 512 1
= 5689 5374
spec 66 364 956
spec 5690 1 5691
refl 5686
law 5693
subst 5688 5361 5032 5692 5694
+ 1 5683
= 5684 5696
= 5682 1
* 127 5032
* 364 5051
= 5700 1
* 1 127
* 5702 364
* 5034 1
* 5 5361
= 5704 5705
spec 86 1 956
spec 85 127 5707
spec 5706 364 5708
* 127 1
* 5710 364
* 364 5
* 5712 512
= 5713 5374
= 5361 5032
spec 66 127 956
spec 5715 1 5716
refl 5711
law 5718
subst 5714 5710 5702 5717 5719
= 1 5713
* 5712 1
* 364 59
= 5722 5723
* 5683 1
* 512 59
= 5725 5726
all 5727
spec 86 127 956
spec 5728 1 5729
spec 5724 364 5730
subst 5721 5711 5699 5731 5719
subst 5701 5711 5703 5720 5732
subst 5701 5703 5031 5709 5733
* 127 5361
* 364 5683
= 5736 5361
refl 5735
law 5738
subst 5737 5361 5032 5692 5739
* 5049 1
* 364 5689
= 5741 5742
spec 5728 364 5729
spec 5743 1 5744
subst 5698 5735 5699 5740 5745
subst 5698 5699 5031 5734 5746
refl 5681
law 5748
subst 5697 5680 5031 5747 5749
subst 5685 5686 5160 5695 5750
* 5156 1
+ 5741 5689
= 5752 5753
* 5317 1
* 5090 1
+ 5756 59
= 5755 5757
all 5758
spec 80 5030 956
spec 5759 364 5760
spec 5754 1 5761
subst 5679 5681 5160 5751 5762
refl 5676
law 5764
subst 5678 5670 5160 5763 5765
+ 1 5673
= 5674 5767
spec 56 1 956
refl 5671
law 5770
subst 5768 55 1 5769 5771
subst 5675 5676 5161 5766 5772
* 5157 1
+ 55 5752
= 5774 5775
spec 5368 5153 5369
spec 5776 1 5777
subst 5669 5671 5161 5773 5778
= 5020 64
subst 5780 3239 5154 5408 5023
subst 5666 5667 5161 5779 5781
refl 5663
law 5783
subst 5665 3774 5161 5782 5784
+ 1 5020
= 5028 5786
= 5016 1
= 5016 3946
= 5015 1
= 5015 70
refl 5009
law 5792
subst 5791 3239 5154 5408 5793
subst 5790 5187 5044 5233 5794
refl 5010
law 5796
subst 5789 5009 5044 5795 5797
subst 5788 5074 5037 5108 5798
+ 5010 3774
refl 5800
law 5801
subst 5787 5010 5037 5799 5802
subst 5029 5663 5424 5785 5803
subst 5029 5424 5040 5662 5804
subst 5029 5040 5003 5423 5805
subst 5018 3774 17 5027 5806
subst 5008 5010 512 5014 5807
mp 5004 5005 5808
intro 5809
mp 5001 956 5810
intro 5811
gen 5812
mp 4996 956 5813
intro 5814
dne 5815
mp 4993 956 5816
intro 5817
gen 5818
mp 465 4989 5819
intro 5820
dne 5821
mp 479 4983 5822
intro 5823
intro 5824
intro 5825
gen 5826
gen 5827
gen 5828
gen 5829
gen 5830
mp 489 4976 5831
intro 5832
* 127 112
+ 5834 17
* 666 5835
+ 112 5836
= 5837 1
* 5 112
* 1 5839
* 17 112
* 1 5841
* 112 112
* 17 5843
* 1 5844
+ 17 5841
+ 5 5846
+ 5845 5847
+ 5842 5848
+ 5840 5849
+ 64 5850
* 5 5835
+ 5852 112
* 5853 561
+ 5854 17
= 1 5855
= 5855 1
+ 5845 5846
+ 5842 5858
+ 5840 5859
+ 64 5860
+ 5861 5
* 5 17
* 17 127
* 5 5864
* 112 127
* 5 5866
* 127 127
* 112 5868
* 5 5869
+ 112 5866
+ 5870 5871
+ 5867 5872
+ 5865 5873
+ 5863 5874
+ 5875 17
= 5876 1
+ 5860 5
+ 64 5878
+ 5874 17
+ 5863 5880
+ 5863 1
= 5881 5882
= 5880 1
+ 5859 5
+ 5840 5885
+ 5873 17
+ 5865 5887
+ 5865 1
= 5888 5889
= 5887 1
+ 5858 5
+ 5842 5892
+ 5872 17
+ 5867 5894
+ 5867 1
= 5895 5896
= 5894 1
+ 5846 5
+ 5845 5899
+ 5871 17
+ 5870 5901
+ 5870 1
= 5902 5903
= 5901 1
+ 5 5841
+ 17 5906
+ 112 25
+ 17 113
= 5908 5909
all 5624
spec 34 17 956
spec 5911 5 5912
spec 5910 5841 5913
+ 5841 5
+ 17 5915
+ 5866 17
+ 112 5917
= 5918 113
+ 5866 1
+ 1 5866
= 5920 5921
spec 15 5841 956
spec 5922 5 5923
refl 5916
law 5925
subst 5919 5915 5906 5924 5926
+ 5871 1
+ 112 5920
= 5928 5929
+ 2678 1
= 5931 5622
all 5932
spec 23 17 956
spec 5933 5841 5934
spec 5930 5 5935
subst 5905 5916 5907 5927 5936
subst 5905 5907 5847 5914 5937
refl 5900
law 5939
subst 5904 5899 5847 5938 5940
+ 5872 1
+ 5870 5928
= 5942 5943
* 364 364
* 127 5945
* 17 5946
+ 5947 5
+ 5948 1
+ 5947 8
= 5949 5950
all 5951
spec 23 5845 956
spec 5952 5846 5953
spec 5944 5 5954
subst 5898 5900 5848 5941 5955
refl 5893
law 5957
subst 5897 5892 5848 5956 5958
+ 5873 1
+ 5867 5942
= 5960 5961
* 17 5030
+ 5963 5
+ 5964 1
+ 5963 8
= 5965 5966
all 5967
spec 23 5842 956
spec 5968 5858 5969
spec 5962 5 5970
subst 5891 5893 5849 5959 5971
refl 5886
law 5973
subst 5890 5885 5849 5972 5974
+ 5874 1
+ 5865 5960
= 5976 5977
* 112 364
* 17 5979
+ 5980 5
+ 5981 1
+ 5980 8
= 5982 5983
all 5984
spec 23 5840 956
spec 5985 5859 5986
spec 5978 5 5987
subst 5884 5886 5850 5975 5988
refl 5879
law 5990
subst 5883 5878 5850 5989 5991
+ 5875 1
+ 5863 5976
= 5993 5994
+ 5915 1
+ 5841 8
= 5996 5997
all 5998
spec 23 64 956
spec 5999 5860 6000
spec 5995 5 6001
subst 5877 5879 5851 5992 6002
= 5855 42
= 5854 1
+ 5842 17
+ 64 6006
+ 51 112
* 6007 6008
+ 5867 112
+ 5863 6010
* 6011 5346
= 6012 1
+ 64 5840
+ 6014 5859
+ 5863 5865
+ 6016 1
+ 5863 5889
= 6017 6018
spec 5999 5840 6000
spec 6019 5859 6020
* 64 6008
* 6006 6008
+ 6022 6023
* 5863 5346
* 6010 5346
+ 6025 6026
= 6027 1
+ 6014 6023
+ 6016 6026
= 6030 6017
= 6026 1
+ 5842 5845
+ 6033 5846
+ 5867 5870
+ 6035 1
+ 5867 5903
= 6036 6037
spec 5968 5845 5969
spec 6038 5846 6039
* 5842 6008
* 17 6008
+ 6041 6042
* 5867 5346
* 112 5346
+ 6044 6045
= 6046 1
+ 6033 6042
+ 6035 6045
= 6049 6036
= 6045 1
+ 5200 5841
* 112 51
+ 6053 5866
= 6054 5921
spec 53 17 956
refl 6052
law 6057
subst 6055 5200 17 6056 6058
* 112 216
+ 6053 238
= 6060 6061
* 127 8
* 127 5
+ 6064 5710
= 6063 6065
all 6066
spec 74 17 956
spec 6067 51 6068
spec 6062 112 6069
subst 6051 6052 5846 6059 6070
refl 6048
law 6072
subst 6050 6042 5846 6071 6073
+ 1 6045
= 6046 6075
= 6044 1
* 5842 51
* 5842 112
+ 6078 6079
* 5867 51
* 5867 127
+ 6081 6082
= 6083 1
+ 5842 6079
+ 5867 6082
= 6086 5896
= 6082 1
* 5841 112
* 1 6089
* 5866 127
* 5 6091
= 6092 59
* 5866 1
* 112 5710
= 6094 6095
* 6064 1
* 127 59
= 6097 6098
all 6099
spec 86 17 956
spec 6100 112 6101
spec 6096 112 6102
refl 6090
law 6104
subst 6093 6089 5844 6103 6105
* 5867 1
* 5 6094
= 6107 6108
spec 85 5841 5707
spec 6109 112 6110
subst 6088 6090 5845 6106 6111
refl 6085
law 6113
subst 6087 6079 5845 6112 6114
+ 1 6082
= 6083 6116
spec 53 5842 956
refl 6080
law 6119
subst 6117 6078 5842 6118 6120
subst 6084 6085 6033 6115 6121
* 5867 216
+ 6081 6107
= 6123 6124
* 5963 8
* 5963 5
* 5963 1
+ 6127 6128
= 6126 6129
all 6130
spec 74 5842 956
spec 6131 51 6132
spec 6125 112 6133
subst 6077 6080 6033 6122 6134
refl 6043
law 6136
subst 6076 6041 6033 6135 6137
subst 6047 6048 6034 6074 6138
* 6010 1
+ 6107 238
= 6140 6141
* 5964 1
+ 6128 59
= 6143 6144
all 6145
spec 80 5842 956
spec 6146 17 6147
spec 6142 6008 6148
subst 6032 6043 6034 6139 6149
subst 6032 6034 5859 6040 6150
refl 6029
law 6152
subst 6031 6023 5859 6151 6153
+ 1 6026
= 6027 6155
= 6025 1
* 64 51
* 64 112
+ 6158 6159
* 5863 51
* 5863 127
+ 6161 6162
= 6163 1
+ 64 6159
+ 5863 6162
= 6166 5882
* 5863 1
* 5 70
= 6168 6169
spec 85 5 5707
spec 6170 112 6171
refl 6165
law 6173
subst 6167 6159 5840 6172 6174
+ 1 6162
= 6163 6176
spec 53 64 956
refl 6160
law 6179
subst 6177 6158 64 6178 6180
subst 6164 6165 6014 6175 6181
* 5863 216
+ 6161 6168
= 6183 6184
* 5841 8
* 5841 5
* 5841 1
+ 6187 6188
= 6186 6189
all 6190
spec 74 64 956
spec 6191 51 6192
spec 6185 112 6193
subst 6157 6160 6014 6182 6194
refl 6024
law 6196
subst 6156 6022 6014 6195 6197
subst 6028 6029 6015 6154 6198
* 6011 1
+ 6168 6140
= 6200 6201
* 5915 1
+ 6188 59
= 6203 6204
all 6205
spec 80 64 956
spec 6206 6006 6207
spec 6202 6008 6208
subst 6013 6024 6015 6199 6209
subst 6013 6015 5861 6021 6210
* 6007 283
* 6011 561
= 6213 6200
= 561 1
+ 112 51
spec 5602 51 5603
= 1 5377
= 5377 1
s 1043
= 5384 193
add0 112
law 6222
refl 6220
law 6224
subst 6221 1043 112 6223 6225
addS 112 0
law 6227
subst 6219 6220 283 6226 6228
refl 6216
law 6230
subst 6218 6216 283 6229 6231
subst 6215 6216 6008 6217 6232
refl 6212
law 6234
subst 6214 283 6008 6233 6235
* 1 561
= 5854 6237
= 5853 1
+ 64 5842
+ 6240 17
+ 5863 5867
+ 6242 1
+ 5863 5896
= 6243 6244
spec 5999 5842 6000
spec 6245 17 6246
= 5853 1667
= 5852 1
* 1 5906
* 5 25
+ 5863 59
= 6251 6252
spec 73 5 5251
spec 6253 5841 6254
= 5852 59
= 5835 1
= 5835 42
= 5710 5702
spec 66 112 956
spec 6259 17 6260
refl 445
law 6262
subst 6258 348 5841 6261 6263
subst 6257 5915 5906 5924 6264
refl 448
law 6266
subst 6256 445 5906 6265 6267
subst 6249 6250 6240 6255 6268
refl 449
law 6270
subst 6248 448 6240 6269 6271
subst 6239 6241 6007 6247 6272
refl 450
law 6274
subst 6238 449 6007 6273 6275
subst 6005 6212 6009 6236 6276
subst 6005 6009 5861 6211 6277
refl 451
law 6279
subst 6004 450 5861 6278 6280
subst 5857 5862 5851 6003 6281
subst 5856 451 5851 6282 6280
+ 5845 5906
+ 5842 6284
+ 5840 6285
+ 64 6286
+ 17 6287
+ 17 5866
+ 5870 6289
+ 5867 6290
+ 5865 6291
+ 5863 6292
+ 112 6293
= 6294 1
+ 17 6286
+ 64 6296
+ 112 6292
+ 5863 6298
= 6299 5882
= 6298 1
+ 17 6285
+ 5840 6302
+ 112 6291
+ 5865 6304
= 6305 5889
= 6304 1
+ 17 6284
+ 5842 6308
+ 112 6290
+ 5867 6310
= 6311 5896
= 6310 1
+ 5845 5907
+ 112 6289
+ 5870 6315
= 6316 5903
refl 6314
law 6318
subst 6317 5907 5847 5914 6319
+ 112 5903
+ 5870 113
= 6321 6322
spec 5911 5845 5912
spec 6323 5906 6324
subst 6313 6314 5848 6320 6325
refl 6309
law 6327
subst 6312 6308 5848 6326 6328
+ 112 5896
+ 5867 113
= 6330 6331
spec 5911 5842 5912
spec 6332 6284 6333
subst 6307 6309 5849 6329 6334
refl 6303
law 6336
subst 6306 6302 5849 6335 6337
+ 112 5889
+ 5865 113
= 6339 6340
spec 5911 5840 5912
spec 6341 6285 6342
subst 6301 6303 5850 6338 6343
refl 6297
law 6345
subst 6300 6296 5850 6344 6346
+ 112 5882
+ 5863 113
= 6348 6349
spec 5911 64 5912
spec 6350 6286 6351
subst 6295 6297 5851 6347 6352
= 5837 113
= 5836 1
* 1 112
+ 1 6356
+ 51 6357
* 6358 5906
* 5 127
+ 5 6360
+ 51 6361
* 6362 6289
= 6363 1
+ 5840 6033
+ 64 6365
+ 5906 6366
+ 5865 6035
+ 5863 6368
+ 6289 6369
= 6370 1
+ 5845 5841
+ 5842 6372
+ 5840 6373
+ 64 6374
+ 5 6375
+ 5870 5866
+ 5867 6377
+ 5865 6378
+ 5863 6379
+ 17 6380
= 6381 1
+ 5 6374
+ 64 6383
+ 17 6379
+ 5863 6385
= 6386 5882
= 6385 1
+ 5 6373
+ 5840 6389
+ 17 6378
+ 5865 6391
= 6392 5889
= 6391 1
+ 5 6372
+ 5842 6395
+ 17 6377
+ 5867 6397
= 6398 5896
+ 17 5903
+ 5870 25
= 6400 6401
spec 5455 5845 5456
spec 6402 5841 6403
refl 6396
law 6405
subst 6399 6395 6284 6404 6406
+ 17 5896
+ 5867 25
= 6408 6409
spec 5455 5842 5456
spec 6410 6372 6411
subst 6394 6396 6285 6407 6412
refl 6390
law 6414
subst 6393 6389 6285 6413 6415
+ 17 5889
+ 5865 25
= 6417 6418
spec 5455 5840 5456
spec 6419 6373 6420
subst 6388 6390 6286 6416 6421
refl 6384
law 6423
subst 6387 6383 6286 6422 6424
+ 17 5882
+ 5863 25
= 6426 6427
spec 5455 64 5456
spec 6428 6374 6429
subst 6382 6384 6287 6425 6430
+ 5841 6366
+ 5 6432
+ 5866 6369
+ 17 6434
= 6435 25
= 6434 1
+ 5841 6365
+ 64 6438
+ 5866 6368
+ 5863 6440
= 6441 5882
= 6440 1
+ 5841 6033
+ 5840 6444
+ 5866 6035
+ 5865 6446
= 6447 5889
= 6446 1
+ 5841 5845
+ 5842 6450
+ 5866 5870
+ 5867 6452
= 6453 5896
spec 5922 5845 5923
refl 6451
law 6456
subst 6454 6450 6372 6455 6457
+ 5866 5896
+ 5867 5920
= 6459 6460
+ 5030 8
+ 5030 1
+ 5 6463
= 6462 6464
all 6465
spec 34 5841 956
spec 6466 5842 6467
spec 6461 5845 6468
subst 6449 6451 6373 6458 6469
refl 6445
law 6471
subst 6448 6444 6373 6470 6472
+ 5866 5889
+ 5865 5920
= 6474 6475
spec 6466 5840 6467
spec 6476 6033 6477
subst 6443 6445 6374 6473 6478
refl 6439
law 6480
subst 6442 6438 6374 6479 6481
+ 5866 5882
+ 5863 5920
= 6483 6484
spec 6466 64 6467
spec 6485 6365 6486
subst 6437 6439 6375 6482 6487
refl 6433
law 6489
subst 6436 6432 6375 6488 6490
+ 6289 1
+ 17 5920
= 6492 6493
spec 1713 5841 1714
spec 6494 6366 6495
subst 6371 6433 6376 6491 6496
subst 6371 6376 6287 6431 6497
* 51 5906
* 6357 5906
+ 6499 6500
* 51 6289
* 6361 6289
+ 6502 6503
= 6504 1
+ 5906 6500
+ 6289 6503
= 6507 6492
= 6503 1
+ 5840 5845
+ 6240 6510
+ 5865 5870
+ 6242 6512
= 6513 1
+ 5842 6510
+ 64 6515
+ 5867 6512
+ 5863 6517
= 6518 5882
+ 5867 5889
+ 5865 5896
= 6520 6521
+ 5963 1
+ 5 6523
= 5966 6524
all 6525
spec 34 5842 956
spec 6526 5840 6527
spec 6522 5845 6528
refl 6516
law 6530
subst 6519 6515 6365 6529 6531
spec 6245 6510 6246
subst 6514 6516 6366 6532 6533
* 6356 5906
+ 6250 6535
* 5 6289
* 6360 6289
+ 6537 6538
= 6539 1
+ 6240 6535
+ 6242 6538
= 6542 6243
= 6538 1
* 6356 5
* 6356 5841
+ 6545 6546
* 6360 17
* 6360 5866
+ 6548 6549
= 6550 1
+ 5840 6546
+ 5865 6549
= 6553 5889
= 6549 1
* 112 5841
* 1 6556
* 127 5866
* 5 6558
= 6559 59
= 6558 1
* 348 112
* 5834 127
= 6563 5702
refl 6562
law 6565
subst 6564 348 5841 6261 6566
= 1 6563
* 5834 1
* 127 238
= 6569 6570
all 5724
spec 86 112 956
spec 6572 17 6573
spec 6571 112 6574
subst 6568 6562 6556 6575 6566
subst 6561 6562 6089 6567 6576
subst 6561 6089 5844 6103 6577
refl 6557
law 6579
subst 6560 6556 5844 6578 6580
* 6360 1
* 5 5710
= 6582 6583
spec 85 112 5707
spec 6584 5841 6585
subst 6555 6557 5845 6581 6586
refl 6552
law 6588
subst 6554 6546 5845 6587 6589
+ 1 6549
= 6550 6591
= 6548 1
* 1 148
* 5 146
= 6595 59
spec 6259 5 6260
refl 6594
law 6598
subst 6596 148 5839 6597 6599
spec 6584 5 6585
subst 6593 6594 5840 6600 6601
refl 6547
law 6603
subst 6592 6545 5840 6602 6604
subst 6551 6552 6510 6590 6605
* 6360 25
+ 6548 6582
= 6607 6608
* 17 364
* 6610 8
* 6610 5
* 6610 1
+ 6612 6613
= 6611 6614
all 6615
spec 74 6356 956
spec 6616 5 6617
spec 6609 5841 6618
subst 6544 6547 6510 6606 6619
refl 6541
law 6621
subst 6543 6535 6510 6620 6622
+ 1 6538
= 6539 6624
refl 6536
law 6626
subst 6625 6250 6240 6255 6627
subst 6540 6541 6511 6623 6628
* 6361 1
+ 59 6582
= 6630 6631
spec 79 6356 5277
spec 6632 5906 6633
subst 6509 6536 6511 6629 6634
subst 6509 6511 6366 6534 6635
refl 6506
law 6637
subst 6508 6500 6366 6636 6638
+ 1 6503
= 6504 6640
= 6502 1
* 51 5841
+ 5672 6643
* 51 5866
+ 4719 6645
= 6646 1
+ 5 6643
+ 17 6645
= 6649 25
spec 56 5841 956
refl 6648
law 6652
subst 6650 6643 5841 6651 6653
+ 1 6645
= 6646 6655
spec 56 5 956
refl 6644
law 6658
subst 6656 5672 5 6657 6659
subst 6647 6648 5906 6654 6660
* 51 25
+ 4719 55
= 6662 6663
* 51 8
+ 5672 55
= 6665 6666
all 6667
spec 74 51 956
spec 6668 5 6669
spec 6664 5841 6670
subst 6642 6644 5906 6661 6671
refl 6501
law 6673
subst 6641 6499 5906 6672 6674
subst 6505 6506 6367 6639 6675
* 6362 1
+ 55 6630
= 6677 6678
spec 5368 6357 5369
spec 6679 5906 6680
subst 6364 6501 6367 6676 6681
subst 6364 6367 6287 6498 6682
* 6358 445
* 6362 5835
= 6685 6677
refl 6684
law 6687
subst 6686 445 5906 6265 6688
* 1 5835
= 5836 6690
= 666 1
+ 6357 51
+ 6361 51
= 6694 1
+ 51 6356
+ 1 6696
+ 5 216
+ 51 8
= 6698 6699
spec 34 1 956
spec 33 51 6701
spec 6700 6356 6702
+ 6356 51
+ 1 6704
+ 6360 51
+ 5 6706
= 6707 8
+ 6360 1
+ 1 6360
= 6709 6710
spec 15 6356 956
spec 6711 51 6712
refl 6705
law 6714
subst 6708 6704 6696 6713 6715
+ 6361 1
+ 5 6709
= 6717 6718
spec 22 6356 5147
spec 6719 51 6720
subst 6695 6705 6697 6716 6721
subst 6695 6697 6358 6703 6722
s 6357
= 1 6694
+ 6357 0
s 6726
+ 6361 0
s 6728
= 6729 193
add0 6357
law 6731
refl 6727
law 6733
subst 6730 6726 6357 6732 6734
addS 6357 0
law 6736
subst 6695 6727 6724 6735 6737
refl 6693
law 6739
subst 6725 6693 6724 6738 6740
= 666 193
= 568 1
* 6008 1
* 5346 5
= 6745 1
+ 55 238
+ 5672 6064
= 6748 1
+ 1 238
+ 5 6064
= 6751 8
spec 6259 1 6260
refl 6750
law 6754
subst 6752 238 6356 6753 6755
+ 1 6064
= 6748 6757
refl 6747
law 6759
subst 6758 55 1 5769 6760
subst 6749 6750 6357 6756 6761
* 5346 1
+ 55 5710
= 6763 6764
spec 5368 112 5369
spec 6765 1 6766
subst 6746 6747 6357 6762 6767
= 568 64
refl 288
law 6770
subst 6769 283 6008 6233 6771
subst 6743 6744 6357 6768 6772
refl 444
law 6774
subst 6742 288 6357 6773 6775
subst 6692 6724 6693 6741 6776
subst 6692 6693 6358 6723 6777
refl 446
law 6779
subst 6691 444 6358 6778 6780
subst 6355 6684 6359 6689 6781
subst 6355 6359 6287 6683 6782
refl 447
law 6784
subst 6354 446 6287 6783 6785
subst 5838 6288 5851 6353 6786
subst 5838 5851 451 6283 6787
gen 6788
gen 6789
gen 6790
gen 6791
mp 456 5833 6792
intro 6793
imp 423 4551
all 6795
imp 6796 89
all 6797
imp 6798 89
imp 204 6799
all 6800
spec 6800 1 956
spec 92 1 956
mp 92 6802 6803
intro 6804
imp 287 4551
all 6806
imp 6807 89
all 6808
imp 6809 89
imp 379 6810
imp 6800 6811
all 6812
= 7 0
imp 6814 89
all 6815
imp 6816 89
imp 6817 434
all 6818
imp 6819 89
all 6820
imp 6821 89
imp 97 6822
ind 6800
* 6 112
s 6825
* 6826 1
* 303 0
s 6828
= 6827 6829
imp 6830 89
all 6831
imp 6832 89
imp 6817 6833
all 6834
spec 6820 0 956
spec 181 1 956
imp 97 186
imp 3125 6838
= 665 17
imp 6840 89
all 6841
imp 6842 89
imp 108 3165
imp 6843 6844
all 6845
spec 125 193 956
spec 6846 0 6847
spec 6839 1 6848
mp 6817 6849 956
spec 97 1 956
mp 97 6850 6851
mp 180 6837 6852
intro 6853
dne 6854
intro 6855
gen 6856
mp 6835 6836 6857
intro 6858
intro 6859
mp 6823 6824 6860
spec 3733 5 3734
mp 102 6862 3736
mp 379 6863 956
mp 204 956 6864
= 7 561
imp 6866 89
all 6867
imp 6868 89
* 3274 17
s 6870
= 4561 6871
imp 6872 89
all 6873
imp 6874 89
imp 6869 6875
all 6876
imp 6877 89
all 6878
imp 6879 89
* 384 5
= 6881 4762
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
= 169 112
imp 6888 89
all 6889
imp 6890 89
= 113 112
imp 6892 89
all 6893
imp 6894 89
* 514 5
= 6896 4773
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 4542 6903
imp 4708 6904
imp 3272 6905
imp 3265 6906
imp 2773 3322
imp 229 6908
all 6909
* 685 5
s 4805
= 6911 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 379 6919
imp 3411 6920
imp 6910 6921
imp 3318 6922
all 6923
= 216 519
imp 6925 89
all 6926
imp 6927 89
= 59 690
imp 6929 89
all 6930
imp 6931 89
imp 363 6932
imp 229 6933
all 6934
* 2566 5
* 785 1
s 6937
= 6936 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 379 6945
imp 375 6946
imp 6935 6947
imp 6928 6948
all 6949
all 6950
spec 400 112 956
spec 6951 17 6952
spec 6924 17 6953
spec 6907 5 6954
mp 359 6955 956
mp 371 6956 956
spec 92 17 956
mp 6895 6957 6958
mp 6891 6959 956
= 7 563
imp 6961 89
all 6962
imp 6963 89
* 4912 17
s 6965
= 4944 6966
imp 6967 89
all 6968
imp 6969 89
imp 6964 6970
all 6971
imp 6972 89
all 6973
imp 6974 89
= 7 1260
imp 6976 89
all 6977
imp 6978 89
* 3580 1
* 3608 17
s 6981
= 6980 6982
imp 6983 89
all 6984
imp 6985 89
imp 6979 6986
all 6987
imp 6988 89
all 6989
imp 6990 89
* 127 6966
+ 6992 17
* 4912 6993
s 6994
= 4944 6995
imp 6996 89
all 6997
imp 6998 89
imp 6964 6999
all 7000
* 17 4762
+ 7002 1
spec 6989 7003 956
* 2566 1
= 7005 5
imp 7006 89
all 7007
imp 7008 89
s 5020
* 4610 7010
* 112 7010
+ 7012 5
* 3274 7013
s 7014
= 1 6995
* 4912 1
s 7017
* 127 7018
+ 7019 1
* 4912 7020
s 7021
* 4914 7018
= 7022 7023
* 3608 1
s 7025
* 5 7026
+ 7027 1
* 3608 7028
s 7029
* 3608 5
s 7031
* 7032 7026
= 7030 7033
all 7034
spec 411 3274 956
spec 7035 112 7036
spec 7024 5 7037
refl 7015
law 7039
subst 7016 7015 7011 7038 7040
imp 1663 89
* 4914 6966
= 4944 7043
imp 7044 89
all 7045
imp 7046 89
* 3608 364
s 7048
= 7005 7049
imp 7050 89
all 7051
imp 7052 89
* 7049 5
= 7005 7054
imp 7055 89
all 7056
imp 7057 89
imp 7053 7058
= 4864 17
imp 7060 89
all 7061
imp 7062 89
= 4864 69
imp 7064 89
all 7065
imp 7066 89
imp 7063 7067
all 7068
* 193 512
s 7070
spec 249 7071 956
spec 7069 4610 7072
spec 7059 7010 7073
= 7 364
imp 7075 89
all 7076
imp 7077 89
= 6980 7049
imp 7079 89
all 7080
imp 7081 89
imp 4941 7082
spec 7083 1 956
spec 209 127 4494
spec 252 1 956
spec 251 127 7086
mp 6964 7087 956
mp 2607 7085 7088
mp 7042 7089 956
mp 7078 7084 7090
mp 4948 7074 7091
mp 7047 956 7092
intro 7093
* 3608 112
s 7095
* 7049 7096
= 6980 7097
imp 7098 89
all 7099
imp 7100 89
subst 1045 1 127 956 1047
* 1260 690
s 7103
* 7104 1
= 7105 5
imp 7106 89
all 7107
imp 7108 89
* 7010 4610
= 1 7043
* 4914 1
* 1 4914
= 7112 7113
spec 66 4610 956
spec 7114 7010 7115
refl 7011
law 7117
subst 7111 7011 7110 7116 7118
* 563 519
s 7120
* 7121 1
= 7122 6966
imp 7123 89
all 7124
imp 7125 89
= 7105 7096
imp 7127 89
all 7128
imp 7129 89
* 7096 5
= 7105 7131
imp 7132 89
all 7133
imp 7134 89
imp 7130 7135
* 1308 790
s 7137
* 7138 1
= 7139 17
imp 7140 89
all 7141
imp 7142 89
= 7139 69
imp 7144 89
all 7145
imp 7146 89
imp 7143 7147
all 7148
* 561 512
s 7150
spec 249 7151 956
spec 7149 7010 7152
spec 7136 4610 7153
* 7151 17
= 7155 7010
spec 7124 17 956
mp 7156 7157 956
intro 7158
mp 7126 7154 7159
subst 7109 7110 7011 7119 7160
subst 7101 127 1 7102 7161
mp 7047 956 7162
intro 7163
mp 7042 7094 7164
intro 7165
dne 7166
subst 7009 7011 7015 7041 7167
intro 7168
gen 7169
mp 7001 7004 7170
intro 7171
mp 6991 956 7172
intro 7173
gen 7174
mp 6884 956 7175
intro 7176
dne 7177
mp 6975 956 7178
intro 7179
gen 7180
mp 6887 6960 7181
intro 7182
dne 7183
mp 6880 956 7184
intro 7185
gen 7186
mp 6798 6865 7187
intro 7188
dne 7189
intro 7190
intro 7191
gen 7192
mp 6813 6861 7193
mp 6801 6805 7194
intro 7195
intro 7196
gen 7197
gen 7198
mp 443 6794 7199
intro 7200
s 148
* 17 7202
+ 7203 5
* 112 7204
s 7205
= 7206 1
* 17 17
* 5 7208
* 1 7209
* 1 17
+ 7211 5863
+ 7210 7212
+ 51 7213
s 348
* 7215 7202
= 1 7216
= 7216 1
+ 51 5863
+ 51 7211
* 7219 7220
+ 51 5841
+ 51 5839
* 7222 7223
= 7224 1
+ 7210 5863
+ 7220 7226
* 5 5844
+ 7228 5841
+ 7223 7229
= 7230 1
+ 7211 7226
+ 51 7232
+ 5839 7229
+ 51 7234
= 7235 216
+ 7228 1
+ 5839 7237
+ 5839 1
+ 7228 7239
= 7238 7240
+ 5864 8
+ 5864 1
+ 5 7243
= 7242 7244
all 7245
spec 34 7211 956
spec 7246 7210 7247
spec 7241 5863 7248
refl 7233
law 7250
subst 7236 7232 7213 7249 7251
+ 7223 1
+ 51 7239
= 7253 7254
+ 5364 1
= 7256 6699
all 7257
spec 23 51 956
spec 7258 7211 7259
spec 7255 7226 7260
subst 7231 7233 7214 7252 7261
* 51 7220
* 5863 7220
+ 7263 7264
* 51 7223
* 5841 7223
+ 7266 7267
= 7268 1
+ 7220 7264
+ 7223 7267
= 7271 7253
= 7267 1
+ 5863 7210
+ 5841 1
+ 1 5841
= 7275 7276
spec 15 5863 956
spec 7277 7210 7278
* 5863 7211
+ 6161 7280
* 5841 51
* 5841 5839
+ 7282 7283
= 7284 1
+ 5863 7280
+ 5841 7283
= 7287 7275
= 7283 1
* 1 7208
* 5 7290
* 5 5843
* 17 7292
= 7293 1
* 64 7208
spec 6170 7208 6171
* 59 7208
* 69 5843
* 1 5843
= 7298 7299
= 70 7211
spec 66 5 956
spec 7301 1 7302
refl 7297
law 7304
subst 7300 59 64 7303 7305
= 1 7298
* 148 1
* 112 59
= 7308 7309
all 7310
spec 86 5 956
spec 7311 1 7312
spec 84 7208 7313
subst 7307 7297 7291 7314 7305
subst 7294 7297 7295 7306 7315
subst 7294 7295 7210 7296 7316
* 17 7211
* 5 7318
* 112 5839
* 17 7320
= 7321 70
= 7320 1
* 7211 17
* 5839 1
* 5 238
= 7325 7326
spec 85 17 5707
spec 7327 17 7328
* 70 17
* 148 112
= 7331 6356
= 238 6356
spec 66 17 956
spec 7333 1 7334
refl 7330
law 7336
subst 7332 70 7211 7335 7337
= 1 7331
spec 6100 1 6101
spec 7310 17 7340
subst 7339 7330 7318 7341 7337
subst 7323 7330 7324 7338 7342
subst 7323 7324 7290 7329 7343
refl 7319
law 7345
subst 7322 7318 7290 7344 7346
* 17 238
= 6188 7348
spec 7311 17 7312
spec 7349 7211 7350
subst 7289 7319 7291 7347 7351
subst 7289 7291 7210 7317 7352
refl 7286
law 7354
subst 7288 7280 7210 7353 7355
+ 1 7283
= 7284 7357
spec 53 5863 956
refl 7281
law 7360
subst 7358 6161 5863 7359 7361
subst 7285 7286 7274 7356 7362
* 5841 216
+ 7282 6188
= 7364 7365
* 5866 8
* 5866 5
+ 7368 6094
= 7367 7369
all 7370
spec 74 5863 956
spec 7371 51 7372
spec 7366 7211 7373
subst 7273 7281 7274 7363 7374
subst 7273 7274 7226 7279 7375
refl 7270
law 7377
subst 7272 7264 7226 7376 7378
+ 1 7267
= 7268 7380
= 7266 1
* 51 51
* 51 7211
+ 7383 7384
* 51 5839
+ 7383 7386
= 7387 1
+ 51 7384
+ 51 7386
= 7390 216
spec 56 7211 956
refl 7389
law 7393
subst 7391 7384 7211 7392 7394
+ 1 7386
= 7387 7396
spec 56 51 956
refl 7385
law 7399
subst 7397 7383 51 7398 7400
subst 7388 7389 7220 7395 7401
* 51 216
+ 7383 55
= 7403 7404
spec 6668 51 6669
spec 7405 7211 7406
subst 7382 7385 7220 7402 7407
refl 7265
law 7409
subst 7381 7263 7220 7408 7410
subst 7269 7270 7227 7379 7411
* 7222 1
+ 55 6188
= 7413 7414
spec 5368 5863 5369
spec 7415 7220 7416
subst 7225 7265 7227 7412 7417
subst 7225 7227 7214 7262 7418
* 7219 402
* 7222 7202
= 7421 7413
= 7202 1
+ 7211 51
+ 1 5839
= 7239 7425
spec 15 7211 956
spec 7426 51 7427
s 7211
+ 5839 51
= 1 7430
= 7430 1
+ 7211 0
s 7433
+ 5839 0
s 7435
= 7436 193
add0 7211
law 7438
refl 7434
law 7440
subst 7437 7433 7211 7439 7441
addS 7211 0
law 7443
subst 7432 7434 7429 7442 7444
refl 7424
law 7446
subst 7431 7424 7429 7445 7447
= 7202 193
refl 402
law 7450
subst 7449 70 7211 7335 7451
subst 7423 7429 7424 7448 7452
subst 7423 7424 7220 7428 7453
refl 7420
law 7455
subst 7422 402 7220 7454 7456
* 1 7202
= 7216 7458
= 7215 1
+ 5863 51
spec 7277 51 7278
s 5863
+ 5841 51
= 1 7464
= 7464 1
+ 5863 0
s 7467
+ 5841 0
s 7469
= 7470 193
add0 5863
law 7472
refl 7468
law 7474
subst 7471 7467 5863 7473 7475
addS 5863 0
law 7477
subst 7466 7468 7463 7476 7478
refl 7461
law 7480
subst 7465 7461 7463 7479 7481
= 7215 193
spec 7333 5 7334
refl 407
law 7485
subst 7483 69 5863 7484 7486
subst 7460 7463 7461 7482 7487
subst 7460 7461 7219 7462 7488
refl 408
law 7490
subst 7459 407 7219 7489 7491
subst 7218 7420 7221 7457 7492
subst 7218 7221 7214 7419 7493
subst 7217 408 7214 7494 7491
+ 7213 51
+ 5839 5841
+ 7228 7497
+ 7498 51
= 7499 1
+ 51 7212
+ 7210 7501
+ 7228 216
+ 51 7237
= 7503 7504
* 17 5869
+ 7506 8
+ 7506 1
+ 5 7508
= 7507 7509
all 7510
spec 34 7210 956
spec 7511 51 7512
spec 7505 7212 7513
+ 7212 51
+ 7210 7515
+ 7497 51
+ 7228 7517
= 7518 7237
= 7517 1
+ 7211 7219
+ 5839 216
= 7522 7254
spec 7246 51 7247
spec 7523 5863 7524
+ 7211 7461
+ 5839 7464
= 7527 7239
refl 7526
law 7529
subst 7528 7461 7219 7462 7530
+ 7497 1
+ 5839 7275
= 7532 7533
+ 5864 5
+ 7535 1
= 7536 7242
all 7537
spec 23 7211 956
spec 7538 5863 7539
spec 7534 51 7540
subst 7520 7526 7521 7531 7541
subst 7520 7521 7501 7525 7542
refl 7516
law 7544
subst 7519 7515 7501 7543 7545
+ 7498 1
+ 7228 7532
= 7547 7548
+ 7506 5
+ 7550 1
= 7551 7507
all 7552
spec 23 7210 956
spec 7553 7212 7554
spec 7549 51 7555
subst 7500 7516 7502 7546 7556
subst 7500 7502 7214 7514 7557
s 7213
= 1 7499
+ 7213 0
s 7561
+ 7498 0
s 7563
= 7564 193
add0 7213
law 7566
refl 7562
law 7568
subst 7565 7561 7213 7567 7569
addS 7213 0
law 7571
subst 7500 7562 7559 7570 7572
refl 7496
law 7574
subst 7560 7496 7559 7573 7575
= 7206 193
= 7205 1
* 1 5863
+ 7579 5
+ 1 7580
* 17 7581
* 5 5841
+ 7583 17
+ 5 7584
* 112 7585
= 7586 1
* 17 7580
+ 70 7588
* 112 7584
+ 148 7590
= 7591 1
+ 7211 7588
+ 5839 7590
= 7594 7239
= 7590 1
* 17 7579
+ 7597 69
* 112 7583
+ 7599 348
= 7600 1
+ 7210 69
+ 7228 348
= 7603 7237
refl 7602
law 7605
subst 7604 69 5863 7484 7606
+ 1 348
= 7600 7608
= 7599 1
* 17 5863
* 1 7611
* 5 6556
= 7613 59
= 6556 1
* 5863 17
spec 7349 17 7350
* 69 17
= 6562 6356
refl 7618
law 7620
subst 7619 69 5863 7484 7621
= 1 6562
* 348 1
* 112 70
= 7624 7625
spec 6100 5 6101
spec 7626 17 7627
subst 7623 7618 7611 7628 7621
subst 7615 7618 7616 7622 7629
subst 7615 7616 7209 7617 7630
refl 7612
law 7632
subst 7614 7611 7209 7631 7633
* 7211 5863
spec 7327 5863 7328
* 70 5863
* 148 5841
= 7638 5842
refl 7637
law 7640
subst 7639 70 7211 7335 7641
= 1 7638
spec 7310 5863 7340
subst 7643 7637 7597 7644 7641
subst 7610 7637 7635 7642 7645
subst 7610 7635 7612 7636 7646
subst 7610 7612 7210 7634 7647
refl 7598
law 7649
subst 7609 7597 7210 7648 7650
subst 7601 7602 7226 7607 7651
+ 7583 1
* 112 7653
+ 7599 238
= 7654 7655
spec 6067 7579 6068
spec 7656 5 7657
subst 7596 7598 7226 7652 7658
refl 7593
law 7660
subst 7595 7588 7226 7659 7661
+ 1 7590
= 7591 7663
refl 7589
law 7665
subst 7664 70 7211 7335 7666
subst 7592 7593 7232 7662 7667
spec 6067 1 6068
spec 5213 7580 7669
subst 7587 7589 7232 7668 7670
subst 7587 7232 7213 7249 7671
= 7205 238
= 7204 1
+ 7580 1
+ 7584 5
= 7676 1
+ 7579 13
+ 7583 8
+ 5 7653
= 7679 7680
* 17 5866
+ 7682 8
+ 7682 1
+ 5 7684
= 7683 7685
all 7686
spec 34 7579 956
spec 7687 1 7688
spec 7681 5 7689
+ 7579 8
+ 7583 18
= 7692 7653
refl 7691
law 7694
subst 7693 8 13 5413 7695
+ 7584 1
+ 7583 25
= 7697 7698
+ 7682 5
+ 7700 1
= 7701 7683
all 7702
spec 23 7579 956
spec 7703 5 7704
spec 7699 1 7705
subst 7677 7691 7678 7696 7706
subst 7677 7678 7581 7690 7707
= 7204 13
= 7203 1
* 5 7220
* 17 7223
= 7712 1
+ 5 7579
spec 4520 7579 4521
* 5 7211
+ 5197 7716
* 17 5839
+ 5200 7718
= 7719 1
+ 5 7716
+ 17 7718
= 7722 25
= 7718 1
* 64 17
spec 6170 17 6171
* 59 17
* 69 112
= 7728 6356
refl 7727
law 7730
subst 7729 59 64 7303 7731
= 1 7728
spec 84 17 7313
subst 7733 7727 7716 7734 7731
subst 7724 7727 7725 7732 7735
subst 7724 7725 7579 7726 7736
refl 7721
law 7738
subst 7723 7716 7579 7737 7739
+ 1 7718
= 7719 7741
refl 7717
law 7743
subst 7742 5197 5 5223 7744
subst 7720 7721 7714 7740 7745
spec 5230 7211 5231
subst 7713 7717 7714 7746 7747
subst 7713 7714 7580 7715 7748
= 7203 70
refl 403
law 7751
subst 7750 402 7220 7454 7752
subst 7710 7711 7580 7749 7753
refl 404
law 7755
subst 7709 403 7580 7754 7756
subst 7674 7675 7581 7708 7757
refl 405
law 7759
subst 7673 404 7581 7758 7760
subst 7578 7582 7213 7672 7761
refl 406
law 7763
subst 7577 405 7213 7762 7764
subst 7207 7559 7496 7576 7765
subst 7207 7496 7214 7558 7766
subst 7207 7214 408 7495 7767
gen 7768
gen 7769
gen 7770
mp 412 7201 7771
intro 7772
* 801 5
* 7151 1
s 7775
= 7774 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
= 58 364
imp 7784 89
all 7785
spec 3271 193 956
spec 220 1 956
mp 220 7787 7788
= 113 127
imp 7790 89
all 7791
imp 7792 89
imp 635 186
imp 884 7794
spec 6846 17 6847
spec 7795 112 7796
+ 193 5
= 7798 17
spec 421 5 956
+ 6 17
= 7801 1
+ 51 13
+ 168 5
= 1 7804
= 7804 1
+ 51 17
+ 7807 5
= 7808 1
+ 51 18
= 7810 216
refl 6699
law 7812
subst 7811 8 13 5413 7813
+ 7807 1
+ 51 25
= 7815 7816
spec 7258 5 7259
spec 7817 1 7818
subst 7809 6699 7803 7814 7819
= 7804 13
= 168 1
+ 5 51
spec 4520 51 4521
+ 17 51
= 1 7825
= 7825 1
+ 5 0
s 7828
s 1051
= 7830 193
add0 5
law 7832
refl 7829
law 7834
subst 7831 7828 5 7833 7835
addS 5 0
law 7837
subst 7827 7829 6 7836 7838
refl 7823
law 7840
subst 7826 7823 6 7839 7841
subst 7822 7823 5364 7824 7842
refl 7
law 7844
subst 7821 6 5364 7843 7845
subst 7806 7256 7803 7820 7846
subst 7805 7 7803 7847 7845
+ 216 5
spec 7258 1 7259
spec 7257 5 7850
= 7801 42
= 6 1
+ 1 51
spec 15 1 956
spec 14 51 7855
= 1 7823
= 7823 1
+ 1 0
s 7859
= 7829 193
add0 1
law 7862
refl 7860
law 7864
subst 7861 7859 1 7863 7865
addS 1 0
law 7867
subst 7858 7860 193 7866 7868
refl 7854
law 7870
subst 7857 7854 193 7869 7871
subst 7853 7854 216 7856 7872
refl 7798
law 7874
subst 7852 193 216 7873 7875
subst 7802 7849 7803 7851 7876
subst 7802 7803 7 7848 7877
subst 7802 7 17 956 7878
mp 7799 7800 7879
intro 7880
mp 423 7797 7881
mp 7793 7882 956
mp 4542 7789 7883
* 3437 5
s 7122
= 7885 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
* 801 1
* 800 800
* 800 7895
s 7896
= 7894 7897
imp 7898 89
all 7899
= 216 800
imp 7901 89
all 7902
imp 7903 89
spec 346 380 956
= 216 568
imp 7906 89
all 7907
imp 7908 89
imp 229 7909
imp 1207 7910
spec 236 168 956
spec 7911 364 7912
mp 4712 7913 4740
mp 3318 7914 956
mp 7904 7905 7915
* 1547 5
s 7105
= 7917 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
* 561 17
* 561 3436
* 7926 7927
+ 7928 5
* 3437 7929
= 7930 7886
imp 7931 89
all 7932
imp 7933 89
* 283 5
* 283 800
* 7935 7936
+ 7937 1
spec 7923 7938 956
* 801 7938
* 7151 7937
s 7941
= 7940 7942
spec 7932 7937 956
= 7930 1
* 801 7937
+ 7946 7894
* 3437 7928
+ 7948 7885
= 7949 1
+ 7946 7897
* 3436 3436
* 3436 7952
s 7953
+ 7948 7954
= 7955 1
* 513 7937
s 7957
+ 7946 7958
* 3326 7928
s 7960
+ 7948 7961
= 7962 1
+ 801 513
* 7964 7937
s 7965
+ 3437 3326
* 7967 7928
s 7968
* 1 7928
s 7970
= 7969 7971
= 1 7121
= 7121 1
+ 283 168
* 7975 512
s 7976
+ 561 283
* 7978 519
s 7979
= 7980 1
+ 800 513
s 7982
= 1 7967
+ 3437 1
+ 3436 1
s 7986
= 7985 7987
spec 11 800 956
spec 7988 513 7989
refl 7964
law 7991
subst 7984 7964 7983 7990 7992
= 7980 193
* 7978 1
+ 571 288
= 7995 7996
+ 563 5
* 7998 1
+ 3962 59
= 7999 8000
all 8001
spec 80 283 956
spec 8002 168 8003
spec 7997 512 8004
refl 7977
law 8006
subst 7994 7976 7982 8005 8007
subst 7981 7983 7964 7993 8008
* 1 519
s 8010
= 7121 8011
+ 283 17
s 8013
= 1 7978
addS 283 17
law 8016
refl 7975
law 8018
subst 8015 7975 8014 8017 8019
= 563 193
+ 561 112
= 1 8022
refl 8013
law 8024
subst 8023 8013 127 956 8025
refl 561
law 8027
subst 8021 127 8013 8026 8028
subst 5376 8014 7975 8020 8029
refl 7151
law 8031
subst 8012 561 7975 8030 8032
subst 7974 7977 7964 8009 8033
subst 7973 7151 7964 8034 8032
refl 7966
law 8036
subst 7972 7964 7151 8035 8037
+ 7946 7957
s 8039
+ 7948 7960
s 8041
= 8042 193
= 1 7968
* 7967 1
* 3437 1
* 3326 1
+ 8046 8047
= 8045 8048
+ 1547 5
* 8050 1
* 1547 1
+ 8052 59
= 8051 8053
all 8054
spec 80 801 956
spec 8055 513 8056
spec 8049 7937 8057
refl 7965
law 8059
subst 8044 7965 8039 8058 8060
refl 8040
law 8062
subst 8043 8039 7965 8061 8063
addS 7946 7957
law 8065
subst 7963 8040 7966 8064 8066
subst 7963 7966 7942 8038 8067
+ 7948 193
= 7955 8069
= 1 7960
= 7960 1
* 168 7935
* 512 7936
* 8073 8074
* 519 7927
* 1 8076
= 8077 7953
* 283 7926
= 1 8079
= 8079 1
* 168 5
* 283 8082
* 283 17
* 561 8084
= 8085 571
refl 8083
law 8087
subst 8086 8082 512 956 8088
+ 7583 5839
+ 5863 8090
+ 5 8091
= 1 8085
= 8085 1
+ 5 5863
* 6008 8095
* 5346 5846
= 8097 1
+ 8095 8090
+ 5846 1
+ 17 7275
= 8100 8101
spec 1713 5863 1714
spec 8102 8090 8103
* 51 8095
* 112 8095
+ 8105 8106
* 51 5846
* 127 5846
+ 8108 8109
= 8110 1
+ 8095 8106
+ 5846 8109
= 8113 8100
= 8109 1
+ 5839 7583
+ 1 5864
= 7243 8117
spec 15 5839 956
spec 8118 7583 8119
* 112 5863
+ 148 8121
* 127 5841
+ 146 8123
= 8124 1
+ 5839 8121
+ 5864 8123
= 8127 7243
= 8123 1
* 5 348
* 17 5834
= 8131 70
refl 8130
law 8133
subst 8132 348 5841 6261 8134
* 5839 17
* 5864 1
* 17 5710
= 8137 8138
spec 7311 112 7312
spec 8139 17 8140
* 148 17
* 146 112
= 8143 6356
refl 8142
law 8145
subst 8144 148 5839 6597 8146
= 1 8143
* 146 1
* 127 70
= 8149 8150
spec 6572 5 6573
spec 8151 17 8152
subst 8148 8142 8121 8153 8146
subst 8129 8142 8136 8147 8154
subst 8129 8136 8130 8141 8155
subst 8129 8130 7583 8135 8156
refl 8126
law 8158
subst 8128 8121 7583 8157 8159
+ 1 8123
= 8124 8161
refl 8122
law 8163
subst 8162 148 5839 6597 8164
subst 8125 8126 8116 8160 8165
* 127 25
+ 146 5710
= 8167 8168
* 364 8
+ 5712 5361
= 8170 8171
all 8172
spec 74 112 956
spec 8173 5 8174
spec 8169 5863 8175
subst 8115 8122 8116 8166 8176
subst 8115 8116 8090 8120 8177
refl 8112
law 8179
subst 8114 8106 8090 8178 8180
+ 1 8109
= 8110 8182
= 8108 1
* 51 5863
+ 5672 8185
+ 4719 6643
= 8187 1
+ 5 8185
+ 17 6643
= 8190 25
spec 56 5863 956
refl 8189
law 8193
subst 8191 8185 5863 8192 8194
+ 1 6643
= 8187 8196
refl 8186
law 8198
subst 8197 5672 5 6657 8199
subst 8188 8189 8095 8195 8200
spec 6664 5863 6670
subst 8184 8186 8095 8201 8202
refl 8107
law 8204
subst 8183 8105 8095 8203 8205
subst 8111 8112 8099 8181 8206
spec 6765 8095 6766
subst 8098 8107 8099 8207 8208
subst 8098 8099 8092 8104 8209
* 6008 8082
* 5346 8084
= 8212 6763
= 8084 1
* 7807 5
* 6008 17
= 8216 1
+ 5672 69
+ 4719 348
= 8219 1
+ 5 69
+ 17 348
= 8222 25
refl 8221
law 8224
subst 8223 69 5863 7484 8225
= 8219 7608
refl 8218
law 8228
subst 8227 5672 5 6657 8229
subst 8220 8221 8095 8226 8230
= 6744 6747
spec 5368 17 5369
spec 8232 5 8233
subst 8217 8218 8095 8231 8234
= 8084 7211
= 283 1
spec 2895 51 2896
= 1 6216
= 6216 1
= 6220 193
refl 7830
law 8242
subst 8241 1051 17 1053 8243
addS 17 0
law 8245
subst 8240 7830 168 8244 8246
refl 7825
law 8248
subst 8239 7825 168 8247 8249
subst 8237 7825 7807 8238 8250
refl 8082
law 8252
subst 8236 168 7807 8251 8253
subst 8214 8215 8095 8235 8254
refl 8211
law 8256
subst 8213 8082 8095 8255 8257
* 1 8084
= 8085 8259
subst 8260 283 6008 6233 8088
subst 8094 8211 8096 8258 8261
subst 8094 8096 8092 8210 8262
subst 8093 8083 8092 8263 8088
+ 5 5839
* 7807 8265
+ 17 5864
* 6008 8267
= 8268 1
+ 5863 7583
+ 8265 8270
+ 5841 7682
+ 8267 8272
= 8273 1
+ 5839 8270
+ 5 8275
+ 5864 8272
+ 17 8277
= 8278 25
= 8277 1
+ 5863 8116
+ 5864 7682
+ 5841 8282
= 8283 7275
refl 8281
law 8285
subst 8284 8116 8090 8120 8286
+ 5864 7275
+ 5841 7243
= 8288 8289
+ 5979 8
+ 5979 1
+ 5 8292
= 8291 8293
all 8294
spec 34 5839 956
spec 8295 5863 8296
spec 8290 7583 8297
subst 8280 8281 8091 8287 8298
refl 8276
law 8300
subst 8279 8275 8091 8299 8301
+ 8267 1
+ 17 7243
= 8303 8304
spec 1713 5839 1714
spec 8305 8270 8306
subst 8274 8276 8092 8302 8307
* 51 8265
* 17 8265
+ 8309 8310
* 51 8267
* 112 8267
+ 8312 8313
= 8314 1
+ 8265 8310
+ 8267 8313
= 8317 8303
= 8313 1
+ 69 7718
* 112 5864
+ 348 8321
= 8322 1
+ 5863 7718
+ 5841 8321
= 8325 7275
= 8321 1
* 5863 112
spec 7349 112 7350
* 348 127
= 8330 5702
refl 7728
law 8332
subst 8331 69 5863 7484 8333
= 1 8330
spec 7626 112 7627
subst 8335 7728 7718 8336 8333
subst 8327 7728 8328 8334 8337
subst 8327 8328 7583 8329 8338
refl 8324
law 8340
subst 8326 7718 7583 8339 8341
+ 1 8321
= 8322 8343
refl 8320
law 8345
subst 8344 69 5863 7484 8346
subst 8323 8324 8270 8342 8347
* 112 25
+ 348 238
= 8349 8350
spec 6067 5 6068
spec 8351 5839 8352
subst 8319 8320 8270 8348 8353
refl 8316
law 8355
subst 8318 8310 8270 8354 8356
+ 1 8313
= 8314 8358
= 8312 1
+ 5672 7386
* 51 5864
+ 4719 8362
= 8363 1
+ 5 7386
+ 17 8362
= 8366 25
spec 56 5839 956
refl 8365
law 8369
subst 8367 7386 5839 8368 8370
+ 1 8362
= 8363 8372
refl 8361
law 8374
subst 8373 5672 5 6657 8375
subst 8364 8365 8265 8371 8376
spec 6664 5839 6670
subst 8360 8361 8265 8377 8378
refl 8311
law 8380
subst 8359 8309 8265 8379 8381
subst 8315 8316 8271 8357 8382
spec 8232 8265 8233
subst 8269 8311 8271 8383 8384
subst 8269 8271 8092 8308 8385
* 7807 7935
* 6008 7926
= 8388 6744
= 7926 1
* 6008 5
* 5346 17
= 8392 1
+ 5672 148
+ 4719 146
= 8395 1
+ 5 148
+ 17 146
= 8398 25
refl 8397
law 8400
subst 8399 148 5839 6597 8401
+ 1 146
= 8395 8403
refl 8394
law 8405
subst 8404 5672 5 6657 8406
subst 8396 8397 8265 8402 8407
spec 6765 5 6766
subst 8393 8394 8265 8408 8409
= 7926 7211
refl 7935
law 8412
subst 8411 283 6008 6233 8413
subst 8390 8391 8265 8410 8414
refl 8387
law 8416
subst 8389 7935 8265 8415 8417
* 1 7926
= 8079 8419
refl 8073
law 8421
subst 8420 168 7807 8251 8422
subst 8081 8387 8266 8418 8423
subst 8081 8266 8092 8386 8424
subst 8081 8092 8083 8264 8425
subst 8081 8083 800 8089 8426
subst 8080 8073 800 8427 8422
* 3436 1
= 8429 7953
= 1 8076
= 8076 1
* 512 283
* 8433 800
* 519 561
* 8435 3436
* 1 3436
= 8436 8437
* 519 1
= 8439 8010
spec 66 512 956
spec 8440 283 8441
refl 8434
law 8443
subst 8438 8433 800 8442 8444
= 1 8436
* 8435 1
* 519 571
= 8447 8448
* 690 5
* 8450 1
* 690 59
= 8451 8452
all 8453
spec 86 512 956
spec 8454 283 8455
spec 8449 800 8456
subst 8446 8434 8074 8457 8444
subst 8432 8434 7895 8445 8458
refl 8074
law 8460
subst 8431 8074 7895 8459 8461
refl 7896
law 8463
subst 8430 7895 8074 8462 8464
subst 8078 800 8073 8428 8465
* 7926 1
* 3326 8467
* 8079 8439
= 8468 8469
* 4821 59
* 690 1
* 568 8472
= 8471 8473
all 8474
* 3958 59
* 2546 70
= 8476 8477
all 8478
all 8479
spec 354 168 956
spec 8480 512 8481
spec 8475 7935 8482
spec 8470 7936 8483
subst 8072 8075 7896 8466 8484
refl 7957
law 8486
subst 8071 7957 7896 8485 8487
refl 7951
law 8489
subst 8070 7896 7957 8488 8490
subst 7956 7959 7942 8068 8491
+ 7948 1
= 7949 8493
refl 7947
law 8495
subst 8494 7894 7897 956 8496
subst 7950 7951 7942 8492 8497
+ 7928 1
* 3437 8499
+ 7948 8046
= 8500 8501
* 1547 8
+ 7917 8052
= 8503 8504
all 8505
spec 74 801 956
spec 8506 7937 8507
spec 8502 1 8508
subst 7945 7947 7942 8498 8509
mp 7943 7944 8510
intro 8511
mp 7934 7939 8512
intro 8513
mp 7925 956 8514
intro 8515
gen 8516
mp 7900 7916 8517
intro 8518
dne 8519
mp 7893 956 8520
intro 8521
gen 8522
mp 7786 7884 8523
intro 8524
dne 8525
mp 7783 956 8526
intro 8527
gen 8528
mp 378 956 8529
intro 8530
dne 8531
intro 8532
intro 8533
intro 8534
intro 8535
gen 8536
gen 8537
gen 8538
gen 8539
mp 401 7773 8540
intro 8541
* 5834 69
= 8543 1
* 112 83
* 112 69
* 127 8546
= 8547 1
* 112 6169
* 146 148
= 1 8550
spec 8151 70 8152
refl 350
law 8553
subst 8551 350 8549 8552 8554
= 8547 5710
= 8546 1
* 17 148
= 1 8558
= 8558 1
= 8558 70
refl 6169
law 8562
subst 8561 70 7211 7335 8563
subst 8560 7716 7579 7737 8564
subst 8559 6169 7579 8565 8563
* 17 64
= 8121 1
* 1 69
= 8130 59
refl 8569
law 8571
subst 8570 69 5863 7484 8572
* 7211 5
spec 7327 5 7328
* 70 5
= 8142 7211
refl 8576
law 8578
subst 8577 70 7211 7335 8579
= 1 8142
spec 7310 5 7340
subst 8581 8576 8567 8582 8579
subst 8568 8576 8574 8580 8583
subst 8568 8574 8569 8575 8584
subst 8568 8569 7579 8573 8585
= 8546 238
refl 83
law 8588
subst 8587 59 64 7303 8589
subst 8557 8567 7579 8586 8590
subst 8557 7579 6169 8566 8591
refl 8545
law 8593
subst 8556 83 6169 8592 8594
subst 8548 8549 350 8555 8595
spec 6571 59 6574
subst 8544 8545 350 8596 8597
gen 8598
gen 8599
gen 8600
gen 8601
mp 355 8542 8602
intro 8603
spec 337 1 956
mp 229 8605 956
* 168 1
* 17 7208
s 8608
= 8607 8609
imp 8610 89
all 8611
imp 8612 89
s 59
* 6 8614
= 8615 341
spec 8611 8614 956
s 64
* 193 8618
* 1 1
* 1 8620
s 8621
= 8619 8622
subst 1039 5 193 956 1041
s 6
* 6 5
s 8626
* 8625 8627
= 8628 1
+ 8620 8621
+ 8620 8630
+ 8620 8631
+ 1 8632
+ 1 8633
+ 1 8634
+ 51 8635
+ 51 8636
* 193 193
* 193 8638
s 8639
* 6 6
* 6 8641
s 8642
= 1 8643
= 8643 1
+ 8636 51
+ 339 340
+ 339 8647
+ 339 8648
+ 5 8649
+ 5 8650
+ 5 8651
+ 51 8652
+ 8653 51
= 8654 1
+ 8635 51
+ 51 8656
+ 8652 51
+ 51 8658
= 8659 216
= 8658 1
+ 51 8634
+ 1 8662
spec 6700 8634 6702
+ 8634 51
+ 1 8665
+ 8651 51
+ 5 8667
= 8668 8
= 8667 1
+ 51 8633
+ 1 8671
spec 6700 8633 6702
+ 8633 51
+ 1 8674
+ 8650 51
+ 5 8676
= 8677 8
= 8676 1
+ 51 8632
+ 1 8680
spec 6700 8632 6702
+ 8632 51
+ 1 8683
+ 8649 51
+ 5 8685
= 8686 8
= 8685 1
+ 51 8631
+ 8620 8689
+ 339 216
+ 339 1
+ 51 8692
= 8691 8693
+ 7208 8
+ 7208 1
+ 5 8696
= 8695 8697
all 8698
spec 34 8620 956
spec 8699 51 8700
spec 8694 8631 8701
+ 8631 51
+ 8620 8703
+ 8648 51
+ 339 8705
= 8706 8692
= 8705 1
+ 51 8630
+ 8620 8709
spec 8694 8630 8701
+ 8630 51
+ 8620 8712
+ 8647 51
+ 339 8714
= 8715 8692
= 8714 1
+ 51 8621
+ 8620 8718
spec 8694 8621 8701
+ 8621 51
+ 8620 8721
+ 340 51
+ 339 8723
= 8724 8692
+ 340 1
+ 1 340
= 8726 8727
spec 15 8621 956
spec 8728 51 8729
refl 8722
law 8731
subst 8725 8721 8718 8730 8732
+ 8647 1
+ 339 8726
= 8734 8735
+ 7208 5
+ 8737 1
= 8738 8695
all 8739
spec 23 8620 956
spec 8740 8621 8741
spec 8736 51 8742
subst 8717 8722 8719 8733 8743
subst 8717 8719 8709 8720 8744
refl 8713
law 8746
subst 8716 8712 8709 8745 8747
+ 8648 1
+ 339 8734
= 8749 8750
spec 8740 8630 8741
spec 8751 51 8752
subst 8708 8713 8710 8748 8753
subst 8708 8710 8689 8711 8754
refl 8704
law 8756
subst 8707 8703 8689 8755 8757
+ 8649 1
+ 339 8749
= 8759 8760
spec 8740 8631 8741
spec 8761 51 8762
subst 8688 8704 8690 8758 8763
subst 8688 8690 8680 8702 8764
refl 8684
law 8766
subst 8687 8683 8680 8765 8767
+ 8650 1
+ 5 8759
= 8769 8770
spec 22 8632 5147
spec 8771 51 8772
subst 8679 8684 8681 8768 8773
subst 8679 8681 8671 8682 8774
refl 8675
law 8776
subst 8678 8674 8671 8775 8777
+ 8651 1
+ 5 8769
= 8779 8780
spec 22 8633 5147
spec 8781 51 8782
subst 8670 8675 8672 8778 8783
subst 8670 8672 8662 8673 8784
refl 8666
law 8786
subst 8669 8665 8662 8785 8787
+ 8652 1
+ 5 8779
= 8789 8790
spec 22 8634 5147
spec 8791 51 8792
subst 8661 8666 8663 8788 8793
subst 8661 8663 8636 8664 8794
refl 8657
law 8796
subst 8660 8656 8636 8795 8797
+ 8653 1
+ 51 8789
= 8799 8800
spec 7258 8635 7259
spec 8801 51 8802
subst 8655 8657 8637 8798 8803
s 8636
= 1 8654
+ 8636 0
s 8807
+ 8653 0
s 8809
= 8810 193
add0 8636
law 8812
refl 8808
law 8814
subst 8811 8807 8636 8813 8815
addS 8636 0
law 8817
subst 8655 8808 8805 8816 8818
refl 8646
law 8820
subst 8806 8646 8805 8819 8821
= 8643 193
= 8642 1
+ 1 8620
+ 1 8825
+ 51 8826
* 216 8827
+ 5 339
+ 5 8829
+ 51 8830
* 5364 8831
= 8832 1
+ 1 8631
+ 8827 8834
+ 5 8648
+ 8831 8836
= 8837 1
+ 8826 8834
+ 51 8839
+ 8830 8836
+ 51 8841
= 8842 216
= 8841 1
+ 8825 8834
+ 1 8845
+ 8829 8836
+ 5 8847
= 8848 8
= 8847 1
+ 8620 8834
+ 1 8851
+ 339 8836
+ 5 8853
= 8854 8
+ 339 8
+ 5 8692
= 8856 8857
spec 8699 1 8700
spec 8858 8631 8859
refl 8852
law 8861
subst 8855 8851 8633 8860 8862
+ 8829 1
= 8864 8857
spec 22 8620 5147
spec 8865 8834 8866
subst 8850 8852 8634 8863 8867
refl 8846
law 8869
subst 8849 8845 8634 8868 8870
+ 8830 1
+ 5 8864
= 8872 8873
spec 22 8825 5147
spec 8874 8834 8875
subst 8844 8846 8635 8871 8876
refl 8840
law 8878
subst 8843 8839 8635 8877 8879
+ 8831 1
+ 51 8872
= 8881 8882
spec 7258 8826 7259
spec 8883 8834 8884
subst 8838 8840 8636 8880 8885
* 51 8827
* 1 8827
+ 8887 8888
* 51 8831
* 5 8831
+ 8890 8891
= 8892 1
+ 8827 8888
+ 8831 8891
= 8895 8881
= 8891 1
* 1 8826
+ 52 8898
* 5 8830
+ 5197 8900
= 8901 1
+ 1 8898
+ 5 8900
= 8904 8
= 8900 1
* 1 8825
+ 8620 8907
* 5 8829
+ 339 8909
= 8910 8692
* 5 8
+ 339 59
= 8912 8913
spec 73 1 5251
spec 8914 8620 8915
refl 8908
law 8917
subst 8911 8907 8630 8916 8918
spec 8914 8825 8915
subst 8906 8908 8631 8919 8920
refl 8903
law 8922
subst 8905 8898 8631 8921 8923
+ 1 8900
= 8901 8925
refl 8899
law 8927
subst 8926 52 1 5259 8928
subst 8902 8903 8834 8924 8929
spec 5266 8826 5267
subst 8897 8899 8834 8930 8931
refl 8894
law 8933
subst 8896 8888 8834 8932 8934
+ 1 8891
= 8892 8936
= 8890 1
* 51 8826
+ 7383 8939
* 51 8830
+ 7383 8941
= 8942 1
+ 51 8939
+ 51 8941
= 8945 216
= 8941 1
* 51 8825
+ 55 8948
* 51 8829
+ 5672 8950
= 8951 1
+ 1 8948
+ 5 8950
= 8954 8
= 8950 1
* 51 8620
+ 55 8957
* 51 339
+ 5672 8959
= 8960 1
+ 1 8957
+ 5 8959
= 8963 8
spec 56 8620 956
refl 8962
law 8966
subst 8964 8957 8620 8965 8967
+ 1 8959
= 8960 8969
refl 8958
law 8971
subst 8970 55 1 5769 8972
subst 8961 8962 8825 8968 8973
spec 6668 1 6669
spec 6667 8620 8975
subst 8956 8958 8825 8974 8976
refl 8953
law 8978
subst 8955 8948 8825 8977 8979
+ 1 8950
= 8951 8981
refl 8949
law 8983
subst 8982 55 1 5769 8984
subst 8952 8953 8826 8980 8985
spec 6667 8825 8975
subst 8947 8949 8826 8986 8987
refl 8944
law 8989
subst 8946 8939 8826 8988 8990
+ 1 8941
= 8942 8992
refl 8940
law 8994
subst 8993 7383 51 7398 8995
subst 8943 8944 8827 8991 8996
spec 7405 8826 7406
subst 8938 8940 8827 8997 8998
refl 8889
law 9000
subst 8937 8887 8827 8999 9001
subst 8893 8894 8835 8935 9002
spec 5368 1 5369
spec 5367 8827 9004
subst 8833 8889 8835 9003 9005
subst 8833 8835 8636 8886 9006
* 216 8638
* 5364 8641
= 9009 5365
= 8641 1
* 216 216
* 5364 5364
= 9013 1
+ 216 8825
spec 7257 8825 7850
* 1 216
+ 7403 9017
* 51 5364
* 5 5364
+ 9019 9020
= 9021 1
+ 216 9017
+ 5364 9020
= 9024 7256
= 9020 1
+ 52 8620
+ 5197 339
+ 1 339
= 9028 9029
refl 9027
law 9031
subst 9030 52 1 5259 9032
spec 5266 1 5267
subst 9026 9027 8825 9033 9034
refl 9023
law 9036
subst 9025 9017 8825 9035 9037
+ 1 9020
= 9021 9039
= 9019 1
+ 7383 5672
= 9042 1
+ 51 55
+ 51 5672
= 9045 216
refl 9044
law 9047
subst 9046 55 1 5769 9048
+ 1 5672
= 9042 9050
refl 7404
law 9052
subst 9051 7383 51 7398 9053
subst 9043 9044 216 9049 9054
spec 7405 1 7406
subst 9041 7404 216 9055 9056
refl 9018
law 9058
subst 9040 7403 216 9057 9059
subst 9022 9023 9015 9038 9060
spec 5367 216 9004
subst 9014 9018 9015 9061 9062
subst 9014 9015 8827 9016 9063
* 216 193
* 5364 6
= 9066 5365
refl 9065
law 9068
subst 9067 193 216 7873 9069
* 1 6
= 8641 9071
refl 8638
law 9073
subst 9072 193 216 7873 9074
subst 9011 9065 9012 9070 9075
subst 9011 9012 8827 9064 9076
refl 9008
law 9078
subst 9010 8638 8827 9077 9079
* 1 8641
= 8642 9081
refl 8639
law 9083
subst 9082 193 216 7873 9084
subst 8824 9008 8828 9080 9085
subst 8824 8828 8636 9007 9086
refl 8640
law 9088
subst 8823 8639 8636 9087 9089
subst 8645 8805 8646 8822 9090
subst 8645 8646 8637 8804 9091
subst 8644 8640 8637 9092 9089
+ 51 216
+ 51 8825
* 9094 9095
+ 51 5364
+ 51 8829
* 9097 9098
= 9099 1
+ 1 8834
+ 51 9101
+ 9095 9102
+ 5 8836
+ 51 9104
+ 9098 9105
= 9106 1
+ 8825 9102
+ 51 9108
+ 8829 9105
+ 51 9110
= 9111 216
= 9110 1
+ 8620 9102
+ 1 9114
+ 339 9105
+ 5 9116
= 9117 8
= 9116 1
+ 8620 9101
+ 51 9120
+ 339 9104
+ 51 9122
= 9123 216
= 9122 1
spec 8858 8834 8859
subst 9125 8852 8634 8863 9126
refl 9121
law 9128
subst 9124 9120 8634 9127 9129
spec 8694 9101 8701
subst 9119 9121 8662 9130 9131
refl 9115
law 9133
subst 9118 9114 8662 9132 9134
spec 8865 9102 8866
subst 9113 9115 8663 9135 9136
subst 9113 8663 8636 8664 9137
refl 9109
law 9139
subst 9112 9108 8636 9138 9140
+ 9098 1
+ 51 8864
= 9142 9143
spec 7258 8825 7259
spec 9144 9102 9145
subst 9107 9109 8637 9141 9146
* 51 9095
* 216 9095
+ 9148 9149
* 51 9098
* 5364 9098
+ 9151 9152
= 9153 1
+ 9095 9149
+ 9098 9152
= 9156 9142
= 9152 1
+ 1 8630
+ 9095 9159
+ 5 8647
+ 9098 9161
= 9162 1
+ 8825 9159
+ 51 9164
+ 8829 9161
+ 51 9166
= 9167 216
= 9166 1
+ 8620 9159
+ 1 9170
+ 339 9161
+ 5 9172
= 9173 8
spec 8858 8630 8859
refl 9171
law 9176
subst 9174 9170 8834 9175 9177
spec 8865 9159 8866
subst 9169 9171 9101 9178 9179
refl 9165
law 9181
subst 9168 9164 9101 9180 9182
spec 9144 9159 9145
subst 9163 9165 9102 9183 9184
* 1 9095
+ 9148 9186
* 5 9098
+ 9151 9188
= 9189 1
+ 9095 9186
+ 9098 9188
= 9192 9142
= 9188 1
+ 52 8907
+ 5197 8909
= 9196 1
+ 1 8907
+ 5 8909
= 9199 8
refl 9198
law 9201
subst 9200 8907 8630 8916 9202
+ 1 8909
= 9196 9204
refl 9195
law 9206
subst 9205 52 1 5259 9207
subst 9197 9198 9159 9203 9208
spec 5266 8825 5267
subst 9194 9195 9159 9209 9210
refl 9191
law 9212
subst 9193 9186 9159 9211 9213
+ 1 9188
= 9189 9215
= 9151 1
+ 7383 8948
+ 7383 8950
= 9219 1
+ 51 8948
+ 51 8950
= 9222 216
refl 9221
law 9224
subst 9223 8948 8825 8977 9225
= 9219 8981
refl 9218
law 9228
subst 9227 7383 51 7398 9229
subst 9220 9221 9095 9226 9230
spec 7405 8825 7406
subst 9217 9218 9095 9231 9232
refl 9187
law 9234
subst 9216 9148 9095 9233 9235
subst 9190 9191 9160 9214 9236
spec 5367 9095 9004
subst 9158 9187 9160 9237 9238
subst 9158 9160 9102 9185 9239
refl 9155
law 9241
subst 9157 9149 9102 9240 9242
+ 1 9152
= 9153 9244
refl 9150
law 9246
subst 9245 9148 9095 9233 9247
subst 9154 9155 9103 9243 9248
* 9097 1
+ 55 5365
= 9250 9251
spec 5368 216 5369
spec 9252 9095 9253
subst 9100 9150 9103 9249 9254
subst 9100 9103 8637 9147 9255
* 193 1
s 9257
* 9094 9258
* 9097 8627
= 9260 9250
= 8627 1
+ 8825 51
+ 8829 51
= 9264 1
+ 51 8620
+ 1 9266
spec 6700 8620 6702
+ 8620 51
+ 1 9269
+ 339 51
+ 5 9271
= 9272 8
= 8692 9029
spec 15 8620 956
spec 9274 51 9275
refl 9270
law 9277
subst 9273 9269 9266 9276 9278
spec 8865 51 8866
subst 9265 9270 9267 9279 9280
subst 9265 9267 9095 9268 9281
s 8825
= 1 9264
+ 8825 0
s 9285
+ 8829 0
s 9287
= 9288 193
add0 8825
law 9290
refl 9286
law 9292
subst 9289 9285 8825 9291 9293
addS 8825 0
law 9295
subst 9265 9286 9283 9294 9296
refl 9263
law 9298
subst 9284 9263 9283 9297 9299
= 8627 193
= 8626 1
* 216 1
* 5364 5
= 9304 1
+ 55 8620
+ 5672 339
= 9307 9029
refl 9306
law 9309
subst 9308 55 1 5769 9310
spec 5367 1 9004
subst 9305 9306 8825 9311 9312
= 8626 64
refl 9257
law 9315
subst 9314 193 216 7873 9316
subst 9302 9303 8825 9313 9317
refl 9258
law 9319
subst 9301 9257 8825 9318 9320
subst 9262 9283 9263 9300 9321
subst 9262 9263 9095 9282 9322
refl 9259
law 9324
subst 9261 9258 9095 9323 9325
* 1 8627
= 8628 9327
s 193
= 8625 1
+ 216 51
+ 5364 51
= 9332 1
+ 51 7854
+ 51 7823
= 9335 216
refl 9334
law 9337
subst 9336 7854 216 7856 9338
spec 7257 51 7850
subst 9333 9334 9094 9339 9340
s 216
= 1 9332
+ 216 0
s 9344
+ 5364 0
s 9346
= 9347 193
add0 216
law 9349
refl 9345
law 9351
subst 9348 9344 216 9350 9352
addS 216 0
law 9354
subst 9333 9345 9342 9353 9355
refl 9331
law 9357
subst 9343 9331 9342 9356 9358
= 8625 193
refl 9329
law 9361
subst 9360 193 216 7873 9362
subst 9330 9342 9331 9359 9363
subst 9330 9331 9094 9341 9364
* 9329 9258
refl 9366
law 9367
subst 9328 9329 9094 9365 9368
subst 8629 9259 9096 9326 9369
subst 8629 9096 8637 9256 9370
subst 8629 8637 8640 9093 9371
subst 8623 193 5 8624 9372
mp 8616 8617 9373
intro 9374
mp 8613 956 9375
intro 9376
gen 9377
mp 196 8606 9378
intro 9379
dne 9380
intro 9381
gen 9382
mp 347 8604 9383
intro 9384
spec 198 1 956
= 0 1
imp 9387 89
imp 229 9388
spec 189 0 956
spec 9389 1 9390
mp 229 9391 956
subst 1045 1 0 956 1047
mp 9387 9392 9393
intro 9394
mp 192 9386 9395
intro 9396
gen 9397
mp 338 9385 9398
intro 9399
imp 316 89
all 9401
= 3754 17
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 616 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
* 193 5
spec 300 9413 956
spec 9412 17 9414
imp 624 89
all 9416
imp 9417 89
spec 9416 1 956
imp 3761 624
* 381 1
+ 9421 5
= 9422 512
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 2741 9427
imp 9428 89
imp 9429 3140
all 9430
= 309 519
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 307 9436
imp 9437 89
= 519 318
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 307 9443
imp 9444 89
imp 9438 9445
all 9446
all 9447
spec 329 112 956
spec 9448 17 9449
spec 9431 5 9450
spec 9420 1 9451
mp 316 9452 956
mp 325 9419 9453
intro 9454
mp 9418 956 9455
intro 9456
gen 9457
mp 9402 9415 9458
intro 9459
dne 9460
gen 9461
gen 9462
gen 9463
mp 336 9400 9464
intro 9465
mp 315 956 3900
intro 9467
dne 9468
mp 307 956 9469
mp 313 956 956
intro 9471
intro 9472
mp 315 956 9473
intro 9474
dne 9475
spec 464 1 956
= 1 3913
subst 9478 309 127 956 3921
subst 2222 309 318 3922 9479
mp 319 9477 9480
intro 9481
mp 466 956 9482
intro 9483
gen 9484
mp 312 9476 9485
intro 9486
dne 9487
mp 322 9470 9488
intro 9489
intro 9490
gen 9491
gen 9492
gen 9493
gen 9494
mp 330 9466 9495
intro 9496
= 289 168
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 287 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 299 9507
all 9508
= 7 168
imp 9510 89
all 9511
imp 9512 89
+ 8607 5
= 9514 0
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 9513 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
ind 299
+ 58 0
= 9526 0
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 220 9531
imp 9532 89
spec 9522 0 956
mp 220 956 7788
* 193 0
+ 9536 0
= 9537 0
spec 9528 0 956
* 6 0
+ 9540 0
= 9541 1
mul0 193
law 9543
add0 9536
law 9545
subst 9542 9536 0 9544 9546
mp 9538 9539 9547
intro 9548
mp 9530 9535 9549
intro 9550
mp 9533 9534 9551
intro 9552
mp 9524 9525 9553
+ 571 5
= 9555 283
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 6869 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
mp 293 956 956
intro 9566
intro 9567
mp 295 956 9568
intro 9569
dne 9570
+ 3962 5
= 9572 561
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 6964 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
= 6 283
imp 9583 89
+ 885 1
= 9585 561
imp 9586 89
all 9587
imp 9588 89
+ 571 168
= 9590 283
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
spec 9580 6 956
imp 7822 89
+ 758 1
= 9600 5
imp 9601 89
all 9602
imp 9603 89
imp 9599 9604
imp 3165 9605
spec 210 6 956
spec 9606 283 9607
mp 3108 9608 956
mp 9584 9609 956
mp 9589 956 9610
+ 288 6
= 9612 168
spec 9592 1 956
+ 568 168
= 9615 1
s 289
s 3944
= 9618 193
refl 9617
law 9620
subst 9619 289 17 956 9621
addS 288 5
law 9623
subst 9616 9617 168 9622 9624
mp 9613 9614 9625
intro 9626
mp 9594 9611 9627
intro 9628
mp 9597 9598 9629
intro 9630
mp 9582 956 9631
intro 9632
+ 571 0
= 9634 283
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 1207 9639
imp 9640 89
spec 9580 0 956
spec 220 112 956
mp 1207 956 9643
* 283 193
+ 9645 0
= 9646 168
spec 9636 193 956
+ 4388 0
= 9649 1
+ 288 283
= 4228 1
+ 64 1
+ 64 168
= 9653 9654
= 1 561
= 1 168
refl 6
law 9658
subst 9657 6 283 956 9659
refl 283
law 9661
subst 9656 283 6 9660 9662
+ 58 6
refl 9664
law 9665
subst 9655 6 283 9663 9666
subst 9652 9612 168 9625 9667
mulS 283 1
law 9669
add0 9645
law 9671
subst 9650 9645 9651 9670 9672
subst 9650 9651 168 9668 9673
mp 9647 9648 9674
intro 9675
mp 9638 9644 9676
intro 9677
mp 9641 9642 9678
intro 9679
mp 9582 956 9680
intro 9681
mp 9584 9633 9682
intro 9683
dne 9684
mp 9582 956 9685
intro 9686
gen 9687
mp 292 9571 9688
intro 9689
dne 9690
intro 9691
mp 295 956 4117
intro 9693
dne 9694
mp 287 9692 9695
mp 9565 956 9696
intro 9697
gen 9698
mp 298 956 9699
intro 9700
dne 9701
intro 9702
gen 9703
mp 9509 9554 9704
gen 9705
mp 301 9497 9706
intro 9707
= 8 283
imp 9709 89
all 9710
imp 9711 89
imp 9712 268
imp 229 9713
all 9714
imp 9715 272
imp 9716 89
imp 9717 89
imp 229 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 280 9723
all 9724
= 8 0
imp 9726 89
all 9727
imp 9728 89
imp 9729 268
imp 229 9730
all 9731
imp 9732 200
imp 9733 89
imp 9734 89
imp 229 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
ind 280
= 59 168
imp 9742 89
all 9743
imp 9744 89
imp 9729 9745
imp 229 9746
all 9747
imp 102 89
imp 9748 9749
imp 9750 89
imp 9751 89
imp 220 9752
imp 9753 89
spec 9738 193 956
= 216 0
imp 9756 89
all 9757
imp 9758 89
spec 181 0 956
spec 1360 1 1361
spec 1359 0 9761
mp 229 9762 956
mp 9729 9763 956
mp 9759 9760 9764
intro 9765
dne 9766
intro 9767
intro 9768
gen 9769
mp 9748 956 9770
mp 102 9771 3736
intro 9772
mp 9751 9535 9773
intro 9774
mp 9754 9755 9775
intro 9776
mp 9740 9741 9777
= 8 561
imp 9779 89
all 9780
imp 9781 89
imp 9782 268
imp 229 9783
all 9784
imp 635 89
imp 9785 9786
imp 9787 89
imp 9788 89
imp 229 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
* 5 168
= 216 9795
imp 9796 89
all 9797
imp 9798 89
* 17 283
= 59 9800
imp 9801 89
all 9802
imp 9803 89
imp 9712 9804
imp 229 9805
all 9806
= 113 9795
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 9807 9812
imp 9813 89
imp 9814 89
imp 9799 9815
imp 9816 89
spec 9792 9071 956
= 216 168
imp 9819 89
all 9820
imp 9821 89
spec 236 1 956
spec 235 6 9823
mp 229 9824 956
spec 220 5 956
mp 9822 9825 9826
mp 9799 956 9827
imp 9657 89
= 70 112
imp 9830 89
all 9831
imp 9832 89
= 70 148
imp 9834 89
all 9835
imp 9836 89
imp 9833 9837
spec 249 1 956
spec 248 5 9839
spec 9838 168 9840
imp 363 416
imp 229 9842
spec 9843 1 956
mp 229 9844 956
spec 251 17 7086
spec 209 168 4494
mp 9712 9847 956
mp 9829 9848 956
mp 287 9846 9849
mp 264 9845 9850
mp 268 9841 9851
mp 9804 956 9852
intro 9853
= 64 9795
spec 9802 5 956
= 7211 9800
subst 1045 1 168 956 1047
* 1 283
= 288 9859
spec 66 168 956
spec 9860 5 9861
subst 9857 168 1 9858 9862
mp 9855 9856 9863
intro 9864
mp 9804 956 9865
intro 9866
mp 9829 9854 9867
intro 9868
dne 9869
intro 9870
intro 9871
gen 9872
mp 9807 956 9873
= 8 9795
imp 9875 89
all 9876
imp 9877 89
spec 2888 1 2889
spec 4657 9071 9879
mp 121 9880 956
spec 259 1 956
spec 258 6 9882
mp 9822 9883 9826
mp 9878 9881 9884
mp 9811 9874 9885
intro 9886
mp 9814 9828 9887
intro 9888
mp 9817 9818 9889
intro 9890
intro 9891
mp 121 956 956
intro 9893
intro 9894
mp 273 956 9895
intro 9896
dne 9897
mp 121 9892 9898
intro 9899
mp 271 956 956
intro 9901
intro 9902
mp 273 956 9903
intro 9904
dne 9905
mp 271 9900 9906
intro 9907
mp 274 956 956
intro 9909
intro 9910
mp 276 956 9911
intro 9912
dne 9913
mp 274 9908 9914
intro 9915
mp 276 956 3069
intro 9917
dne 9918
mp 229 9916 9919
intro 9920
mp 277 9921 956
mp 9794 956 9922
intro 9923
gen 9924
mp 279 956 9925
intro 9926
dne 9927
intro 9928
gen 9929
mp 9725 9778 9930
gen 9931
mp 282 9708 9932
intro 9933
+ 5200 1
= 9935 69
imp 9936 89
all 9937
imp 9938 89
= 25 5200
imp 9940 89
all 9941
imp 9942 89
= 113 6053
imp 9944 89
all 9945
imp 9946 89
+ 6053 1
= 9948 5
imp 9949 89
all 9950
imp 9951 89
imp 9952 121
imp 9947 9953
spec 4658 5197 4659
spec 9954 59 9955
= 5 5197
spec 4501 5197 4502
= 1 5200
refl 5197
law 9960
subst 9959 5197 5 5223 9961
mp 9957 9958 9962
mp 9943 9956 9963
= 9948 148
imp 9965 89
all 9966
imp 9967 89
imp 229 9968
imp 6895 9969
= 147 6064
imp 9971 89
all 9972
imp 9973 89
imp 108 9974
imp 4708 9975
all 9976
= 2599 112
imp 9978 89
all 9979
imp 9980 89
* 364 17
+ 9982 1
= 9983 148
imp 9984 89
all 9985
imp 9986 89
imp 108 9987
imp 9981 9988
all 9989
all 9990
spec 157 5 956
spec 9991 5 9992
spec 9977 51 9993
spec 9970 1 9994
mp 3100 9995 3102
mp 229 9996 956
mp 9939 9964 9997
intro 9998
gen 9999
gen 10000
mp 260 9934 10001
intro 10002
+ 7825 1
= 10004 7823
imp 10005 89
all 10006
imp 10007 89
= 5931 18
imp 10009 89
all 10010
imp 10011 89
imp 10012 4655
all 10013
spec 166 5 956
spec 10014 1 10015
spec 164 51 10016
= 169 7823
imp 10018 89
all 10019
imp 10020 89
= 10004 168
imp 10022 89
all 10023
imp 10024 89
+ 6216 1
= 10026 283
imp 10027 89
all 10028
imp 10029 89
= 10026 5
imp 10031 89
all 10032
imp 10033 89
imp 3165 10034
imp 10030 10035
+ 5377 1
= 10037 17
imp 10038 89
all 10039
imp 10040 89
= 10037 5
imp 10042 89
all 10043
imp 10044 89
imp 108 10045
imp 10041 10046
all 10047
spec 125 7823 956
spec 10048 6 10049
spec 10036 7854 10050
= 7823 6
imp 7827 10034
spec 110 7823 956
spec 10053 6 10054
subst 9657 6 5364 7843 9659
subst 7827 5364 6 10056 7824
mp 10052 10055 10057
mp 10025 10051 10058
= 7 7823
imp 10060 89
all 10061
imp 10062 89
= 665 168
imp 10064 89
all 10065
imp 10066 89
imp 186 3165
imp 10067 10068
spec 3178 193 3179
spec 10069 7854 10070
mp 173 10071 956
= 193 7854
imp 7853 186
spec 110 193 956
spec 10074 7854 10075
subst 7857 7854 216 7856 7871
subst 7853 216 7854 10077 7873
mp 10073 10076 10078
mp 10063 10072 10079
mp 10021 10059 10080
mp 10008 10017 10081
intro 10082
gen 10083
gen 10084
mp 253 10003 10085
intro 10086
= 5710 348
imp 10088 89
all 10089
imp 10090 89
* 112 64
= 10092 69
spec 10089 64 956
* 127 5863
= 10095 1
* 238 5
* 6064 17
= 10098 7211
refl 10097
law 10100
subst 10099 238 17 956 10101
= 1 10098
spec 6572 1 6573
spec 6099 5 10104
subst 10103 10097 10092 10105 10101
subst 10096 10097 69 10102 10106
mp 10093 10094 10107
intro 10108
mp 10091 956 10109
intro 10110
gen 10111
mp 241 956 10112
intro 10113
dne 10114
intro 10115
gen 10116
gen 10117
gen 10118
mp 250 10087 10119
intro 10120
+ 7383 1
= 10122 69
imp 10123 89
all 10124
imp 10125 89
= 216 7383
imp 10127 89
all 10128
imp 10129 89
= 10122 5
imp 10131 89
all 10132
imp 10133 89
imp 10134 229
imp 10130 10135
spec 1360 7383 1361
spec 10136 59 10137
= 51 7383
= 51 1
imp 10140 229
spec 110 51 956
spec 10141 7383 10142
= 1 7383
refl 7383
law 10145
subst 10144 7383 51 7398 10146
mp 10139 10143 10147
mp 10130 10138 10148
= 10122 148
imp 10150 89
all 10151
imp 10152 89
imp 229 10153
imp 493 10154
= 4720 6064
imp 10156 89
all 10157
imp 10158 89
imp 108 10159
imp 359 10160
all 10161
spec 4735 5 4736
spec 10162 51 10163
spec 10155 1 10164
mp 225 10165 956
mp 229 10166 956
mp 10126 10149 10167
intro 10168
intro 10169
gen 10170
gen 10171
mp 237 10121 10172
intro 10173
spec 1366 1 1367
mp 97 10175 6851
gen 10176
mp 221 10174 10177
intro 10178
spec 3178 1 3179
spec 6845 5 10180
spec 3563 1 3564
mp 108 10182 956
mp 187 10183 956
mp 186 10181 10184
mp 204 10185 956
mp 3156 3157 10186
intro 10187
dne 10188
intro 10189
intro 10190
gen 10191
gen 10192
mp 215 10179 10193
intro 10194
mp 192 9386 956
= 562 112
imp 10197 89
all 10198
imp 10199 89
spec 10198 1 956
+ 561 5
= 10202 1
= 1 133
refl 135
law 10205
subst 10204 135 17 956 10206
subst 5019 17 135 10207 5026
= 10202 128
+ 51 1667
+ 112 193
+ 127 6
= 1 10212
= 10212 1
+ 112 216
+ 127 5364
= 10216 1
+ 51 113
+ 51 2678
= 10219 216
spec 5602 1 5603
refl 10218
law 10222
subst 10220 113 1667 10221 10223
+ 127 216
+ 51 128
= 10225 10226
spec 5614 51 5615
spec 10227 1 10228
subst 10217 10218 10210 10224 10229
= 10212 128
refl 10211
law 10232
subst 10231 193 216 7873 10233
subst 10214 10215 10210 10230 10234
subst 10213 10211 10210 10235 10233
+ 6008 1
+ 5346 5
= 10238 1
+ 5346 1
= 10240 10226
spec 7258 112 7259
spec 10241 1 10242
subst 10239 10218 10210 10224 10243
= 10202 13
refl 665
law 10246
subst 10245 283 6008 6233 10247
subst 10203 10237 10210 10244 10248
subst 10203 10210 10211 10236 10249
subst 10209 193 5 8624 10250
subst 10203 135 17 10208 10251
mp 6840 10201 10252
intro 10253
mp 10200 956 10254
intro 10255
gen 10256
mp 196 10196 10257
intro 10258
dne 10259
mp 6843 956 10260
intro 10261
= 112 1
= 112 113
subst 10264 0 1 9393 1056
subst 10263 25 5 956 10265
mp 37 956 10266
intro 10267
dne 10268
mp 6843 956 10269
intro 10270
mp 192 10262 10271
intro 10272
dne 10273
mp 6843 956 10274
intro 10275
gen 10276
mp 107 956 10277
intro 10278
dne 10279
intro 10280
intro 10281
gen 10282
gen 10283
mp 211 10195 10284
intro 10285
imp 186 89
= 8 168
imp 10288 89
all 10289
imp 10290 89
imp 10287 10291
all 10292
imp 206 10293
all 10294
imp 97 89
imp 10296 9729
all 10297
ind 206
mp 97 956 6851
intro 10300
dne 10301
intro 10302
gen 10303
mp 10298 10299 10304
= 25 283
imp 10306 89
all 10307
imp 10308 89
spec 175 1 956
spec 174 17 10310
imp 9786 363
spec 10312 1 956
= 562 6
imp 10314 89
all 10315
imp 10316 89
imp 635 10317
spec 175 17 956
spec 10318 1 10319
mp 121 10320 956
subst 3175 193 5 8624 10321
mp 6843 956 10322
intro 10323
mp 272 10313 10324
mp 264 10311 10325
subst 9782 193 5 8624 10326
mp 10309 956 10327
intro 10328
gen 10329
mp 196 10196 10330
intro 10331
dne 10332
mp 10291 956 10333
intro 10334
spec 97 6 956
subst 9712 0 1 9393 10336
mp 10291 956 10337
intro 10338
mp 192 10335 10339
intro 10340
dne 10341
intro 10342
gen 10343
intro 10344
gen 10345
mp 10295 10305 10346
mp 207 10286 10347
intro 10348
= 193 0
imp 10350 89
= 6 193
imp 10352 89
all 10353
imp 10354 89
imp 10351 10355
imp 198 10356
all 10357
= 0 0
imp 10359 89
= 0 193
imp 10361 89
all 10362
imp 10363 89
imp 10360 10364
ind 198
refl 0
law 10367
mp 10359 956 10368
intro 10369
dne 10370
intro 10371
mp 10365 10366 10372
= 193 193
spec 10353 1 956
refl 193
law 10376
mp 10374 10375 10377
intro 10378
intro 10379
intro 10380
gen 10381
mp 10358 10373 10382
mp 199 10349 10383
intro 10384
mp 186 10181 956
spec 110 1 956
spec 109 5 10387
subst 1039 5 1 956 1041
mp 1045 10388 10389
mp 204 10386 10390
mp 3156 3157 10391
intro 10392
intro 10393
gen 10394
gen 10395
mp 190 10385 10396
intro 10397
nz 1
law 10399
+ 5 193
= 10401 7828
+ 1 6
= 10403 7859
= 6 0
imp 10404 10405
+ 1 168
= 10407 13
= 168 5
imp 10408 10409
all 10410
spec 46 193 956
spec 10411 0 10412
spec 10406 5 10413
+ 17 6
= 10415 1
= 1 1051
refl 7828
law 10418
subst 10417 7828 5 7833 10419
subst 7806 5 7828 10420 956
+ 17 5364
= 10422 1
+ 17 216
= 10424 7816
spec 5455 51 5456
spec 10425 1 10426
subst 10423 6699 7803 7814 10427
= 10415 25
refl 10401
law 10430
subst 10429 193 216 7873 10431
subst 10416 6698 7803 10428 10432
subst 10416 7803 7 7848 10433
subst 10416 7 7828 10421 10434
mp 10402 10414 10435
mp 10350 10400 10436
mp 89 956 10437
intro 10438
gen 10439
mp 179 956 10440
intro 10441
dne 10442
intro 10443
gen 10444
mp 182 10398 10445
intro 10446
spec 10065 1 956
+ 283 5
= 10449 193
refl 25
law 10451
subst 933 25 5 956 10452
subst 1039 5 25 10453 1041
= 10449 1
+ 51 42
s 25
s 135
= 1 10458
= 10458 1
+ 42 51
+ 1730 51
= 10462 1
+ 1 7807
spec 6700 17 6702
+ 1 7825
+ 5 6216
= 10467 8
refl 10466
law 10469
subst 10468 7825 7807 8238 10470
+ 1730 1
= 10472 5453
spec 22 17 5147
spec 10473 51 10474
subst 10463 10466 10464 10471 10475
subst 10463 10464 10456 10465 10476
s 42
= 1 10462
+ 42 0
s 10480
+ 1730 0
s 10482
= 10483 193
add0 42
law 10485
refl 10481
law 10487
subst 10484 10480 42 10486 10488
addS 42 0
law 10490
subst 10463 10481 10478 10489 10491
refl 10461
law 10493
subst 10479 10461 10478 10492 10494
= 10458 193
spec 2895 1 2896
refl 10457
law 10498
subst 10496 25 42 10497 10499
subst 10460 10478 10461 10495 10500
subst 10460 10461 10456 10477 10501
subst 10459 10457 10456 10502 10499
+ 6008 5
= 10504 1
+ 51 135
= 10506 216
refl 7816
law 10508
subst 10507 25 42 10497 10509
= 10237 10218
spec 7258 17 7259
spec 10511 1 10512
subst 10505 7816 10456 10510 10513
= 10449 13
refl 169
law 10516
subst 10515 168 7807 8251 10517
subst 10455 7815 10456 10514 10518
subst 10455 10456 10457 10503 10519
subst 10450 25 5 10454 10520
mp 170 10448 10521
intro 10522
mp 10067 956 10523
intro 10524
gen 10525
mp 107 956 10526
intro 10527
dne 10528
intro 10529
gen 10530
gen 10531
mp 176 10447 10532
intro 10533
spec 130 1 956
+ 113 5
= 10536 18
= 5931 113
= 2678 112
imp 10538 10539
= 2516 8
= 2515 5
imp 10541 10542
all 10543
spec 40 113 956
spec 10544 17 10545
spec 10540 5 10546
+ 2678 17
= 10548 1
+ 1 1730
+ 133 5
= 1 10551
= 10551 1
+ 17 127
+ 10554 5
= 10555 1
+ 5 1667
spec 32 112 5471
+ 17 2678
= 10559 25
refl 5453
law 10561
subst 10560 113 1667 10221 10562
+ 10554 1
+ 17 128
= 10564 10565
spec 1713 112 1714
spec 10566 1 10567
subst 10556 5453 10557 10563 10568
subst 10556 10557 10550 10558 10569
= 10551 13
spec 5602 5 5603
refl 159
law 10573
subst 10571 135 1730 10572 10574
subst 10553 10472 10550 10570 10575
subst 10552 159 10550 10576 10574
+ 1667 5
+ 1242 17
= 10579 1
+ 1 135
+ 5 133
= 10582 8
refl 10581
law 10584
subst 10583 135 1730 10572 10585
+ 1242 1
= 10587 5623
spec 22 112 5147
spec 10588 5 10589
subst 10580 10581 10550 10586 10590
= 10548 42
refl 10536
law 10593
subst 10592 113 1667 10221 10594
subst 10549 10578 10550 10591 10595
subst 10549 10550 159 10577 10596
subst 10549 159 18 956 10597
mp 10537 10547 10598
mp 114 10535 10599
intro 10600
mp 132 956 10601
intro 10602
gen 10603
mp 162 956 10604
intro 10605
dne 10606
intro 10607
gen 10608
gen 10609
gen 10610
mp 167 10534 10611
intro 10612
* 364 112
+ 10614 1
= 10615 146
imp 10616 89
all 10617
imp 10618 89
* 512 127
+ 10620 1
= 10621 10614
imp 10622 89
all 10623
imp 10624 89
+ 5839 5710
+ 10614 10626
= 10627 146
spec 10623 10626 956
+ 5864 64
+ 10620 10630
= 10631 6356
= 1 1677
refl 475
law 10634
subst 10633 475 127 956 10635
subst 1656 127 475 10636 1658
* 1677 5
+ 5864 10638
+ 10620 10639
* 1677 1
= 10640 10641
= 1 2678
refl 113
law 10644
subst 10643 113 17 956 10645
subst 5019 17 113 10646 5026
= 10640 1
+ 5839 5979
+ 5032 10649
+ 64 10650
* 475 113
* 1677 2678
= 1 10653
= 10653 1
+ 5 364
* 10656 1667
* 1673 1242
= 10658 1
+ 64 5839
+ 5032 5979
+ 10660 10661
+ 5863 5864
* 127 512
+ 5051 10664
+ 10663 10665
= 10666 1
+ 5839 10661
+ 64 10668
+ 5864 10665
+ 5863 10670
= 10671 5882
+ 5864 5078
+ 5051 7243
= 10673 10674
spec 8295 5032 8296
spec 10675 5979 10676
refl 10669
law 10678
subst 10672 10668 10650 10677 10679
+ 10663 1
+ 5863 7243
= 10681 10682
spec 5999 5839 6000
spec 10683 10661 10684
subst 10667 10669 10651 10680 10685
* 5 1667
* 364 1667
+ 10687 10688
* 17 1242
* 512 1242
+ 10690 10691
= 10692 1
+ 10660 10688
+ 10663 10691
= 10695 10681
= 10691 1
+ 5361 10614
+ 5683 10620
= 10699 1
+ 5032 10614
+ 5051 10620
= 10702 5078
spec 5690 112 5691
refl 10701
law 10705
subst 10703 10614 5979 10704 10706
+ 1 10620
= 10699 10708
refl 10698
law 10710
subst 10709 5361 5032 5692 10711
subst 10700 10701 10661 10707 10712
* 512 8
+ 5683 5689
= 10714 10715
* 519 8
* 519 5
+ 10718 8439
= 10717 10719
all 10720
spec 74 364 956
spec 10721 1 10722
spec 10716 112 10723
subst 10697 10698 10661 10713 10724
refl 10694
law 10726
subst 10696 10688 10661 10725 10727
+ 1 10691
= 10692 10729
= 10690 1
+ 59 5839
+ 69 5864
= 10733 8117
refl 10732
law 10735
subst 10734 59 64 7303 10736
spec 5214 1 5215
spec 72 112 10738
subst 10731 10732 10660 10737 10739
refl 10689
law 10741
subst 10730 10687 10660 10740 10742
subst 10693 10694 10662 10728 10743
* 1673 1
+ 70 5689
= 10745 10746
* 135 1
+ 238 59
= 10748 10749
all 10750
spec 80 5 956
spec 10751 364 10752
spec 10747 1667 10753
subst 10659 10689 10662 10744 10754
subst 10659 10662 10651 10686 10755
* 10656 113
* 1673 2678
= 10758 10745
refl 10757
law 10760
subst 10759 113 1667 10221 10761
* 1 2678
= 10653 10763
spec 5308 5 5309
refl 10652
law 10766
subst 10764 475 10656 10765 10767
subst 10655 10757 10657 10762 10768
subst 10655 10657 10651 10756 10769
subst 10654 10652 10651 10770 10767
+ 5032 5839
+ 64 10772
+ 5979 10773
+ 5051 5864
+ 5863 10775
+ 10664 10776
= 10777 1
+ 5979 10772
+ 64 10779
+ 10664 10775
+ 5863 10781
= 10782 5882
= 10781 1
+ 5979 5839
+ 5032 10785
+ 10664 5864
+ 5051 10787
= 10788 5078
+ 10664 1
+ 1 10664
= 10790 10791
spec 15 5979 956
spec 10792 5839 10793
refl 10786
law 10795
subst 10789 10785 10649 10794 10796
+ 10664 5078
+ 5051 10790
= 10798 10799
* 364 519
+ 10801 8
+ 10801 1
+ 5 10803
= 10802 10804
all 10805
spec 34 5979 956
spec 10806 5032 10807
spec 10800 5839 10808
subst 10784 10786 10650 10797 10809
refl 10780
law 10811
subst 10783 10779 10650 10810 10812
+ 10664 5882
+ 5863 10790
= 10814 10815
spec 10806 64 10807
spec 10816 10772 10817
subst 10778 10780 10651 10813 10818
* 475 1
+ 5839 10820
+ 5979 10821
+ 10664 10639
= 10823 10790
= 10639 1
+ 64 5032
+ 5839 10826
+ 5863 5051
+ 5864 10828
= 10829 1
+ 5839 5032
+ 64 10831
+ 5864 5051
+ 5863 10833
= 10834 5882
spec 8118 5032 8119
refl 10832
law 10837
subst 10835 10831 10772 10836 10838
+ 5864 5882
= 10840 10682
spec 8295 64 8296
spec 10841 5032 10842
subst 10830 10832 10773 10839 10843
= 10639 7243
= 10638 1
* 10656 1
* 1673 5
= 10848 1
+ 59 5361
+ 69 5683
= 10851 1
+ 64 5361
+ 5863 5683
= 10854 5882
refl 10853
law 10856
subst 10855 5361 5032 5692 10857
= 10851 5696
refl 10850
law 10860
subst 10859 59 64 7303 10861
subst 10852 10853 10826 10858 10862
spec 10747 1 10753
subst 10849 10850 10826 10863 10864
= 10638 64
refl 10820
law 10867
subst 10866 475 10656 10765 10868
subst 10846 10847 10826 10865 10869
refl 10821
law 10871
subst 10845 10820 10826 10870 10872
subst 10825 10827 10773 10844 10873
refl 10822
law 10875
subst 10824 10821 10773 10874 10876
+ 1 10639
= 10640 10878
+ 10614 10821
refl 10880
law 10881
subst 10879 10614 5979 10704 10882
subst 10648 10822 10774 10877 10883
subst 10648 10774 10651 10819 10884
subst 10648 10651 10652 10771 10885
subst 10642 113 17 10647 10886
subst 10632 475 127 10637 10887
mp 10628 10629 10888
intro 10889
mp 10625 956 10890
intro 10891
gen 10892
mp 116 956 10893
intro 10894
dne 10895
mp 10619 956 10896
intro 10897
gen 10898
mp 131 956 10899
intro 10900
dne 10901
intro 10902
intro 10903
gen 10904
gen 10905
gen 10906
gen 10907
mp 158 10613 10908
intro 10909
+ 1595 1
= 10911 133
imp 10912 89
all 10913
imp 10914 89
+ 1648 1
= 10916 1595
imp 10917 89
all 10918
imp 10919 89
+ 1595 8
= 10921 133
spec 10918 8 956
+ 1648 18
= 10924 1667
+ 1677 1
= 10924 10926
= 10924 1
+ 112 364
+ 5 10929
+ 1 10930
+ 475 113
+ 1677 2678
= 1 10933
= 10933 1
+ 10656 1667
+ 1673 1242
= 10937 1
+ 1 10929
+ 5 10939
spec 32 10929 5471
+ 364 1667
+ 5 10942
+ 512 1242
+ 17 10944
= 10945 25
= 10944 1
+ 1 1595
+ 5 1648
= 10949 8
spec 5308 112 5309
refl 10948
law 10952
subst 10950 1595 10929 10951 10953
+ 512 8
+ 5 2383
= 10955 10956
+ 519 8
+ 5 1654
= 10958 10959
all 10960
spec 34 364 956
spec 10961 1 10962
spec 10957 112 10963
subst 10947 10948 10939 10954 10964
refl 10943
law 10966
subst 10946 10942 10939 10965 10967
+ 1673 1
+ 17 2383
= 10969 10970
spec 1713 364 1714
spec 10971 1667 10972
subst 10938 10943 10940 10968 10973
subst 10938 10940 10931 10941 10974
+ 10656 113
+ 1673 2678
= 10977 10969
refl 10976
law 10979
subst 10978 113 1667 10221 10980
+ 1 2678
= 10933 10982
refl 10932
law 10984
subst 10983 475 10656 10765 10985
subst 10935 10976 10936 10981 10986
subst 10935 10936 10931 10975 10987
subst 10934 10932 10931 10988 10985
+ 10929 13
+ 127 512
+ 10991 755
= 10992 1
+ 1 10656
+ 112 10994
+ 127 1674
= 10996 1
+ 112 10656
+ 1 10998
+ 127 1673
+ 5 11000
= 11001 8
+ 127 25
= 11003 10565
spec 5614 5 5615
spec 11004 364 11005
refl 10999
law 11007
subst 11002 10998 10930 11006 11008
spec 5624 10656 5625
subst 10997 10999 10931 11009 11010
+ 364 13
+ 112 11012
+ 127 1675
= 11014 128
= 1675 1
+ 1 475
= 1678 8
refl 11017
law 11019
subst 11018 475 10656 10765 11020
spec 10957 5 10963
subst 11016 11017 10994 11021 11022
refl 11013
law 11024
subst 11015 11012 10994 11023 11025
+ 10991 1
+ 127 2383
= 11027 11028
+ 475 1
= 11030 5611
all 11031
spec 23 112 956
spec 11032 364 11033
spec 11029 13 11034
subst 10993 11013 10995 11026 11035
subst 10993 10995 10931 11011 11036
+ 10929 8
+ 10991 18
= 11039 11027
refl 11038
law 11041
subst 11040 8 13 5413 11042
+ 1 18
= 10924 11044
refl 10921
law 11046
subst 11045 1595 10929 10951 11047
subst 10928 11038 10990 11043 11048
subst 10928 10990 10931 11037 11049
subst 10928 10931 10932 10989 11050
subst 10927 113 17 10647 11051
subst 10925 475 127 10637 11052
mp 10922 10923 11053
intro 11054
mp 10920 956 11055
intro 11056
gen 11057
mp 116 956 11058
intro 11059
dne 11060
mp 10915 956 11061
intro 11062
gen 11063
mp 131 956 11064
intro 11065
dne 11066
intro 11067
intro 11068
gen 11069
gen 11070
gen 11071
gen 11072
mp 145 10910 11073
intro 11074
= 5622 17
spec 9979 8 956
+ 364 18
= 11078 1
= 11078 13
= 1 2515
subst 11081 2678 112 956 2685
subst 1663 112 2678 11082 1665
+ 1 1242
+ 2515 5
= 1 11085
= 11085 1
+ 2892 5
= 11088 1
+ 5 3946
spec 32 127 5471
+ 17 475
= 11092 25
spec 5378 1 5379
refl 5623
law 11095
subst 11093 128 3946 11094 11096
+ 2892 1
+ 17 2599
= 11098 11099
spec 1713 127 1714
spec 11100 1 11101
subst 11089 5623 11090 11097 11102
subst 11089 11090 11084 11091 11103
= 11085 13
spec 5378 5 5379
refl 5931
law 11107
subst 11105 2678 1242 11106 11108
subst 11087 10587 11084 11104 11109
subst 11086 5931 11084 11110 11108
+ 127 13
+ 364 755
= 11113 1
+ 5 2515
= 11115 8
refl 10982
law 11117
subst 11116 2678 1242 11106 11118
all 10957
spec 34 127 956
spec 11120 1 11121
spec 5613 5 11122
subst 11114 10982 11084 11119 11123
= 11078 2599
refl 5622
law 11126
subst 11125 8 13 5413 11127
subst 11079 11112 11084 11124 11128
subst 11079 11084 5931 11111 11129
subst 11080 2678 112 11083 11130
subst 11079 113 17 10647 11131
mp 11076 11077 11132
intro 11133
mp 9981 956 11134
intro 11135
gen 11136
mp 116 956 11137
intro 11138
dne 11139
mp 4655 956 11140
intro 11141
gen 11142
mp 116 956 11143
intro 11144
dne 11145
intro 11146
intro 11147
gen 11148
gen 11149
gen 11150
mp 126 11075 11151
intro 11152
= 7828 1
spec 106 0 956
= 1051 1
subst 11156 5 1 956 7833
mp 11154 11155 11157
intro 11158
intro 11159
gen 11160
gen 11161
mp 111 11153 11162
intro 11163
= 7854 193
spec 100 51 956
= 1 6
subst 11167 193 216 7873 10377
subst 7858 216 193 11168 7856
mp 11165 11166 11169
intro 11170
gen 11171
mp 103 11164 11172
intro 11173
spec 95 1 956
spec 3 1 956
mp 3 11175 11176
intro 11177
gen 11178
mp 98 11174 11179
intro 11180
= 7859 1
spec 90 0 956
mp 11182 11183 7863
intro 11184
gen 11185
mp 93 11181 11186
intro 11187
* 69 193
* 5 193
* 17 11190
= 11189 11191
imp 84 11192
all 11193
* 59 0
* 1 0
* 5 11196
= 11195 11197
ind 84
* 69 0
= 11200 1
* 5 0
* 17 0
= 11203 70
= 1 11202
mul0 1
law 11206
refl 11196
law 11208
subst 11205 11196 0 11207 11209
refl 11202
law 11211
subst 11204 0 11196 11210 11212
= 1 11203
mul0 5
law 11215
subst 11214 11202 0 11216 11212
subst 9387 11202 11197 11213 11217
mul0 59
law 11219
subst 11201 0 11197 11218 11220
mp 11198 11199 11221
* 348 6
= 11223 1
+ 82 69
* 348 5
+ 11226 348
= 11227 1
+ 83 69
+ 8546 348
= 11230 1
+ 59 5
* 17 11232
+ 69 17
* 112 11234
= 11235 238
* 17 6
= 1 11237
mulS 5 1
law 11239
refl 11190
law 11241
subst 11238 11190 11232 11240 11242
refl 11233
law 11244
subst 11236 11232 11190 11243 11245
= 1 11235
+ 69 1
* 112 11248
+ 8546 238
= 11249 11250
spec 6067 59 6068
spec 11251 5 11252
subst 11247 11233 11229 11253 11245
subst 11231 11233 11191 11246 11254
= 11227 7608
refl 11225
law 11257
subst 11256 82 83 956 11258
subst 11228 11229 11191 11255 11259
mulS 69 1
law 11261
subst 11224 11225 11191 11260 11262
intro 11263
gen 11264
mp 11194 11222 11265
gen 11266
gen 11267
mp 87 11188 11268
intro 11269
+ 112 17
* 11271 5
= 11272 1
* 1 18
* 5 11271
= 11275 1
+ 7211 64
+ 5839 5863
= 11278 1
+ 70 64
+ 148 5863
+ 148 1
= 11281 11282
spec 66 1 956
spec 65 5 11284
refl 11280
law 11286
subst 11283 64 59 11285 11287
+ 1 5863
= 11278 11289
spec 65 17 11284
refl 11277
law 11292
subst 11290 7211 70 11291 11293
subst 11279 11280 77 11288 11294
* 5 113
+ 5839 59
= 11296 11297
spec 73 17 5251
spec 11298 5 11299
subst 11276 11277 77 11295 11300
* 11271 1
* 1 11271
= 11302 11303
spec 66 18 956
spec 11304 1 11305
subst 11273 11274 77 11301 11306
gen 11307
gen 11308
gen 11309
mp 81 11270 11310
intro 11311
* 17 10401
* 17 193
+ 69 11314
= 11313 11315
imp 72 11316
all 11317
* 5 7859
+ 59 11202
= 11319 11320
ind 72
* 17 7828
= 11323 1
= 69 1
+ 59 0
+ 69 0
= 11327 11248
refl 11326
law 11329
subst 11328 0 11202 11217 11330
= 1 11327
add0 59
law 11333
subst 11332 11326 59 11334 11330
subst 11325 11326 11320 11331 11335
= 11323 70
refl 11319
law 11338
subst 11337 7859 1 7863 11339
subst 11324 59 11320 11336 11340
mp 11321 11322 11341
* 112 10415
= 11343 1
* 17 9
s 18
* 112 11346
= 11347 1
+ 68 17
* 112 18
+ 11350 112
= 11351 1
+ 71 17
+ 348 148
+ 11354 112
= 11355 1
+ 70 17
+ 69 11357
+ 148 112
+ 348 11359
+ 348 1
= 11360 11361
* 112 6
= 1 11363
mulS 17 1
law 11365
refl 11314
law 11367
subst 11364 11314 11357 11366 11368
refl 11358
law 11370
subst 11362 11357 11314 11369 11371
+ 11354 1
+ 348 11282
= 11373 11374
+ 5834 5
+ 11376 1
+ 5834 8
= 11377 11378
all 11379
spec 23 69 956
spec 11380 70 11381
spec 11375 17 11382
subst 11356 11358 11315 11372 11383
= 11351 1667
refl 11349
law 11386
subst 11385 68 71 956 11387
subst 11352 11353 11315 11384 11388
mulS 17 8
law 11390
subst 11348 11349 11315 11389 11391
= 11343 238
addS 5 1
law 11394
refl 11313
law 11396
subst 11393 10401 9 11395 11397
subst 11344 11345 11315 11392 11398
intro 11399
gen 11400
mp 11318 11342 11401
gen 11402
gen 11403
mp 75 11312 11404
intro 11405
= 11190 9413
imp 65 11407
all 11408
= 11196 48
ind 65
= 11202 1
* 0 5
= 1 11413
spec 49 1 956
refl 48
law 11416
subst 11414 48 0 11415 11417
subst 11412 0 48 11418 11207
mp 11410 11411 11419
= 11237 1
= 11234 1
+ 64 5
* 6 17
= 1 11424
spec 62 1 956
spec 61 5 11426
refl 9413
law 11428
subst 11425 9413 11423 11427 11429
= 11234 42
refl 11232
law 11432
subst 11431 59 64 956 11433
subst 11422 11423 9413 11430 11434
subst 11421 11232 9413 11435 11240
intro 11436
gen 11437
mp 11409 11420 11438
gen 11439
mp 67 11406 11440
intro 11441
* 6 193
+ 11190 193
= 11443 11444
imp 61 11445
all 11446
+ 11196 0
= 9536 11448
ind 61
= 9540 1
+ 11202 0
= 1 11452
add0 11196
law 11454
refl 11448
law 11456
subst 11453 11448 11196 11455 11457
subst 9387 11196 11448 11458 11210
subst 11451 0 11448 11459 9544
mp 11449 11450 11460
* 168 6
= 11462 1
+ 8082 168
= 11464 1
+ 60 6
+ 69 5
+ 11467 168
= 11468 1
+ 60 5
s 11470
+ 11467 17
s 11472
= 11473 1
+ 11232 1
s 11475
+ 11234 5
s 11477
= 11478 1
+ 11232 193
+ 11234 6
= 11481 10403
refl 11480
law 11483
subst 11482 11232 11190 11243 11484
= 1 11481
addS 11232 1
law 11487
subst 11486 11480 11476 11488 11484
subst 11479 11480 11444 11485 11489
= 11473 193
+ 11467 1
+ 11248 5
= 11492 11493
+ 445 1
+ 11361 5
= 11495 11496
all 11497
spec 29 59 956
spec 11498 1 11499
spec 11494 5 11500
refl 11471
law 11502
subst 11491 11470 11475 11501 11503
subst 11474 11476 11444 11490 11504
addS 60 5
law 11506
subst 11469 11471 11444 11505 11507
= 11464 10407
subst 11509 58 60 956 9666
subst 11465 11466 11444 11508 11510
mulS 6 1
law 11512
subst 11463 9664 11444 11511 11513
intro 11514
gen 11515
mp 11447 11461 11516
gen 11517
mp 63 11442 11518
intro 11519
* 51 193
= 11521 193
imp 56 11522
all 11523
* 51 0
= 11525 0
ind 56
mul0 51
law 11528
mp 11526 11527 11529
* 51 6
= 11531 1
+ 55 51
+ 5672 51
= 11534 1
+ 55 0
s 11536
+ 5672 0
s 11538
= 11539 1
s 55
s 5672
= 11542 193
refl 11541
law 11544
subst 11543 55 1 956 11545
= 11539 193
add0 55
law 11548
refl 11537
law 11550
subst 11547 11536 55 11549 11551
subst 11540 11541 193 11546 11552
addS 55 0
law 11554
subst 11535 11537 193 11553 11555
mulS 51 1
law 11557
subst 11532 11533 193 11556 11558
intro 11559
gen 11560
mp 11524 11530 11561
mp 57 11520 11562
intro 11563
= 5197 1
+ 11196 1
+ 11202 5
= 11567 1
= 11567 13
refl 11566
law 11570
subst 11569 11196 0 11207 11571
subst 11568 2 1 11176 11572
mulS 1 0
law 11574
subst 11565 11566 1 11573 11575
gen 11576
mp 54 11564 11577
intro 11578
* 0 193
= 11580 0
imp 49 11581
all 11582
* 0 0
= 11584 0
ind 49
mul0 0
law 11587
mp 11585 11586 11588
* 0 6
= 11590 1
+ 48 0
+ 11413 0
= 11593 1
add0 48
law 11595
subst 11594 48 0 956 11596
mulS 0 1
law 11598
subst 11591 11592 0 11597 11599
intro 11600
gen 11601
mp 11583 11589 11602
mp 50 11579 11603
intro 11604
= 113 25
imp 11606 3943
= 128 8
= 127 5
imp 11608 11609
all 11610
spec 40 17 956
spec 11611 5 11612
spec 11607 1 11613
= 135 1
= 1730 1
spec 14 5 7855
subst 11616 13 8 11617 956
subst 11615 42 8 11618 10497
mp 36 11614 11619
intro 11620
gen 11621
gen 11622
gen 11623
mp 47 11605 11624
intro 11625
+ 17 193
= 11627 10401
imp 11628 37
imp 38 11629
all 11630
= 7828 7859
imp 11632 104
ind 38
subst 11156 7859 1 7863 956
subst 1417 7828 1 11635 10420
intro 11636
mp 11633 11634 11637
= 10457 9
inj 25 8
law 11640
+ 112 6
= 11642 1
subst 11643 10401 9 11395 956
= 1 11642
addS 17 1
law 11646
refl 11627
law 11648
subst 11645 11627 10457 11647 11649
subst 10460 11627 9 11644 11650
mp 11639 11641 11651
mp 36 956 11652
intro 11653
intro 11654
gen 11655
mp 11631 11638 11656
gen 11657
gen 11658
mp 41 11626 11659
intro 11660
+ 112 18
= 11662 1
+ 11271 5
= 11664 1
+ 755 1
+ 1660 1
= 11667 5909
spec 1713 17 1714
spec 11668 1 11669
= 11664 13
spec 2895 5 2896
refl 19
law 11673
subst 11671 18 755 11672 11674
subst 11665 11666 31 11670 11675
= 1 11664
+ 11271 1
= 11678 5908
spec 5933 5 5934
spec 11679 1 11680
subst 11677 19 20 11681 11674
subst 11663 19 31 11676 11682
gen 11683
gen 11684
gen 11685
mp 35 11661 11686
intro 11687
+ 17 13
+ 135 17
= 1 11690
spec 5933 1 5934
spec 1712 5 11692
refl 26
law 11694
subst 11691 26 11689 11693 11695
= 11662 113
refl 20
law 11698
subst 11697 8 13 5413 11699
subst 11663 11689 26 11696 11700
subst 11665 20 26 11701 11681
gen 11702
gen 11703
gen 11704
mp 30 11688 11705
intro 11706
+ 18 193
+ 17 10401
= 11708 11709
imp 21 11710
all 11711
+ 8 0
+ 5 7859
= 11713 11714
ind 21
+ 18 0
= 11717 1
= 18 25
= 1 7828
refl 7859
law 11721
subst 11720 7859 1 7863 11722
refl 8
law 11724
subst 11719 1 7859 11723 11725
add0 8
law 11727
subst 11718 8 11714 11726 11728
mp 11715 11716 11729
+ 11271 6
= 11731 1
s 19
s 11664
= 11734 1
s 20
s 11662
= 11737 1
+ 17 9
+ 112 11346
= 11740 113
= 1 10415
subst 11742 10401 9 11395 10431
refl 11739
law 11744
subst 11741 9 10401 11743 11745
= 1 11740
addS 17 8
law 11748
subst 11747 11739 11736 11749 11745
subst 11738 11739 11709 11746 11750
= 11734 193
refl 11733
law 11753
subst 11752 19 20 956 11754
subst 11735 11736 11709 11751 11755
addS 18 1
law 11757
subst 11732 11733 11709 11756 11758
intro 11759
gen 11760
mp 11712 11730 11761
gen 11762
gen 11763
mp 24 11707 11764
intro 11765
= 10401 7798
imp 14 11767
all 11768
= 7859 2
ind 14
+ 0 5
= 1 11772
refl 2
law 11774
subst 11773 2 1 11176 11775
subst 11154 1 2 11776 7863
mp 11770 11771 11777
= 11346 1
s 13
= 1 7801
spec 11 1 956
spec 10 5 11782
subst 11781 7798 11780 11783 7875
= 11346 193
refl 9
law 11786
subst 11785 8 13 956 11787
subst 11779 11780 7798 11784 11788
subst 10416 9 7798 11789 11395
intro 11790
gen 11791
mp 11769 11778 11792
gen 11793
mp 16 11766 11794
intro 11795
+ 6 193
s 10401
= 11797 11798
imp 10 11799
all 11800
+ 193 0
= 11802 7860
ind 10
+ 6 0
= 11805 1
subst 10352 1 7859 11723 10377
add0 193
law 11808
subst 11806 193 7860 11807 11809
mp 11803 11804 11810
+ 168 6
= 11812 1
s 7
s 7804
= 11815 1
s 9
s 11346
= 11818 193
refl 11817
law 11820
subst 11819 9 10401 11743 11821
= 11815 193
refl 11814
law 11824
subst 11823 7 9 956 11825
subst 11816 11817 11798 11822 11826
addS 6 1
law 11828
subst 11813 11814 11798 11827 11829
intro 11830
gen 11831
mp 11801 11811 11832
gen 11833
mp 12 11796 11834
intro 11835
+ 0 193
= 11837 193
imp 3 11838
all 11839
+ 0 0
= 11841 0
ind 3
add0 0
law 11844
mp 11842 11843 11845
+ 0 6
= 11847 1
s 2
s 11772
= 11850 193
refl 11849
law 11852
subst 11851 2 1 956 11853
addS 0 1
law 11855
subst 11848 11849 193 11854 11856
intro 11857
gen 11858
mp 11840 11846 11859
mp 4 11836 11860"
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
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ n8)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 + n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n12 + n11))) → False)) → False) → False)) → False))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 + n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + (n12 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n8) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n11)) → False)) → False) → False)) → False))))) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + n13) = n8) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)) → False)) → False) → False)) → False) → (n12 = (n9 + n11)))))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ n8))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 + n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n12 + n11))))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 + n11)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + (n12 + n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n9)))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n8)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n11)))))))) → (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n10 + n13) = n8)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)))) → (n12 = (n9 + n11))))))))))))))))))))))))) :=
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
