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
+ 6 2
= 82 14
imp 83 10
all 84
imp 85 10
z
= 2 87
imp 88 10
s 87
s 90
+ 91 2
* 31 0
s 93
= 92 94
imp 95 10
all 96
imp 97 10
* 2 94
+ 99 90
= 4 100
imp 101 10
all 102
imp 103 10
imp 104 10
imp 98 105
imp 106 10
imp 89 107
= 25 6
imp 109 10
all 110
imp 111 10
= 82 0
imp 113 10
all 114
imp 115 10
* 31 4
s 117
= 92 118
imp 119 10
all 120
imp 121 10
v n5
* 2 118
+ 124 90
= 123 125
imp 126 10
all 127
imp 128 10
imp 129 10
imp 122 130
imp 131 10
imp 132 10
imp 116 133
imp 112 134
all 135
imp 136 10
imp 108 137
imp 138 10
imp 139 10
imp 86 140
imp 141 10
imp 142 10
all 143
imp 144 10
all 145
all 146
all 147
= 3 6
imp 149 10
all 150
imp 151 10
= 82 4
imp 153 10
all 154
imp 155 10
* 31 123
s 157
= 92 158
imp 159 10
all 160
imp 161 10
* 2 158
+ 163 90
= 26 164
imp 165 10
all 166
imp 167 10
imp 168 10
imp 162 169
imp 170 10
imp 171 10
imp 156 172
imp 152 173
all 174
imp 132 86
imp 116 176
imp 175 177
all 178
all 179
all 180
all 181
all 182
imp 183 10
imp 148 184
imp 185 10
imp 186 10
imp 81 187
imp 188 10"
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
imp 186 89
imp 717 204
all 718
all 719
s 51
+ 721 1
* 6 112
s 723
= 722 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 51
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 192 737
= 722 425
imp 739 89
all 740
imp 741 89
* 1 425
+ 743 51
= 364 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
imp 751 89
imp 264 752
imp 186 753
all 754
imp 755 89
imp 738 756
imp 757 89
imp 758 89
imp 204 759
imp 760 89
imp 761 89
all 762
imp 763 89
all 764
all 765
all 766
= 665 5
imp 768 89
all 769
imp 770 89
* 6 364
s 772
= 722 773
imp 774 89
all 775
imp 776 89
* 1 773
+ 778 51
= 512 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 777 784
imp 785 89
imp 786 89
imp 363 787
imp 771 788
all 789
imp 751 204
imp 264 791
imp 790 792
all 793
all 794
all 795
all 796
all 797
imp 798 89
imp 767 799
imp 800 89
hyp
mp 716 802 802
= 8 168
imp 804 89
all 805
imp 806 89
= 8 283
imp 808 89
all 809
imp 810 89
imp 811 752
imp 186 812
all 813
imp 814 89
imp 738 815
imp 816 89
imp 817 89
imp 807 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 764 823
all 824
= 8 0
imp 826 89
all 827
imp 828 89
* 6 17
s 830
= 722 831
imp 832 89
all 833
imp 834 89
* 1 831
+ 836 51
= 112 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 835 842
imp 843 89
imp 192 844
imp 737 89
imp 829 846
imp 186 847
all 848
imp 849 89
imp 845 850
imp 851 89
imp 852 89
imp 829 853
imp 854 89
imp 855 89
all 856
imp 857 89
ind 764
= 2 0
imp 860 89
all 861
imp 862 89
= 0 0
imp 864 89
* 51 5
s 866
= 722 867
imp 868 89
all 869
imp 870 89
* 1 867
+ 872 51
= 17 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 871 878
imp 879 89
imp 865 880
imp 844 89
imp 829 882
imp 229 883
all 884
imp 885 89
imp 881 886
imp 887 89
imp 888 89
imp 863 889
imp 890 89
spec 856 0 802
spec 92 0 802
mp 863 802 893
refl 0
law 895
mp 864 802 896
intro 897
dne 898
intro 899
mp 881 802 900
= 216 0
imp 902 89
all 903
imp 904 89
spec 181 0 802
imp 108 229
imp 225 907
all 908
spec 125 51 802
spec 909 1 910
spec 908 0 911
mp 229 912 802
mp 829 913 802
mp 905 906 914
intro 915
intro 916
intro 917
gen 918
mp 885 901 919
intro 920
mp 888 894 921
intro 922
mp 891 892 923
intro 924
mp 858 859 925
s 6
* 927 17
s 928
= 722 929
imp 930 89
all 931
imp 932 89
* 1 929
+ 934 51
= 112 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 933 940
imp 941 89
imp 942 89
imp 192 751
= 8 561
imp 945 89
all 946
imp 947 89
imp 948 787
imp 186 949
all 950
imp 951 89
imp 944 952
imp 953 89
imp 954 89
imp 811 955
imp 956 89
imp 957 89
all 958
imp 959 89
spec 958 1 802
= 25 168
imp 962 89
all 963
imp 964 89
imp 121 108
imp 375 966
spec 125 1 802
spec 124 5 968
spec 967 6 969
mp 204 970 802
spec 102 5 802
mp 965 971 972
mp 807 802 973
mp 738 802 802
= 1 168
imp 976 89
spec 789 1 802
mp 186 978 802
spec 252 1 802
spec 251 17 980
spec 210 1 802
spec 209 168 982
mp 811 983 802
mp 977 984 802
mp 287 981 985
mp 264 979 986
mp 752 802 987
intro 988
s 283
* 990 127
s 991
= 722 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 51
= 364 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 996 1003
imp 1004 89
subst 786 1 168 802 802
mp 1005 802 1006
intro 1007
mp 752 802 1008
intro 1009
mp 977 989 1010
intro 1011
dne 1012
intro 1013
intro 1014
gen 1015
mp 814 975 1016
intro 1017
mp 817 974 1018
intro 1019
mp 820 961 1020
intro 1021
intro 1022
mp 755 802 802
intro 1024
intro 1025
mp 757 802 1026
intro 1027
dne 1028
mp 755 1023 1029
intro 1030
intro 975
intro 1032
mp 757 802 1033
intro 1034
dne 1035
mp 738 1031 1036
intro 1037
mp 758 802 802
intro 1039
intro 1040
mp 760 802 1041
intro 1042
dne 1043
mp 758 1038 1044
intro 1045
mp 204 802 802
intro 1047
intro 1048
mp 760 802 1049
intro 1050
dne 1051
mp 204 1046 1052
intro 1053
mp 761 1054 802
mp 960 802 1055
intro 1056
gen 1057
mp 763 802 1058
intro 1059
dne 1060
mp 823 802 1061
intro 1062
= 7 6
imp 1064 89
all 1065
imp 1066 89
= 193 0
imp 1068 89
imp 1069 942
s 168
+ 1071 1
= 1072 5
imp 1073 89
all 1074
imp 1075 89
imp 807 846
imp 1076 1077
all 1078
imp 1079 89
imp 1070 1080
imp 1081 89
imp 1082 89
imp 1067 1083
imp 1084 89
spec 821 193 802
spec 92 193 802
mp 1067 802 1087
intro 802
mp 1070 802 1089
= 1072 168
imp 1091 89
all 1092
imp 1093 89
spec 181 6 802
+ 990 1
= 1096 17
imp 1097 89
all 1098
imp 1099 89
= 1096 5
imp 1101 89
all 1102
imp 1103 89
imp 108 1104
imp 1100 1105
s 561
+ 1107 1
= 1108 17
imp 1109 89
all 1110
imp 1111 89
= 1108 5
imp 1113 89
all 1114
imp 1115 89
imp 108 1116
imp 1112 1117
all 1118
spec 125 927 802
spec 1119 1 1120
spec 1106 6 1121
mp 1076 1122 802
mp 807 1123 802
mp 1094 1095 1124
intro 1125
intro 1126
intro 1127
gen 1128
mp 1079 1090 1129
intro 1130
mp 1082 1088 1131
intro 1132
mp 1085 1086 1133
intro 1134
mp 823 802 1135
intro 1136
mp 943 1063 1137
intro 1138
dne 1139
intro 1140
gen 1141
mp 825 926 1142
gen 1143
gen 1144
mp 767 802 1145
imp 771 89
imp 1147 264
spec 719 5 802
spec 1148 1 1149
mp 264 979 802
mp 751 1151 802
intro 1152
mp 717 1150 1153
intro 1154
intro 1155
intro 1156
gen 1157
gen 1158
gen 1159
gen 1160
gen 1161
mp 798 1146 1162
intro 1163
mp 801 803 1164
intro 1165
intro 1166
imp 204 89
spec 559 1 802
spec 558 5 1169
mp 1168 1170 802
mp 186 802 1171
intro 1172
dne 1173
intro 1174
gen 1175
gen 1176
mp 720 1167 1177
intro 1178
imp 363 268
imp 229 1180
all 1181
+ 364 17
+ 1183 1
= 1184 5
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1182 1189
imp 1190 89
imp 1191 89
imp 229 1192
imp 1193 89
imp 1194 89
all 1195
+ 512 112
+ 1197 1
= 1198 5
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 271 1203
imp 1204 89
imp 1205 89
imp 229 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
spec 281 113 802
spec 1211 5 1212
* 563 5
s 1214
= 562 1215
imp 1216 89
all 1217
imp 1218 89
* 1 1215
+ 1220 127
= 17 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1219 1226
imp 1227 89
= 169 519
imp 1229 89
all 1230
imp 1231 89
* 168 690
s 1233
= 7 1234
imp 1235 89
all 1236
imp 1237 89
v n9
* 1 1234
+ 1240 5
= 1239 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1238 1246
imp 1247 89
imp 1248 325
imp 1232 1249
all 1250
all 1251
imp 1252 89
imp 1228 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 699 650
imp 683 1262
all 1263
all 1264
imp 1265 89
all 1266
+ 364 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
= 8 364
imp 1273 89
all 1274
imp 1275 89
imp 1276 268
imp 229 1277
all 1278
+ 512 1
= 1280 5
imp 1281 89
all 1282
imp 1283 89
imp 1248 650
imp 1232 1285
all 1286
all 1287
imp 1288 89
all 1289
imp 1290 89
imp 1284 1291
imp 1279 1292
imp 229 1293
+ 519 1
= 1295 5
imp 1296 89
all 1297
imp 1298 89
* 168 1239
s 1300
= 7 1301
imp 1302 89
all 1303
imp 1304 89
v n10
* 1 1301
+ 1307 5
= 1306 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1305 1313
imp 1314 89
imp 1315 650
imp 511 1316
all 1317
all 1318
imp 1319 89
all 1320
imp 1321 89
imp 1299 1322
imp 271 1323
imp 229 1324
all 1325
+ 690 1
= 1327 5
imp 1328 89
all 1329
imp 1330 89
v n11
= 1332 521
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 518 1337
imp 1338 89
imp 1339 650
imp 511 1340
all 1341
all 1342
imp 1343 89
all 1344
imp 1345 89
imp 1331 1346
imp 271 1347
imp 229 1348
all 1349
all 1350
spec 663 127 802
spec 1351 112 1352
spec 1326 17 1353
spec 1294 1 1354
mp 229 1355 802
mp 1182 1356 802
= 1268 1183
imp 1358 89
all 1359
imp 1360 89
= 1280 1197
imp 1362 89
all 1363
imp 1364 89
imp 1202 1284
imp 1365 1366
= 1295 17
imp 1368 89
all 1369
imp 1370 89
imp 108 1299
imp 1371 1372
all 1373
+ 127 5
spec 125 127 802
spec 1374 1375 1376
spec 1367 1 1377
= 1375 1375
spec 1359 5 802
refl 1375
law 1381
mp 1379 1380 1382
intro 1383
mp 1361 1378 1384
mp 1188 1385 802
mp 1272 1357 1386
+ 563 1
s 512
* 1389 5
s 1390
= 1388 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 364
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
= 169 690
imp 1405 89
all 1406
imp 1407 89
imp 1315 325
imp 1408 1409
all 1410
all 1411
imp 1412 89
imp 1404 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
* 563 112
s 1422
= 562 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 127
= 5 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
= 7 381
imp 1437 89
all 1438
imp 1439 89
* 1 381
+ 1441 5
= 127 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
= 112 1442
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1440 1454
imp 1455 89
imp 1449 1456
imp 1232 1457
all 1458
all 1459
imp 1460 89
imp 1436 1461
imp 1462 89
imp 1463 89
all 1464
imp 1276 416
imp 229 1466
all 1467
= 8 512
imp 1469 89
all 1470
imp 1471 89
imp 1472 497
imp 229 1473
all 1474
* 1389 127
s 1476
= 169 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 17
= 5 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
= 364 521
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 518 1495
imp 1496 89
imp 1497 535
imp 1408 1498
all 1499
all 1500
imp 1501 89
imp 1490 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 264 1507
imp 1475 1508
imp 493 1509
imp 264 368
imp 229 1511
all 1512
= 169 384
imp 1514 89
all 1515
imp 1516 89
* 1 384
+ 1518 17
= 5 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
= 512 692
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 689 1531
imp 1532 89
= 112 692
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 689 1538
imp 1539 89
imp 1533 1540
imp 511 1541
all 1542
all 1543
imp 1544 89
imp 1526 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 363 1550
imp 1513 1551
imp 359 1552
all 1553
spec 551 1 802
spec 550 5 1555
spec 1554 112 1556
spec 1510 17 1557
mp 225 1558 802
mp 1468 1559 802
= 1198 17
imp 1561 89
all 1562
imp 1563 89
= 113 1197
imp 1565 89
all 1566
imp 1567 89
+ 519 127
= 128 1569
imp 1570 89
all 1571
imp 1572 89
+ 1569 1
= 1574 5
imp 1575 89
all 1576
imp 1577 89
imp 1578 635
imp 1573 1579
= 1268 17
imp 1581 89
all 1582
imp 1583 89
imp 108 1272
imp 1584 1585
all 1586
spec 125 17 802
spec 1587 1183 1588
spec 1580 5 1589
+ 17 364
= 1591 1183
spec 1566 364 802
+ 1 112
= 113 1594
spec 15 17 802
spec 1595 364 1596
mp 1592 1593 1597
intro 1598
mp 1568 1590 1599
mp 1564 1600 802
mp 117 1560 1601
+ 1389 1
s 519
* 1604 5
s 1605
= 1603 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 512
= 17 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
= 169 1239
imp 1620 89
all 1621
imp 1622 89
* 168 1306
s 1624
= 7 1625
imp 1626 89
all 1627
imp 1628 89
* 1 1625
+ 1630 5
= 1332 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1629 1636
imp 1637 89
imp 1638 325
imp 1623 1639
all 1640
all 1641
imp 1642 89
imp 1619 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
spec 1649 1 802
imp 1248 1456
imp 1232 1653
all 1654
all 1655
imp 1656 89
imp 1436 1657
imp 1658 89
spec 1416 17 802
mp 1436 802 802
= 665 690
imp 1662 89
all 1663
imp 1664 89
* 283 512
s 1666
= 7 1667
imp 1668 89
all 1669
imp 1670 89
* 1 1667
+ 1672 5
= 364 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1671 1678
imp 1679 89
= 127 1673
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1671 1685
imp 1686 89
imp 1680 1687
imp 1665 1688
= 364 692
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 689 1694
imp 1695 89
imp 1533 1696
imp 1623 1697
all 1698
spec 1699 5 802
spec 1689 1 1700
mp 1232 1701 802
* 283 1239
s 1703
= 7 1704
imp 1705 89
all 1706
imp 1707 89
* 1 1704
+ 1709 5
= 1306 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1708 1715
imp 1716 89
imp 1717 1680
imp 1665 1718
imp 1638 1533
imp 1623 1720
all 1721
spec 1722 5 802
spec 1719 1 1723
mp 1232 1724 802
mp 1248 1725 802
mp 1449 1702 1726
intro 1727
intro 1728
gen 1729
gen 1730
mp 1656 1661 1731
intro 1732
mp 1659 1660 1733
intro 1734
mp 1418 1652 1735
intro 1736
intro 1737
mp 1460 802 802
intro 1739
intro 1740
mp 1462 802 1741
intro 1742
dne 1743
mp 1460 1738 1744
intro 1745
intro 1661
intro 1747
mp 1462 802 1748
intro 1749
dne 1750
mp 1436 1746 1751
intro 1752
mp 1463 1753 802
mp 1651 802 1754
intro 1755
gen 1756
mp 1465 1602 1757
intro 1758
dne 1759
mp 1421 802 1760
intro 1761
gen 1762
mp 1267 1387 1763
intro 1764
dne 1765
intro 1766
mp 1188 802 802
intro 1768
intro 1769
mp 1190 802 1770
intro 1771
dne 1772
mp 1188 1767 1773
intro 1774
mp 1182 802 802
intro 1776
intro 1777
mp 1190 802 1778
intro 1779
dne 1780
mp 1182 1775 1781
intro 1782
mp 1191 802 802
intro 1784
intro 1785
mp 1193 802 1786
intro 1787
dne 1788
mp 1191 1783 1789
intro 1790
mp 229 802 802
intro 1792
intro 1793
mp 1193 802 1794
intro 1795
dne 1796
mp 229 1791 1797
intro 1798
mp 1194 1799 802
mp 1261 802 1800
intro 1801
gen 1802
mp 1196 1213 1803
intro 1804
dne 1805
gen 1806
gen 1807
gen 1808
gen 1809
mp 716 1179 1810
intro 1811
= 169 127
imp 1813 89
all 1814
imp 1815 89
imp 699 1456
imp 1816 1817
all 1818
all 1819
imp 1820 89
all 1821
imp 1822 89
imp 264 1823
all 1824
= 25 17
imp 1826 89
all 1827
imp 1828 89
spec 1824 5 802
spec 92 5 802
mp 1829 1830 1831
intro 1832
= 169 561
imp 1834 89
all 1835
imp 1836 89
imp 1837 1817
all 1838
all 1839
imp 1840 89
all 1841
imp 1842 89
imp 423 1843
imp 1824 1844
all 1845
= 2 17
imp 1847 89
all 1848
imp 1849 89
= 169 0
imp 1851 89
all 1852
imp 1853 89
imp 1854 651
all 1855
all 1856
imp 1857 89
all 1858
imp 1859 89
imp 1850 1860
ind 1824
= 512 1442
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1440 1867
imp 1868 89
= 0 318
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 307 1874
imp 1875 89
imp 1869 1876
imp 1854 1877
all 1878
all 1879
spec 1858 0 802
= 169 17
imp 1882 89
all 1883
imp 1884 89
spec 181 5 802
= 665 0
imp 1887 89
all 1888
imp 1889 89
imp 97 771
imp 1890 1891
= 562 17
imp 1893 89
all 1894
imp 1895 89
= 562 5
imp 1897 89
all 1898
imp 1899 89
imp 108 1900
imp 1896 1901
all 1902
spec 125 6 802
spec 1903 0 1904
spec 1892 5 1905
mp 1854 1906 802
spec 97 5 802
mp 1850 1907 1908
mp 1885 1886 1909
intro 1910
dne 1911
intro 1912
intro 1913
gen 1914
gen 1915
mp 1880 1881 1916
intro 1917
intro 1918
mp 1861 1862 1919
mp 264 802 802
= 169 563
imp 1922 89
all 1923
imp 1924 89
imp 1248 535
imp 1925 1926
all 1927
all 1928
imp 1929 89
all 1930
imp 1931 89
= 519 1673
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1671 1937
imp 1938 89
imp 1939 89
all 1940
imp 699 89
all 1942
imp 1943 89
= 1239 318
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 307 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
all 1954
spec 335 364 802
spec 1955 127 1956
spec 1944 5 1957
= 169 1389
imp 1959 89
all 1960
imp 1961 89
imp 1315 1540
imp 1962 1963
all 1964
all 1965
imp 1966 89
all 1967
imp 1968 89
* 561 364
s 1970
= 169 1971
imp 1972 89
all 1973
imp 1974 89
* 1 1971
+ 1976 17
= 5 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1975 1982
imp 1983 89
imp 1696 1540
imp 683 1985
all 1986
all 1987
imp 1988 89
imp 1984 1989
imp 1990 89
imp 1991 89
all 1992
= 216 364
imp 1994 89
all 1995
imp 1996 89
= 59 512
imp 1998 89
all 1999
imp 2000 89
imp 1276 2001
imp 229 2002
all 2003
* 563 512
s 2005
= 169 2006
imp 2007 89
all 2008
imp 2009 89
* 1 2006
+ 2011 17
= 5 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2010 2017
imp 2018 89
= 512 1241
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 1238 2024
imp 2025 89
= 112 1241
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 1238 2031
imp 2032 89
imp 2026 2033
imp 1232 2034
all 2035
all 2036
imp 2037 89
imp 2019 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 1276 2043
imp 2004 2044
imp 1997 2045
= 216 512
imp 2047 89
all 2048
imp 2049 89
= 59 519
imp 2051 89
all 2052
imp 2053 89
imp 264 2054
imp 229 2055
all 2056
* 283 519
s 2058
= 169 2059
imp 2060 89
all 2061
imp 2062 89
* 1 2059
+ 2064 17
= 5 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2063 2070
imp 2071 89
= 519 1308
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 1305 2077
imp 2078 89
= 112 1308
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 1305 2084
imp 2085 89
imp 2079 2086
imp 511 2087
all 2088
all 2089
imp 2090 89
imp 2072 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 1472 2096
imp 2057 2097
imp 2050 2098
all 2099
= 690 521
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 518 2105
imp 2106 89
imp 2107 535
imp 511 2108
all 2109
all 2110
imp 2111 89
imp 507 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 264 2117
imp 500 2118
imp 493 2119
all 2120
all 2121
spec 551 5 802
spec 2122 112 2123
spec 2100 17 2124
spec 2046 1 2125
mp 359 2126 802
= 8 519
imp 2128 89
all 2129
imp 2130 89
imp 2131 2001
imp 229 2132
spec 2133 1 802
mp 229 2134 802
= 128 512
imp 2136 89
all 2137
imp 2138 89
= 25 364
imp 2140 89
all 2141
imp 2142 89
imp 1272 108
imp 2143 2144
spec 124 112 968
spec 2145 364 2146
mp 363 2147 802
mp 2139 2148 802
mp 1472 2135 2149
intro 2150
intro 2151
gen 2152
mp 371 2127 2153
= 1295 127
imp 2155 89
all 2156
imp 2157 89
= 25 690
imp 2159 89
all 2160
imp 2161 89
imp 1331 108
imp 2162 2163
spec 124 512 968
spec 2164 112 2165
* 561 519
s 2167
= 7 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 5
= 690 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
= 8 690
imp 2182 89
all 2183
imp 2184 89
imp 2181 2185
= 8 1239
imp 2187 89
all 2188
imp 2189 89
imp 1248 2190
all 2191
= 1306 318
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 307 2197
imp 2198 89
= 8 1306
imp 2200 89
all 2201
imp 2202 89
imp 2199 2203
all 2204
all 2205
spec 556 512 802
spec 2206 364 2207
spec 2192 17 2208
spec 2186 1 2209
mp 1939 2210 802
mp 2131 2166 2211
mp 2158 2212 802
mp 363 2154 2213
= 169 1604
imp 2215 89
all 2216
imp 2217 89
imp 1638 2033
imp 2218 2219
all 2220
all 2221
imp 2222 89
all 2223
imp 2224 89
spec 2223 1 802
= 5 364
imp 2227 89
= 665 519
imp 2229 89
all 2230
imp 2231 89
* 283 690
s 2233
= 7 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 5
= 512 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
= 127 2240
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2238 2252
imp 2253 89
imp 2247 2254
imp 2232 2255
= 364 1308
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 1305 2261
imp 2262 89
imp 2079 2263
imp 1408 2264
all 2265
spec 2266 5 802
spec 2256 1 2267
mp 683 2268 802
* 283 1306
s 2270
= 7 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 5
= 1332 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
imp 2284 2247
imp 2232 2285
* 168 1332
s 2287
= 7 2288
imp 2289 89
all 2290
imp 2291 89
v n12
* 1 2288
+ 2294 5
= 2293 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2292 2300
imp 2301 89
imp 2302 2079
imp 1408 2303
all 2304
spec 2305 5 802
spec 2286 1 2306
mp 683 2307 802
mp 1315 2308 802
mp 1696 2269 2309
intro 2310
= 25 512
imp 2312 89
all 2313
imp 2314 89
= 17 1
imp 2316 89
imp 2317 771
imp 121 2318
spec 210 5 802
spec 2319 364 2320
= 665 6
imp 2322 89
all 2323
imp 2324 89
imp 2325 121
spec 252 5 802
spec 2326 364 2327
mp 1962 2328 802
mp 2315 2321 2329
mp 2228 2330 802
mp 683 2311 2331
mp 1540 802 2332
intro 2333
* 6 690
s 2335
= 169 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 17
= 127 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
= 1 17
refl 5
law 2351
subst 2350 5 364 802 2352
* 1389 1239
s 2354
= 7 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 5
= 1306 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
* 1604 690
s 2369
= 7 2370
imp 2371 89
all 2372
imp 2373 89
* 1 2370
+ 2375 5
= 127 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2374 2381
imp 2382 89
= 562 2355
imp 2384 89
all 2385
imp 2386 89
+ 2360 127
= 1306 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2387 2393
imp 2394 89
* 1604 1306
s 2396
= 1388 2397
imp 2398 89
all 2399
imp 2400 89
* 1 2397
+ 2402 364
= 1332 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2401 2408
imp 2409 89
= 7 2397
imp 2411 89
all 2412
imp 2413 89
+ 2402 5
= 1332 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2414 2420
imp 2421 89
= 127 1
imp 2422 2423
imp 2410 2424
s 690
* 2426 1332
s 2427
= 169 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 17
= 2293 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
= 7 2428
imp 2442 89
all 2443
imp 2444 89
+ 2433 5
= 2293 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2445 2451
imp 2452 89
imp 2453 104
imp 2441 2454
all 2455
* 283 2293
s 2457
= 169 2458
imp 2459 89
all 2460
imp 2461 89
v n13
* 1 2458
+ 2464 17
= 2463 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2462 2470
imp 2471 89
= 7 2458
imp 2473 89
all 2474
imp 2475 89
+ 2464 5
= 2463 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 2484 104
imp 2472 2485
all 2486
all 2487
v n14
= 2489 462
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 460 2494
imp 2495 89
= 2489 617
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 616 2501
imp 2502 89
imp 2503 104
imp 2496 2504
all 2505
all 2506
all 2507
spec 630 1239 802
spec 2508 690 2509
spec 2488 364 2510
spec 2456 112 2511
spec 2425 1 2512
mp 2395 2513 802
mp 2368 2514 802
subst 2383 112 1 2515 802
intro 2516
* 6 1306
s 2518
= 169 2519
imp 2520 89
all 2521
imp 2522 89
* 1 2519
+ 2524 17
= 1332 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2523 2530
imp 2531 89
= 1 512
refl 364
law 2534
subst 2533 364 5 2353 2535
subst 2532 5 364 2536 802
mp 2368 2517 2537
subst 2349 364 5 2353 2538
mp 1540 802 2539
intro 2540
mp 2228 2334 2541
intro 2542
dne 2543
intro 2544
intro 2545
gen 2546
gen 2547
mp 1966 2226 2548
intro 2549
intro 2550
mp 1988 802 802
intro 2552
intro 2553
mp 1990 802 2554
intro 2555
dne 2556
mp 1988 2551 2557
intro 2558
mp 1984 802 802
intro 2560
intro 2561
mp 1990 802 2562
intro 2563
dne 2564
mp 1984 2559 2565
intro 2566
mp 1991 2567 802
mp 2225 802 2568
intro 2569
gen 2570
mp 1993 2214 2571
intro 2572
dne 2573
mp 1969 802 2574
intro 2575
gen 2576
mp 1941 1958 2577
intro 2578
dne 2579
mp 1932 802 2580
intro 2581
gen 2582
mp 1822 1921 2583
intro 2584
dne 2585
intro 2586
imp 186 108
imp 965 2588
spec 124 193 968
spec 2589 17 2590
spec 102 1 802
mp 102 2591 2592
mp 423 2593 802
mp 264 2587 2594
intro 2595
intro 2596
gen 2597
mp 1846 1920 2598
mp 1825 1833 2599
intro 2600
intro 2601
intro 2602
gen 2603
gen 2604
gen 2605
gen 2606
mp 664 1812 2607
intro 2608
+ 470 5
= 2610 364
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 616 2615
imp 2616 89
+ 470 17
= 2618 364
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 460 2623
imp 2624 89
= 665 1971
imp 2626 89
all 2627
imp 2628 89
* 1971 1
+ 2630 112
= 2631 512
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2629 2636
imp 2637 89
= 7 1971
imp 2639 89
all 2640
imp 2641 89
+ 2630 5
= 2643 512
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
imp 2650 2316
imp 2638 2651
* 2006 1
+ 2653 17
= 2654 519
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2010 2659
imp 2660 89
= 7 2006
imp 2662 89
all 2663
imp 2664 89
+ 2653 5
= 2666 519
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2665 2671
imp 2672 89
imp 2673 104
imp 2661 2674
all 2675
= 587 690
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 586 2681
imp 2682 89
= 289 690
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 287 2688
imp 2689 89
imp 2690 104
imp 2683 2691
all 2692
all 2693
spec 606 127 802
spec 2694 302 2695
spec 2676 5 2696
spec 2652 1 2697
+ 1976 5
= 512 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2642 2704
imp 2705 89
imp 2706 2650
* 514 1
+ 2708 5
= 2709 519
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 518 2714
imp 2715 89
imp 528 2716
all 2717
= 690 318
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 307 2723
imp 2724 89
= 309 690
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 307 2730
imp 2731 89
imp 2725 2732
all 2733
all 2734
spec 611 127 802
spec 2735 112 2736
spec 2718 17 2737
spec 2707 5 2738
mp 469 2739 802
mp 2625 2698 2740
spec 2707 1 2738
mp 624 2742 802
mp 2617 2741 2743
intro 2744
intro 2745
gen 2746
gen 2747
gen 2748
gen 2749
gen 2750
mp 631 2609 2751
intro 2752
mp 307 802 802
intro 2754
intro 2755
mp 324 802 2756
intro 2757
dne 2758
mp 307 802 2759
mp 322 802 802
intro 2761
intro 2762
mp 324 802 2763
intro 2764
dne 2765
spec 2620 1 802
* 428 5
+ 2768 17
= 2769 1
= 1 364
refl 127
law 2772
subst 2771 127 318 802 2773
= 2769 42
= 470 461
spec 66 303 802
spec 2776 1 2777
refl 309
law 2779
subst 2775 308 317 2778 2780
subst 2770 318 127 2774 2781
mp 310 2767 2782
intro 2783
mp 2622 802 2784
intro 2785
gen 2786
mp 321 2766 2787
intro 2788
dne 2789
mp 313 2760 2790
intro 2791
intro 2792
gen 2793
gen 2794
gen 2795
gen 2796
mp 612 2753 2797
intro 2798
imp 573 89
all 2800
= 112 17
+ 568 17
= 569 2803
+ 1 127
= 2805 1594
= 127 112
imp 2806 2807
+ 1 364
= 2809 13
= 364 5
imp 2810 2811
all 2812
spec 46 112 802
spec 2813 17 2814
spec 2808 568 2815
* 563 17
+ 2817 127
= 2818 1
= 512 1
* 563 1
+ 2821 112
+ 2817 112
= 2822 2823
= 1 5
imp 264 2316
imp 121 2826
spec 214 5 802
spec 2827 1 2828
= 665 563
imp 2830 89
all 2831
imp 2832 89
= 562 1389
imp 2834 89
all 2835
imp 2836 89
+ 1214 112
= 2838 512
+ 2821 127
= 2840 512
imp 2841 204
imp 2839 2842
imp 2837 2843
= 1388 1604
imp 2845 89
all 2846
imp 2847 89
+ 1390 127
= 2849 519
* 1389 1
+ 2851 364
= 2852 519
imp 2853 204
imp 2850 2854
imp 2848 2855
all 2856
= 1603 2426
imp 2858 89
all 2859
imp 2860 89
+ 1605 364
= 2862 690
* 1604 1
+ 2864 17
= 2865 690
imp 2866 204
imp 2863 2867
imp 2861 2868
all 2869
all 2870
s 1239
= 562 2872
imp 2873 89
all 2874
imp 2875 89
* 2426 5
+ 2877 112
= 2878 1239
* 2426 1
+ 2880 17
= 2881 1239
imp 2882 204
imp 2879 2883
imp 2876 2884
all 2885
all 2886
all 2887
= 569 1306
= 572 1306
imp 2890 204
imp 2889 2891
imp 567 2892
all 2893
all 2894
all 2895
all 2896
spec 581 364 802
spec 2897 127 2898
spec 2888 17 2899
spec 2871 112 2900
spec 2857 1 2901
spec 2844 5 2902
mp 2833 2903 802
mp 573 2904 802
mp 570 2905 802
mp 108 2829 2906
= 1388 1389
imp 2908 89
all 2909
imp 2910 89
= 2818 512
= 2822 512
imp 2913 264
imp 2912 2914
imp 2911 2915
= 1603 1604
imp 2917 89
all 2918
imp 2919 89
+ 1390 364
= 2921 519
+ 2851 127
= 2923 519
imp 2924 204
imp 2922 2925
imp 2920 2926
all 2927
+ 1604 1
= 2929 2426
imp 2930 89
all 2931
imp 2932 89
+ 1605 512
= 2934 690
imp 2935 2867
imp 2933 2936
all 2937
all 2938
spec 2888 112 2899
spec 2939 17 2940
spec 2928 5 2941
spec 2916 1 2942
mp 567 2943 802
mp 570 2944 802
mp 573 2945 802
mp 204 2907 2946
subst 2350 5 1 2947 2352
refl 1
law 2949
subst 2825 1 5 2948 2950
refl 2803
law 2952
subst 2824 5 1 2951 2953
= 1 2838
refl 572
law 2956
subst 2955 572 364 802 2957
subst 2820 572 2803 2954 2958
subst 2819 364 2803 2959 802
mp 2804 2816 2960
mp 2802 802 2961
intro 2962
gen 2963
mp 2801 802 2964
intro 2965
dne 2966
mp 37 802 2967
intro 2968
gen 2969
mp 590 802 2970
intro 2971
dne 2972
intro 2973
mp 598 802 802
intro 2975
intro 2976
mp 600 802 2977
intro 2978
dne 2979
mp 598 2974 2980
intro 2981
mp 287 802 802
intro 2983
intro 2984
mp 600 802 2985
intro 2986
dne 2987
mp 287 2982 2988
intro 2989
mp 601 2990 802
intro 2991
mp 591 802 802
intro 2993
intro 2994
mp 593 802 2995
intro 2996
dne 2997
mp 591 2992 2998
intro 2999
mp 586 802 802
intro 3001
intro 3002
mp 593 802 3003
intro 3004
dne 3005
mp 586 3000 3006
intro 3007
mp 594 3008 802
intro 3009
intro 3010
gen 3011
gen 3012
gen 3013
gen 3014
mp 607 2799 3015
intro 3016
s 2818
+ 3018 1
= 3019 2818
imp 3020 89
all 3021
imp 3022 89
spec 181 569 802
+ 2838 1
= 3025 2818
imp 3026 89
all 3027
imp 3028 89
= 3019 2838
imp 3030 89
all 3031
imp 3032 89
* 1389 112
+ 3034 364
s 3035
+ 3036 1
* 1389 17
+ 3038 127
= 3037 3039
imp 3040 89
all 3041
imp 3042 89
+ 3039 1
= 3044 5
imp 3045 89
all 3046
imp 3047 89
= 3037 5
imp 3049 89
all 3050
imp 3051 89
imp 3048 3052
imp 3043 3053
* 1604 127
+ 3055 512
s 3056
+ 3057 1
= 3058 17
imp 3059 89
all 3060
imp 3061 89
= 3058 5
imp 3063 89
all 3064
imp 3065 89
imp 108 3066
imp 3062 3067
all 3068
s 569
spec 125 3070 802
spec 3069 572 3071
spec 3054 569 3072
+ 2817 563
+ 3074 1
= 3075 2838
imp 3076 89
all 3077
imp 3078 89
= 3019 3074
imp 3080 89
all 3081
imp 3082 89
+ 3034 1389
= 3037 3084
imp 3085 89
all 3086
imp 3087 89
+ 3084 1
= 3089 5
imp 3090 89
all 3091
imp 3092 89
imp 3093 3052
imp 3088 3094
+ 568 561
spec 3069 3096 3071
spec 3095 572 3097
+ 2817 561
+ 3099 1
= 3100 3074
imp 3101 89
all 3102
imp 3103 89
= 3019 3099
imp 3105 89
all 3106
imp 3107 89
+ 3034 563
= 3037 3109
imp 3110 89
all 3111
imp 3112 89
+ 3109 1
= 3114 5
imp 3115 89
all 3116
imp 3117 89
imp 3118 3052
imp 3113 3119
+ 568 283
spec 3069 3121 3071
spec 3120 3096 3122
= 3070 3121
= 3018 1
imp 3125 3052
spec 110 3070 802
spec 3126 3121 3127
= 1 3099
addS 568 112
law 3130
refl 3121
law 3132
subst 3129 3121 3070 3131 3133
mp 3124 3128 3134
mp 3108 3123 3135
+ 2817 1
= 3137 2817
imp 3138 89
all 3139
imp 3140 89
+ 3034 1
= 3142 3034
imp 3143 89
all 3144
imp 3145 89
= 1388 5
imp 3147 89
all 3148
imp 3149 89
+ 3034 5
= 3114 3151
imp 3152 89
all 3153
imp 3154 89
imp 3150 3155
imp 3146 3156
+ 3055 1
= 3158 3055
imp 3159 89
all 3160
imp 3161 89
+ 3055 17
+ 3163 1
+ 3055 5
= 3164 3165
imp 3166 89
all 3167
imp 3168 89
imp 108 3169
imp 3162 3170
all 3171
* 2426 364
+ 3173 1
= 3174 112
imp 3175 89
all 3176
imp 3177 89
+ 3173 17
+ 3179 1
= 3180 135
imp 3181 89
all 3182
imp 3183 89
imp 108 3184
imp 3178 3185
all 3186
all 3187
spec 144 568 802
spec 3188 568 3189
spec 3172 283 3190
spec 3157 561 3191
spec 92 568 802
mp 3141 3192 3193
mp 567 3194 802
mp 3104 3136 3195
mp 3083 3098 3196
+ 1214 1
= 3198 2838
imp 3199 89
all 3200
imp 3201 89
= 3075 1214
imp 3203 89
all 3204
imp 3205 89
= 3089 3038
imp 3207 89
all 3208
imp 3209 89
+ 3038 1
= 3211 5
imp 3212 89
all 3213
imp 3214 89
imp 3215 3093
imp 3210 3216
+ 3055 1604
+ 3218 1
= 3219 17
imp 3220 89
all 3221
imp 3222 89
= 3219 5
imp 3224 89
all 3225
imp 3226 89
imp 108 3227
imp 3223 3228
all 3229
spec 125 3096 802
spec 3230 571 3231
spec 3217 572 3232
* 563 168
+ 3234 1
= 3235 1214
imp 3236 89
all 3237
imp 3238 89
= 3075 3234
imp 3240 89
all 3241
imp 3242 89
* 1389 283
= 3089 3244
imp 3245 89
all 3246
imp 3247 89
+ 3244 1
= 3249 5
imp 3250 89
all 3251
imp 3252 89
imp 3253 3093
imp 3248 3254
* 561 6
spec 3230 3256 3231
spec 3255 571 3257
= 3096 3256
= 3074 1
imp 3260 3093
spec 110 3096 802
spec 3261 3256 3262
= 1 3234
mulS 561 5
law 3265
refl 3256
law 3267
subst 3264 3256 3096 3266 3268
mp 3259 3263 3269
mp 3243 3258 3270
= 1388 563
imp 3272 89
all 3273
imp 3274 89
= 1603 1389
imp 3276 89
all 3277
imp 3278 89
= 3249 1390
imp 3280 89
all 3281
imp 3282 89
imp 771 3283
imp 3279 3284
= 2929 1604
imp 3286 89
all 3287
imp 3288 89
* 1604 17
+ 3290 1
= 3291 1605
imp 3292 89
all 3293
imp 3294 89
imp 108 3295
imp 3289 3296
all 3297
+ 2426 1
= 3299 112
imp 3300 89
all 3301
imp 3302 89
* 2426 17
+ 3304 1
= 3305 148
imp 3306 89
all 3307
imp 3308 89
imp 108 3309
imp 3303 3310
all 3311
all 3312
spec 157 561 802
spec 3313 561 3314
spec 3298 6 3315
spec 3285 1 3316
spec 92 561 802
mp 3275 3317 3318
mp 186 3319 802
mp 3239 3271 3320
mp 3206 3233 3321
= 572 572
spec 3200 17 802
mp 3323 3324 2957
intro 3325
mp 3202 3322 3326
mp 3079 3197 3327
mp 3033 3073 3328
= 572 569
= 2838 1
imp 3331 3048
spec 110 572 802
spec 3332 569 3333
= 1 2818
refl 569
law 3336
subst 3335 569 364 802 3337
subst 3331 364 569 3338 802
mp 3330 3334 3339
mp 3029 3329 3340
mp 3023 3024 3341
intro 3342
mp 186 3343 1171
intro 3344
dne 3345
intro 3346
intro 3347
intro 3348
gen 3349
gen 3350
gen 3351
gen 3352
gen 3353
gen 3354
mp 582 3017 3355
intro 3356
imp 2825 89
spec 209 5 982
imp 272 264
spec 206 5 802
spec 3360 1 3361
mp 200 3362 802
mp 204 3359 3363
imp 2316 121
spec 110 5 802
spec 3365 1 3366
subst 2825 1 5 802 2950
mp 104 3367 3368
mp 108 802 3369
intro 3370
mp 3358 3364 3371
intro 3372
gen 3373
gen 3374
mp 560 3357 3375
intro 3376
+ 5 317
= 3378 127
spec 2141 317 802
* 5 428
+ 17 3381
= 3382 1
= 25 42
spec 15 5 802
spec 3384 317 3385
subst 3383 318 127 2774 3386
mp 3379 3380 3387
intro 3388
mp 2143 802 3389
intro 3390
gen 3391
mp 321 2766 3392
intro 3393
dne 3394
intro 3395
gen 3396
gen 3397
gen 3398
gen 3399
mp 557 3377 3400
intro 3401
= 7 127
imp 3403 89
all 3404
imp 3405 89
* 773 1
* 1971 17
s 3408
= 3407 3409
imp 3410 89
all 3411
imp 3412 89
imp 3406 3413
all 3414
imp 3415 89
all 3416
imp 204 368
imp 229 3418
all 3419
* 6 512
s 3421
* 3422 1
* 1667 17
s 3424
= 3423 3425
imp 3426 89
all 3427
imp 3428 89
imp 423 3429
all 3430
imp 3431 89
all 3432
imp 3433 89
imp 3420 3434
imp 359 3435
spec 442 17 802
spec 3436 5 3437
mp 493 3438 802
mp 500 3439 802
+ 1976 112
= 5 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 2629 3446
imp 3447 89
imp 699 1540
imp 683 3449
all 3450
all 3451
imp 3452 89
imp 3448 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
s 2768
* 427 364
+ 3460 17
* 3459 3461
+ 364 3462
= 3463 462
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 460 3468
imp 3469 89
* 2006 112
s 3471
* 2005 519
+ 3473 127
* 3472 3474
+ 519 3475
= 3476 521
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 518 3481
imp 3482 89
imp 528 3483
imp 511 3484
all 3485
all 3486
imp 3487 89
imp 3470 3488
imp 3489 89
s 308
* 302 127
+ 3492 5
* 3491 3493
+ 127 3494
spec 3456 3495 802
= 25 427
imp 3497 89
all 3498
imp 3499 89
imp 121 2325
spec 175 5 802
spec 3501 302 3502
= 128 427
imp 3504 89
all 3505
imp 3506 89
= 25 127
imp 3508 89
all 3509
imp 3510 89
= 113 364
imp 3512 89
all 3513
imp 3514 89
imp 1272 121
imp 3515 3516
= 128 17
imp 3518 89
all 3519
imp 3520 89
imp 108 635
imp 3521 3522
all 3523
spec 125 5 802
spec 3524 112 3525
spec 3517 302 3526
mp 3511 3527 802
* 51 127
+ 3529 1
= 3530 427
imp 3531 89
all 3532
imp 3533 89
= 128 3529
imp 3535 89
all 3536
imp 3537 89
* 51 364
= 1268 3539
imp 3540 89
all 3541
imp 3542 89
+ 3539 1
= 3544 5
imp 3545 89
all 3546
imp 3547 89
imp 3548 1272
imp 3543 3549
= 1280 17
imp 3551 89
all 3552
imp 3553 89
imp 108 1284
imp 3554 3555
all 3556
* 51 112
spec 125 112 802
spec 3557 3558 3559
spec 3550 302 3560
= 112 3558
imp 2423 1272
spec 110 112 802
spec 3563 3558 3564
= 1 3529
spec 56 112 802
refl 3558
law 3568
subst 3566 3558 112 3567 3569
mp 3562 3565 3570
mp 3538 3561 3571
= 128 127
imp 3573 89
all 3574
imp 3575 89
= 216 283
imp 3577 89
all 3578
imp 3579 89
= 216 561
imp 3581 89
all 3582
imp 3583 89
= 3544 568
imp 3585 89
all 3586
imp 3587 89
imp 1272 3588
imp 3584 3589
= 216 563
imp 3591 89
all 3592
imp 3593 89
* 51 17
+ 3595 1
= 3596 1214
imp 3597 89
all 3598
imp 3599 89
imp 108 3600
imp 3594 3601
all 3602
= 3596 148
imp 3604 89
all 3605
imp 3606 89
imp 108 3607
imp 493 3608
all 3609
all 3610
spec 157 51 802
spec 3611 168 3612
spec 3603 112 3613
spec 3590 112 3614
spec 220 17 802
mp 3580 3615 3616
spec 92 112 802
mp 3576 3617 3618
mp 3534 3572 3619
mp 3507 3528 3620
mp 3500 3503 3621
mp 460 802 3622
* 1 3493
+ 3624 127
* 3625 303
+ 3626 5
= 3495 3627
spec 3465 3625 802
s 470
* 3630 3461
+ 364 3631
* 1 3461
+ 3633 364
* 3634 428
+ 3635 17
= 3632 3636
s 2630
* 1970 512
+ 3639 5
* 3638 3640
+ 512 3641
* 1 3640
+ 3643 512
* 3644 1971
+ 3645 5
= 3642 3646
all 3647
s 2653
* 2005 17
+ 3650 5
* 3649 3651
+ 17 3652
* 1 3651
+ 3654 17
* 3655 2006
+ 3656 5
= 3653 3657
all 3658
all 3659
spec 455 302 802
spec 3660 127 3661
spec 3648 5 3662
spec 3637 1 3663
mp 3628 3629 3664
intro 3665
mp 3467 3623 3666
intro 3667
mp 3470 802 3668
= 2708 3475
imp 3670 89
all 3671
imp 3672 89
= 690 2065
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 2063 3678
imp 3679 89
* 2059 1
= 3681 5
imp 3682 89
all 3683
imp 3684 89
+ 690 5
= 3686 2065
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 2063 3691
imp 3692 89
imp 3685 3693
imp 3680 3694
+ 3639 112
* 3409 3696
* 561 690
s 3698
= 169 3699
imp 3700 89
all 3701
imp 3702 89
* 1 3699
+ 3704 17
= 1239 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3703 3710
imp 3711 89
* 3699 1
= 3713 5
imp 3714 89
all 3715
imp 3716 89
+ 1239 5
= 3718 3705
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3703 3723
imp 3724 89
imp 3717 3725
imp 3712 3726
all 3727
= 169 1704
imp 3729 89
all 3730
imp 3731 89
+ 1709 17
= 1306 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3732 3738
imp 3739 89
* 1704 1
= 3741 5
imp 3742 89
all 3743
imp 3744 89
+ 1306 5
= 3746 3733
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3732 3751
imp 3752 89
imp 3745 3753
imp 3740 3754
all 3755
all 3756
= 1332 462
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 460 3762
imp 3763 89
+ 1332 5
= 3765 462
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 460 3770
imp 3771 89
imp 474 3772
imp 3764 3773
all 3774
all 3775
all 3776
spec 488 512 802
spec 3777 364 3778
spec 3757 5 3779
spec 3728 1 3780
spec 3695 3697 3781
mp 528 3782 802
= 2708 3472
imp 3784 89
all 3785
imp 3786 89
* 1389 519
s 3788
* 3789 127
s 3790
= 3681 3791
imp 3792 89
all 3793
imp 3794 89
* 3791 5
= 3681 3796
imp 3797 89
all 3798
imp 3799 89
imp 3795 3800
= 3713 17
imp 3802 89
all 3803
imp 3804 89
= 3713 69
imp 3806 89
all 3807
imp 3808 89
imp 3805 3809
all 3810
spec 249 773 802
spec 3811 3409 3812
spec 3801 3696 3813
= 7 512
imp 3815 89
all 3816
imp 3817 89
* 6 519
s 3819
* 3820 1
= 3821 3791
imp 3822 89
all 3823
imp 3824 89
imp 3818 3825
spec 3826 5 802
mp 511 3827 802
mp 3787 3814 3828
mp 3673 3783 3829
intro 3830
intro 3831
gen 3832
gen 3833
mp 3487 3669 3834
intro 3835
mp 3490 3496 3836
intro 3837
mp 3458 802 3838
intro 3839
gen 3840
mp 3417 3440 3841
intro 3842
dne 3843
intro 3844
intro 3845
intro 3846
gen 3847
gen 3848
gen 3849
gen 3850
mp 552 3402 3851
intro 3852
mp 460 802 802
intro 3854
intro 3855
mp 468 802 3856
intro 3857
dne 3858
mp 460 802 3859
mp 466 802 802
intro 3861
intro 3862
mp 468 802 3863
intro 3864
dne 3865
+ 512 17
= 3867 3441
imp 3868 89
all 3869
imp 3870 89
= 2630 17
imp 3872 89
all 3873
+ 519 112
+ 2011 127
= 3875 3876
imp 3877 89
all 3878
imp 3879 89
* 8 1971
+ 3881 112
= 3867 3882
spec 3878 8 802
* 18 2006
+ 3885 127
= 1594 3886
* 5 1971
+ 3888 112
= 1 519
refl 512
law 3891
subst 3890 512 3889 802 3892
* 17 2006
+ 3894 127
+ 3895 1
= 3896 3886
= 1 112
* 2006 5
= 1 3899
refl 2630
law 3901
subst 3900 2630 17 802 3902
refl 17
law 3904
subst 3898 17 2630 3903 3905
+ 3895 3899
= 3907 1
* 127 364
* 1 3909
* 1 364
* 5 3909
* 5 364
+ 3913 112
+ 3912 3914
+ 5 3915
+ 3911 3916
+ 3910 3917
+ 1 3918
= 1 3886
= 3886 1
+ 3912 3913
+ 5 3922
+ 3911 3923
+ 3910 3924
+ 1 3925
+ 3926 112
* 364 512
* 5 3928
* 5 512
* 17 3928
* 17 512
+ 3931 3932
+ 17 3933
+ 3930 3934
+ 3929 3935
+ 5 3936
+ 3937 127
= 3938 1
+ 3925 112
+ 1 3940
+ 3936 127
+ 5 3942
= 3943 8
= 3942 1
+ 3924 112
+ 3910 3946
+ 3935 127
+ 3929 3948
+ 3929 1
= 3949 3950
= 3948 1
+ 3923 112
+ 3911 3953
+ 3934 127
+ 3930 3955
+ 3930 1
= 3956 3957
= 3955 1
+ 3922 112
+ 5 3960
+ 3933 127
+ 17 3962
= 3963 25
+ 3933 1
+ 3932 1
+ 3931 3966
= 3965 3967
* 512 519
* 112 3969
+ 3970 5
+ 3971 1
+ 3970 8
= 3972 3973
all 3974
spec 23 3912 802
spec 3975 3913 3976
spec 3968 112 3977
refl 3961
law 3979
subst 3964 3960 3915 3978 3980
+ 3934 1
+ 17 3965
= 3982 3983
+ 112 8
= 159 3985
all 3986
spec 23 5 802
spec 3987 3922 3988
spec 3984 112 3989
subst 3959 3961 3916 3981 3990
refl 3954
law 3992
subst 3958 3953 3916 3991 3993
+ 3935 1
+ 3930 3982
= 3995 3996
* 17 519
+ 3998 5
+ 3999 1
+ 3998 8
= 4000 4001
all 4002
spec 23 3911 802
spec 4003 3923 4004
spec 3997 112 4005
subst 3952 3954 3917 3994 4006
refl 3947
law 4008
subst 3951 3946 3917 4007 4009
+ 3936 1
+ 3929 3995
= 4011 4012
* 17 3969
+ 4014 5
+ 4015 1
+ 4014 8
= 4016 4017
all 4018
spec 23 3910 802
spec 4019 3924 4020
spec 4013 112 4021
subst 3945 3947 3918 4010 4022
refl 3941
law 4024
subst 3944 3940 3918 4023 4025
+ 3937 1
+ 5 4011
= 4027 4028
spec 23 1 802
spec 22 3925 4030
spec 4029 112 4031
subst 3939 3941 3919 4026 4032
= 3886 2805
= 3885 1
+ 3909 364
+ 51 4036
* 13 4037
+ 5 17
+ 3928 512
+ 51 4040
* 4039 4041
= 4042 1
+ 3910 3911
+ 1 4044
+ 4045 3923
+ 3929 3930
+ 5 4047
+ 4048 3934
= 4049 1
+ 4044 3923
+ 1 4051
+ 4047 3934
+ 5 4053
= 4054 8
+ 4047 1
+ 3929 3957
= 4056 4057
spec 4019 3911 4020
spec 4058 3923 4059
refl 4052
law 4061
subst 4055 4051 3925 4060 4062
+ 4048 1
+ 5 4056
= 4064 4065
spec 22 4044 4030
spec 4066 3923 4067
subst 4050 4052 3926 4063 4068
* 1 4037
* 5 4037
+ 4070 4071
* 5 4041
* 17 4041
+ 4073 4074
= 4075 1
+ 4045 4071
+ 4048 4074
= 4078 4064
= 4074 1
* 5 51
* 5 4036
+ 4081 4082
* 17 51
* 17 4040
+ 4084 4085
= 4086 1
+ 5 4082
+ 17 4085
= 4089 25
+ 3928 1
* 17 4091
+ 3931 70
= 4092 4093
* 112 8
+ 148 238
= 4095 4096
all 4097
spec 74 5 802
spec 4098 3909 4099
spec 4094 364 4100
refl 4088
law 4102
subst 4090 4082 3922 4101 4103
+ 1 4085
= 4086 4105
spec 53 5 802
refl 4083
law 4108
subst 4106 4081 5 4107 4109
subst 4087 4088 3923 4104 4110
* 17 216
+ 4084 70
= 4112 4113
spec 4098 51 4099
spec 4114 4036 4115
subst 4080 4083 3923 4111 4116
refl 4077
law 4118
subst 4079 4071 3923 4117 4119
+ 1 4074
= 4075 4121
= 4073 1
* 1 4036
+ 52 4124
* 5 4040
+ 4081 4126
= 4127 1
+ 1 4124
+ 5 4126
= 4130 8
* 5 4091
+ 3929 59
= 4132 4133
spec 74 1 802
spec 73 3909 4135
spec 4134 364 4136
refl 4129
law 4138
subst 4131 4124 4044 4137 4139
+ 1 4126
= 4127 4141
spec 53 1 802
refl 4125
law 4144
subst 4142 52 1 4143 4145
subst 4128 4129 4045 4140 4146
* 5 216
+ 4081 59
= 4148 4149
spec 73 51 4135
spec 4150 4036 4151
subst 4123 4125 4045 4147 4152
refl 4072
law 4154
subst 4122 4070 4045 4153 4155
subst 4076 4077 4046 4120 4156
* 4039 1
+ 59 70
= 4158 4159
spec 80 1 802
spec 79 5 4161
spec 4160 4037 4162
subst 4043 4072 4046 4157 4163
subst 4043 4046 3926 4069 4164
* 13 1971
* 4039 2006
= 4167 4158
= 2006 1
+ 4036 51
+ 4040 51
= 4171 1
+ 51 364
+ 3909 4173
+ 3928 216
+ 51 4091
= 4175 4176
+ 3969 8
+ 3969 1
+ 5 4179
= 4178 4180
all 4181
spec 34 3909 802
spec 4182 51 4183
spec 4177 364 4184
+ 364 51
+ 3909 4186
+ 512 51
+ 3928 4188
= 4189 4091
+ 1 512
= 1280 4191
spec 15 364 802
spec 4192 51 4193
refl 4187
law 4195
subst 4190 4186 4173 4194 4196
+ 4040 1
+ 3928 1280
= 4198 4199
+ 3969 5
+ 4201 1
= 4202 4178
all 4203
spec 23 3909 802
spec 4204 364 4205
spec 4200 51 4206
subst 4172 4187 4174 4197 4207
subst 4172 4174 4037 4185 4208
s 4036
= 1 4171
+ 4036 0
s 4212
+ 4040 0
s 4214
= 4215 193
add0 4036
law 4217
refl 4213
law 4219
subst 4216 4212 4036 4218 4220
addS 4036 0
law 4222
subst 4172 4213 4210 4221 4223
refl 4170
law 4225
subst 4211 4170 4210 4224 4226
= 2006 193
= 2005 1
+ 51 127
* 4230 364
* 4173 512
= 4232 1
+ 364 3909
spec 4192 3909 4193
+ 3539 3909
* 51 512
+ 4237 3928
+ 1 3928
= 4238 4239
spec 56 364 802
refl 4236
law 4242
subst 4240 3539 364 4241 4243
* 4173 1
* 364 1
+ 55 4246
= 4245 4247
+ 51 5
* 4249 1
+ 55 59
= 4250 4251
all 4252
spec 80 51 802
spec 4253 127 4254
spec 4248 364 4255
subst 4233 4236 4234 4244 4256
subst 4233 4234 4036 4235 4257
* 1 512
= 2005 4259
= 563 1
+ 127 51
= 1268 2809
spec 15 127 802
spec 4263 51 4264
= 1 4186
= 4186 1
+ 127 0
s 4268
+ 364 0
s 4270
= 4271 193
add0 127
law 4273
refl 4269
law 4275
subst 4272 4268 127 4274 4276
addS 127 0
law 4278
subst 4267 4269 561 4277 4279
refl 4262
law 4281
subst 4266 4262 561 4280 4282
subst 4261 4262 4230 4265 4283
refl 1970
law 4285
subst 4260 561 4230 4284 4286
subst 4229 4231 4036 4258 4287
refl 1971
law 4289
subst 4228 1970 4036 4288 4290
subst 4169 4210 4170 4227 4291
subst 4169 4170 4037 4209 4292
refl 4166
law 4294
subst 4168 1971 4037 4293 4295
= 3885 2011
spec 3384 1 3385
refl 3881
law 4299
subst 4297 8 13 4298 4300
subst 4035 4166 4038 4296 4301
subst 4035 4038 3926 4165 4302
refl 3882
law 4304
subst 4034 3881 3926 4303 4305
subst 3921 3927 3919 4033 4306
subst 3920 3882 3919 4307 4305
+ 3916 4045
+ 3932 127
+ 3931 4310
+ 17 4311
+ 4312 4048
= 4313 1
+ 3911 3915
+ 3910 4315
+ 1 4316
+ 5 4317
+ 3930 4311
+ 3929 4319
+ 5 4320
+ 17 4321
= 4322 1
+ 5 4316
+ 1 4324
+ 17 4320
+ 5 4326
= 4327 8
= 4326 1
+ 5 4315
+ 3910 4330
+ 17 4319
+ 3929 4332
= 4333 3950
+ 17 3957
+ 3930 25
= 4335 4336
+ 5 113
= 3985 4338
all 4339
spec 34 5 802
spec 4340 3911 4341
spec 4337 3915 4342
refl 4331
law 4344
subst 4334 4330 3917 4343 4345
+ 17 3950
+ 3929 25
= 4347 4348
spec 4340 3910 4341
spec 4349 4315 4350
subst 4329 4331 3918 4346 4351
refl 4325
law 4353
subst 4328 4324 3918 4352 4354
spec 4340 1 4341
spec 32 4316 4356
subst 4323 4325 3919 4355 4357
+ 3915 4045
+ 5 4359
+ 4311 4048
+ 17 4361
= 4362 25
= 4361 1
+ 3911 3914
+ 3910 4365
+ 1 4366
+ 3912 4367
+ 3930 4310
+ 3929 4369
+ 5 4370
+ 3931 4371
= 4372 1
+ 3912 4366
+ 1 4374
+ 3931 4370
+ 5 4376
= 4377 8
= 4376 1
+ 3912 4365
+ 3910 4380
+ 3931 4369
+ 3929 4382
= 4383 3950
+ 3931 3957
+ 3931 1
+ 3930 4386
= 4385 4387
+ 3970 1
+ 5 4389
= 3973 4390
all 4391
spec 34 3912 802
spec 4392 3911 4393
spec 4388 3914 4394
refl 4381
law 4396
subst 4384 4380 4315 4395 4397
+ 3931 3950
+ 3929 4386
= 4399 4400
spec 4392 3910 4393
spec 4401 4365 4402
subst 4379 4381 4316 4398 4403
refl 4375
law 4405
subst 4378 4374 4316 4404 4406
+ 3931 8
+ 5 4386
= 4408 4409
spec 4392 1 4393
spec 4410 4366 4411
subst 4373 4375 4317 4407 4412
+ 3914 4045
+ 3912 4414
+ 4310 4048
+ 3931 4416
= 4417 4386
= 4416 1
+ 3911 112
+ 3910 4420
+ 1 4421
+ 3913 4422
+ 3930 127
+ 3929 4424
+ 5 4425
+ 3932 4426
= 4427 1
+ 3913 4421
+ 1 4429
+ 3932 4425
+ 5 4431
= 4432 8
= 4431 1
+ 3913 4420
+ 3910 4435
+ 3932 4424
+ 3929 4437
= 4438 3950
+ 3932 3957
+ 3930 3966
= 4440 4441
* 112 519
+ 4443 8
+ 4443 1
+ 5 4445
= 4444 4446
all 4447
spec 34 3913 802
spec 4448 3911 4449
spec 4442 112 4450
refl 4436
law 4452
subst 4439 4435 4365 4451 4453
+ 3932 3950
+ 3929 3966
= 4455 4456
spec 4448 3910 4449
spec 4457 4420 4458
subst 4434 4436 4366 4454 4459
refl 4430
law 4461
subst 4433 4429 4366 4460 4462
+ 3932 8
+ 5 3966
= 4464 4465
spec 4448 1 4449
spec 4466 4421 4467
subst 4428 4430 4367 4463 4468
+ 112 4045
+ 3913 4470
+ 127 4048
+ 3932 4472
= 4473 3966
= 4472 1
+ 112 4044
+ 1 4476
+ 127 4047
+ 5 4478
= 4479 8
= 4478 1
+ 112 3911
+ 3910 4482
+ 127 3930
+ 3929 4484
= 4485 3950
= 128 2805
spec 15 112 802
spec 4487 3911 4488
refl 4483
law 4490
subst 4486 4482 4420 4489 4491
+ 127 3950
+ 3929 128
= 4493 4494
+ 364 8
+ 5 1268
= 4496 4497
all 4498
spec 34 112 802
spec 4499 3910 4500
spec 4495 3911 4501
subst 4481 4483 4421 4492 4502
refl 4477
law 4504
subst 4480 4476 4421 4503 4505
+ 127 8
+ 5 128
= 4507 4508
spec 4499 1 4500
spec 4509 4044 4510
subst 4475 4477 4422 4506 4511
refl 4471
law 4513
subst 4474 4470 4422 4512 4514
+ 4310 1
+ 3932 128
= 4516 4517
+ 4443 5
+ 4519 1
= 4520 4444
all 4521
spec 23 3913 802
spec 4522 112 4523
spec 4518 4045 4524
subst 4419 4471 4423 4515 4525
subst 4419 4423 4367 4469 4526
refl 4415
law 4528
subst 4418 4414 4367 4527 4529
+ 4311 1
+ 3931 4516
= 4531 4532
spec 3975 3914 3976
spec 4533 4045 4534
subst 4364 4415 4368 4530 4535
subst 4364 4368 4317 4413 4536
refl 4360
law 4538
subst 4363 4359 4317 4537 4539
+ 4312 1
+ 17 4531
= 4541 4542
spec 3987 3915 3988
spec 4543 4045 4544
subst 4314 4360 4318 4540 4545
subst 4314 4318 3919 4358 4546
+ 3916 2630
+ 4312 3899
= 4549 4541
= 3899 1
* 4037 1
* 4041 5
= 4553 1
* 4036 1
+ 55 4555
* 4040 5
+ 866 4557
= 4558 1
+ 1 4555
+ 5 4557
= 4561 8
= 4557 1
* 3909 1
+ 4564 4246
* 3928 5
* 512 5
+ 4566 4567
= 4568 1
+ 3910 4246
+ 3929 4567
= 4571 3950
* 512 1
= 4573 4259
spec 66 364 802
spec 4574 1 4575
refl 4570
law 4577
subst 4572 4246 3911 4576 4578
+ 1 4567
= 4568 4580
= 4566 1
* 127 3911
* 364 3930
= 4584 1
* 1 127
* 4586 364
* 3913 1
* 5 4246
= 4588 4589
spec 86 1 802
spec 85 127 4591
spec 4590 364 4592
* 127 1
* 4594 364
* 364 5
* 4596 512
= 4597 4259
= 4246 3911
spec 66 127 802
spec 4599 1 4600
refl 4595
law 4602
subst 4598 4594 4586 4601 4603
= 1 4597
* 4596 1
* 364 59
= 4606 4607
* 4567 1
* 512 59
= 4609 4610
all 4611
spec 86 127 802
spec 4612 1 4613
spec 4608 364 4614
subst 4605 4595 4583 4615 4603
subst 4585 4595 4587 4604 4616
subst 4585 4587 3910 4593 4617
* 127 4246
* 364 4567
= 4620 4246
refl 4619
law 4622
subst 4621 4246 3911 4576 4623
* 3928 1
* 364 4573
= 4625 4626
spec 4612 364 4613
spec 4627 1 4628
subst 4582 4619 4583 4624 4629
subst 4582 4583 3910 4618 4630
refl 4565
law 4632
subst 4581 4564 3910 4631 4633
subst 4569 4570 4044 4579 4634
* 4040 1
+ 4625 4573
= 4636 4637
* 4201 1
* 3969 1
+ 4640 59
= 4639 4641
all 4642
spec 80 3909 802
spec 4643 364 4644
spec 4638 1 4645
subst 4563 4565 4044 4635 4646
refl 4560
law 4648
subst 4562 4555 4044 4647 4649
+ 1 4557
= 4558 4651
spec 56 1 802
refl 4556
law 4654
subst 4652 55 1 4653 4655
subst 4559 4560 4045 4650 4656
* 4041 1
+ 55 4636
= 4658 4659
spec 4253 4036 4254
spec 4660 1 4661
subst 4554 4556 4045 4657 4662
= 3899 64
subst 4664 1971 4037 4293 3902
subst 4551 4552 4045 4663 4665
refl 4548
law 4667
subst 4550 2630 4045 4666 4668
+ 1 3899
= 3907 4670
= 3895 1
= 3895 2805
= 3894 1
= 3894 70
refl 3888
law 4676
subst 4675 1971 4037 4293 4677
subst 4674 4071 3923 4117 4678
refl 3889
law 4680
subst 4673 3888 3923 4679 4681
subst 4672 3953 3916 3991 4682
+ 3889 2630
refl 4684
law 4685
subst 4671 3889 3916 4683 4686
subst 3908 4548 4309 4669 4687
subst 3908 4309 3919 4547 4688
subst 3908 3919 3882 4308 4689
subst 3897 2630 17 3906 4690
subst 3887 3889 512 3893 4691
mp 3883 3884 4692
intro 4693
mp 3880 802 4694
intro 4695
gen 4696
mp 3874 802 4697
intro 4698
dne 4699
mp 3871 802 4700
intro 4701
gen 4702
mp 465 3866 4703
intro 4704
dne 4705
mp 479 3860 4706
intro 4707
intro 4708
intro 4709
gen 4710
gen 4711
gen 4712
gen 4713
gen 4714
mp 489 3853 4715
intro 4716
* 127 112
+ 4718 17
* 666 4719
+ 112 4720
= 4721 1
* 5 112
* 1 4723
* 17 112
* 1 4725
* 112 112
* 17 4727
* 1 4728
+ 17 4725
+ 5 4730
+ 4729 4731
+ 4726 4732
+ 4724 4733
+ 64 4734
* 5 4719
+ 4736 112
* 4737 561
+ 4738 17
= 1 4739
= 4739 1
+ 4729 4730
+ 4726 4742
+ 4724 4743
+ 64 4744
+ 4745 5
* 5 17
* 17 127
* 5 4748
* 112 127
* 5 4750
* 127 127
* 112 4752
* 5 4753
+ 112 4750
+ 4754 4755
+ 4751 4756
+ 4749 4757
+ 4747 4758
+ 4759 17
= 4760 1
+ 4744 5
+ 64 4762
+ 4758 17
+ 4747 4764
+ 4747 1
= 4765 4766
= 4764 1
+ 4743 5
+ 4724 4769
+ 4757 17
+ 4749 4771
+ 4749 1
= 4772 4773
= 4771 1
+ 4742 5
+ 4726 4776
+ 4756 17
+ 4751 4778
+ 4751 1
= 4779 4780
= 4778 1
+ 4730 5
+ 4729 4783
+ 4755 17
+ 4754 4785
+ 4754 1
= 4786 4787
= 4785 1
+ 5 4725
+ 17 4790
+ 112 25
+ 17 113
= 4792 4793
all 4509
spec 34 17 802
spec 4795 5 4796
spec 4794 4725 4797
+ 4725 5
+ 17 4799
+ 4750 17
+ 112 4801
= 4802 113
+ 4750 1
+ 1 4750
= 4804 4805
spec 15 4725 802
spec 4806 5 4807
refl 4800
law 4809
subst 4803 4799 4790 4808 4810
+ 4755 1
+ 112 4804
= 4812 4813
+ 1375 1
= 4815 4507
all 4816
spec 23 17 802
spec 4817 4725 4818
spec 4814 5 4819
subst 4789 4800 4791 4811 4820
subst 4789 4791 4731 4798 4821
refl 4784
law 4823
subst 4788 4783 4731 4822 4824
+ 4756 1
+ 4754 4812
= 4826 4827
* 364 364
* 127 4829
* 17 4830
+ 4831 5
+ 4832 1
+ 4831 8
= 4833 4834
all 4835
spec 23 4729 802
spec 4836 4730 4837
spec 4828 5 4838
subst 4782 4784 4732 4825 4839
refl 4777
law 4841
subst 4781 4776 4732 4840 4842
+ 4757 1
+ 4751 4826
= 4844 4845
* 17 3909
+ 4847 5
+ 4848 1
+ 4847 8
= 4849 4850
all 4851
spec 23 4726 802
spec 4852 4742 4853
spec 4846 5 4854
subst 4775 4777 4733 4843 4855
refl 4770
law 4857
subst 4774 4769 4733 4856 4858
+ 4758 1
+ 4749 4844
= 4860 4861
* 112 364
* 17 4863
+ 4864 5
+ 4865 1
+ 4864 8
= 4866 4867
all 4868
spec 23 4724 802
spec 4869 4743 4870
spec 4862 5 4871
subst 4768 4770 4734 4859 4872
refl 4763
law 4874
subst 4767 4762 4734 4873 4875
+ 4759 1
+ 4747 4860
= 4877 4878
+ 4799 1
+ 4725 8
= 4880 4881
all 4882
spec 23 64 802
spec 4883 4744 4884
spec 4879 5 4885
subst 4761 4763 4735 4876 4886
= 4739 42
= 4738 1
+ 4726 17
+ 64 4890
+ 51 112
* 4891 4892
+ 4751 112
+ 4747 4894
* 4895 4230
= 4896 1
+ 64 4724
+ 4898 4743
+ 4747 4749
+ 4900 1
+ 4747 4773
= 4901 4902
spec 4883 4724 4884
spec 4903 4743 4904
* 64 4892
* 4890 4892
+ 4906 4907
* 4747 4230
* 4894 4230
+ 4909 4910
= 4911 1
+ 4898 4907
+ 4900 4910
= 4914 4901
= 4910 1
+ 4726 4729
+ 4917 4730
+ 4751 4754
+ 4919 1
+ 4751 4787
= 4920 4921
spec 4852 4729 4853
spec 4922 4730 4923
* 4726 4892
* 17 4892
+ 4925 4926
* 4751 4230
* 112 4230
+ 4928 4929
= 4930 1
+ 4917 4926
+ 4919 4929
= 4933 4920
= 4929 1
+ 4084 4725
* 112 51
+ 4937 4750
= 4938 4805
spec 53 17 802
refl 4936
law 4941
subst 4939 4084 17 4940 4942
* 112 216
+ 4937 238
= 4944 4945
* 127 8
* 127 5
+ 4948 4594
= 4947 4949
all 4950
spec 74 17 802
spec 4951 51 4952
spec 4946 112 4953
subst 4935 4936 4730 4943 4954
refl 4932
law 4956
subst 4934 4926 4730 4955 4957
+ 1 4929
= 4930 4959
= 4928 1
* 4726 51
* 4726 112
+ 4962 4963
* 4751 51
* 4751 127
+ 4965 4966
= 4967 1
+ 4726 4963
+ 4751 4966
= 4970 4780
= 4966 1
* 4725 112
* 1 4973
* 4750 127
* 5 4975
= 4976 59
* 4750 1
* 112 4594
= 4978 4979
* 4948 1
* 127 59
= 4981 4982
all 4983
spec 86 17 802
spec 4984 112 4985
spec 4980 112 4986
refl 4974
law 4988
subst 4977 4973 4728 4987 4989
* 4751 1
* 5 4978
= 4991 4992
spec 85 4725 4591
spec 4993 112 4994
subst 4972 4974 4729 4990 4995
refl 4969
law 4997
subst 4971 4963 4729 4996 4998
+ 1 4966
= 4967 5000
spec 53 4726 802
refl 4964
law 5003
subst 5001 4962 4726 5002 5004
subst 4968 4969 4917 4999 5005
* 4751 216
+ 4965 4991
= 5007 5008
* 4847 8
* 4847 5
* 4847 1
+ 5011 5012
= 5010 5013
all 5014
spec 74 4726 802
spec 5015 51 5016
spec 5009 112 5017
subst 4961 4964 4917 5006 5018
refl 4927
law 5020
subst 4960 4925 4917 5019 5021
subst 4931 4932 4918 4958 5022
* 4894 1
+ 4991 238
= 5024 5025
* 4848 1
+ 5012 59
= 5027 5028
all 5029
spec 80 4726 802
spec 5030 17 5031
spec 5026 4892 5032
subst 4916 4927 4918 5023 5033
subst 4916 4918 4743 4924 5034
refl 4913
law 5036
subst 4915 4907 4743 5035 5037
+ 1 4910
= 4911 5039
= 4909 1
* 64 51
* 64 112
+ 5042 5043
* 4747 51
* 4747 127
+ 5045 5046
= 5047 1
+ 64 5043
+ 4747 5046
= 5050 4766
* 4747 1
* 5 70
= 5052 5053
spec 85 5 4591
spec 5054 112 5055
refl 5049
law 5057
subst 5051 5043 4724 5056 5058
+ 1 5046
= 5047 5060
spec 53 64 802
refl 5044
law 5063
subst 5061 5042 64 5062 5064
subst 5048 5049 4898 5059 5065
* 4747 216
+ 5045 5052
= 5067 5068
* 4725 8
* 4725 5
* 4725 1
+ 5071 5072
= 5070 5073
all 5074
spec 74 64 802
spec 5075 51 5076
spec 5069 112 5077
subst 5041 5044 4898 5066 5078
refl 4908
law 5080
subst 5040 4906 4898 5079 5081
subst 4912 4913 4899 5038 5082
* 4895 1
+ 5052 5024
= 5084 5085
* 4799 1
+ 5072 59
= 5087 5088
all 5089
spec 80 64 802
spec 5090 4890 5091
spec 5086 4892 5092
subst 4897 4908 4899 5083 5093
subst 4897 4899 4745 4905 5094
* 4891 283
* 4895 561
= 5097 5084
= 561 1
+ 112 51
spec 4487 51 4488
= 1 4262
= 4262 1
+ 112 0
s 5104
= 4269 193
add0 112
law 5107
refl 5105
law 5109
subst 5106 5104 112 5108 5110
addS 112 0
law 5112
subst 5103 5105 283 5111 5113
refl 5100
law 5115
subst 5102 5100 283 5114 5116
subst 5099 5100 4892 5101 5117
refl 5096
law 5119
subst 5098 283 4892 5118 5120
* 1 561
= 4738 5122
= 4737 1
+ 64 4726
+ 5125 17
+ 4747 4751
+ 5127 1
+ 4747 4780
= 5128 5129
spec 4883 4726 4884
spec 5130 17 5131
= 4737 1594
= 4736 1
* 1 4790
* 5 25
+ 4747 59
= 5136 5137
spec 73 5 4135
spec 5138 4725 5139
= 4736 59
= 4719 1
= 4719 42
= 4594 4586
spec 66 112 802
spec 5144 17 5145
refl 445
law 5147
subst 5143 348 4725 5146 5148
subst 5142 4799 4790 4808 5149
refl 448
law 5151
subst 5141 445 4790 5150 5152
subst 5134 5135 5125 5140 5153
refl 449
law 5155
subst 5133 448 5125 5154 5156
subst 5124 5126 4891 5132 5157
refl 450
law 5159
subst 5123 449 4891 5158 5160
subst 4889 5096 4893 5121 5161
subst 4889 4893 4745 5095 5162
refl 451
law 5164
subst 4888 450 4745 5163 5165
subst 4741 4746 4735 4887 5166
subst 4740 451 4735 5167 5165
+ 4729 4790
+ 4726 5169
+ 4724 5170
+ 64 5171
+ 17 5172
+ 17 4750
+ 4754 5174
+ 4751 5175
+ 4749 5176
+ 4747 5177
+ 112 5178
= 5179 1
+ 17 5171
+ 64 5181
+ 112 5177
+ 4747 5183
= 5184 4766
= 5183 1
+ 17 5170
+ 4724 5187
+ 112 5176
+ 4749 5189
= 5190 4773
= 5189 1
+ 17 5169
+ 4726 5193
+ 112 5175
+ 4751 5195
= 5196 4780
= 5195 1
+ 4729 4791
+ 112 5174
+ 4754 5200
= 5201 4787
refl 5199
law 5203
subst 5202 4791 4731 4798 5204
+ 112 4787
+ 4754 113
= 5206 5207
spec 4795 4729 4796
spec 5208 4790 5209
subst 5198 5199 4732 5205 5210
refl 5194
law 5212
subst 5197 5193 4732 5211 5213
+ 112 4780
+ 4751 113
= 5215 5216
spec 4795 4726 4796
spec 5217 5169 5218
subst 5192 5194 4733 5214 5219
refl 5188
law 5221
subst 5191 5187 4733 5220 5222
+ 112 4773
+ 4749 113
= 5224 5225
spec 4795 4724 4796
spec 5226 5170 5227
subst 5186 5188 4734 5223 5228
refl 5182
law 5230
subst 5185 5181 4734 5229 5231
+ 112 4766
+ 4747 113
= 5233 5234
spec 4795 64 4796
spec 5235 5171 5236
subst 5180 5182 4735 5232 5237
= 4721 113
= 4720 1
* 1 112
+ 1 5241
+ 51 5242
* 5243 4790
* 5 127
+ 5 5245
+ 51 5246
* 5247 5174
= 5248 1
+ 4724 4917
+ 64 5250
+ 4790 5251
+ 4749 4919
+ 4747 5253
+ 5174 5254
= 5255 1
+ 4729 4725
+ 4726 5257
+ 4724 5258
+ 64 5259
+ 5 5260
+ 4754 4750
+ 4751 5262
+ 4749 5263
+ 4747 5264
+ 17 5265
= 5266 1
+ 5 5259
+ 64 5268
+ 17 5264
+ 4747 5270
= 5271 4766
= 5270 1
+ 5 5258
+ 4724 5274
+ 17 5263
+ 4749 5276
= 5277 4773
= 5276 1
+ 5 5257
+ 4726 5280
+ 17 5262
+ 4751 5282
= 5283 4780
+ 17 4787
+ 4754 25
= 5285 5286
spec 4340 4729 4341
spec 5287 4725 5288
refl 5281
law 5290
subst 5284 5280 5169 5289 5291
+ 17 4780
+ 4751 25
= 5293 5294
spec 4340 4726 4341
spec 5295 5257 5296
subst 5279 5281 5170 5292 5297
refl 5275
law 5299
subst 5278 5274 5170 5298 5300
+ 17 4773
+ 4749 25
= 5302 5303
spec 4340 4724 4341
spec 5304 5258 5305
subst 5273 5275 5171 5301 5306
refl 5269
law 5308
subst 5272 5268 5171 5307 5309
+ 17 4766
+ 4747 25
= 5311 5312
spec 4340 64 4341
spec 5313 5259 5314
subst 5267 5269 5172 5310 5315
+ 4725 5251
+ 5 5317
+ 4750 5254
+ 17 5319
= 5320 25
= 5319 1
+ 4725 5250
+ 64 5323
+ 4750 5253
+ 4747 5325
= 5326 4766
= 5325 1
+ 4725 4917
+ 4724 5329
+ 4750 4919
+ 4749 5331
= 5332 4773
= 5331 1
+ 4725 4729
+ 4726 5335
+ 4750 4754
+ 4751 5337
= 5338 4780
spec 4806 4729 4807
refl 5336
law 5341
subst 5339 5335 5257 5340 5342
+ 4750 4780
+ 4751 4804
= 5344 5345
+ 3909 8
+ 3909 1
+ 5 5348
= 5347 5349
all 5350
spec 34 4725 802
spec 5351 4726 5352
spec 5346 4729 5353
subst 5334 5336 5258 5343 5354
refl 5330
law 5356
subst 5333 5329 5258 5355 5357
+ 4750 4773
+ 4749 4804
= 5359 5360
spec 5351 4724 5352
spec 5361 4917 5362
subst 5328 5330 5259 5358 5363
refl 5324
law 5365
subst 5327 5323 5259 5364 5366
+ 4750 4766
+ 4747 4804
= 5368 5369
spec 5351 64 5352
spec 5370 5250 5371
subst 5322 5324 5260 5367 5372
refl 5318
law 5374
subst 5321 5317 5260 5373 5375
+ 5174 1
+ 17 4804
= 5377 5378
spec 3987 4725 3988
spec 5379 5251 5380
subst 5256 5318 5261 5376 5381
subst 5256 5261 5172 5316 5382
* 51 4790
* 5242 4790
+ 5384 5385
* 51 5174
* 5246 5174
+ 5387 5388
= 5389 1
+ 4790 5385
+ 5174 5388
= 5392 5377
= 5388 1
+ 4724 4729
+ 5125 5395
+ 4749 4754
+ 5127 5397
= 5398 1
+ 4726 5395
+ 64 5400
+ 4751 5397
+ 4747 5402
= 5403 4766
+ 4751 4773
+ 4749 4780
= 5405 5406
+ 4847 1
+ 5 5408
= 4850 5409
all 5410
spec 34 4726 802
spec 5411 4724 5412
spec 5407 4729 5413
refl 5401
law 5415
subst 5404 5400 5250 5414 5416
spec 5130 5395 5131
subst 5399 5401 5251 5417 5418
* 5241 4790
+ 5135 5420
* 5 5174
* 5245 5174
+ 5422 5423
= 5424 1
+ 5125 5420
+ 5127 5423
= 5427 5128
= 5423 1
* 5241 5
* 5241 4725
+ 5430 5431
* 5245 17
* 5245 4750
+ 5433 5434
= 5435 1
+ 4724 5431
+ 4749 5434
= 5438 4773
= 5434 1
* 112 4725
* 1 5441
* 127 4750
* 5 5443
= 5444 59
= 5443 1
* 348 112
* 4718 127
= 5448 4586
refl 5447
law 5450
subst 5449 348 4725 5146 5451
= 1 5448
* 4718 1
* 127 238
= 5454 5455
all 4608
spec 86 112 802
spec 5457 17 5458
spec 5456 112 5459
subst 5453 5447 5441 5460 5451
subst 5446 5447 4973 5452 5461
subst 5446 4973 4728 4987 5462
refl 5442
law 5464
subst 5445 5441 4728 5463 5465
* 5245 1
* 5 4594
= 5467 5468
spec 85 112 4591
spec 5469 4725 5470
subst 5440 5442 4729 5466 5471
refl 5437
law 5473
subst 5439 5431 4729 5472 5474
+ 1 5434
= 5435 5476
= 5433 1
* 1 148
* 5 146
= 5480 59
spec 5144 5 5145
refl 5479
law 5483
subst 5481 148 4723 5482 5484
spec 5469 5 5470
subst 5478 5479 4724 5485 5486
refl 5432
law 5488
subst 5477 5430 4724 5487 5489
subst 5436 5437 5395 5475 5490
* 5245 25
+ 5433 5467
= 5492 5493
* 17 364
* 5495 8
* 5495 5
* 5495 1
+ 5497 5498
= 5496 5499
all 5500
spec 74 5241 802
spec 5501 5 5502
spec 5494 4725 5503
subst 5429 5432 5395 5491 5504
refl 5426
law 5506
subst 5428 5420 5395 5505 5507
+ 1 5423
= 5424 5509
refl 5421
law 5511
subst 5510 5135 5125 5140 5512
subst 5425 5426 5396 5508 5513
* 5246 1
+ 59 5467
= 5515 5516
spec 79 5241 4161
spec 5517 4790 5518
subst 5394 5421 5396 5514 5519
subst 5394 5396 5251 5419 5520
refl 5391
law 5522
subst 5393 5385 5251 5521 5523
+ 1 5388
= 5389 5525
= 5387 1
* 51 4725
+ 866 5528
* 51 4750
+ 3595 5530
= 5531 1
+ 5 5528
+ 17 5530
= 5534 25
spec 56 4725 802
refl 5533
law 5537
subst 5535 5528 4725 5536 5538
+ 1 5530
= 5531 5540
spec 56 5 802
refl 5529
law 5543
subst 5541 866 5 5542 5544
subst 5532 5533 4790 5539 5545
* 51 25
+ 3595 55
= 5547 5548
* 51 8
+ 866 55
= 5550 5551
all 5552
spec 74 51 802
spec 5553 5 5554
spec 5549 4725 5555
subst 5527 5529 4790 5546 5556
refl 5386
law 5558
subst 5526 5384 4790 5557 5559
subst 5390 5391 5252 5524 5560
* 5247 1
+ 55 5515
= 5562 5563
spec 4253 5242 4254
spec 5564 4790 5565
subst 5249 5386 5252 5561 5566
subst 5249 5252 5172 5383 5567
* 5243 445
* 5247 4719
= 5570 5562
refl 5569
law 5572
subst 5571 445 4790 5150 5573
* 1 4719
= 4720 5575
= 666 1
+ 5242 51
+ 5246 51
= 5579 1
+ 51 5241
+ 1 5581
+ 5 216
+ 51 8
= 5583 5584
spec 34 1 802
spec 33 51 5586
spec 5585 5241 5587
+ 5241 51
+ 1 5589
+ 5245 51
+ 5 5591
= 5592 8
+ 5245 1
+ 1 5245
= 5594 5595
spec 15 5241 802
spec 5596 51 5597
refl 5590
law 5599
subst 5593 5589 5581 5598 5600
+ 5246 1
+ 5 5594
= 5602 5603
spec 22 5241 4030
spec 5604 51 5605
subst 5580 5590 5582 5601 5606
subst 5580 5582 5243 5588 5607
s 5242
= 1 5579
+ 5242 0
s 5611
+ 5246 0
s 5613
= 5614 193
add0 5242
law 5616
refl 5612
law 5618
subst 5615 5611 5242 5617 5619
addS 5242 0
law 5621
subst 5580 5612 5609 5620 5622
refl 5578
law 5624
subst 5610 5578 5609 5623 5625
= 666 193
= 568 1
* 4892 1
* 4230 5
= 5630 1
+ 55 238
+ 866 4948
= 5633 1
+ 1 238
+ 5 4948
= 5636 8
spec 5144 1 5145
refl 5635
law 5639
subst 5637 238 5241 5638 5640
+ 1 4948
= 5633 5642
refl 5632
law 5644
subst 5643 55 1 4653 5645
subst 5634 5635 5242 5641 5646
* 4230 1
+ 55 4594
= 5648 5649
spec 4253 112 4254
spec 5650 1 5651
subst 5631 5632 5242 5647 5652
= 568 64
refl 288
law 5655
subst 5654 283 4892 5118 5656
subst 5628 5629 5242 5653 5657
refl 444
law 5659
subst 5627 288 5242 5658 5660
subst 5577 5609 5578 5626 5661
subst 5577 5578 5243 5608 5662
refl 446
law 5664
subst 5576 444 5243 5663 5665
subst 5240 5569 5244 5574 5666
subst 5240 5244 5172 5568 5667
refl 447
law 5669
subst 5239 446 5172 5668 5670
subst 4722 5173 4735 5238 5671
subst 4722 4735 451 5168 5672
gen 5673
gen 5674
gen 5675
gen 5676
mp 456 4717 5677
intro 5678
imp 423 3413
all 5680
imp 5681 89
all 5682
imp 5683 89
imp 204 5684
all 5685
spec 5685 1 802
spec 92 1 802
mp 92 5687 5688
intro 5689
imp 287 3413
all 5691
imp 5692 89
all 5693
imp 5694 89
imp 379 5695
imp 5685 5696
all 5697
= 7 0
imp 5699 89
all 5700
imp 5701 89
imp 5702 434
all 5703
imp 5704 89
all 5705
imp 5706 89
imp 97 5707
ind 5685
* 724 1
* 303 0
s 5711
= 5710 5712
imp 5713 89
all 5714
imp 5715 89
imp 5702 5716
all 5717
spec 5705 0 802
spec 181 1 802
imp 97 186
imp 1854 5721
= 665 17
imp 5723 89
all 5724
imp 5725 89
imp 108 771
imp 5726 5727
all 5728
spec 125 193 802
spec 5729 0 5730
spec 5722 1 5731
mp 5702 5732 802
spec 97 1 802
mp 97 5733 5734
mp 180 5720 5735
intro 5736
dne 5737
intro 5738
gen 5739
mp 5718 5719 5740
intro 5741
intro 5742
mp 5708 5709 5743
spec 2589 5 2590
mp 102 5745 2592
mp 379 5746 802
mp 204 802 5747
= 7 561
imp 5749 89
all 5750
imp 5751 89
* 2006 17
s 5753
= 3423 5754
imp 5755 89
all 5756
imp 5757 89
imp 5752 5758
all 5759
imp 5760 89
all 5761
imp 5762 89
* 384 5
= 5764 3638
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
= 169 112
imp 5771 89
all 5772
imp 5773 89
= 113 112
imp 5775 89
all 5776
imp 5777 89
* 514 5
= 5779 3649
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 3406 5786
imp 3576 5787
imp 2004 5788
imp 1997 5789
imp 1472 2054
imp 229 5791
all 5792
* 685 5
s 3681
= 5794 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 379 5802
imp 2143 5803
imp 5793 5804
imp 2050 5805
all 5806
= 216 519
imp 5808 89
all 5809
imp 5810 89
= 59 690
imp 5812 89
all 5813
imp 5814 89
imp 363 5815
imp 229 5816
all 5817
* 1234 5
* 2234 1
s 5820
= 5819 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 379 5828
imp 375 5829
imp 5818 5830
imp 5811 5831
all 5832
all 5833
spec 400 112 802
spec 5834 17 5835
spec 5807 17 5836
spec 5790 5 5837
mp 359 5838 802
mp 371 5839 802
spec 92 17 802
mp 5778 5840 5841
mp 5774 5842 802
= 7 563
imp 5844 89
all 5845
imp 5846 89
* 3789 17
s 5848
= 3821 5849
imp 5850 89
all 5851
imp 5852 89
imp 5847 5853
all 5854
imp 5855 89
all 5856
imp 5857 89
= 7 1389
imp 5859 89
all 5860
imp 5861 89
* 2336 1
* 2370 17
s 5864
= 5863 5865
imp 5866 89
all 5867
imp 5868 89
imp 5862 5869
all 5870
imp 5871 89
all 5872
imp 5873 89
* 127 5849
+ 5875 17
* 3789 5876
s 5877
= 3821 5878
imp 5879 89
all 5880
imp 5881 89
imp 5847 5882
all 5883
* 17 3638
+ 5885 1
spec 5872 5886 802
* 1234 1
= 5888 5
imp 5889 89
all 5890
imp 5891 89
s 3899
* 3472 5893
* 112 5893
+ 5895 5
* 2006 5896
s 5897
= 1 5878
* 3789 1
s 5900
* 127 5901
+ 5902 1
* 3789 5903
s 5904
* 3791 5901
= 5905 5906
* 2370 1
s 5908
* 5 5909
+ 5910 1
* 2370 5911
s 5912
* 2370 5
s 5914
* 5915 5909
= 5913 5916
all 5917
spec 411 2006 802
spec 5918 112 5919
spec 5907 5 5920
refl 5898
law 5922
subst 5899 5898 5894 5921 5923
= 1 127
imp 5925 89
* 3791 5849
= 3821 5927
imp 5928 89
all 5929
imp 5930 89
* 2370 364
s 5932
= 5888 5933
imp 5934 89
all 5935
imp 5936 89
* 5933 5
= 5888 5938
imp 5939 89
all 5940
imp 5941 89
imp 5937 5942
= 3741 17
imp 5944 89
all 5945
imp 5946 89
= 3741 69
imp 5948 89
all 5949
imp 5950 89
imp 5947 5951
all 5952
* 193 512
s 5954
spec 249 5955 802
spec 5953 3472 5956
spec 5943 5893 5957
= 7 364
imp 5959 89
all 5960
imp 5961 89
= 5863 5933
imp 5963 89
all 5964
imp 5965 89
imp 3818 5966
spec 5967 1 802
spec 209 127 982
spec 251 127 980
mp 5847 5970 802
mp 1276 5969 5971
mp 5926 5972 802
mp 5962 5968 5973
mp 3825 5958 5974
mp 5931 802 5975
intro 5976
* 2370 112
s 5978
* 5933 5979
= 5863 5980
imp 5981 89
all 5982
imp 5983 89
subst 2825 1 127 802 2950
* 1389 690
s 5986
* 5987 1
= 5988 5
imp 5989 89
all 5990
imp 5991 89
* 5893 3472
= 1 5927
* 3791 1
* 1 3791
= 5995 5996
spec 66 3472 802
spec 5997 5893 5998
refl 5894
law 6000
subst 5994 5894 5993 5999 6001
* 563 519
s 6003
* 6004 1
= 6005 5849
imp 6006 89
all 6007
imp 6008 89
= 5988 5979
imp 6010 89
all 6011
imp 6012 89
* 5979 5
= 5988 6014
imp 6015 89
all 6016
imp 6017 89
imp 6013 6018
* 1604 1239
s 6020
* 6021 1
= 6022 17
imp 6023 89
all 6024
imp 6025 89
= 6022 69
imp 6027 89
all 6028
imp 6029 89
imp 6026 6030
all 6031
* 561 512
s 6033
spec 249 6034 802
spec 6032 5893 6035
spec 6019 3472 6036
* 6034 17
= 6038 5893
spec 6007 17 802
mp 6039 6040 802
intro 6041
mp 6009 6037 6042
subst 5992 5993 5894 6002 6043
subst 5984 127 1 5985 6044
mp 5931 802 6045
intro 6046
mp 5926 5977 6047
intro 6048
dne 6049
subst 5892 5894 5898 5924 6050
intro 6051
gen 6052
mp 5884 5887 6053
intro 6054
mp 5874 802 6055
intro 6056
gen 6057
mp 5767 802 6058
intro 6059
dne 6060
mp 5858 802 6061
intro 6062
gen 6063
mp 5770 5843 6064
intro 6065
dne 6066
mp 5763 802 6067
intro 6068
gen 6069
mp 5683 5748 6070
intro 6071
dne 6072
intro 6073
intro 6074
gen 6075
mp 5698 5744 6076
mp 5686 5690 6077
intro 6078
intro 6079
gen 6080
gen 6081
mp 443 5679 6082
intro 6083
s 148
* 17 6085
+ 6086 5
* 112 6087
s 6088
= 6089 1
* 17 17
* 5 6091
* 1 6092
* 1 17
+ 6094 4747
+ 6093 6095
+ 51 6096
s 348
* 6098 6085
= 1 6099
= 6099 1
+ 51 4747
+ 51 6094
* 6102 6103
+ 51 4725
+ 51 4723
* 6105 6106
= 6107 1
+ 6093 4747
+ 6103 6109
* 5 4728
+ 6111 4725
+ 6106 6112
= 6113 1
+ 6094 6109
+ 51 6115
+ 4723 6112
+ 51 6117
= 6118 216
+ 6111 1
+ 4723 6120
+ 4723 1
+ 6111 6122
= 6121 6123
+ 4748 8
+ 4748 1
+ 5 6126
= 6125 6127
all 6128
spec 34 6094 802
spec 6129 6093 6130
spec 6124 4747 6131
refl 6116
law 6133
subst 6119 6115 6096 6132 6134
+ 6106 1
+ 51 6122
= 6136 6137
+ 4249 1
= 6139 5584
all 6140
spec 23 51 802
spec 6141 6094 6142
spec 6138 6109 6143
subst 6114 6116 6097 6135 6144
* 51 6103
* 4747 6103
+ 6146 6147
* 51 6106
* 4725 6106
+ 6149 6150
= 6151 1
+ 6103 6147
+ 6106 6150
= 6154 6136
= 6150 1
+ 4747 6093
+ 4725 1
+ 1 4725
= 6158 6159
spec 15 4747 802
spec 6160 6093 6161
* 4747 6094
+ 5045 6163
* 4725 51
* 4725 4723
+ 6165 6166
= 6167 1
+ 4747 6163
+ 4725 6166
= 6170 6158
= 6166 1
* 1 6091
* 5 6173
* 5 4727
* 17 6175
= 6176 1
* 64 6091
spec 5054 6091 5055
* 59 6091
* 69 4727
* 1 4727
= 6181 6182
= 70 6094
spec 66 5 802
spec 6184 1 6185
refl 6180
law 6187
subst 6183 59 64 6186 6188
= 1 6181
* 148 1
* 112 59
= 6191 6192
all 6193
spec 86 5 802
spec 6194 1 6195
spec 84 6091 6196
subst 6190 6180 6174 6197 6188
subst 6177 6180 6178 6189 6198
subst 6177 6178 6093 6179 6199
* 17 6094
* 5 6201
* 112 4723
* 17 6203
= 6204 70
= 6203 1
* 6094 17
* 4723 1
* 5 238
= 6208 6209
spec 85 17 4591
spec 6210 17 6211
* 70 17
* 148 112
= 6214 5241
= 238 5241
spec 66 17 802
spec 6216 1 6217
refl 6213
law 6219
subst 6215 70 6094 6218 6220
= 1 6214
spec 4984 1 4985
spec 6193 17 6223
subst 6222 6213 6201 6224 6220
subst 6206 6213 6207 6221 6225
subst 6206 6207 6173 6212 6226
refl 6202
law 6228
subst 6205 6201 6173 6227 6229
* 17 238
= 5072 6231
spec 6194 17 6195
spec 6232 6094 6233
subst 6172 6202 6174 6230 6234
subst 6172 6174 6093 6200 6235
refl 6169
law 6237
subst 6171 6163 6093 6236 6238
+ 1 6166
= 6167 6240
spec 53 4747 802
refl 6164
law 6243
subst 6241 5045 4747 6242 6244
subst 6168 6169 6157 6239 6245
* 4725 216
+ 6165 5072
= 6247 6248
* 4750 8
* 4750 5
+ 6251 4978
= 6250 6252
all 6253
spec 74 4747 802
spec 6254 51 6255
spec 6249 6094 6256
subst 6156 6164 6157 6246 6257
subst 6156 6157 6109 6162 6258
refl 6153
law 6260
subst 6155 6147 6109 6259 6261
+ 1 6150
= 6151 6263
= 6149 1
* 51 51
* 51 6094
+ 6266 6267
* 51 4723
+ 6266 6269
= 6270 1
+ 51 6267
+ 51 6269
= 6273 216
spec 56 6094 802
refl 6272
law 6276
subst 6274 6267 6094 6275 6277
+ 1 6269
= 6270 6279
spec 56 51 802
refl 6268
law 6282
subst 6280 6266 51 6281 6283
subst 6271 6272 6103 6278 6284
* 51 216
+ 6266 55
= 6286 6287
spec 5553 51 5554
spec 6288 6094 6289
subst 6265 6268 6103 6285 6290
refl 6148
law 6292
subst 6264 6146 6103 6291 6293
subst 6152 6153 6110 6262 6294
* 6105 1
+ 55 5072
= 6296 6297
spec 4253 4747 4254
spec 6298 6103 6299
subst 6108 6148 6110 6295 6300
subst 6108 6110 6097 6145 6301
* 6102 402
* 6105 6085
= 6304 6296
= 6085 1
+ 6094 51
+ 1 4723
= 6122 6308
spec 15 6094 802
spec 6309 51 6310
s 6094
+ 4723 51
= 1 6313
= 6313 1
+ 6094 0
s 6316
+ 4723 0
s 6318
= 6319 193
add0 6094
law 6321
refl 6317
law 6323
subst 6320 6316 6094 6322 6324
addS 6094 0
law 6326
subst 6315 6317 6312 6325 6327
refl 6307
law 6329
subst 6314 6307 6312 6328 6330
= 6085 193
refl 402
law 6333
subst 6332 70 6094 6218 6334
subst 6306 6312 6307 6331 6335
subst 6306 6307 6103 6311 6336
refl 6303
law 6338
subst 6305 402 6103 6337 6339
* 1 6085
= 6099 6341
= 6098 1
+ 4747 51
spec 6160 51 6161
s 4747
+ 4725 51
= 1 6347
= 6347 1
+ 4747 0
s 6350
+ 4725 0
s 6352
= 6353 193
add0 4747
law 6355
refl 6351
law 6357
subst 6354 6350 4747 6356 6358
addS 4747 0
law 6360
subst 6349 6351 6346 6359 6361
refl 6344
law 6363
subst 6348 6344 6346 6362 6364
= 6098 193
spec 6216 5 6217
refl 407
law 6368
subst 6366 69 4747 6367 6369
subst 6343 6346 6344 6365 6370
subst 6343 6344 6102 6345 6371
refl 408
law 6373
subst 6342 407 6102 6372 6374
subst 6101 6303 6104 6340 6375
subst 6101 6104 6097 6302 6376
subst 6100 408 6097 6377 6374
+ 6096 51
+ 4723 4725
+ 6111 6380
+ 6381 51
= 6382 1
+ 51 6095
+ 6093 6384
+ 6111 216
+ 51 6120
= 6386 6387
* 17 4753
+ 6389 8
+ 6389 1
+ 5 6391
= 6390 6392
all 6393
spec 34 6093 802
spec 6394 51 6395
spec 6388 6095 6396
+ 6095 51
+ 6093 6398
+ 6380 51
+ 6111 6400
= 6401 6120
= 6400 1
+ 6094 6102
+ 4723 216
= 6405 6137
spec 6129 51 6130
spec 6406 4747 6407
+ 6094 6344
+ 4723 6347
= 6410 6122
refl 6409
law 6412
subst 6411 6344 6102 6345 6413
+ 6380 1
+ 4723 6158
= 6415 6416
+ 4748 5
+ 6418 1
= 6419 6125
all 6420
spec 23 6094 802
spec 6421 4747 6422
spec 6417 51 6423
subst 6403 6409 6404 6414 6424
subst 6403 6404 6384 6408 6425
refl 6399
law 6427
subst 6402 6398 6384 6426 6428
+ 6381 1
+ 6111 6415
= 6430 6431
+ 6389 5
+ 6433 1
= 6434 6390
all 6435
spec 23 6093 802
spec 6436 6095 6437
spec 6432 51 6438
subst 6383 6399 6385 6429 6439
subst 6383 6385 6097 6397 6440
s 6096
= 1 6382
+ 6096 0
s 6444
+ 6381 0
s 6446
= 6447 193
add0 6096
law 6449
refl 6445
law 6451
subst 6448 6444 6096 6450 6452
addS 6096 0
law 6454
subst 6383 6445 6442 6453 6455
refl 6379
law 6457
subst 6443 6379 6442 6456 6458
= 6089 193
= 6088 1
* 1 4747
+ 6462 5
+ 1 6463
* 17 6464
* 5 4725
+ 6466 17
+ 5 6467
* 112 6468
= 6469 1
* 17 6463
+ 70 6471
* 112 6467
+ 148 6473
= 6474 1
+ 6094 6471
+ 4723 6473
= 6477 6122
= 6473 1
* 17 6462
+ 6480 69
* 112 6466
+ 6482 348
= 6483 1
+ 6093 69
+ 6111 348
= 6486 6120
refl 6485
law 6488
subst 6487 69 4747 6367 6489
+ 1 348
= 6483 6491
= 6482 1
* 17 4747
* 1 6494
* 5 5441
= 6496 59
= 5441 1
* 4747 17
spec 6232 17 6233
* 69 17
= 5447 5241
refl 6501
law 6503
subst 6502 69 4747 6367 6504
= 1 5447
* 348 1
* 112 70
= 6507 6508
spec 4984 5 4985
spec 6509 17 6510
subst 6506 6501 6494 6511 6504
subst 6498 6501 6499 6505 6512
subst 6498 6499 6092 6500 6513
refl 6495
law 6515
subst 6497 6494 6092 6514 6516
* 6094 4747
spec 6210 4747 6211
* 70 4747
* 148 4725
= 6521 4726
refl 6520
law 6523
subst 6522 70 6094 6218 6524
= 1 6521
spec 6193 4747 6223
subst 6526 6520 6480 6527 6524
subst 6493 6520 6518 6525 6528
subst 6493 6518 6495 6519 6529
subst 6493 6495 6093 6517 6530
refl 6481
law 6532
subst 6492 6480 6093 6531 6533
subst 6484 6485 6109 6490 6534
+ 6466 1
* 112 6536
+ 6482 238
= 6537 6538
spec 4951 6462 4952
spec 6539 5 6540
subst 6479 6481 6109 6535 6541
refl 6476
law 6543
subst 6478 6471 6109 6542 6544
+ 1 6473
= 6474 6546
refl 6472
law 6548
subst 6547 70 6094 6218 6549
subst 6475 6476 6115 6545 6550
spec 4951 1 4952
spec 4097 6463 6552
subst 6470 6472 6115 6551 6553
subst 6470 6115 6096 6132 6554
= 6088 238
= 6087 1
+ 6463 1
+ 6467 5
= 6559 1
+ 6462 13
+ 6466 8
+ 5 6536
= 6562 6563
* 17 4750
+ 6565 8
+ 6565 1
+ 5 6567
= 6566 6568
all 6569
spec 34 6462 802
spec 6570 1 6571
spec 6564 5 6572
+ 6462 8
+ 6466 18
= 6575 6536
refl 6574
law 6577
subst 6576 8 13 4298 6578
+ 6467 1
+ 6466 25
= 6580 6581
+ 6565 5
+ 6583 1
= 6584 6566
all 6585
spec 23 6462 802
spec 6586 5 6587
spec 6582 1 6588
subst 6560 6574 6561 6579 6589
subst 6560 6561 6464 6573 6590
= 6087 13
= 6086 1
* 5 6103
* 17 6106
= 6595 1
+ 5 6462
spec 3384 6462 3385
* 5 6094
+ 4081 6599
* 17 4723
+ 4084 6601
= 6602 1
+ 5 6599
+ 17 6601
= 6605 25
= 6601 1
* 64 17
spec 5054 17 5055
* 59 17
* 69 112
= 6611 5241
refl 6610
law 6613
subst 6612 59 64 6186 6614
= 1 6611
spec 84 17 6196
subst 6616 6610 6599 6617 6614
subst 6607 6610 6608 6615 6618
subst 6607 6608 6462 6609 6619
refl 6604
law 6621
subst 6606 6599 6462 6620 6622
+ 1 6601
= 6602 6624
refl 6600
law 6626
subst 6625 4081 5 4107 6627
subst 6603 6604 6597 6623 6628
spec 4114 6094 4115
subst 6596 6600 6597 6629 6630
subst 6596 6597 6463 6598 6631
= 6086 70
refl 403
law 6634
subst 6633 402 6103 6337 6635
subst 6593 6594 6463 6632 6636
refl 404
law 6638
subst 6592 403 6463 6637 6639
subst 6557 6558 6464 6591 6640
refl 405
law 6642
subst 6556 404 6464 6641 6643
subst 6461 6465 6096 6555 6644
refl 406
law 6646
subst 6460 405 6096 6645 6647
subst 6090 6442 6379 6459 6648
subst 6090 6379 6097 6441 6649
subst 6090 6097 408 6378 6650
gen 6651
gen 6652
gen 6653
mp 412 6084 6654
intro 6655
* 1667 5
* 6034 1
s 6658
= 6657 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
= 58 364
imp 6667 89
all 6668
spec 2003 193 802
spec 220 1 802
mp 220 6670 6671
= 113 127
imp 6673 89
all 6674
imp 6675 89
imp 635 186
imp 1816 6677
spec 5729 17 5730
spec 6678 112 6679
+ 193 5
= 6681 17
spec 421 5 802
+ 6 17
= 6684 1
+ 51 13
+ 168 5
= 1 6687
= 6687 1
+ 51 17
+ 6690 5
= 6691 1
+ 51 18
= 6693 216
refl 5584
law 6695
subst 6694 8 13 4298 6696
+ 6690 1
+ 51 25
= 6698 6699
spec 6141 5 6142
spec 6700 1 6701
subst 6692 5584 6686 6697 6702
= 6687 13
= 168 1
+ 5 51
spec 3384 51 3385
+ 17 51
= 1 6708
= 6708 1
+ 5 0
s 6711
+ 17 0
s 6713
= 6714 193
add0 5
law 6716
refl 6712
law 6718
subst 6715 6711 5 6717 6719
addS 5 0
law 6721
subst 6710 6712 6 6720 6722
refl 6706
law 6724
subst 6709 6706 6 6723 6725
subst 6705 6706 4249 6707 6726
refl 7
law 6728
subst 6704 6 4249 6727 6729
subst 6689 6139 6686 6703 6730
subst 6688 7 6686 6731 6729
+ 216 5
spec 6141 1 6142
spec 6140 5 6734
= 6684 42
= 6 1
+ 1 51
spec 15 1 802
spec 14 51 6739
= 1 6706
= 6706 1
+ 1 0
s 6743
= 6712 193
add0 1
law 6746
refl 6744
law 6748
subst 6745 6743 1 6747 6749
addS 1 0
law 6751
subst 6742 6744 193 6750 6752
refl 6738
law 6754
subst 6741 6738 193 6753 6755
subst 6737 6738 216 6740 6756
refl 6681
law 6758
subst 6736 193 216 6757 6759
subst 6685 6733 6686 6735 6760
subst 6685 6686 7 6732 6761
subst 6685 7 17 802 6762
mp 6682 6683 6763
intro 6764
mp 423 6680 6765
mp 6676 6766 802
mp 3406 6672 6767
* 2168 5
s 6005
= 6769 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
* 1667 1
* 1666 1666
* 1666 6779
s 6780
= 6778 6781
imp 6782 89
all 6783
= 216 1666
imp 6785 89
all 6786
imp 6787 89
spec 346 380 802
= 216 568
imp 6790 89
all 6791
imp 6792 89
imp 229 6793
imp 3584 6794
spec 236 168 802
spec 6795 364 6796
mp 3580 6797 3616
mp 2050 6798 802
mp 6788 6789 6799
* 563 690
s 6801
* 6802 5
s 5988
= 6803 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
* 561 17
* 561 2167
* 6812 6813
+ 6814 5
* 2168 6815
= 6816 6770
imp 6817 89
all 6818
imp 6819 89
* 283 5
* 283 1666
* 6821 6822
+ 6823 1
spec 6809 6824 802
* 1667 6824
* 6034 6823
s 6827
= 6826 6828
spec 6818 6823 802
= 6816 1
* 1667 6823
+ 6832 6778
* 2168 6814
+ 6834 6769
= 6835 1
+ 6832 6781
* 2167 2167
* 2167 6838
s 6839
+ 6834 6840
= 6841 1
* 513 6823
s 6843
+ 6832 6844
* 2058 6814
s 6846
+ 6834 6847
= 6848 1
+ 1667 513
* 6850 6823
s 6851
+ 2168 2058
* 6853 6814
s 6854
* 1 6814
s 6856
= 6855 6857
= 1 6004
= 6004 1
+ 283 168
* 6861 512
s 6862
+ 561 283
* 6864 519
s 6865
= 6866 1
+ 1666 513
s 6868
= 1 6853
+ 2168 1
+ 2167 1
s 6872
= 6871 6873
spec 11 1666 802
spec 6874 513 6875
refl 6850
law 6877
subst 6870 6850 6869 6876 6878
= 6866 193
* 6864 1
+ 571 288
= 6881 6882
+ 563 5
* 6884 1
+ 2821 59
= 6885 6886
all 6887
spec 80 283 802
spec 6888 168 6889
spec 6883 512 6890
refl 6863
law 6892
subst 6880 6862 6868 6891 6893
subst 6867 6869 6850 6879 6894
* 1 519
s 6896
= 6004 6897
+ 283 17
s 6899
= 1 6864
addS 283 17
law 6902
refl 6861
law 6904
subst 6901 6861 6900 6903 6905
= 563 193
+ 561 112
= 1 6908
refl 6899
law 6910
subst 6909 6899 127 802 6911
refl 561
law 6913
subst 6907 127 6899 6912 6914
subst 4261 6900 6861 6906 6915
refl 6034
law 6917
subst 6898 561 6861 6916 6918
subst 6860 6863 6850 6895 6919
subst 6859 6034 6850 6920 6918
refl 6852
law 6922
subst 6858 6850 6034 6921 6923
+ 6832 6843
s 6925
+ 6834 6846
s 6927
= 6928 193
= 1 6854
* 6853 1
* 2168 1
* 2058 1
+ 6932 6933
= 6931 6934
+ 6802 5
* 6936 1
* 6802 1
+ 6938 59
= 6937 6939
all 6940
spec 80 1667 802
spec 6941 513 6942
spec 6935 6823 6943
refl 6851
law 6945
subst 6930 6851 6925 6944 6946
refl 6926
law 6948
subst 6929 6925 6851 6947 6949
addS 6832 6843
law 6951
subst 6849 6926 6852 6950 6952
subst 6849 6852 6828 6924 6953
+ 6834 193
= 6841 6955
= 1 6846
= 6846 1
* 168 6821
* 512 6822
* 6959 6960
* 519 6813
* 1 6962
= 6963 6839
* 283 6812
= 1 6965
= 6965 1
* 168 5
* 283 6968
* 283 17
* 561 6970
= 6971 571
refl 6969
law 6973
subst 6972 6968 512 802 6974
+ 6466 4723
+ 4747 6976
+ 5 6977
= 1 6971
= 6971 1
+ 5 4747
* 4892 6981
* 4230 4730
= 6983 1
+ 6981 6976
+ 4730 1
+ 17 6158
= 6986 6987
spec 3987 4747 3988
spec 6988 6976 6989
* 51 6981
* 112 6981
+ 6991 6992
* 51 4730
* 127 4730
+ 6994 6995
= 6996 1
+ 6981 6992
+ 4730 6995
= 6999 6986
= 6995 1
+ 4723 6466
+ 1 4748
= 6126 7003
spec 15 4723 802
spec 7004 6466 7005
* 112 4747
+ 148 7007
* 127 4725
+ 146 7009
= 7010 1
+ 4723 7007
+ 4748 7009
= 7013 6126
= 7009 1
* 5 348
* 17 4718
= 7017 70
refl 7016
law 7019
subst 7018 348 4725 5146 7020
* 4723 17
* 4748 1
* 17 4594
= 7023 7024
spec 6194 112 6195
spec 7025 17 7026
* 148 17
* 146 112
= 7029 5241
refl 7028
law 7031
subst 7030 148 4723 5482 7032
= 1 7029
* 146 1
* 127 70
= 7035 7036
spec 5457 5 5458
spec 7037 17 7038
subst 7034 7028 7007 7039 7032
subst 7015 7028 7022 7033 7040
subst 7015 7022 7016 7027 7041
subst 7015 7016 6466 7021 7042
refl 7012
law 7044
subst 7014 7007 6466 7043 7045
+ 1 7009
= 7010 7047
refl 7008
law 7049
subst 7048 148 4723 5482 7050
subst 7011 7012 7002 7046 7051
* 127 25
+ 146 4594
= 7053 7054
* 364 8
+ 4596 4246
= 7056 7057
all 7058
spec 74 112 802
spec 7059 5 7060
spec 7055 4747 7061
subst 7001 7008 7002 7052 7062
subst 7001 7002 6976 7006 7063
refl 6998
law 7065
subst 7000 6992 6976 7064 7066
+ 1 6995
= 6996 7068
= 6994 1
* 51 4747
+ 866 7071
+ 3595 5528
= 7073 1
+ 5 7071
+ 17 5528
= 7076 25
spec 56 4747 802
refl 7075
law 7079
subst 7077 7071 4747 7078 7080
+ 1 5528
= 7073 7082
refl 7072
law 7084
subst 7083 866 5 5542 7085
subst 7074 7075 6981 7081 7086
spec 5549 4747 5555
subst 7070 7072 6981 7087 7088
refl 6993
law 7090
subst 7069 6991 6981 7089 7091
subst 6997 6998 6985 7067 7092
spec 5650 6981 5651
subst 6984 6993 6985 7093 7094
subst 6984 6985 6978 6990 7095
* 4892 6968
* 4230 6970
= 7098 5648
= 6970 1
* 6690 5
* 4892 17
= 7102 1
+ 866 69
+ 3595 348
= 7105 1
+ 5 69
+ 17 348
= 7108 25
refl 7107
law 7110
subst 7109 69 4747 6367 7111
= 7105 6491
refl 7104
law 7114
subst 7113 866 5 5542 7115
subst 7106 7107 6981 7112 7116
= 5629 5632
spec 4253 17 4254
spec 7118 5 7119
subst 7103 7104 6981 7117 7120
= 6970 6094
= 283 1
spec 1595 51 1596
= 1 5100
= 5100 1
= 5105 193
add0 17
law 7128
refl 6714
law 7130
subst 7127 6713 17 7129 7131
addS 17 0
law 7133
subst 7126 6714 168 7132 7134
refl 6708
law 7136
subst 7125 6708 168 7135 7137
subst 7123 6708 6690 7124 7138
refl 6968
law 7140
subst 7122 168 6690 7139 7141
subst 7100 7101 6981 7121 7142
refl 7097
law 7144
subst 7099 6968 6981 7143 7145
* 1 6970
= 6971 7147
subst 7148 283 4892 5118 6974
subst 6980 7097 6982 7146 7149
subst 6980 6982 6978 7096 7150
subst 6979 6969 6978 7151 6974
+ 5 4723
* 6690 7153
+ 17 4748
* 4892 7155
= 7156 1
+ 4747 6466
+ 7153 7158
+ 4725 6565
+ 7155 7160
= 7161 1
+ 4723 7158
+ 5 7163
+ 4748 7160
+ 17 7165
= 7166 25
= 7165 1
+ 4747 7002
+ 4748 6565
+ 4725 7170
= 7171 6158
refl 7169
law 7173
subst 7172 7002 6976 7006 7174
+ 4748 6158
+ 4725 6126
= 7176 7177
+ 4863 8
+ 4863 1
+ 5 7180
= 7179 7181
all 7182
spec 34 4723 802
spec 7183 4747 7184
spec 7178 6466 7185
subst 7168 7169 6977 7175 7186
refl 7164
law 7188
subst 7167 7163 6977 7187 7189
+ 7155 1
+ 17 6126
= 7191 7192
spec 3987 4723 3988
spec 7193 7158 7194
subst 7162 7164 6978 7190 7195
* 51 7153
* 17 7153
+ 7197 7198
* 51 7155
* 112 7155
+ 7200 7201
= 7202 1
+ 7153 7198
+ 7155 7201
= 7205 7191
= 7201 1
+ 69 6601
* 112 4748
+ 348 7209
= 7210 1
+ 4747 6601
+ 4725 7209
= 7213 6158
= 7209 1
* 4747 112
spec 6232 112 6233
* 348 127
= 7218 4586
refl 6611
law 7220
subst 7219 69 4747 6367 7221
= 1 7218
spec 6509 112 6510
subst 7223 6611 6601 7224 7221
subst 7215 6611 7216 7222 7225
subst 7215 7216 6466 7217 7226
refl 7212
law 7228
subst 7214 6601 6466 7227 7229
+ 1 7209
= 7210 7231
refl 7208
law 7233
subst 7232 69 4747 6367 7234
subst 7211 7212 7158 7230 7235
* 112 25
+ 348 238
= 7237 7238
spec 4951 5 4952
spec 7239 4723 7240
subst 7207 7208 7158 7236 7241
refl 7204
law 7243
subst 7206 7198 7158 7242 7244
+ 1 7201
= 7202 7246
= 7200 1
+ 866 6269
* 51 4748
+ 3595 7250
= 7251 1
+ 5 6269
+ 17 7250
= 7254 25
spec 56 4723 802
refl 7253
law 7257
subst 7255 6269 4723 7256 7258
+ 1 7250
= 7251 7260
refl 7249
law 7262
subst 7261 866 5 5542 7263
subst 7252 7253 7153 7259 7264
spec 5549 4723 5555
subst 7248 7249 7153 7265 7266
refl 7199
law 7268
subst 7247 7197 7153 7267 7269
subst 7203 7204 7159 7245 7270
spec 7118 7153 7119
subst 7157 7199 7159 7271 7272
subst 7157 7159 6978 7196 7273
* 6690 6821
* 4892 6812
= 7276 5629
= 6812 1
* 4892 5
* 4230 17
= 7280 1
+ 866 148
+ 3595 146
= 7283 1
+ 5 148
+ 17 146
= 7286 25
refl 7285
law 7288
subst 7287 148 4723 5482 7289
+ 1 146
= 7283 7291
refl 7282
law 7293
subst 7292 866 5 5542 7294
subst 7284 7285 7153 7290 7295
spec 5650 5 5651
subst 7281 7282 7153 7296 7297
= 6812 6094
refl 6821
law 7300
subst 7299 283 4892 5118 7301
subst 7278 7279 7153 7298 7302
refl 7275
law 7304
subst 7277 6821 7153 7303 7305
* 1 6812
= 6965 7307
refl 6959
law 7309
subst 7308 168 6690 7139 7310
subst 6967 7275 7154 7306 7311
subst 6967 7154 6978 7274 7312
subst 6967 6978 6969 7152 7313
subst 6967 6969 1666 6975 7314
subst 6966 6959 1666 7315 7310
* 2167 1
= 7317 6839
= 1 6962
= 6962 1
* 512 283
* 7321 1666
* 519 561
* 7323 2167
* 1 2167
= 7324 7325
* 519 1
= 7327 6896
spec 66 512 802
spec 7328 283 7329
refl 7322
law 7331
subst 7326 7321 1666 7330 7332
= 1 7324
* 7323 1
* 519 571
= 7335 7336
* 690 5
* 7338 1
* 690 59
= 7339 7340
all 7341
spec 86 512 802
spec 7342 283 7343
spec 7337 1666 7344
subst 7334 7322 6960 7345 7332
subst 7320 7322 6779 7333 7346
refl 6960
law 7348
subst 7319 6960 6779 7347 7349
refl 6780
law 7351
subst 7318 6779 6960 7350 7352
subst 6964 1666 6959 7316 7353
* 6812 1
* 2058 7355
* 6965 7327
= 7356 7357
* 3698 59
* 690 1
* 568 7360
= 7359 7361
all 7362
* 2817 59
* 1214 70
= 7364 7365
all 7366
all 7367
spec 354 168 802
spec 7368 512 7369
spec 7363 6821 7370
spec 7358 6822 7371
subst 6958 6961 6780 7354 7372
refl 6843
law 7374
subst 6957 6843 6780 7373 7375
refl 6837
law 7377
subst 6956 6780 6843 7376 7378
subst 6842 6845 6828 6954 7379
+ 6834 1
= 6835 7381
refl 6833
law 7383
subst 7382 6778 6781 802 7384
subst 6836 6837 6828 7380 7385
+ 6814 1
* 2168 7387
+ 6834 6932
= 7388 7389
* 6802 8
+ 6803 6938
= 7391 7392
all 7393
spec 74 1667 802
spec 7394 6823 7395
spec 7390 1 7396
subst 6831 6833 6828 7386 7397
mp 6829 6830 7398
intro 7399
mp 6820 6825 7400
intro 7401
mp 6811 802 7402
intro 7403
gen 7404
mp 6784 6800 7405
intro 7406
dne 7407
mp 6777 802 7408
intro 7409
gen 7410
mp 6669 6768 7411
intro 7412
dne 7413
mp 6666 802 7414
intro 7415
gen 7416
mp 378 802 7417
intro 7418
dne 7419
intro 7420
intro 7421
intro 7422
intro 7423
gen 7424
gen 7425
gen 7426
gen 7427
mp 401 6656 7428
intro 7429
* 4718 69
= 7431 1
* 112 83
* 112 69
* 127 7434
= 7435 1
* 112 5053
* 146 148
= 1 7438
spec 7037 70 7038
refl 350
law 7441
subst 7439 350 7437 7440 7442
= 7435 4594
= 7434 1
* 17 148
= 1 7446
= 7446 1
= 7446 70
refl 5053
law 7450
subst 7449 70 6094 6218 7451
subst 7448 6599 6462 6620 7452
subst 7447 5053 6462 7453 7451
* 17 64
= 7007 1
* 1 69
= 7016 59
refl 7457
law 7459
subst 7458 69 4747 6367 7460
* 6094 5
spec 6210 5 6211
* 70 5
= 7028 6094
refl 7464
law 7466
subst 7465 70 6094 6218 7467
= 1 7028
spec 6193 5 6223
subst 7469 7464 7455 7470 7467
subst 7456 7464 7462 7468 7471
subst 7456 7462 7457 7463 7472
subst 7456 7457 6462 7461 7473
= 7434 238
refl 83
law 7476
subst 7475 59 64 6186 7477
subst 7445 7455 6462 7474 7478
subst 7445 6462 5053 7454 7479
refl 7433
law 7481
subst 7444 83 5053 7480 7482
subst 7436 7437 350 7443 7483
spec 5456 59 5459
subst 7432 7433 350 7484 7485
gen 7486
gen 7487
gen 7488
gen 7489
mp 355 7430 7490
intro 7491
spec 337 1 802
mp 229 7493 802
* 168 1
* 17 6091
s 7496
= 7495 7497
imp 7498 89
all 7499
imp 7500 89
s 59
* 6 7502
= 7503 341
spec 7499 7502 802
s 64
* 193 7506
* 1 1
* 1 7508
s 7509
= 7507 7510
subst 2350 5 193 802 2352
* 6 5
s 7513
* 927 7514
= 7515 1
+ 7508 7509
+ 7508 7517
+ 7508 7518
+ 1 7519
+ 1 7520
+ 1 7521
+ 51 7522
+ 51 7523
* 193 193
* 193 7525
s 7526
* 6 6
* 6 7528
s 7529
= 1 7530
= 7530 1
+ 7523 51
+ 339 340
+ 339 7534
+ 339 7535
+ 5 7536
+ 5 7537
+ 5 7538
+ 51 7539
+ 7540 51
= 7541 1
+ 7522 51
+ 51 7543
+ 7539 51
+ 51 7545
= 7546 216
= 7545 1
+ 51 7521
+ 1 7549
spec 5585 7521 5587
+ 7521 51
+ 1 7552
+ 7538 51
+ 5 7554
= 7555 8
= 7554 1
+ 51 7520
+ 1 7558
spec 5585 7520 5587
+ 7520 51
+ 1 7561
+ 7537 51
+ 5 7563
= 7564 8
= 7563 1
+ 51 7519
+ 1 7567
spec 5585 7519 5587
+ 7519 51
+ 1 7570
+ 7536 51
+ 5 7572
= 7573 8
= 7572 1
+ 51 7518
+ 7508 7576
+ 339 216
+ 339 1
+ 51 7579
= 7578 7580
+ 6091 8
+ 6091 1
+ 5 7583
= 7582 7584
all 7585
spec 34 7508 802
spec 7586 51 7587
spec 7581 7518 7588
+ 7518 51
+ 7508 7590
+ 7535 51
+ 339 7592
= 7593 7579
= 7592 1
+ 51 7517
+ 7508 7596
spec 7581 7517 7588
+ 7517 51
+ 7508 7599
+ 7534 51
+ 339 7601
= 7602 7579
= 7601 1
+ 51 7509
+ 7508 7605
spec 7581 7509 7588
+ 7509 51
+ 7508 7608
+ 340 51
+ 339 7610
= 7611 7579
+ 340 1
+ 1 340
= 7613 7614
spec 15 7509 802
spec 7615 51 7616
refl 7609
law 7618
subst 7612 7608 7605 7617 7619
+ 7534 1
+ 339 7613
= 7621 7622
+ 6091 5
+ 7624 1
= 7625 7582
all 7626
spec 23 7508 802
spec 7627 7509 7628
spec 7623 51 7629
subst 7604 7609 7606 7620 7630
subst 7604 7606 7596 7607 7631
refl 7600
law 7633
subst 7603 7599 7596 7632 7634
+ 7535 1
+ 339 7621
= 7636 7637
spec 7627 7517 7628
spec 7638 51 7639
subst 7595 7600 7597 7635 7640
subst 7595 7597 7576 7598 7641
refl 7591
law 7643
subst 7594 7590 7576 7642 7644
+ 7536 1
+ 339 7636
= 7646 7647
spec 7627 7518 7628
spec 7648 51 7649
subst 7575 7591 7577 7645 7650
subst 7575 7577 7567 7589 7651
refl 7571
law 7653
subst 7574 7570 7567 7652 7654
+ 7537 1
+ 5 7646
= 7656 7657
spec 22 7519 4030
spec 7658 51 7659
subst 7566 7571 7568 7655 7660
subst 7566 7568 7558 7569 7661
refl 7562
law 7663
subst 7565 7561 7558 7662 7664
+ 7538 1
+ 5 7656
= 7666 7667
spec 22 7520 4030
spec 7668 51 7669
subst 7557 7562 7559 7665 7670
subst 7557 7559 7549 7560 7671
refl 7553
law 7673
subst 7556 7552 7549 7672 7674
+ 7539 1
+ 5 7666
= 7676 7677
spec 22 7521 4030
spec 7678 51 7679
subst 7548 7553 7550 7675 7680
subst 7548 7550 7523 7551 7681
refl 7544
law 7683
subst 7547 7543 7523 7682 7684
+ 7540 1
+ 51 7676
= 7686 7687
spec 6141 7522 6142
spec 7688 51 7689
subst 7542 7544 7524 7685 7690
s 7523
= 1 7541
+ 7523 0
s 7694
+ 7540 0
s 7696
= 7697 193
add0 7523
law 7699
refl 7695
law 7701
subst 7698 7694 7523 7700 7702
addS 7523 0
law 7704
subst 7542 7695 7692 7703 7705
refl 7533
law 7707
subst 7693 7533 7692 7706 7708
= 7530 193
= 7529 1
+ 1 7508
+ 1 7712
+ 51 7713
* 216 7714
+ 5 339
+ 5 7716
+ 51 7717
* 4249 7718
= 7719 1
+ 1 7518
+ 7714 7721
+ 5 7535
+ 7718 7723
= 7724 1
+ 7713 7721
+ 51 7726
+ 7717 7723
+ 51 7728
= 7729 216
= 7728 1
+ 7712 7721
+ 1 7732
+ 7716 7723
+ 5 7734
= 7735 8
= 7734 1
+ 7508 7721
+ 1 7738
+ 339 7723
+ 5 7740
= 7741 8
+ 339 8
+ 5 7579
= 7743 7744
spec 7586 1 7587
spec 7745 7518 7746
refl 7739
law 7748
subst 7742 7738 7520 7747 7749
+ 7716 1
= 7751 7744
spec 22 7508 4030
spec 7752 7721 7753
subst 7737 7739 7521 7750 7754
refl 7733
law 7756
subst 7736 7732 7521 7755 7757
+ 7717 1
+ 5 7751
= 7759 7760
spec 22 7712 4030
spec 7761 7721 7762
subst 7731 7733 7522 7758 7763
refl 7727
law 7765
subst 7730 7726 7522 7764 7766
+ 7718 1
+ 51 7759
= 7768 7769
spec 6141 7713 6142
spec 7770 7721 7771
subst 7725 7727 7523 7767 7772
* 51 7714
* 1 7714
+ 7774 7775
* 51 7718
* 5 7718
+ 7777 7778
= 7779 1
+ 7714 7775
+ 7718 7778
= 7782 7768
= 7778 1
* 1 7713
+ 52 7785
* 5 7717
+ 4081 7787
= 7788 1
+ 1 7785
+ 5 7787
= 7791 8
= 7787 1
* 1 7712
+ 7508 7794
* 5 7716
+ 339 7796
= 7797 7579
* 5 8
+ 339 59
= 7799 7800
spec 73 1 4135
spec 7801 7508 7802
refl 7795
law 7804
subst 7798 7794 7517 7803 7805
spec 7801 7712 7802
subst 7793 7795 7518 7806 7807
refl 7790
law 7809
subst 7792 7785 7518 7808 7810
+ 1 7787
= 7788 7812
refl 7786
law 7814
subst 7813 52 1 4143 7815
subst 7789 7790 7721 7811 7816
spec 4150 7713 4151
subst 7784 7786 7721 7817 7818
refl 7781
law 7820
subst 7783 7775 7721 7819 7821
+ 1 7778
= 7779 7823
= 7777 1
* 51 7713
+ 6266 7826
* 51 7717
+ 6266 7828
= 7829 1
+ 51 7826
+ 51 7828
= 7832 216
= 7828 1
* 51 7712
+ 55 7835
* 51 7716
+ 866 7837
= 7838 1
+ 1 7835
+ 5 7837
= 7841 8
= 7837 1
* 51 7508
+ 55 7844
* 51 339
+ 866 7846
= 7847 1
+ 1 7844
+ 5 7846
= 7850 8
spec 56 7508 802
refl 7849
law 7853
subst 7851 7844 7508 7852 7854
+ 1 7846
= 7847 7856
refl 7845
law 7858
subst 7857 55 1 4653 7859
subst 7848 7849 7712 7855 7860
spec 5553 1 5554
spec 5552 7508 7862
subst 7843 7845 7712 7861 7863
refl 7840
law 7865
subst 7842 7835 7712 7864 7866
+ 1 7837
= 7838 7868
refl 7836
law 7870
subst 7869 55 1 4653 7871
subst 7839 7840 7713 7867 7872
spec 5552 7712 7862
subst 7834 7836 7713 7873 7874
refl 7831
law 7876
subst 7833 7826 7713 7875 7877
+ 1 7828
= 7829 7879
refl 7827
law 7881
subst 7880 6266 51 6281 7882
subst 7830 7831 7714 7878 7883
spec 6288 7713 6289
subst 7825 7827 7714 7884 7885
refl 7776
law 7887
subst 7824 7774 7714 7886 7888
subst 7780 7781 7722 7822 7889
spec 4253 1 4254
spec 4252 7714 7891
subst 7720 7776 7722 7890 7892
subst 7720 7722 7523 7773 7893
* 216 7525
* 4249 7528
= 7896 4250
= 7528 1
* 216 216
* 4249 4249
= 7900 1
+ 216 7712
spec 6140 7712 6734
* 1 216
+ 6286 7904
* 51 4249
* 5 4249
+ 7906 7907
= 7908 1
+ 216 7904
+ 4249 7907
= 7911 6139
= 7907 1
+ 52 7508
+ 4081 339
+ 1 339
= 7915 7916
refl 7914
law 7918
subst 7917 52 1 4143 7919
spec 4150 1 4151
subst 7913 7914 7712 7920 7921
refl 7910
law 7923
subst 7912 7904 7712 7922 7924
+ 1 7907
= 7908 7926
= 7906 1
+ 6266 866
= 7929 1
+ 51 55
+ 51 866
= 7932 216
refl 7931
law 7934
subst 7933 55 1 4653 7935
+ 1 866
= 7929 7937
refl 6287
law 7939
subst 7938 6266 51 6281 7940
subst 7930 7931 216 7936 7941
spec 6288 1 6289
subst 7928 6287 216 7942 7943
refl 7905
law 7945
subst 7927 6286 216 7944 7946
subst 7909 7910 7902 7925 7947
spec 4252 216 7891
subst 7901 7905 7902 7948 7949
subst 7901 7902 7714 7903 7950
* 216 193
* 4249 6
= 7953 4250
refl 7952
law 7955
subst 7954 193 216 6757 7956
* 1 6
= 7528 7958
refl 7525
law 7960
subst 7959 193 216 6757 7961
subst 7898 7952 7899 7957 7962
subst 7898 7899 7714 7951 7963
refl 7895
law 7965
subst 7897 7525 7714 7964 7966
* 1 7528
= 7529 7968
refl 7526
law 7970
subst 7969 193 216 6757 7971
subst 7711 7895 7715 7967 7972
subst 7711 7715 7523 7894 7973
refl 7527
law 7975
subst 7710 7526 7523 7974 7976
subst 7532 7692 7533 7709 7977
subst 7532 7533 7524 7691 7978
subst 7531 7527 7524 7979 7976
+ 51 216
+ 51 7712
* 7981 7982
+ 51 4249
+ 51 7716
* 7984 7985
= 7986 1
+ 1 7721
+ 51 7988
+ 7982 7989
+ 5 7723
+ 51 7991
+ 7985 7992
= 7993 1
+ 7712 7989
+ 51 7995
+ 7716 7992
+ 51 7997
= 7998 216
= 7997 1
+ 7508 7989
+ 1 8001
+ 339 7992
+ 5 8003
= 8004 8
= 8003 1
+ 7508 7988
+ 51 8007
+ 339 7991
+ 51 8009
= 8010 216
= 8009 1
spec 7745 7721 7746
subst 8012 7739 7521 7750 8013
refl 8008
law 8015
subst 8011 8007 7521 8014 8016
spec 7581 7988 7588
subst 8006 8008 7549 8017 8018
refl 8002
law 8020
subst 8005 8001 7549 8019 8021
spec 7752 7989 7753
subst 8000 8002 7550 8022 8023
subst 8000 7550 7523 7551 8024
refl 7996
law 8026
subst 7999 7995 7523 8025 8027
+ 7985 1
+ 51 7751
= 8029 8030
spec 6141 7712 6142
spec 8031 7989 8032
subst 7994 7996 7524 8028 8033
* 51 7982
* 216 7982
+ 8035 8036
* 51 7985
* 4249 7985
+ 8038 8039
= 8040 1
+ 7982 8036
+ 7985 8039
= 8043 8029
= 8039 1
+ 1 7517
+ 7982 8046
+ 5 7534
+ 7985 8048
= 8049 1
+ 7712 8046
+ 51 8051
+ 7716 8048
+ 51 8053
= 8054 216
= 8053 1
+ 7508 8046
+ 1 8057
+ 339 8048
+ 5 8059
= 8060 8
spec 7745 7517 7746
refl 8058
law 8063
subst 8061 8057 7721 8062 8064
spec 7752 8046 7753
subst 8056 8058 7988 8065 8066
refl 8052
law 8068
subst 8055 8051 7988 8067 8069
spec 8031 8046 8032
subst 8050 8052 7989 8070 8071
* 1 7982
+ 8035 8073
* 5 7985
+ 8038 8075
= 8076 1
+ 7982 8073
+ 7985 8075
= 8079 8029
= 8075 1
+ 52 7794
+ 4081 7796
= 8083 1
+ 1 7794
+ 5 7796
= 8086 8
refl 8085
law 8088
subst 8087 7794 7517 7803 8089
+ 1 7796
= 8083 8091
refl 8082
law 8093
subst 8092 52 1 4143 8094
subst 8084 8085 8046 8090 8095
spec 4150 7712 4151
subst 8081 8082 8046 8096 8097
refl 8078
law 8099
subst 8080 8073 8046 8098 8100
+ 1 8075
= 8076 8102
= 8038 1
+ 6266 7835
+ 6266 7837
= 8106 1
+ 51 7835
+ 51 7837
= 8109 216
refl 8108
law 8111
subst 8110 7835 7712 7864 8112
= 8106 7868
refl 8105
law 8115
subst 8114 6266 51 6281 8116
subst 8107 8108 7982 8113 8117
spec 6288 7712 6289
subst 8104 8105 7982 8118 8119
refl 8074
law 8121
subst 8103 8035 7982 8120 8122
subst 8077 8078 8047 8101 8123
spec 4252 7982 7891
subst 8045 8074 8047 8124 8125
subst 8045 8047 7989 8072 8126
refl 8042
law 8128
subst 8044 8036 7989 8127 8129
+ 1 8039
= 8040 8131
refl 8037
law 8133
subst 8132 8035 7982 8120 8134
subst 8041 8042 7990 8130 8135
* 7984 1
+ 55 4250
= 8137 8138
spec 4253 216 4254
spec 8139 7982 8140
subst 7987 8037 7990 8136 8141
subst 7987 7990 7524 8034 8142
* 193 1
s 8144
* 7981 8145
* 7984 7514
= 8147 8137
= 7514 1
+ 7712 51
+ 7716 51
= 8151 1
+ 51 7508
+ 1 8153
spec 5585 7508 5587
+ 7508 51
+ 1 8156
+ 339 51
+ 5 8158
= 8159 8
= 7579 7916
spec 15 7508 802
spec 8161 51 8162
refl 8157
law 8164
subst 8160 8156 8153 8163 8165
spec 7752 51 7753
subst 8152 8157 8154 8166 8167
subst 8152 8154 7982 8155 8168
s 7712
= 1 8151
+ 7712 0
s 8172
+ 7716 0
s 8174
= 8175 193
add0 7712
law 8177
refl 8173
law 8179
subst 8176 8172 7712 8178 8180
addS 7712 0
law 8182
subst 8152 8173 8170 8181 8183
refl 8150
law 8185
subst 8171 8150 8170 8184 8186
= 7514 193
= 7513 1
* 216 1
* 4249 5
= 8191 1
+ 55 7508
+ 866 339
= 8194 7916
refl 8193
law 8196
subst 8195 55 1 4653 8197
spec 4252 1 7891
subst 8192 8193 7712 8198 8199
= 7513 64
refl 8144
law 8202
subst 8201 193 216 6757 8203
subst 8189 8190 7712 8200 8204
refl 8145
law 8206
subst 8188 8144 7712 8205 8207
subst 8149 8170 8150 8187 8208
subst 8149 8150 7982 8169 8209
refl 8146
law 8211
subst 8148 8145 7982 8210 8212
* 1 7514
= 7515 8214
s 193
= 927 1
+ 216 51
+ 4249 51
= 8219 1
+ 51 6738
+ 51 6706
= 8222 216
refl 8221
law 8224
subst 8223 6738 216 6740 8225
spec 6140 51 6734
subst 8220 8221 7981 8226 8227
s 216
= 1 8219
+ 216 0
s 8231
+ 4249 0
s 8233
= 8234 193
add0 216
law 8236
refl 8232
law 8238
subst 8235 8231 216 8237 8239
addS 216 0
law 8241
subst 8220 8232 8229 8240 8242
refl 8218
law 8244
subst 8230 8218 8229 8243 8245
= 927 193
refl 8216
law 8248
subst 8247 193 216 6757 8249
subst 8217 8229 8218 8246 8250
subst 8217 8218 7981 8228 8251
* 8216 8145
refl 8253
law 8254
subst 8215 8216 7981 8252 8255
subst 7516 8146 7983 8213 8256
subst 7516 7983 7524 8143 8257
subst 7516 7524 7527 7980 8258
subst 7511 193 5 7512 8259
mp 7504 7505 8260
intro 8261
mp 7501 802 8262
intro 8263
gen 8264
mp 196 7494 8265
intro 8266
dne 8267
intro 8268
gen 8269
mp 347 7492 8270
intro 8271
spec 198 1 802
= 0 1
imp 8274 89
imp 229 8275
spec 189 0 802
spec 8276 1 8277
mp 229 8278 802
subst 2825 1 0 802 2950
mp 8274 8279 8280
intro 8281
mp 192 8273 8282
intro 8283
gen 8284
mp 338 8272 8285
intro 8286
imp 316 89
all 8288
= 2610 17
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 616 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
* 193 5
spec 300 8300 802
spec 8299 17 8301
imp 624 89
all 8303
imp 8304 89
spec 8303 1 802
imp 2617 624
* 381 1
+ 8308 5
= 8309 512
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 1440 8314
imp 8315 89
imp 8316 1869
all 8317
= 309 519
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 307 8323
imp 8324 89
= 519 318
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 307 8330
imp 8331 89
imp 8325 8332
all 8333
all 8334
spec 329 112 802
spec 8335 17 8336
spec 8318 5 8337
spec 8307 1 8338
mp 316 8339 802
mp 325 8306 8340
intro 8341
mp 8305 802 8342
intro 8343
gen 8344
mp 8289 8302 8345
intro 8346
dne 8347
gen 8348
gen 8349
gen 8350
mp 336 8287 8351
intro 8352
mp 315 802 2756
intro 8354
dne 8355
mp 307 802 8356
mp 313 802 802
intro 8358
intro 8359
mp 315 802 8360
intro 8361
dne 8362
spec 464 1 802
= 364 1
= 1 2769
subst 8366 309 127 802 2780
subst 8365 309 318 2781 8367
mp 319 8364 8368
intro 8369
mp 466 802 8370
intro 8371
gen 8372
mp 312 8363 8373
intro 8374
dne 8375
mp 322 8357 8376
intro 8377
intro 8378
gen 8379
gen 8380
gen 8381
gen 8382
mp 330 8353 8383
intro 8384
= 289 168
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 287 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 299 8395
all 8396
= 7 168
imp 8398 89
all 8399
imp 8400 89
+ 7495 5
= 8402 0
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8401 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
ind 299
+ 58 0
= 8414 0
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 220 8419
imp 8420 89
spec 8410 0 802
mp 220 802 6671
* 193 0
+ 8424 0
= 8425 0
spec 8416 0 802
* 6 0
+ 8428 0
= 8429 1
mul0 193
law 8431
add0 8424
law 8433
subst 8430 8424 0 8432 8434
mp 8426 8427 8435
intro 8436
mp 8418 8423 8437
intro 8438
mp 8421 8422 8439
intro 8440
mp 8412 8413 8441
+ 571 5
= 8443 283
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 5752 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
mp 293 802 802
intro 8454
intro 8455
mp 295 802 8456
intro 8457
dne 8458
+ 2821 5
= 8460 561
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 5847 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
= 6 283
imp 8471 89
= 1072 561
imp 8473 89
all 8474
imp 8475 89
+ 571 168
= 8477 283
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
spec 8468 6 802
imp 6705 89
imp 8486 1104
imp 771 8487
spec 210 6 802
spec 8488 283 8489
mp 1837 8490 802
mp 8472 8491 802
mp 8476 802 8492
+ 288 6
= 8494 168
spec 8479 1 802
+ 568 168
= 8497 1
s 289
s 2803
= 8500 193
refl 8499
law 8502
subst 8501 289 17 802 8503
addS 288 5
law 8505
subst 8498 8499 168 8504 8506
mp 8495 8496 8507
intro 8508
mp 8481 8493 8509
intro 8510
mp 8484 8485 8511
intro 8512
mp 8470 802 8513
intro 8514
+ 571 0
= 8516 283
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 3584 8521
imp 8522 89
spec 8468 0 802
spec 220 112 802
mp 3584 802 8525
* 283 193
+ 8527 0
= 8528 168
spec 8518 193 802
+ 3256 0
= 8531 1
+ 288 283
= 3096 1
+ 64 1
+ 64 168
= 8535 8536
= 1 561
refl 6
law 8539
subst 976 6 283 802 8540
refl 283
law 8542
subst 8538 283 6 8541 8543
+ 58 6
refl 8545
law 8546
subst 8537 6 283 8544 8547
subst 8534 8494 168 8507 8548
mulS 283 1
law 8550
add0 8527
law 8552
subst 8532 8527 8533 8551 8553
subst 8532 8533 168 8549 8554
mp 8529 8530 8555
intro 8556
mp 8520 8526 8557
intro 8558
mp 8523 8524 8559
intro 8560
mp 8470 802 8561
intro 8562
mp 8472 8515 8563
intro 8564
dne 8565
mp 8470 802 8566
intro 8567
gen 8568
mp 292 8459 8569
intro 8570
dne 8571
intro 8572
mp 295 802 2985
intro 8574
dne 8575
mp 287 8573 8576
mp 8453 802 8577
intro 8578
gen 8579
mp 298 802 8580
intro 8581
dne 8582
intro 8583
gen 8584
mp 8397 8442 8585
gen 8586
mp 301 8385 8587
intro 8588
imp 811 268
imp 229 8590
all 8591
imp 8592 272
imp 8593 89
imp 8594 89
imp 229 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 280 8600
all 8601
imp 829 268
imp 229 8603
all 8604
imp 8605 200
imp 8606 89
imp 8607 89
imp 229 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
ind 280
= 59 168
imp 8615 89
all 8616
imp 8617 89
imp 829 8618
imp 229 8619
all 8620
imp 102 89
imp 8621 8622
imp 8623 89
imp 8624 89
imp 220 8625
imp 8626 89
spec 8611 193 802
dne 916
intro 8629
intro 8630
gen 8631
mp 8621 802 8632
mp 102 8633 2592
intro 8634
mp 8624 8423 8635
intro 8636
mp 8627 8628 8637
intro 8638
mp 8613 8614 8639
imp 948 268
imp 229 8641
all 8642
imp 635 89
imp 8643 8644
imp 8645 89
imp 8646 89
imp 229 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
* 5 168
= 216 8653
imp 8654 89
all 8655
imp 8656 89
* 17 283
= 59 8658
imp 8659 89
all 8660
imp 8661 89
imp 811 8662
imp 229 8663
all 8664
= 113 8653
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
imp 8665 8670
imp 8671 89
imp 8672 89
imp 8657 8673
imp 8674 89
spec 8650 7958 802
= 216 168
imp 8677 89
all 8678
imp 8679 89
spec 236 1 802
spec 235 6 8681
mp 229 8682 802
spec 220 5 802
mp 8680 8683 8684
mp 8657 802 8685
= 70 112
imp 8687 89
all 8688
imp 8689 89
= 70 148
imp 8691 89
all 8692
imp 8693 89
imp 8690 8694
spec 249 1 802
spec 248 5 8696
spec 8695 168 8697
imp 363 416
imp 229 8699
spec 8700 1 802
mp 229 8701 802
mp 264 8702 986
mp 268 8698 8703
mp 8662 802 8704
intro 8705
= 64 8653
spec 8660 5 802
= 6094 8658
subst 2825 1 168 802 2950
* 1 283
= 288 8711
spec 66 168 802
spec 8712 5 8713
subst 8709 168 1 8710 8714
mp 8707 8708 8715
intro 8716
mp 8662 802 8717
intro 8718
mp 977 8706 8719
intro 8720
dne 8721
intro 8722
intro 8723
gen 8724
mp 8665 802 8725
= 8 8653
imp 8727 89
all 8728
imp 8729 89
spec 1587 1 1588
spec 3523 7958 8731
mp 121 8732 802
spec 259 1 802
spec 258 6 8734
mp 8680 8735 8684
mp 8730 8733 8736
mp 8669 8726 8737
intro 8738
mp 8672 8686 8739
intro 8740
mp 8675 8676 8741
intro 8742
intro 8743
mp 121 802 802
intro 8745
intro 8746
mp 273 802 8747
intro 8748
dne 8749
mp 121 8744 8750
intro 8751
mp 271 802 802
intro 8753
intro 8754
mp 273 802 8755
intro 8756
dne 8757
mp 271 8752 8758
intro 8759
mp 274 802 802
intro 8761
intro 8762
mp 276 802 8763
intro 8764
dne 8765
mp 274 8760 8766
intro 8767
mp 276 802 1794
intro 8769
dne 8770
mp 229 8768 8771
intro 8772
mp 277 8773 802
mp 8652 802 8774
intro 8775
gen 8776
mp 279 802 8777
intro 8778
dne 8779
intro 8780
gen 8781
mp 8602 8640 8782
gen 8783
mp 282 8589 8784
intro 8785
+ 4084 1
= 8787 69
imp 8788 89
all 8789
imp 8790 89
= 25 4084
imp 8792 89
all 8793
imp 8794 89
= 113 4937
imp 8796 89
all 8797
imp 8798 89
+ 4937 1
= 8800 5
imp 8801 89
all 8802
imp 8803 89
imp 8804 121
imp 8799 8805
spec 3524 4081 3525
spec 8806 59 8807
= 5 4081
spec 3365 4081 3366
= 1 4084
refl 4081
law 8812
subst 8811 4081 5 4107 8813
mp 8809 8810 8814
mp 8795 8808 8815
= 8800 148
imp 8817 89
all 8818
imp 8819 89
imp 229 8820
imp 5778 8821
= 147 4948
imp 8823 89
all 8824
imp 8825 89
imp 108 8826
imp 3576 8827
all 8828
= 1268 112
imp 8830 89
all 8831
imp 8832 89
* 364 17
+ 8834 1
= 8835 148
imp 8836 89
all 8837
imp 8838 89
imp 108 8839
imp 8833 8840
all 8841
all 8842
spec 157 5 802
spec 8843 5 8844
spec 8829 51 8845
spec 8822 1 8846
mp 1829 8847 1831
mp 229 8848 802
mp 8791 8816 8849
intro 8850
gen 8851
gen 8852
mp 260 8786 8853
intro 8854
+ 6708 1
= 8856 6706
imp 8857 89
all 8858
imp 8859 89
= 4815 18
imp 8861 89
all 8862
imp 8863 89
imp 8864 3521
all 8865
spec 166 5 802
spec 8866 1 8867
spec 164 51 8868
= 169 6706
imp 8870 89
all 8871
imp 8872 89
= 8856 168
imp 8874 89
all 8875
imp 8876 89
+ 5100 1
= 8878 283
imp 8879 89
all 8880
imp 8881 89
= 8878 5
imp 8883 89
all 8884
imp 8885 89
imp 771 8886
imp 8882 8887
+ 4262 1
= 8889 17
imp 8890 89
all 8891
imp 8892 89
= 8889 5
imp 8894 89
all 8895
imp 8896 89
imp 108 8897
imp 8893 8898
all 8899
spec 125 6706 802
spec 8900 6 8901
spec 8888 6738 8902
= 6706 6
imp 6710 8886
spec 110 6706 802
spec 8905 6 8906
subst 976 6 4249 6727 8540
subst 6710 4249 6 8908 6707
mp 8904 8907 8909
mp 8877 8903 8910
= 7 6706
imp 8912 89
all 8913
imp 8914 89
= 665 168
imp 8916 89
all 8917
imp 8918 89
imp 186 771
imp 8919 8920
spec 1903 193 1904
spec 8921 6738 8922
mp 173 8923 802
= 193 6738
imp 6737 186
spec 110 193 802
spec 8926 6738 8927
subst 6741 6738 216 6740 6755
subst 6737 216 6738 8929 6757
mp 8925 8928 8930
mp 8915 8924 8931
mp 8873 8911 8932
mp 8860 8869 8933
intro 8934
gen 8935
gen 8936
mp 253 8855 8937
intro 8938
= 4594 348
imp 8940 89
all 8941
imp 8942 89
* 112 64
= 8944 69
spec 8941 64 802
* 127 4747
= 8947 1
* 238 5
* 4948 17
= 8950 6094
refl 8949
law 8952
subst 8951 238 17 802 8953
= 1 8950
spec 5457 1 5458
spec 4983 5 8956
subst 8955 8949 8944 8957 8953
subst 8948 8949 69 8954 8958
mp 8945 8946 8959
intro 8960
mp 8943 802 8961
intro 8962
gen 8963
mp 241 802 8964
intro 8965
dne 8966
intro 8967
gen 8968
gen 8969
gen 8970
mp 250 8939 8971
intro 8972
+ 6266 1
= 8974 69
imp 8975 89
all 8976
imp 8977 89
= 216 6266
imp 8979 89
all 8980
imp 8981 89
= 8974 5
imp 8983 89
all 8984
imp 8985 89
imp 8986 229
imp 8982 8987
spec 909 6266 910
spec 8988 59 8989
= 51 6266
= 51 1
imp 8992 229
spec 110 51 802
spec 8993 6266 8994
= 1 6266
refl 6266
law 8997
subst 8996 6266 51 6281 8998
mp 8991 8995 8999
mp 8982 8990 9000
= 8974 148
imp 9002 89
all 9003
imp 9004 89
imp 229 9005
imp 493 9006
= 3596 4948
imp 9008 89
all 9009
imp 9010 89
imp 108 9011
imp 359 9012
all 9013
spec 3611 5 3612
spec 9014 51 9015
spec 9007 1 9016
mp 225 9017 802
mp 229 9018 802
mp 8978 9001 9019
intro 9020
intro 9021
gen 9022
gen 9023
mp 237 8973 9024
intro 9025
imp 97 220
spec 175 0 802
spec 9027 1 9028
mp 97 9029 5734
gen 9030
mp 221 9026 9031
intro 9032
spec 1903 1 1904
spec 5728 5 9034
spec 2319 1 2320
mp 108 9036 802
mp 187 9037 802
mp 186 9035 9038
mp 204 9039 802
mp 1885 1886 9040
intro 9041
dne 9042
intro 9043
intro 9044
gen 9045
gen 9046
mp 215 9033 9047
intro 9048
mp 192 8273 802
= 562 112
imp 9051 89
all 9052
imp 9053 89
spec 9052 1 802
+ 561 5
= 9056 1
= 1 133
refl 135
law 9059
subst 9058 135 17 802 9060
subst 3898 17 135 9061 3905
= 9056 128
+ 51 1594
+ 112 193
+ 127 6
= 1 9066
= 9066 1
+ 112 216
+ 127 4249
= 9070 1
+ 51 113
+ 51 1375
= 9073 216
spec 4487 1 4488
refl 9072
law 9076
subst 9074 113 1594 9075 9077
+ 127 216
+ 51 128
= 9079 9080
spec 4499 51 4500
spec 9081 1 9082
subst 9071 9072 9064 9078 9083
= 9066 128
refl 9065
law 9086
subst 9085 193 216 6757 9087
subst 9068 9069 9064 9084 9088
subst 9067 9065 9064 9089 9087
+ 4892 1
+ 4230 5
= 9092 1
+ 4230 1
= 9094 9080
spec 6141 112 6142
spec 9095 1 9096
subst 9093 9072 9064 9078 9097
= 9056 13
refl 665
law 9100
subst 9099 283 4892 5118 9101
subst 9057 9091 9064 9098 9102
subst 9057 9064 9065 9090 9103
subst 9063 193 5 7512 9104
subst 9057 135 17 9062 9105
mp 5723 9055 9106
intro 9107
mp 9054 802 9108
intro 9109
gen 9110
mp 196 9050 9111
intro 9112
dne 9113
mp 5726 802 9114
intro 9115
= 112 1
= 112 113
= 1 5104
refl 6713
law 9120
subst 9119 6713 17 7129 9121
subst 9118 0 1 8280 9122
subst 9117 25 5 802 9123
mp 37 802 9124
intro 9125
dne 9126
mp 5726 802 9127
intro 9128
mp 192 9116 9129
intro 9130
dne 9131
mp 5726 802 9132
intro 9133
gen 9134
mp 107 802 9135
intro 9136
dne 9137
intro 9138
intro 9139
gen 9140
gen 9141
mp 211 9049 9142
intro 9143
imp 717 807
all 9145
imp 206 9146
all 9147
imp 97 89
imp 9149 829
all 9150
ind 206
mp 97 802 5734
intro 9153
dne 9154
intro 9155
gen 9156
mp 9151 9152 9157
= 25 283
imp 9159 89
all 9160
imp 9161 89
spec 175 1 802
spec 174 17 9163
imp 8644 363
spec 9165 1 802
= 562 6
imp 9167 89
all 9168
imp 9169 89
imp 635 9170
spec 175 17 802
spec 9171 1 9172
mp 121 9173 802
subst 1900 193 5 7512 9174
mp 5726 802 9175
intro 9176
mp 272 9166 9177
mp 264 9164 9178
subst 948 193 5 7512 9179
mp 9162 802 9180
intro 9181
gen 9182
mp 196 9050 9183
intro 9184
dne 9185
mp 807 802 9186
intro 9187
spec 97 6 802
subst 811 0 1 8280 9189
mp 807 802 9190
intro 9191
mp 192 9188 9192
intro 9193
dne 9194
intro 9195
gen 9196
intro 9197
gen 9198
mp 9148 9158 9199
mp 207 9144 9200
intro 9201
= 6 193
imp 9203 89
all 9204
imp 9205 89
imp 1069 9206
imp 198 9207
all 9208
= 0 193
imp 9210 89
all 9211
imp 9212 89
imp 865 9213
ind 198
mp 9214 9215 900
= 193 193
spec 9204 1 802
refl 193
law 9219
mp 9217 9218 9220
intro 9221
intro 9222
intro 9223
gen 9224
mp 9209 9216 9225
mp 199 9202 9226
intro 9227
mp 186 9035 802
spec 110 1 802
spec 109 5 9230
subst 2350 5 1 802 2352
mp 2825 9231 9232
mp 204 9229 9233
mp 1885 1886 9234
intro 9235
intro 9236
gen 9237
gen 9238
mp 190 9228 9239
intro 9240
nz 1
law 9242
+ 5 193
= 9244 6711
+ 1 6
= 9246 6743
= 6 0
imp 9247 9248
+ 1 168
= 9250 13
= 168 5
imp 9251 9252
all 9253
spec 46 193 802
spec 9254 0 9255
spec 9249 5 9256
+ 17 6
= 9258 1
= 1 6713
refl 6711
law 9261
subst 9260 6711 5 6717 9262
subst 6689 5 6711 9263 802
+ 17 4249
= 9265 1
+ 17 216
= 9267 6699
spec 4340 51 4341
spec 9268 1 9269
subst 9266 5584 6686 6697 9270
= 9258 25
refl 9244
law 9273
subst 9272 193 216 6757 9274
subst 9259 5583 6686 9271 9275
subst 9259 6686 7 6732 9276
subst 9259 7 6711 9264 9277
mp 9245 9257 9278
mp 1068 9243 9279
mp 89 802 9280
intro 9281
gen 9282
mp 179 802 9283
intro 9284
dne 9285
intro 9286
gen 9287
mp 182 9241 9288
intro 9289
spec 8917 1 802
+ 283 5
= 9292 193
= 1 135
refl 25
law 9295
subst 9294 25 5 802 9296
subst 2350 5 25 9297 2352
= 9292 1
+ 51 42
s 25
s 135
= 1 9302
= 9302 1
+ 42 51
+ 5 112
+ 9306 51
= 9307 1
+ 1 6690
spec 5585 17 5587
+ 1 6708
+ 5 5100
= 9312 8
refl 9311
law 9314
subst 9313 6708 6690 7124 9315
+ 9306 1
= 9317 4338
spec 22 17 4030
spec 9318 51 9319
subst 9308 9311 9309 9316 9320
subst 9308 9309 9300 9310 9321
s 42
= 1 9307
+ 42 0
s 9325
+ 9306 0
s 9327
= 9328 193
add0 42
law 9330
refl 9326
law 9332
subst 9329 9325 42 9331 9333
addS 42 0
law 9335
subst 9308 9326 9323 9334 9336
refl 9305
law 9338
subst 9324 9305 9323 9337 9339
= 9302 193
spec 1595 1 1596
refl 9301
law 9343
subst 9341 25 42 9342 9344
subst 9304 9323 9305 9340 9345
subst 9304 9305 9300 9322 9346
subst 9303 9301 9300 9347 9344
+ 4892 5
= 9349 1
+ 51 135
= 9351 216
refl 6699
law 9353
subst 9352 25 42 9342 9354
= 9091 9072
spec 6141 17 6142
spec 9356 1 9357
subst 9350 6699 9300 9355 9358
= 9292 13
refl 169
law 9361
subst 9360 168 6690 7139 9362
subst 9299 6698 9300 9359 9363
subst 9299 9300 9301 9348 9364
subst 9293 25 5 9298 9365
mp 170 9291 9366
intro 9367
mp 8919 802 9368
intro 9369
gen 9370
mp 107 802 9371
intro 9372
dne 9373
intro 9374
gen 9375
gen 9376
mp 176 9290 9377
intro 9378
spec 130 1 802
+ 113 5
= 9381 18
= 4815 113
= 1375 112
imp 9383 9384
= 1184 8
= 1183 5
imp 9386 9387
all 9388
spec 40 113 802
spec 9389 17 9390
spec 9385 5 9391
+ 1375 17
= 9393 1
+ 1 9306
+ 133 5
= 1 9396
= 9396 1
+ 17 127
+ 9399 5
= 9400 1
+ 5 1594
spec 32 112 4356
+ 17 1375
= 9404 25
refl 4338
law 9406
subst 9405 113 1594 9075 9407
+ 9399 1
+ 17 128
= 9409 9410
spec 3987 112 3988
spec 9411 1 9412
subst 9401 4338 9402 9408 9413
subst 9401 9402 9395 9403 9414
= 9396 13
spec 4487 5 4488
refl 159
law 9418
subst 9416 135 9306 9417 9419
subst 9398 9317 9395 9415 9420
subst 9397 159 9395 9421 9419
+ 1594 5
+ 5 127
+ 9424 17
= 9425 1
+ 1 135
+ 5 133
= 9428 8
refl 9427
law 9430
subst 9429 135 9306 9417 9431
+ 9424 1
= 9433 4508
spec 22 112 4030
spec 9434 5 9435
subst 9426 9427 9395 9432 9436
= 9393 42
refl 9381
law 9439
subst 9438 113 1594 9075 9440
subst 9394 9423 9395 9437 9441
subst 9394 9395 159 9422 9442
subst 9394 159 18 802 9443
mp 9382 9392 9444
mp 114 9380 9445
intro 9446
mp 132 802 9447
intro 9448
gen 9449
mp 162 802 9450
intro 9451
dne 9452
intro 9453
gen 9454
gen 9455
gen 9456
mp 167 9379 9457
intro 9458
* 364 112
+ 9460 1
= 9461 146
imp 9462 89
all 9463
imp 9464 89
* 512 127
+ 9466 1
= 9467 9460
imp 9468 89
all 9469
imp 9470 89
+ 4723 4594
+ 9460 9472
= 9473 146
spec 9469 9472 802
+ 4748 64
+ 9466 9476
= 9477 5241
= 1 3867
refl 475
law 9480
subst 9479 475 127 802 9481
subst 2771 127 475 9482 2773
* 3867 5
+ 4748 9484
+ 9466 9485
* 3867 1
= 9486 9487
= 1 1375
refl 113
law 9490
subst 9489 113 17 802 9491
subst 3898 17 113 9492 3905
= 9486 1
+ 4723 4863
+ 3911 9495
+ 64 9496
* 475 113
* 3867 1375
= 1 9499
= 9499 1
+ 5 364
* 9502 1594
+ 17 512
* 9504 9424
= 9505 1
+ 64 4723
+ 3911 4863
+ 9507 9508
+ 4747 4748
* 127 512
+ 3930 9511
+ 9510 9512
= 9513 1
+ 4723 9508
+ 64 9515
+ 4748 9512
+ 4747 9517
= 9518 4766
+ 4748 3957
+ 3930 6126
= 9520 9521
spec 7183 3911 7184
spec 9522 4863 9523
refl 9516
law 9525
subst 9519 9515 9496 9524 9526
+ 9510 1
+ 4747 6126
= 9528 9529
spec 4883 4723 4884
spec 9530 9508 9531
subst 9514 9516 9497 9527 9532
* 5 1594
* 364 1594
+ 9534 9535
* 17 9424
* 512 9424
+ 9537 9538
= 9539 1
+ 9507 9535
+ 9510 9538
= 9542 9528
= 9538 1
+ 4246 9460
+ 4567 9466
= 9546 1
+ 3911 9460
+ 3930 9466
= 9549 3957
spec 4574 112 4575
refl 9548
law 9552
subst 9550 9460 4863 9551 9553
+ 1 9466
= 9546 9555
refl 9545
law 9557
subst 9556 4246 3911 4576 9558
subst 9547 9548 9508 9554 9559
* 512 8
+ 4567 4573
= 9561 9562
* 519 8
* 519 5
+ 9565 7327
= 9564 9566
all 9567
spec 74 364 802
spec 9568 1 9569
spec 9563 112 9570
subst 9544 9545 9508 9560 9571
refl 9541
law 9573
subst 9543 9535 9508 9572 9574
+ 1 9538
= 9539 9576
= 9537 1
+ 59 4723
+ 69 4748
= 9580 7003
refl 9579
law 9582
subst 9581 59 64 6186 9583
spec 4098 1 4099
spec 72 112 9585
subst 9578 9579 9507 9584 9586
refl 9536
law 9588
subst 9577 9534 9507 9587 9589
subst 9540 9541 9509 9575 9590
* 9504 1
+ 70 4573
= 9592 9593
* 135 1
+ 238 59
= 9595 9596
all 9597
spec 80 5 802
spec 9598 364 9599
spec 9594 1594 9600
subst 9506 9536 9509 9591 9601
subst 9506 9509 9497 9533 9602
* 9502 113
* 9504 1375
= 9605 9592
refl 9604
law 9607
subst 9606 113 1594 9075 9608
* 1 1375
= 9499 9610
spec 4192 5 4193
refl 9498
law 9613
subst 9611 475 9502 9612 9614
subst 9501 9604 9503 9609 9615
subst 9501 9503 9497 9603 9616
subst 9500 9498 9497 9617 9614
+ 3911 4723
+ 64 9619
+ 4863 9620
+ 3930 4748
+ 4747 9622
+ 9511 9623
= 9624 1
+ 4863 9619
+ 64 9626
+ 9511 9622
+ 4747 9628
= 9629 4766
= 9628 1
+ 4863 4723
+ 3911 9632
+ 9511 4748
+ 3930 9634
= 9635 3957
+ 9511 1
+ 1 9511
= 9637 9638
spec 15 4863 802
spec 9639 4723 9640
refl 9633
law 9642
subst 9636 9632 9495 9641 9643
+ 9511 3957
+ 3930 9637
= 9645 9646
* 364 519
+ 9648 8
+ 9648 1
+ 5 9650
= 9649 9651
all 9652
spec 34 4863 802
spec 9653 3911 9654
spec 9647 4723 9655
subst 9631 9633 9496 9644 9656
refl 9627
law 9658
subst 9630 9626 9496 9657 9659
+ 9511 4766
+ 4747 9637
= 9661 9662
spec 9653 64 9654
spec 9663 9619 9664
subst 9625 9627 9497 9660 9665
* 475 1
+ 4723 9667
+ 4863 9668
+ 9511 9485
= 9670 9637
= 9485 1
+ 64 3911
+ 4723 9673
+ 4747 3930
+ 4748 9675
= 9676 1
+ 4723 3911
+ 64 9678
+ 4748 3930
+ 4747 9680
= 9681 4766
spec 7004 3911 7005
refl 9679
law 9684
subst 9682 9678 9619 9683 9685
+ 4748 4766
= 9687 9529
spec 7183 64 7184
spec 9688 3911 9689
subst 9677 9679 9620 9686 9690
= 9485 6126
= 9484 1
* 9502 1
* 9504 5
= 9695 1
+ 59 4246
+ 69 4567
= 9698 1
+ 64 4246
+ 4747 4567
= 9701 4766
refl 9700
law 9703
subst 9702 4246 3911 4576 9704
= 9698 4580
refl 9697
law 9707
subst 9706 59 64 6186 9708
subst 9699 9700 9673 9705 9709
spec 9594 1 9600
subst 9696 9697 9673 9710 9711
= 9484 64
refl 9667
law 9714
subst 9713 475 9502 9612 9715
subst 9693 9694 9673 9712 9716
refl 9668
law 9718
subst 9692 9667 9673 9717 9719
subst 9672 9674 9620 9691 9720
refl 9669
law 9722
subst 9671 9668 9620 9721 9723
+ 1 9485
= 9486 9725
+ 9460 9668
refl 9727
law 9728
subst 9726 9460 4863 9551 9729
subst 9494 9669 9621 9724 9730
subst 9494 9621 9497 9666 9731
subst 9494 9497 9498 9618 9732
subst 9488 113 17 9493 9733
subst 9478 475 127 9483 9734
mp 9474 9475 9735
intro 9736
mp 9471 802 9737
intro 9738
gen 9739
mp 116 802 9740
intro 9741
dne 9742
mp 9465 802 9743
intro 9744
gen 9745
mp 131 802 9746
intro 9747
dne 9748
intro 9749
intro 9750
gen 9751
gen 9752
gen 9753
gen 9754
mp 158 9459 9755
intro 9756
+ 364 112
+ 9758 1
= 9759 133
imp 9760 89
all 9761
imp 9762 89
+ 512 127
+ 9764 1
= 9765 9758
imp 9766 89
all 9767
imp 9768 89
+ 9758 8
= 9770 133
spec 9767 8 802
+ 9764 18
= 9773 1594
+ 3867 1
= 9773 9775
= 9773 1
+ 112 364
+ 5 9778
+ 1 9779
+ 475 113
+ 3867 1375
= 1 9782
= 9782 1
+ 9502 1594
+ 9504 9424
= 9786 1
+ 1 9778
+ 5 9788
spec 32 9778 4356
+ 364 1594
+ 5 9791
+ 512 9424
+ 17 9793
= 9794 25
= 9793 1
+ 1 9758
+ 5 9764
= 9798 8
spec 4192 112 4193
refl 9797
law 9801
subst 9799 9758 9778 9800 9802
+ 512 8
+ 5 1280
= 9804 9805
+ 519 8
+ 5 1295
= 9807 9808
all 9809
spec 34 364 802
spec 9810 1 9811
spec 9806 112 9812
subst 9796 9797 9788 9803 9813
refl 9792
law 9815
subst 9795 9791 9788 9814 9816
+ 9504 1
+ 17 1280
= 9818 9819
spec 3987 364 3988
spec 9820 1594 9821
subst 9787 9792 9789 9817 9822
subst 9787 9789 9780 9790 9823
+ 9502 113
+ 9504 1375
= 9826 9818
refl 9825
law 9828
subst 9827 113 1594 9075 9829
+ 1 1375
= 9782 9831
refl 9781
law 9833
subst 9832 475 9502 9612 9834
subst 9784 9825 9785 9830 9835
subst 9784 9785 9780 9824 9836
subst 9783 9781 9780 9837 9834
+ 9778 13
+ 127 512
+ 9840 4039
= 9841 1
+ 1 9502
+ 112 9843
+ 5 9504
+ 127 9845
= 9846 1
+ 112 9502
+ 1 9848
+ 127 9504
+ 5 9850
= 9851 8
+ 127 25
= 9853 9410
spec 4499 5 4500
spec 9854 364 9855
refl 9849
law 9857
subst 9852 9848 9779 9856 9858
spec 4509 9502 4510
subst 9847 9849 9780 9859 9860
+ 364 13
+ 112 9862
+ 512 4039
+ 127 9864
= 9865 128
= 9864 1
+ 1 475
+ 5 3867
= 9869 8
refl 9868
law 9871
subst 9870 475 9502 9612 9872
spec 9806 5 9812
subst 9867 9868 9843 9873 9874
refl 9863
law 9876
subst 9866 9862 9843 9875 9877
+ 9840 1
+ 127 1280
= 9879 9880
+ 475 1
= 9882 4496
all 9883
spec 23 112 802
spec 9884 364 9885
spec 9881 13 9886
subst 9842 9863 9844 9878 9887
subst 9842 9844 9780 9861 9888
+ 9778 8
+ 9840 18
= 9891 9879
refl 9890
law 9893
subst 9892 8 13 4298 9894
+ 1 18
= 9773 9896
refl 9770
law 9898
subst 9897 9758 9778 9800 9899
subst 9777 9890 9839 9895 9900
subst 9777 9839 9780 9889 9901
subst 9777 9780 9781 9838 9902
subst 9776 113 17 9493 9903
subst 9774 475 127 9483 9904
mp 9771 9772 9905
intro 9906
mp 9769 802 9907
intro 9908
gen 9909
mp 116 802 9910
intro 9911
dne 9912
mp 9763 802 9913
intro 9914
gen 9915
mp 131 802 9916
intro 9917
dne 9918
intro 9919
intro 9920
gen 9921
gen 9922
gen 9923
gen 9924
mp 145 9757 9925
intro 9926
= 4507 17
spec 8831 8 802
+ 364 18
= 9930 1
= 9930 13
= 1 1183
subst 9933 1375 112 802 1382
refl 112
law 9935
subst 5925 112 1375 9934 9936
+ 1 9424
+ 1183 5
= 1 9939
= 9939 1
+ 1591 5
= 9942 1
+ 5 2805
spec 32 127 4356
+ 17 475
= 9946 25
spec 4263 1 4264
refl 4508
law 9949
subst 9947 128 2805 9948 9950
+ 1591 1
+ 17 1268
= 9952 9953
spec 3987 127 3988
spec 9954 1 9955
subst 9943 4508 9944 9951 9956
subst 9943 9944 9938 9945 9957
= 9939 13
spec 4263 5 4264
refl 4815
law 9961
subst 9959 1375 9424 9960 9962
subst 9941 9433 9938 9958 9963
subst 9940 4815 9938 9964 9962
+ 127 13
+ 364 4039
= 9967 1
+ 5 1183
= 9969 8
refl 9831
law 9971
subst 9970 1375 9424 9960 9972
all 9806
spec 34 127 802
spec 9974 1 9975
spec 4498 5 9976
subst 9968 9831 9938 9973 9977
= 9930 1268
refl 4507
law 9980
subst 9979 8 13 4298 9981
subst 9931 9966 9938 9978 9982
subst 9931 9938 4815 9965 9983
subst 9932 1375 112 9937 9984
subst 9931 113 17 9493 9985
mp 9928 9929 9986
intro 9987
mp 8833 802 9988
intro 9989
gen 9990
mp 116 802 9991
intro 9992
dne 9993
mp 3521 802 9994
intro 9995
gen 9996
mp 116 802 9997
intro 9998
dne 9999
intro 10000
intro 10001
gen 10002
gen 10003
gen 10004
mp 126 9927 10005
intro 10006
= 6711 1
spec 106 0 802
= 6713 1
subst 10010 5 1 802 6717
mp 10008 10009 10011
intro 10012
intro 10013
gen 10014
gen 10015
mp 111 10007 10016
intro 10017
= 6738 193
spec 100 51 802
= 1 6
subst 10021 193 216 6757 9220
subst 6742 216 193 10022 6740
mp 10019 10020 10023
intro 10024
gen 10025
mp 103 10018 10026
intro 10027
spec 95 1 802
spec 3 1 802
mp 3 10029 10030
intro 10031
gen 10032
mp 98 10028 10033
intro 10034
= 6743 1
spec 90 0 802
mp 10036 10037 6747
intro 10038
gen 10039
mp 93 10035 10040
intro 10041
* 69 193
* 5 193
* 17 10044
= 10043 10045
imp 84 10046
all 10047
* 59 0
* 1 0
* 5 10050
= 10049 10051
ind 84
* 69 0
= 10054 1
* 5 0
* 17 0
= 10057 70
= 1 10056
mul0 1
law 10060
refl 10050
law 10062
subst 10059 10050 0 10061 10063
refl 10056
law 10065
subst 10058 0 10050 10064 10066
= 1 10057
mul0 5
law 10069
subst 10068 10056 0 10070 10066
subst 8274 10056 10051 10067 10071
mul0 59
law 10073
subst 10055 0 10051 10072 10074
mp 10052 10053 10075
* 348 6
= 10077 1
+ 82 69
* 348 5
+ 10080 348
= 10081 1
+ 83 69
+ 7434 348
= 10084 1
+ 59 5
* 17 10086
+ 69 17
* 112 10088
= 10089 238
* 17 6
= 1 10091
mulS 5 1
law 10093
refl 10044
law 10095
subst 10092 10044 10086 10094 10096
refl 10087
law 10098
subst 10090 10086 10044 10097 10099
= 1 10089
+ 69 1
* 112 10102
+ 7434 238
= 10103 10104
spec 4951 59 4952
spec 10105 5 10106
subst 10101 10087 10083 10107 10099
subst 10085 10087 10045 10100 10108
= 10081 6491
refl 10079
law 10111
subst 10110 82 83 802 10112
subst 10082 10083 10045 10109 10113
mulS 69 1
law 10115
subst 10078 10079 10045 10114 10116
intro 10117
gen 10118
mp 10048 10076 10119
gen 10120
gen 10121
mp 87 10042 10122
intro 10123
+ 112 17
* 10125 5
= 10126 1
* 1 18
* 5 10125
= 10129 1
+ 6094 64
+ 4723 4747
= 10132 1
+ 70 64
+ 148 4747
+ 148 1
= 10135 10136
spec 66 1 802
spec 65 5 10138
refl 10134
law 10140
subst 10137 64 59 10139 10141
+ 1 4747
= 10132 10143
spec 65 17 10138
refl 10131
law 10146
subst 10144 6094 70 10145 10147
subst 10133 10134 77 10142 10148
* 5 113
+ 4723 59
= 10150 10151
spec 73 17 4135
spec 10152 5 10153
subst 10130 10131 77 10149 10154
* 10125 1
* 1 10125
= 10156 10157
spec 66 18 802
spec 10158 1 10159
subst 10127 10128 77 10155 10160
gen 10161
gen 10162
gen 10163
mp 81 10124 10164
intro 10165
* 17 9244
* 17 193
+ 69 10168
= 10167 10169
imp 72 10170
all 10171
* 5 6743
+ 59 10056
= 10173 10174
ind 72
* 17 6711
= 10177 1
= 69 1
+ 59 0
+ 69 0
= 10181 10102
refl 10180
law 10183
subst 10182 0 10056 10071 10184
= 1 10181
add0 59
law 10187
subst 10186 10180 59 10188 10184
subst 10179 10180 10174 10185 10189
= 10177 70
refl 10173
law 10192
subst 10191 6743 1 6747 10193
subst 10178 59 10174 10190 10194
mp 10175 10176 10195
* 112 9258
= 10197 1
* 17 9
s 18
* 112 10200
= 10201 1
+ 68 17
* 112 18
+ 10204 112
= 10205 1
+ 71 17
+ 348 148
+ 10208 112
= 10209 1
+ 70 17
+ 69 10211
+ 148 112
+ 348 10213
+ 348 1
= 10214 10215
* 112 6
= 1 10217
mulS 17 1
law 10219
refl 10168
law 10221
subst 10218 10168 10211 10220 10222
refl 10212
law 10224
subst 10216 10211 10168 10223 10225
+ 10208 1
+ 348 10136
= 10227 10228
+ 4718 5
+ 10230 1
+ 4718 8
= 10231 10232
all 10233
spec 23 69 802
spec 10234 70 10235
spec 10229 17 10236
subst 10210 10212 10169 10226 10237
= 10205 1594
refl 10203
law 10240
subst 10239 68 71 802 10241
subst 10206 10207 10169 10238 10242
mulS 17 8
law 10244
subst 10202 10203 10169 10243 10245
= 10197 238
addS 5 1
law 10248
refl 10167
law 10250
subst 10247 9244 9 10249 10251
subst 10198 10199 10169 10246 10252
intro 10253
gen 10254
mp 10172 10196 10255
gen 10256
gen 10257
mp 75 10166 10258
intro 10259
= 10044 8300
imp 65 10261
all 10262
= 10050 48
ind 65
= 10056 1
* 0 5
= 1 10267
spec 49 1 802
refl 48
law 10270
subst 10268 48 0 10269 10271
subst 10266 0 48 10272 10061
mp 10264 10265 10273
= 10091 1
= 10088 1
+ 64 5
= 1 830
spec 62 1 802
spec 61 5 10279
refl 8300
law 10281
subst 10278 8300 10277 10280 10282
= 10088 42
refl 10086
law 10285
subst 10284 59 64 802 10286
subst 10276 10277 8300 10283 10287
subst 10275 10086 8300 10288 10094
intro 10289
gen 10290
mp 10263 10274 10291
gen 10292
mp 67 10260 10293
intro 10294
* 6 193
+ 10044 193
= 10296 10297
imp 61 10298
all 10299
+ 10050 0
= 8424 10301
ind 61
= 8428 1
+ 10056 0
= 1 10305
add0 10050
law 10307
refl 10301
law 10309
subst 10306 10301 10050 10308 10310
subst 8274 10050 10301 10311 10064
subst 10304 0 10301 10312 8432
mp 10302 10303 10313
* 168 6
= 10315 1
+ 6968 168
= 10317 1
+ 60 6
+ 69 5
+ 10320 168
= 10321 1
+ 60 5
s 10323
+ 10320 17
s 10325
= 10326 1
+ 10086 1
s 10328
+ 10088 5
s 10330
= 10331 1
+ 10086 193
+ 10088 6
= 10334 9246
refl 10333
law 10336
subst 10335 10086 10044 10097 10337
= 1 10334
addS 10086 1
law 10340
subst 10339 10333 10329 10341 10337
subst 10332 10333 10297 10338 10342
= 10326 193
+ 10320 1
+ 10102 5
= 10345 10346
+ 445 1
+ 10215 5
= 10348 10349
all 10350
spec 29 59 802
spec 10351 1 10352
spec 10347 5 10353
refl 10324
law 10355
subst 10344 10323 10328 10354 10356
subst 10327 10329 10297 10343 10357
addS 60 5
law 10359
subst 10322 10324 10297 10358 10360
= 10317 9250
subst 10362 58 60 802 8547
subst 10318 10319 10297 10361 10363
mulS 6 1
law 10365
subst 10316 8545 10297 10364 10366
intro 10367
gen 10368
mp 10300 10314 10369
gen 10370
mp 63 10295 10371
intro 10372
* 51 193
= 10374 193
imp 56 10375
all 10376
* 51 0
= 10378 0
ind 56
mul0 51
law 10381
mp 10379 10380 10382
* 51 6
= 10384 1
+ 55 51
+ 866 51
= 10387 1
+ 55 0
s 10389
+ 866 0
s 10391
= 10392 1
s 55
= 867 193
refl 10394
law 10396
subst 10395 55 1 802 10397
= 10392 193
add0 55
law 10400
refl 10390
law 10402
subst 10399 10389 55 10401 10403
subst 10393 10394 193 10398 10404
addS 55 0
law 10406
subst 10388 10390 193 10405 10407
mulS 51 1
law 10409
subst 10385 10386 193 10408 10410
intro 10411
gen 10412
mp 10377 10383 10413
mp 57 10373 10414
intro 10415
= 4081 1
+ 10050 1
+ 10056 5
= 10419 1
= 10419 13
refl 10418
law 10422
subst 10421 10050 0 10061 10423
subst 10420 2 1 10030 10424
mulS 1 0
law 10426
subst 10417 10418 1 10425 10427
gen 10428
mp 54 10416 10429
intro 10430
* 0 193
= 10432 0
imp 49 10433
all 10434
* 0 0
= 10436 0
ind 49
mul0 0
law 10439
mp 10437 10438 10440
* 0 6
= 10442 1
+ 48 0
+ 10267 0
= 10445 1
add0 48
law 10447
subst 10446 48 0 802 10448
mulS 0 1
law 10450
subst 10443 10444 0 10449 10451
intro 10452
gen 10453
mp 10435 10441 10454
mp 50 10431 10455
intro 10456
= 113 25
imp 10458 2802
= 128 8
= 127 5
imp 10460 10461
all 10462
spec 40 17 802
spec 10463 5 10464
spec 10459 1 10465
= 135 1
= 9306 1
spec 14 5 6739
subst 10468 13 8 10469 802
subst 10467 42 8 10470 9342
mp 36 10466 10471
intro 10472
gen 10473
gen 10474
gen 10475
mp 47 10457 10476
intro 10477
+ 17 193
= 10479 9244
imp 10480 37
imp 38 10481
all 10482
= 6711 6743
imp 10484 104
ind 38
subst 10010 6743 1 6747 802
subst 2316 6711 1 10487 9263
intro 10488
mp 10485 10486 10489
= 9301 9
inj 25 8
law 10492
+ 112 6
= 10494 1
subst 10495 9244 9 10249 802
= 1 10494
addS 17 1
law 10498
refl 10479
law 10500
subst 10497 10479 9301 10499 10501
subst 9304 10479 9 10496 10502
mp 10491 10493 10503
mp 36 802 10504
intro 10505
intro 10506
gen 10507
mp 10483 10490 10508
gen 10509
gen 10510
mp 41 10478 10511
intro 10512
+ 112 18
= 10514 1
+ 10125 5
= 10516 1
+ 4039 1
+ 17 112
+ 10519 1
= 10520 4793
spec 3987 17 3988
spec 10521 1 10522
= 10516 13
spec 1595 5 1596
refl 19
law 10526
subst 10524 18 4039 10525 10527
subst 10517 10518 31 10523 10528
= 1 10516
+ 10125 1
= 10531 4792
spec 4817 5 4818
spec 10532 1 10533
subst 10530 19 20 10534 10527
subst 10515 19 31 10529 10535
gen 10536
gen 10537
gen 10538
mp 35 10513 10539
intro 10540
+ 17 13
+ 135 17
= 1 10543
spec 4817 1 4818
spec 3986 5 10545
refl 26
law 10547
subst 10544 26 10542 10546 10548
= 10514 113
refl 20
law 10551
subst 10550 8 13 4298 10552
subst 10515 10542 26 10549 10553
subst 10517 20 26 10554 10534
gen 10555
gen 10556
gen 10557
mp 30 10541 10558
intro 10559
+ 18 193
+ 17 9244
= 10561 10562
imp 21 10563
all 10564
+ 8 0
+ 5 6743
= 10566 10567
ind 21
+ 18 0
= 10570 1
= 18 25
= 1 6711
refl 6743
law 10574
subst 10573 6743 1 6747 10575
refl 8
law 10577
subst 10572 1 6743 10576 10578
add0 8
law 10580
subst 10571 8 10567 10579 10581
mp 10568 10569 10582
+ 10125 6
= 10584 1
s 19
s 10516
= 10587 1
s 20
s 10514
= 10590 1
+ 17 9
+ 112 10200
= 10593 113
= 1 9258
subst 10595 9244 9 10249 9274
refl 10592
law 10597
subst 10594 9 9244 10596 10598
= 1 10593
addS 17 8
law 10601
subst 10600 10592 10589 10602 10598
subst 10591 10592 10562 10599 10603
= 10587 193
refl 10586
law 10606
subst 10605 19 20 802 10607
subst 10588 10589 10562 10604 10608
addS 18 1
law 10610
subst 10585 10586 10562 10609 10611
intro 10612
gen 10613
mp 10565 10583 10614
gen 10615
gen 10616
mp 24 10560 10617
intro 10618
= 9244 6681
imp 14 10620
all 10621
= 6743 2
ind 14
+ 0 5
= 1 10625
refl 2
law 10627
subst 10626 2 1 10030 10628
subst 10008 1 2 10629 6747
mp 10623 10624 10630
= 10200 1
s 13
= 1 6684
spec 11 1 802
spec 10 5 10635
subst 10634 6681 10633 10636 6759
= 10200 193
refl 9
law 10639
subst 10638 8 13 802 10640
subst 10632 10633 6681 10637 10641
subst 9259 9 6681 10642 10249
intro 10643
gen 10644
mp 10622 10631 10645
gen 10646
mp 16 10619 10647
intro 10648
+ 6 193
s 9244
= 10650 10651
imp 10 10652
all 10653
+ 193 0
= 10655 6744
ind 10
+ 6 0
= 10658 1
subst 9203 1 6743 10576 9220
add0 193
law 10661
subst 10659 193 6744 10660 10662
mp 10656 10657 10663
+ 168 6
= 10665 1
s 7
s 6687
= 10668 1
s 9
s 10200
= 10671 193
refl 10670
law 10673
subst 10672 9 9244 10596 10674
= 10668 193
refl 10667
law 10677
subst 10676 7 9 802 10678
subst 10669 10670 10651 10675 10679
addS 6 1
law 10681
subst 10666 10667 10651 10680 10682
intro 10683
gen 10684
mp 10654 10664 10685
gen 10686
mp 12 10649 10687
intro 10688
+ 0 193
= 10690 193
imp 3 10691
all 10692
+ 0 0
= 10694 0
ind 3
add0 0
law 10697
mp 10695 10696 10698
+ 0 6
= 10700 1
s 2
s 10625
= 10703 193
refl 10702
law 10705
subst 10704 2 1 802 10706
addS 0 1
law 10708
subst 10701 10702 193 10707 10709
intro 10710
gen 10711
mp 10693 10699 10712
mp 4 10689 10713"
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
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → ((((((n3 = 0) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)))) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)))) → (((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n3) → False)) → False))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n2)) ∧ ((((n3 = 0) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0)))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → ((∃ n5 : Nat, ((n4 + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))))) → False)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n5)) → ((∃ n6 : Nat, ((n5 + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + (Nat.succ 0))))) → False)))) → ((∃ n5 : Nat, ((n4 + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))))) → (∃ n5 : Nat, ((n4 + n5) = n3)))))))))))) :=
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
