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
imp 430 10
= 393 31
imp 432 10
all 433
imp 434 10
s 2
= 6 436
imp 437 10
= 393 6
imp 439 10
all 440
imp 441 10
imp 438 442
imp 435 443
imp 443 435
imp 445 10
imp 444 446
imp 447 10
all 448
all 449
imp 450 10
imp 431 451
imp 452 10
= 6 198
= 2 14
imp 454 455
= 200 14
imp 457 10
all 458
imp 459 10
* 14 2
+ 461 6
= 462 0
imp 463 10
all 464
imp 465 10
imp 466 10
imp 375 467
imp 468 10
imp 460 469
imp 470 10
imp 456 471
imp 472 10
= 3 14
imp 474 10
all 475
imp 476 10
imp 477 455
imp 473 478
all 479
all 480
all 481
imp 454 281
= 462 14
imp 484 10
all 485
imp 486 10
imp 487 10
imp 375 488
imp 489 10
imp 460 490
imp 491 10
imp 483 492
imp 493 10
imp 460 413
imp 494 495
all 496
all 497
+ 14 6
= 2 499
imp 454 500
+ 0 14
= 462 502
imp 503 10
all 504
imp 505 10
imp 506 10
imp 375 507
imp 508 10
imp 460 509
imp 510 10
imp 501 511
imp 512 10
imp 513 478
all 514
all 515
all 516
imp 517 10
imp 498 518
imp 519 10
imp 520 10
imp 482 521
imp 522 10
imp 523 10
imp 453 524
imp 525 10
= 0 198
imp 527 244
= 200 4
imp 529 10
all 530
imp 531 10
* 4 2
+ 533 0
= 534 222
imp 535 10
all 536
imp 537 10
imp 538 10
imp 320 539
imp 540 10
imp 532 541
imp 542 10
imp 528 543
imp 544 10
+ 222 4
= 6 546
imp 527 547
= 25 4
imp 549 10
all 550
imp 551 10
+ 533 14
+ 26 222
= 553 554
imp 555 10
all 556
imp 557 10
imp 558 10
imp 552 559
imp 560 10
imp 532 561
imp 562 10
imp 548 563
imp 564 10
+ 222 14
= 2 566
imp 527 567
= 32 4
imp 569 10
all 570
imp 571 10
+ 533 6
+ 26 0
= 573 574
imp 575 10
all 576
imp 577 10
imp 578 10
imp 572 579
imp 580 10
imp 532 581
imp 582 10
imp 568 583
imp 584 10
imp 585 249
imp 565 586
imp 545 587
all 588
all 589
all 590
all 591
all 592
all 593
= 284 26
imp 595 10
all 596
imp 597 10
+ 4 0
= 599 222
+ 0 6
= 601 14
= 222 198
+ 14 4
= 2 604
imp 603 605
= 200 26
imp 607 10
all 608
imp 609 10
= 32 26
imp 611 10
all 612
imp 613 10
* 26 2
+ 615 6
+ 0 222
= 616 617
imp 618 10
all 619
imp 620 10
imp 621 10
imp 614 622
imp 623 10
imp 610 624
imp 625 10
imp 606 626
imp 627 10
imp 628 281
imp 602 629
imp 600 630
imp 598 631
imp 85 632
all 633
all 634
all 635
all 636
all 637
all 638
imp 639 10
imp 594 640
imp 641 10
imp 642 10
imp 526 643
imp 644 10"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
= 25 6
imp 722 89
all 723
imp 724 89
imp 200 113
imp 725 726
imp 726 725
imp 728 89
imp 727 729
imp 730 89
all 731
all 732
= 670 369
imp 734 89
all 735
imp 736 89
* 132 117
+ 738 17
= 739 369
imp 740 89
imp 737 741
imp 742 89
= 7 369
imp 744 89
all 745
imp 746 89
* 132 5
+ 748 1
= 749 369
imp 750 89
imp 747 751
imp 752 89
= 117 5
= 17 1
imp 755 89
imp 754 756
imp 757 89
imp 753 758
imp 743 759
all 760
all 761
all 762
all 763
all 764
all 765
= 17 0
= 5 117
imp 767 768
= 174 117
imp 770 89
all 771
imp 772 89
+ 243 17
= 774 132
imp 775 89
all 776
imp 777 89
imp 778 89
imp 773 779
imp 780 89
imp 498 781
imp 782 89
imp 769 783
imp 784 89
= 1 117
imp 767 786
+ 243 5
= 788 132
imp 789 89
all 790
imp 791 89
imp 792 89
imp 428 793
imp 794 89
imp 498 795
imp 796 89
imp 787 797
imp 798 89
imp 799 109
imp 785 800
all 801
all 802
all 803
all 804
= 70 5
imp 806 89
all 807
imp 808 89
imp 197 113
imp 809 810
all 811
all 812
= 8 0
imp 814 89
all 815
imp 816 89
imp 817 196
all 818
= 243 18
imp 820 89
all 821
imp 822 89
= 243 5
imp 824 89
all 825
imp 826 89
imp 823 827
imp 247 828
all 829
all 830
all 831
imp 823 247
imp 827 833
all 834
all 835
all 836
+ 17 153
+ 0 243
= 838 839
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 846 809
all 847
all 848
+ 17 132
* 369 5
+ 850 851
+ 17 117
* 369 1
+ 853 854
= 852 855
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
+ 132 851
+ 117 854
= 863 864
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 862 871
all 872
all 873
all 874
all 875
+ 117 748
* 132 1
+ 17 878
= 877 879
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
+ 17 748
+ 117 878
= 887 888
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 886 895
all 896
all 897
all 898
imp 871 862
all 900
all 901
all 902
all 903
imp 809 846
all 905
all 906
+ 117 17
+ 908 878
= 877 909
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 827
imp 827 916
imp 918 89
imp 917 919
imp 920 89
all 921
all 922
all 923
+ 853 1
= 925 5
imp 926 89
all 927
imp 928 89
imp 191 929
imp 886 930
all 931
all 932
all 933
+ 5 117
= 174 935
imp 936 89
all 937
imp 938 89
imp 939 113
imp 886 940
all 941
all 942
all 943
imp 428 109
imp 773 945
imp 886 946
all 947
all 948
all 949
+ 117 851
+ 17 854
= 951 952
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
= 863 952
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 959 966
imp 871 967
all 968
all 969
all 970
all 971
+ 69 1
= 973 117
imp 974 89
imp 428 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 234 983
all 984
all 985
= 5 0
imp 767 987
= 7 132
imp 989 89
all 990
imp 991 89
+ 353 1
= 993 132
imp 994 89
imp 992 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 498 1000
imp 1001 89
imp 988 1002
imp 1003 89
imp 977 1004
all 1005
all 1006
all 1007
all 1008
imp 987 196
imp 230 980
imp 1011 89
imp 1010 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
all 1017
all 1018
imp 799 977
imp 1004 1020
imp 498 1021
all 1022
all 1023
all 1024
all 1025
imp 799 974
imp 1004 1027
all 1028
all 1029
all 1030
all 1031
= 1 17
imp 987 1033
+ 70 5
= 1035 117
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 384 1040
imp 1041 89
imp 230 1042
imp 1043 89
imp 1034 1044
imp 1045 89
+ 132 243
= 838 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1046 1054
all 1055
all 1056
all 1057
+ 17 243
= 838 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
all 1066
all 1067
* 0 5
+ 117 1069
+ 17 48
= 1070 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1078 109
imp 109 1078
imp 1080 89
imp 1079 1081
imp 1082 89
all 1083
all 1084
= 132 0
imp 1086 768
= 221 369
imp 1088 89
all 1089
imp 1090 89
+ 854 17
= 1092 132
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 516 1097
imp 1098 89
imp 1091 1099
imp 1100 89
imp 1087 1101
imp 1102 89
imp 1086 1033
+ 854 5
= 1105 117
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 747 1110
imp 1111 89
imp 1091 1112
imp 1113 89
imp 1104 1114
imp 1115 89
* 517 5
+ 369 1117
* 517 1
+ 132 1119
= 1118 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 109
imp 109 1127
imp 1129 89
imp 1128 1130
imp 1131 89
imp 1116 1132
imp 1103 1133
all 1134
all 1135
all 1136
all 1137
all 1138
imp 977 799
all 1140
all 1141
all 1142
all 1143
s 140
+ 1145 1
= 1146 18
imp 1147 89
all 1148
imp 1149 89
= 670 17
imp 1151 89
all 1152
imp 1153 89
imp 1150 1154
all 1155
all 1156
all 1157
= 117 0
= 17 132
imp 1159 1160
= 670 132
imp 1162 89
all 1163
imp 1164 89
+ 878 117
= 1166 369
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1165 1171
imp 1172 89
imp 364 1173
imp 1174 89
imp 1161 1175
imp 1176 89
+ 369 132
= 5 1178
imp 1159 1179
= 174 132
imp 1181 89
all 1182
imp 1183 89
+ 878 17
+ 517 369
= 1185 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 364 1193
imp 1194 89
imp 1180 1195
imp 1196 89
+ 369 17
= 1 1198
imp 1159 1199
+ 878 5
+ 517 117
= 1201 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 992 1207
imp 1208 89
imp 364 1209
imp 1210 89
imp 1200 1211
imp 1212 89
imp 1213 109
imp 1197 1214
imp 1177 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 670 517
imp 1223 89
all 1224
imp 1225 89
+ 568 1
= 1227 517
imp 1228 89
all 1229
imp 1230 89
+ 132 117
= 1232 369
= 140 17
= 369 0
= 1 850
imp 1235 1236
= 221 517
imp 1238 89
all 1239
imp 1240 89
= 7 517
imp 1242 89
all 1243
imp 1244 89
+ 1119 5
+ 117 369
= 1246 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1245 1252
imp 1253 89
imp 1241 1254
imp 1255 89
imp 1237 1256
imp 1257 89
= 1 5
imp 1258 1259
imp 1234 1260
imp 1233 1261
imp 1231 1262
imp 1226 1263
all 1264
all 1265
all 1266
all 1267
all 1268
all 1269
imp 1270 89
imp 1222 1271
imp 1272 89
v n13
* 288 1274
s 1275
= 174 1276
imp 1277 89
all 1278
imp 1279 89
v n14
* 1 1276
+ 1282 17
= 1281 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1280 1288
imp 1289 89
v n11
* 288 1291
s 1292
= 7 1293
imp 1294 89
all 1295
imp 1296 89
v n12
* 1 1293
+ 1299 5
= 1298 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1297 1305
imp 1306 89
+ 5 17
s 1308
+ 1309 1
s 288
* 1311 1291
s 1312
= 1310 1313
imp 1314 89
all 1315
imp 1316 89
* 1 1313
+ 1318 1308
= 1298 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1317 1324
imp 1325 89
imp 1307 1326
imp 1290 1327
imp 1226 1328
all 1329
all 1330
all 1331
v n9
* 288 1333
s 1334
= 174 1335
imp 1336 89
all 1337
imp 1338 89
v n10
* 1 1335
+ 1341 17
= 1340 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1339 1347
imp 1348 89
* 288 524
s 1350
= 7 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 5
= 695 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
* 1311 524
s 1365
= 1310 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 1308
= 695 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
imp 1364 1379
imp 1349 1380
imp 1226 1381
all 1382
all 1383
all 1384
* 51 695
s 1386
= 221 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 0
= 1333 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
* 51 132
s 1401
= 221 1402
imp 1403 89
all 1404
imp 1405 89
* 1 1402
+ 1407 0
= 369 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1406 1413
imp 1414 89
= 7 1335
imp 1416 89
all 1417
imp 1418 89
+ 1341 5
= 1340 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1419 1425
imp 1426 89
+ 1 117
= 5 1428
imp 1160 1429
imp 1160 89
imp 1431 109
imp 1432 89
imp 1430 1433
imp 1434 89
imp 1427 1435
imp 1290 1436
imp 1226 1437
all 1438
all 1439
all 1440
= 118 517
imp 1442 89
all 1443
imp 1444 89
= 174 1351
imp 1446 89
all 1447
imp 1448 89
+ 1356 17
= 695 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1449 1455
imp 1456 89
= 118 369
imp 1458 89
all 1459
imp 1460 89
imp 1461 1259
= 1227 117
imp 1463 89
all 1464
imp 1465 89
= 1 935
imp 1466 1467
imp 1468 89
imp 1462 1469
imp 1470 89
imp 1307 1471
imp 1457 1472
imp 1445 1473
all 1474
all 1475
all 1476
imp 1441 1477
imp 1415 1478
imp 1400 1479
imp 1385 1480
imp 1332 1481
all 1482
all 1483
all 1484
all 1485
all 1486
all 1487
all 1488
all 1489
all 1490
all 1491
all 1492
= 7 389
imp 1494 89
all 1495
imp 1496 89
* 1 389
+ 1498 5
= 517 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
* 1311 369
s 1507
= 1310 1508
imp 1509 89
all 1510
imp 1511 89
* 1 1508
+ 1513 1308
= 517 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1512 1519
imp 1520 89
imp 1506 1521
imp 1457 1522
imp 1165 1523
all 1524
all 1525
all 1526
* 51 17
s 1528
= 221 1529
imp 1530 89
all 1531
imp 1532 89
* 1 1529
+ 1534 0
= 117 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
* 6 369
s 1543
= 221 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 0
= 517 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
imp 384 1557
all 1558
= 369 648
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 646 1564
imp 1565 89
imp 1566 196
imp 380 1567
all 1568
all 1569
imp 1559 1570
imp 1542 1571
imp 1527 1572
all 1573
all 1574
all 1575
all 1576
all 1577
imp 1578 89
imp 1493 1579
imp 1580 89
imp 1581 89
imp 721 1582
imp 1583 89
imp 733 89
imp 1584 1585
imp 1586 89
imp 1154 1033
imp 1046 1588
all 1589
all 1590
all 1591
imp 987 1259
= 1035 17
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 384 1598
imp 1599 89
imp 230 1600
imp 1601 89
imp 1593 1602
imp 1603 89
imp 230 196
imp 1604 1605
all 1606
all 1607
= 1 18
imp 987 1609
= 1035 908
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 384 1615
imp 1616 89
imp 230 1617
imp 1618 89
imp 1610 1619
imp 1620 89
imp 1621 1588
all 1622
all 1623
all 1624
imp 1625 89
imp 1608 1626
imp 1627 89
imp 1628 89
imp 1592 1629
imp 1630 89
imp 1631 89
imp 1587 1632
imp 1633 89
hyp
mp 721 1635 1635
= 174 1366
imp 1637 89
all 1638
imp 1639 89
+ 1371 17
= 695 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
= 7 1313
imp 1649 89
all 1650
imp 1651 89
+ 1318 5
= 1298 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 737 1259
= 1227 288
imp 1662 89
all 1663
imp 1664 89
imp 1665 1467
imp 1666 89
imp 1661 1667
imp 1668 89
imp 1660 1669
imp 1648 1670
imp 1226 1671
all 1672
all 1673
imp 1476 1674
all 1675
= 2 369
imp 1677 89
all 1678
imp 1679 89
* 51 517
s 1681
= 174 1682
imp 1683 89
all 1684
imp 1685 89
* 1 1682
+ 1687 17
= 524 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1686 1693
imp 1694 89
* 51 1340
s 1696
= 7 1697
imp 1698 89
all 1699
imp 1700 89
* 1 1697
+ 1702 5
= 1291 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1701 1708
imp 1709 89
= 2 132
imp 1711 89
all 1712
imp 1713 89
imp 1714 1259
= 567 0
imp 1716 89
all 1717
imp 1718 89
= 1 1308
imp 1719 1720
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1710 1724
imp 1695 1725
imp 1680 1726
all 1727
all 1728
ind 1476
refl 5
law 1731
subst 1033 5 0 1635 1732
subst 109 0 5 1733 1635
intro 1734
mp 1715 1635 1735
= 567 132
imp 1737 89
all 1738
imp 1739 89
spec 186 117 1635
= 1227 0
imp 1742 89
all 1743
imp 1744 89
= 1227 5
imp 1746 89
all 1747
imp 1748 89
imp 102 1749
imp 1745 1750
s 517
+ 1752 1
= 1753 17
imp 1754 89
all 1755
imp 1756 89
= 1753 5
imp 1758 89
all 1759
imp 1760 89
imp 113 1761
imp 1757 1762
all 1763
spec 130 288 1635
spec 1764 0 1765
spec 1751 117 1766
mp 1719 1767 1635
spec 102 117 1635
mp 1714 1768 1769
mp 1740 1741 1770
intro 1771
dne 1772
intro 1773
mp 1721 1736 1774
intro 1775
intro 1776
= 221 1697
imp 1778 89
all 1779
imp 1780 89
+ 1702 0
= 1291 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
* 51 1291
s 1790
= 174 1791
imp 1792 89
all 1793
imp 1794 89
* 1 1791
+ 1796 17
= 1298 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1795 1802
imp 1803 89
= 7 1791
imp 1805 89
all 1806
imp 1807 89
+ 1796 5
= 1298 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 109
imp 1804 1817
* 51 1298
s 1819
= 174 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 17
= 1274 1826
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
= 1274 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 109
imp 1833 1846
all 1847
= 7 1276
imp 1849 89
all 1850
imp 1851 89
+ 1282 5
= 1281 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1852 1858
imp 1859 89
imp 1860 109
imp 1290 1861
all 1862
all 1863
v n15
= 1865 467
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 465 1870
imp 1871 89
= 1865 622
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 621 1877
imp 1878 89
imp 1879 109
imp 1872 1880
all 1881
all 1882
all 1883
spec 635 1340 1635
spec 1884 1333 1885
spec 1864 0 1886
spec 1848 1 1887
spec 1818 0 1888
mp 1710 1889 1635
mp 1789 1890 1635
mp 196 1777 1891
intro 1892
= 221 1682
imp 1894 89
all 1895
imp 1896 89
+ 1687 0
= 524 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
* 51 524
s 1906
= 670 1907
imp 1908 89
all 1909
imp 1910 89
* 1 1907
+ 1912 117
= 695 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
= 7 1907
imp 1921 89
all 1922
imp 1923 89
+ 1912 5
= 695 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1924 1930
imp 1931 89
imp 1932 755
imp 1920 1933
= 174 1387
imp 1935 89
all 1936
imp 1937 89
+ 1392 17
= 1333 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
= 7 1387
imp 1947 89
all 1948
imp 1949 89
+ 1392 5
= 1333 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
imp 1958 109
imp 1946 1959
all 1960
imp 1427 109
imp 1349 1962
all 1963
all 1964
= 1291 467
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 465 1970
imp 1971 89
= 1291 622
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 621 1977
imp 1978 89
imp 1979 109
imp 1972 1980
all 1981
all 1982
all 1983
spec 635 517 1635
spec 1984 369 1985
spec 1965 0 1986
spec 1961 5 1987
spec 1934 0 1988
mp 1695 1989 1635
mp 1905 1990 1635
mp 987 1893 1991
intro 1992
intro 1993
intro 1994
gen 1995
gen 1996
mp 1729 1730 1997
* 566 1281
s 1999
= 7 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 5
= 1865 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
imp 2013 89
all 2014
* 173 1865
s 2016
= 7 2017
imp 2018 89
all 2019
imp 2020 89
v n16
* 1 2017
+ 2023 5
= 2022 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 2021 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
v n17
= 2035 323
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 312 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
all 2045
spec 340 1274 1635
spec 2046 1298 2047
spec 2034 17 2048
= 567 517
imp 2050 89
all 2051
imp 2052 89
= 5 17
imp 2053 2054
= 1753 566
imp 2056 89
all 2057
imp 2058 89
= 5 850
imp 2059 2060
imp 2061 89
imp 2055 2062
imp 2063 89
* 568 1291
s 2065
= 7 2066
imp 2067 89
all 2068
imp 2069 89
* 1 2066
+ 2071 5
= 1298 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2070 2077
imp 2078 89
imp 2079 89
all 2080
* 173 1298
s 2082
= 7 2083
imp 2084 89
all 2085
imp 2086 89
* 1 2083
+ 2088 5
= 1274 2089
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 2087 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
= 1281 323
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 312 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
all 2109
spec 340 1340 1635
spec 2110 1333 2111
spec 2099 117 2112
= 1227 524
imp 2114 89
all 2115
imp 2116 89
= 17 117
imp 2117 2118
s 524
+ 2120 1
= 2121 568
imp 2122 89
all 2123
imp 2124 89
= 17 1247
imp 2125 2126
imp 2127 89
imp 2119 2128
imp 2129 89
* 1752 1281
s 2131
= 7 2132
imp 2133 89
all 2134
imp 2135 89
* 1 2132
+ 2137 5
= 1865 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 2136 2143
imp 2144 89
imp 2145 89
all 2146
spec 2034 132 2048
= 1753 695
imp 2149 89
all 2150
imp 2151 89
= 117 132
imp 2152 2153
s 695
+ 2155 1
= 2156 1752
imp 2157 89
all 2158
imp 2159 89
+ 132 517
= 117 2161
imp 2160 2162
imp 2163 89
imp 2154 2164
imp 2165 89
* 2120 1291
s 2167
= 7 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 5
= 1298 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
imp 2181 89
all 2182
spec 2099 369 2112
= 2121 1333
imp 2185 89
all 2186
imp 2187 89
= 132 369
imp 2188 2189
s 1333
+ 2191 1
= 2192 2120
imp 2193 89
all 2194
imp 2195 89
+ 369 524
= 132 2197
imp 2196 2198
imp 2199 89
imp 2190 2200
imp 2201 89
+ 524 1
= 2203 1333
imp 2204 89
all 2205
imp 2206 89
imp 2207 109
= 2192 524
imp 2209 89
all 2210
imp 2211 89
+ 1 524
= 5 2213
imp 2212 2214
imp 2215 89
imp 2208 2216
imp 2217 89
= 517 695
+ 17 524
= 117 2220
imp 2219 2221
imp 2219 89
= 117 17
imp 2223 2224
imp 2225 89
imp 2222 2226
imp 2227 89
= 369 42
= 132 935
= 1 517
= 1 369
refl 132
law 2233
subst 2232 132 935 1635 2234
= 850 1
refl 369
law 2237
subst 2231 369 42 1635 2238
+ 1 132
= 2240 935
subst 1033 5 1 1635 1732
= 8 935
= 1 132
refl 117
law 2245
subst 2244 117 17 1635 2246
refl 42
law 2248
subst 2243 17 117 2247 2249
subst 2241 1 5 2242 2250
subst 2236 42 369 2239 2251
subst 2231 935 132 2235 2252
intro 2253
= 2156 5
imp 2255 89
all 2256
imp 2257 89
= 524 1
imp 2259 89
imp 2258 2260
spec 194 517 1635
spec 2261 695 2262
mp 2188 2263 1635
mp 2223 1635 2264
mp 2224 2254 2265
intro 2266
= 2203 2120
imp 2268 89
all 2269
imp 2270 89
+ 695 1
= 2272 2155
imp 2273 89
all 2274
imp 2275 89
= 2272 5
imp 2277 89
all 2278
imp 2279 89
imp 2258 2280
imp 2276 2281
+ 1333 1
= 2283 17
imp 2284 89
all 2285
imp 2286 89
= 2283 5
imp 2288 89
all 2289
imp 2290 89
imp 113 2291
imp 2287 2292
all 2293
spec 130 517 1635
spec 2294 1752 2295
spec 2282 695 2296
spec 107 517 1635
mp 2271 2297 2298
mp 2188 2299 1635
mp 2207 1635 2300
mp 109 2267 2301
intro 2302
mp 2190 1635 2303
+ 517 695
= 1 2305
+ 1 695
= 850 2307
+ 935 695
= 2240 2309
subst 1033 5 2213 1635 1732
+ 5 695
+ 2312 1
= 2313 2309
+ 2312 117
= 2315 1
+ 1 2220
+ 42 524
= 1 2309
+ 935 1
+ 5 118
= 2320 2321
spec 23 1 1635
spec 22 17 2323
spec 2322 524 2324
refl 2318
law 2326
subst 2319 2318 2317 2325 2327
+ 524 17
+ 1 2329
+ 695 117
+ 5 2331
= 2332 8
= 2272 2307
spec 15 524 1635
spec 2334 17 2335
refl 2330
law 2337
subst 2333 2329 2220 2336 2338
+ 5 2272
= 2313 2340
spec 22 524 2323
spec 2341 17 2342
subst 2316 2330 2317 2339 2343
subst 2316 2317 2318 2328 2344
subst 2314 17 117 2247 2345
subst 2310 2213 5 2311 2346
subst 2308 42 369 2239 2347
subst 2306 935 132 2235 2348
intro 2349
mp 2223 1635 1635
mp 2224 2350 2351
intro 2352
= 695 517
imp 2354 89
= 2283 524
imp 2356 89
all 2357
imp 2358 89
+ 1340 1
= 2360 5
imp 2361 89
all 2362
imp 2363 89
= 1333 1
imp 2365 89
s 1340
+ 2367 1
= 2368 5
imp 2369 89
all 2370
imp 2371 89
imp 2366 2372
imp 2364 2373
spec 215 695 1635
spec 2374 517 2375
= 2368 6
imp 2377 89
all 2378
imp 2379 89
imp 2380 2364
spec 257 695 1635
spec 2381 517 2382
mp 2196 2383 1635
mp 2359 2376 2384
= 1 1333
refl 695
law 2387
subst 2386 695 517 1635 2388
mp 2219 1635 2389
intro 2390
mp 2355 2385 2391
mp 2212 1635 2392
mp 2214 2353 2393
mp 2198 1635 2394
intro 2395
= 8 2309
subst 2244 117 2220 1635 2246
subst 2397 2220 117 2398 2328
subst 2310 1 5 2242 2399
subst 2308 42 369 2239 2400
subst 2306 935 132 2235 2401
intro 2402
mp 2219 1635 1635
mp 2221 2403 2404
intro 2405
imp 2259 2280
spec 115 517 1635
spec 2407 695 2408
mp 2219 2409 1635
mp 2207 1635 2410
mp 109 2406 2411
mp 2198 1635 2412
intro 2413
mp 2223 2396 2414
intro 2415
dne 2416
intro 2417
mp 2199 2304 2418
intro 2419
intro 2420
s 850
+ 2422 1
s 2120
* 2424 1865
s 2425
= 2423 2426
imp 2427 89
all 2428
imp 2429 89
* 1 2426
+ 2431 850
= 2022 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2430 2437
imp 2438 89
= 1227 2426
imp 2440 89
all 2441
imp 2442 89
+ 2431 369
= 2022 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
s 2155
* 2452 2022
s 2453
= 1753 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 517
= 2035 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
= 7 2454
imp 2468 89
all 2469
imp 2470 89
+ 2459 5
= 2035 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2471 2477
imp 2478 89
= 369 1
imp 2479 2480
imp 2467 2481
s 2191
* 2483 2035
s 2484
= 174 2485
imp 2486 89
all 2487
imp 2488 89
v n18
* 1 2485
+ 2491 17
= 2490 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2489 2497
imp 2498 89
= 7 2485
imp 2500 89
all 2501
imp 2502 89
+ 2491 5
= 2490 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 2511 109
imp 2499 2512
all 2513
* 288 2490
s 2515
= 174 2516
imp 2517 89
all 2518
imp 2519 89
v n19
* 1 2516
+ 2522 17
= 2521 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2520 2528
imp 2529 89
= 7 2516
imp 2531 89
all 2532
imp 2533 89
+ 2522 5
= 2521 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 109
imp 2530 2543
all 2544
all 2545
v n20
= 2547 467
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 465 2552
imp 2553 89
= 2547 622
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 621 2559
imp 2560 89
imp 2561 109
imp 2554 2562
all 2563
all 2564
all 2565
spec 635 1865 1635
spec 2566 1281 2567
spec 2546 1752 2568
spec 2514 132 2569
spec 2482 935 2570
mp 2451 2571 1635
* 2120 1865
s 2573
= 174 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 17
= 2022 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
* 2120 2035
s 2588
= 567 2589
imp 2590 89
all 2591
imp 2592 89
* 1 2589
+ 2594 132
= 2490 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2593 2600
imp 2601 89
= 2121 1340
imp 2603 89
all 2604
imp 2605 89
= 2156 1291
imp 2607 89
all 2608
imp 2609 89
* 2155 2490
s 2611
= 1227 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 369
= 2521 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
* 2155 2022
s 2626
= 7 2627
imp 2628 89
all 2629
imp 2630 89
* 1 2627
+ 2632 5
= 2035 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
+ 5 369
s 2641
+ 2642 1
= 2643 2454
imp 2644 89
all 2645
imp 2646 89
+ 2459 2641
= 2035 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 2640 2655
imp 2625 2656
imp 2610 2657
= 2192 1298
imp 2659 89
all 2660
imp 2661 89
* 2191 2521
s 2663
= 174 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 17
= 2547 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
* 2191 2035
s 2678
= 7 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 5
= 2490 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
= 1310 2485
imp 2693 89
all 2694
imp 2695 89
+ 2491 1308
= 2490 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
imp 2692 2704
imp 2677 2705
imp 2662 2706
all 2707
= 670 1274
imp 2709 89
all 2710
imp 2711 89
* 288 2547
s 2713
= 174 2714
imp 2715 89
all 2716
imp 2717 89
v n21
* 1 2714
+ 2720 17
= 2719 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2718 2726
imp 2727 89
* 1311 2490
s 2729
= 1310 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 1308
= 2521 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
imp 2542 2743
imp 2728 2744
imp 2712 2745
all 2746
all 2747
spec 2748 517 1635
spec 2708 117 2749
spec 2658 5 2750
mp 2606 2751 1635
mp 2602 2752 1635
mp 2587 2753 1635
mp 2439 2572 2754
mp 2230 2421 2755
intro 2756
s 935
+ 2758 1
* 2424 1291
s 2760
= 2759 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 935
= 1298 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
= 1753 2761
imp 2775 89
all 2776
imp 2777 89
+ 2766 517
= 1298 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2778 2784
imp 2785 89
* 2452 1298
s 2787
= 2121 2788
imp 2789 89
all 2790
imp 2791 89
* 1 2788
+ 2793 524
= 1274 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2792 2799
imp 2800 89
= 7 2788
imp 2802 89
all 2803
imp 2804 89
+ 2793 5
= 1274 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2805 2811
imp 2812 89
= 517 1
imp 2813 2814
imp 2801 2815
* 2483 1274
s 2817
= 174 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 17
= 1281 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
= 7 2818
imp 2832 89
all 2833
imp 2834 89
+ 2823 5
= 1281 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2835 2841
imp 2842 89
imp 2843 109
imp 2831 2844
all 2845
* 288 1281
s 2847
= 174 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 17
= 1865 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
= 7 2848
imp 2862 89
all 2863
imp 2864 89
+ 2853 5
= 1865 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2865 2871
imp 2872 89
imp 2873 109
imp 2861 2874
all 2875
all 2876
= 2022 467
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 465 2882
imp 2883 89
= 2022 622
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 621 2889
imp 2890 89
imp 2891 109
imp 2884 2892
all 2893
all 2894
all 2895
spec 635 1291 1635
spec 2896 1340 2897
spec 2877 1752 2898
spec 2846 369 2899
spec 2816 42 2900
mp 2786 2901 1635
* 2120 1274
s 2903
= 670 2904
imp 2905 89
all 2906
imp 2907 89
* 1 2904
+ 2909 117
= 1281 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
* 2155 1281
s 2918
= 567 2919
imp 2920 89
all 2921
imp 2922 89
* 1 2919
+ 2924 132
= 1865 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2923 2930
imp 2931 89
* 2155 1298
s 2933
= 7 2934
imp 2935 89
all 2936
imp 2937 89
* 1 2934
+ 2939 5
= 1274 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2938 2945
imp 2946 89
+ 5 132
s 2948
+ 2949 1
= 2950 2788
imp 2951 89
all 2952
imp 2953 89
+ 2793 2948
= 1274 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
imp 2947 2962
imp 2932 2963
imp 2610 2964
* 2191 1865
s 2966
= 174 2967
imp 2968 89
all 2969
imp 2970 89
* 1 2967
+ 2972 17
= 2022 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2971 2978
imp 2979 89
* 2191 1274
s 2981
= 7 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 5
= 1281 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
= 1310 2818
imp 2996 89
all 2997
imp 2998 89
+ 2823 1308
= 1281 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2999 3005
imp 3006 89
imp 2995 3007
imp 2980 3008
imp 2662 3009
all 3010
* 288 2022
s 3012
= 174 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 17
= 2035 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
* 1311 1281
s 3027
= 1310 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 1308
= 1865 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
imp 2873 3041
imp 3026 3042
imp 2712 3043
all 3044
all 3045
spec 3046 517 1635
spec 3011 17 3047
spec 2965 1 3048
mp 2606 3049 1635
mp 2917 3050 1635
mp 2181 3051 1635
mp 2774 2902 3052
mp 2229 2757 3053
intro 3054
mp 2225 1635 1635
intro 3056
intro 3057
mp 2227 1635 3058
intro 3059
dne 3060
mp 2225 3055 3061
intro 3062
mp 2222 1635 1635
intro 3064
intro 3065
mp 2227 1635 3066
intro 3067
dne 3068
mp 2222 3063 3069
intro 3070
= 7 2919
imp 3072 89
all 3073
imp 3074 89
+ 2924 5
= 1865 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3075 3081
imp 3082 89
= 524 1333
= 132 2307
imp 3084 3085
imp 3084 89
= 132 1
imp 3087 3088
imp 3089 89
imp 3086 3090
imp 3091 89
imp 3083 3092
imp 2625 3093
imp 2610 3094
= 7 2967
imp 3096 89
all 3097
imp 3098 89
+ 2972 5
= 2022 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3099 3105
imp 3106 89
= 695 1340
+ 1 1333
= 5 3109
imp 3108 3110
imp 3108 89
imp 3112 109
imp 3113 89
imp 3111 3114
imp 3115 89
imp 3107 3116
imp 2677 3117
imp 2662 3118
all 3119
= 7 3013
imp 3121 89
all 3122
imp 3123 89
+ 3018 5
= 2035 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3124 3130
imp 3131 89
= 17 1291
+ 1 1340
= 5 3134
imp 3133 3135
imp 3133 89
imp 3137 109
imp 3138 89
imp 3136 3139
imp 3140 89
imp 3132 3141
imp 2728 3142
imp 2712 3143
all 3144
all 3145
spec 3146 517 1635
spec 3120 117 3147
spec 3095 17 3148
mp 2606 3149 1635
mp 2602 3150 1635
mp 2917 3151 1635
mp 2228 3071 3152
intro 3153
mp 2215 1635 1635
intro 3155
intro 3156
mp 2217 1635 3157
intro 3158
dne 3159
mp 2215 3154 3160
intro 3161
mp 2208 1635 1635
intro 3163
intro 3164
mp 2217 1635 3165
intro 3166
dne 3167
mp 2208 3162 3168
intro 3169
= 2203 1340
imp 3171 89
all 3172
imp 3173 89
= 2272 1291
imp 3175 89
all 3176
imp 3177 89
= 174 2934
imp 3179 89
all 3180
imp 3181 89
+ 2939 17
= 1274 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3182 3188
imp 3189 89
= 2272 1340
imp 3191 89
all 3192
imp 3193 89
imp 3194 1259
= 2368 695
imp 3196 89
all 3197
imp 3198 89
= 1 2312
imp 3199 3200
imp 3201 89
imp 3195 3202
imp 3203 89
imp 2640 3204
imp 3190 3205
imp 3178 3206
= 2283 1298
imp 3208 89
all 3209
imp 3210 89
= 174 2982
imp 3212 89
all 3213
imp 3214 89
+ 2987 17
= 1281 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3215 3221
imp 3222 89
= 2283 1291
imp 3224 89
all 3225
imp 3226 89
imp 3227 1259
s 1291
+ 3229 1
= 3230 1333
imp 3231 89
all 3232
imp 3233 89
+ 5 1333
= 1 3235
imp 3234 3236
imp 3237 89
imp 3228 3238
imp 3239 89
imp 2692 3240
imp 3223 3241
imp 3211 3242
all 3243
spec 3244 1 1635
spec 3207 5 3245
spec 2282 1333 2296
mp 2271 3247 2298
mp 2606 3248 1635
mp 3174 3246 3249
mp 2181 3250 1635
mp 2587 3251 1635
mp 2218 3170 3252
mp 2202 1635 3253
intro 3254
gen 3255
mp 2183 2184 3256
intro 3257
dne 3258
mp 2166 1635 3259
intro 3260
gen 3261
mp 2147 2148 3262
intro 3263
dne 3264
mp 2130 1635 3265
intro 3266
gen 3267
mp 2081 2113 3268
intro 3269
dne 3270
mp 2064 1635 3271
intro 3272
gen 3273
mp 2015 2049 3274
intro 3275
dne 3276
intro 3277
intro 3278
intro 3279
gen 3280
gen 3281
intro 3282
gen 3283
mp 1676 1998 3284
intro 3285
intro 3286
intro 3287
intro 3288
intro 3289
gen 3290
gen 3291
gen 3292
gen 3293
gen 3294
gen 3295
gen 3296
gen 3297
gen 3298
gen 3299
gen 3300
mp 1493 1635 3301
s 173
* 3303 132
s 3304
= 7 3305
imp 3306 89
all 3307
imp 3308 89
* 1 3305
+ 3310 5
= 369 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3309 3316
imp 3317 89
imp 3318 196
imp 773 3319
all 3320
imp 1569 3321
all 3322
= 2 17
imp 3324 89
all 3325
imp 3326 89
* 51 117
s 3328
= 7 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 5
= 132 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3342 196
imp 3327 3343
all 3344
ind 1569
= 221 3329
imp 3347 89
all 3348
imp 3349 89
+ 3334 0
= 132 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3350 3356
imp 3357 89
= 174 1402
imp 3359 89
all 3360
imp 3361 89
+ 1407 17
= 369 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3362 3368
imp 3369 89
= 7 1402
imp 3371 89
all 3372
imp 3373 89
+ 1407 5
= 369 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3374 3380
imp 3381 89
imp 3382 109
imp 3370 3383
* 51 369
s 3385
= 174 3386
imp 3387 89
all 3388
imp 3389 89
* 1 3386
+ 3391 17
= 517 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3390 3397
imp 3398 89
= 7 3386
imp 3400 89
all 3401
imp 3402 89
+ 3391 5
= 517 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3403 3409
imp 3410 89
imp 3411 109
imp 3399 3412
all 3413
* 288 517
s 3415
= 174 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 17
= 524 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
= 7 3416
imp 3430 89
all 3431
imp 3432 89
+ 3421 5
= 524 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3433 3439
imp 3440 89
imp 3441 109
imp 3429 3442
all 3443
all 3444
= 695 467
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 465 3450
imp 3451 89
= 695 622
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 621 3457
imp 3458 89
imp 3459 109
imp 3452 3460
all 3461
all 3462
all 3463
spec 635 117 1635
spec 3464 17 3465
spec 3445 0 3466
spec 3414 1 3467
spec 3384 0 3468
mp 3342 3469 1635
mp 3358 3470 1635
intro 3471
intro 3472
gen 3473
mp 3345 3346 3474
imp 1506 89
all 3476
imp 533 89
all 3478
imp 3479 89
= 695 323
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 312 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
all 3490
spec 340 132 1635
spec 3491 117 3492
spec 3480 5 3493
+ 1 0
= 5 3495
subst 1033 5 3495 1635 1732
= 3495 0
refl 1
law 3499
subst 1259 1 0 1635 3500
add0 0
law 3502
subst 3498 0 1 3501 3503
subst 196 3495 5 3497 3504
intro 3505
+ 5 0
s 3507
+ 3508 1
= 3509 1508
imp 3510 89
all 3511
imp 3512 89
+ 1513 3507
= 517 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
= 174 1508
imp 3522 89
all 3523
imp 3524 89
+ 1513 17
= 517 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3525 3531
imp 3532 89
s 566
* 3534 517
s 3535
= 670 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 117
= 524 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
= 7 3536
imp 3550 89
all 3551
imp 3552 89
+ 3541 5
= 524 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3553 3559
imp 3560 89
imp 3561 755
imp 3549 3562
s 568
* 3564 524
s 3565
= 174 3566
imp 3567 89
all 3568
imp 3569 89
* 1 3566
+ 3571 17
= 695 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3570 3577
imp 3578 89
= 7 3566
imp 3580 89
all 3581
imp 3582 89
+ 3571 5
= 695 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3583 3589
imp 3590 89
imp 3591 109
imp 3579 3592
all 3593
* 288 695
s 3595
= 174 3596
imp 3597 89
all 3598
imp 3599 89
* 1 3596
+ 3601 17
= 1333 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3600 3607
imp 3608 89
= 7 3596
imp 3610 89
all 3611
imp 3612 89
+ 3601 5
= 1333 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 109
imp 3609 3622
all 3623
all 3624
= 1340 467
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 465 3630
imp 3631 89
= 1340 622
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 621 3637
imp 3638 89
imp 3639 109
imp 3632 3640
all 3641
all 3642
all 3643
spec 635 369 1635
spec 3644 132 3645
spec 3625 173 3646
spec 3594 5 3647
spec 3563 3495 3648
mp 3533 3649 1635
= 221 1351
imp 3651 89
all 3652
imp 3653 89
+ 1356 0
= 695 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3654 3660
imp 3661 89
= 567 369
imp 3663 89
all 3664
imp 3665 89
* 566 695
s 3667
= 221 3668
imp 3669 89
all 3670
imp 3671 89
* 1 3668
+ 3673 0
= 1333 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3672 3679
imp 3680 89
* 566 517
s 3682
= 7 3683
imp 3684 89
all 3685
imp 3686 89
* 1 3683
+ 3688 5
= 524 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3687 3694
imp 3695 89
= 3509 3536
imp 3697 89
all 3698
imp 3699 89
+ 3541 3507
= 524 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
imp 3696 3708
imp 3681 3709
imp 3666 3710
* 568 1333
s 3712
= 174 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 17
= 1340 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
* 568 524
s 3727
= 7 3728
imp 3729 89
all 3730
imp 3731 89
* 1 3728
+ 3733 5
= 695 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3732 3739
imp 3740 89
= 1310 3566
imp 3742 89
all 3743
imp 3744 89
+ 3571 1308
= 695 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3745 3751
imp 3752 89
imp 3741 3753
imp 3726 3754
imp 1231 3755
all 3756
= 670 524
imp 3758 89
all 3759
imp 3760 89
* 288 1340
s 3762
= 174 3763
imp 3764 89
all 3765
imp 3766 89
* 1 3763
+ 3768 17
= 1291 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3767 3774
imp 3775 89
* 1311 695
s 3777
= 1310 3778
imp 3779 89
all 3780
imp 3781 89
* 1 3778
+ 3783 1308
= 1333 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3782 3789
imp 3790 89
imp 3621 3791
imp 3776 3792
imp 3761 3793
all 3794
all 3795
spec 3796 17 1635
spec 3757 0 3797
spec 3711 1 3798
mp 1165 3799 1635
* 6 695
s 3801
= 221 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 0
= 1333 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 747 3815
spec 3816 17 1635
mp 1165 3817 1635
mp 3662 3800 3818
mp 1506 3819 1635
mp 3521 3650 3820
mp 3496 3506 3821
intro 3822
= 118 132
imp 3824 89
all 3825
imp 3826 89
= 133 369
imp 3828 89
all 3829
imp 3830 89
imp 3696 196
imp 3831 3832
spec 3833 1 1635
= 118 288
imp 3835 89
all 3836
imp 3837 89
= 133 566
imp 3839 89
all 3840
imp 3841 89
= 567 5
imp 3843 89
all 3844
imp 3845 89
imp 3846 640
imp 3842 3847
+ 369 1
= 3849 17
imp 3850 89
all 3851
imp 3852 89
= 3849 5
imp 3854 89
all 3855
imp 3856 89
imp 113 3857
imp 3853 3858
all 3859
spec 130 17 1635
spec 3860 173 3861
spec 3848 117 3862
spec 107 17 1635
mp 3838 3863 3864
mp 1165 3865 1635
mp 3827 3834 3866
mp 1506 3867 1635
mp 196 3823 3868
mp 987 1635 3869
intro 3870
gen 3871
mp 3477 3494 3872
intro 3873
dne 3874
intro 3875
intro 3876
gen 3877
intro 3878
gen 3879
mp 3323 3475 3880
intro 3881
intro 3882
intro 3883
gen 3884
gen 3885
gen 3886
gen 3887
gen 3888
mp 1578 3302 3889
intro 3890
mp 1581 1636 3891
intro 3892
mp 1584 1635 3893
mp 733 3894 1635
intro 3895
mp 1587 1635 3896
= 17 17
imp 987 3898
+ 70 117
= 3900 117
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 1154 3905
imp 3906 89
imp 230 3907
imp 3908 89
imp 3899 3909
imp 3910 89
= 5 132
imp 1159 3912
= 1185 369
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 1184 3918
imp 3919 89
imp 364 3920
imp 3921 89
imp 3913 3922
imp 3923 89
imp 1159 2244
= 1201 369
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 992 3930
imp 3931 89
imp 364 3932
imp 3933 89
imp 3925 3934
imp 3935 89
imp 3936 109
imp 3924 3937
all 3938
= 5 369
imp 767 3940
= 774 517
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 773 3946
imp 3947 89
imp 498 3948
imp 3949 89
imp 3941 3950
imp 3951 89
imp 767 2232
= 788 517
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 428 3958
imp 3959 89
imp 498 3960
imp 3961 89
imp 3953 3962
imp 3963 89
imp 3964 109
imp 3952 3965
all 3966
all 3967
spec 804 17 1635
spec 3968 5 3969
spec 3939 1 3970
spec 801 17 3971
mp 1046 3972 1635
refl 17
law 3974
intro 3975
mp 3899 1635 3976
mp 1154 1635 1635
* 5 0
+ 3979 17
= 3980 17
spec 3902 0 1635
* 17 0
+ 3983 117
= 3984 1
+ 0 17
spec 3 17 1635
= 3984 1428
mul0 5
law 3989
refl 3980
law 3991
subst 3988 3979 0 3990 3992
subst 3985 3986 17 3987 3993
mp 3981 3982 3994
intro 3995
mp 3904 3978 3996
intro 3997
intro 3998
mp 3908 3977 3999
intro 4000
mp 3911 3973 4001
intro 4002
intro 4003
gen 4004
gen 4005
gen 4006
mp 1592 1635 4007
= 0 5
imp 987 4009
+ 70 0
= 4011 17
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 230 4016
imp 4017 89
imp 230 4018
imp 4019 89
imp 4010 4020
imp 4021 89
imp 767 2054
= 774 117
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 773 4028
imp 4029 89
imp 498 4030
imp 4031 89
imp 4023 4032
imp 4033 89
imp 767 1033
= 788 117
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 428 4040
imp 4041 89
imp 498 4042
imp 4043 89
imp 4035 4044
imp 4045 89
imp 4046 109
imp 4034 4047
imp 1159 768
= 1185 132
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 1184 4054
imp 4055 89
imp 364 4056
imp 4057 89
imp 4049 4058
imp 4059 89
imp 1159 786
= 1201 132
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 992 4066
imp 4067 89
imp 364 4068
imp 4069 89
imp 4061 4070
imp 4071 89
imp 4072 109
imp 4060 4073
all 4074
imp 767 3912
= 774 369
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 773 4081
imp 4082 89
imp 498 4083
imp 4084 89
imp 4076 4085
imp 4086 89
imp 767 2244
= 788 369
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 428 4093
imp 4094 89
imp 498 4095
imp 4096 89
imp 4088 4097
imp 4098 89
imp 4099 109
imp 4087 4100
all 4101
all 4102
spec 804 5 1635
spec 4103 5 4104
spec 4075 1 4105
spec 4048 0 4106
mp 1604 4107 1635
intro 1733
mp 4010 1635 4109
mp 230 1635 1635
* 5 51
+ 4112 0
= 4113 5
spec 4013 51 1635
* 17 51
+ 4116 0
= 4117 1
add0 5
law 4119
= 4117 3495
spec 53 5 1635
refl 4113
law 4123
subst 4121 4112 5 4122 4124
subst 4118 3507 5 4120 4125
mp 4114 4115 4126
intro 4127
mp 4015 4111 4128
intro 4129
intro 4130
mp 4019 4110 4131
intro 4132
mp 4022 4108 4133
intro 4134
intro 4135
gen 4136
gen 4137
mp 1608 1635 4138
= 17 18
imp 987 4140
= 3900 908
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 1154 4146
imp 4147 89
imp 230 4148
imp 4149 89
imp 4141 4150
imp 4151 89
= 5 908
imp 767 4153
= 774 1232
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 773 4159
imp 4160 89
imp 498 4161
imp 4162 89
imp 4154 4163
imp 4164 89
= 1 908
imp 767 4166
= 788 1232
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 428 4172
imp 4173 89
imp 498 4174
imp 4175 89
imp 4167 4176
imp 4177 89
imp 4178 109
imp 4165 4179
= 5 1232
imp 1159 4181
= 1185 1178
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 1184 4187
imp 4188 89
imp 364 4189
imp 4190 89
imp 4182 4191
imp 4192 89
= 1 1232
imp 1159 4194
= 1201 1178
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 992 4200
imp 4201 89
imp 364 4202
imp 4203 89
imp 4195 4204
imp 4205 89
imp 4206 109
imp 4193 4207
all 4208
imp 767 1179
= 774 1186
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 773 4215
imp 4216 89
imp 498 4217
imp 4218 89
imp 4210 4219
imp 4220 89
= 1 1178
imp 767 4222
= 788 1186
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 428 4228
imp 4229 89
imp 498 4230
imp 4231 89
imp 4223 4232
imp 4233 89
imp 4234 109
imp 4221 4235
all 4236
all 4237
spec 804 18 1635
spec 4238 5 4239
spec 4209 1 4240
spec 4180 17 4241
mp 1621 4242 1635
= 117 118
+ 117 0
= 1 4245
+ 17 0
add0 17
law 4248
refl 4247
law 4250
subst 4246 4247 17 4249 4251
subst 4244 0 5 1733 4252
intro 4253
mp 4141 1635 4254
+ 4112 17
= 4256 18
spec 4143 51 1635
+ 4116 117
= 4259 1
= 118 1428
spec 15 17 1635
spec 4261 5 4262
refl 18
law 4264
subst 4166 18 1308 4263 4265
= 4259 1428
refl 4256
law 4268
subst 4267 4112 5 4122 4269
subst 4260 1308 18 4266 4270
mp 4257 4258 4271
intro 4272
mp 4145 3978 4273
intro 4274
intro 4275
mp 4149 4255 4276
intro 4277
mp 4152 4243 4278
intro 4279
intro 4280
gen 4281
gen 4282
gen 4283
mp 1625 4139 4284
intro 4285
mp 1628 4008 4286
intro 4287
mp 1631 3897 4288
intro 4289
mp 1634 1635 4290
+ 524 132
+ 4292 851
+ 524 517
+ 4294 854
= 4293 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 1259
imp 1259 4302
imp 4304 89
imp 4303 4305
= 5 1202
imp 1086 4307
= 1092 4292
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 516 4313
imp 4314 89
imp 1091 4315
imp 4316 89
imp 4308 4317
imp 4318 89
= 1 1186
imp 1086 4320
= 1105 4294
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 747 4326
imp 4327 89
imp 1091 4328
imp 4329 89
imp 4321 4330
imp 4331 89
+ 695 369
+ 4333 1117
+ 695 524
+ 4335 1119
= 4334 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 109
imp 109 4343
imp 4345 89
imp 4344 4346
imp 4347 89
imp 4332 4348
imp 4319 4349
= 5 4292
imp 1235 4351
+ 1119 17
= 4353 4333
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 688 4358
imp 4359 89
imp 1241 4360
imp 4361 89
imp 4352 4362
imp 4363 89
= 1 4294
imp 1235 4365
= 1246 4335
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 1245 4371
imp 4372 89
imp 1241 4373
imp 4374 89
imp 4366 4375
imp 4376 89
+ 1333 517
* 524 5
+ 4378 4379
+ 1333 695
* 524 1
+ 4381 4382
= 4380 4383
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 109
imp 109 4390
imp 4392 89
imp 4391 4393
imp 4394 89
imp 4377 4395
imp 4364 4396
all 4397
= 517 0
= 5 4333
imp 4399 4400
= 221 524
imp 4402 89
all 4403
imp 4404 89
= 174 524
imp 4406 89
all 4407
imp 4408 89
+ 4382 17
= 4410 4378
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4409 4415
imp 4416 89
imp 4405 4417
imp 4418 89
imp 4401 4419
imp 4420 89
imp 4399 1033
= 7 524
imp 4423 89
all 4424
imp 4425 89
+ 4382 5
= 4427 117
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
imp 4405 4434
imp 4435 89
imp 4422 4436
imp 4437 89
+ 1340 524
* 695 5
+ 4439 4440
* 695 1
+ 132 4442
= 4441 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 109
imp 109 4450
imp 4452 89
imp 4451 4453
imp 4454 89
imp 4438 4455
imp 4421 4456
all 4457
all 4458
= 524 0
imp 4460 768
= 221 695
imp 4462 89
all 4463
imp 4464 89
= 174 695
imp 4466 89
all 4467
imp 4468 89
+ 4442 17
= 4470 132
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
imp 4465 4477
imp 4478 89
imp 4461 4479
imp 4480 89
imp 4460 1033
= 7 695
imp 4483 89
all 4484
imp 4485 89
+ 4442 5
= 4487 117
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4486 4492
imp 4493 89
imp 4465 4494
imp 4495 89
imp 4482 4496
imp 4497 89
* 1333 5
+ 369 4499
* 1333 1
+ 132 4501
= 4500 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 109
imp 109 4509
imp 4511 89
imp 4510 4512
imp 4513 89
imp 4498 4514
imp 4481 4515
all 4516
all 4517
all 4518
spec 1138 117 1635
spec 4519 1198 4520
spec 4459 1178 4521
spec 4398 1 4522
spec 4350 5 4523
mp 1213 4524 1635
mp 1197 4525 1635
mp 4303 1635 1635
intro 4527
intro 4528
mp 4306 4526 4529
intro 4530
dne 4531
+ 517 854
= 863 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
+ 524 1119
= 1118 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
+ 17 369
+ 4549 1117
+ 2220 1119
= 4550 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4548 4558
+ 517 4379
+ 117 4382
= 4560 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
+ 17 517
+ 4569 4379
+ 853 4382
= 4570 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4568 4578
all 4579
+ 132 4440
+ 117 4442
= 4581 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
+ 850 4440
+ 853 4442
= 4590 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4589 4598
all 4599
all 4600
spec 903 117 1635
spec 4601 17 4602
spec 4580 132 4603
spec 4559 369 4604
imp 1086 2232
= 1105 517
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 747 4611
imp 4612 89
imp 1091 4613
imp 4614 89
imp 4606 4615
imp 4616 89
+ 17 1117
= 4618 4541
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4617 4625
imp 987 2231
= 1035 524
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 384 4632
imp 4633 89
imp 230 4634
imp 4635 89
imp 4627 4636
imp 4637 89
+ 695 243
= 838 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4638 4646
all 4647
spec 1057 132 1635
spec 4648 117 4649
spec 4626 17 4650
mp 1177 4651 1635
mp 4540 4605 4652
mp 4302 4532 4653
subst 1259 1 5 4654 3500
intro 4655
intro 4656
intro 4657
gen 4658
gen 4659
gen 4660
gen 4661
gen 4662
gen 4663
mp 1222 1635 4664
imp 1235 2060
= 4353 1247
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 688 4671
imp 4672 89
imp 1241 4673
imp 4674 89
imp 4666 4675
imp 4676 89
= 5 1247
imp 4399 4678
= 4410 2161
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4409 4684
imp 4685 89
imp 4405 4686
imp 4687 89
imp 4679 4688
imp 4689 89
= 1 1247
imp 4399 4691
= 4427 2161
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4426 4697
imp 4698 89
imp 4405 4699
imp 4700 89
imp 4692 4701
imp 4702 89
imp 4703 109
imp 4690 4704
= 5 2161
imp 4460 4706
= 4470 2197
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4469 4712
imp 4713 89
imp 4465 4714
imp 4715 89
imp 4707 4716
imp 4717 89
= 1 2161
imp 4460 4719
= 4487 2197
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4486 4725
imp 4726 89
imp 4465 4727
imp 4728 89
imp 4720 4729
imp 4730 89
imp 4731 109
imp 4718 4732
all 4733
= 5 2197
imp 767 4735
= 774 2305
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 773 4741
imp 4742 89
imp 498 4743
imp 4744 89
imp 4736 4745
imp 4746 89
= 1 2197
imp 767 4748
= 788 2305
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 428 4754
imp 4755 89
imp 498 4756
imp 4757 89
imp 4749 4758
imp 4759 89
imp 4760 109
imp 4747 4761
all 4762
all 4763
spec 804 850 1635
spec 4764 369 4765
spec 4734 1 4766
spec 4705 5 4767
mp 1258 4768 1635
* 369 51
+ 4770 5
= 4771 850
imp 4772 89
imp 688 4773
imp 4774 89
* 517 51
+ 4776 1
= 4777 1247
imp 4778 89
imp 4426 4779
imp 4780 89
imp 4781 4703
+ 4379 1
= 4783 2161
imp 4784 89
imp 4486 4785
imp 4786 89
imp 4787 4731
all 4788
= 973 2197
imp 4790 89
imp 428 4791
imp 4792 89
imp 4793 4760
all 4794
all 4795
spec 1143 850 1635
spec 4796 369 4797
spec 4789 51 4798
spec 4782 5 4799
= 3849 517
imp 4801 89
all 4802
imp 4803 89
+ 517 1
= 4805 5
imp 4806 89
all 4807
imp 4808 89
= 670 5
imp 4810 89
all 4811
imp 4812 89
imp 4809 4813
imp 1226 4814
= 567 17
imp 4816 89
all 4817
imp 4818 89
imp 113 3846
imp 4819 4820
all 4821
spec 130 6 1635
spec 4822 132 4823
spec 4815 369 4824
= 2423 1178
imp 4826 89
all 4827
imp 4828 89
+ 517 5
= 1146 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 1226
+ 132 5
s 4836
+ 4837 1
= 4838 18
imp 4839 89
all 4840
imp 4841 89
imp 4842 4819
all 4843
spec 1157 5 1635
spec 4844 132 4845
spec 4835 117 4846
s 1247
+ 4848 1
= 4849 5
imp 4850 89
all 4851
imp 4852 89
refl 1232
law 4854
subst 4222 1232 369 1635 4855
= 117 1
= 133 2240
spec 15 117 1635
spec 4858 5 4859
= 1 138
refl 140
law 4862
subst 4861 140 17 1635 4863
subst 4857 140 935 4860 4864
subst 4426 17 935 4865 1635
subst 4853 369 1232 4856 4866
mp 4829 4847 4867
mp 516 4825 4868
= 3849 568
imp 4870 89
all 4871
imp 4872 89
= 4805 1752
imp 4874 89
all 4875
imp 4876 89
imp 1761 4809
imp 4877 4878
= 2203 17
imp 4880 89
all 4881
imp 4882 89
= 2203 5
imp 4884 89
all 4885
imp 4886 89
imp 113 4887
imp 4883 4888
all 4889
spec 130 132 1635
spec 4890 566 4891
spec 4879 369 4892
spec 107 132 1635
mp 4873 4893 4894
mp 1231 4895 1635
mp 4804 4869 4896
mp 688 1635 4897
+ 4776 17
= 4899 1
+ 517 17
= 4901 1
+ 1232 5
+ 1178 17
= 4904 1
+ 5 1232
+ 17 1178
= 4907 1
+ 140 132
+ 138 369
+ 1 369
= 4910 4911
refl 4909
law 4913
subst 4912 140 17 1635 4914
+ 117 132
+ 5 4916
= 1 4910
= 4910 1
+ 935 132
+ 850 1
+ 17 133
= 4921 4922
+ 117 8
= 164 4924
all 4925
spec 23 5 1635
spec 4926 117 4927
spec 4923 132 4928
subst 4912 140 935 4860 4914
subst 4919 4920 4917 4929 4930
subst 4918 4909 4917 4931 4914
= 4907 25
= 3849 4911
spec 15 132 1635
spec 4934 117 4935
refl 4906
law 4937
subst 4933 1232 4916 4936 4938
subst 4908 4917 4909 4932 4939
subst 4908 4909 850 4915 4940
= 1 4907
subst 4942 4906 4917 4939 4938
+ 4916 5
+ 132 369
+ 4945 17
= 4946 1
+ 117 2948
+ 132 25
= 4949 4922
+ 369 8
+ 5 3849
= 4951 4952
all 4953
spec 34 117 1635
spec 4954 5 4955
spec 4950 132 4956
+ 117 4836
+ 132 1198
= 4959 133
spec 4934 5 4935
refl 4958
law 4962
subst 4960 4836 2948 4961 4963
+ 4945 1
+ 132 3849
= 4965 4966
+ 480 1
= 4968 4951
all 4969
spec 23 117 1635
spec 4970 132 4971
spec 4967 5 4972
subst 4947 4958 4948 4964 4973
subst 4947 4948 4917 4957 4974
= 4904 42
refl 4903
law 4977
subst 4976 1232 4916 4936 4978
subst 4905 4944 4917 4975 4979
subst 4905 4917 4906 4943 4980
subst 4905 4906 850 4941 4981
= 4901 42
refl 480
law 4984
subst 4983 369 1232 4856 4985
subst 4902 4903 850 4982 4986
= 1 4901
+ 1 517
= 4805 4989
spec 15 369 1635
spec 4990 5 4991
subst 4988 480 2641 4992 4985
= 4899 42
spec 53 369 1635
refl 4771
law 4996
subst 4994 4770 369 4995 4997
subst 4900 480 2641 4992 4998
subst 4900 2641 480 4993 4999
subst 4900 480 850 4987 5000
mp 4772 4898 5001
intro 5002
mp 4775 4800 5003
mp 4677 4769 5004
intro 5005
intro 5006
intro 5007
intro 5008
intro 5009
gen 5010
gen 5011
gen 5012
gen 5013
gen 5014
gen 5015
mp 1270 4665 5016
intro 5017
mp 1273 4291 5018
intro 5019
intro 5020
+ 288 5
+ 5022 1
= 5023 18
imp 5024 89
all 5025
imp 5026 89
+ 566 5
+ 5028 1
= 5029 140
imp 5030 89
all 5031
imp 5032 89
= 567 117
imp 5034 89
all 5035
imp 5036 89
imp 5033 5037
+ 568 5
+ 5039 1
= 5040 18
imp 5041 89
all 5042
imp 5043 89
= 1227 17
imp 5045 89
all 5046
imp 5047 89
imp 5044 5048
all 5049
spec 171 173 1635
spec 5050 5 5051
spec 5038 1 5052
= 5023 1145
imp 5054 89
all 5055
imp 5056 89
+ 566 17
+ 5058 1
s 138
= 5059 5060
imp 5061 89
all 5062
imp 5063 89
+ 5060 1
= 5065 5
imp 5066 89
all 5067
imp 5068 89
= 5059 5
imp 5070 89
all 5071
imp 5072 89
imp 5069 5073
imp 5064 5074
+ 568 117
+ 5076 1
= 5077 17
imp 5078 89
all 5079
imp 5080 89
= 5077 5
imp 5082 89
all 5083
imp 5084 89
imp 113 5085
imp 5081 5086
all 5087
s 25
spec 130 174 1635
spec 5088 5089 5090
spec 5075 8 5091
= 174 5089
= 5022 1
imp 5094 5073
spec 115 174 1635
spec 5095 5089 5096
s 118
= 670 5098
spec 11 17 1635
spec 5099 1 5100
mp 5093 5097 5101
mp 5057 5092 5102
mp 1150 5103 1635
mp 5027 5053 5104
intro 5105
gen 5106
gen 5107
gen 5108
mp 1158 5021 5109
intro 5110
= 0 17
= 0 1
imp 5113 89
imp 234 5114
spec 194 0 1635
spec 5115 17 5116
= 221 173
imp 5118 89
all 5119
imp 5120 89
imp 191 234
imp 5121 5122
imp 113 234
imp 230 5124
all 5125
spec 130 51 1635
spec 5126 198 5127
spec 5123 17 5128
imp 102 225
spec 180 0 1635
spec 5130 1 5131
spec 102 1 1635
mp 102 5132 5133
mp 225 5129 5134
mp 428 1635 1635
intro 5136
intro 5137
mp 976 1635 5138
intro 5139
dne 5140
mp 428 5135 5141
mp 498 5117 5142
subst 786 17 0 1635 3975
mp 5112 5143 5144
intro 5145
dne 5146
intro 5147
mp 787 1635 5148
mp 428 1635 5141
spec 790 5 1635
mp 974 1635 1635
intro 5152
intro 5153
mp 976 1635 5154
intro 5155
dne 5156
mp 974 5151 5157
intro 5158
mp 792 5150 5159
intro 5160
intro 5161
mp 796 5149 5162
intro 5163
intro 5164
gen 5165
gen 5166
gen 5167
gen 5168
mp 1144 5111 5169
intro 5170
imp 1086 89
+ 117 1117
+ 17 1119
= 5173 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
+ 132 4379
+ 17 4382
= 5182 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 1245 755
imp 1226 5191
imp 5190 5192
+ 117 4440
+ 17 4442
= 5194 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 4426 109
imp 4409 5203
imp 5202 5204
all 5205
spec 949 132 1635
spec 5206 5 5207
spec 5193 1 5208
= 1118 5174
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
+ 369 1119
= 5173 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
+ 517 4382
= 5182 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
= 4560 5183
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 5190
imp 5232 5240
+ 369 4440
= 5242 4582
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
= 5242 5195
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5202 5256
imp 5249 5257
all 5258
+ 132 4499
+ 117 4501
= 5260 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
+ 117 4499
+ 17 4501
= 5269 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
= 5260 5270
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5277 5284
imp 5268 5285
all 5286
all 5287
spec 971 132 1635
spec 5288 5 5289
spec 5259 117 5290
spec 5241 1 5291
imp 1235 2244
= 1246 369
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 1245 5298
imp 5299 89
imp 1241 5300
imp 5301 89
imp 5293 5302
imp 5303 89
+ 17 4379
= 5305 5225
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5304 5312
imp 987 2232
= 1035 517
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 384 5319
imp 5320 89
imp 230 5321
imp 5322 89
imp 5314 5323
imp 5324 89
+ 524 243
= 838 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5325 5333
all 5334
spec 1057 117 1635
spec 5335 132 5336
spec 5313 5 5337
mp 1103 5338 1635
mp 5224 5292 5339
+ 132 1117
= 5341 5174
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
+ 369 4382
= 4560 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
+ 369 4379
= 5357 5183
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 5239
imp 5356 5365
+ 524 4440
= 5367 4582
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
= 5367 5195
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5202 5381
imp 5374 5382
all 5383
spec 5288 117 5289
spec 5384 17 5385
spec 5366 1 5386
mp 1127 5387 1635
= 4618 1120
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
+ 117 4379
= 5396 5183
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
= 5305 4561
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5403 5410
+ 17 4440
= 5412 4582
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5202 5419
all 5420
spec 898 132 1635
spec 5421 1 5422
spec 5411 17 5423
imp 1235 786
= 1246 132
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 1245 5430
imp 5431 89
imp 1241 5432
imp 5433 89
imp 5425 5434
imp 5435 89
= 5305 5349
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5436 5443
imp 987 2244
= 1035 369
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 384 5450
imp 5451 89
imp 230 5452
imp 5453 89
imp 5445 5454
imp 5455 89
+ 517 243
= 838 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5456 5464
all 5465
spec 1057 17 1635
spec 5466 132 5467
spec 5444 1 5468
mp 1116 5469 1635
mp 5395 5424 5470
mp 5348 5388 5471
mp 5216 5340 5472
mp 5181 5209 5473
mp 1100 1635 1635
intro 5475
intro 5476
mp 1102 1635 5477
intro 5478
dne 5479
= 0 132
imp 5481 89
imp 5114 234
imp 102 5483
spec 215 0 1635
spec 5484 132 5485
spec 102 132 1635
mp 1680 5486 5487
refl 0
law 5489
subst 196 0 132 1635 5490
mp 1086 1635 5491
intro 5492
mp 5482 5488 5493
mp 1091 5480 5494
mp 516 1635 1635
intro 5496
intro 5497
mp 1098 5495 5498
intro 5499
dne 5500
mp 516 5474 5501
mp 1113 1635 1635
intro 5503
intro 5504
mp 1115 1635 5505
intro 5506
dne 5507
mp 1091 5508 5494
mp 747 1635 1635
intro 5510
intro 5511
mp 1111 5509 5512
intro 5513
dne 5514
mp 747 5502 5515
mp 109 1635 5516
intro 5517
mp 1104 1635 1635
intro 5519
intro 5520
mp 1115 1635 5521
intro 5522
dne 5523
mp 1086 5524 1635
subst 1259 1 17 5525 3500
+ 369 1069
+ 132 48
= 5527 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 2224
imp 2224 5535
imp 5537 89
imp 5536 5538
+ 517 1069
= 5540 1071
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 3088
imp 3088 5547
imp 5549 89
imp 5548 5550
imp 5551 89
spec 1084 117 1635
spec 5552 17 5553
mp 5536 1635 1635
intro 5555
intro 5556
mp 5539 5554 5557
intro 5558
dne 5559
+ 517 69
+ 369 70
= 5561 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
subst 5569 132 0 1635 1635
mp 5535 5560 5570
subst 3088 17 1 5526 5571
mp 1087 1635 1635
intro 5573
intro 5574
mp 1102 1635 5575
intro 5576
dne 5577
mp 1086 5578 1635
subst 755 117 1 5572 5579
mp 109 1635 5580
intro 5581
mp 5172 5518 5582
intro 5583
dne 5584
intro 5585
mp 1128 1635 5586
= 5173 1120
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
+ 117 1119
= 1118 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
+ 132 4382
= 4560 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5190 5239
imp 5610 5611
spec 5384 5 5385
spec 5612 17 5613
= 5305 5603
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5190 5621
spec 5421 5 5422
spec 5622 117 5623
mp 5224 5624 5339
mp 5602 5614 5625
subst 5443 1 5 2242 5470
mp 5594 5626 5627
intro 5628
mp 1129 5587 5629
intro 5630
intro 5631
intro 5632
gen 5633
gen 5634
gen 5635
gen 5636
gen 5637
mp 1139 5171 5638
intro 5639
* 0 17
+ 132 5641
= 5642 1
= 1070 1
= 1070 118
spec 49 1 1635
refl 1071
law 5647
subst 5645 48 0 5646 5648
subst 5644 4247 17 4249 5649
subst 5643 1071 17 5650 1635
= 1 5642
add0 117
law 5653
= 5642 133
spec 49 5 1635
refl 1070
law 5657
subst 5655 1069 0 5656 5658
subst 5643 4245 117 5654 5659
subst 5652 1070 117 5660 5658
subst 3088 1070 17 5651 5661
mp 2224 1635 5662
intro 5663
gen 5664
mp 1074 1635 5665
intro 5666
dne 5667
mp 37 1635 5668
intro 5669
gen 5670
mp 1077 1635 5671
intro 5672
dne 5673
intro 5674
mp 1079 1635 5675
+ 132 1069
= 5677 1071
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
+ 17 1069
= 5685 1071
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
spec 1067 0 1635
spec 5692 5 5693
subst 5684 5 1 1635 5694
intro 5695
mp 1080 5676 5696
intro 5697
gen 5698
gen 5699
mp 1085 5640 5700
intro 5701
+ 5 3983
+ 5 70
= 5703 5704
imp 5705 89
all 5706
imp 5707 89
spec 1064 0 1635
+ 1 3979
= 5710 5710
spec 5706 0 1635
refl 5710
law 5713
mp 5711 5712 5714
intro 5715
mp 5708 5709 5716
intro 5717
gen 5718
gen 5719
mp 1068 5702 5720
intro 5721
imp 767 196
+ 153 1
= 5724 132
imp 5725 89
imp 992 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 498 5731
imp 5732 89
imp 5723 5733
imp 5734 89
imp 5735 89
all 5736
= 973 369
imp 5738 89
imp 428 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 230 5744
imp 5745 89
imp 1010 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
spec 1018 17 1635
spec 5751 5 5752
+ 369 878
= 877 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
spec 5759 1 1635
+ 117 3983
= 5704 5763
spec 1049 0 1635
= 838 1
+ 153 17
= 5767 1
* 117 0
+ 132 5769
= 1 5770
= 5770 1
= 5770 133
mul0 17
law 5774
refl 5763
law 5776
subst 5773 3983 0 5775 5777
subst 5772 4245 117 5654 5778
subst 5771 5763 117 5779 5777
imp 1159 987
= 152 369
imp 5782 89
imp 747 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 364 5788
imp 5789 89
imp 5781 5790
imp 5791 89
imp 3936 5725
imp 5792 5793
imp 1086 987
* 369 17
+ 5796 1
= 5797 517
imp 5798 89
imp 1245 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 1091 5804
imp 5805 89
imp 5795 5806
imp 5807 89
imp 4617 750
imp 5808 5809
all 5810
= 993 524
imp 5812 89
imp 992 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 498 5818
imp 5819 89
imp 988 5820
imp 5821 89
imp 767 2231
= 788 524
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 428 5828
imp 5829 89
imp 498 5830
imp 5831 89
imp 5823 5832
imp 5833 89
= 973 517
imp 5834 5835
imp 5822 5836
all 5837
all 5838
spec 1031 117 1635
spec 5839 17 5840
spec 5811 1 5841
spec 5794 5 5842
mp 5735 5843 1635
mp 785 5844 1635
subst 5768 117 5763 5780 5845
* 1 17
+ 5847 5
= 1 5767
= 5767 42
* 1 117
= 243 5851
spec 66 17 1635
spec 5852 1 5853
refl 1035
law 5855
subst 5850 70 5847 5854 5856
subst 5849 1035 5848 5857 5856
+ 5 5847
= 25 42
spec 15 5 1635
spec 5860 5847 5861
= 838 25
refl 5704
law 5864
subst 5863 70 5847 5854 5865
subst 5766 5859 5848 5862 5866
subst 5766 5848 1035 5858 5867
subst 5766 1035 5763 5846 5868
mp 5764 5765 5869
intro 5870
mp 1051 5762 5871
intro 5872
mp 5761 1635 5873
intro 5874
gen 5875
mp 5737 5753 5876
intro 5877
dne 5878
intro 5879
gen 5880
gen 5881
gen 5882
mp 1058 5722 5883
intro 5884
imp 767 89
imp 1159 767
+ 738 1
= 5888 369
imp 5889 89
imp 747 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 364 5895
imp 5896 89
imp 5887 5897
imp 5898 89
imp 3936 997
imp 5899 5900
imp 364 5901
imp 4617 753
imp 5808 5903
imp 1091 5904
all 5905
imp 5835 89
imp 428 5907
imp 5908 89
imp 5834 5909
imp 5822 5910
imp 498 5911
all 5912
all 5913
spec 1025 117 1635
spec 5914 17 5915
spec 5906 5 5916
spec 5902 1 5917
imp 5112 89
= 2 117
imp 5920 89
all 5921
imp 5922 89
spec 5484 17 5485
spec 102 17 1635
mp 5923 5924 5925
subst 196 0 17 1635 5490
mp 767 1635 5927
intro 5928
mp 5919 5926 5929
mp 498 5918 5930
mp 1004 5931 1635
mp 799 5932 1635
mp 976 5933 5154
intro 5934
dne 5935
mp 974 1635 5936
intro 5937
= 450 1
mp 787 1635 1635
intro 5940
intro 5941
mp 798 1635 5942
intro 5943
dne 5944
mp 767 5945 1635
spec 3 1 1635
= 450 13
= 353 1
= 353 5847
refl 69
law 5951
subst 5950 17 0 1635 5952
subst 5949 1069 0 5656 5953
refl 973
law 5955
subst 5948 69 0 5954 5956
subst 5939 2 1 5947 5957
subst 5939 1 117 5946 5958
mp 974 1635 5959
intro 5960
mp 5886 5938 5961
intro 5962
dne 5963
intro 5964
intro 5965
gen 5966
gen 5967
gen 5968
gen 5969
mp 1032 5885 5970
intro 5971
mp 1001 1635 1635
intro 5973
intro 5974
mp 1003 1635 5975
intro 5976
dne 5977
mp 498 5978 1635
= 450 132
imp 5980 89
imp 1184 5981
imp 5982 89
imp 737 3915
imp 5984 89
* 369 132
+ 5986 1
= 5987 517
imp 5988 89
imp 1245 5989
imp 5990 89
imp 2054 89
imp 4857 5992
+ 738 5
= 5994 369
imp 5995 89
imp 516 5996
imp 5997 89
+ 5986 17
= 5999 517
imp 6000 89
imp 1226 6001
imp 6002 89
+ 851 1
= 6004 517
imp 6005 89
imp 1245 6006
imp 6007 89
= 132 5
imp 6009 756
imp 6010 89
imp 6008 6011
imp 6003 6012
= 567 524
imp 6014 89
all 6015
imp 6016 89
* 517 369
+ 6018 117
= 6019 524
imp 6020 89
imp 6017 6021
imp 6022 89
+ 1117 1
= 6024 524
imp 6025 89
imp 4426 6026
imp 6027 89
= 369 5
imp 4857 89
imp 6029 6030
imp 6031 89
imp 6028 6032
imp 6023 6033
all 6034
= 670 695
imp 6036 89
all 6037
imp 6038 89
* 524 517
+ 6040 17
= 6041 695
imp 6042 89
imp 6039 6043
imp 6044 89
= 4783 695
imp 6046 89
imp 4486 6047
imp 6048 89
= 517 5
imp 6050 756
imp 6051 89
imp 6049 6052
imp 6045 6053
all 6054
all 6055
= 670 1333
imp 6057 89
all 6058
imp 6059 89
* 695 117
+ 6061 17
= 6062 1333
imp 6063 89
imp 6060 6064
imp 6065 89
= 7 1333
imp 6067 89
all 6068
imp 6069 89
+ 4440 1
= 6071 1333
imp 6072 89
imp 6070 6073
imp 6074 89
imp 6075 758
imp 6066 6076
all 6077
all 6078
all 6079
= 739 1340
imp 6081 89
imp 737 6082
imp 6083 89
= 749 1340
imp 6085 89
imp 747 6086
imp 6087 89
imp 6088 758
imp 6084 6089
all 6090
all 6091
all 6092
all 6093
spec 765 369 1635
spec 6094 132 6095
spec 6080 117 6096
spec 6056 5 6097
spec 6035 1 6098
spec 6013 17 6099
mp 5998 6100 1635
mp 5985 6101 1635
mp 2054 1635 1635
intro 6103
intro 6104
mp 5993 6102 6105
intro 6106
dne 6107
subst 5991 5 17 6108 1635
intro 6109
mp 737 1635 1635
mp 3914 6111 1635
intro 6112
mp 5985 6110 6113
mp 743 1635 6114
intro 6115
gen 6116
mp 3916 1635 6117
intro 6118
dne 6119
intro 6120
mp 3917 1635 1635
intro 6122
intro 6123
mp 3919 1635 6124
intro 6125
dne 6126
mp 3917 6121 6127
intro 6128
mp 1184 1635 1635
intro 6130
intro 6131
mp 3919 1635 6132
intro 6133
dne 6134
mp 1184 6129 6135
intro 6136
mp 3921 1635 1635
intro 6138
intro 6139
mp 3923 1635 6140
intro 6141
dne 6142
mp 364 6143 1635
mp 3920 6137 6144
intro 6145
mp 994 1635 1635
intro 6147
intro 6148
mp 996 1635 6149
intro 6150
dne 6151
mp 994 6146 6152
intro 6153
mp 992 1635 1635
intro 6155
intro 6156
mp 996 1635 6157
intro 6158
dne 6159
mp 992 6154 6160
intro 6161
mp 997 6162 1635
mp 5983 1635 6163
intro 6164
gen 6165
mp 999 5979 6166
intro 6167
dne 6168
intro 6169
intro 6170
intro 6171
gen 6172
gen 6173
gen 6174
gen 6175
mp 1026 5972 6176
intro 6177
= 973 132
imp 6179 89
imp 428 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 234 6188
spec 985 5 1635
spec 6189 1 6190
spec 5484 1 5485
mp 102 6192 5133
subst 196 0 1 1635 5490
mp 196 1635 6194
intro 6195
mp 5114 6193 6196
mp 234 6191 6197
imp 5737 89
imp 1159 196
imp 753 89
all 6201
imp 6202 89
imp 364 6203
imp 6204 89
imp 6200 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
spec 6208 5 1635
imp 997 5899
imp 753 5808
all 6213
imp 5909 5822
all 6215
all 6216
spec 1008 117 1635
spec 6217 17 6218
spec 6214 5 6219
spec 6212 1 6220
mp 977 6221 1635
mp 1004 6211 6222
intro 6223
mp 6210 1635 6224
intro 6225
gen 6226
mp 979 1635 6227
intro 6228
dne 6229
mp 6199 1635 6230
intro 6231
gen 6232
mp 982 6198 6233
intro 6234
dne 6235
mp 1017 1635 6236
intro 6237
= 0 0
imp 196 6239
+ 3979 1
= 6241 17
imp 6242 89
imp 384 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 234 6248
imp 6249 89
imp 6240 6250
imp 6251 89
spec 1015 0 1635
intro 5490
mp 6240 1635 6254
spec 5115 1 5116
mp 234 6256 1635
mp 5113 6257 3501
intro 6258
dne 6259
intro 6260
mp 6249 6255 6261
intro 6262
mp 6252 6253 6263
intro 6264
mp 1017 1635 6265
intro 6266
mp 197 6238 6267
intro 6268
dne 6269
gen 6270
gen 6271
mp 1019 6178 6272
intro 6273
mp 988 1635 5148
spec 998 1 1635
mp 977 6276 1635
intro 6277
intro 6278
mp 1001 6275 6279
intro 6280
intro 6281
gen 6282
gen 6283
gen 6284
gen 6285
mp 1009 6274 6286
intro 6287
spec 342 1 1635
mp 234 6289 1635
imp 5731 89
all 6291
imp 6292 89
imp 5744 89
all 6294
imp 6295 89
subst 1033 5 198 1635 1732
= 7 173
imp 6298 89
all 6299
imp 6300 89
* 173 1
+ 6302 5
= 6303 132
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6301 6308
imp 6309 89
imp 6310 89
all 6311
spec 305 1 1635
spec 304 17 6313
= 7 566
imp 6315 89
all 6316
imp 6317 89
* 288 5
+ 6319 1
= 6320 369
imp 6321 89
imp 6318 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
= 7 568
imp 6331 89
all 6332
imp 6333 89
+ 573 1
= 6335 517
imp 6336 89
imp 6334 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
spec 6343 1 1635
imp 591 6305
imp 6347 89
spec 6325 5 1635
mp 591 1635 1635
mp 6304 6350 1635
intro 6351
mp 6348 6349 6352
intro 6353
mp 6327 6346 6354
intro 6355
mp 6345 1635 6356
intro 6357
gen 6358
mp 6306 1635 6359
intro 6360
dne 6361
intro 6362
mp 6307 1635 1635
intro 6364
intro 6365
mp 6309 1635 6366
intro 6367
dne 6368
mp 6307 6363 6369
intro 6370
mp 6301 1635 1635
intro 6372
intro 6373
mp 6309 1635 6374
intro 6375
dne 6376
mp 6301 6371 6377
intro 6378
mp 6310 6379 1635
mp 6330 1635 6380
intro 6381
gen 6382
mp 6312 6314 6383
intro 6384
dne 6385
subst 6296 198 5 6297 6386
mp 6293 1635 6387
intro 6388
gen 6389
mp 201 6290 6390
intro 6391
dne 6392
intro 6393
gen 6394
gen 6395
mp 986 6288 6396
intro 6397
= 5357 5603
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
+ 369 4442
= 5367 6405
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
+ 695 4499
+ 517 4501
= 6413 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
* 695 138
+ 524 6422
= 6423 6405
imp 6424 89
all 6425
imp 6426 89
spec 6419 140 1635
* 524 140
+ 517 6429
* 524 25
+ 132 6431
= 6430 6432
spec 6425 25 1635
= 6423 1
* 524 117
+ 517 6436
+ 6437 4379
* 695 132
+ 524 6439
* 695 17
+ 6440 6441
= 6442 1
* 524 17
+ 369 6444
+ 6445 4379
+ 517 6061
+ 6447 6441
= 6448 1
+ 5357 6444
+ 517 6441
+ 6451 6061
= 6452 1
+ 5603 6444
+ 5242 6061
= 6455 1
* 1 524
* 17 524
+ 6458 132
+ 6457 6459
* 695 140
+ 369 6461
= 1 6462
= 6462 1
+ 6457 6458
+ 132 6465
* 5 695
* 117 695
+ 6467 6468
+ 369 6469
= 6470 1
+ 132 6458
+ 6457 6472
+ 369 6468
+ 6467 6474
+ 6467 1
= 6475 6476
spec 4934 6458 4935
refl 6473
law 6479
subst 6477 6472 6459 6478 6480
+ 369 6476
+ 6467 3849
= 6482 6483
+ 517 8
+ 5 4805
= 6485 6486
all 6487
spec 34 132 1635
spec 6488 6457 6489
spec 6484 6458 6490
subst 6471 6473 6460 6481 6491
= 6462 3849
= 6461 1
* 524 42
* 695 935
= 6496 1
+ 4382 6444
+ 4440 6061
= 6499 1
+ 6457 6444
+ 6467 6061
= 6502 6476
* 1 695
= 4442 6504
spec 66 524 1635
spec 6505 17 6506
refl 6501
law 6508
subst 6503 6444 6458 6507 6509
+ 1 6061
= 6499 6511
spec 6505 1 6506
refl 6498
law 6514
subst 6512 4382 6457 6513 6515
subst 6500 6501 6465 6510 6516
* 695 8
+ 4440 4442
= 6518 6519
* 1333 8
+ 4499 4501
= 6521 6522
all 6523
spec 74 524 1635
spec 6524 1 6525
spec 6520 17 6526
subst 6497 6498 6465 6517 6527
= 6461 4442
spec 4261 1 4262
refl 6431
law 6531
subst 6529 25 42 6530 6532
subst 6494 6495 6465 6528 6533
refl 6432
law 6535
subst 6493 6431 6465 6534 6536
subst 6464 6466 6460 6492 6537
subst 6463 6432 6460 6538 6536
+ 6457 132
+ 6540 6458
+ 6467 369
+ 6542 6468
= 6543 1
+ 6542 1
= 6545 6483
* 17 1333
+ 6547 5
+ 6548 1
+ 6547 8
= 6549 6550
all 6551
spec 23 6457 1635
spec 6552 132 6553
spec 6546 6458 6554
subst 6544 6473 6460 6481 6555
+ 6540 6444
+ 6542 6061
= 6558 6545
refl 6557
law 6560
subst 6559 6444 6458 6507 6561
= 6455 6511
= 5242 1
+ 132 6457
spec 4934 6457 4935
= 5242 3849
refl 5603
law 6568
subst 6567 4382 6457 6513 6569
subst 6564 6565 6540 6566 6570
refl 6454
law 6572
subst 6563 5603 6540 6571 6573
subst 6456 6557 6541 6562 6574
subst 6456 6541 6460 6556 6575
subst 6456 6460 6432 6539 6576
= 6452 6511
refl 6450
law 6579
subst 6578 5357 5603 1635 6580
subst 6453 6454 6432 6577 6581
* 5 524
+ 6458 369
+ 6583 6584
= 1 6452
+ 6583 369
+ 6587 6458
* 17 695
+ 6589 517
+ 6590 6468
= 6591 1
+ 369 6458
+ 6583 6593
+ 517 6468
+ 6589 6595
+ 6589 1
= 6596 6597
spec 4990 6458 4991
refl 6594
law 6600
subst 6598 6593 6584 6599 6601
+ 6590 1
+ 6589 4805
= 6603 6604
* 117 1333
+ 6606 5
+ 6607 1
+ 6606 8
= 6608 6609
all 6610
spec 23 6583 1635
spec 6611 369 6612
spec 6605 6458 6613
subst 6592 6594 6585 6602 6614
+ 6587 6444
+ 6590 6061
= 6617 6603
refl 6616
law 6619
subst 6618 6444 6458 6507 6620
= 6451 1
+ 369 6583
spec 4990 6583 4991
= 6451 4805
spec 6505 5 6506
refl 5357
law 6627
subst 6625 4379 6583 6626 6628
subst 6622 6623 6587 6624 6629
subst 6578 5357 6587 6630 6580
subst 6453 6616 6588 6621 6631
subst 6453 6588 6585 6615 6632
subst 6586 6450 6585 6633 6580
+ 6584 6583
+ 6468 517
+ 6636 6589
= 6637 1
+ 6458 6587
+ 6468 6597
+ 6468 1
+ 6589 6641
= 6640 6642
* 132 1333
+ 6644 8
+ 6644 1
+ 5 6646
= 6645 6647
all 6648
spec 34 6458 1635
spec 6649 6583 6650
spec 6643 369 6651
+ 6458 6623
+ 517 6589
+ 6468 6654
= 6655 6641
refl 6653
law 6657
subst 6656 6623 6587 6624 6658
+ 6636 1
+ 6468 4805
= 6660 6661
+ 6644 5
+ 6663 1
= 6664 6645
all 6665
spec 23 6458 1635
spec 6666 369 6667
spec 6662 6583 6668
subst 6638 6653 6639 6659 6669
subst 6638 6639 6585 6652 6670
+ 6584 4379
+ 6636 6441
= 6673 6660
refl 6672
law 6675
subst 6674 4379 6583 6626 6676
+ 1 6441
= 6448 6678
= 6447 1
= 6447 4805
refl 6445
law 6682
subst 6681 6444 6458 6507 6683
subst 6680 6593 6584 6599 6684
refl 6446
law 6686
subst 6679 6445 6584 6685 6687
subst 6449 6672 6635 6677 6688
subst 6449 6635 6585 6671 6689
subst 6449 6585 6450 6634 6690
subst 6449 6450 6432 6582 6691
= 6442 6678
refl 6438
law 6694
subst 6693 6437 6445 1635 6695
subst 6443 6446 6432 6692 6696
* 117 524
+ 6698 517
+ 6583 6699
= 1 6442
+ 6699 6583
* 132 695
+ 6703 524
+ 6704 6589
= 6705 1
+ 6583 517
+ 6698 6707
+ 6703 6597
+ 6703 1
+ 6589 6710
= 6709 6711
* 369 1333
+ 6713 8
+ 6713 1
+ 5 6715
= 6714 6716
all 6717
spec 34 6698 1635
spec 6718 6583 6719
spec 6712 517 6720
+ 517 6583
+ 6698 6722
+ 524 6589
+ 6703 6724
= 6725 6710
= 2203 2213
spec 15 517 1635
spec 6727 6583 6728
refl 6723
law 6730
subst 6726 6722 6707 6729 6731
+ 6704 1
+ 6703 2203
= 6733 6734
+ 6713 5
+ 6736 1
= 6737 6714
all 6738
spec 23 6698 1635
spec 6739 517 6740
spec 6735 6583 6741
subst 6706 6723 6708 6732 6742
subst 6706 6708 6700 6721 6743
+ 6699 4379
+ 6704 6441
= 6746 6733
refl 6745
law 6748
subst 6747 4379 6583 6626 6749
= 6440 1
+ 517 6698
spec 6727 6698 6728
= 6440 2203
spec 6505 117 6506
refl 6437
law 6756
subst 6754 6436 6698 6755 6757
subst 6751 6752 6699 6753 6758
subst 6693 6437 6699 6759 6695
subst 6443 6745 6702 6750 6760
subst 6443 6702 6700 6744 6761
subst 6701 6438 6700 6762 6695
+ 6583 6698
+ 517 6764
+ 6589 6703
+ 524 6766
= 6767 1
+ 6583 6752
+ 524 6703
+ 6589 6770
= 6771 6597
refl 6769
law 6773
subst 6772 6752 6699 6753 6774
+ 524 6597
+ 6589 2203
= 6776 6777
+ 695 8
= 6779 2340
all 6780
spec 34 517 1635
spec 6781 6583 6782
spec 6778 6698 6783
subst 6768 6769 6700 6775 6784
= 6423 2203
= 6422 1
* 524 935
* 695 850
= 6789 1
+ 4379 6436
+ 6441 6439
= 6792 1
+ 6583 6436
+ 6589 6439
= 6795 6597
refl 6794
law 6797
subst 6796 6436 6698 6755 6798
+ 1 6439
= 6792 6800
refl 6791
law 6802
subst 6801 4379 6583 6626 6803
subst 6793 6794 6764 6799 6804
* 695 25
+ 6441 4442
= 6806 6807
spec 6524 5 6525
spec 6808 117 6809
subst 6790 6791 6764 6805 6810
= 6422 4442
refl 6429
law 6813
subst 6812 140 935 4860 6814
subst 6787 6788 6764 6811 6815
refl 6430
law 6817
subst 6786 6429 6764 6816 6818
subst 6435 6765 6700 6785 6819
subst 6435 6700 6438 6763 6820
subst 6435 6438 6432 6697 6821
mp 6433 6434 6822
intro 6823
mp 6427 6428 6824
intro 6825
mp 6421 1635 6826
intro 6827
gen 6828
mp 6401 1635 6829
intro 6830
dne 6831
mp 6412 1635 6832
intro 6833
gen 6834
mp 6404 1635 6835
intro 6836
dne 6837
mp 5610 1635 6838
intro 6839
gen 6840
mp 867 1635 6841
intro 6842
dne 6843
mp 5602 1635 6844
intro 6845
gen 6846
mp 870 1635 6847
intro 6848
dne 6849
intro 6850
intro 6851
gen 6852
gen 6853
gen 6854
gen 6855
mp 972 6398 6856
intro 6857
imp 269 755
imp 126 6859
spec 219 5 1635
spec 6860 1 6861
= 670 2948
imp 6863 89
all 6864
imp 6865 89
imp 6866 126
imp 966 6867
= 174 2641
imp 6869 89
all 6870
imp 6871 89
imp 6872 113
imp 5181 6873
all 6874
spec 943 17 1635
spec 6875 5 6876
spec 6868 1 6877
mp 886 6878 1635
= 118 935
imp 6880 89
all 6881
imp 6882 89
imp 640 4813
imp 1165 6884
spec 4822 17 4823
spec 6885 42 6886
mp 773 6887 1635
spec 6881 1 1635
mp 5860 6889 6530
intro 6890
mp 6883 6888 6891
mp 939 6879 6892
mp 113 6862 6893
= 7 853
imp 6895 89
all 6896
imp 6897 89
= 174 2948
imp 6899 89
all 6900
imp 6901 89
imp 6902 113
imp 959 6903
spec 6875 1 6876
spec 6904 5 6905
+ 17 851
+ 132 854
= 6907 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 966 6915
= 4618 5595
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 5181 6923
all 6924
spec 898 17 1635
spec 6925 5 6926
spec 6916 1 6927
mp 886 6928 1635
mp 895 6906 6929
= 118 853
imp 6931 89
all 6932
imp 6933 89
imp 640 191
imp 1184 6935
imp 113 4813
imp 1154 6937
all 6938
spec 130 198 1635
spec 6939 17 6940
spec 6936 1308 6941
mp 428 6942 1635
= 18 1308
spec 6932 5 1635
mp 6944 6945 4263
intro 6946
mp 6934 6943 6947
mp 6898 6930 6948
mp 209 6894 6949
intro 6950
intro 6951
intro 6952
gen 6953
gen 6954
gen 6955
mp 950 6858 6956
intro 6957
= 174 17
imp 6959 89
all 6960
imp 6961 89
spec 186 5 1635
= 2320 17
imp 6964 89
all 6965
imp 6966 89
= 670 850
imp 6968 89
all 6969
imp 6970 89
= 4921 5
imp 6972 89
all 6973
imp 6974 89
imp 6975 4813
imp 6971 6976
spec 4822 42 4823
spec 6977 5 6978
mp 939 6979 1635
imp 191 6975
imp 959 6981
+ 4549 1
= 6983 5
imp 6984 89
all 6985
imp 6986 89
imp 191 6987
imp 5181 6988
all 6989
spec 933 17 1635
spec 6990 1 6991
spec 6982 5 6992
mp 895 6993 6929
imp 277 428
spec 564 5 1635
spec 6995 1 6996
mp 205 6997 1635
mp 384 6994 6998
mp 6967 6980 6999
mp 6962 6963 7000
intro 7001
dne 7002
intro 7003
intro 7004
gen 7005
gen 7006
gen 7007
mp 944 6958 7008
intro 7009
= 25 173
imp 7011 89
all 7012
imp 7013 89
imp 4813 126
imp 3838 7015
= 133 17
imp 7017 89
all 7018
imp 7019 89
imp 113 640
imp 7020 7021
all 7022
spec 130 5 1635
spec 7023 6 7024
spec 7016 1 7025
spec 107 5 1635
mp 7014 7026 7027
mp 191 7028 1635
+ 4916 1
= 7030 17
imp 7031 89
all 7032
imp 7033 89
= 164 17
imp 7035 89
all 7036
imp 7037 89
= 7030 140
imp 7039 89
all 7040
imp 7041 89
= 4965 138
imp 7043 89
all 7044
imp 7045 89
= 139 5
imp 7047 89
all 7048
imp 7049 89
= 4965 5
imp 7051 89
all 7052
imp 7053 89
imp 7050 7054
imp 7046 7055
+ 369 517
+ 7057 1
= 7058 17
imp 7059 89
all 7060
imp 7061 89
= 7058 5
imp 7063 89
all 7064
imp 7065 89
imp 113 7066
imp 7062 7067
all 7068
spec 130 853 1635
spec 7069 25 7070
spec 7056 5 7071
= 118 117
imp 7073 89
all 7074
imp 7075 89
= 133 132
imp 7077 89
all 7078
imp 7079 89
= 4965 4836
imp 7081 89
all 7082
imp 7083 89
imp 3857 7084
imp 7080 7085
= 3849 369
imp 7087 89
all 7088
imp 7089 89
+ 1198 1
= 7091 480
imp 7092 89
all 7093
imp 7094 89
imp 113 7095
imp 7090 7096
all 7097
= 4805 117
imp 7099 89
all 7100
imp 7101 89
+ 4901 1
= 7103 140
imp 7104 89
all 7105
imp 7106 89
imp 113 7107
imp 7102 7108
all 7109
all 7110
spec 149 17 1635
spec 7111 17 7112
spec 7098 117 7113
spec 7086 1 7114
spec 97 17 1635
mp 7076 7115 7116
= 878 5
imp 7118 89
all 7119
imp 7120 89
= 854 5
imp 7122 89
all 7123
imp 7124 89
imp 197 3857
imp 7125 7126
spec 812 117 1635
spec 7127 1 7128
+ 138 854
= 863 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 7121
imp 7121 7137
imp 7139 89
imp 7138 7140
+ 1198 1119
= 1118 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 7125
imp 7125 7149
imp 7151 89
imp 7150 7152
imp 7153 89
+ 908 4382
= 5396 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
= 1119 5
imp 7163 89
all 7164
imp 7165 89
imp 7162 7166
imp 7166 7162
imp 7168 89
imp 7167 7169
imp 7170 89
all 7171
spec 923 117 1635
spec 7172 17 7173
spec 7154 1 7174
mp 7138 1635 1635
intro 7176
intro 7177
mp 7141 7175 7178
intro 7179
dne 7180
= 1 140
refl 25
law 7183
subst 7182 25 5 1635 7184
subst 5216 5 25 7185 1635
mp 7137 7181 7186
mp 7121 7129 7187
mp 197 7188 1635
mp 640 7117 7189
mp 7042 7072 7190
= 140 1
imp 7192 7050
spec 115 25 1635
spec 7193 5 7194
mp 110 7195 1635
mp 7038 7191 7196
intro 7197
imp 3846 6030
spec 194 17 1635
spec 7199 5 7200
mp 1154 7201 1635
= 4245 1
= 4245 118
subst 7204 0 1 3501 4251
subst 7203 25 5 1635 7205
subst 4857 4247 5 7206 4252
mp 37 7202 7207
intro 7208
mp 197 7198 7209
mp 7034 1635 7210
intro 7211
gen 7212
mp 112 7029 7213
intro 7214
dne 7215
intro 7216
intro 7217
gen 7218
gen 7219
gen 7220
mp 934 7010 7221
intro 7222
+ 0 878
= 887 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
+ 0 854
= 6907 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 7121
spec 848 17 1635
spec 7240 1 7241
+ 908 748
+ 4245 878
= 7243 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
+ 853 851
+ 4247 854
= 7252 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
= 951 7232
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7260 7267
+ 850 1117
+ 853 1119
= 7269 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
= 5341 5595
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7277 7284
all 7285
+ 850 4379
= 7287 4571
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
= 5182 4561
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7294 7301
all 7302
all 7303
spec 875 17 1635
spec 7304 1 7305
spec 7286 0 7306
spec 7268 5 7307
+ 1232 851
= 7309 952
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
= 1 4247
refl 3507
law 7318
subst 7317 3507 5 4120 7319
refl 8
law 7321
spec 6916 8 6927
mp 916 7323 1635
subst 6915 8 8 7322 7324
subst 7316 5 3507 7320 7325
mp 7251 7308 7326
mp 7231 7242 7327
intro 7328
mp 917 1635 7329
= 7243 888
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
+ 1232 854
= 6907 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7316 7345
spec 6925 8 6926
spec 7346 5 7347
+ 132 0
+ 7349 854
= 6907 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7267 7260
imp 7284 7277
all 7359
imp 7301 7294
all 7361
all 7362
spec 903 17 1635
spec 7363 1 7364
spec 7360 0 7365
spec 7358 5 7366
imp 7121 7239
spec 906 17 1635
spec 7368 1 7369
mp 827 7370 1635
mp 7231 7367 7371
subst 7357 8 8 7322 7372
subst 7316 3507 5 4120 7373
mp 7337 7348 7374
intro 7375
mp 918 7330 7376
intro 7377
gen 7378
gen 7379
gen 7380
mp 924 7223 7381
intro 7382
= 877 7224
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
+ 17 5769
= 7391 839
imp 7392 89
all 7393
imp 7394 89
spec 7388 0 1635
+ 0 70
= 5703 7397
spec 7393 1 1635
= 7391 1
= 153 1
+ 0 153
= 1 7402
= 7402 1
+ 0 5847
spec 3 5847 1635
= 7402 2
refl 7397
law 7408
subst 7407 70 5847 5854 7409
subst 7404 7405 5847 7406 7410
subst 7403 7397 5847 7411 7409
subst 7401 5847 7397 7412 5854
= 1 153
refl 70
law 7415
subst 7414 70 5 1635 7416
subst 755 70 7397 7413 7417
= 7391 25
refl 5703
law 7420
subst 7419 3983 0 5775 7421
subst 7400 3507 5 4120 7422
subst 7400 5 7397 7418 7423
mp 7398 7399 7424
intro 7425
mp 7395 7396 7426
intro 7427
mp 7390 1635 7428
intro 7429
gen 7430
mp 808 1635 7431
intro 7432
dne 7433
intro 7434
gen 7435
gen 7436
mp 907 7383 7437
intro 7438
+ 1247 1117
+ 4916 1119
= 7440 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
+ 2161 4379
+ 4945 4382
= 7449 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
* 517 17
+ 1247 7458
= 7459 7441
imp 7460 89
all 7461
imp 7462 89
spec 7455 5 1635
spec 7461 1 1635
= 7459 1
+ 17 863
+ 369 7458
+ 117 7468
= 7469 1
+ 17 864
+ 117 5341
= 7472 1
* 1 369
+ 7474 853
+ 4916 1117
= 1 7476
= 7476 1
+ 853 7474
* 5 517
+ 4916 7480
= 7481 1
+ 7474 117
+ 17 7483
+ 7480 1
+ 117 7485
+ 7480 118
= 7486 7487
+ 132 8
+ 5 133
= 7489 7490
all 7491
spec 34 17 1635
spec 7492 7474 7493
spec 7488 117 7494
+ 117 7474
+ 17 7496
+ 132 7480
+ 117 7498
= 7499 118
spec 4858 7474 4859
refl 7497
law 7502
subst 7500 7496 7483 7501 7503
+ 117 133
= 7030 7505
+ 4836 1
= 7507 7489
all 7508
spec 23 17 1635
spec 7509 117 7510
spec 7506 7474 7511
subst 7482 7497 7484 7504 7512
subst 7482 7484 7475 7495 7513
= 7476 7030
* 1 517
= 1119 7516
spec 66 369 1635
spec 7517 1 7518
refl 855
law 7520
subst 7515 854 7474 7519 7521
subst 7478 7479 7475 7514 7522
subst 7477 855 7475 7523 7521
= 7472 118
= 5341 1
= 5341 133
refl 864
law 7528
subst 7527 854 7474 7519 7529
subst 7526 7496 7483 7501 7530
refl 7471
law 7532
subst 7525 864 7483 7531 7533
subst 7473 7484 7475 7495 7534
subst 7473 7475 855 7524 7535
= 7469 118
refl 7467
law 7538
subst 7537 863 864 1635 7539
subst 7470 7471 855 7536 7540
* 5 369
+ 7542 850
= 1 7469
+ 7542 132
+ 17 7545
* 17 517
+ 7547 1
+ 117 7548
+ 7547 118
= 7549 7550
spec 7492 7542 7493
spec 7551 132 7552
= 7468 1
+ 132 7542
spec 4934 7542 4935
= 7468 3849
spec 7517 5 7518
refl 863
law 7559
subst 7557 851 7542 7558 7560
subst 7554 7555 7545 7556 7561
subst 7537 863 7545 7562 7539
subst 7470 7546 7543 7553 7563
subst 7544 7467 7543 7564 7539
+ 850 7542
+ 1247 7547
= 7567 1
+ 17 7555
+ 369 7547
+ 117 7570
= 7571 118
refl 7569
law 7573
subst 7572 7555 7545 7556 7574
+ 1247 1
+ 117 3849
= 7576 7577
spec 7509 132 7510
spec 7578 7542 7579
subst 7568 7569 7546 7575 7580
subst 7568 7546 7543 7553 7581
= 7459 7576
refl 852
law 7584
subst 7583 851 7542 7558 7585
subst 7466 7566 7543 7582 7586
subst 7466 7543 7467 7565 7587
subst 7466 7467 855 7541 7588
mp 856 7465 7589
intro 7590
mp 7463 7464 7591
intro 7592
mp 7457 1635 7593
intro 7594
gen 7595
mp 867 1635 7596
intro 7597
dne 7598
mp 7448 1635 7599
intro 7600
gen 7601
mp 870 1635 7602
intro 7603
dne 7604
intro 7605
gen 7606
gen 7607
gen 7608
gen 7609
mp 904 7439 7610
intro 7611
= 951 6908
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
= 5341 5217
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
spec 7624 1 1635
= 879 877
spec 7614 5 1635
+ 132 5796
= 1 7630
refl 877
law 7632
subst 7631 877 879 1635 7633
mp 7628 7629 7634
intro 7635
mp 7616 7627 7636
intro 7637
mp 7626 1635 7638
intro 7639
gen 7640
mp 882 1635 7641
intro 7642
dne 7643
mp 7619 1635 7644
intro 7645
gen 7646
mp 885 1635 7647
intro 7648
dne 7649
intro 7650
gen 7651
gen 7652
gen 7653
mp 899 7612 7654
intro 7655
= 7468 1120
imp 7657 89
all 7658
imp 7659 89
spec 5354 5 1635
spec 7658 1 1635
= 7467 7471
+ 1 7468
+ 1 5341
= 7664 7665
= 7468 5341
imp 7666 7667
+ 1 6437
= 7669 13
= 6437 5
imp 7670 7671
all 7672
spec 46 863 1635
spec 7673 864 7674
spec 7668 17 7675
= 1 7472
subst 7677 7471 7475 7535 7533
subst 7478 7475 7471 7678 7523
subst 7466 855 7471 7679 1635
= 1 7459
subst 7681 852 7543 7587 7585
subst 7470 7543 852 7682 7564
subst 7470 852 7471 7680 7683
mp 7663 7676 7684
mp 865 7662 7685
intro 7686
mp 7660 7661 7687
intro 7688
mp 5356 1635 7689
intro 7690
gen 7691
mp 858 1635 7692
intro 7693
dne 7694
mp 1127 1635 7695
intro 7696
gen 7697
mp 861 1635 7698
intro 7699
dne 7700
intro 7701
gen 7702
gen 7703
gen 7704
gen 7705
mp 876 7656 7706
intro 7707
= 878 117
imp 7709 89
all 7710
imp 7711 89
+ 117 151
= 878 7713
imp 7714 89
all 7715
imp 7716 89
= 878 151
imp 7718 89
all 7719
imp 7720 89
= 854 4836
imp 7722 89
all 7723
imp 7724 89
= 854 132
imp 7726 89
all 7727
imp 7728 89
imp 7725 7729
imp 7125 7730
= 1119 18
imp 7732 89
all 7733
imp 7734 89
= 1119 17
imp 7736 89
all 7737
imp 7738 89
imp 7735 7739
imp 7166 7740
all 7741
spec 836 117 1635
spec 7742 17 7743
spec 7731 153 7744
= 153 153
spec 7719 5 1635
refl 153
law 7748
mp 7746 7747 7749
intro 7750
mp 7721 7745 7751
= 243 838
spec 7715 1 1635
= 748 1
= 1 7713
refl 838
law 7757
subst 7756 838 839 1635 7758
+ 0 748
= 1 7760
= 7760 1
+ 0 5851
spec 3 5851 1635
= 7760 2
* 1 132
= 878 7766
spec 66 117 1635
spec 7767 1 7768
refl 839
law 7770
subst 7765 243 5851 7769 7771
subst 7762 7763 5851 7764 7772
subst 7761 839 5851 7773 7771
subst 7755 5851 839 7774 7769
subst 7755 839 838 7759 7775
mp 7753 7754 7776
intro 7777
mp 7717 7752 7778
mp 7712 1635 7779
intro 7780
gen 7781
mp 842 1635 7782
intro 7783
dne 7784
mp 247 1635 7785
intro 7786
gen 7787
mp 845 1635 7788
intro 7789
dne 7790
intro 7791
gen 7792
gen 7793
mp 849 7708 7794
intro 7795
= 243 1308
imp 7797 89
all 7798
imp 7799 89
= 878 17
imp 7801 89
all 7802
imp 7803 89
= 878 18
imp 7805 89
all 7806
imp 7807 89
imp 7808 7121
imp 7804 7809
= 854 17
imp 7811 89
all 7812
imp 7813 89
= 854 18
imp 7815 89
all 7816
imp 7817 89
imp 7818 7125
imp 7814 7819
all 7820
spec 831 17 1635
spec 7821 1 7822
spec 7810 5 7823
mp 827 7824 1635
spec 5860 1 5861
subst 7121 8 13 7826 1635
mp 7800 7825 7827
intro 7828
intro 7829
gen 7830
gen 7831
gen 7832
mp 837 7796 7833
intro 7834
= 878 908
imp 7836 89
all 7837
= 854 117
imp 7839 89
all 7840
imp 7841 89
+ 1232 1
= 7843 132
imp 7844 89
all 7845
imp 7846 89
spec 92 132 1635
subst 7166 0 17 5144 7848
intro 7849
= 118 0
imp 7851 89
all 7852
imp 7853 89
spec 818 17 1635
+ 0 132
= 7030 7856
imp 7857 89
all 7858
imp 7859 89
+ 0 5
= 7507 7861
imp 7862 89
all 7863
imp 7864 89
= 133 0
imp 7866 89
all 7867
imp 7868 89
imp 7865 7869
= 4968 18
imp 7871 89
all 7872
imp 7873 89
imp 7874 3853
all 7875
spec 171 17 1635
spec 7876 0 7877
spec 7870 117 7878
= 7843 7856
imp 7880 89
all 7881
imp 7882 89
= 7030 1232
imp 7884 89
all 7885
imp 7886 89
= 4965 1178
imp 7888 89
all 7889
imp 7890 89
+ 1178 1
= 7892 5
imp 7893 89
all 7894
imp 7895 89
imp 7896 7054
imp 7891 7897
+ 0 117
spec 7069 908 7070
spec 7898 7899 7900
= 853 908
= 4916 1
imp 7903 7054
spec 115 853 1635
spec 7904 908 7905
spec 4858 17 4859
refl 908
law 7908
subst 4194 908 853 7907 7909
mp 7902 7906 7910
mp 7887 7901 7911
= 133 7856
imp 7913 89
all 7914
imp 7915 89
= 7892 369
imp 7917 89
all 7918
imp 7919 89
imp 3857 7896
imp 7920 7921
+ 1186 1
= 7923 17
imp 7924 89
all 7925
imp 7926 89
= 7923 5
imp 7928 89
all 7929
imp 7930 89
imp 113 7931
imp 7927 7932
all 7933
spec 130 908 1635
spec 7934 117 7935
spec 7922 7899 7936
mp 7847 7937 1635
= 117 7899
imp 3088 3857
spec 115 117 1635
spec 7940 7899 7941
= 1 7856
spec 3 117 1635
refl 7899
law 7945
subst 7943 7899 117 7944 7946
mp 7939 7942 7947
mp 7916 7938 7948
mp 7883 7912 7949
mp 7860 7879 7950
mp 7854 7855 7951
mp 767 7850 7952
intro 7953
= 6004 132
imp 7955 89
all 7956
imp 7957 89
= 7843 851
imp 7959 89
all 7960
imp 7961 89
= 7892 7458
imp 7963 89
all 7964
imp 7965 89
+ 7458 1
= 7967 5
imp 7968 89
all 7969
imp 7970 89
imp 7971 7896
imp 7966 7972
spec 7934 878 7935
spec 7973 117 7974
= 908 878
= 1232 1
imp 7977 7896
spec 115 908 1635
spec 7978 878 7979
= 1 851
refl 878
law 7982
subst 7981 878 908 1635 7983
mp 7976 7980 7984
mp 7962 7975 7985
= 5797 132
imp 7987 89
all 7988
imp 7989 89
= 6004 5796
imp 7991 89
all 7992
imp 7993 89
* 517 117
= 7967 7995
imp 7996 89
all 7997
imp 7998 89
+ 7995 1
= 8000 5
imp 8001 89
all 8002
imp 8003 89
imp 8004 7971
imp 7999 8005
+ 6436 1
= 8007 17
imp 8008 89
all 8009
imp 8010 89
= 8007 5
imp 8012 89
all 8013
imp 8014 89
imp 113 8015
imp 8011 8016
all 8017
spec 130 878 1635
spec 8018 748 8019
spec 8006 117 8020
= 4805 517
imp 8022 89
all 8023
imp 8024 89
= 7967 1117
imp 8026 89
all 8027
imp 8028 89
imp 113 8029
imp 8025 8030
= 2203 524
imp 8032 89
all 8033
imp 8034 89
+ 6444 1
= 8036 4379
imp 8037 89
all 8038
imp 8039 89
imp 113 8040
imp 8035 8041
all 8042
= 2272 117
imp 8044 89
all 8045
imp 8046 89
+ 6441 1
= 8048 153
imp 8049 89
all 8050
imp 8051 89
imp 113 8052
imp 8047 8053
all 8054
all 8055
spec 162 132 1635
spec 8056 132 8057
spec 8043 1 8058
spec 8031 5 8059
spec 97 132 1635
mp 7090 8060 8061
imp 277 269
spec 211 5 1635
spec 8063 1 8064
mp 205 8065 1635
mp 209 8062 8066
mp 7994 8021 8067
= 748 117
= 5796 1
imp 8070 8004
spec 115 748 1635
spec 8071 117 8072
mp 8069 8073 1635
mp 7990 8068 8074
mp 7958 7986 8075
mp 7847 7954 8076
mp 7842 1635 8077
intro 8078
= 1119 132
imp 8080 89
all 8081
imp 8082 89
spec 8081 1 1635
= 6908 1232
+ 1 1117
= 8086 2240
= 1117 132
imp 8087 8088
+ 1 6444
= 8090 13
= 6444 5
imp 8091 8092
all 8093
spec 46 854 1635
spec 8094 117 8095
spec 8089 132 8096
= 1118 1
+ 5796 854
+ 7995 1117
= 8100 1
* 369 25
* 517 140
= 8103 1
= 8103 1119
refl 8102
law 8106
subst 8105 25 5 1635 8107
subst 8104 851 1232 1635 8108
= 1 8103
* 517 118
+ 7995 1119
= 8111 8112
* 524 8
+ 4379 4382
= 8114 8115
all 8116
spec 74 369 1635
spec 8117 17 8118
spec 8113 1 8119
subst 8110 8102 8099 8120 8107
subst 8101 8102 1232 8109 8121
= 1118 8086
= 1 7995
refl 5796
law 8125
subst 8124 5796 132 1635 8126
refl 6908
law 8128
subst 8123 132 5796 8127 8129
subst 8098 8099 1232 8122 8130
mp 8085 8097 8131
mp 7839 8084 8132
intro 8133
mp 8083 1635 8134
intro 8135
gen 8136
mp 112 1635 8137
intro 8138
dne 8139
mp 7842 1635 8140
intro 8141
mp 205 8079 8142
intro 8143
dne 8144
mp 7842 1635 8145
intro 8146
gen 8147
mp 7838 1635 8148
intro 8149
dne 8150
mp 7804 1635 8151
intro 8152
gen 8153
mp 246 1635 8154
intro 8155
dne 8156
intro 8157
intro 8158
gen 8159
gen 8160
gen 8161
mp 832 7835 8162
intro 8163
spec 219 1 1635
spec 218 0 8165
mp 817 8166 1635
mp 102 8167 5133
intro 8168
gen 8169
mp 819 8164 8170
intro 8171
= 5724 17
imp 8173 89
all 8174
imp 8175 89
= 118 153
imp 8177 89
all 8178
imp 8179 89
= 133 151
imp 8181 89
all 8182
imp 8183 89
= 152 5
imp 8185 89
all 8186
imp 8187 89
imp 8188 640
imp 8184 8189
spec 3860 70 3861
spec 8190 5 8191
= 133 748
imp 8193 89
all 8194
imp 8195 89
imp 234 8196
spec 264 17 1635
spec 8197 1 8198
mp 234 8199 6197
mp 8180 8192 8200
imp 7401 8188
spec 115 70 1635
spec 8202 5 8203
mp 806 8204 1635
mp 8176 8201 8205
intro 8206
= 153 243
subst 8208 1 0 1635 7416
subst 7401 3983 0 5775 8209
subst 755 70 0 8210 7417
mp 987 1635 8211
intro 8212
mp 197 8207 8213
mp 122 1635 8214
intro 8215
gen 8216
mp 808 1635 8217
intro 8218
dne 8219
intro 8220
intro 8221
gen 8222
gen 8223
mp 813 8172 8224
intro 8225
imp 1165 776
imp 8227 89
imp 2224 89
imp 109 8229
+ 748 117
= 8231 369
imp 8232 89
imp 3666 8233
imp 8234 89
+ 5796 132
= 8236 517
imp 8237 89
imp 1231 8238
imp 8239 89
imp 3088 89
imp 37 8241
imp 8242 89
imp 6008 8243
imp 8240 8244
= 1753 524
imp 8246 89
all 8247
imp 8248 89
+ 7995 369
= 8250 524
imp 8251 89
imp 8249 8252
imp 8253 89
imp 2480 89
imp 754 8255
imp 8256 89
imp 6028 8257
imp 8254 8258
all 8259
* 524 132
+ 8261 17
= 8262 695
imp 8263 89
imp 6039 8264
imp 8265 89
imp 6049 6011
imp 8266 8267
all 8268
all 8269
spec 6080 5 6096
spec 8270 117 8271
spec 8260 1 8272
spec 8245 17 8273
mp 8235 8274 1635
mp 5985 8275 1635
mp 2224 1635 1635
intro 8277
intro 8278
mp 8230 8276 8279
intro 8280
dne 8281
intro 8282
mp 5985 8283 6113
mp 2224 1635 8284
intro 8285
gen 8286
mp 3916 1635 8287
intro 8288
dne 8289
intro 8290
mp 3917 8291 6127
intro 8292
mp 1184 8293 6135
intro 8294
= 0 117
imp 8296 89
spec 5484 117 5485
mp 1714 8298 1769
subst 196 0 117 1635 5490
mp 1159 1635 8300
intro 8301
mp 8297 8299 8302
mp 364 6143 8303
mp 3920 8295 8304
intro 8305
mp 1165 1635 1635
mp 775 8307 1635
intro 8308
mp 8228 8306 8309
mp 37 1635 8310
intro 8311
gen 8312
mp 777 1635 8313
intro 8314
dne 8315
intro 8316
mp 778 1635 1635
intro 8318
intro 8319
mp 780 1635 8320
intro 8321
dne 8322
mp 778 8317 8323
intro 8324
mp 773 1635 1635
intro 8326
intro 8327
mp 780 1635 8328
intro 8329
dne 8330
mp 773 8325 8331
intro 8332
mp 782 1635 1635
intro 8334
intro 8335
mp 784 1635 8336
intro 8337
dne 8338
mp 498 8339 5930
mp 781 8333 8340
mp 109 1635 8341
intro 8342
subst 1259 1 117 5946 3500
mp 769 1635 1635
intro 8345
intro 8346
mp 784 1635 8347
intro 8348
dne 8349
mp 767 8350 1635
subst 755 117 1 8344 8351
mp 109 1635 8352
intro 8353
mp 5886 8343 8354
intro 8355
dne 8356
intro 8357
intro 8358
gen 8359
gen 8360
gen 8361
gen 8362
mp 805 8226 8363
intro 8364
= 369 198
imp 8366 89
all 8367
spec 342 132 1635
= 221 288
imp 8370 89
all 8371
imp 8372 89
= 221 566
imp 8374 89
all 8375
imp 8376 89
imp 3846 234
imp 8377 8378
spec 5126 173 5127
spec 8379 132 8380
spec 5130 17 5131
mp 5923 8382 5925
mp 8373 8381 8383
intro 6111
intro 8385
mp 742 1635 8386
intro 8387
dne 8388
mp 737 8384 8389
mp 1091 8369 8390
= 132 17
imp 754 89
imp 8392 8393
imp 8394 89
= 567 6
imp 8396 89
all 8397
imp 8398 89
* 198 132
+ 8400 117
= 8401 517
imp 8402 89
imp 8399 8403
imp 8404 89
* 198 17
+ 8406 5
= 8407 517
imp 8408 89
imp 178 8409
imp 8410 89
= 3849 117
imp 8412 89
all 8413
imp 8414 89
= 8 517
imp 8416 89
all 8417
imp 8418 89
imp 8419 2480
imp 4809 8420
spec 219 132 1635
spec 8421 17 8422
= 670 173
imp 8424 89
all 8425
imp 8426 89
* 6 117
+ 8428 17
= 8429 524
+ 58 132
= 8431 524
imp 8432 368
imp 8430 8433
imp 8427 8434
= 567 288
imp 8436 89
all 8437
imp 8438 89
* 173 5
+ 8440 117
= 8441 695
+ 6302 369
= 8443 695
imp 8444 209
imp 8442 8445
imp 8439 8446
all 8447
= 1227 566
imp 8449 89
all 8450
imp 8451 89
+ 6319 132
= 8453 1333
= 592 1333
imp 8455 209
imp 8454 8456
imp 8452 8457
all 8458
all 8459
= 574 1340
= 577 1340
imp 8462 209
imp 8461 8463
imp 572 8464
all 8465
all 8466
all 8467
= 574 1291
= 577 1291
imp 8470 209
imp 8469 8471
imp 572 8472
all 8473
all 8474
all 8475
all 8476
spec 586 517 1635
spec 8477 1 8478
spec 8468 5 8479
spec 8460 117 8480
spec 8448 17 8481
spec 8435 132 8482
mp 178 8483 1635
mp 8408 8484 1635
mp 8402 8485 1635
mp 8415 8423 8486
= 1227 173
imp 8488 89
all 8489
imp 8490 89
+ 1543 132
= 8492 524
+ 58 17
= 8494 524
imp 8495 8419
imp 8493 8496
imp 8491 8497
= 1753 288
imp 8499 89
all 8500
imp 8501 89
+ 8440 369
= 8503 695
+ 6302 117
= 8505 695
imp 8506 209
imp 8504 8507
imp 8502 8508
all 8509
= 2121 566
imp 8511 89
all 8512
imp 8513 89
+ 6319 517
= 8515 1333
imp 8516 8456
imp 8514 8517
all 8518
all 8519
spec 8468 117 8479
spec 8520 5 8521
spec 8510 132 8522
spec 8498 17 8523
mp 8399 8524 1635
mp 8402 8525 1635
mp 8408 8526 1635
mp 1461 8487 8527
mp 8392 1635 8528
+ 8400 5
= 8401 8530
= 2240 42
imp 8532 8392
= 4911 13
imp 8534 6029
all 8535
spec 46 117 1635
spec 8536 5 8537
spec 8533 8400 8538
= 8492 1
= 8429 8494
subst 2232 132 17 8528 2234
refl 8407
law 8543
subst 8541 17 132 8542 8544
= 1 8429
subst 8546 8407 517 1635 8544
subst 2259 8407 8530 8545 8547
subst 8540 517 8530 8548 1635
mp 8531 8539 8549
mp 754 8529 8550
intro 8551
intro 8552
mp 8408 1635 1635
intro 8554
intro 8555
mp 8410 1635 8556
intro 8557
dne 8558
mp 8408 8553 8559
intro 8560
mp 178 1635 1635
intro 8562
intro 8563
mp 8410 1635 8564
intro 8565
dne 8566
mp 178 8561 8567
intro 8568
+ 5851 17
= 8570 524
imp 8571 89
imp 4813 8572
imp 8573 89
subst 8574 369 198 1635 1635
mp 8411 8569 8575
intro 8576
mp 8402 1635 1635
intro 8578
intro 8579
mp 8404 1635 8580
intro 8581
dne 8582
mp 8402 8577 8583
intro 8584
mp 8399 1635 1635
intro 8586
intro 8587
mp 8404 1635 8588
intro 8589
dne 8590
mp 8399 8585 8591
intro 8592
+ 7474 132
= 8594 524
imp 8595 89
imp 1749 8596
imp 8597 89
subst 8598 369 198 1635 1635
mp 8405 8593 8599
mp 8395 1635 8600
intro 8601
gen 8602
mp 8368 8391 8603
intro 8604
dne 8605
intro 8606
intro 8607
gen 8608
gen 8609
gen 8610
gen 8611
gen 8612
gen 8613
mp 766 8365 8614
intro 8615
= 670 6
imp 8617 89
all 8618
imp 8619 89
imp 8620 126
spec 257 5 1635
spec 8621 1 8622
imp 756 4813
imp 126 8624
spec 215 5 1635
spec 8625 198 8626
mp 725 8627 1635
mp 200 8628 1635
mp 178 8623 8629
intro 8630
intro 8631
mp 727 1635 8632
spec 7023 1 7024
spec 128 198 8634
mp 200 1635 1635
mp 113 8635 8636
spec 107 1 1635
mp 107 8637 8638
mp 725 1635 8639
intro 8640
imp 755 126
spec 115 5 1635
spec 8642 198 8643
mp 199 8644 1635
mp 725 1635 8645
intro 8646
mp 200 8641 8647
intro 8648
dne 8649
intro 8650
mp 728 8633 8651
intro 8652
gen 8653
gen 8654
mp 733 8616 8655
intro 8656
imp 368 273
imp 234 8658
all 8659
= 7091 5
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 8660 8665
imp 8666 89
imp 8667 89
imp 234 8668
imp 8669 89
imp 8670 89
all 8671
+ 1202 1
= 8673 5
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 276 8678
imp 8679 89
imp 8680 89
imp 234 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
spec 286 118 1635
spec 8686 5 8687
* 568 5
s 8689
= 567 8690
imp 8691 89
all 8692
imp 8693 89
* 1 8690
+ 8695 132
= 17 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 8694 8701
imp 8702 89
* 173 695
s 8704
= 7 8705
imp 8706 89
all 8707
imp 8708 89
* 1 8705
+ 8710 5
= 1333 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8709 8716
imp 8717 89
imp 8718 330
imp 4409 8719
all 8720
all 8721
imp 8722 89
imp 8703 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 704 655
imp 688 8732
all 8733
all 8734
imp 8735 89
all 8736
= 8 369
imp 8738 89
all 8739
imp 8740 89
imp 8741 273
imp 234 8742
all 8743
imp 8718 655
imp 4409 8745
all 8746
all 8747
imp 8748 89
all 8749
imp 8750 89
imp 4809 8751
imp 8744 8752
imp 234 8753
* 173 1333
s 8755
= 7 8756
imp 8757 89
all 8758
imp 8759 89
* 1 8756
+ 8761 5
= 1340 8762
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 8760 8767
imp 8768 89
imp 8769 655
imp 516 8770
all 8771
all 8772
imp 8773 89
all 8774
imp 8775 89
imp 4887 8776
imp 276 8777
imp 234 8778
all 8779
= 1291 526
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 523 8785
imp 8786 89
imp 8787 655
imp 516 8788
all 8789
all 8790
imp 8791 89
all 8792
imp 8793 89
imp 2280 8794
imp 276 8795
imp 234 8796
all 8797
all 8798
spec 668 132 1635
spec 8799 117 8800
spec 8780 17 8801
spec 8754 1 8802
mp 234 8803 1635
mp 8660 8804 1635
= 3849 1198
imp 8806 89
all 8807
imp 8808 89
= 4805 1202
imp 8810 89
all 8811
imp 8812 89
imp 8677 4809
imp 8813 8814
spec 4890 4836 4891
spec 8815 1 8816
= 4836 4836
spec 8807 5 1635
refl 4836
law 8820
mp 8818 8819 8821
intro 8822
mp 8809 8817 8823
mp 8664 8824 1635
mp 3857 8805 8825
* 1752 5
s 8827
= 1227 8828
imp 8829 89
all 8830
imp 8831 89
* 1 8828
+ 8833 369
= 17 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8832 8839
imp 8840 89
imp 8769 330
imp 4469 8842
all 8843
all 8844
imp 8845 89
imp 8841 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
* 568 117
s 8855
= 567 8856
imp 8857 89
all 8858
imp 8859 89
* 1 8856
+ 8861 132
= 5 8862
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 8860 8867
imp 8868 89
= 7 386
imp 8870 89
all 8871
imp 8872 89
* 1 386
+ 8874 5
= 132 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8873 8880
imp 8881 89
= 117 8875
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 8873 8887
imp 8888 89
imp 8882 8889
imp 4409 8890
all 8891
all 8892
imp 8893 89
imp 8869 8894
imp 8895 89
imp 8896 89
all 8897
imp 8741 421
imp 234 8899
all 8900
imp 8419 502
imp 234 8902
all 8903
* 1752 132
s 8905
= 174 8906
imp 8907 89
all 8908
imp 8909 89
* 1 8906
+ 8911 17
= 5 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8910 8917
imp 8918 89
= 369 526
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 523 8924
imp 8925 89
imp 8926 540
imp 4469 8927
all 8928
all 8929
imp 8930 89
imp 8919 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 269 8936
imp 8904 8937
imp 498 8938
imp 269 373
imp 234 8940
all 8941
= 174 389
imp 8943 89
all 8944
imp 8945 89
+ 1498 17
= 5 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8946 8952
imp 8953 89
= 517 697
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 694 8959
imp 8960 89
= 117 697
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 694 8966
imp 8967 89
imp 8961 8968
imp 516 8969
all 8970
all 8971
imp 8972 89
imp 8954 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 368 8978
imp 8942 8979
imp 364 8980
all 8981
spec 556 1 1635
spec 555 5 8983
spec 8982 117 8984
spec 8939 17 8985
mp 230 8986 1635
mp 8901 8987 1635
= 8673 17
imp 8989 89
all 8990
imp 8991 89
= 118 1202
imp 8993 89
all 8994
imp 8995 89
= 133 4292
imp 8997 89
all 8998
imp 8999 89
+ 4292 1
= 9001 5
imp 9002 89
all 9003
imp 9004 89
imp 9005 640
imp 9000 9006
spec 3860 1198 3861
spec 9007 5 9008
= 4549 1198
spec 8994 369 1635
spec 4261 369 4262
mp 9010 9011 9012
intro 9013
mp 8996 9009 9014
mp 8992 9015 1635
mp 122 8988 9016
* 2120 5
s 9018
= 1753 9019
imp 9020 89
all 9021
imp 9022 89
* 1 9019
+ 9024 517
= 17 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 9023 9030
imp 9031 89
= 174 1333
imp 9033 89
all 9034
imp 9035 89
* 173 1340
s 9037
= 7 9038
imp 9039 89
all 9040
imp 9041 89
* 1 9038
+ 9043 5
= 1291 9044
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
imp 9042 9049
imp 9050 89
imp 9051 330
imp 9036 9052
all 9053
all 9054
imp 9055 89
imp 9032 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
spec 9062 1 1635
imp 8718 8889
imp 4409 9066
all 9067
all 9068
imp 9069 89
imp 8869 9070
imp 9071 89
spec 8849 17 1635
mp 8869 1635 1635
= 369 3434
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 3433 9079
imp 9080 89
= 132 3434
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 3433 9086
imp 9087 89
imp 9081 9088
imp 6039 9089
= 369 697
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 694 9095
imp 9096 89
imp 8961 9097
imp 9036 9098
all 9099
spec 9100 5 1635
spec 9090 1 9101
mp 4409 9102 1635
imp 1427 9081
imp 6039 9104
imp 9051 8961
imp 9036 9106
all 9107
spec 9108 5 1635
spec 9105 1 9109
mp 4409 9110 1635
mp 8718 9111 1635
mp 8882 9103 9112
intro 9113
intro 9114
gen 9115
gen 9116
mp 9069 9074 9117
intro 9118
mp 9072 9073 9119
intro 9120
mp 8851 9065 9121
intro 9122
intro 9123
mp 8893 1635 1635
intro 9125
intro 9126
mp 8895 1635 9127
intro 9128
dne 9129
mp 8893 9124 9130
intro 9131
intro 9074
intro 9133
mp 8895 1635 9134
intro 9135
dne 9136
mp 8869 9132 9137
intro 9138
mp 8896 9139 1635
mp 9064 1635 9140
intro 9141
gen 9142
mp 8898 9017 9143
intro 9144
dne 9145
mp 8854 1635 9146
intro 9147
gen 9148
mp 8737 8826 9149
intro 9150
dne 9151
intro 9152
mp 8664 1635 1635
intro 9154
intro 9155
mp 8666 1635 9156
intro 9157
dne 9158
mp 8664 9153 9159
intro 9160
mp 8660 1635 1635
intro 9162
intro 9163
mp 8666 1635 9164
intro 9165
dne 9166
mp 8660 9161 9167
intro 9168
mp 8667 1635 1635
intro 9170
intro 9171
mp 8669 1635 9172
intro 9173
dne 9174
mp 8667 9169 9175
intro 9176
mp 234 1635 1635
intro 9178
intro 9179
mp 8669 1635 9180
intro 9181
dne 9182
mp 234 9177 9183
intro 9184
mp 8670 9185 1635
mp 8731 1635 9186
intro 9187
gen 9188
mp 8672 8688 9189
intro 9190
dne 9191
gen 9192
gen 9193
gen 9194
gen 9195
mp 721 8657 9196
intro 9197
imp 704 8889
imp 1184 9199
all 9200
all 9201
imp 9202 89
all 9203
imp 9204 89
imp 269 9205
all 9206
= 25 17
imp 9208 89
all 9209
imp 9210 89
spec 9206 5 1635
spec 97 5 1635
mp 9211 9212 9213
intro 9214
= 174 566
imp 9216 89
all 9217
imp 9218 89
imp 9219 9199
all 9220
all 9221
imp 9222 89
all 9223
imp 9224 89
imp 428 9225
imp 9206 9226
all 9227
= 174 0
imp 9229 89
all 9230
imp 9231 89
imp 9232 656
all 9233
all 9234
imp 9235 89
all 9236
imp 9237 89
imp 3327 9238
ind 9206
= 517 8875
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 8873 9245
imp 9246 89
= 0 323
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 312 9252
imp 9253 89
imp 9247 9254
imp 9232 9255
all 9256
all 9257
spec 9236 0 1635
= 670 0
imp 9260 89
all 9261
imp 9262 89
imp 102 4813
imp 9263 9264
spec 4822 0 4823
spec 9265 5 9266
mp 9232 9267 1635
spec 102 5 1635
mp 3327 9268 9269
mp 6962 6963 9270
intro 9271
dne 9272
intro 9273
intro 9274
gen 9275
gen 9276
mp 9258 9259 9277
intro 9278
intro 9279
mp 9239 9240 9280
mp 269 1635 1635
= 174 568
imp 9283 89
all 9284
imp 9285 89
imp 8718 540
imp 9286 9287
all 9288
all 9289
imp 9290 89
all 9291
imp 9292 89
imp 3441 89
all 9294
imp 704 89
all 9296
imp 9297 89
= 1333 323
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 312 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
all 9308
spec 340 369 1635
spec 9309 132 9310
spec 9298 5 9311
= 174 1752
imp 9313 89
all 9314
imp 9315 89
imp 8769 8968
imp 9316 9317
all 9318
all 9319
imp 9320 89
all 9321
imp 9322 89
* 566 369
s 9324
= 174 9325
imp 9326 89
all 9327
imp 9328 89
* 1 9325
+ 9330 17
= 5 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9329 9336
imp 9337 89
imp 9097 8968
imp 688 9339
all 9340
all 9341
imp 9342 89
imp 9338 9343
imp 9344 89
imp 9345 89
all 9346
= 59 517
imp 9348 89
all 9349
imp 9350 89
imp 8741 9351
imp 234 9352
all 9353
* 568 517
s 9355
= 174 9356
imp 9357 89
all 9358
imp 9359 89
* 1 9356
+ 9361 17
= 5 9362
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 9360 9367
imp 9368 89
= 517 8711
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
imp 8709 9374
imp 9375 89
= 117 8711
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 8709 9381
imp 9382 89
imp 9376 9383
imp 4409 9384
all 9385
all 9386
imp 9387 89
imp 9369 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 8741 9393
imp 9354 9394
imp 1091 9395
= 59 524
imp 9397 89
all 9398
imp 9399 89
imp 269 9400
imp 234 9401
all 9402
= 5 1450
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 1449 9408
imp 9409 89
= 524 8762
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 8760 9415
imp 9416 89
= 117 8762
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 8760 9422
imp 9423 89
imp 9417 9424
imp 516 9425
all 9426
all 9427
imp 9428 89
imp 9410 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 8419 9434
imp 9403 9435
imp 1241 9436
all 9437
= 695 526
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 523 9443
imp 9444 89
imp 9445 540
imp 516 9446
all 9447
all 9448
imp 9449 89
imp 512 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 269 9455
imp 505 9456
imp 498 9457
all 9458
all 9459
spec 556 5 1635
spec 9460 117 9461
spec 9438 17 9462
spec 9396 1 9463
mp 364 9464 1635
= 8 524
imp 9466 89
all 9467
imp 9468 89
imp 9469 9351
imp 234 9470
spec 9471 1 1635
mp 234 9472 1635
= 133 517
imp 9474 89
all 9475
imp 9476 89
= 25 369
imp 9478 89
all 9479
imp 9480 89
imp 3857 113
imp 9481 9482
spec 130 1 1635
spec 129 117 9484
spec 9483 369 9485
mp 368 9486 1635
mp 9477 9487 1635
mp 8419 9473 9488
intro 9489
intro 9490
gen 9491
mp 376 9465 9492
= 2203 132
imp 9494 89
all 9495
imp 9496 89
= 25 695
imp 9498 89
all 9499
imp 9500 89
imp 2280 113
imp 9501 9502
spec 129 517 9484
spec 9503 117 9504
* 566 524
s 9506
= 7 9507
imp 9508 89
all 9509
imp 9510 89
* 1 9507
+ 9512 5
= 695 9513
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 9511 9518
imp 9519 89
= 8 695
imp 9521 89
all 9522
imp 9523 89
imp 9520 9524
= 8 1333
imp 9526 89
all 9527
imp 9528 89
imp 8718 9529
all 9530
= 1340 323
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 312 9536
imp 9537 89
= 8 1340
imp 9539 89
all 9540
imp 9541 89
imp 9538 9542
all 9543
all 9544
spec 561 517 1635
spec 9545 369 9546
spec 9531 17 9547
spec 9525 1 9548
mp 3441 9549 1635
mp 9469 9505 9550
mp 9497 9551 1635
mp 368 9493 9552
= 174 2120
imp 9554 89
all 9555
imp 9556 89
imp 9051 9383
imp 9557 9558
all 9559
all 9560
imp 9561 89
all 9562
imp 9563 89
spec 9562 1 1635
imp 3940 89
= 517 3614
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 3613 9571
imp 9572 89
= 132 3614
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 3613 9578
imp 9579 89
imp 9573 9580
imp 3761 9581
= 369 8762
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 8760 9587
imp 9588 89
imp 9417 9589
imp 4469 9590
all 9591
spec 9592 5 1635
spec 9582 1 9593
mp 688 9594 1635
= 7 3763
imp 9596 89
all 9597
imp 9598 89
+ 3768 5
= 1291 9600
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 9599 9605
imp 9606 89
imp 9607 9573
imp 3761 9608
* 173 1291
s 9610
= 7 9611
imp 9612 89
all 9613
imp 9614 89
* 1 9611
+ 9616 5
= 1298 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9615 9622
imp 9623 89
imp 9624 9417
imp 4469 9625
all 9626
spec 9627 5 1635
spec 9609 1 9628
mp 688 9629 1635
mp 8769 9630 1635
mp 9097 9595 9631
intro 9632
= 25 517
imp 9634 89
all 9635
imp 9636 89
spec 8625 369 8626
spec 8621 369 8622
mp 9316 9639 1635
mp 9637 9638 9640
mp 9566 9641 1635
mp 688 9633 9642
mp 8968 1635 9643
intro 9644
= 174 3802
imp 9646 89
all 9647
imp 9648 89
+ 3807 17
= 132 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9649 9655
imp 9656 89
subst 1033 5 369 1635 1732
* 1752 1333
s 9659
= 7 9660
imp 9661 89
all 9662
imp 9663 89
* 1 9660
+ 9665 5
= 1340 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9664 9671
imp 9672 89
* 2120 695
s 9674
= 7 9675
imp 9676 89
all 9677
imp 9678 89
* 1 9675
+ 9680 5
= 132 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9679 9686
imp 9687 89
= 567 9660
imp 9689 89
all 9690
imp 9691 89
+ 9665 132
= 1340 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9692 9698
imp 9699 89
* 2120 1340
s 9701
= 1227 9702
imp 9703 89
all 9704
imp 9705 89
* 1 9702
+ 9707 369
= 1291 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9706 9713
imp 9714 89
= 7 9702
imp 9716 89
all 9717
imp 9718 89
+ 9707 5
= 1291 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9719 9725
imp 9726 89
imp 9727 3088
imp 9715 9728
* 2155 1291
s 9730
= 174 9731
imp 9732 89
all 9733
imp 9734 89
* 1 9731
+ 9736 17
= 1298 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9735 9742
imp 9743 89
= 7 9731
imp 9745 89
all 9746
imp 9747 89
+ 9736 5
= 1298 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9748 9754
imp 9755 89
imp 9756 109
imp 9744 9757
all 9758
* 288 1298
s 9760
= 174 9761
imp 9762 89
all 9763
imp 9764 89
* 1 9761
+ 9766 17
= 1274 9767
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 9765 9772
imp 9773 89
= 7 9761
imp 9775 89
all 9776
imp 9777 89
+ 9766 5
= 1274 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
imp 9786 109
imp 9774 9787
all 9788
all 9789
= 1281 467
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 465 9795
imp 9796 89
= 1281 622
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
imp 621 9802
imp 9803 89
imp 9804 109
imp 9797 9805
all 9806
all 9807
all 9808
spec 635 1333 1635
spec 9809 695 9810
spec 9790 369 9811
spec 9759 117 9812
spec 9729 1 9813
mp 9700 9814 1635
mp 9673 9815 1635
subst 9688 117 1 9816 1635
intro 9817
* 6 1340
s 9819
= 174 9820
imp 9821 89
all 9822
imp 9823 89
* 1 9820
+ 9825 17
= 1291 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 9824 9831
imp 9832 89
subst 2231 369 5 9658 2238
subst 9833 5 369 9834 1635
mp 9673 9818 9835
subst 9657 369 5 9658 9836
mp 8968 1635 9837
intro 9838
mp 9566 9645 9839
intro 9840
dne 9841
intro 9842
intro 9843
gen 9844
gen 9845
mp 9320 9565 9846
intro 9847
intro 9848
mp 9342 1635 1635
intro 9850
intro 9851
mp 9344 1635 9852
intro 9853
dne 9854
mp 9342 9849 9855
intro 9856
mp 9338 1635 1635
intro 9858
intro 9859
mp 9344 1635 9860
intro 9861
dne 9862
mp 9338 9857 9863
intro 9864
mp 9345 9865 1635
mp 9564 1635 9866
intro 9867
gen 9868
mp 9347 9553 9869
intro 9870
dne 9871
mp 9323 1635 9872
intro 9873
gen 9874
mp 9295 9312 9875
intro 9876
dne 9877
mp 9293 1635 9878
intro 9879
gen 9880
mp 9204 9282 9881
intro 9882
dne 9883
intro 9884
imp 191 113
imp 7014 9886
spec 129 198 9484
spec 9887 17 9888
mp 107 9889 8638
mp 428 9890 1635
mp 269 9885 9891
intro 9892
intro 9893
gen 9894
mp 9228 9281 9895
mp 9207 9215 9896
intro 9897
intro 9898
intro 9899
gen 9900
gen 9901
gen 9902
gen 9903
mp 669 9198 9904
intro 9905
+ 475 5
= 9907 369
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 621 9912
imp 9913 89
+ 475 17
= 9915 369
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 465 9920
imp 9921 89
= 670 9325
imp 9923 89
all 9924
imp 9925 89
* 9325 1
+ 9927 117
= 9928 517
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9926 9933
imp 9934 89
= 7 9325
imp 9936 89
all 9937
imp 9938 89
+ 9927 5
= 9940 517
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9939 9945
imp 9946 89
imp 9947 755
imp 9935 9948
* 9356 1
+ 9950 17
= 9951 524
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
imp 9360 9956
imp 9957 89
= 7 9356
imp 9959 89
all 9960
imp 9961 89
+ 9950 5
= 9963 524
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9962 9968
imp 9969 89
imp 9970 109
imp 9958 9971
all 9972
= 592 695
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 591 9978
imp 9979 89
= 294 695
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 292 9985
imp 9986 89
imp 9987 109
imp 9980 9988
all 9989
all 9990
spec 611 132 1635
spec 9991 307 9992
spec 9973 5 9993
spec 9949 1 9994
+ 9330 5
= 517 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9939 10001
imp 10002 89
imp 10003 9947
* 519 1
+ 10005 5
= 10006 524
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
imp 523 10011
imp 10012 89
imp 533 10013
all 10014
= 314 695
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 312 10020
imp 10021 89
imp 3487 10022
all 10023
all 10024
spec 616 132 1635
spec 10025 117 10026
spec 10015 17 10027
spec 10004 5 10028
mp 474 10029 1635
mp 9922 9995 10030
spec 10004 1 10028
mp 629 10032 1635
mp 9914 10031 10033
intro 10034
intro 10035
gen 10036
gen 10037
gen 10038
gen 10039
gen 10040
mp 636 9906 10041
intro 10042
mp 312 1635 1635
intro 10044
intro 10045
mp 329 1635 10046
intro 10047
dne 10048
mp 312 1635 10049
mp 327 1635 1635
intro 10051
intro 10052
mp 329 1635 10053
intro 10054
dne 10055
spec 9917 1 1635
* 433 5
+ 10058 17
= 10059 1
subst 2232 132 323 1635 2234
= 10059 42
= 475 466
spec 66 308 1635
spec 10063 1 10064
refl 314
law 10066
subst 10062 313 322 10065 10067
subst 10060 323 132 10061 10068
mp 315 10057 10069
intro 10070
mp 9919 1635 10071
intro 10072
gen 10073
mp 326 10056 10074
intro 10075
dne 10076
mp 318 10050 10077
intro 10078
intro 10079
gen 10080
gen 10081
gen 10082
gen 10083
mp 617 10043 10084
intro 10085
imp 578 89
all 10087
+ 573 17
= 574 10089
= 2240 1428
= 132 117
imp 10091 10092
spec 8536 17 8537
spec 10093 573 10094
* 568 17
+ 10096 132
= 10097 1
* 568 1
+ 10099 117
+ 10096 117
= 10100 10101
= 670 568
imp 10103 89
all 10104
imp 10105 89
= 567 1752
imp 10107 89
all 10108
imp 10109 89
+ 8689 117
= 10111 517
+ 10099 132
= 10113 517
imp 10114 209
imp 10112 10115
imp 10110 10116
= 1227 2120
imp 10118 89
all 10119
imp 10120 89
+ 8827 132
= 10122 524
* 1752 1
+ 10124 369
= 10125 524
imp 10126 209
imp 10123 10127
imp 10121 10128
all 10129
= 1753 2155
imp 10131 89
all 10132
imp 10133 89
+ 9018 369
= 10135 695
* 2120 1
+ 10137 17
= 10138 695
imp 10139 209
imp 10136 10140
imp 10134 10141
all 10142
all 10143
= 567 2191
imp 10145 89
all 10146
imp 10147 89
* 2155 5
+ 10149 117
= 10150 1333
* 2155 1
+ 10152 17
= 10153 1333
imp 10154 209
imp 10151 10155
imp 10148 10156
all 10157
all 10158
all 10159
all 8468
spec 586 369 1635
spec 10161 132 10162
spec 10160 17 10163
spec 10144 117 10164
spec 10130 1 10165
spec 10117 5 10166
mp 10106 10167 1635
mp 578 10168 1635
mp 575 10169 1635
mp 113 6862 10170
= 1227 1752
imp 10172 89
all 10173
imp 10174 89
= 10097 517
= 10100 517
imp 10177 269
imp 10176 10178
imp 10175 10179
= 1753 2120
imp 10181 89
all 10182
imp 10183 89
+ 8827 369
= 10185 524
+ 10124 132
= 10187 524
imp 10188 209
imp 10186 10189
imp 10184 10190
all 10191
= 2121 2155
imp 10193 89
all 10194
imp 10195 89
+ 9018 517
= 10197 695
imp 10198 10140
imp 10196 10199
all 10200
all 10201
spec 10160 117 10163
spec 10202 17 10203
spec 10192 5 10204
spec 10180 1 10205
mp 572 10206 1635
mp 575 10207 1635
mp 578 10208 1635
mp 209 10171 10209
subst 1033 5 1 10210 1732
subst 1259 1 5 10211 3500
refl 10089
law 10213
subst 10102 5 1 10212 10214
= 1 10111
refl 577
law 10217
subst 10216 577 369 1635 10218
subst 2814 577 10089 10215 10219
subst 10098 369 10089 10220 1635
mp 10090 10095 10221
mp 2224 1635 10222
intro 10223
gen 10224
mp 10088 1635 10225
intro 10226
dne 10227
mp 37 1635 10228
intro 10229
gen 10230
mp 595 1635 10231
intro 10232
dne 10233
intro 10234
mp 603 1635 1635
intro 10236
intro 10237
mp 605 1635 10238
intro 10239
dne 10240
mp 603 10235 10241
intro 10242
mp 292 1635 1635
intro 10244
intro 10245
mp 605 1635 10246
intro 10247
dne 10248
mp 292 10243 10249
intro 10250
mp 606 10251 1635
intro 10252
mp 596 1635 1635
intro 10254
intro 10255
mp 598 1635 10256
intro 10257
dne 10258
mp 596 10253 10259
intro 10260
intro 6350
intro 10262
mp 598 1635 10263
intro 10264
dne 10265
mp 591 10261 10266
intro 10267
mp 599 10268 1635
intro 10269
intro 10270
gen 10271
gen 10272
gen 10273
gen 10274
mp 612 10086 10275
intro 10276
s 10097
+ 10278 1
= 10279 10097
imp 10280 89
all 10281
imp 10282 89
spec 186 574 1635
+ 10111 1
= 10285 10097
imp 10286 89
all 10287
imp 10288 89
= 10279 10111
imp 10290 89
all 10291
imp 10292 89
* 1752 117
+ 10294 369
s 10295
+ 10296 1
* 1752 17
+ 10298 132
= 10297 10299
imp 10300 89
all 10301
imp 10302 89
+ 10299 1
= 10304 5
imp 10305 89
all 10306
imp 10307 89
= 10297 5
imp 10309 89
all 10310
imp 10311 89
imp 10308 10312
imp 10303 10313
* 2120 132
+ 10315 517
s 10316
+ 10317 1
= 10318 17
imp 10319 89
all 10320
imp 10321 89
= 10318 5
imp 10323 89
all 10324
imp 10325 89
imp 113 10326
imp 10322 10327
all 10328
s 574
spec 130 10330 1635
spec 10329 577 10331
spec 10314 574 10332
+ 10096 568
+ 10334 1
= 10335 10111
imp 10336 89
all 10337
imp 10338 89
= 10279 10334
imp 10340 89
all 10341
imp 10342 89
+ 10294 1752
= 10297 10344
imp 10345 89
all 10346
imp 10347 89
+ 10344 1
= 10349 5
imp 10350 89
all 10351
imp 10352 89
imp 10353 10312
imp 10348 10354
+ 573 566
spec 10329 10356 10331
spec 10355 577 10357
+ 10096 566
+ 10359 1
= 10360 10334
imp 10361 89
all 10362
imp 10363 89
= 10279 10359
imp 10365 89
all 10366
imp 10367 89
+ 10294 568
= 10297 10369
imp 10370 89
all 10371
imp 10372 89
+ 10369 1
= 10374 5
imp 10375 89
all 10376
imp 10377 89
imp 10378 10312
imp 10373 10379
+ 573 288
spec 10329 10381 10331
spec 10380 10356 10382
= 10330 10381
= 10278 1
imp 10385 10312
spec 115 10330 1635
spec 10386 10381 10387
= 1 10359
addS 573 117
law 10390
refl 10381
law 10392
subst 10389 10381 10330 10391 10393
mp 10384 10388 10394
mp 10368 10383 10395
+ 10096 1
= 10397 10096
imp 10398 89
all 10399
imp 10400 89
+ 10294 1
= 10402 10294
imp 10403 89
all 10404
imp 10405 89
+ 10294 5
= 10374 10407
imp 10408 89
all 10409
imp 10410 89
imp 1749 10411
imp 10406 10412
+ 10315 1
= 10414 10315
imp 10415 89
all 10416
imp 10417 89
+ 10315 17
+ 10419 1
+ 10315 5
= 10420 10421
imp 10422 89
all 10423
imp 10424 89
imp 113 10425
imp 10418 10426
all 10427
* 2155 369
+ 10429 1
= 10430 117
imp 10431 89
all 10432
imp 10433 89
+ 10429 17
+ 10435 1
= 10436 140
imp 10437 89
all 10438
imp 10439 89
imp 113 10440
imp 10434 10441
all 10442
all 10443
spec 149 573 1635
spec 10444 573 10445
spec 10428 288 10446
spec 10413 566 10447
spec 97 573 1635
mp 10401 10448 10449
mp 572 10450 1635
mp 10364 10396 10451
mp 10343 10358 10452
+ 8689 1
= 10454 10111
imp 10455 89
all 10456
imp 10457 89
= 10335 8689
imp 10459 89
all 10460
imp 10461 89
= 10349 10298
imp 10463 89
all 10464
imp 10465 89
+ 10298 1
= 10467 5
imp 10468 89
all 10469
imp 10470 89
imp 10471 10353
imp 10466 10472
+ 10315 2120
+ 10474 1
= 10475 17
imp 10476 89
all 10477
imp 10478 89
= 10475 5
imp 10480 89
all 10481
imp 10482 89
imp 113 10483
imp 10479 10484
all 10485
spec 130 10356 1635
spec 10486 576 10487
spec 10473 577 10488
* 568 173
+ 10490 1
= 10491 8689
imp 10492 89
all 10493
imp 10494 89
= 10335 10490
imp 10496 89
all 10497
imp 10498 89
* 1752 288
= 10349 10500
imp 10501 89
all 10502
imp 10503 89
+ 10500 1
= 10505 5
imp 10506 89
all 10507
imp 10508 89
imp 10509 10353
imp 10504 10510
* 566 6
spec 10486 10512 10487
spec 10511 576 10513
= 10356 10512
= 10334 1
imp 10516 10353
spec 115 10356 1635
spec 10517 10512 10518
= 1 10490
mulS 566 5
law 10521
refl 10512
law 10523
subst 10520 10512 10356 10522 10524
mp 10515 10519 10525
mp 10499 10514 10526
= 1227 568
imp 10528 89
all 10529
imp 10530 89
= 1753 1752
imp 10532 89
all 10533
imp 10534 89
= 10505 8827
imp 10536 89
all 10537
imp 10538 89
imp 4813 10539
imp 10535 10540
= 2121 2120
imp 10542 89
all 10543
imp 10544 89
* 2120 17
+ 10546 1
= 10547 9018
imp 10548 89
all 10549
imp 10550 89
imp 113 10551
imp 10545 10552
all 10553
= 2156 117
imp 10555 89
all 10556
imp 10557 89
* 2155 17
+ 10559 1
= 10560 153
imp 10561 89
all 10562
imp 10563 89
imp 113 10564
imp 10558 10565
all 10566
all 10567
spec 162 566 1635
spec 10568 566 10569
spec 10554 6 10570
spec 10541 1 10571
spec 97 566 1635
mp 10531 10572 10573
mp 191 10574 1635
mp 10495 10527 10575
mp 10462 10489 10576
= 577 577
spec 10456 17 1635
mp 10578 10579 10218
intro 10580
mp 10458 10577 10581
mp 10339 10453 10582
mp 10293 10333 10583
= 577 574
= 10111 1
imp 10586 10308
spec 115 577 1635
spec 10587 574 10588
= 1 10097
refl 574
law 10591
subst 10590 574 369 1635 10592
subst 10586 369 574 10593 1635
mp 10585 10589 10594
mp 10289 10584 10595
mp 10283 10284 10596
intro 10597
imp 209 89
spec 564 1 1635
spec 563 5 10600
mp 10599 10601 1635
mp 191 10598 10602
intro 10603
dne 10604
intro 10605
intro 10606
intro 10607
gen 10608
gen 10609
gen 10610
gen 10611
gen 10612
gen 10613
mp 587 10277 10614
intro 10615
imp 1259 89
spec 215 1 1635
spec 214 5 10618
mp 209 10619 8066
spec 8642 1 8643
subst 1259 1 5 1635 3500
mp 109 10621 10622
mp 113 1635 10623
intro 10624
mp 10617 10620 10625
intro 10626
gen 10627
gen 10628
mp 565 10616 10629
intro 10630
+ 5 322
= 10632 132
spec 9479 322 1635
* 5 433
+ 17 10635
= 10636 1
spec 5860 322 5861
subst 10637 323 132 10061 10638
mp 10633 10634 10639
intro 10640
mp 9481 1635 10641
intro 10642
gen 10643
mp 326 10056 10644
intro 10645
dne 10646
intro 10647
gen 10648
gen 10649
gen 10650
gen 10651
mp 562 10631 10652
intro 10653
* 1544 1
* 9325 17
s 10656
= 10655 10657
imp 10658 89
all 10659
imp 10660 89
imp 992 10661
all 10662
imp 10663 89
all 10664
imp 209 373
imp 234 10666
all 10667
* 6 517
s 10669
* 10670 1
* 3416 17
s 10672
= 10671 10673
imp 10674 89
all 10675
imp 10676 89
imp 428 10677
all 10678
imp 10679 89
all 10680
imp 10681 89
imp 10668 10682
imp 364 10683
spec 447 17 1635
spec 10684 5 10685
mp 498 10686 1635
mp 505 10687 1635
+ 9330 117
= 5 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 9926 10694
imp 10695 89
imp 704 8968
imp 688 10697
all 10698
all 10699
imp 10700 89
imp 10696 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
s 10058
* 432 369
+ 10708 17
* 10707 10709
+ 369 10710
= 10711 467
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 465 10716
imp 10717 89
* 9356 117
s 10719
* 9355 524
+ 10721 132
* 10720 10722
+ 524 10723
= 10724 526
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
imp 523 10729
imp 10730 89
imp 533 10731
imp 516 10732
all 10733
all 10734
imp 10735 89
imp 10718 10736
imp 10737 89
s 313
* 307 132
+ 10740 5
* 10739 10741
+ 132 10742
spec 10704 10743 1635
= 25 432
imp 10745 89
all 10746
imp 10747 89
imp 126 8620
spec 180 5 1635
spec 10749 307 10750
= 133 432
imp 10752 89
all 10753
imp 10754 89
= 25 132
imp 10756 89
all 10757
imp 10758 89
imp 3857 126
imp 1461 10760
spec 7023 117 7024
spec 10761 307 10762
mp 10759 10763 1635
+ 1401 1
= 10765 432
imp 10766 89
all 10767
imp 10768 89
= 133 1401
imp 10770 89
all 10771
imp 10772 89
= 3849 3385
imp 10774 89
all 10775
imp 10776 89
+ 3385 1
= 10778 5
imp 10779 89
all 10780
imp 10781 89
imp 10782 3857
imp 10777 10783
= 4805 17
imp 10785 89
all 10786
imp 10787 89
imp 113 4809
imp 10788 10789
all 10790
spec 130 117 1635
spec 10791 3328 10792
spec 10784 307 10793
= 117 3328
spec 7940 3328 7941
= 1 1401
spec 56 117 1635
refl 3328
law 10799
subst 10797 3328 117 10798 10800
mp 10795 10796 10801
mp 10773 10794 10802
= 10778 573
imp 10804 89
all 10805
imp 10806 89
imp 3857 10807
imp 8377 10808
= 221 568
imp 10810 89
all 10811
imp 10812 89
+ 1528 1
= 10814 8689
imp 10815 89
all 10816
imp 10817 89
imp 113 10818
imp 10813 10819
all 10820
= 10814 153
imp 10822 89
all 10823
imp 10824 89
imp 113 10825
imp 498 10826
all 10827
all 10828
spec 162 51 1635
spec 10829 173 10830
spec 10821 117 10831
spec 10809 117 10832
spec 225 17 1635
mp 8373 10833 10834
spec 97 117 1635
mp 7080 10835 10836
mp 10769 10803 10837
mp 10755 10764 10838
mp 10748 10751 10839
mp 465 1635 10840
* 1 10741
+ 10842 132
* 10843 308
+ 10844 5
= 10743 10845
spec 10713 10843 1635
s 475
* 10848 10709
+ 369 10849
* 1 10709
+ 10851 369
* 10852 433
+ 10853 17
= 10850 10854
s 9927
* 9324 517
+ 10857 5
* 10856 10858
+ 517 10859
* 1 10858
+ 10861 517
* 10862 9325
+ 10863 5
= 10860 10864
all 10865
s 9950
* 9355 17
+ 10868 5
* 10867 10869
+ 17 10870
* 1 10869
+ 10872 17
* 10873 9356
+ 10874 5
= 10871 10875
all 10876
all 10877
spec 460 307 1635
spec 10878 132 10879
spec 10866 5 10880
spec 10855 1 10881
mp 10846 10847 10882
intro 10883
mp 10715 10841 10884
intro 10885
mp 10718 1635 10886
= 10005 10723
imp 10888 89
all 10889
imp 10890 89
* 1351 1
= 10892 5
imp 10893 89
all 10894
imp 10895 89
+ 695 5
= 10897 1450
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 1449 10902
imp 10903 89
imp 10896 10904
imp 1457 10905
+ 10857 117
* 10657 10907
= 174 3668
imp 10909 89
all 10910
imp 10911 89
+ 3673 17
= 1333 10913
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 10912 10918
imp 10919 89
* 3668 1
= 10921 5
imp 10922 89
all 10923
imp 10924 89
+ 1333 5
= 10926 10913
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10912 10931
imp 10932 89
imp 10925 10933
imp 10920 10934
all 10935
* 1335 1
= 10937 5
imp 10938 89
all 10939
imp 10940 89
+ 1340 5
= 10942 1342
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 1339 10947
imp 10948 89
imp 10941 10949
imp 1349 10950
all 10951
all 10952
+ 1291 5
= 10954 467
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 465 10959
imp 10960 89
imp 479 10961
imp 1972 10962
all 10963
all 10964
all 10965
spec 493 517 1635
spec 10966 369 10967
spec 10953 5 10968
spec 10936 1 10969
spec 10906 10908 10970
mp 533 10971 1635
= 10005 10720
imp 10973 89
all 10974
imp 10975 89
* 1752 524
s 10977
* 10978 132
s 10979
= 10892 10980
imp 10981 89
all 10982
imp 10983 89
* 10980 5
= 10892 10985
imp 10986 89
all 10987
imp 10988 89
imp 10984 10989
= 10921 17
imp 10991 89
all 10992
imp 10993 89
= 10921 69
imp 10995 89
all 10996
imp 10997 89
imp 10994 10998
all 10999
spec 254 1544 1635
spec 11000 10657 11001
spec 10990 10907 11002
* 6 524
s 11004
* 11005 1
= 11006 10980
imp 11007 89
all 11008
imp 11009 89
imp 1245 11010
spec 11011 5 1635
mp 516 11012 1635
mp 10976 11003 11013
mp 10891 10972 11014
intro 11015
intro 11016
gen 11017
gen 11018
mp 10735 10887 11019
intro 11020
mp 10738 10744 11021
intro 11022
mp 10706 1635 11023
intro 11024
gen 11025
mp 10665 10688 11026
intro 11027
dne 11028
intro 11029
intro 11030
intro 11031
gen 11032
gen 11033
gen 11034
gen 11035
mp 557 10654 11036
intro 11037
mp 465 1635 1635
intro 11039
intro 11040
mp 473 1635 11041
intro 11042
dne 11043
mp 465 1635 11044
mp 471 1635 1635
intro 11046
intro 11047
mp 473 1635 11048
intro 11049
dne 11050
= 4901 10689
imp 11052 89
all 11053
imp 11054 89
= 9927 17
imp 11056 89
all 11057
+ 524 117
+ 9361 132
= 11059 11060
imp 11061 89
all 11062
imp 11063 89
* 8 9325
+ 11065 117
= 4901 11066
spec 11062 8 1635
* 18 9356
+ 11069 132
= 1428 11070
* 5 9325
+ 11072 117
= 1 524
refl 517
law 11075
subst 11074 517 11073 1635 11076
* 17 9356
+ 11078 132
+ 11079 1
= 11080 11070
* 9356 5
= 1 11082
refl 9927
law 11084
subst 11083 9927 17 1635 11085
subst 786 17 9927 11086 3975
+ 11079 11082
= 11088 1
* 132 369
* 1 11090
* 5 11090
+ 7542 117
+ 11092 11093
+ 5 11094
+ 7474 11095
+ 11091 11096
+ 1 11097
= 1 11070
= 11070 1
+ 11092 7542
+ 5 11101
+ 7474 11102
+ 11091 11103
+ 1 11104
+ 11105 117
* 369 517
* 5 11107
* 17 11107
+ 11109 7547
+ 17 11110
+ 7480 11111
+ 11108 11112
+ 5 11113
+ 11114 132
= 11115 1
+ 11104 117
+ 1 11117
+ 11113 132
+ 5 11119
= 11120 8
= 11119 1
+ 11103 117
+ 11091 11123
+ 11112 132
+ 11108 11125
+ 11108 1
= 11126 11127
= 11125 1
+ 11102 117
+ 7474 11130
+ 11111 132
+ 7480 11132
= 11133 7485
= 11132 1
+ 11101 117
+ 5 11136
+ 11110 132
+ 17 11138
= 11139 25
+ 11110 1
+ 11109 7548
= 11141 11142
* 517 524
* 117 11144
+ 11145 5
+ 11146 1
+ 11145 8
= 11147 11148
all 11149
spec 23 11092 1635
spec 11150 7542 11151
spec 11143 117 11152
refl 11137
law 11154
subst 11140 11136 11094 11153 11155
+ 11111 1
+ 17 11141
= 11157 11158
spec 4926 11101 4927
spec 11159 117 11160
subst 11135 11137 11095 11156 11161
refl 11131
law 11163
subst 11134 11130 11095 11162 11164
+ 11112 1
+ 7480 11157
= 11166 11167
+ 6458 5
+ 11169 1
+ 6458 8
= 11170 11171
all 11172
spec 23 7474 1635
spec 11173 11102 11174
spec 11168 117 11175
subst 11129 11131 11096 11165 11176
refl 11124
law 11178
subst 11128 11123 11096 11177 11179
+ 11113 1
+ 11108 11166
= 11181 11182
* 17 11144
+ 11184 5
+ 11185 1
+ 11184 8
= 11186 11187
all 11188
spec 23 11091 1635
spec 11189 11103 11190
spec 11183 117 11191
subst 11122 11124 11097 11180 11192
refl 11118
law 11194
subst 11121 11117 11097 11193 11195
+ 11114 1
+ 5 11181
= 11197 11198
spec 22 11104 2323
spec 11199 117 11200
subst 11116 11118 11098 11196 11201
= 11070 2240
= 11069 1
+ 11090 369
+ 51 11205
* 13 11206
+ 11107 517
+ 51 11208
* 1308 11209
= 11210 1
+ 11091 7474
+ 1 11212
+ 11213 11102
+ 11108 7480
+ 5 11215
+ 11216 11111
= 11217 1
+ 11212 11102
+ 1 11219
+ 11215 11111
+ 5 11221
= 11222 8
+ 11215 1
+ 11108 7485
= 11224 11225
spec 11189 7474 11190
spec 11226 11102 11227
refl 11220
law 11229
subst 11223 11219 11104 11228 11230
+ 11216 1
+ 5 11224
= 11232 11233
spec 22 11212 2323
spec 11234 11102 11235
subst 11218 11220 11105 11231 11236
* 1 11206
* 5 11206
+ 11238 11239
* 5 11209
* 17 11209
+ 11241 11242
= 11243 1
+ 11213 11239
+ 11216 11242
= 11246 11232
= 11242 1
* 5 11205
+ 4112 11249
* 17 11208
+ 4116 11251
= 11252 1
+ 5 11249
+ 17 11251
= 11255 25
+ 11107 1
* 17 11257
+ 11109 70
= 11258 11259
* 117 8
+ 153 243
= 11261 11262
all 11263
spec 74 5 1635
spec 11264 11090 11265
spec 11260 369 11266
refl 11254
law 11268
subst 11256 11249 11101 11267 11269
+ 1 11251
= 11252 11271
refl 11250
law 11273
subst 11272 4112 5 4122 11274
subst 11253 11254 11102 11270 11275
* 17 221
+ 4116 70
= 11277 11278
spec 11264 51 11265
spec 11279 11205 11280
subst 11248 11250 11102 11276 11281
refl 11245
law 11283
subst 11247 11239 11102 11282 11284
+ 1 11242
= 11243 11286
= 11241 1
* 1 11205
+ 52 11289
* 5 11208
+ 4112 11291
= 11292 1
+ 1 11289
+ 5 11291
= 11295 8
* 5 11257
+ 11108 59
= 11297 11298
spec 74 1 1635
spec 73 11090 11300
spec 11299 369 11301
refl 11294
law 11303
subst 11296 11289 11212 11302 11304
+ 1 11291
= 11292 11306
spec 53 1 1635
refl 11290
law 11309
subst 11307 52 1 11308 11310
subst 11293 11294 11213 11305 11311
* 5 221
+ 4112 59
= 11313 11314
spec 73 51 11300
spec 11315 11205 11316
subst 11288 11290 11213 11312 11317
refl 11240
law 11319
subst 11287 11238 11213 11318 11320
subst 11244 11245 11214 11285 11321
* 1308 1
+ 59 70
= 11323 11324
spec 80 1 1635
spec 79 5 11326
spec 11325 11206 11327
subst 11211 11240 11214 11322 11328
subst 11211 11214 11105 11237 11329
* 13 9325
* 1308 9356
= 11332 11323
= 9356 1
+ 11205 51
+ 11208 51
= 11336 1
+ 51 369
+ 11090 11338
+ 11107 221
+ 51 11257
= 11340 11341
+ 11144 8
+ 11144 1
+ 5 11344
= 11343 11345
all 11346
spec 34 11090 1635
spec 11347 51 11348
spec 11342 369 11349
+ 369 51
+ 11090 11351
+ 517 51
+ 11107 11353
= 11354 11257
spec 4990 51 4991
refl 11352
law 11357
subst 11355 11351 11338 11356 11358
+ 11208 1
+ 11107 4805
= 11360 11361
+ 11144 5
+ 11363 1
= 11364 11343
all 11365
spec 23 11090 1635
spec 11366 369 11367
spec 11362 51 11368
subst 11337 11352 11339 11359 11369
subst 11337 11339 11206 11350 11370
s 11205
= 1 11336
+ 11205 0
s 11374
+ 11208 0
s 11376
= 11377 198
add0 11205
law 11379
refl 11375
law 11381
subst 11378 11374 11205 11380 11382
addS 11205 0
law 11384
subst 11337 11375 11372 11383 11385
refl 11335
law 11387
subst 11373 11335 11372 11386 11388
= 9356 198
= 9355 1
+ 51 132
* 11392 369
* 11338 517
= 11394 1
+ 369 11090
spec 4990 11090 4991
+ 3385 11090
+ 1681 11107
+ 1 11107
= 11399 11400
spec 56 369 1635
refl 11398
law 11403
subst 11401 3385 369 11402 11404
* 11338 1
+ 55 854
= 11406 11407
+ 51 5
* 11409 1
+ 55 59
= 11410 11411
all 11412
spec 80 51 1635
spec 11413 132 11414
spec 11408 369 11415
subst 11395 11398 11396 11405 11416
subst 11395 11396 11205 11397 11417
= 9355 7516
= 568 1
+ 132 51
spec 4934 51 4935
= 1 11351
= 11351 1
s 7349
+ 369 0
s 11426
= 11427 198
add0 132
law 11429
refl 11425
law 11431
subst 11428 7349 132 11430 11432
addS 132 0
law 11434
subst 11424 11425 566 11433 11435
refl 11421
law 11437
subst 11423 11421 566 11436 11438
subst 11420 11421 11392 11422 11439
refl 9324
law 11441
subst 11419 566 11392 11440 11442
subst 11391 11393 11205 11418 11443
refl 9325
law 11445
subst 11390 9324 11205 11444 11446
subst 11334 11372 11335 11389 11447
subst 11334 11335 11206 11371 11448
refl 11331
law 11450
subst 11333 9325 11206 11449 11451
= 11069 9361
refl 11065
law 11454
subst 11453 8 13 7826 11455
subst 11204 11331 11207 11452 11456
subst 11204 11207 11105 11330 11457
refl 11066
law 11459
subst 11203 11065 11105 11458 11460
subst 11100 11106 11098 11202 11461
subst 11099 11066 11098 11462 11460
+ 11095 11213
+ 7547 132
+ 11109 11465
+ 17 11466
+ 11467 11216
= 11468 1
+ 7474 11094
+ 11091 11470
+ 1 11471
+ 5 11472
+ 7480 11466
+ 11108 11474
+ 5 11475
+ 17 11476
= 11477 1
+ 5 11471
+ 1 11479
+ 17 11475
+ 5 11481
= 11482 8
= 11481 1
+ 5 11470
+ 11091 11485
+ 17 11474
+ 11108 11487
= 11488 11127
+ 17 7485
+ 7480 25
= 11490 11491
= 4924 2321
all 11493
spec 34 5 1635
spec 11494 7474 11495
spec 11492 11094 11496
refl 11486
law 11498
subst 11489 11485 11096 11497 11499
+ 17 11127
+ 11108 25
= 11501 11502
spec 11494 11091 11495
spec 11503 11470 11504
subst 11484 11486 11097 11500 11505
refl 11480
law 11507
subst 11483 11479 11097 11506 11508
spec 11494 1 11495
spec 32 11471 11510
subst 11478 11480 11098 11509 11511
+ 11094 11213
+ 5 11513
+ 11466 11216
+ 17 11515
= 11516 25
= 11515 1
+ 7474 11093
+ 11091 11519
+ 1 11520
+ 11092 11521
+ 7480 11465
+ 11108 11523
+ 5 11524
+ 11109 11525
= 11526 1
+ 11092 11520
+ 1 11528
+ 11109 11524
+ 5 11530
= 11531 8
= 11530 1
+ 11092 11519
+ 11091 11534
+ 11109 11523
+ 11108 11536
= 11537 11127
+ 11109 7485
+ 11109 1
+ 7480 11540
= 11539 11541
+ 11145 1
+ 5 11543
= 11148 11544
all 11545
spec 34 11092 1635
spec 11546 7474 11547
spec 11542 11093 11548
refl 11535
law 11550
subst 11538 11534 11470 11549 11551
+ 11109 11127
+ 11108 11540
= 11553 11554
spec 11546 11091 11547
spec 11555 11519 11556
subst 11533 11535 11471 11552 11557
refl 11529
law 11559
subst 11532 11528 11471 11558 11560
+ 11109 8
+ 5 11540
= 11562 11563
spec 11546 1 11547
spec 11564 11520 11565
subst 11527 11529 11472 11561 11566
+ 11093 11213
+ 11092 11568
+ 11465 11216
+ 11109 11570
= 11571 11540
= 11570 1
+ 11091 7483
+ 1 11574
+ 7542 11575
+ 7480 132
+ 11108 11577
+ 5 11578
+ 7547 11579
= 11580 1
+ 7542 11574
+ 1 11582
+ 7547 11578
+ 5 11584
= 11585 8
= 11584 1
+ 7542 7483
+ 11091 11588
+ 7547 11577
+ 11108 11590
= 11591 11127
+ 7547 7485
+ 7480 7548
= 11593 11594
+ 6698 8
+ 6698 1
+ 5 11597
= 11596 11598
all 11599
spec 34 7542 1635
spec 11600 7474 11601
spec 11595 117 11602
refl 11589
law 11604
subst 11592 11588 11519 11603 11605
+ 7547 11127
+ 11108 7548
= 11607 11608
spec 11600 11091 11601
spec 11609 7483 11610
subst 11587 11589 11520 11606 11611
refl 11583
law 11613
subst 11586 11582 11520 11612 11614
+ 7547 8
+ 5 7548
= 11616 11617
spec 11600 1 11601
spec 11618 11574 11619
subst 11581 11583 11521 11615 11620
+ 117 11213
+ 7542 11622
+ 132 11216
+ 7547 11624
= 11625 7548
= 11624 1
+ 117 11212
+ 1 11628
+ 132 11215
+ 5 11630
= 11631 8
= 11630 1
+ 11091 7496
+ 11108 7498
= 11635 11127
refl 11634
law 11637
subst 11636 7496 7483 7501 11638
+ 132 11127
+ 11108 133
= 11640 11641
spec 4954 11091 4955
spec 11642 7474 11643
subst 11633 11634 11574 11639 11644
refl 11629
law 11646
subst 11632 11628 11574 11645 11647
spec 4954 1 4955
spec 7491 11212 11649
subst 11627 11629 11575 11648 11650
refl 11623
law 11652
subst 11626 11622 11575 11651 11653
+ 11465 1
+ 7547 133
= 11655 11656
+ 6698 5
+ 11658 1
= 11659 11596
all 11660
spec 23 7542 1635
spec 11661 117 11662
spec 11657 11213 11663
subst 11573 11623 11576 11654 11664
subst 11573 11576 11521 11621 11665
refl 11569
law 11667
subst 11572 11568 11521 11666 11668
+ 11466 1
+ 11109 11655
= 11670 11671
spec 11150 11093 11151
spec 11672 11213 11673
subst 11518 11569 11522 11669 11674
subst 11518 11522 11472 11567 11675
refl 11514
law 11677
subst 11517 11513 11472 11676 11678
+ 11467 1
+ 17 11670
= 11680 11681
spec 4926 11094 4927
spec 11682 11213 11683
subst 11469 11514 11473 11679 11684
subst 11469 11473 11098 11512 11685
+ 11095 9927
+ 11467 11082
= 11688 11680
= 11082 1
* 11206 1
* 11209 5
= 11692 1
* 11205 1
+ 55 11694
* 51 5
* 11208 5
+ 11696 11697
= 11698 1
+ 1 11694
+ 5 11697
= 11701 8
= 11697 1
* 11090 1
+ 11704 854
* 11107 5
+ 11706 1117
= 11707 1
+ 11091 854
+ 11108 1117
= 11710 11127
refl 11709
law 11712
subst 11711 854 7474 7519 11713
= 11707 8086
= 11706 1
* 132 7474
* 369 7480
= 11718 1
* 7766 369
* 7542 1
* 5 854
= 11721 11722
spec 86 1 1635
spec 85 132 11724
spec 11723 369 11725
* 878 369
* 851 517
= 11728 7516
= 854 7474
spec 66 132 1635
spec 11730 1 11731
refl 11727
law 11733
subst 11729 878 7766 11732 11734
= 1 11728
* 851 1
* 369 59
= 11737 11738
* 1117 1
* 517 59
= 11740 11741
all 11742
spec 86 132 1635
spec 11743 1 11744
spec 11739 369 11745
subst 11736 11727 11717 11746 11734
subst 11719 11727 11720 11735 11747
subst 11719 11720 11091 11726 11748
* 132 854
* 369 1117
= 11751 854
refl 11750
law 11753
subst 11752 854 7474 7519 11754
* 11107 1
* 369 1119
= 11756 11757
spec 11743 369 11744
spec 11758 1 11759
subst 11716 11750 11717 11755 11760
subst 11716 11717 11091 11749 11761
refl 11705
law 11763
subst 11715 11704 11091 11762 11764
subst 11708 11709 11212 11714 11765
* 11208 1
+ 11756 1119
= 11767 11768
* 11363 1
* 11144 1
+ 11771 59
= 11770 11772
all 11773
spec 80 11090 1635
spec 11774 369 11775
spec 11769 1 11776
subst 11703 11705 11212 11766 11777
refl 11700
law 11779
subst 11702 11694 11212 11778 11780
+ 1 11697
= 11698 11782
spec 56 1 1635
refl 11695
law 11785
subst 11783 55 1 11784 11786
subst 11699 11700 11213 11781 11787
* 11209 1
+ 55 11767
= 11789 11790
spec 11413 11205 11414
spec 11791 1 11792
subst 11693 11695 11213 11788 11793
= 11082 64
subst 11795 9325 11206 11449 11085
subst 11690 11691 11213 11794 11796
refl 11687
law 11798
subst 11689 9927 11213 11797 11799
+ 1 11082
= 11088 11801
= 11079 1
= 11079 2240
= 11078 1
= 11078 70
refl 11072
law 11807
subst 11806 9325 11206 11449 11808
subst 11805 11239 11102 11282 11809
refl 11073
law 11811
subst 11804 11072 11102 11810 11812
subst 11803 11130 11095 11162 11813
+ 11073 9927
refl 11815
law 11816
subst 11802 11073 11095 11814 11817
subst 11089 11687 11464 11800 11818
subst 11089 11464 11098 11686 11819
subst 11089 11098 11066 11463 11820
subst 11081 9927 17 11087 11821
subst 11071 11073 517 11077 11822
mp 11067 11068 11823
intro 11824
mp 11064 1635 11825
intro 11826
gen 11827
mp 11058 1635 11828
intro 11829
dne 11830
mp 11055 1635 11831
intro 11832
gen 11833
mp 470 11051 11834
intro 11835
dne 11836
mp 484 11045 11837
intro 11838
intro 11839
intro 11840
gen 11841
gen 11842
gen 11843
gen 11844
gen 11845
mp 494 11038 11846
intro 11847
* 671 739
+ 117 11849
= 11850 1
* 5 117
* 1 11852
* 17 117
* 1 11854
* 117 117
* 17 11856
* 1 11857
+ 17 11854
+ 5 11859
+ 11858 11860
+ 11855 11861
+ 11853 11862
+ 64 11863
* 5 739
+ 11865 117
* 11866 566
+ 11867 17
= 1 11868
= 11868 1
+ 11858 11859
+ 11855 11871
+ 11853 11872
+ 64 11873
+ 11874 5
* 5 17
* 17 132
* 5 11877
* 117 132
* 5 11879
* 132 132
* 117 11881
* 5 11882
+ 117 11879
+ 11883 11884
+ 11880 11885
+ 11878 11886
+ 11876 11887
+ 11888 17
= 11889 1
+ 11873 5
+ 64 11891
+ 11887 17
+ 11876 11893
+ 11876 1
= 11894 11895
= 11893 1
+ 11872 5
+ 11853 11898
+ 11886 17
+ 11878 11900
+ 11878 1
= 11901 11902
= 11900 1
+ 11871 5
+ 11855 11905
+ 11885 17
+ 11880 11907
+ 11880 1
= 11908 11909
= 11907 1
+ 11859 5
+ 11858 11912
+ 11884 17
+ 11883 11914
+ 11883 1
= 11915 11916
= 11914 1
+ 5 11854
+ 17 11919
+ 117 25
+ 17 118
= 11921 11922
spec 7492 5 7493
spec 11923 11854 11924
+ 11854 5
+ 17 11926
+ 11879 17
+ 117 11928
= 11929 118
+ 11879 1
+ 1 11879
= 11931 11932
spec 15 11854 1635
spec 11933 5 11934
refl 11927
law 11936
subst 11930 11926 11919 11935 11937
+ 11884 1
+ 117 11931
= 11939 11940
spec 7509 11854 7510
spec 11941 5 11942
subst 11918 11927 11920 11938 11943
subst 11918 11920 11860 11925 11944
refl 11913
law 11946
subst 11917 11912 11860 11945 11947
+ 11885 1
+ 11883 11939
= 11949 11950
* 369 369
* 132 11952
* 17 11953
+ 11954 5
+ 11955 1
+ 11954 8
= 11956 11957
all 11958
spec 23 11858 1635
spec 11959 11859 11960
spec 11951 5 11961
subst 11911 11913 11861 11948 11962
refl 11906
law 11964
subst 11910 11905 11861 11963 11965
+ 11886 1
+ 11880 11949
= 11967 11968
* 17 11090
+ 11970 5
+ 11971 1
+ 11970 8
= 11972 11973
all 11974
spec 23 11855 1635
spec 11975 11871 11976
spec 11969 5 11977
subst 11904 11906 11862 11966 11978
refl 11899
law 11980
subst 11903 11898 11862 11979 11981
+ 11887 1
+ 11878 11967
= 11983 11984
* 117 369
* 17 11986
+ 11987 5
+ 11988 1
+ 11987 8
= 11989 11990
all 11991
spec 23 11853 1635
spec 11992 11872 11993
spec 11985 5 11994
subst 11897 11899 11863 11982 11995
refl 11892
law 11997
subst 11896 11891 11863 11996 11998
+ 11888 1
+ 11876 11983
= 12000 12001
+ 11926 1
+ 11854 8
= 12003 12004
all 12005
spec 23 64 1635
spec 12006 11873 12007
spec 12002 5 12008
subst 11890 11892 11864 11999 12009
= 11868 42
= 11867 1
+ 11855 17
+ 64 12013
+ 51 117
* 12014 12015
+ 11880 117
+ 11876 12017
* 12018 11392
= 12019 1
+ 64 11853
+ 12021 11872
+ 11876 11878
+ 12023 1
+ 11876 11902
= 12024 12025
spec 12006 11853 12007
spec 12026 11872 12027
* 64 12015
* 12013 12015
+ 12029 12030
* 11876 11392
* 12017 11392
+ 12032 12033
= 12034 1
+ 12021 12030
+ 12023 12033
= 12037 12024
= 12033 1
+ 11855 11858
+ 12040 11859
+ 11880 11883
+ 12042 1
+ 11880 11916
= 12043 12044
spec 11975 11858 11976
spec 12045 11859 12046
* 11855 12015
* 17 12015
+ 12048 12049
* 11880 11392
* 117 11392
+ 12051 12052
= 12053 1
+ 12040 12049
+ 12042 12052
= 12056 12043
= 12052 1
+ 4116 11854
* 117 51
+ 12060 11879
= 12061 11932
spec 53 17 1635
refl 12059
law 12064
subst 12062 4116 17 12063 12065
* 117 221
+ 12060 243
= 12067 12068
* 132 8
+ 748 878
= 12070 12071
all 12072
spec 74 17 1635
spec 12073 51 12074
spec 12069 117 12075
subst 12058 12059 11859 12066 12076
refl 12055
law 12078
subst 12057 12049 11859 12077 12079
+ 1 12052
= 12053 12081
= 12051 1
* 11855 51
* 11855 117
+ 12084 12085
* 11880 51
* 11880 132
+ 12087 12088
= 12089 1
+ 11855 12085
+ 11880 12088
= 12092 11909
= 12088 1
* 11854 117
* 1 12095
* 11879 132
* 5 12097
= 12098 59
* 11879 1
* 117 878
= 12100 12101
* 748 1
* 132 59
= 12103 12104
all 12105
spec 86 17 1635
spec 12106 117 12107
spec 12102 117 12108
refl 12096
law 12110
subst 12099 12095 11857 12109 12111
* 11880 1
* 5 12100
= 12113 12114
spec 85 11854 11724
spec 12115 117 12116
subst 12094 12096 11858 12112 12117
refl 12091
law 12119
subst 12093 12085 11858 12118 12120
+ 1 12088
= 12089 12122
spec 53 11855 1635
refl 12086
law 12125
subst 12123 12084 11855 12124 12126
subst 12090 12091 12040 12121 12127
* 11880 221
+ 12087 12113
= 12129 12130
* 11970 8
* 11970 5
* 11970 1
+ 12133 12134
= 12132 12135
all 12136
spec 74 11855 1635
spec 12137 51 12138
spec 12131 117 12139
subst 12083 12086 12040 12128 12140
refl 12050
law 12142
subst 12082 12048 12040 12141 12143
subst 12054 12055 12041 12080 12144
* 12017 1
+ 12113 243
= 12146 12147
* 11971 1
+ 12134 59
= 12149 12150
all 12151
spec 80 11855 1635
spec 12152 17 12153
spec 12148 12015 12154
subst 12039 12050 12041 12145 12155
subst 12039 12041 11872 12047 12156
refl 12036
law 12158
subst 12038 12030 11872 12157 12159
+ 1 12033
= 12034 12161
= 12032 1
* 64 51
* 64 117
+ 12164 12165
* 11876 51
* 11876 132
+ 12167 12168
= 12169 1
+ 64 12165
+ 11876 12168
= 12172 11895
* 11876 1
* 5 70
= 12174 12175
spec 85 5 11724
spec 12176 117 12177
refl 12171
law 12179
subst 12173 12165 11853 12178 12180
+ 1 12168
= 12169 12182
spec 53 64 1635
refl 12166
law 12185
subst 12183 12164 64 12184 12186
subst 12170 12171 12021 12181 12187
* 11876 221
+ 12167 12174
= 12189 12190
* 11854 8
* 11854 5
* 11854 1
+ 12193 12194
= 12192 12195
all 12196
spec 74 64 1635
spec 12197 51 12198
spec 12191 117 12199
subst 12163 12166 12021 12188 12200
refl 12031
law 12202
subst 12162 12029 12021 12201 12203
subst 12035 12036 12022 12160 12204
* 12018 1
+ 12174 12146
= 12206 12207
* 11926 1
+ 12194 59
= 12209 12210
all 12211
spec 80 64 1635
spec 12212 12013 12213
spec 12208 12015 12214
subst 12020 12031 12022 12205 12215
subst 12020 12022 11874 12028 12216
* 12014 288
* 12018 566
= 12219 12206
= 566 1
+ 117 51
spec 4858 51 4859
= 1 11421
= 11421 1
s 4245
= 11425 198
refl 12226
law 12228
subst 12227 4245 117 5654 12229
addS 117 0
law 12231
subst 12225 12226 288 12230 12232
refl 12222
law 12234
subst 12224 12222 288 12233 12235
subst 12221 12222 12015 12223 12236
refl 12218
law 12238
subst 12220 288 12015 12237 12239
* 1 566
= 11867 12241
= 11866 1
+ 64 11855
+ 12244 17
+ 11876 11880
+ 12246 1
+ 11876 11909
= 12247 12248
spec 12006 11855 12007
spec 12249 17 12250
= 11866 1428
= 11865 1
* 1 11919
* 5 25
+ 11876 59
= 12255 12256
spec 73 5 11300
spec 12257 11854 12258
= 11865 59
= 739 1
= 739 42
spec 7767 17 7768
refl 450
law 12264
subst 12262 353 11854 12263 12265
subst 12261 11926 11919 11935 12266
refl 453
law 12268
subst 12260 450 11919 12267 12269
subst 12253 12254 12244 12259 12270
refl 454
law 12272
subst 12252 453 12244 12271 12273
subst 12243 12245 12014 12251 12274
refl 455
law 12276
subst 12242 454 12014 12275 12277
subst 12012 12218 12016 12240 12278
subst 12012 12016 11874 12217 12279
refl 456
law 12281
subst 12011 455 11874 12280 12282
subst 11870 11875 11864 12010 12283
subst 11869 456 11864 12284 12282
+ 11858 11919
+ 11855 12286
+ 11853 12287
+ 64 12288
+ 17 12289
+ 17 11879
+ 11883 12291
+ 11880 12292
+ 11878 12293
+ 11876 12294
+ 117 12295
= 12296 1
+ 17 12288
+ 64 12298
+ 117 12294
+ 11876 12300
= 12301 11895
= 12300 1
+ 17 12287
+ 11853 12304
+ 117 12293
+ 11878 12306
= 12307 11902
= 12306 1
+ 17 12286
+ 11855 12310
+ 117 12292
+ 11880 12312
= 12313 11909
= 12312 1
+ 11858 11920
+ 117 12291
+ 11883 12317
= 12318 11916
refl 12316
law 12320
subst 12319 11920 11860 11925 12321
+ 117 11916
+ 11883 118
= 12323 12324
spec 7492 11858 7493
spec 12325 11919 12326
subst 12315 12316 11861 12322 12327
refl 12311
law 12329
subst 12314 12310 11861 12328 12330
+ 117 11909
+ 11880 118
= 12332 12333
spec 7492 11855 7493
spec 12334 12286 12335
subst 12309 12311 11862 12331 12336
refl 12305
law 12338
subst 12308 12304 11862 12337 12339
+ 117 11902
+ 11878 118
= 12341 12342
spec 7492 11853 7493
spec 12343 12287 12344
subst 12303 12305 11863 12340 12345
refl 12299
law 12347
subst 12302 12298 11863 12346 12348
+ 117 11895
+ 11876 118
= 12350 12351
spec 7492 64 7493
spec 12352 12288 12353
subst 12297 12299 11864 12349 12354
= 11850 118
= 11849 1
+ 1 5851
+ 51 12358
* 12359 11919
* 5 132
+ 5 12361
+ 51 12362
* 12363 12291
= 12364 1
+ 11853 12040
+ 64 12366
+ 11919 12367
+ 11878 12042
+ 11876 12369
+ 12291 12370
= 12371 1
+ 11858 11854
+ 11855 12373
+ 11853 12374
+ 64 12375
+ 5 12376
+ 11883 11879
+ 11880 12378
+ 11878 12379
+ 11876 12380
+ 17 12381
= 12382 1
+ 5 12375
+ 64 12384
+ 17 12380
+ 11876 12386
= 12387 11895
= 12386 1
+ 5 12374
+ 11853 12390
+ 17 12379
+ 11878 12392
= 12393 11902
= 12392 1
+ 5 12373
+ 11855 12396
+ 17 12378
+ 11880 12398
= 12399 11909
+ 17 11916
+ 11883 25
= 12401 12402
spec 11494 11858 11495
spec 12403 11854 12404
refl 12397
law 12406
subst 12400 12396 12286 12405 12407
+ 17 11909
+ 11880 25
= 12409 12410
spec 11494 11855 11495
spec 12411 12373 12412
subst 12395 12397 12287 12408 12413
refl 12391
law 12415
subst 12394 12390 12287 12414 12416
+ 17 11902
+ 11878 25
= 12418 12419
spec 11494 11853 11495
spec 12420 12374 12421
subst 12389 12391 12288 12417 12422
refl 12385
law 12424
subst 12388 12384 12288 12423 12425
+ 17 11895
+ 11876 25
= 12427 12428
spec 11494 64 11495
spec 12429 12375 12430
subst 12383 12385 12289 12426 12431
+ 11854 12367
+ 5 12433
+ 11879 12370
+ 17 12435
= 12436 25
= 12435 1
+ 11854 12366
+ 64 12439
+ 11879 12369
+ 11876 12441
= 12442 11895
= 12441 1
+ 11854 12040
+ 11853 12445
+ 11879 12042
+ 11878 12447
= 12448 11902
= 12447 1
+ 11854 11858
+ 11855 12451
+ 11879 11883
+ 11880 12453
= 12454 11909
spec 11933 11858 11934
refl 12452
law 12457
subst 12455 12451 12373 12456 12458
+ 11879 11909
+ 11880 11931
= 12460 12461
+ 11090 8
+ 11090 1
+ 5 12464
= 12463 12465
all 12466
spec 34 11854 1635
spec 12467 11855 12468
spec 12462 11858 12469
subst 12450 12452 12374 12459 12470
refl 12446
law 12472
subst 12449 12445 12374 12471 12473
+ 11879 11902
+ 11878 11931
= 12475 12476
spec 12467 11853 12468
spec 12477 12040 12478
subst 12444 12446 12375 12474 12479
refl 12440
law 12481
subst 12443 12439 12375 12480 12482
+ 11879 11895
+ 11876 11931
= 12484 12485
spec 12467 64 12468
spec 12486 12366 12487
subst 12438 12440 12376 12483 12488
refl 12434
law 12490
subst 12437 12433 12376 12489 12491
+ 12291 1
+ 17 11931
= 12493 12494
spec 4926 11854 4927
spec 12495 12367 12496
subst 12372 12434 12377 12492 12497
subst 12372 12377 12289 12432 12498
* 51 11919
* 12358 11919
+ 12500 12501
* 51 12291
* 12362 12291
+ 12503 12504
= 12505 1
+ 11919 12501
+ 12291 12504
= 12508 12493
= 12504 1
+ 11853 11858
+ 12244 12511
+ 11878 11883
+ 12246 12513
= 12514 1
+ 11855 12511
+ 64 12516
+ 11880 12513
+ 11876 12518
= 12519 11895
+ 11880 11902
+ 11878 11909
= 12521 12522
+ 11970 1
+ 5 12524
= 11973 12525
all 12526
spec 34 11855 1635
spec 12527 11853 12528
spec 12523 11858 12529
refl 12517
law 12531
subst 12520 12516 12366 12530 12532
spec 12249 12511 12250
subst 12515 12517 12367 12533 12534
* 5851 11919
+ 12254 12536
* 5 12291
* 12361 12291
+ 12538 12539
= 12540 1
+ 12244 12536
+ 12246 12539
= 12543 12247
= 12539 1
* 5851 5
* 5851 11854
+ 12546 12547
* 12361 17
* 12361 11879
+ 12549 12550
= 12551 1
+ 11853 12547
+ 11878 12550
= 12554 11902
= 12550 1
* 117 11854
* 1 12557
* 132 11879
* 5 12559
= 12560 59
= 12559 1
* 353 117
* 738 132
= 12564 7766
refl 12563
law 12566
subst 12565 353 11854 12263 12567
= 1 12564
* 738 1
* 132 243
= 12570 12571
all 11739
spec 86 117 1635
spec 12573 17 12574
spec 12572 117 12575
subst 12569 12563 12557 12576 12567
subst 12562 12563 12095 12568 12577
subst 12562 12095 11857 12109 12578
refl 12558
law 12580
subst 12561 12557 11857 12579 12581
* 12361 1
* 5 878
= 12583 12584
spec 85 117 11724
spec 12585 11854 12586
subst 12556 12558 11858 12582 12587
refl 12553
law 12589
subst 12555 12547 11858 12588 12590
+ 1 12550
= 12551 12592
= 12549 1
* 1 153
* 5 151
= 12596 59
spec 7767 5 7768
refl 12595
law 12599
subst 12597 153 11852 12598 12600
spec 12585 5 12586
subst 12594 12595 11853 12601 12602
refl 12548
law 12604
subst 12593 12546 11853 12603 12605
subst 12552 12553 12511 12591 12606
* 12361 25
+ 12549 12583
= 12608 12609
* 17 369
* 12611 8
* 12611 5
* 12611 1
+ 12613 12614
= 12612 12615
all 12616
spec 74 5851 1635
spec 12617 5 12618
spec 12610 11854 12619
subst 12545 12548 12511 12607 12620
refl 12542
law 12622
subst 12544 12536 12511 12621 12623
+ 1 12539
= 12540 12625
refl 12537
law 12627
subst 12626 12254 12244 12259 12628
subst 12541 12542 12512 12624 12629
* 12362 1
+ 59 12583
= 12631 12632
spec 79 5851 11326
spec 12633 11919 12634
subst 12510 12537 12512 12630 12635
subst 12510 12512 12367 12535 12636
refl 12507
law 12638
subst 12509 12501 12367 12637 12639
+ 1 12504
= 12505 12641
= 12503 1
* 51 11854
+ 11696 12644
* 51 11879
+ 1528 12646
= 12647 1
+ 5 12644
+ 17 12646
= 12650 25
spec 56 11854 1635
refl 12649
law 12653
subst 12651 12644 11854 12652 12654
+ 1 12646
= 12647 12656
spec 56 5 1635
refl 12645
law 12659
subst 12657 11696 5 12658 12660
subst 12648 12649 11919 12655 12661
* 51 25
+ 1528 55
= 12663 12664
* 51 8
+ 11696 55
= 12666 12667
all 12668
spec 74 51 1635
spec 12669 5 12670
spec 12665 11854 12671
subst 12643 12645 11919 12662 12672
refl 12502
law 12674
subst 12642 12500 11919 12673 12675
subst 12506 12507 12368 12640 12676
* 12363 1
+ 55 12631
= 12678 12679
spec 11413 12358 11414
spec 12680 11919 12681
subst 12365 12502 12368 12677 12682
subst 12365 12368 12289 12499 12683
* 12359 450
* 12363 739
= 12686 12678
refl 12685
law 12688
subst 12687 450 11919 12267 12689
* 1 739
= 11849 12691
= 671 1
+ 12358 51
+ 12362 51
= 12695 1
+ 51 5851
+ 1 12697
+ 5 221
+ 51 8
= 12699 12700
spec 34 1 1635
spec 33 51 12702
spec 12701 5851 12703
+ 5851 51
+ 1 12705
+ 12361 51
+ 5 12707
= 12708 8
+ 12361 1
+ 1 12361
= 12710 12711
spec 15 5851 1635
spec 12712 51 12713
refl 12706
law 12715
subst 12709 12705 12697 12714 12716
+ 12362 1
+ 5 12710
= 12718 12719
spec 22 5851 2323
spec 12720 51 12721
subst 12696 12706 12698 12717 12722
subst 12696 12698 12359 12704 12723
s 12358
= 1 12695
+ 12358 0
s 12727
+ 12362 0
s 12729
= 12730 198
add0 12358
law 12732
refl 12728
law 12734
subst 12731 12727 12358 12733 12735
addS 12358 0
law 12737
subst 12696 12728 12725 12736 12738
refl 12694
law 12740
subst 12726 12694 12725 12739 12741
= 671 198
= 573 1
* 12015 1
* 11392 5
= 12746 1
+ 55 243
+ 11696 748
= 12749 1
+ 1 243
+ 5 748
= 12752 8
refl 12751
law 12754
subst 12753 243 5851 7769 12755
+ 1 748
= 12749 12757
refl 12748
law 12759
subst 12758 55 1 11784 12760
subst 12750 12751 12358 12756 12761
* 11392 1
+ 55 878
= 12763 12764
spec 11413 117 11414
spec 12765 1 12766
subst 12747 12748 12358 12762 12767
= 573 64
refl 293
law 12770
subst 12769 288 12015 12237 12771
subst 12744 12745 12358 12768 12772
refl 449
law 12774
subst 12743 293 12358 12773 12775
subst 12693 12725 12694 12742 12776
subst 12693 12694 12359 12724 12777
refl 451
law 12779
subst 12692 449 12359 12778 12780
subst 12357 12685 12360 12690 12781
subst 12357 12360 12289 12684 12782
refl 452
law 12784
subst 12356 451 12289 12783 12785
subst 11851 12290 11864 12355 12786
subst 11851 11864 456 12285 12787
gen 12788
gen 12789
gen 12790
gen 12791
mp 461 11848 12792
intro 12793
imp 428 10661
all 12795
imp 12796 89
all 12797
imp 12798 89
imp 209 12799
all 12800
spec 12800 1 1635
spec 97 1 1635
mp 97 12802 12803
intro 12804
imp 292 10661
all 12806
imp 12807 89
all 12808
imp 12809 89
imp 384 12810
imp 12800 12811
all 12812
= 7 0
imp 12814 89
all 12815
imp 12816 89
imp 12817 439
all 12818
imp 12819 89
all 12820
imp 12821 89
imp 102 12822
ind 12800
s 8428
* 12825 1
* 308 0
s 12827
= 12826 12828
imp 12829 89
all 12830
imp 12831 89
imp 12817 12832
all 12833
spec 12820 0 1635
spec 186 1 1635
imp 102 191
imp 9232 12837
spec 6939 0 6940
spec 12838 1 12839
mp 12817 12840 1635
mp 102 12841 5133
mp 185 12836 12842
intro 12843
dne 12844
intro 12845
gen 12846
mp 12834 12835 12847
intro 12848
intro 12849
mp 12823 12824 12850
spec 9887 5 9888
mp 107 12852 8638
mp 384 12853 1635
mp 209 1635 12854
* 9356 17
s 12856
= 10671 12857
imp 12858 89
all 12859
imp 12860 89
imp 6318 12861
all 12862
imp 12863 89
all 12864
imp 12865 89
* 389 5
= 12867 10856
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
* 519 5
= 12874 10867
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 992 12881
imp 7080 12882
imp 9354 12883
imp 1091 12884
imp 8419 9400
imp 234 12886
all 12887
* 690 5
s 10892
= 12889 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 384 12897
imp 9481 12898
imp 12888 12899
imp 1241 12900
all 12901
= 59 695
imp 12903 89
all 12904
imp 12905 89
imp 368 12906
imp 234 12907
all 12908
* 8705 5
* 3596 1
s 12911
= 12910 12912
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 384 12919
imp 380 12920
imp 12909 12921
imp 4405 12922
all 12923
all 12924
spec 405 117 1635
spec 12925 17 12926
spec 12902 17 12927
spec 12885 5 12928
mp 364 12929 1635
mp 376 12930 1635
mp 7076 12931 7116
mp 773 12932 1635
* 10978 17
s 12934
= 11006 12935
imp 12936 89
all 12937
imp 12938 89
imp 6334 12939
all 12940
imp 12941 89
all 12942
imp 12943 89
= 7 1752
imp 12945 89
all 12946
imp 12947 89
* 3802 1
* 9675 17
s 12950
= 12949 12951
imp 12952 89
all 12953
imp 12954 89
imp 12948 12955
all 12956
imp 12957 89
all 12958
imp 12959 89
* 132 12935
+ 12961 17
* 10978 12962
s 12963
= 11006 12964
imp 12965 89
all 12966
imp 12967 89
imp 6334 12968
all 12969
* 17 10856
+ 12971 1
spec 12958 12972 1635
* 8705 1
= 12974 5
imp 12975 89
all 12976
imp 12977 89
s 11082
* 10720 12979
* 117 12979
+ 12981 5
* 9356 12982
s 12983
= 1 12964
* 10978 1
s 12986
* 132 12987
+ 12988 1
* 10978 12989
s 12990
* 10980 12987
= 12991 12992
* 9675 1
s 12994
* 5 12995
+ 12996 1
* 9675 12997
s 12998
* 9675 5
s 13000
* 13001 12995
= 12999 13002
all 13003
spec 416 9356 1635
spec 13004 117 13005
spec 12993 5 13006
refl 12984
law 13008
subst 12985 12984 12980 13007 13009
imp 2244 89
* 10980 12935
= 11006 13012
imp 13013 89
all 13014
imp 13015 89
* 9675 369
s 13017
= 12974 13018
imp 13019 89
all 13020
imp 13021 89
* 13018 5
= 12974 13023
imp 13024 89
all 13025
imp 13026 89
imp 13022 13027
= 10937 17
imp 13029 89
all 13030
imp 13031 89
= 10937 69
imp 13033 89
all 13034
imp 13035 89
imp 13032 13036
all 13037
* 198 517
s 13039
spec 254 13040 1635
spec 13038 10720 13041
spec 13028 12979 13042
= 12949 13018
imp 13044 89
all 13045
imp 13046 89
imp 1245 13047
spec 13048 1 1635
spec 214 132 10618
spec 257 1 1635
spec 256 132 13051
mp 6334 13052 1635
mp 8741 13050 13053
mp 13011 13054 1635
mp 747 13049 13055
mp 11010 13043 13056
mp 13016 1635 13057
intro 13058
* 9675 117
s 13060
* 13018 13061
= 12949 13062
imp 13063 89
all 13064
imp 13065 89
subst 1259 1 132 1635 3500
* 1752 695
s 13068
* 13069 1
= 13070 5
imp 13071 89
all 13072
imp 13073 89
* 12979 10720
= 1 13012
* 10980 1
* 1 10980
= 13077 13078
spec 66 10720 1635
spec 13079 12979 13080
refl 12980
law 13082
subst 13076 12980 13075 13081 13083
* 3728 1
= 13085 12935
imp 13086 89
all 13087
imp 13088 89
= 13070 13061
imp 13090 89
all 13091
imp 13092 89
* 13061 5
= 13070 13094
imp 13095 89
all 13096
imp 13097 89
imp 13093 13098
* 2120 1333
s 13100
* 13101 1
= 13102 17
imp 13103 89
all 13104
imp 13105 89
= 13102 69
imp 13107 89
all 13108
imp 13109 89
imp 13106 13110
all 13111
spec 254 3683 1635
spec 13112 12979 13113
spec 13099 10720 13114
* 3683 17
= 13116 12979
spec 13087 17 1635
mp 13117 13118 1635
intro 13119
mp 13089 13115 13120
subst 13074 13075 12980 13084 13121
subst 13066 132 1 13067 13122
mp 13016 1635 13123
intro 13124
mp 13011 13059 13125
intro 13126
dne 13127
subst 12978 12980 12984 13010 13128
intro 13129
gen 13130
mp 12970 12973 13131
intro 13132
mp 12960 1635 13133
intro 13134
gen 13135
mp 12870 1635 13136
intro 13137
dne 13138
mp 12944 1635 13139
intro 13140
gen 13141
mp 12873 12933 13142
intro 13143
dne 13144
mp 12866 1635 13145
intro 13146
gen 13147
mp 12798 12855 13148
intro 13149
dne 13150
intro 13151
intro 13152
gen 13153
mp 12813 12851 13154
mp 12801 12805 13155
intro 13156
intro 13157
gen 13158
gen 13159
mp 448 12794 13160
intro 13161
s 153
* 17 13163
+ 13164 5
* 117 13165
s 13166
= 13167 1
* 17 17
* 5 13169
* 1 13170
+ 5847 11876
+ 13171 13172
+ 51 13173
s 353
* 13175 13163
= 1 13176
= 13176 1
+ 51 11876
+ 51 5847
* 13179 13180
+ 51 11854
+ 51 11852
* 13182 13183
= 13184 1
+ 13171 11876
+ 13180 13186
* 5 11857
+ 13188 11854
+ 13183 13189
= 13190 1
+ 5847 13186
+ 51 13192
+ 11852 13189
+ 51 13194
= 13195 221
+ 13188 1
+ 11852 13197
+ 11852 1
+ 13188 13199
= 13198 13200
+ 11877 8
+ 11877 1
+ 5 13203
= 13202 13204
all 13205
spec 34 5847 1635
spec 13206 13171 13207
spec 13201 11876 13208
refl 13193
law 13210
subst 13196 13192 13173 13209 13211
+ 13183 1
+ 51 13199
= 13213 13214
+ 11409 1
= 13216 12700
all 13217
spec 23 51 1635
spec 13218 5847 13219
spec 13215 13186 13220
subst 13191 13193 13174 13212 13221
* 51 13180
* 11876 13180
+ 13223 13224
* 51 13183
* 11854 13183
+ 13226 13227
= 13228 1
+ 13180 13224
+ 13183 13227
= 13231 13213
= 13227 1
+ 11876 13171
+ 11854 1
+ 1 11854
= 13235 13236
spec 15 11876 1635
spec 13237 13171 13238
* 11876 5847
+ 12167 13240
* 11854 51
* 11854 11852
+ 13242 13243
= 13244 1
+ 11876 13240
+ 11854 13243
= 13247 13235
= 13243 1
* 1 13169
* 5 13250
* 5 11856
* 17 13252
= 13253 1
* 64 13169
spec 12176 13169 12177
* 59 13169
* 69 11856
* 1 11856
= 13258 13259
= 70 5847
spec 66 5 1635
spec 13261 1 13262
refl 13257
law 13264
subst 13260 59 64 13263 13265
= 1 13258
* 153 1
* 117 59
= 13268 13269
all 13270
spec 86 5 1635
spec 13271 1 13272
spec 84 13169 13273
subst 13267 13257 13251 13274 13265
subst 13254 13257 13255 13266 13275
subst 13254 13255 13171 13256 13276
* 17 5847
* 5 13278
* 117 11852
* 17 13280
= 13281 70
= 13280 1
* 5847 17
* 11852 1
* 5 243
= 13285 13286
spec 85 17 11724
spec 13287 17 13288
* 70 17
* 153 117
= 13291 5851
refl 13290
law 13293
subst 13292 70 5847 5854 13294
= 1 13291
spec 12106 1 12107
spec 13270 17 13297
subst 13296 13290 13278 13298 13294
subst 13283 13290 13284 13295 13299
subst 13283 13284 13250 13289 13300
refl 13279
law 13302
subst 13282 13278 13250 13301 13303
* 17 243
= 12194 13305
spec 13271 17 13272
spec 13306 5847 13307
subst 13249 13279 13251 13304 13308
subst 13249 13251 13171 13277 13309
refl 13246
law 13311
subst 13248 13240 13171 13310 13312
+ 1 13243
= 13244 13314
spec 53 11876 1635
refl 13241
law 13317
subst 13315 12167 11876 13316 13318
subst 13245 13246 13234 13313 13319
* 11854 221
+ 13242 12194
= 13321 13322
* 11879 8
* 11879 5
+ 13325 12100
= 13324 13326
all 13327
spec 74 11876 1635
spec 13328 51 13329
spec 13323 5847 13330
subst 13233 13241 13234 13320 13331
subst 13233 13234 13186 13239 13332
refl 13230
law 13334
subst 13232 13224 13186 13333 13335
+ 1 13227
= 13228 13337
= 13226 1
* 51 51
* 51 5847
+ 13340 13341
* 51 11852
+ 13340 13343
= 13344 1
+ 51 13341
+ 51 13343
= 13347 221
spec 56 5847 1635
refl 13346
law 13350
subst 13348 13341 5847 13349 13351
+ 1 13343
= 13344 13353
spec 56 51 1635
refl 13342
law 13356
subst 13354 13340 51 13355 13357
subst 13345 13346 13180 13352 13358
* 51 221
+ 13340 55
= 13360 13361
spec 12669 51 12670
spec 13362 5847 13363
subst 13339 13342 13180 13359 13364
refl 13225
law 13366
subst 13338 13223 13180 13365 13367
subst 13229 13230 13187 13336 13368
* 13182 1
+ 55 12194
= 13370 13371
spec 11413 11876 11414
spec 13372 13180 13373
subst 13185 13225 13187 13369 13374
subst 13185 13187 13174 13222 13375
* 13179 407
* 13182 13163
= 13378 13370
= 13163 1
+ 5847 51
+ 1 11852
= 13199 13382
spec 15 5847 1635
spec 13383 51 13384
s 5847
+ 11852 51
= 1 13387
= 13387 1
+ 5847 0
s 13390
+ 11852 0
s 13392
= 13393 198
add0 5847
law 13395
refl 13391
law 13397
subst 13394 13390 5847 13396 13398
addS 5847 0
law 13400
subst 13389 13391 13386 13399 13401
refl 13381
law 13403
subst 13388 13381 13386 13402 13404
= 13163 198
refl 407
law 13407
subst 13406 70 5847 5854 13408
subst 13380 13386 13381 13405 13409
subst 13380 13381 13180 13385 13410
refl 13377
law 13412
subst 13379 407 13180 13411 13413
* 1 13163
= 13176 13415
= 13175 1
+ 11876 51
spec 13237 51 13238
s 11876
+ 11854 51
= 1 13421
= 13421 1
+ 11876 0
s 13424
+ 11854 0
s 13426
= 13427 198
add0 11876
law 13429
refl 13425
law 13431
subst 13428 13424 11876 13430 13432
addS 11876 0
law 13434
subst 13423 13425 13420 13433 13435
refl 13418
law 13437
subst 13422 13418 13420 13436 13438
= 13175 198
spec 5852 5 5853
refl 412
law 13442
subst 13440 69 11876 13441 13443
subst 13417 13420 13418 13439 13444
subst 13417 13418 13179 13419 13445
refl 413
law 13447
subst 13416 412 13179 13446 13448
subst 13178 13377 13181 13414 13449
subst 13178 13181 13174 13376 13450
subst 13177 413 13174 13451 13448
+ 13173 51
+ 11852 11854
+ 13188 13454
+ 13455 51
= 13456 1
+ 51 13172
+ 13171 13458
+ 13188 221
+ 51 13197
= 13460 13461
* 17 11882
+ 13463 8
+ 13463 1
+ 5 13465
= 13464 13466
all 13467
spec 34 13171 1635
spec 13468 51 13469
spec 13462 13172 13470
+ 13172 51
+ 13171 13472
+ 13454 51
+ 13188 13474
= 13475 13197
= 13474 1
+ 5847 13179
+ 11852 221
= 13479 13214
spec 13206 51 13207
spec 13480 11876 13481
+ 5847 13418
+ 11852 13421
= 13484 13199
refl 13483
law 13486
subst 13485 13418 13179 13419 13487
+ 13454 1
+ 11852 13235
= 13489 13490
+ 11877 5
+ 13492 1
= 13493 13202
all 13494
spec 23 5847 1635
spec 13495 11876 13496
spec 13491 51 13497
subst 13477 13483 13478 13488 13498
subst 13477 13478 13458 13482 13499
refl 13473
law 13501
subst 13476 13472 13458 13500 13502
+ 13455 1
+ 13188 13489
= 13504 13505
+ 13463 5
+ 13507 1
= 13508 13464
all 13509
spec 23 13171 1635
spec 13510 13172 13511
spec 13506 51 13512
subst 13457 13473 13459 13503 13513
subst 13457 13459 13174 13471 13514
s 13173
= 1 13456
+ 13173 0
s 13518
+ 13455 0
s 13520
= 13521 198
add0 13173
law 13523
refl 13519
law 13525
subst 13522 13518 13173 13524 13526
addS 13173 0
law 13528
subst 13457 13519 13516 13527 13529
refl 13453
law 13531
subst 13517 13453 13516 13530 13532
= 13167 198
= 13166 1
* 1 11876
+ 13536 5
+ 1 13537
* 17 13538
* 5 11854
+ 13540 17
+ 5 13541
* 117 13542
= 13543 1
* 17 13537
+ 70 13545
* 117 13541
+ 153 13547
= 13548 1
+ 5847 13545
+ 11852 13547
= 13551 13199
= 13547 1
* 17 13536
+ 13554 69
* 117 13540
+ 13556 353
= 13557 1
+ 13171 69
+ 13188 353
= 13560 13197
refl 13559
law 13562
subst 13561 69 11876 13441 13563
+ 1 353
= 13557 13565
= 13556 1
* 17 11876
* 1 13568
* 5 12557
= 13570 59
= 12557 1
* 11876 17
spec 13306 17 13307
* 69 17
= 12563 5851
refl 13575
law 13577
subst 13576 69 11876 13441 13578
= 1 12563
* 353 1
* 117 70
= 13581 13582
spec 12106 5 12107
spec 13583 17 13584
subst 13580 13575 13568 13585 13578
subst 13572 13575 13573 13579 13586
subst 13572 13573 13170 13574 13587
refl 13569
law 13589
subst 13571 13568 13170 13588 13590
* 5847 11876
spec 13287 11876 13288
* 70 11876
* 153 11854
= 13595 11855
refl 13594
law 13597
subst 13596 70 5847 5854 13598
= 1 13595
spec 13270 11876 13297
subst 13600 13594 13554 13601 13598
subst 13567 13594 13592 13599 13602
subst 13567 13592 13569 13593 13603
subst 13567 13569 13171 13591 13604
refl 13555
law 13606
subst 13566 13554 13171 13605 13607
subst 13558 13559 13186 13564 13608
+ 13540 1
* 117 13610
+ 13556 243
= 13611 13612
spec 12073 13536 12074
spec 13613 5 13614
subst 13553 13555 13186 13609 13615
refl 13550
law 13617
subst 13552 13545 13186 13616 13618
+ 1 13547
= 13548 13620
refl 13546
law 13622
subst 13621 70 5847 5854 13623
subst 13549 13550 13192 13619 13624
spec 12073 1 12074
spec 11263 13537 13626
subst 13544 13546 13192 13625 13627
subst 13544 13192 13173 13209 13628
= 13166 243
= 13165 1
+ 13537 1
+ 13541 5
= 13633 1
+ 13536 13
+ 13540 8
+ 5 13610
= 13636 13637
* 17 11879
+ 13639 8
+ 13639 1
+ 5 13641
= 13640 13642
all 13643
spec 34 13536 1635
spec 13644 1 13645
spec 13638 5 13646
+ 13536 8
+ 13540 18
= 13649 13610
refl 13648
law 13651
subst 13650 8 13 7826 13652
+ 13541 1
+ 13540 25
= 13654 13655
+ 13639 5
+ 13657 1
= 13658 13640
all 13659
spec 23 13536 1635
spec 13660 5 13661
spec 13656 1 13662
subst 13634 13648 13635 13653 13663
subst 13634 13635 13538 13647 13664
= 13165 13
= 13164 1
* 5 13180
* 17 13183
= 13669 1
+ 5 13536
spec 5860 13536 5861
* 5 5847
+ 4112 13673
* 17 11852
+ 4116 13675
= 13676 1
+ 5 13673
+ 17 13675
= 13679 25
= 13675 1
* 64 17
spec 12176 17 12177
* 59 17
* 69 117
= 13685 5851
refl 13684
law 13687
subst 13686 59 64 13263 13688
= 1 13685
spec 84 17 13273
subst 13690 13684 13673 13691 13688
subst 13681 13684 13682 13689 13692
subst 13681 13682 13536 13683 13693
refl 13678
law 13695
subst 13680 13673 13536 13694 13696
+ 1 13675
= 13676 13698
refl 13674
law 13700
subst 13699 4112 5 4122 13701
subst 13677 13678 13671 13697 13702
spec 11279 5847 11280
subst 13670 13674 13671 13703 13704
subst 13670 13671 13537 13672 13705
= 13164 70
refl 408
law 13708
subst 13707 407 13180 13411 13709
subst 13667 13668 13537 13706 13710
refl 409
law 13712
subst 13666 408 13537 13711 13713
subst 13631 13632 13538 13665 13714
refl 410
law 13716
subst 13630 409 13538 13715 13717
subst 13535 13539 13173 13629 13718
refl 411
law 13720
subst 13534 410 13173 13719 13721
subst 13168 13516 13453 13533 13722
subst 13168 13453 13174 13515 13723
subst 13168 13174 413 13452 13724
gen 13725
gen 13726
gen 13727
mp 417 13162 13728
intro 13729
* 3416 5
* 3683 1
s 13732
= 13731 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
= 58 369
imp 13741 89
all 13742
spec 9353 198 1635
spec 225 1 1635
mp 225 13744 13745
spec 6936 117 6941
+ 198 5
= 13748 17
spec 426 5 1635
+ 6 17
= 13751 1
+ 51 13
+ 173 5
= 1 13754
= 13754 1
+ 51 17
+ 13757 5
= 13758 1
+ 51 18
= 13760 221
refl 12700
law 13762
subst 13761 8 13 7826 13763
+ 13757 1
+ 51 25
= 13765 13766
spec 13218 5 13219
spec 13767 1 13768
subst 13759 12700 13753 13764 13769
= 13754 13
= 173 1
+ 5 51
spec 5860 51 5861
+ 17 51
= 1 13775
= 13775 1
s 4247
= 13778 198
refl 3508
law 13780
subst 13779 3507 5 4120 13781
addS 5 0
law 13783
subst 13777 3508 6 13782 13784
refl 13773
law 13786
subst 13776 13773 6 13785 13787
subst 13772 13773 11409 13774 13788
refl 7
law 13790
subst 13771 6 11409 13789 13791
subst 13756 13216 13753 13770 13792
subst 13755 7 13753 13793 13791
+ 221 5
spec 13218 1 13219
spec 13217 5 13796
= 13751 42
= 6 1
+ 1 51
spec 15 1 1635
spec 14 51 13801
= 1 13773
= 13773 1
s 3495
= 3508 198
add0 1
law 13807
refl 13805
law 13809
subst 13806 3495 1 13808 13810
addS 1 0
law 13812
subst 13804 13805 198 13811 13813
refl 13800
law 13815
subst 13803 13800 198 13814 13816
subst 13799 13800 221 13802 13817
refl 13748
law 13819
subst 13798 198 221 13818 13820
subst 13752 13795 13753 13797 13821
subst 13752 13753 7 13794 13822
subst 13752 7 17 1635 13823
mp 13749 13750 13824
intro 13825
mp 428 13747 13826
mp 3827 13827 1635
mp 992 13746 13828
* 9507 5
s 13085
= 13830 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
* 3416 1
* 3415 3415
* 3415 13840
s 13841
= 13839 13842
imp 13843 89
all 13844
= 221 3415
imp 13846 89
all 13847
imp 13848 89
spec 351 385 1635
= 221 573
imp 13851 89
all 13852
imp 13853 89
imp 234 13854
imp 8377 13855
spec 241 173 1635
spec 13856 369 13857
mp 8373 13858 10834
mp 1241 13859 1635
mp 13849 13850 13860
* 568 695
s 13862
* 13863 5
s 13070
= 13864 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
* 566 17
* 566 9506
* 13873 13874
+ 13875 5
* 9507 13876
= 13877 13831
imp 13878 89
all 13879
imp 13880 89
* 288 3415
* 6319 13882
+ 13883 1
spec 13870 13884 1635
* 3416 13884
* 3683 13883
s 13887
= 13886 13888
spec 13879 13883 1635
= 13877 1
* 3416 13883
+ 13892 13839
* 9507 13875
+ 13894 13830
= 13895 1
+ 13892 13842
* 9506 9506
* 9506 13898
s 13899
+ 13894 13900
= 13901 1
* 518 13883
s 13903
+ 13892 13904
* 1350 13875
s 13906
+ 13894 13907
= 13908 1
+ 3416 518
* 13910 13883
s 13911
+ 9507 1350
* 13913 13875
s 13914
* 1 13875
s 13916
= 13915 13917
= 1 3728
= 3728 1
+ 288 173
* 13921 517
s 13922
+ 566 288
* 13924 524
s 13925
= 13926 1
+ 3415 518
s 13928
= 1 13913
+ 9507 1
+ 9506 1
s 13932
= 13931 13933
spec 11 3415 1635
spec 13934 518 13935
refl 13910
law 13937
subst 13930 13910 13929 13936 13938
= 13926 198
* 13924 1
+ 576 293
= 13941 13942
* 5039 1
+ 10099 59
= 13944 13945
all 13946
spec 80 288 1635
spec 13947 173 13948
spec 13943 517 13949
refl 13923
law 13951
subst 13940 13922 13928 13950 13952
subst 13927 13929 13910 13939 13953
s 6457
= 3728 13955
+ 288 17
s 13957
= 1 13924
addS 288 17
law 13960
refl 13921
law 13962
subst 13959 13921 13958 13961 13963
= 568 198
+ 566 117
= 1 13966
refl 13957
law 13968
subst 13967 13957 132 1635 13969
refl 566
law 13971
subst 13965 132 13957 13970 13972
subst 11420 13958 13921 13964 13973
refl 3683
law 13975
subst 13956 566 13921 13974 13976
subst 13920 13923 13910 13954 13977
subst 13919 3683 13910 13978 13976
refl 13912
law 13980
subst 13918 13910 3683 13979 13981
+ 13892 13903
s 13983
+ 13894 13906
s 13985
= 13986 198
= 1 13914
* 13913 1
* 9507 1
* 1350 1
+ 13990 13991
= 13989 13992
+ 13863 5
* 13994 1
* 13863 1
+ 13996 59
= 13995 13997
all 13998
spec 80 3416 1635
spec 13999 518 14000
spec 13993 13883 14001
refl 13911
law 14003
subst 13988 13911 13983 14002 14004
refl 13984
law 14006
subst 13987 13983 13911 14005 14007
addS 13892 13903
law 14009
subst 13909 13984 13912 14008 14010
subst 13909 13912 13888 13982 14011
+ 13894 198
= 13901 14013
= 1 13906
= 13906 1
* 173 6319
* 517 13882
* 14017 14018
* 524 13874
* 1 14020
= 14021 13899
* 288 13873
= 1 14023
= 14023 1
* 288 8440
* 288 17
* 566 14027
= 14028 576
refl 14026
law 14030
subst 14029 8440 517 1635 14031
+ 13540 11852
+ 11876 14033
+ 5 14034
= 1 14028
= 14028 1
+ 5 11876
* 12015 14038
* 11392 11859
= 14040 1
+ 14038 14033
+ 11859 1
+ 17 13235
= 14043 14044
spec 4926 11876 4927
spec 14045 14033 14046
* 51 14038
* 117 14038
+ 14048 14049
* 51 11859
* 132 11859
+ 14051 14052
= 14053 1
+ 14038 14049
+ 11859 14052
= 14056 14043
= 14052 1
+ 11852 13540
+ 1 11877
= 13203 14060
spec 15 11852 1635
spec 14061 13540 14062
* 117 11876
+ 153 14064
* 132 11854
+ 151 14066
= 14067 1
+ 11852 14064
+ 11877 14066
= 14070 13203
= 14066 1
* 5 353
* 17 738
= 14074 70
refl 14073
law 14076
subst 14075 353 11854 12263 14077
* 11852 17
* 11877 1
* 17 878
= 14080 14081
spec 13271 117 13272
spec 14082 17 14083
* 153 17
* 151 117
= 14086 5851
refl 14085
law 14088
subst 14087 153 11852 12598 14089
= 1 14086
* 151 1
* 132 70
= 14092 14093
spec 12573 5 12574
spec 14094 17 14095
subst 14091 14085 14064 14096 14089
subst 14072 14085 14079 14090 14097
subst 14072 14079 14073 14084 14098
subst 14072 14073 13540 14078 14099
refl 14069
law 14101
subst 14071 14064 13540 14100 14102
+ 1 14066
= 14067 14104
refl 14065
law 14106
subst 14105 153 11852 12598 14107
subst 14068 14069 14059 14103 14108
* 132 25
+ 151 878
= 14110 14111
* 369 8
+ 851 854
= 14113 14114
all 14115
spec 74 117 1635
spec 14116 5 14117
spec 14112 11876 14118
subst 14058 14065 14059 14109 14119
subst 14058 14059 14033 14063 14120
refl 14055
law 14122
subst 14057 14049 14033 14121 14123
+ 1 14052
= 14053 14125
= 14051 1
* 51 11876
+ 11696 14128
+ 1528 12644
= 14130 1
+ 5 14128
+ 17 12644
= 14133 25
spec 56 11876 1635
refl 14132
law 14136
subst 14134 14128 11876 14135 14137
+ 1 12644
= 14130 14139
refl 14129
law 14141
subst 14140 11696 5 12658 14142
subst 14131 14132 14038 14138 14143
spec 12665 11876 12671
subst 14127 14129 14038 14144 14145
refl 14050
law 14147
subst 14126 14048 14038 14146 14148
subst 14054 14055 14042 14124 14149
spec 12765 14038 12766
subst 14041 14050 14042 14150 14151
subst 14041 14042 14035 14047 14152
* 12015 8440
* 11392 14027
= 14155 12763
= 14027 1
* 13757 5
* 12015 17
= 14159 1
+ 11696 69
+ 1528 353
= 14162 1
+ 5 69
+ 17 353
= 14165 25
refl 14164
law 14167
subst 14166 69 11876 13441 14168
= 14162 13565
refl 14161
law 14171
subst 14170 11696 5 12658 14172
subst 14163 14164 14038 14169 14173
= 12745 12748
spec 11413 17 11414
spec 14175 5 14176
subst 14160 14161 14038 14174 14177
= 14027 5847
= 288 1
spec 4261 51 4262
= 1 12222
= 12222 1
= 12226 198
refl 13778
law 14185
subst 14184 4247 17 4249 14186
addS 17 0
law 14188
subst 14183 13778 173 14187 14189
refl 13775
law 14191
subst 14182 13775 173 14190 14192
subst 14180 13775 13757 14181 14193
refl 8440
law 14195
subst 14179 173 13757 14194 14196
subst 14157 14158 14038 14178 14197
refl 14154
law 14199
subst 14156 8440 14038 14198 14200
* 1 14027
= 14028 14202
subst 14203 288 12015 12237 14031
subst 14037 14154 14039 14201 14204
subst 14037 14039 14035 14153 14205
subst 14036 14026 14035 14206 14031
+ 5 11852
* 13757 14208
+ 17 11877
* 12015 14210
= 14211 1
+ 11876 13540
+ 14208 14213
+ 11854 13639
+ 14210 14215
= 14216 1
+ 11852 14213
+ 5 14218
+ 11877 14215
+ 17 14220
= 14221 25
= 14220 1
+ 11876 14059
+ 11877 13639
+ 11854 14225
= 14226 13235
refl 14224
law 14228
subst 14227 14059 14033 14063 14229
+ 11877 13235
+ 11854 13203
= 14231 14232
+ 11986 8
+ 11986 1
+ 5 14235
= 14234 14236
all 14237
spec 34 11852 1635
spec 14238 11876 14239
spec 14233 13540 14240
subst 14223 14224 14034 14230 14241
refl 14219
law 14243
subst 14222 14218 14034 14242 14244
+ 14210 1
+ 17 13203
= 14246 14247
spec 4926 11852 4927
spec 14248 14213 14249
subst 14217 14219 14035 14245 14250
* 51 14208
* 17 14208
+ 14252 14253
* 51 14210
* 117 14210
+ 14255 14256
= 14257 1
+ 14208 14253
+ 14210 14256
= 14260 14246
= 14256 1
+ 69 13675
* 117 11877
+ 353 14264
= 14265 1
+ 11876 13675
+ 11854 14264
= 14268 13235
= 14264 1
* 11876 117
spec 13306 117 13307
* 353 132
= 14273 7766
refl 13685
law 14275
subst 14274 69 11876 13441 14276
= 1 14273
spec 13583 117 13584
subst 14278 13685 13675 14279 14276
subst 14270 13685 14271 14277 14280
subst 14270 14271 13540 14272 14281
refl 14267
law 14283
subst 14269 13675 13540 14282 14284
+ 1 14264
= 14265 14286
refl 14263
law 14288
subst 14287 69 11876 13441 14289
subst 14266 14267 14213 14285 14290
* 117 25
+ 353 243
= 14292 14293
spec 12073 5 12074
spec 14294 11852 14295
subst 14262 14263 14213 14291 14296
refl 14259
law 14298
subst 14261 14253 14213 14297 14299
+ 1 14256
= 14257 14301
= 14255 1
+ 11696 13343
* 51 11877
+ 1528 14305
= 14306 1
+ 5 13343
+ 17 14305
= 14309 25
spec 56 11852 1635
refl 14308
law 14312
subst 14310 13343 11852 14311 14313
+ 1 14305
= 14306 14315
refl 14304
law 14317
subst 14316 11696 5 12658 14318
subst 14307 14308 14208 14314 14319
spec 12665 11852 12671
subst 14303 14304 14208 14320 14321
refl 14254
law 14323
subst 14302 14252 14208 14322 14324
subst 14258 14259 14214 14300 14325
spec 14175 14208 14176
subst 14212 14254 14214 14326 14327
subst 14212 14214 14035 14251 14328
* 13757 6319
* 12015 13873
= 14331 12745
= 13873 1
* 12015 5
* 11392 17
= 14335 1
+ 11696 153
+ 1528 151
= 14338 1
+ 5 153
+ 17 151
= 14341 25
refl 14340
law 14343
subst 14342 153 11852 12598 14344
+ 1 151
= 14338 14346
refl 14337
law 14348
subst 14347 11696 5 12658 14349
subst 14339 14340 14208 14345 14350
spec 12765 5 12766
subst 14336 14337 14208 14351 14352
= 13873 5847
refl 6319
law 14355
subst 14354 288 12015 12237 14356
subst 14333 14334 14208 14353 14357
refl 14330
law 14359
subst 14332 6319 14208 14358 14360
* 1 13873
= 14023 14362
refl 14017
law 14364
subst 14363 173 13757 14194 14365
subst 14025 14330 14209 14361 14366
subst 14025 14209 14035 14329 14367
subst 14025 14035 14026 14207 14368
subst 14025 14026 3415 14032 14369
subst 14024 14017 3415 14370 14365
* 9506 1
= 14372 13899
= 1 14020
= 14020 1
* 517 288
* 14376 3415
* 524 566
* 14378 9506
* 1 9506
= 14379 14380
= 4382 6457
spec 66 517 1635
spec 14382 288 14383
refl 14377
law 14385
subst 14381 14376 3415 14384 14386
= 1 14379
* 14378 1
* 524 576
= 14389 14390
* 4440 1
* 695 59
= 14392 14393
all 14394
spec 86 517 1635
spec 14395 288 14396
spec 14391 3415 14397
subst 14388 14377 14018 14398 14386
subst 14375 14377 13840 14387 14399
refl 14018
law 14401
subst 14374 14018 13840 14400 14402
refl 13841
law 14404
subst 14373 13840 14018 14403 14405
subst 14022 3415 14017 14371 14406
* 13873 1
* 1350 14408
* 14023 4382
= 14409 14410
* 3667 59
* 573 4442
= 14412 14413
all 14414
* 10096 59
* 8689 70
= 14416 14417
all 14418
all 14419
spec 359 173 1635
spec 14420 517 14421
spec 14415 6319 14422
spec 14411 13882 14423
subst 14016 14019 13841 14407 14424
refl 13903
law 14426
subst 14015 13903 13841 14425 14427
refl 13897
law 14429
subst 14014 13841 13903 14428 14430
subst 13902 13905 13888 14012 14431
+ 13894 1
= 13895 14433
refl 13893
law 14435
subst 14434 13839 13842 1635 14436
subst 13896 13897 13888 14432 14437
+ 13875 1
* 9507 14439
+ 13894 13990
= 14440 14441
* 13863 8
+ 13864 13996
= 14443 14444
all 14445
spec 74 3416 1635
spec 14446 13883 14447
spec 14442 1 14448
subst 13891 13893 13888 14438 14449
mp 13889 13890 14450
intro 14451
mp 13881 13885 14452
intro 14453
mp 13872 1635 14454
intro 14455
gen 14456
mp 13845 13861 14457
intro 14458
dne 14459
mp 13838 1635 14460
intro 14461
gen 14462
mp 13743 13829 14463
intro 14464
dne 14465
mp 13740 1635 14466
intro 14467
gen 14468
mp 383 1635 14469
intro 14470
dne 14471
intro 14472
intro 14473
intro 14474
intro 14475
gen 14476
gen 14477
gen 14478
gen 14479
mp 406 13730 14480
intro 14481
* 738 69
= 14483 1
* 117 83
* 117 69
* 132 14486
= 14487 1
* 117 12175
* 151 153
= 1 14490
spec 14094 70 14095
refl 355
law 14493
subst 14491 355 14489 14492 14494
= 14487 878
= 14486 1
* 17 153
= 1 14498
= 14498 1
= 14498 70
refl 12175
law 14502
subst 14501 70 5847 5854 14503
subst 14500 13673 13536 13694 14504
subst 14499 12175 13536 14505 14503
* 17 64
= 14064 1
* 1 69
= 14073 59
refl 14509
law 14511
subst 14510 69 11876 13441 14512
* 5847 5
spec 13287 5 13288
* 70 5
= 14085 5847
refl 14516
law 14518
subst 14517 70 5847 5854 14519
= 1 14085
spec 13270 5 13297
subst 14521 14516 14507 14522 14519
subst 14508 14516 14514 14520 14523
subst 14508 14514 14509 14515 14524
subst 14508 14509 13536 14513 14525
= 14486 243
refl 83
law 14528
subst 14527 59 64 13263 14529
subst 14497 14507 13536 14526 14530
subst 14497 13536 12175 14506 14531
refl 14485
law 14533
subst 14496 83 12175 14532 14534
subst 14488 14489 355 14495 14535
spec 12572 59 12575
subst 14484 14485 355 14536 14537
gen 14538
gen 14539
gen 14540
gen 14541
mp 360 14482 14542
intro 14543
* 17 13169
s 14545
= 6302 14546
imp 14547 89
all 14548
imp 14549 89
s 59
* 6 14551
= 14552 346
spec 14548 14551 1635
s 64
* 198 14555
* 1 1
* 1 14557
s 14558
= 14556 14559
s 6
* 6 5
s 14562
* 14561 14563
= 14564 1
+ 14557 14558
+ 14557 14566
+ 14557 14567
+ 1 14568
+ 1 14569
+ 1 14570
+ 51 14571
+ 51 14572
* 198 198
* 198 14574
s 14575
* 6 6
* 6 14577
s 14578
= 1 14579
= 14579 1
+ 14572 51
+ 344 345
+ 344 14583
+ 344 14584
+ 5 14585
+ 5 14586
+ 5 14587
+ 51 14588
+ 14589 51
= 14590 1
+ 14571 51
+ 51 14592
+ 14588 51
+ 51 14594
= 14595 221
= 14594 1
+ 51 14570
+ 1 14598
spec 12701 14570 12703
+ 14570 51
+ 1 14601
+ 14587 51
+ 5 14603
= 14604 8
= 14603 1
+ 51 14569
+ 1 14607
spec 12701 14569 12703
+ 14569 51
+ 1 14610
+ 14586 51
+ 5 14612
= 14613 8
= 14612 1
+ 51 14568
+ 1 14616
spec 12701 14568 12703
+ 14568 51
+ 1 14619
+ 14585 51
+ 5 14621
= 14622 8
= 14621 1
+ 51 14567
+ 14557 14625
+ 344 221
+ 344 1
+ 51 14628
= 14627 14629
+ 13169 8
+ 13169 1
+ 5 14632
= 14631 14633
all 14634
spec 34 14557 1635
spec 14635 51 14636
spec 14630 14567 14637
+ 14567 51
+ 14557 14639
+ 14584 51
+ 344 14641
= 14642 14628
= 14641 1
+ 51 14566
+ 14557 14645
spec 14630 14566 14637
+ 14566 51
+ 14557 14648
+ 14583 51
+ 344 14650
= 14651 14628
= 14650 1
+ 51 14558
+ 14557 14654
spec 14630 14558 14637
+ 14558 51
+ 14557 14657
+ 345 51
+ 344 14659
= 14660 14628
+ 345 1
+ 1 345
= 14662 14663
spec 15 14558 1635
spec 14664 51 14665
refl 14658
law 14667
subst 14661 14657 14654 14666 14668
+ 14583 1
+ 344 14662
= 14670 14671
+ 13169 5
+ 14673 1
= 14674 14631
all 14675
spec 23 14557 1635
spec 14676 14558 14677
spec 14672 51 14678
subst 14653 14658 14655 14669 14679
subst 14653 14655 14645 14656 14680
refl 14649
law 14682
subst 14652 14648 14645 14681 14683
+ 14584 1
+ 344 14670
= 14685 14686
spec 14676 14566 14677
spec 14687 51 14688
subst 14644 14649 14646 14684 14689
subst 14644 14646 14625 14647 14690
refl 14640
law 14692
subst 14643 14639 14625 14691 14693
+ 14585 1
+ 344 14685
= 14695 14696
spec 14676 14567 14677
spec 14697 51 14698
subst 14624 14640 14626 14694 14699
subst 14624 14626 14616 14638 14700
refl 14620
law 14702
subst 14623 14619 14616 14701 14703
+ 14586 1
+ 5 14695
= 14705 14706
spec 22 14568 2323
spec 14707 51 14708
subst 14615 14620 14617 14704 14709
subst 14615 14617 14607 14618 14710
refl 14611
law 14712
subst 14614 14610 14607 14711 14713
+ 14587 1
+ 5 14705
= 14715 14716
spec 22 14569 2323
spec 14717 51 14718
subst 14606 14611 14608 14714 14719
subst 14606 14608 14598 14609 14720
refl 14602
law 14722
subst 14605 14601 14598 14721 14723
+ 14588 1
+ 5 14715
= 14725 14726
spec 22 14570 2323
spec 14727 51 14728
subst 14597 14602 14599 14724 14729
subst 14597 14599 14572 14600 14730
refl 14593
law 14732
subst 14596 14592 14572 14731 14733
+ 14589 1
+ 51 14725
= 14735 14736
spec 13218 14571 13219
spec 14737 51 14738
subst 14591 14593 14573 14734 14739
s 14572
= 1 14590
+ 14572 0
s 14743
+ 14589 0
s 14745
= 14746 198
add0 14572
law 14748
refl 14744
law 14750
subst 14747 14743 14572 14749 14751
addS 14572 0
law 14753
subst 14591 14744 14741 14752 14754
refl 14582
law 14756
subst 14742 14582 14741 14755 14757
= 14579 198
= 14578 1
+ 1 14557
+ 1 14761
+ 51 14762
* 221 14763
+ 5 344
+ 5 14765
+ 51 14766
* 11409 14767
= 14768 1
+ 1 14567
+ 14763 14770
+ 5 14584
+ 14767 14772
= 14773 1
+ 14762 14770
+ 51 14775
+ 14766 14772
+ 51 14777
= 14778 221
= 14777 1
+ 14761 14770
+ 1 14781
+ 14765 14772
+ 5 14783
= 14784 8
= 14783 1
+ 14557 14770
+ 1 14787
+ 344 14772
+ 5 14789
= 14790 8
+ 344 8
+ 5 14628
= 14792 14793
spec 14635 1 14636
spec 14794 14567 14795
refl 14788
law 14797
subst 14791 14787 14569 14796 14798
+ 14765 1
= 14800 14793
spec 22 14557 2323
spec 14801 14770 14802
subst 14786 14788 14570 14799 14803
refl 14782
law 14805
subst 14785 14781 14570 14804 14806
+ 14766 1
+ 5 14800
= 14808 14809
spec 22 14761 2323
spec 14810 14770 14811
subst 14780 14782 14571 14807 14812
refl 14776
law 14814
subst 14779 14775 14571 14813 14815
+ 14767 1
+ 51 14808
= 14817 14818
spec 13218 14762 13219
spec 14819 14770 14820
subst 14774 14776 14572 14816 14821
* 51 14763
* 1 14763
+ 14823 14824
* 51 14767
* 5 14767
+ 14826 14827
= 14828 1
+ 14763 14824
+ 14767 14827
= 14831 14817
= 14827 1
* 1 14762
+ 52 14834
* 5 14766
+ 4112 14836
= 14837 1
+ 1 14834
+ 5 14836
= 14840 8
= 14836 1
* 1 14761
+ 14557 14843
* 5 14765
+ 344 14845
= 14846 14628
* 5 8
+ 344 59
= 14848 14849
spec 73 1 11300
spec 14850 14557 14851
refl 14844
law 14853
subst 14847 14843 14566 14852 14854
spec 14850 14761 14851
subst 14842 14844 14567 14855 14856
refl 14839
law 14858
subst 14841 14834 14567 14857 14859
+ 1 14836
= 14837 14861
refl 14835
law 14863
subst 14862 52 1 11308 14864
subst 14838 14839 14770 14860 14865
spec 11315 14762 11316
subst 14833 14835 14770 14866 14867
refl 14830
law 14869
subst 14832 14824 14770 14868 14870
+ 1 14827
= 14828 14872
= 14826 1
* 51 14762
+ 13340 14875
* 51 14766
+ 13340 14877
= 14878 1
+ 51 14875
+ 51 14877
= 14881 221
= 14877 1
* 51 14761
+ 55 14884
* 51 14765
+ 11696 14886
= 14887 1
+ 1 14884
+ 5 14886
= 14890 8
= 14886 1
* 51 14557
+ 55 14893
* 51 344
+ 11696 14895
= 14896 1
+ 1 14893
+ 5 14895
= 14899 8
spec 56 14557 1635
refl 14898
law 14902
subst 14900 14893 14557 14901 14903
+ 1 14895
= 14896 14905
refl 14894
law 14907
subst 14906 55 1 11784 14908
subst 14897 14898 14761 14904 14909
spec 12669 1 12670
spec 12668 14557 14911
subst 14892 14894 14761 14910 14912
refl 14889
law 14914
subst 14891 14884 14761 14913 14915
+ 1 14886
= 14887 14917
refl 14885
law 14919
subst 14918 55 1 11784 14920
subst 14888 14889 14762 14916 14921
spec 12668 14761 14911
subst 14883 14885 14762 14922 14923
refl 14880
law 14925
subst 14882 14875 14762 14924 14926
+ 1 14877
= 14878 14928
refl 14876
law 14930
subst 14929 13340 51 13355 14931
subst 14879 14880 14763 14927 14932
spec 13362 14762 13363
subst 14874 14876 14763 14933 14934
refl 14825
law 14936
subst 14873 14823 14763 14935 14937
subst 14829 14830 14771 14871 14938
spec 11413 1 11414
spec 11412 14763 14940
subst 14769 14825 14771 14939 14941
subst 14769 14771 14572 14822 14942
* 221 14574
* 11409 14577
= 14945 11410
= 14577 1
* 221 221
* 11409 11409
= 14949 1
+ 221 14761
spec 13217 14761 13796
* 1 221
+ 13360 14953
* 51 11409
* 5 11409
+ 14955 14956
= 14957 1
+ 221 14953
+ 11409 14956
= 14960 13216
= 14956 1
+ 52 14557
+ 4112 344
+ 1 344
= 14964 14965
refl 14963
law 14967
subst 14966 52 1 11308 14968
spec 11315 1 11316
subst 14962 14963 14761 14969 14970
refl 14959
law 14972
subst 14961 14953 14761 14971 14973
+ 1 14956
= 14957 14975
= 14955 1
+ 13340 11696
= 14978 1
+ 51 55
+ 51 11696
= 14981 221
refl 14980
law 14983
subst 14982 55 1 11784 14984
+ 1 11696
= 14978 14986
refl 13361
law 14988
subst 14987 13340 51 13355 14989
subst 14979 14980 221 14985 14990
spec 13362 1 13363
subst 14977 13361 221 14991 14992
refl 14954
law 14994
subst 14976 13360 221 14993 14995
subst 14958 14959 14951 14974 14996
spec 11412 221 14940
subst 14950 14954 14951 14997 14998
subst 14950 14951 14763 14952 14999
* 221 198
* 11409 6
= 15002 11410
refl 15001
law 15004
subst 15003 198 221 13818 15005
* 1 6
= 14577 15007
refl 14574
law 15009
subst 15008 198 221 13818 15010
subst 14947 15001 14948 15006 15011
subst 14947 14948 14763 15000 15012
refl 14944
law 15014
subst 14946 14574 14763 15013 15015
* 1 14577
= 14578 15017
refl 14575
law 15019
subst 15018 198 221 13818 15020
subst 14760 14944 14764 15016 15021
subst 14760 14764 14572 14943 15022
refl 14576
law 15024
subst 14759 14575 14572 15023 15025
subst 14581 14741 14582 14758 15026
subst 14581 14582 14573 14740 15027
subst 14580 14576 14573 15028 15025
+ 51 221
+ 51 14761
* 15030 15031
+ 51 11409
+ 51 14765
* 15033 15034
= 15035 1
+ 1 14770
+ 51 15037
+ 15031 15038
+ 5 14772
+ 51 15040
+ 15034 15041
= 15042 1
+ 14761 15038
+ 51 15044
+ 14765 15041
+ 51 15046
= 15047 221
= 15046 1
+ 14557 15038
+ 1 15050
+ 344 15041
+ 5 15052
= 15053 8
= 15052 1
+ 14557 15037
+ 51 15056
+ 344 15040
+ 51 15058
= 15059 221
= 15058 1
spec 14794 14770 14795
subst 15061 14788 14570 14799 15062
refl 15057
law 15064
subst 15060 15056 14570 15063 15065
spec 14630 15037 14637
subst 15055 15057 14598 15066 15067
refl 15051
law 15069
subst 15054 15050 14598 15068 15070
spec 14801 15038 14802
subst 15049 15051 14599 15071 15072
subst 15049 14599 14572 14600 15073
refl 15045
law 15075
subst 15048 15044 14572 15074 15076
+ 15034 1
+ 51 14800
= 15078 15079
spec 13218 14761 13219
spec 15080 15038 15081
subst 15043 15045 14573 15077 15082
* 51 15031
* 221 15031
+ 15084 15085
* 51 15034
* 11409 15034
+ 15087 15088
= 15089 1
+ 15031 15085
+ 15034 15088
= 15092 15078
= 15088 1
+ 1 14566
+ 15031 15095
+ 5 14583
+ 15034 15097
= 15098 1
+ 14761 15095
+ 51 15100
+ 14765 15097
+ 51 15102
= 15103 221
= 15102 1
+ 14557 15095
+ 1 15106
+ 344 15097
+ 5 15108
= 15109 8
spec 14794 14566 14795
refl 15107
law 15112
subst 15110 15106 14770 15111 15113
spec 14801 15095 14802
subst 15105 15107 15037 15114 15115
refl 15101
law 15117
subst 15104 15100 15037 15116 15118
spec 15080 15095 15081
subst 15099 15101 15038 15119 15120
* 1 15031
+ 15084 15122
* 5 15034
+ 15087 15124
= 15125 1
+ 15031 15122
+ 15034 15124
= 15128 15078
= 15124 1
+ 52 14843
+ 4112 14845
= 15132 1
+ 1 14843
+ 5 14845
= 15135 8
refl 15134
law 15137
subst 15136 14843 14566 14852 15138
+ 1 14845
= 15132 15140
refl 15131
law 15142
subst 15141 52 1 11308 15143
subst 15133 15134 15095 15139 15144
spec 11315 14761 11316
subst 15130 15131 15095 15145 15146
refl 15127
law 15148
subst 15129 15122 15095 15147 15149
+ 1 15124
= 15125 15151
= 15087 1
+ 13340 14884
+ 13340 14886
= 15155 1
+ 51 14884
+ 51 14886
= 15158 221
refl 15157
law 15160
subst 15159 14884 14761 14913 15161
= 15155 14917
refl 15154
law 15164
subst 15163 13340 51 13355 15165
subst 15156 15157 15031 15162 15166
spec 13362 14761 13363
subst 15153 15154 15031 15167 15168
refl 15123
law 15170
subst 15152 15084 15031 15169 15171
subst 15126 15127 15096 15150 15172
spec 11412 15031 14940
subst 15094 15123 15096 15173 15174
subst 15094 15096 15038 15121 15175
refl 15091
law 15177
subst 15093 15085 15038 15176 15178
+ 1 15088
= 15089 15180
refl 15086
law 15182
subst 15181 15084 15031 15169 15183
subst 15090 15091 15039 15179 15184
* 15033 1
+ 55 11410
= 15186 15187
spec 11413 221 11414
spec 15188 15031 15189
subst 15036 15086 15039 15185 15190
subst 15036 15039 14573 15083 15191
* 198 1
s 15193
* 15030 15194
* 15033 14563
= 15196 15186
= 14563 1
+ 14761 51
+ 14765 51
= 15200 1
+ 51 14557
+ 1 15202
spec 12701 14557 12703
+ 14557 51
+ 1 15205
+ 344 51
+ 5 15207
= 15208 8
= 14628 14965
spec 15 14557 1635
spec 15210 51 15211
refl 15206
law 15213
subst 15209 15205 15202 15212 15214
spec 14801 51 14802
subst 15201 15206 15203 15215 15216
subst 15201 15203 15031 15204 15217
s 14761
= 1 15200
+ 14761 0
s 15221
+ 14765 0
s 15223
= 15224 198
add0 14761
law 15226
refl 15222
law 15228
subst 15225 15221 14761 15227 15229
addS 14761 0
law 15231
subst 15201 15222 15219 15230 15232
refl 15199
law 15234
subst 15220 15199 15219 15233 15235
= 14563 198
= 14562 1
* 221 1
* 11409 5
= 15240 1
+ 55 14557
+ 11696 344
= 15243 14965
refl 15242
law 15245
subst 15244 55 1 11784 15246
spec 11412 1 14940
subst 15241 15242 14761 15247 15248
= 14562 64
refl 15193
law 15251
subst 15250 198 221 13818 15252
subst 15238 15239 14761 15249 15253
refl 15194
law 15255
subst 15237 15193 14761 15254 15256
subst 15198 15219 15199 15236 15257
subst 15198 15199 15031 15218 15258
refl 15195
law 15260
subst 15197 15194 15031 15259 15261
* 1 14563
= 14564 15263
s 198
= 14561 1
+ 221 51
+ 11409 51
= 15268 1
+ 51 13800
+ 51 13773
= 15271 221
refl 15270
law 15273
subst 15272 13800 221 13802 15274
spec 13217 51 13796
subst 15269 15270 15030 15275 15276
s 221
= 1 15268
+ 221 0
s 15280
+ 11409 0
s 15282
= 15283 198
add0 221
law 15285
refl 15281
law 15287
subst 15284 15280 221 15286 15288
addS 221 0
law 15290
subst 15269 15281 15278 15289 15291
refl 15267
law 15293
subst 15279 15267 15278 15292 15294
= 14561 198
refl 15265
law 15297
subst 15296 198 221 13818 15298
subst 15266 15278 15267 15295 15299
subst 15266 15267 15030 15277 15300
* 15265 15194
refl 15302
law 15303
subst 15264 15265 15030 15301 15304
subst 14565 15195 15032 15262 15305
subst 14565 15032 14573 15192 15306
subst 14565 14573 14576 15029 15307
subst 14560 198 5 6297 15308
mp 14553 14554 15309
intro 15310
mp 14550 1635 15311
intro 15312
gen 15313
mp 201 6290 15314
intro 15315
dne 15316
intro 15317
gen 15318
mp 352 14544 15319
intro 15320
spec 203 1 1635
mp 197 15322 6259
intro 15323
gen 15324
mp 343 15321 15325
intro 15326
imp 321 89
all 15328
= 9907 17
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
imp 621 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
* 198 5
spec 305 15340 1635
spec 15339 17 15341
imp 629 89
all 15343
imp 15344 89
spec 15343 1 1635
imp 9914 629
* 386 1
+ 15348 5
= 15349 517
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 8873 15354
imp 15355 89
imp 15356 9247
all 15357
= 314 524
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 312 15363
imp 15364 89
= 524 323
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
imp 312 15370
imp 15371 89
imp 15365 15372
all 15373
all 15374
spec 334 117 1635
spec 15375 17 15376
spec 15358 5 15377
spec 15347 1 15378
mp 321 15379 1635
mp 330 15346 15380
intro 15381
mp 15345 1635 15382
intro 15383
gen 15384
mp 15329 15342 15385
intro 15386
dne 15387
gen 15388
gen 15389
gen 15390
mp 341 15327 15391
intro 15392
mp 320 1635 10046
intro 15394
dne 15395
mp 312 1635 15396
mp 318 1635 1635
intro 15398
intro 15399
mp 320 1635 15400
intro 15401
dne 15402
spec 469 1 1635
= 1 10059
subst 15405 314 132 1635 10067
subst 2480 314 323 10068 15406
mp 324 15404 15407
intro 15408
mp 471 1635 15409
intro 15410
gen 15411
mp 317 15403 15412
intro 15413
dne 15414
mp 327 15397 15415
intro 15416
intro 15417
gen 15418
gen 15419
gen 15420
gen 15421
mp 335 15393 15422
intro 15423
= 294 173
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 292 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 304 15434
all 15435
= 6303 0
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 6301 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
ind 304
+ 58 0
= 15448 0
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 225 15453
imp 15454 89
spec 15444 0 1635
mp 225 1635 13745
* 198 0
+ 15458 0
= 15459 0
spec 15450 0 1635
* 6 0
+ 15462 0
= 15463 1
mul0 198
law 15465
add0 15458
law 15467
subst 15464 15458 0 15466 15468
mp 15460 15461 15469
intro 15470
mp 15452 15457 15471
intro 15472
mp 15455 15456 15473
intro 15474
mp 15446 15447 15475
+ 576 5
= 15477 288
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
imp 6318 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
mp 298 1635 1635
intro 15488
intro 15489
mp 300 1635 15490
intro 15491
dne 15492
+ 10099 5
= 15494 566
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 6334 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
= 6 288
imp 15505 89
+ 3303 1
= 15507 566
imp 15508 89
all 15509
imp 15510 89
+ 576 173
= 15512 288
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
imp 15511 15517
imp 15518 89
spec 15502 6 1635
imp 13772 89
+ 1311 1
= 15522 5
imp 15523 89
all 15524
imp 15525 89
imp 15521 15526
imp 4813 15527
spec 215 6 1635
spec 15528 288 15529
mp 9219 15530 1635
mp 15506 15531 1635
mp 15511 1635 15532
+ 293 6
= 15534 173
spec 15514 1 1635
+ 573 173
= 15537 1
s 294
s 10089
= 15540 198
refl 15539
law 15542
subst 15541 294 17 1635 15543
addS 293 5
law 15545
subst 15538 15539 173 15544 15546
mp 15535 15536 15547
intro 15548
mp 15516 15533 15549
intro 15550
mp 15519 15520 15551
intro 15552
mp 15504 1635 15553
intro 15554
+ 576 0
= 15556 288
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 8377 15561
imp 15562 89
spec 15502 0 1635
spec 225 117 1635
mp 8377 1635 15565
* 288 198
+ 15567 0
= 15568 173
spec 15558 198 1635
+ 10512 0
= 15571 1
+ 293 288
= 10356 1
+ 64 1
+ 64 173
= 15575 15576
= 1 566
= 1 173
refl 6
law 15580
subst 15579 6 288 1635 15581
refl 288
law 15583
subst 15578 288 6 15582 15584
+ 58 6
refl 15586
law 15587
subst 15577 6 288 15585 15588
subst 15574 15534 173 15547 15589
mulS 288 1
law 15591
add0 15567
law 15593
subst 15572 15567 15573 15592 15594
subst 15572 15573 173 15590 15595
mp 15569 15570 15596
intro 15597
mp 15560 15566 15598
intro 15599
mp 15563 15564 15600
intro 15601
mp 15504 1635 15602
intro 15603
mp 15506 15555 15604
intro 15605
dne 15606
mp 15504 1635 15607
intro 15608
gen 15609
mp 297 15493 15610
intro 15611
dne 15612
intro 15613
mp 300 1635 10246
intro 15615
dne 15616
mp 292 15614 15617
mp 15487 1635 15618
intro 15619
gen 15620
mp 303 1635 15621
intro 15622
dne 15623
intro 15624
gen 15625
mp 15436 15476 15626
gen 15627
mp 306 15424 15628
intro 15629
= 8 288
imp 15631 89
all 15632
imp 15633 89
imp 15634 273
imp 234 15635
all 15636
imp 15637 277
imp 15638 89
imp 15639 89
imp 234 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 285 15645
all 15646
imp 817 273
imp 234 15648
all 15649
imp 15650 205
imp 15651 89
imp 15652 89
imp 234 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
ind 285
= 59 173
imp 15660 89
all 15661
imp 15662 89
imp 817 15663
imp 234 15664
all 15665
imp 107 89
imp 15666 15667
imp 15668 89
imp 15669 89
imp 225 15670
imp 15671 89
spec 15656 198 1635
= 221 0
imp 15674 89
all 15675
imp 15676 89
spec 186 0 1635
spec 5126 1 5127
spec 5125 0 15679
mp 234 15680 1635
mp 817 15681 1635
mp 15677 15678 15682
intro 15683
dne 15684
intro 15685
intro 15686
gen 15687
mp 15666 1635 15688
mp 107 15689 8638
intro 15690
mp 15669 15457 15691
intro 15692
mp 15672 15673 15693
intro 15694
mp 15658 15659 15695
= 8 566
imp 15697 89
all 15698
imp 15699 89
imp 15700 273
imp 234 15701
all 15702
imp 640 89
imp 15703 15704
imp 15705 89
imp 15706 89
imp 234 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
* 5 173
= 221 15713
imp 15714 89
all 15715
imp 15716 89
* 17 288
= 59 15718
imp 15719 89
all 15720
imp 15721 89
imp 15634 15722
imp 234 15723
all 15724
= 118 15713
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 15725 15730
imp 15731 89
imp 15732 89
imp 15717 15733
imp 15734 89
spec 15710 15007 1635
spec 241 1 1635
spec 240 6 15737
mp 234 15738 1635
spec 225 5 1635
mp 5121 15739 15740
mp 15717 1635 15741
imp 15579 89
= 70 117
imp 15744 89
all 15745
imp 15746 89
= 70 153
imp 15748 89
all 15749
imp 15750 89
imp 15747 15751
spec 254 1 1635
spec 253 5 15753
spec 15752 173 15754
imp 368 421
imp 234 15756
spec 15757 1 1635
mp 234 15758 1635
spec 256 17 13051
spec 214 173 10618
mp 15634 15761 1635
mp 15743 15762 1635
mp 292 15760 15763
mp 269 15759 15764
mp 273 15755 15765
mp 15722 1635 15766
intro 15767
= 64 15713
spec 15720 5 1635
= 5847 15718
subst 1259 1 173 1635 3500
* 1 288
= 293 15773
spec 66 173 1635
spec 15774 5 15775
subst 15771 173 1 15772 15776
mp 15769 15770 15777
intro 15778
mp 15722 1635 15779
intro 15780
mp 15743 15768 15781
intro 15782
dne 15783
intro 15784
intro 15785
gen 15786
mp 15725 1635 15787
= 8 15713
imp 15789 89
all 15790
imp 15791 89
spec 3860 1 3861
spec 7022 15007 15793
mp 126 15794 1635
spec 264 1 1635
spec 263 6 15796
mp 5121 15797 15740
mp 15792 15795 15798
mp 15729 15788 15799
intro 15800
mp 15732 15742 15801
intro 15802
mp 15735 15736 15803
intro 15804
intro 15805
mp 126 1635 1635
intro 15807
intro 15808
mp 278 1635 15809
intro 15810
dne 15811
mp 126 15806 15812
intro 15813
mp 276 1635 1635
intro 15815
intro 15816
mp 278 1635 15817
intro 15818
dne 15819
mp 276 15814 15820
intro 15821
mp 279 1635 1635
intro 15823
intro 15824
mp 281 1635 15825
intro 15826
dne 15827
mp 279 15822 15828
intro 15829
mp 281 1635 9180
intro 15831
dne 15832
mp 234 15830 15833
intro 15834
mp 282 15835 1635
mp 15712 1635 15836
intro 15837
gen 15838
mp 284 1635 15839
intro 15840
dne 15841
intro 15842
gen 15843
mp 15647 15696 15844
gen 15845
mp 287 15630 15846
intro 15847
+ 4116 1
= 15849 69
imp 15850 89
all 15851
imp 15852 89
= 25 4116
imp 15854 89
all 15855
imp 15856 89
= 118 12060
imp 15858 89
all 15859
imp 15860 89
+ 12060 1
= 15862 5
imp 15863 89
all 15864
imp 15865 89
imp 15866 126
imp 15861 15867
spec 7023 4112 7024
spec 15868 59 15869
= 5 4112
spec 8642 4112 8643
= 1 4116
refl 4112
law 15874
subst 15873 4112 5 4122 15875
mp 15871 15872 15876
mp 15857 15870 15877
= 15862 153
imp 15879 89
all 15880
imp 15881 89
imp 234 15882
imp 7076 15883
= 152 748
imp 15885 89
all 15886
imp 15887 89
imp 113 15888
imp 7080 15889
all 15890
= 5797 153
imp 15892 89
all 15893
imp 15894 89
imp 113 15895
imp 8415 15896
all 15897
all 15898
spec 162 5 1635
spec 15899 5 15900
spec 15891 51 15901
spec 15884 1 15902
mp 9211 15903 9213
mp 234 15904 1635
mp 15853 15878 15905
intro 15906
gen 15907
gen 15908
mp 265 15848 15909
intro 15910
+ 13775 1
= 15912 13773
imp 15913 89
all 15914
imp 15915 89
= 7507 18
imp 15917 89
all 15918
imp 15919 89
imp 15920 7020
all 15921
spec 171 5 1635
spec 15922 1 15923
spec 169 51 15924
= 174 13773
imp 15926 89
all 15927
imp 15928 89
= 15912 173
imp 15930 89
all 15931
imp 15932 89
+ 12222 1
= 15934 288
imp 15935 89
all 15936
imp 15937 89
= 15934 5
imp 15939 89
all 15940
imp 15941 89
imp 4813 15942
imp 15938 15943
+ 11421 1
= 15945 17
imp 15946 89
all 15947
imp 15948 89
= 15945 5
imp 15950 89
all 15951
imp 15952 89
imp 113 15953
imp 15949 15954
all 15955
spec 130 13773 1635
spec 15956 6 15957
spec 15944 13800 15958
= 13773 6
imp 13777 15942
spec 115 13773 1635
spec 15961 6 15962
subst 15579 6 11409 13789 15581
subst 13777 11409 6 15964 13774
mp 15960 15963 15965
mp 15933 15959 15966
= 7 13773
imp 15968 89
all 15969
imp 15970 89
imp 191 4813
imp 8427 15972
spec 4822 198 4823
spec 15973 13800 15974
mp 178 15975 1635
= 198 13800
imp 13799 191
spec 115 198 1635
spec 15978 13800 15979
subst 13803 13800 221 13802 13816
subst 13799 221 13800 15981 13818
mp 15977 15980 15982
mp 15971 15976 15983
mp 15929 15967 15984
mp 15916 15925 15985
intro 15986
gen 15987
gen 15988
mp 258 15911 15989
intro 15990
= 878 353
imp 15992 89
all 15993
imp 15994 89
* 117 64
= 15996 69
spec 15993 64 1635
* 132 11876
= 15999 1
* 243 5
* 748 17
= 16002 5847
refl 16001
law 16004
subst 16003 243 17 1635 16005
= 1 16002
spec 12573 1 12574
spec 12105 5 16008
subst 16007 16001 15996 16009 16005
subst 16000 16001 69 16006 16010
mp 15997 15998 16011
intro 16012
mp 15995 1635 16013
intro 16014
gen 16015
mp 246 1635 16016
intro 16017
dne 16018
intro 16019
gen 16020
gen 16021
gen 16022
mp 255 15991 16023
intro 16024
+ 13340 1
= 16026 69
imp 16027 89
all 16028
imp 16029 89
= 221 13340
imp 16031 89
all 16032
imp 16033 89
= 16026 5
imp 16035 89
all 16036
imp 16037 89
imp 16038 234
imp 16034 16039
spec 5126 13340 5127
spec 16040 59 16041
= 51 13340
= 51 1
imp 16044 234
spec 115 51 1635
spec 16045 13340 16046
= 1 13340
refl 13340
law 16049
subst 16048 13340 51 13355 16050
mp 16043 16047 16051
mp 16034 16042 16052
= 16026 153
imp 16054 89
all 16055
imp 16056 89
imp 234 16057
imp 498 16058
= 10814 748
imp 16060 89
all 16061
imp 16062 89
imp 113 16063
imp 364 16064
all 16065
spec 10829 5 10830
spec 16066 51 16067
spec 16059 1 16068
mp 230 16069 1635
mp 234 16070 1635
mp 16030 16053 16071
intro 16072
intro 16073
gen 16074
gen 16075
mp 242 16025 16076
intro 16077
gen 5134
mp 226 16078 16079
intro 16080
spec 4822 1 4823
spec 6938 5 16082
spec 8625 1 8626
mp 113 16084 1635
mp 192 16085 1635
mp 191 16083 16086
mp 209 16087 1635
mp 6962 6963 16088
intro 16089
dne 16090
intro 16091
intro 16092
gen 16093
gen 16094
mp 220 16081 16095
intro 16096
mp 197 15322 1635
spec 5035 1 1635
= 5028 1
subst 786 17 140 4864 3975
= 5028 133
+ 51 1428
+ 117 198
+ 132 6
= 1 16105
= 16105 1
+ 117 221
+ 132 11409
= 16109 1
+ 51 118
+ 51 4836
= 16112 221
spec 4858 1 4859
refl 16111
law 16115
subst 16113 118 1428 16114 16116
+ 132 221
+ 51 133
= 16118 16119
spec 4954 51 4955
spec 16120 1 16121
subst 16110 16111 16103 16117 16122
= 16105 133
refl 16104
law 16125
subst 16124 198 221 13818 16126
subst 16107 16108 16103 16123 16127
subst 16106 16104 16103 16128 16126
+ 12015 1
+ 11392 5
= 16131 1
+ 11392 1
= 16133 16119
spec 13218 117 13219
spec 16134 1 16135
subst 16132 16111 16103 16117 16136
= 5028 13
refl 670
law 16139
subst 16138 288 12015 12237 16140
subst 16100 16130 16103 16137 16141
subst 16100 16103 16104 16129 16142
subst 16102 198 5 6297 16143
subst 16100 140 17 16101 16144
mp 1151 16099 16145
intro 16146
mp 5037 1635 16147
intro 16148
gen 16149
mp 201 16098 16150
intro 16151
dne 16152
mp 1154 1635 16153
intro 16154
subst 4244 0 1 3501 4252
subst 4857 25 5 1635 16156
mp 37 1635 16157
intro 16158
dne 16159
mp 1154 1635 16160
intro 16161
mp 197 16155 16162
intro 16163
dne 16164
mp 1154 1635 16165
intro 16166
gen 16167
mp 112 1635 16168
intro 16169
dne 16170
intro 16171
intro 16172
gen 16173
gen 16174
mp 216 16097 16175
intro 16176
imp 191 89
= 8 173
imp 16179 89
all 16180
imp 16181 89
imp 16178 16182
all 16183
imp 211 16184
all 16185
imp 102 89
imp 16187 817
all 16188
ind 211
mp 102 1635 5133
intro 16191
dne 16192
intro 16193
gen 16194
mp 16189 16190 16195
= 25 288
imp 16197 89
all 16198
imp 16199 89
spec 180 1 1635
spec 179 17 16201
imp 15704 368
spec 16203 1 1635
imp 640 8399
spec 180 17 1635
spec 16205 1 16206
mp 126 16207 1635
subst 3846 198 5 6297 16208
mp 1154 1635 16209
intro 16210
mp 277 16204 16211
mp 269 16202 16212
subst 15700 198 5 6297 16213
mp 16200 1635 16214
intro 16215
gen 16216
mp 201 16098 16217
intro 16218
dne 16219
mp 16182 1635 16220
intro 16221
spec 102 6 1635
subst 15634 0 1 3501 16223
mp 16182 1635 16224
intro 16225
mp 197 16222 16226
intro 16227
dne 16228
intro 16229
gen 16230
intro 16231
gen 16232
mp 16186 16196 16233
mp 212 16177 16234
intro 16235
= 198 0
imp 16237 89
= 6 198
imp 16239 89
all 16240
imp 16241 89
imp 16238 16242
imp 203 16243
all 16244
imp 6239 89
= 0 198
imp 16247 89
all 16248
imp 16249 89
imp 16246 16250
ind 203
mp 6239 1635 5490
intro 16253
dne 16254
intro 16255
mp 16251 16252 16256
= 198 198
spec 16240 1 1635
refl 198
law 16260
mp 16258 16259 16261
intro 16262
intro 16263
intro 16264
gen 16265
mp 16245 16257 16266
mp 204 16236 16267
intro 16268
mp 191 16083 1635
spec 115 1 1635
spec 114 5 16271
mp 1259 16272 2242
mp 209 16270 16273
mp 6962 6963 16274
intro 16275
intro 16276
gen 16277
gen 16278
mp 195 16269 16279
intro 16280
nz 1
law 16282
+ 5 198
= 16284 3507
+ 1 6
= 16286 3495
= 6 0
imp 16287 16288
+ 1 173
= 16290 13
= 173 5
imp 16291 16292
all 16293
spec 46 198 1635
spec 16294 0 16295
spec 16289 5 16296
+ 17 6
= 16298 1
subst 13756 5 3507 7320 1635
+ 17 11409
= 16301 1
+ 17 221
= 16303 13766
spec 11494 51 11495
spec 16304 1 16305
subst 16302 12700 13753 13764 16306
= 16298 25
refl 16284
law 16309
subst 16308 198 221 13818 16310
subst 16299 12699 13753 16307 16311
subst 16299 13753 7 13794 16312
subst 16299 7 3507 16300 16313
mp 16285 16297 16314
mp 16237 16283 16315
mp 89 1635 16316
intro 16317
gen 16318
mp 184 1635 16319
intro 16320
dne 16321
intro 16322
gen 16323
mp 187 16281 16324
intro 16325
spec 8425 1 1635
= 5022 198
subst 1033 5 25 7185 1732
+ 51 42
= 1 1145
= 1145 1
+ 42 51
+ 935 51
= 16334 1
+ 1 13757
spec 12701 17 12703
+ 1 13775
+ 5 12222
= 16339 8
refl 16338
law 16341
subst 16340 13775 13757 14181 16342
spec 2322 51 2324
subst 16335 16338 16336 16343 16344
subst 16335 16336 16330 16337 16345
s 42
= 1 16334
+ 42 0
s 16349
+ 935 0
s 16351
= 16352 198
add0 42
law 16354
refl 16350
law 16356
subst 16353 16349 42 16355 16357
addS 42 0
law 16359
subst 16335 16350 16347 16358 16360
refl 16333
law 16362
subst 16348 16333 16347 16361 16363
= 1145 198
refl 5089
law 16366
subst 16365 25 42 6530 16367
subst 16332 16347 16333 16364 16368
subst 16332 16333 16330 16346 16369
subst 16331 5089 16330 16370 16367
+ 12015 5
= 16372 1
+ 51 140
= 16374 221
refl 13766
law 16376
subst 16375 25 42 6530 16377
= 16130 16111
spec 13218 17 13219
spec 16379 1 16380
subst 16373 13766 16330 16378 16381
= 5022 13
refl 174
law 16384
subst 16383 173 13757 14194 16385
subst 5094 13765 16330 16382 16386
subst 5094 16330 5089 16371 16387
subst 16328 25 5 16329 16388
mp 175 16327 16389
intro 16390
mp 8427 1635 16391
intro 16392
gen 16393
mp 112 1635 16394
intro 16395
dne 16396
intro 16397
gen 16398
gen 16399
mp 181 16326 16400
intro 16401
spec 135 1 1635
+ 118 5
= 16404 18
= 7507 118
= 4836 117
imp 16406 16407
= 7091 8
= 1198 5
imp 16409 16410
all 16411
spec 40 118 1635
spec 16412 17 16413
spec 16408 5 16414
+ 4836 17
= 16416 1
+ 1 935
+ 138 5
= 1 16419
= 16419 1
+ 850 5
= 16422 1
+ 5 1428
spec 32 117 11510
+ 17 4836
= 16426 25
refl 2321
law 16428
subst 16427 118 1428 16114 16429
spec 4923 1 4928
subst 16423 2321 16424 16430 16431
subst 16423 16424 16418 16425 16432
= 16419 13
refl 164
law 16435
subst 16434 140 935 4860 16436
subst 16421 2320 16418 16433 16437
subst 16420 164 16418 16438 16436
+ 1428 5
+ 2948 17
= 16441 1
+ 1 140
+ 5 138
= 16444 8
refl 16443
law 16446
subst 16445 140 935 4860 16447
+ 2948 1
= 16449 7490
spec 22 117 2323
spec 16450 5 16451
subst 16442 16443 16418 16448 16452
= 16416 42
refl 16404
law 16455
subst 16454 118 1428 16114 16456
subst 16417 16440 16418 16453 16457
subst 16417 16418 164 16439 16458
subst 16417 164 18 1635 16459
mp 16405 16415 16460
mp 119 16403 16461
intro 16462
mp 137 1635 16463
intro 16464
gen 16465
mp 167 1635 16466
intro 16467
dne 16468
intro 16469
gen 16470
gen 16471
gen 16472
mp 172 16402 16473
intro 16474
* 369 117
+ 16476 1
= 16477 151
imp 16478 89
all 16479
imp 16480 89
* 517 132
+ 16482 1
= 16483 16476
imp 16484 89
all 16485
imp 16486 89
+ 11852 878
+ 16476 16488
= 16489 151
spec 16485 16488 1635
+ 11877 64
+ 16482 16492
= 16493 5851
subst 4988 480 132 1635 4985
subst 2232 132 480 16495 2234
* 4901 5
+ 11877 16497
+ 16482 16498
* 4901 1
= 16499 16500
= 1 4836
refl 118
law 16503
subst 16502 118 17 1635 16504
subst 786 17 118 16505 3975
= 16499 1
+ 11852 11986
+ 7474 16508
+ 64 16509
* 480 118
* 4901 4836
= 1 16512
= 16512 1
* 2641 1428
* 4569 2948
= 16516 1
+ 64 11852
+ 7474 11986
+ 16518 16519
+ 11876 11877
* 132 517
+ 7480 16522
+ 16521 16523
= 16524 1
+ 11852 16519
+ 64 16526
+ 11877 16523
+ 11876 16528
= 16529 11895
+ 11877 7485
+ 7480 13203
= 16531 16532
spec 14238 7474 14239
spec 16533 11986 16534
refl 16527
law 16536
subst 16530 16526 16509 16535 16537
+ 16521 1
+ 11876 13203
= 16539 16540
spec 12006 11852 12007
spec 16541 16519 16542
subst 16525 16527 16510 16538 16543
* 5 1428
* 369 1428
+ 16545 16546
* 17 2948
* 517 2948
+ 16548 16549
= 16550 1
+ 16518 16546
+ 16521 16549
= 16553 16539
= 16549 1
+ 854 16476
+ 1117 16482
= 16557 1
+ 7474 16476
+ 7480 16482
= 16560 7485
spec 7517 117 7518
refl 16559
law 16563
subst 16561 16476 11986 16562 16564
+ 1 16482
= 16557 16566
refl 16556
law 16568
subst 16567 854 7474 7519 16569
subst 16558 16559 16519 16565 16570
* 517 8
+ 1117 1119
= 16572 16573
spec 8117 1 8118
spec 16574 117 16575
subst 16555 16556 16519 16571 16576
refl 16552
law 16578
subst 16554 16546 16519 16577 16579
+ 1 16549
= 16550 16581
= 16548 1
+ 59 11852
+ 69 11877
= 16585 14060
refl 16584
law 16587
subst 16586 59 64 13263 16588
spec 11264 1 11265
spec 72 117 16590
subst 16583 16584 16518 16589 16591
refl 16547
law 16593
subst 16582 16545 16518 16592 16594
subst 16551 16552 16520 16580 16595
* 4569 1
+ 70 1119
= 16597 16598
* 140 1
+ 243 59
= 16600 16601
all 16602
spec 80 5 1635
spec 16603 369 16604
spec 16599 1428 16605
subst 16517 16547 16520 16596 16606
subst 16517 16520 16510 16544 16607
* 2641 118
* 4569 4836
= 16610 16597
refl 16609
law 16612
subst 16611 118 1428 16114 16613
* 1 4836
= 16512 16615
refl 16511
law 16617
subst 16616 480 2641 4992 16618
subst 16514 16609 16515 16614 16619
subst 16514 16515 16510 16608 16620
subst 16513 16511 16510 16621 16618
+ 7474 11852
+ 64 16623
+ 11986 16624
+ 7480 11877
+ 11876 16626
+ 16522 16627
= 16628 1
+ 11986 16623
+ 64 16630
+ 16522 16626
+ 11876 16632
= 16633 11895
= 16632 1
+ 11986 11852
+ 7474 16636
+ 16522 11877
+ 7480 16638
= 16639 7485
+ 16522 1
+ 1 16522
= 16641 16642
spec 15 11986 1635
spec 16643 11852 16644
refl 16637
law 16646
subst 16640 16636 16508 16645 16647
+ 16522 7485
+ 7480 16641
= 16649 16650
* 369 524
+ 16652 8
+ 16652 1
+ 5 16654
= 16653 16655
all 16656
spec 34 11986 1635
spec 16657 7474 16658
spec 16651 11852 16659
subst 16635 16637 16509 16648 16660
refl 16631
law 16662
subst 16634 16630 16509 16661 16663
+ 16522 11895
+ 11876 16641
= 16665 16666
spec 16657 64 16658
spec 16667 16623 16668
subst 16629 16631 16510 16664 16669
* 480 1
+ 11852 16671
+ 11986 16672
+ 16522 16498
= 16674 16641
= 16498 1
+ 64 7474
+ 11852 16677
+ 11876 7480
+ 11877 16679
= 16680 1
+ 11852 7474
+ 64 16682
+ 11877 7480
+ 11876 16684
= 16685 11895
spec 14061 7474 14062
refl 16683
law 16688
subst 16686 16682 16623 16687 16689
+ 11877 11895
= 16691 16540
spec 14238 64 14239
spec 16692 7474 16693
subst 16681 16683 16624 16690 16694
= 16498 13203
= 16497 1
* 2641 1
* 4569 5
= 16699 1
+ 59 854
+ 69 1117
= 16702 1
+ 64 854
+ 11876 1117
= 16705 11895
refl 16704
law 16707
subst 16706 854 7474 7519 16708
= 16702 8086
refl 16701
law 16711
subst 16710 59 64 13263 16712
subst 16703 16704 16677 16709 16713
spec 16599 1 16605
subst 16700 16701 16677 16714 16715
= 16497 64
refl 16671
law 16718
subst 16717 480 2641 4992 16719
subst 16697 16698 16677 16716 16720
refl 16672
law 16722
subst 16696 16671 16677 16721 16723
subst 16676 16678 16624 16695 16724
refl 16673
law 16726
subst 16675 16672 16624 16725 16727
+ 1 16498
= 16499 16729
+ 16476 16672
refl 16731
law 16732
subst 16730 16476 11986 16562 16733
subst 16507 16673 16625 16728 16734
subst 16507 16625 16510 16670 16735
subst 16507 16510 16511 16622 16736
subst 16501 118 17 16506 16737
subst 16494 480 132 16496 16738
mp 16490 16491 16739
intro 16740
mp 16487 1635 16741
intro 16742
gen 16743
mp 121 1635 16744
intro 16745
dne 16746
mp 16481 1635 16747
intro 16748
gen 16749
mp 136 1635 16750
intro 16751
dne 16752
intro 16753
intro 16754
gen 16755
gen 16756
gen 16757
gen 16758
mp 163 16475 16759
intro 16760
+ 369 117
+ 16762 1
= 16763 138
imp 16764 89
all 16765
imp 16766 89
+ 517 132
+ 16768 1
= 16769 16762
imp 16770 89
all 16771
imp 16772 89
+ 16762 8
= 16774 138
spec 16771 8 1635
+ 16768 18
= 16777 1428
= 16777 7103
= 16777 1
+ 5 1247
+ 1 16781
+ 480 118
+ 4901 4836
= 1 16784
= 16784 1
+ 2641 1428
+ 4569 2948
= 16788 1
+ 1 1247
+ 5 16790
spec 32 1247 11510
+ 369 1428
+ 5 16793
+ 517 2948
+ 17 16795
= 16796 25
= 16795 1
+ 1 16762
+ 5 16768
= 16800 8
spec 4990 117 4991
refl 16799
law 16803
subst 16801 16762 1247 16802 16804
+ 524 8
+ 5 2203
= 16806 16807
all 16808
spec 34 369 1635
spec 16809 1 16810
spec 6487 117 16811
subst 16798 16799 16790 16805 16812
refl 16794
law 16814
subst 16797 16793 16790 16813 16815
+ 4569 1
+ 17 4805
= 16817 16818
spec 4926 369 4927
spec 16819 1428 16820
subst 16789 16794 16791 16816 16821
subst 16789 16791 16782 16792 16822
+ 2641 118
+ 4569 4836
= 16825 16817
refl 16824
law 16827
subst 16826 118 1428 16114 16828
+ 1 4836
= 16784 16830
refl 16783
law 16832
subst 16831 480 2641 4992 16833
subst 16786 16824 16787 16829 16834
subst 16786 16787 16782 16823 16835
subst 16785 16783 16782 16836 16833
+ 1247 13
+ 2161 1308
= 16839 1
+ 1 2641
+ 117 16841
+ 5 4569
+ 132 16843
= 16844 1
+ 117 2641
+ 1 16846
+ 132 4569
+ 5 16848
= 16849 8
spec 4950 369 4956
refl 16847
law 16852
subst 16850 16846 16781 16851 16853
spec 7491 2641 11649
subst 16845 16847 16782 16854 16855
+ 369 13
+ 117 16857
+ 517 1308
+ 132 16859
= 16860 133
= 16859 1
+ 1 480
+ 5 4901
= 16864 8
refl 16863
law 16866
subst 16865 480 2641 4992 16867
spec 6487 5 16811
subst 16862 16863 16841 16868 16869
refl 16858
law 16871
subst 16861 16857 16841 16870 16872
+ 2161 1
+ 132 4805
= 16874 16875
spec 4970 369 4971
spec 16876 13 16877
subst 16840 16858 16842 16873 16878
subst 16840 16842 16782 16856 16879
+ 1247 8
+ 2161 18
= 16882 16874
refl 16881
law 16884
subst 16883 8 13 7826 16885
+ 1 18
= 16777 16887
refl 16774
law 16889
subst 16888 16762 1247 16802 16890
subst 16780 16881 16838 16886 16891
subst 16780 16838 16782 16880 16892
subst 16780 16782 16783 16837 16893
subst 16779 118 17 16506 16894
subst 16778 480 132 16496 16895
mp 16775 16776 16896
intro 16897
mp 16773 1635 16898
intro 16899
gen 16900
mp 121 1635 16901
intro 16902
dne 16903
mp 16767 1635 16904
intro 16905
gen 16906
mp 136 1635 16907
intro 16908
dne 16909
intro 16910
intro 16911
gen 16912
gen 16913
gen 16914
gen 16915
mp 150 16761 16916
intro 16917
= 7489 17
spec 8413 8 1635
+ 369 18
= 16921 1
= 16921 13
subst 1199 4836 117 1635 8821
subst 2244 117 4836 16924 2246
+ 1 2948
+ 1198 5
= 1 16927
= 16927 1
+ 4549 5
= 16930 1
+ 5 2240
spec 32 132 11510
+ 17 480
= 16934 25
spec 4934 1 4935
refl 7490
law 16937
subst 16935 133 2240 16936 16938
+ 17 3849
= 6983 16940
spec 4926 132 4927
spec 16941 1 16942
subst 16931 7490 16932 16939 16943
subst 16931 16932 16926 16933 16944
= 16927 13
refl 7507
law 16947
subst 16946 4836 2948 4961 16948
subst 16929 16449 16926 16945 16949
subst 16928 7507 16926 16950 16948
+ 132 13
+ 369 1308
= 16953 1
+ 5 1198
= 16955 8
refl 16830
law 16957
subst 16956 4836 2948 4961 16958
spec 6488 1 6489
spec 4953 5 16960
subst 16954 16830 16926 16959 16961
= 16921 3849
refl 7489
law 16964
subst 16963 8 13 7826 16965
subst 16922 16952 16926 16962 16966
subst 16922 16926 7507 16951 16967
subst 16923 4836 117 16925 16968
subst 16922 118 17 16506 16969
mp 16919 16920 16970
intro 16971
mp 8415 1635 16972
intro 16973
gen 16974
mp 121 1635 16975
intro 16976
dne 16977
mp 7020 1635 16978
intro 16979
gen 16980
mp 121 1635 16981
intro 16982
dne 16983
intro 16984
intro 16985
gen 16986
gen 16987
gen 16988
mp 131 16918 16989
intro 16990
= 3507 1
spec 111 0 1635
= 4247 1
subst 16994 5 1 1635 4120
mp 16992 16993 16995
intro 16996
intro 16997
gen 16998
gen 16999
mp 116 16991 17000
intro 17001
= 13800 198
spec 105 51 1635
= 1 6
subst 17005 198 221 13818 16261
subst 13804 221 198 17006 13802
mp 17003 17004 17007
intro 17008
gen 17009
mp 108 17002 17010
intro 17011
spec 100 1 1635
mp 3 17013 5947
intro 17014
gen 17015
mp 103 17012 17016
intro 17017
= 3495 1
spec 95 0 1635
mp 17019 17020 13808
intro 17021
gen 17022
mp 98 17018 17023
intro 17024
* 1 0
= 17026 0
spec 90 0 1635
mul0 1
law 17029
mp 17027 17028 17030
intro 17031
gen 17032
mp 93 17025 17033
intro 17034
* 69 198
* 5 198
* 17 17037
= 17036 17038
imp 84 17039
all 17040
* 59 0
* 5 17026
= 17042 17043
ind 84
* 69 0
= 17046 1
= 3983 70
= 1 3979
refl 17026
law 17050
subst 17049 17026 0 17030 17051
refl 3979
law 17053
subst 17048 0 17026 17052 17054
= 1 3983
subst 17056 3979 0 3990 17054
subst 5113 3979 17043 17055 17057
mul0 59
law 17059
subst 17047 0 17043 17058 17060
mp 17044 17045 17061
* 353 6
= 17063 1
+ 82 69
* 353 5
+ 17066 353
= 17067 1
+ 83 69
+ 14486 353
= 17070 1
+ 59 5
* 17 17072
+ 69 17
* 117 17074
= 17075 243
* 17 6
= 1 17077
mulS 5 1
law 17079
refl 17037
law 17081
subst 17078 17037 17072 17080 17082
refl 17073
law 17084
subst 17076 17072 17037 17083 17085
= 1 17075
* 117 973
+ 14486 243
= 17088 17089
spec 12073 59 12074
spec 17090 5 17091
subst 17087 17073 17069 17092 17085
subst 17071 17073 17038 17086 17093
= 17067 13565
refl 17065
law 17096
subst 17095 82 83 1635 17097
subst 17068 17069 17038 17094 17098
mulS 69 1
law 17100
subst 17064 17065 17038 17099 17101
intro 17102
gen 17103
mp 17041 17062 17104
gen 17105
gen 17106
mp 87 17035 17107
intro 17108
* 908 5
= 17110 1
* 1 18
* 5 908
= 17113 1
+ 5847 64
+ 11852 11876
= 17116 1
+ 70 64
+ 153 11876
= 17119 5724
spec 66 1 1635
spec 65 5 17121
refl 17118
law 17123
subst 17120 64 59 17122 17124
+ 1 11876
= 17116 17126
spec 65 17 17121
refl 17115
law 17129
subst 17127 5847 70 17128 17130
subst 17117 17118 77 17125 17131
* 5 118
+ 11852 59
= 17133 17134
spec 73 17 11300
spec 17135 5 17136
subst 17114 17115 77 17132 17137
* 908 1
* 1 908
= 17139 17140
spec 66 18 1635
spec 17141 1 17142
subst 17111 17112 77 17138 17143
gen 17144
gen 17145
gen 17146
mp 81 17109 17147
intro 17148
* 17 16284
* 17 198
+ 69 17151
= 17150 17152
imp 72 17153
all 17154
* 5 3495
+ 59 3979
= 17156 17157
ind 72
* 17 3507
= 17160 1
= 69 1
+ 59 0
+ 69 0
= 17164 973
refl 17163
law 17166
subst 17165 0 3979 17057 17167
= 1 17164
add0 59
law 17170
subst 17169 17163 59 17171 17167
subst 17162 17163 17157 17168 17172
= 17160 70
refl 17156
law 17175
subst 17174 3495 1 13808 17176
subst 17161 59 17157 17173 17177
mp 17158 17159 17178
* 117 16298
= 17180 1
* 17 9
s 18
* 117 17183
= 17184 1
+ 68 17
* 117 18
+ 17187 117
= 17188 1
+ 71 17
+ 353 153
+ 17191 117
= 17192 1
+ 70 17
+ 69 17194
+ 153 117
+ 353 17196
= 17197 993
* 117 6
= 1 17199
mulS 17 1
law 17201
refl 17151
law 17203
subst 17200 17151 17194 17202 17204
refl 17195
law 17206
subst 17198 17194 17151 17205 17207
+ 17191 1
+ 353 5724
= 17209 17210
+ 5994 1
+ 738 8
= 17212 17213
all 17214
spec 23 69 1635
spec 17215 70 17216
spec 17211 17 17217
subst 17193 17195 17152 17208 17218
= 17188 1428
refl 17186
law 17221
subst 17220 68 71 1635 17222
subst 17189 17190 17152 17219 17223
mulS 17 8
law 17225
subst 17185 17186 17152 17224 17226
= 17180 243
addS 5 1
law 17229
refl 17150
law 17231
subst 17228 16284 9 17230 17232
subst 17181 17182 17152 17227 17233
intro 17234
gen 17235
mp 17155 17179 17236
gen 17237
gen 17238
mp 75 17149 17239
intro 17240
= 17037 15340
imp 65 17242
all 17243
= 17026 48
ind 65
= 3979 1
= 1 1069
refl 48
law 17249
subst 17248 48 0 5646 17250
subst 17247 0 48 17251 17030
mp 17245 17246 17252
= 17077 1
= 17074 1
+ 64 5
* 6 17
= 1 17257
spec 62 1 1635
spec 61 5 17259
refl 15340
law 17261
subst 17258 15340 17256 17260 17262
= 17074 42
refl 17072
law 17265
subst 17264 59 64 1635 17266
subst 17255 17256 15340 17263 17267
subst 17254 17072 15340 17268 17080
intro 17269
gen 17270
mp 17244 17253 17271
gen 17272
mp 67 17241 17273
intro 17274
* 6 198
+ 17037 198
= 17276 17277
imp 61 17278
all 17279
+ 17026 0
= 15458 17281
ind 61
= 15462 1
+ 3979 0
= 1 17285
add0 17026
law 17287
refl 17281
law 17289
subst 17286 17281 17026 17288 17290
subst 5113 17026 17281 17291 17052
subst 17284 0 17281 17292 15466
mp 17282 17283 17293
* 173 6
= 17295 1
+ 8440 173
= 17297 1
+ 60 6
+ 69 5
+ 17300 173
= 17301 1
+ 60 5
s 17303
+ 17300 17
s 17305
= 17306 1
+ 17072 1
s 17308
+ 17074 5
s 17310
= 17311 1
+ 17072 198
+ 17074 6
= 17314 16286
refl 17313
law 17316
subst 17315 17072 17037 17083 17317
= 1 17314
addS 17072 1
law 17320
subst 17319 17313 17309 17321 17317
subst 17312 17313 17277 17318 17322
= 17306 198
+ 17300 1
+ 973 5
= 17325 17326
+ 450 1
+ 993 5
= 17328 17329
all 17330
spec 29 59 1635
spec 17331 1 17332
spec 17327 5 17333
refl 17304
law 17335
subst 17324 17303 17308 17334 17336
subst 17307 17309 17277 17323 17337
addS 60 5
law 17339
subst 17302 17304 17277 17338 17340
= 17297 16290
subst 17342 58 60 1635 15588
subst 17298 17299 17277 17341 17343
mulS 6 1
law 17345
subst 17296 15586 17277 17344 17346
intro 17347
gen 17348
mp 17280 17294 17349
gen 17350
mp 63 17275 17351
intro 17352
* 51 198
= 17354 198
imp 56 17355
all 17356
* 51 0
= 17358 0
ind 56
mul0 51
law 17361
mp 17359 17360 17362
* 51 6
= 17364 1
+ 55 51
+ 11696 51
= 17367 1
+ 55 0
s 17369
+ 11696 0
s 17371
= 17372 1
s 55
s 11696
= 17375 198
refl 17374
law 17377
subst 17376 55 1 1635 17378
= 17372 198
add0 55
law 17381
refl 17370
law 17383
subst 17380 17369 55 17382 17384
subst 17373 17374 198 17379 17385
addS 55 0
law 17387
subst 17368 17370 198 17386 17388
mulS 51 1
law 17390
subst 17365 17366 198 17389 17391
intro 17392
gen 17393
mp 17357 17363 17394
mp 57 17353 17395
intro 17396
= 4112 1
+ 17026 1
+ 3979 5
= 17400 1
= 17400 13
refl 17399
law 17403
subst 17402 17026 0 17030 17404
subst 17401 2 1 5947 17405
mulS 1 0
law 17407
subst 17398 17399 1 17406 17408
gen 17409
mp 54 17397 17410
intro 17411
* 0 198
= 17413 0
imp 49 17414
all 17415
* 0 0
= 17417 0
ind 49
mul0 0
law 17420
mp 17418 17419 17421
* 0 6
= 17423 1
+ 48 0
+ 1069 0
= 17426 1
add0 48
law 17428
subst 17427 48 0 1635 17429
mulS 0 1
law 17431
subst 17424 17425 0 17430 17432
intro 17433
gen 17434
mp 17416 17422 17435
mp 50 17412 17436
intro 17437
= 118 25
imp 17439 2224
= 133 8
imp 17441 6009
all 17442
spec 40 17 1635
spec 17443 5 17444
spec 17440 1 17445
= 935 1
spec 14 5 13801
subst 17447 13 8 17448 1635
subst 7192 42 8 17449 6530
mp 36 17446 17450
intro 17451
gen 17452
gen 17453
gen 17454
mp 47 17438 17455
intro 17456
+ 17 198
= 17458 16284
imp 17459 37
imp 38 17460
all 17461
= 3507 3495
imp 17463 109
ind 38
subst 16994 3495 1 13808 1635
subst 755 3507 1 17466 7320
intro 17467
mp 17464 17465 17468
= 5089 9
inj 25 8
law 17471
+ 117 6
= 17473 1
subst 17474 16284 9 17230 1635
= 1 17473
addS 17 1
law 17477
refl 17458
law 17479
subst 17476 17458 5089 17478 17480
subst 16332 17458 9 17475 17481
mp 17470 17472 17482
mp 36 1635 17483
intro 17484
intro 17485
gen 17486
mp 17462 17469 17487
gen 17488
gen 17489
mp 41 17457 17490
intro 17491
+ 117 18
= 17493 1
+ 908 5
= 17495 1
+ 1308 1
= 925 11922
spec 4926 17 4927
spec 17498 1 17499
= 17495 13
refl 19
law 17502
subst 17501 18 1308 4263 17503
subst 17496 17497 31 17500 17504
= 1 17495
+ 908 1
= 17507 11921
spec 7509 5 7510
spec 17508 1 17509
subst 17506 19 20 17510 17503
subst 17494 19 31 17505 17511
gen 17512
gen 17513
gen 17514
mp 35 17492 17515
intro 17516
+ 17 13
+ 140 17
= 1 17519
spec 7509 1 7510
spec 4925 5 17521
refl 26
law 17523
subst 17520 26 17518 17522 17524
= 17493 118
refl 20
law 17527
subst 17526 8 13 7826 17528
subst 17494 17518 26 17525 17529
subst 17496 20 26 17530 17510
gen 17531
gen 17532
gen 17533
mp 30 17517 17534
intro 17535
+ 18 198
+ 17 16284
= 17537 17538
imp 21 17539
all 17540
+ 8 0
+ 5 3495
= 17542 17543
ind 21
+ 18 0
= 17546 1
= 18 25
= 1 3507
refl 3495
law 17550
subst 17549 3495 1 13808 17551
subst 17548 1 3495 17552 7322
add0 8
law 17554
subst 17547 8 17543 17553 17555
mp 17544 17545 17556
+ 908 6
= 17558 1
s 19
s 17495
= 17561 1
s 20
s 17493
= 17564 1
+ 17 9
+ 117 17183
= 17567 118
= 1 16298
subst 17569 16284 9 17230 16310
refl 17566
law 17571
subst 17568 9 16284 17570 17572
= 1 17567
addS 17 8
law 17575
subst 17574 17566 17563 17576 17572
subst 17565 17566 17538 17573 17577
= 17561 198
refl 17560
law 17580
subst 17579 19 20 1635 17581
subst 17562 17563 17538 17578 17582
addS 18 1
law 17584
subst 17559 17560 17538 17583 17585
intro 17586
gen 17587
mp 17541 17557 17588
gen 17589
gen 17590
mp 24 17536 17591
intro 17592
= 16284 13748
imp 14 17594
all 17595
= 3495 2
ind 14
= 1 7861
refl 2
law 17600
subst 17599 2 1 5947 17601
subst 16992 1 2 17602 13808
mp 17597 17598 17603
= 17183 1
s 13
= 1 13751
spec 11 1 1635
spec 10 5 17608
subst 17607 13748 17606 17609 13820
= 17183 198
refl 9
law 17612
subst 17611 8 13 1635 17613
subst 17605 17606 13748 17610 17614
subst 16299 9 13748 17615 17230
intro 17616
gen 17617
mp 17596 17604 17618
gen 17619
mp 16 17593 17620
intro 17621
+ 6 198
s 16284
= 17623 17624
imp 10 17625
all 17626
+ 198 0
= 17628 13805
ind 10
+ 6 0
= 17631 1
subst 16239 1 3495 17552 16261
add0 198
law 17634
subst 17632 198 13805 17633 17635
mp 17629 17630 17636
+ 173 6
= 17638 1
s 7
s 13754
= 17641 1
s 9
s 17183
= 17644 198
refl 17643
law 17646
subst 17645 9 16284 17570 17647
= 17641 198
refl 17640
law 17650
subst 17649 7 9 1635 17651
subst 17642 17643 17624 17648 17652
addS 6 1
law 17654
subst 17639 17640 17624 17653 17655
intro 17656
gen 17657
mp 17627 17637 17658
gen 17659
mp 12 17622 17660
intro 17661
+ 0 198
= 17663 198
imp 3 17664
all 17665
+ 0 0
= 17667 0
ind 3
mp 17668 17669 3503
+ 0 6
= 17671 1
s 2
s 7861
= 17674 198
refl 17673
law 17676
subst 17675 2 1 1635 17677
addS 0 1
law 17679
subst 17672 17673 198 17678 17680
intro 17681
gen 17682
mp 17666 17670 17683
mp 4 17662 17684"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 9 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)) → False)) → False) → False)) → False) → ((((n11 = n9) → (n12 = (n13 + n10))) → ((((n11 = n9) → False) → (n12 = n13)) → False)) → False))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((n11 + n14) = n9) → False)) → False) → (n13 = n12)) → ((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n11) → False)) → False) → (n13 = (n12 + n10))) → False)) → False))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n6 = 0))))))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → (((n0 = (Nat.succ n1)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → (((((n0 = (Nat.succ n1)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → ((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False)) → False)) → False))) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (n1 = 0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = (n0 + n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = (n0 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n4) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = (n0 + n3))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n5) = (n0 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → (((((n0 = 0) → (n5 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n4)))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))))))))))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)))) → (((n11 = n9) → (n12 = (n13 + n10))) ∧ (((n11 = n9) → False) → (n12 = n13))))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n11 + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n14 : Nat, ((n11 + n14) = n9)) → (n13 = n12)) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n11)) → (n13 = (n12 + n10)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n6 = 0))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1))) → (((n0 = (Nat.succ n1)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))) ∧ ((((n0 = (Nat.succ n1)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))) → (∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = n0))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (n1 = 0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = (n0 + n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = (n0 + n1)))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n3) = n1))))) → ((((n2 = 0) → (n4 = (n0 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n4) = (n0 + n1)))))) → ((((n2 = 0) → (n5 = (n0 + n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n5) = (n0 + n3)))))) → (n4 = n5)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → ((((n0 = 0) → (n5 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = (n3 + n1)))))) → (n5 = n4)))))))))))))) :=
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
