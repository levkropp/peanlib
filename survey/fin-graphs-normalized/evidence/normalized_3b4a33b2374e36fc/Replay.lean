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
z
s 1
+ 0 2
= 3 1
v n0
= 5 1
imp 4 6
+ 2 5
v n2
+ 9 2
= 8 10
bot
imp 11 12
all 13
imp 14 12
s 0
+ 16 5
= 17 10
imp 18 12
all 19
imp 20 12
* 10 5
+ 22 0
= 23 1
imp 24 12
all 25
imp 26 12
imp 27 12
imp 21 28
imp 29 12
imp 15 30
imp 31 12
imp 7 32
imp 33 12
= 5 5
imp 34 35
all 36
all 37"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 190 6
imp 197 76
all 198
imp 199 76
all 200
s 94
= 7 202
imp 203 76
all 204
imp 205 76
* 202 1
+ 207 5
= 208 17
imp 209 76
all 210
imp 211 76
imp 212 76
imp 206 213
imp 214 76
imp 215 76
all 216
imp 217 76
all 218
all 219
= 7 94
imp 221 76
all 222
imp 223 76
+ 62 1
= 225 94
imp 226 76
imp 224 227
imp 228 76
imp 229 76
all 230
imp 231 76
imp 232 76
all 233
imp 234 76
imp 194 235
all 236
all 237
= 17 0
= 5 0
imp 239 240
= 190 94
imp 242 76
all 243
imp 244 76
= 7 109
imp 246 76
all 247
imp 248 76
* 94 17
+ 250 1
= 251 109
imp 252 76
imp 249 253
imp 254 76
imp 255 76
all 256
imp 257 76
imp 245 258
imp 259 76
imp 241 260
imp 261 76
imp 229 262
all 263
all 264
all 265
all 266
imp 240 164
= 190 17
imp 269 76
all 270
imp 271 76
imp 272 232
imp 273 76
imp 268 274
imp 275 76
imp 276 76
all 277
imp 278 76
all 279
all 280
= 7 17
imp 282 76
all 283
imp 284 76
imp 173 285
all 286
all 287
s 109
+ 289 1
v n5
s 291
= 290 292
imp 293 76
all 294
imp 295 76
* 289 5
+ 297 94
= 298 291
* 289 1
+ 300 17
= 301 291
imp 302 177
imp 299 303
imp 296 304
all 305
all 306
all 307
all 308
all 309
all 310
+ 202 1
= 312 291
imp 313 76
all 314
imp 315 76
* 109 94
+ 317 17
= 318 291
imp 319 76
imp 316 320
imp 321 76
= 7 291
imp 323 76
all 324
imp 325 76
* 109 5
+ 327 1
= 328 291
imp 329 76
imp 326 330
imp 331 76
= 94 5
= 17 1
imp 334 76
imp 333 335
imp 336 76
imp 332 337
imp 322 338
all 339
all 340
all 341
all 342
all 343
all 344
= 1 94
imp 239 346
* 94 1
+ 348 5
= 349 109
imp 350 76
all 351
imp 352 76
imp 353 76
imp 224 354
imp 355 76
imp 245 356
imp 357 76
imp 347 358
imp 359 76
imp 360 229
imp 262 361
imp 245 362
all 363
all 364
all 365
all 366
imp 360 226
imp 262 368
all 369
all 370
all 371
all 372
= 1 17
imp 240 374
+ 63 5
= 376 94
imp 377 76
all 378
imp 379 76
imp 380 76
imp 285 381
imp 382 76
imp 272 383
imp 384 76
imp 375 385
imp 386 76
= 8 94
imp 388 76
all 389
imp 390 76
imp 387 391
all 392
all 393
all 394
= 8 0
imp 396 76
all 397
imp 398 76
refl 1
law 400
intro 401
+ 5 189
= 403 0
imp 404 164
+ 17 189
= 190 406
imp 407 76
all 408
imp 409 76
= 7 406
imp 411 76
all 412
imp 413 76
* 406 1
+ 415 5
= 416 0
imp 417 76
all 418
imp 419 76
imp 420 76
imp 414 421
imp 422 76
imp 410 423
imp 424 76
imp 405 425
imp 426 76
= 406 0
imp 428 164
+ 94 189
= 190 430
imp 431 76
all 432
imp 433 76
= 7 430
imp 435 76
all 436
imp 437 76
* 430 1
+ 439 5
= 440 0
imp 441 76
all 442
imp 443 76
imp 444 76
imp 438 445
imp 446 76
imp 434 447
imp 448 76
imp 429 449
imp 450 76
imp 451 399
= 376 0
imp 453 76
all 454
imp 455 76
imp 456 76
imp 285 457
imp 458 76
imp 272 459
imp 460 76
imp 268 461
imp 462 76
imp 463 399
all 464
hyp
spec 394 0 466
spec 465 403 467
spec 452 1 468
mp 427 469 466
mp 399 402 470
intro 471
gen 472
gen 473
intro 474
imp 239 164
+ 130 1
= 477 109
imp 478 76
imp 249 479
imp 480 76
imp 481 76
all 482
imp 483 76
imp 245 484
imp 485 76
imp 476 486
imp 487 76
imp 488 76
all 489
= 225 291
imp 491 76
imp 224 492
imp 493 76
imp 494 76
all 495
imp 496 76
imp 272 497
imp 498 76
imp 268 499
imp 500 76
imp 501 76
all 502
imp 503 76
spec 280 17 466
spec 504 5 505
= 25 109
imp 507 76
all 508
imp 509 76
+ 5 63
= 511 94
spec 508 63 466
+ 17 130
= 514 1
= 5 94
imp 239 516
= 142 94
imp 518 76
all 519
imp 520 76
+ 348 17
= 522 109
imp 523 76
all 524
imp 525 76
imp 526 76
imp 521 527
imp 528 76
imp 245 529
imp 530 76
imp 517 531
imp 532 76
= 94 0
imp 534 240
= 190 109
imp 536 76
all 537
imp 538 76
= 129 291
imp 540 76
imp 326 541
imp 542 76
imp 543 76
all 544
imp 545 76
imp 539 546
imp 547 76
imp 535 548
imp 549 76
= 1 109
imp 534 551
* 109 1
+ 553 5
= 554 291
imp 555 76
all 556
imp 557 76
imp 558 76
imp 249 559
imp 560 76
imp 539 561
imp 562 76
imp 552 563
imp 564 76
imp 565 478
imp 550 566
= 109 0
imp 568 240
= 190 291
imp 570 76
all 571
imp 572 76
v n6
= 7 574
imp 575 76
all 576
imp 577 76
* 291 17
+ 579 1
= 580 574
imp 581 76
imp 578 582
imp 583 76
imp 584 76
all 585
imp 586 76
imp 573 587
imp 588 76
imp 569 589
imp 590 76
= 1 291
imp 568 592
* 291 1
+ 594 5
= 595 574
imp 596 76
all 597
imp 598 76
imp 599 76
imp 326 600
imp 601 76
imp 573 602
imp 603 76
imp 593 604
imp 605 76
imp 606 329
imp 591 607
all 608
v n7
= 251 610
imp 611 76
imp 249 612
imp 613 76
imp 614 76
all 615
imp 616 76
imp 245 617
imp 618 76
imp 241 619
imp 620 76
= 1 574
imp 239 622
= 349 610
imp 624 76
all 625
imp 626 76
imp 627 76
imp 224 628
imp 629 76
imp 245 630
imp 631 76
imp 623 632
imp 633 76
= 225 574
imp 634 635
imp 621 636
all 637
all 638
spec 372 94 466
spec 639 17 640
spec 609 1 641
spec 567 5 642
mp 488 643 466
mp 533 644 466
* 1 17
+ 646 5
+ 130 17
= 1 648
= 648 42
* 1 94
= 348 651
spec 59 17 466
spec 652 1 653
refl 376
law 655
subst 650 63 646 654 656
subst 649 376 647 657 656
+ 5 646
= 25 42
spec 15 5 466
spec 660 646 661
= 514 25
refl 511
law 664
subst 663 63 646 654 665
subst 515 659 647 662 666
subst 515 647 376 658 667
subst 515 376 94 645 668
mp 512 513 669
intro 670
mp 510 466 671
intro 672
gen 673
mp 490 506 674
intro 675
dne 676
intro 677
gen 678
gen 679
gen 680
mp 395 475 681
intro 682
imp 239 76
imp 534 239
+ 317 1
= 686 291
imp 687 76
imp 326 688
imp 689 76
imp 690 76
all 691
imp 692 76
imp 539 693
imp 694 76
imp 685 695
imp 696 76
imp 565 255
imp 697 698
imp 539 699
imp 606 332
imp 591 701
imp 573 702
all 703
imp 635 76
imp 224 705
imp 706 76
imp 634 707
imp 621 708
imp 245 709
all 710
all 711
spec 366 94 466
spec 712 17 713
spec 704 5 714
spec 700 1 715
= 0 17
imp 717 76
= 2 94
imp 719 76
all 720
imp 721 76
= 0 1
imp 723 76
imp 724 194
imp 84 725
spec 183 0 466
spec 726 17 727
spec 84 17 466
mp 722 728 729
refl 0
law 731
subst 164 0 17 466 732
mp 239 466 733
intro 734
mp 718 730 735
mp 245 716 736
mp 262 737 466
mp 360 738 466
mp 226 466 466
intro 740
intro 741
mp 228 739 742
intro 743
dne 744
mp 226 466 745
intro 746
+ 250 5
= 748 1
mp 347 466 466
intro 750
intro 751
mp 359 466 752
intro 753
dne 754
mp 239 755 466
spec 3 1 466
= 748 13
= 250 1
* 0 5
spec 49 5 466
= 250 646
refl 62
law 763
subst 762 17 0 466 764
subst 759 760 0 761 765
refl 225
law 767
subst 758 62 0 766 768
subst 749 2 1 757 769
subst 749 1 94 756 770
mp 226 466 771
intro 772
mp 684 747 773
intro 774
dne 775
intro 776
intro 777
gen 778
gen 779
gen 780
gen 781
mp 373 683 782
intro 783
mp 259 466 466
intro 785
intro 786
mp 261 466 787
intro 788
dne 789
mp 245 790 466
= 142 109
imp 792 76
all 793
imp 794 76
= 748 109
imp 796 76
imp 795 797
imp 798 76
+ 553 17
= 800 291
imp 801 76
all 802
imp 803 76
imp 804 76
imp 795 805
imp 806 76
imp 316 802
imp 808 76
* 291 109
+ 810 1
= 811 574
imp 812 76
imp 578 813
imp 814 76
= 94 1
= 5 17
imp 817 76
imp 816 818
= 142 291
imp 820 76
all 821
imp 822 76
+ 317 5
= 824 291
imp 825 76
imp 823 826
imp 827 76
= 312 574
imp 829 76
all 830
imp 831 76
+ 810 17
= 833 574
imp 834 76
imp 832 835
imp 836 76
* 291 5
+ 838 1
= 839 574
imp 840 76
imp 578 841
imp 842 76
= 109 5
imp 844 335
imp 845 76
imp 843 846
imp 837 847
= 290 610
imp 849 76
all 850
imp 851 76
* 574 291
+ 853 94
= 854 610
imp 855 76
imp 852 856
imp 857 76
= 7 610
imp 859 76
all 860
imp 861 76
* 574 5
+ 863 1
= 864 610
imp 865 76
imp 862 866
imp 867 76
= 291 5
imp 816 76
imp 869 870
imp 871 76
imp 868 872
imp 858 873
all 874
v n8
= 312 876
imp 877 76
all 878
imp 879 76
* 610 574
+ 881 17
= 882 876
imp 883 76
imp 880 884
imp 885 76
= 7 876
imp 887 76
all 888
imp 889 76
* 610 5
+ 891 1
= 892 876
imp 893 76
imp 890 894
imp 895 76
= 574 5
imp 897 335
imp 898 76
imp 896 899
imp 886 900
all 901
all 902
v n9
= 312 904
imp 905 76
all 906
imp 907 76
* 876 94
+ 909 17
= 910 904
imp 911 76
imp 908 912
imp 913 76
= 7 904
imp 915 76
all 916
imp 917 76
* 876 5
+ 919 1
= 920 904
imp 921 76
imp 918 922
imp 923 76
imp 924 337
imp 914 925
all 926
all 927
all 928
v n10
= 318 930
imp 931 76
imp 316 932
imp 933 76
= 328 930
imp 935 76
imp 326 936
imp 937 76
imp 938 337
imp 934 939
all 940
all 941
all 942
all 943
spec 344 291 466
spec 944 109 945
spec 929 94 946
spec 903 5 947
spec 875 1 948
spec 848 17 949
mp 828 950 466
mp 809 951 466
mp 817 466 466
intro 953
intro 954
mp 819 952 955
intro 956
dne 957
subst 815 5 17 958 466
intro 959
mp 316 466 466
mp 801 961 466
intro 962
mp 809 960 963
mp 322 466 964
intro 965
gen 966
mp 803 466 967
intro 968
dne 969
intro 970
mp 804 466 466
intro 972
intro 973
mp 806 466 974
intro 975
dne 976
mp 804 971 977
intro 978
mp 795 466 466
intro 980
intro 981
mp 806 466 982
intro 983
dne 984
mp 795 979 985
intro 986
= 5 109
imp 534 988
imp 539 807
imp 990 76
imp 989 991
mp 990 466 466
intro 993
intro 994
mp 992 466 995
intro 996
dne 997
mp 539 998 466
mp 807 987 999
intro 1000
mp 252 466 466
intro 1002
intro 1003
mp 254 466 1004
intro 1005
dne 1006
mp 252 1001 1007
intro 1008
mp 249 466 466
intro 1010
intro 1011
mp 254 466 1012
intro 1013
dne 1014
mp 249 1009 1015
intro 1016
mp 255 1017 466
mp 799 466 1018
intro 1019
gen 1020
mp 257 791 1021
intro 1022
dne 1023
intro 1024
intro 1025
intro 1026
gen 1027
gen 1028
gen 1029
gen 1030
mp 367 784 1031
intro 1032
= 291 166
imp 1034 76
all 1035
spec 195 109 466
= 190 202
imp 1038 76
all 1039
imp 1040 76
= 190 289
imp 1042 76
all 1043
imp 1044 76
= 290 5
imp 1046 76
all 1047
imp 1048 76
imp 1049 194
imp 1045 1050
imp 90 194
imp 272 1052
all 1053
spec 107 189 466
spec 1054 141 1055
spec 1051 109 1056
imp 84 200
spec 148 0 466
spec 1058 17 1059
mp 722 1060 729
mp 1041 1057 1061
intro 961
intro 1063
mp 321 466 1064
intro 1065
dne 1066
mp 316 1062 1067
mp 573 1037 1068
= 109 17
imp 333 76
imp 1070 1071
imp 1072 76
= 290 6
imp 1074 76
all 1075
imp 1076 76
* 166 109
+ 1078 94
= 1079 574
imp 1080 76
imp 1077 1081
imp 1082 76
* 166 17
+ 1084 5
= 1085 574
imp 1086 76
imp 146 1087
imp 1088 76
= 95 291
imp 1090 76
all 1091
imp 1092 76
+ 291 1
= 1094 94
imp 1095 76
all 1096
imp 1097 76
+ 574 1
= 1099 5
imp 1100 76
all 1101
imp 1102 76
= 8 574
imp 1104 76
all 1105
imp 1106 76
= 291 1
imp 1107 1108
imp 1103 1109
spec 187 109 466
spec 1110 17 1111
= 312 141
imp 1113 76
all 1114
imp 1115 76
* 6 94
+ 1117 17
= 1118 610
+ 51 109
= 1120 610
= 8 109
imp 1122 76
all 1123
imp 1124 76
imp 1121 1125
imp 1119 1126
imp 1116 1127
= 290 202
imp 1129 76
all 1130
imp 1131 76
* 141 5
+ 1133 94
= 1134 876
* 141 1
+ 1136 291
= 1137 876
imp 1138 177
imp 1135 1139
imp 1132 1140
all 1141
+ 292 1
= 1143 289
imp 1144 76
all 1145
imp 1146 76
* 202 5
+ 1148 109
= 1149 904
+ 207 17
= 1151 904
imp 1152 177
imp 1150 1153
imp 1147 1154
all 1155
all 1156
= 298 930
= 301 930
imp 1159 177
imp 1158 1160
imp 296 1161
all 1162
all 1163
all 1164
v n11
= 298 1166
= 301 1166
imp 1168 177
imp 1167 1169
imp 296 1170
all 1171
all 1172
all 1173
all 1174
spec 310 574 466
spec 1175 1 1176
spec 1165 5 1177
spec 1157 94 1178
spec 1142 17 1179
spec 1128 109 1180
mp 146 1181 466
mp 1086 1182 466
mp 1080 1183 466
mp 1098 1112 1184
= 1143 141
imp 1186 76
all 1187
imp 1188 76
* 6 291
+ 1190 109
= 1191 610
+ 51 17
= 1193 610
imp 1194 1107
imp 1192 1195
imp 1189 1196
s 574
+ 1198 1
= 1199 202
imp 1200 76
all 1201
imp 1202 76
+ 1133 291
= 1204 876
+ 1136 94
= 1206 876
imp 1207 177
imp 1205 1208
imp 1203 1209
all 1210
s 610
+ 1212 1
= 1213 289
imp 1214 76
all 1215
imp 1216 76
+ 1148 574
= 1218 904
imp 1219 1153
imp 1217 1220
all 1221
all 1222
spec 1165 94 1177
spec 1223 5 1224
spec 1211 109 1225
spec 1197 17 1226
mp 1077 1227 466
mp 1080 1228 466
mp 1086 1229 466
mp 1093 1185 1230
mp 1070 466 1231
+ 1078 5
= 1079 1233
+ 1 109
= 1235 42
imp 1236 1070
+ 1 291
= 1238 13
imp 1239 869
all 1240
spec 46 94 466
spec 1241 5 1242
spec 1237 1078 1243
= 1191 1
= 610 1
= 1118 1193
refl 109
law 1248
subst 592 109 17 1231 1249
refl 1085
law 1251
subst 1247 17 109 1250 1252
= 1 1118
subst 1254 1085 574 466 1252
subst 1246 1085 1233 1253 1255
subst 1245 574 1233 1256 466
mp 1234 1244 1257
mp 333 1232 1258
intro 1259
intro 1260
mp 1086 466 466
intro 1262
intro 1263
mp 1088 466 1264
intro 1265
dne 1266
mp 1086 1261 1267
intro 1268
mp 146 466 466
intro 1270
intro 1271
mp 1088 466 1272
intro 1273
dne 1274
mp 146 1269 1275
intro 1276
= 312 5
imp 1278 76
all 1279
imp 1280 76
+ 651 17
= 1282 610
imp 1283 76
imp 1281 1284
imp 1285 76
subst 1286 291 166 466 466
mp 1089 1277 1287
intro 1288
mp 1080 466 466
intro 1290
intro 1291
mp 1082 466 1292
intro 1293
dne 1294
mp 1080 1289 1295
intro 1296
mp 1077 466 466
intro 1298
intro 1299
mp 1082 466 1300
intro 1301
dne 1302
mp 1077 1297 1303
intro 1304
= 1143 5
imp 1306 76
all 1307
imp 1308 76
* 1 291
+ 1310 109
= 1311 610
imp 1312 76
imp 1309 1313
imp 1314 76
subst 1315 291 166 466 466
mp 1083 1305 1316
mp 1073 466 1317
intro 1318
gen 1319
mp 1036 1069 1320
intro 1321
dne 1322
intro 1323
intro 1324
gen 1325
gen 1326
gen 1327
gen 1328
gen 1329
gen 1330
mp 345 1033 1331
intro 1332
* 292 17
+ 1334 109
s 1335
+ 1336 1
= 1337 1335
imp 1338 76
all 1339
imp 1340 76
spec 154 298 466
* 292 5
+ 1343 94
+ 1344 1
= 1345 1335
imp 1346 76
all 1347
imp 1348 76
= 1337 1344
imp 1350 76
all 1351
imp 1352 76
* 1198 94
+ 1354 291
s 1355
+ 1356 1
* 1198 17
+ 1358 109
= 1357 1359
imp 1360 76
all 1361
imp 1362 76
+ 1359 1
= 1364 5
imp 1365 76
all 1366
imp 1367 76
= 1357 5
imp 1369 76
all 1370
imp 1371 76
imp 1368 1372
imp 1363 1373
* 1212 109
+ 1375 574
s 1376
+ 1377 1
= 1378 17
imp 1379 76
all 1380
imp 1381 76
= 1378 5
imp 1383 76
all 1384
imp 1385 76
imp 90 1386
imp 1382 1387
all 1388
s 298
spec 107 1390 466
spec 1389 301 1391
spec 1374 298 1392
+ 1334 292
+ 1394 1
= 1395 1344
imp 1396 76
all 1397
imp 1398 76
= 1337 1394
imp 1400 76
all 1401
imp 1402 76
+ 1354 1198
= 1357 1404
imp 1405 76
all 1406
imp 1407 76
+ 1404 1
= 1409 5
imp 1410 76
all 1411
imp 1412 76
imp 1413 1372
imp 1408 1414
+ 297 289
spec 1389 1416 1391
spec 1415 301 1417
+ 1334 289
+ 1419 1
= 1420 1394
imp 1421 76
all 1422
imp 1423 76
= 1337 1419
imp 1425 76
all 1426
imp 1427 76
+ 1354 292
= 1357 1429
imp 1430 76
all 1431
imp 1432 76
+ 1429 1
= 1434 5
imp 1435 76
all 1436
imp 1437 76
imp 1438 1372
imp 1433 1439
+ 297 202
spec 1389 1441 1391
spec 1440 1416 1442
= 1390 1441
= 1336 1
imp 1445 1372
spec 92 1390 466
spec 1446 1441 1447
= 1 1419
addS 297 94
law 1450
refl 1441
law 1452
subst 1449 1441 1390 1451 1453
mp 1444 1448 1454
mp 1428 1443 1455
+ 1334 1
= 1457 1334
imp 1458 76
all 1459
imp 1460 76
+ 1354 1
= 1462 1354
imp 1463 76
all 1464
imp 1465 76
+ 1354 5
= 1434 1467
imp 1468 76
all 1469
imp 1470 76
imp 1309 1471
imp 1466 1472
+ 1375 1
= 1474 1375
imp 1475 76
all 1476
imp 1477 76
+ 1375 17
+ 1479 1
+ 1375 5
= 1480 1481
imp 1482 76
all 1483
imp 1484 76
imp 90 1485
imp 1478 1486
all 1487
s 876
* 1489 291
+ 1490 1
= 1491 94
imp 1492 76
all 1493
imp 1494 76
+ 1490 17
+ 1496 1
= 1497 117
imp 1498 76
all 1499
imp 1500 76
imp 90 1501
imp 1495 1502
all 1503
all 1504
spec 126 297 466
spec 1505 297 1506
spec 1488 202 1507
spec 1473 289 1508
spec 79 297 466
mp 1461 1509 1510
mp 296 1511 466
mp 1424 1456 1512
mp 1403 1418 1513
+ 1343 1
= 1515 1344
imp 1516 76
all 1517
imp 1518 76
= 1395 1343
imp 1520 76
all 1521
imp 1522 76
= 1409 1358
imp 1524 76
all 1525
imp 1526 76
+ 1358 1
= 1528 5
imp 1529 76
all 1530
imp 1531 76
imp 1532 1413
imp 1527 1533
+ 1375 1212
+ 1535 1
= 1536 17
imp 1537 76
all 1538
imp 1539 76
= 1536 5
imp 1541 76
all 1542
imp 1543 76
imp 90 1544
imp 1540 1545
all 1546
spec 107 1416 466
spec 1547 300 1548
spec 1534 301 1549
* 292 141
+ 1551 1
= 1552 1343
imp 1553 76
all 1554
imp 1555 76
= 1395 1551
imp 1557 76
all 1558
imp 1559 76
* 1198 202
= 1409 1561
imp 1562 76
all 1563
imp 1564 76
+ 1561 1
= 1566 5
imp 1567 76
all 1568
imp 1569 76
imp 1570 1413
imp 1565 1571
* 289 6
spec 1547 1573 1548
spec 1572 300 1574
= 1416 1573
= 1394 1
imp 1577 1413
spec 92 1416 466
spec 1578 1573 1579
= 1 1551
mulS 289 5
law 1582
refl 1573
law 1584
subst 1581 1573 1416 1583 1585
mp 1576 1580 1586
mp 1560 1575 1587
= 1143 292
imp 1589 76
all 1590
imp 1591 76
= 1199 1198
imp 1593 76
all 1594
imp 1595 76
* 1198 5
= 1566 1597
imp 1598 76
all 1599
imp 1600 76
imp 1281 1601
imp 1596 1602
= 1213 1212
imp 1604 76
all 1605
imp 1606 76
* 1212 17
+ 1608 1
* 1212 5
= 1609 1610
imp 1611 76
all 1612
imp 1613 76
imp 90 1614
imp 1607 1615
all 1616
+ 1489 1
= 1618 94
imp 1619 76
all 1620
imp 1621 76
* 1489 17
+ 1623 1
= 1624 130
imp 1625 76
all 1626
imp 1627 76
imp 90 1628
imp 1622 1629
all 1630
all 1631
spec 139 289 466
spec 1632 289 1633
spec 1617 6 1634
spec 1603 1 1635
spec 79 289 466
mp 1592 1636 1637
mp 159 1638 466
mp 1556 1588 1639
mp 1523 1550 1640
= 301 301
spec 1517 17 466
refl 301
law 1644
mp 1642 1643 1645
intro 1646
mp 1519 1641 1647
mp 1399 1514 1648
mp 1353 1393 1649
= 301 298
= 1344 1
imp 1652 1368
spec 92 301 466
spec 1653 298 1654
= 1 1335
refl 298
law 1657
subst 1656 298 291 466 1658
subst 1652 291 298 1659 466
mp 1651 1655 1660
mp 1349 1650 1661
mp 1341 1342 1662
intro 1663
imp 177 76
spec 287 1 466
spec 286 5 1666
mp 1665 1667 466
mp 159 1664 1668
intro 1669
dne 1670
intro 1671
intro 1672
intro 1673
gen 1674
gen 1675
gen 1676
gen 1677
gen 1678
gen 1679
mp 311 1333 1680
intro 1681
= 1 5
imp 1683 76
spec 183 1 466
spec 182 5 1685
imp 103 76
imp 1687 391
spec 179 5 466
spec 1688 1 1689
mp 173 1690 466
mp 177 1686 1691
imp 334 103
spec 92 5 466
spec 1693 1 1694
subst 1683 1 5 466 401
mp 86 1695 1696
mp 90 466 1697
intro 1698
mp 1684 1692 1699
intro 1700
gen 1701
gen 1702
mp 288 1682 1703
intro 1704
= 225 109
imp 1706 76
imp 224 1707
imp 1708 76
imp 1709 76
all 1710
imp 1711 76
imp 1712 76
all 1713
imp 1714 76
imp 194 1715
spec 237 5 466
spec 1716 1 1717
spec 726 1 727
spec 84 1 466
mp 84 1719 1720
subst 164 0 1 466 732
mp 164 466 1722
intro 1723
mp 724 1721 1724
mp 194 1718 1725
imp 490 76
imp 534 164
imp 332 76
all 1729
imp 1730 76
imp 539 1731
imp 1732 76
imp 1728 1733
imp 1734 76
imp 1735 76
all 1736
imp 1737 76
spec 1736 5 466
imp 255 697
imp 332 591
all 1741
imp 707 621
all 1743
all 1744
spec 266 94 466
spec 1745 17 1746
spec 1742 5 1747
spec 1740 1 1748
mp 229 1749 466
mp 262 1739 1750
intro 1751
mp 1738 466 1752
intro 1753
gen 1754
mp 231 466 1755
intro 1756
dne 1757
mp 1727 466 1758
intro 1759
gen 1760
mp 234 1726 1761
intro 1762
dne 1763
mp 279 466 1764
intro 1765
= 0 0
imp 164 1767
* 5 0
+ 1769 1
= 1770 17
imp 1771 76
imp 285 1772
imp 1773 76
imp 1774 76
all 1775
imp 1776 76
imp 194 1777
imp 1778 76
imp 1768 1779
imp 1780 76
spec 277 0 466
intro 732
mp 1768 466 1783
imp 194 724
spec 162 0 466
spec 1785 1 1786
mp 194 1787 466
subst 1683 1 0 466 401
mp 723 1788 1789
intro 1790
dne 1791
intro 1792
mp 1778 1784 1793
intro 1794
mp 1781 1782 1795
intro 1796
mp 279 466 1797
intro 1798
mp 165 1766 1799
intro 1800
dne 1801
gen 1802
gen 1803
mp 281 1705 1804
intro 1805
spec 1785 17 1786
= 190 141
imp 1808 76
all 1809
imp 1810 76
imp 159 194
imp 1811 1812
spec 1054 166 1055
spec 1813 17 1814
spec 1058 1 1059
mp 84 1816 1720
mp 200 1815 1817
mp 224 466 466
intro 1819
intro 1820
mp 228 466 1821
intro 1822
dne 1823
mp 224 1818 1824
mp 245 1807 1825
refl 17
law 1827
subst 346 17 0 466 1828
mp 717 1826 1829
intro 1830
dne 1831
intro 1832
mp 241 466 1833
spec 256 1 466
mp 229 1835 466
intro 1836
intro 1837
mp 259 1834 1838
intro 1839
intro 1840
gen 1841
gen 1842
gen 1843
gen 1844
mp 267 1806 1845
intro 1846
spec 195 1 466
mp 194 1848 466
imp 484 76
all 1850
imp 1851 76
imp 497 76
all 1853
imp 1854 76
refl 5
law 1856
subst 374 5 166 466 1857
= 7 141
imp 1859 76
all 1860
imp 1861 76
+ 1136 5
= 1863 109
imp 1864 76
all 1865
imp 1866 76
imp 1867 76
imp 1862 1868
imp 1869 76
imp 1870 76
all 1871
spec 219 1 466
spec 218 17 1873
= 7 289
imp 1875 76
all 1876
imp 1877 76
+ 1148 1
= 1879 291
imp 1880 76
imp 1878 1881
imp 1882 76
imp 1883 76
all 1884
imp 1885 76
imp 1886 76
all 1887
imp 1888 76
= 7 292
imp 1890 76
all 1891
imp 1892 76
+ 297 1
= 1894 574
imp 1895 76
imp 1893 1896
imp 1897 76
imp 1898 76
all 1899
imp 1900 76
imp 1901 76
all 1902
imp 1903 76
spec 1902 1 466
= 142 202
imp 1906 76
all 1907
imp 1908 76
imp 1909 1865
imp 1910 76
spec 1884 5 466
mp 1909 466 466
mp 1864 1913 466
intro 1914
mp 1911 1912 1915
intro 1916
mp 1886 1905 1917
intro 1918
mp 1904 466 1919
intro 1920
gen 1921
mp 1866 466 1922
intro 1923
dne 1924
intro 1925
mp 1867 466 466
intro 1927
intro 1928
mp 1869 466 1929
intro 1930
dne 1931
mp 1867 1926 1932
intro 1933
mp 1862 466 466
intro 1935
intro 1936
mp 1869 466 1937
intro 1938
dne 1939
mp 1862 1934 1940
intro 1941
mp 1870 1942 466
mp 1889 466 1943
intro 1944
gen 1945
mp 1872 1874 1946
intro 1947
dne 1948
subst 1855 166 5 1858 1949
mp 1852 466 1950
intro 1951
gen 1952
mp 169 1849 1953
intro 1954
dne 1955
intro 1956
gen 1957
gen 1958
mp 238 1847 1959
intro 1960
= 208 141
imp 1962 76
all 1963
imp 1964 76
imp 1965 76
imp 206 1966
imp 1967 76
imp 1968 76
all 1969
imp 1970 76
imp 218 1971
all 1972
= 1863 0
imp 1974 76
all 1975
imp 1976 76
imp 1977 76
imp 1862 1978
imp 1979 76
imp 1980 76
all 1981
imp 1982 76
ind 218
+ 51 0
= 1985 0
imp 1986 76
all 1987
imp 1988 76
imp 1989 76
imp 200 1990
imp 1991 76
spec 1981 0 466
spec 200 1 466
mp 200 466 1994
* 166 0
+ 1996 0
= 1997 0
spec 1987 0 466
* 6 0
+ 2000 0
= 2001 1
mul0 166
law 2003
add0 1996
law 2005
subst 2002 1996 0 2004 2006
mp 1998 1999 2007
intro 2008
mp 1989 1995 2009
intro 2010
mp 1992 1993 2011
intro 2012
mp 1983 1984 2013
+ 300 5
= 2015 202
imp 2016 76
all 2017
imp 2018 76
imp 2019 76
imp 1878 2020
imp 2021 76
imp 2022 76
all 2023
imp 2024 76
mp 212 466 466
intro 2026
intro 2027
mp 214 466 2028
intro 2029
dne 2030
* 292 1
+ 2032 5
= 2033 289
imp 2034 76
all 2035
imp 2036 76
imp 2037 76
imp 1893 2038
imp 2039 76
imp 2040 76
all 2041
imp 2042 76
= 6 202
imp 2044 76
s 141
+ 2046 1
= 2047 289
imp 2048 76
all 2049
imp 2050 76
+ 300 141
= 2052 202
imp 2053 76
all 2054
imp 2055 76
imp 2056 76
imp 2051 2057
imp 2058 76
spec 2041 6 466
= 142 289
imp 2061 76
all 2062
imp 2063 76
= 141 1
imp 2065 76
s 202
+ 2067 1
= 2068 5
imp 2069 76
all 2070
imp 2071 76
imp 2066 2072
imp 1281 2073
spec 183 6 466
spec 2074 202 2075
mp 2064 2076 466
mp 2045 2077 466
mp 2051 466 2078
+ 207 6
= 2080 141
spec 2054 1 466
+ 297 141
= 2083 1
s 208
+ 297 17
s 2086
= 2087 166
refl 2085
law 2089
subst 2088 208 17 466 2090
addS 207 5
law 2092
subst 2084 2085 141 2091 2093
mp 2081 2082 2094
intro 2095
mp 2056 2079 2096
intro 2097
mp 2059 2060 2098
intro 2099
mp 2043 466 2100
intro 2101
+ 300 0
= 2103 202
imp 2104 76
all 2105
imp 2106 76
imp 2107 76
imp 1045 2108
imp 2109 76
spec 2041 0 466
spec 200 94 466
mp 1045 466 2112
* 202 166
+ 2114 0
= 2115 141
spec 2105 166 466
+ 1573 0
= 2118 1
+ 207 202
= 1416 1
+ 57 1
+ 57 141
= 2122 2123
= 1 289
= 1 141
refl 6
law 2127
subst 2126 6 202 466 2128
refl 202
law 2130
subst 2125 202 6 2129 2131
+ 51 6
refl 2133
law 2134
subst 2124 6 202 2132 2135
subst 2121 2080 141 2094 2136
mulS 202 1
law 2138
add0 2114
law 2140
subst 2119 2114 2120 2139 2141
subst 2119 2120 141 2137 2142
mp 2116 2117 2143
intro 2144
mp 2107 2113 2145
intro 2146
mp 2110 2111 2147
intro 2148
mp 2043 466 2149
intro 2150
mp 2045 2102 2151
intro 2152
dne 2153
mp 2043 466 2154
intro 2155
gen 2156
mp 211 2031 2157
intro 2158
dne 2159
intro 2160
mp 206 466 466
intro 2162
intro 2163
mp 214 466 2164
intro 2165
dne 2166
mp 206 2161 2167
mp 2025 466 2168
intro 2169
gen 2170
mp 217 466 2171
intro 2172
dne 2173
intro 2174
gen 2175
mp 1973 2014 2176
gen 2177
mp 220 1961 2178
intro 2179
gen 1817
mp 201 2180 2181
intro 2182
spec 171 1 466
mp 165 2184 1791
intro 2185
gen 2186
mp 196 2183 2187
intro 2188
= 142 17
imp 2190 76
all 2191
imp 2192 76
spec 154 5 466
= 312 17
imp 2195 76
all 2196
imp 2197 76
imp 90 1281
imp 2198 2199
= 290 17
imp 2201 76
all 2202
imp 2203 76
imp 90 1049
imp 2204 2205
all 2206
spec 107 6 466
spec 2207 1 2208
spec 2200 5 2209
imp 335 1281
imp 103 2211
spec 183 5 466
spec 2212 1 2213
mp 90 2214 466
mp 160 2215 466
mp 159 2210 2216
mp 177 2217 466
mp 2193 2194 2218
intro 2219
dne 2220
intro 2221
intro 2222
gen 2223
gen 2224
mp 188 2189 2225
intro 2226
mp 165 2184 466
= 290 94
imp 2229 76
all 2230
imp 2231 76
spec 2230 1 466
+ 289 5
= 2234 1
= 1 115
refl 117
law 2237
subst 2236 117 17 466 2238
subst 346 17 117 2239 1828
= 2234 110
+ 1 94
+ 189 2242
+ 94 166
+ 109 6
= 1 2245
= 2245 1
+ 94 190
+ 189 5
+ 109 2249
= 2250 1
+ 189 95
+ 109 5
+ 189 2253
= 2254 190
= 110 1235
spec 15 94 466
spec 2256 1 2257
refl 2252
law 2259
subst 2255 95 2242 2258 2260
+ 109 190
+ 189 110
= 2262 2263
+ 291 8
+ 5 1094
= 2265 2266
all 2267
spec 34 94 466
spec 2268 189 2269
spec 2264 1 2270
subst 2251 2252 2243 2261 2271
= 2245 110
= 6 1
+ 1 189
spec 15 1 466
spec 14 189 2276
= 1 403
= 403 1
+ 1 0
s 2280
+ 5 0
s 2282
= 2283 166
add0 1
law 2285
refl 2281
law 2287
subst 2284 2280 1 2286 2288
addS 1 0
law 2290
subst 2279 2281 166 2289 2291
refl 2275
law 2293
subst 2278 2275 166 2292 2294
subst 2274 2275 190 2277 2295
refl 2244
law 2297
subst 2273 166 190 2296 2298
subst 2247 2248 2243 2272 2299
subst 2246 2244 2243 2300 2298
+ 189 94
+ 2302 1
+ 189 109
+ 2304 5
= 2305 1
+ 2304 1
= 2307 2263
+ 2249 1
+ 189 8
= 2309 2310
all 2311
spec 23 189 466
spec 2312 94 2313
spec 2308 1 2314
subst 2306 2252 2243 2261 2315
= 2234 13
= 289 1
spec 2256 189 2257
+ 109 189
= 1 2320
= 2320 1
+ 94 0
s 2323
+ 109 0
s 2325
= 2326 166
add0 94
law 2328
refl 2324
law 2330
subst 2327 2323 94 2329 2331
addS 94 0
law 2333
subst 2322 2324 202 2332 2334
refl 430
law 2336
subst 2321 430 202 2335 2337
subst 2318 430 2302 2319 2338
refl 312
law 2340
subst 2317 202 2302 2339 2341
subst 2235 2303 2243 2316 2342
subst 2235 2243 2244 2301 2343
subst 2241 166 5 1858 2344
subst 2235 117 17 2240 2345
mp 2195 2233 2346
intro 2347
mp 2232 466 2348
intro 2349
gen 2350
mp 169 2228 2351
intro 2352
dne 2353
mp 2198 466 2354
intro 2355
= 94 95
= 1 2323
+ 17 0
add0 17
law 2360
refl 2359
law 2362
subst 2358 2359 17 2361 2363
subst 2357 0 1 1789 2364
subst 816 25 5 466 2365
mp 37 466 2366
intro 2367
dne 2368
mp 2198 466 2369
intro 2370
mp 165 2356 2371
intro 2372
dne 2373
mp 2198 466 2374
intro 2375
gen 2376
mp 89 466 2377
intro 2378
dne 2379
intro 2380
intro 2381
gen 2382
gen 2383
mp 184 2227 2384
intro 2385
imp 159 76
= 8 141
imp 2388 76
all 2389
imp 2390 76
imp 2387 2391
all 2392
imp 179 2393
all 2394
imp 84 76
imp 2396 399
all 2397
ind 179
mp 84 466 1720
intro 2400
dne 2401
intro 2402
gen 2403
mp 2398 2399 2404
= 25 202
imp 2406 76
all 2407
imp 2408 76
= 8 289
imp 2410 76
all 2411
imp 2412 76
spec 148 1 466
spec 147 17 2414
= 110 5
imp 2416 76
all 2417
imp 2418 76
imp 2419 76
imp 2420 1125
spec 2421 1 466
imp 2419 1077
spec 148 17 466
spec 2423 1 2424
mp 103 2425 466
subst 1049 166 5 1858 2426
mp 2198 466 2427
intro 2428
mp 1687 2422 2429
mp 391 2415 2430
subst 2413 166 5 1858 2431
mp 2409 466 2432
intro 2433
gen 2434
mp 169 2228 2435
intro 2436
dne 2437
mp 2391 466 2438
intro 2439
= 8 202
imp 2441 76
all 2442
imp 2443 76
spec 84 6 466
subst 2444 0 1 1789 2445
mp 2391 466 2446
intro 2447
mp 165 2440 2448
intro 2449
dne 2450
intro 2451
gen 2452
intro 2453
gen 2454
mp 2395 2405 2455
mp 180 2386 2456
intro 2457
= 166 0
imp 2459 76
= 6 166
imp 2461 76
all 2462
imp 2463 76
imp 2460 2464
imp 171 2465
all 2466
imp 1767 76
= 0 166
imp 2469 76
all 2470
imp 2471 76
imp 2468 2472
ind 171
mp 1767 466 732
intro 2475
dne 2476
intro 2477
mp 2473 2474 2478
= 166 166
spec 2462 1 466
refl 166
law 2482
mp 2480 2481 2483
intro 2484
intro 2485
intro 2486
gen 2487
mp 2467 2479 2488
mp 172 2458 2489
intro 2490
mp 159 2210 466
spec 92 1 466
spec 91 5 2493
subst 374 5 1 466 1857
mp 1683 2494 2495
mp 177 2492 2496
mp 2193 2194 2497
intro 2498
intro 2499
gen 2500
gen 2501
mp 163 2491 2502
intro 2503
nz 1
law 2505
+ 5 166
= 2507 2282
+ 1 6
= 2509 2280
= 6 0
imp 2510 2511
+ 1 141
= 2513 13
= 141 5
imp 2514 2515
all 2516
spec 46 166 466
spec 2517 0 2518
spec 2512 5 2519
+ 17 6
= 2521 1
+ 141 5
= 2523 1
= 1 2359
add0 5
law 2526
refl 2282
law 2528
subst 2525 2282 5 2527 2529
subst 2524 5 2282 2530 466
+ 189 13
= 1 2523
+ 189 17
+ 2534 5
= 2535 1
+ 189 18
= 2537 190
spec 660 1 661
refl 2310
law 2540
subst 2538 8 13 2539 2541
+ 2534 1
+ 189 25
= 2543 2544
spec 2312 5 2313
spec 2545 1 2546
subst 2536 2310 2532 2542 2547
= 2523 13
spec 660 189 661
= 1 406
= 406 1
s 2359
= 2553 166
refl 2283
law 2555
subst 2554 2282 5 2527 2556
addS 5 0
law 2558
subst 2552 2283 6 2557 2559
refl 403
law 2561
subst 2551 403 6 2560 2562
subst 2065 403 2249 2550 2563
refl 7
law 2565
subst 2549 6 2249 2564 2566
subst 2524 2309 2532 2548 2567
subst 2533 7 2532 2568 2566
+ 5 190
+ 17 2249
= 2571 1
+ 17 190
= 2573 2544
+ 94 8
+ 5 95
= 2575 2576
all 2577
spec 34 5 466
spec 2578 189 2579
spec 2574 1 2580
subst 2572 2310 2532 2542 2581
= 2521 25
refl 2507
law 2584
subst 2583 166 190 2296 2585
subst 2522 2570 2532 2582 2586
subst 2522 2532 7 2569 2587
subst 2522 7 2282 2531 2588
mp 2508 2520 2589
mp 2459 2506 2590
mp 76 466 2591
intro 2592
gen 2593
mp 152 466 2594
intro 2595
dne 2596
intro 2597
gen 2598
mp 155 2504 2599
intro 2600
spec 1114 1 466
+ 202 5
= 2603 166
= 1 117
refl 25
law 2606
subst 2605 25 5 466 2607
subst 374 5 25 2608 1857
= 2603 1
+ 189 42
s 25
s 117
= 1 2613
= 2613 1
+ 42 189
+ 5 94
+ 2617 189
= 2618 1
+ 1 2534
= 2570 2310
spec 34 1 466
spec 33 189 2622
spec 2621 17 2623
+ 1 406
+ 5 430
= 2626 8
= 95 2242
spec 15 17 466
spec 2628 189 2629
refl 2625
law 2631
subst 2627 406 2534 2630 2632
+ 2617 1
= 2634 2576
spec 23 1 466
spec 22 17 2636
spec 2635 189 2637
subst 2619 2625 2620 2633 2638
subst 2619 2620 2611 2624 2639
s 42
= 1 2618
+ 42 0
s 2643
+ 2617 0
s 2645
= 2646 166
add0 42
law 2648
refl 2644
law 2650
subst 2647 2643 42 2649 2651
addS 42 0
law 2653
subst 2619 2644 2641 2652 2654
refl 2616
law 2656
subst 2642 2616 2641 2655 2657
= 2613 166
spec 2628 1 2629
refl 2612
law 2661
subst 2659 25 42 2660 2662
subst 2615 2641 2616 2658 2663
subst 2615 2616 2611 2640 2664
subst 2614 2612 2611 2665 2662
+ 2302 5
= 2667 1
+ 189 117
= 2669 190
refl 2544
law 2671
subst 2670 25 42 2660 2672
= 2303 2252
spec 2312 17 2313
spec 2674 1 2675
subst 2668 2544 2611 2673 2676
= 2603 13
= 202 1
= 1 430
= 430 1
= 2324 166
refl 2553
law 2683
subst 2682 2359 17 2361 2684
addS 17 0
law 2686
subst 2681 2553 141 2685 2687
refl 406
law 2689
subst 2680 406 141 2688 2690
subst 2679 406 2534 2630 2691
refl 142
law 2693
subst 2678 141 2534 2692 2694
subst 2610 2543 2611 2677 2695
subst 2610 2611 2612 2666 2696
subst 2604 25 5 2609 2697
mp 143 2602 2698
intro 2699
mp 1116 466 2700
intro 2701
gen 2702
mp 89 466 2703
intro 2704
dne 2705
intro 2706
gen 2707
gen 2708
mp 149 2601 2709
intro 2710
* 291 94
+ 2712 1
= 2713 128
imp 2714 76
all 2715
imp 2716 76
* 574 109
+ 2718 1
= 2719 2712
imp 2720 76
all 2721
imp 2722 76
* 5 94
+ 2724 553
+ 2712 2725
= 2726 128
spec 2721 2725 466
* 17 109
+ 2729 57
+ 2718 2730
= 2731 651
+ 291 5
+ 574 17
= 1 2734
refl 2733
law 2736
subst 2735 2733 109 466 2737
subst 592 109 2733 2738 1249
* 2734 5
+ 2729 2740
+ 2718 2741
* 2734 1
= 2742 2743
= 1 2253
refl 95
law 2746
subst 2745 95 17 466 2747
subst 346 17 95 2748 1828
= 2742 1
* 94 291
+ 2724 2751
+ 1310 2752
+ 57 2753
* 2733 95
* 2734 2253
= 1 2756
= 2756 1
+ 5 291
* 2759 2242
+ 17 574
+ 5 109
* 2761 2762
= 2763 1
+ 57 2724
+ 1310 2751
+ 2765 2766
* 5 17
+ 2768 2729
* 5 574
* 109 574
+ 2770 2771
+ 2769 2772
= 2773 1
+ 2724 2766
+ 57 2775
+ 2729 2772
+ 2768 2777
+ 2768 1
= 2778 2779
+ 2770 1
+ 2729 2781
+ 2729 1
+ 2770 2783
= 2782 2784
+ 2751 8
+ 2751 1
+ 5 2787
= 2786 2788
all 2789
spec 34 2724 466
spec 2790 1310 2791
spec 2785 2751 2792
refl 2776
law 2794
subst 2780 2775 2753 2793 2795
+ 2769 1
+ 2768 2783
= 2797 2798
* 17 94
+ 2800 5
+ 2801 1
+ 2800 8
= 2802 2803
all 2804
spec 23 57 466
spec 2805 2724 2806
spec 2799 2766 2807
subst 2774 2776 2754 2796 2808
* 5 2242
* 291 2242
+ 2810 2811
* 17 2762
* 574 2762
+ 2813 2814
= 2815 1
+ 2765 2811
+ 2769 2814
= 2818 2797
= 2814 1
+ 594 2712
+ 863 2718
= 2822 1
+ 1310 2712
+ 2770 2718
= 2825 2781
* 574 1
* 1 574
= 2827 2828
spec 59 291 466
spec 2829 94 2830
refl 2824
law 2832
subst 2826 2712 2751 2831 2833
+ 1 2718
= 2822 2835
spec 2829 1 2830
refl 2821
law 2838
subst 2836 594 1310 2837 2839
subst 2823 2824 2766 2834 2840
* 574 8
+ 863 2827
= 2842 2843
* 610 8
* 610 1
+ 891 2846
= 2845 2847
all 2848
spec 67 291 466
spec 2849 1 2850
spec 2844 94 2851
subst 2820 2821 2766 2841 2852
refl 2817
law 2854
subst 2819 2811 2766 2853 2855
+ 1 2814
= 2815 2857
= 2813 1
+ 52 2724
+ 62 2729
+ 1 2729
= 2861 2862
= 63 646
spec 59 5 466
spec 2864 1 2865
refl 2860
law 2867
subst 2863 52 57 2866 2868
* 94 8
+ 130 348
= 2870 2871
all 2872
spec 67 5 466
spec 2873 1 2874
spec 65 94 2875
subst 2859 2860 2765 2869 2876
refl 2812
law 2878
subst 2858 2810 2765 2877 2879
subst 2816 2817 2767 2856 2880
* 2761 1
+ 63 2827
= 2882 2883
* 117 1
+ 348 52
= 2885 2886
all 2887
spec 73 5 466
spec 2888 291 2889
spec 2884 2242 2890
subst 2764 2812 2767 2881 2891
subst 2764 2767 2754 2809 2892
* 2759 95
* 2761 2253
= 2895 2882
refl 2894
law 2897
subst 2896 95 2242 2258 2898
* 1 2253
= 2756 2900
+ 1 574
= 1099 2902
spec 15 291 466
spec 2903 5 2904
refl 2755
law 2906
subst 2901 2733 2759 2905 2907
subst 2758 2894 2760 2899 2908
subst 2758 2760 2754 2893 2909
subst 2757 2755 2754 2910 2907
+ 1310 2724
+ 57 2912
+ 2751 2913
+ 2770 2729
+ 2768 2915
+ 2771 2916
= 2917 1
+ 2751 2912
+ 57 2919
+ 2771 2915
+ 2768 2921
= 2922 2779
= 2921 1
+ 2751 2724
+ 1310 2925
+ 2771 2729
+ 2770 2927
= 2928 2781
+ 2771 1
+ 1 2771
= 2930 2931
spec 15 2751 466
spec 2932 2724 2933
refl 2926
law 2935
subst 2929 2925 2752 2934 2936
+ 2771 2781
+ 2770 2930
= 2938 2939
* 291 610
+ 2941 8
+ 2941 1
+ 5 2943
= 2942 2944
all 2945
spec 34 2751 466
spec 2946 1310 2947
spec 2940 2724 2948
subst 2924 2926 2753 2937 2949
refl 2920
law 2951
subst 2923 2919 2753 2950 2952
+ 2771 2779
+ 2768 2930
= 2954 2955
spec 2946 57 2947
spec 2956 2912 2957
subst 2918 2920 2754 2953 2958
* 2733 1
+ 2724 2960
+ 2751 2961
+ 2771 2741
= 2963 2930
= 2741 1
+ 57 1310
+ 2724 2966
+ 2768 2770
+ 2729 2968
= 2969 1
+ 2724 1310
+ 57 2971
+ 2729 2770
+ 2768 2973
= 2974 2779
= 2783 2862
spec 15 2724 466
spec 2976 1310 2977
refl 2972
law 2979
subst 2975 2971 2912 2978 2980
+ 2729 2779
= 2982 2798
spec 2790 57 2791
spec 2983 1310 2984
subst 2970 2972 2913 2981 2985
= 2741 2783
= 2740 1
* 2759 1
* 2761 5
= 2990 1
+ 52 594
+ 62 863
= 2993 1
+ 57 594
+ 2768 863
= 2996 2779
refl 2995
law 2998
subst 2997 594 1310 2837 2999
+ 1 863
= 2993 3001
refl 2992
law 3003
subst 3002 52 57 2866 3004
subst 2994 2995 2966 3000 3005
spec 2884 1 2890
subst 2991 2992 2966 3006 3007
= 2740 57
refl 2960
law 3010
subst 3009 2733 2759 2905 3011
subst 2988 2989 2966 3008 3012
refl 2961
law 3014
subst 2987 2960 2966 3013 3015
subst 2965 2967 2913 2986 3016
refl 2962
law 3018
subst 2964 2961 2913 3017 3019
+ 1 2741
= 2742 3021
+ 2712 2961
refl 3023
law 3024
subst 3022 2712 2751 2831 3025
subst 2750 2962 2914 3020 3026
subst 2750 2914 2754 2959 3027
subst 2750 2754 2755 2911 3028
subst 2744 95 17 2749 3029
subst 2732 2733 109 2739 3030
mp 2727 2728 3031
intro 3032
mp 2723 466 3033
intro 3034
gen 3035
mp 98 466 3036
intro 3037
dne 3038
mp 2717 466 3039
intro 3040
gen 3041
mp 113 466 3042
intro 3043
dne 3044
intro 3045
intro 3046
gen 3047
gen 3048
gen 3049
gen 3050
mp 140 2711 3051
intro 3052
+ 291 94
+ 3054 1
= 3055 115
imp 3056 76
all 3057
imp 3058 76
+ 574 109
+ 3060 1
= 3061 3054
imp 3062 76
all 3063
imp 3064 76
+ 3054 8
= 3066 115
spec 3063 8 466
+ 3060 18
= 3069 2242
+ 2734 1
= 3069 3071
= 3069 1
+ 94 291
+ 5 3074
+ 1 3075
+ 2733 95
+ 2734 2253
= 1 3078
= 3078 1
+ 2759 2242
+ 2761 2762
= 3082 1
+ 1 3074
+ 5 3084
spec 2578 1 2579
spec 32 3074 3086
+ 291 2242
+ 5 3088
+ 574 2762
+ 17 3090
= 3091 25
= 3090 1
+ 1 3054
+ 5 3060
= 3095 8
spec 2903 94 2904
refl 3094
law 3098
subst 3096 3054 3074 3097 3099
+ 574 8
+ 5 1099
= 3101 3102
+ 610 8
+ 610 1
+ 5 3105
= 3104 3106
all 3107
spec 34 291 466
spec 3108 1 3109
spec 3103 94 3110
subst 3093 3094 3084 3100 3111
refl 3089
law 3113
subst 3092 3088 3084 3112 3114
+ 2761 1
+ 17 1099
= 3116 3117
+ 117 1
= 3119 2575
all 3120
spec 23 5 466
spec 3121 291 3122
spec 3118 2242 3123
subst 3083 3089 3085 3115 3124
subst 3083 3085 3076 3087 3125
+ 2759 95
+ 2761 2253
= 3128 3116
refl 3127
law 3130
subst 3129 95 2242 2258 3131
+ 1 2253
= 3078 3133
refl 3077
law 3135
subst 3134 2733 2759 2905 3136
subst 3080 3127 3081 3132 3137
subst 3080 3081 3076 3126 3138
subst 3079 3077 3076 3139 3136
+ 3074 13
+ 109 574
+ 5 17
+ 3142 3143
= 3144 1
+ 1 2759
+ 94 3146
+ 5 2761
+ 109 3148
= 3149 1
+ 94 2759
+ 1 3151
+ 109 2761
+ 5 3153
= 3154 8
+ 109 25
+ 17 110
= 3156 3157
spec 2268 5 2269
spec 3158 291 3159
refl 3152
law 3161
subst 3155 3151 3075 3160 3162
+ 109 8
+ 5 110
= 3164 3165
spec 2268 1 2269
spec 3166 2759 3167
subst 3150 3152 3076 3163 3168
+ 291 13
+ 94 3170
+ 574 3143
+ 109 3172
= 3173 110
= 3172 1
+ 1 2733
+ 5 2734
= 3177 8
refl 3176
law 3179
subst 3178 2733 2759 2905 3180
spec 3103 5 3110
subst 3175 3176 3146 3181 3182
refl 3171
law 3184
subst 3174 3170 3146 3183 3185
+ 3142 1
+ 109 1099
= 3187 3188
+ 2733 1
= 3190 2265
all 3191
spec 23 94 466
spec 3192 291 3193
spec 3189 13 3194
subst 3145 3171 3147 3186 3195
subst 3145 3147 3076 3169 3196
+ 3074 8
+ 3142 18
= 3199 3187
refl 3198
law 3201
subst 3200 8 13 2539 3202
+ 1 18
= 3069 3204
refl 3066
law 3206
subst 3205 3054 3074 3097 3207
subst 3073 3198 3141 3203 3208
subst 3073 3141 3076 3197 3209
subst 3073 3076 3077 3140 3210
subst 3072 95 17 2749 3211
subst 3070 2733 109 2739 3212
mp 3067 3068 3213
intro 3214
mp 3065 466 3215
intro 3216
gen 3217
mp 98 466 3218
intro 3219
dne 3220
mp 3059 466 3221
intro 3222
gen 3223
mp 113 466 3224
intro 3225
dne 3226
intro 3227
intro 3228
gen 3229
gen 3230
gen 3231
gen 3232
mp 127 3053 3233
intro 3234
= 110 17
imp 3236 76
all 3237
imp 3238 76
= 3164 17
spec 1096 8 466
+ 291 18
= 3242 1
= 3242 13
+ 291 17
= 1 3245
refl 2253
law 3247
subst 3246 2253 94 466 3248
refl 94
law 3250
subst 551 94 2253 3249 3251
+ 1 2762
+ 2253 1
+ 3245 5
= 1 3255
= 3255 1
+ 2762 1
+ 17 291
+ 3259 5
= 3260 1
+ 5 1235
spec 32 109 3086
+ 17 2733
= 3264 25
= 1094 1238
spec 15 109 466
spec 3266 1 3267
refl 3165
law 3269
subst 3265 110 1235 3268 3270
+ 3259 1
+ 17 1094
= 3272 3273
spec 3121 109 3122
spec 3274 1 3275
subst 3261 3165 3262 3271 3276
subst 3261 3262 3253 3263 3277
= 3255 13
spec 3266 5 3267
refl 3254
law 3281
subst 3279 2253 2762 3280 3282
subst 3257 3258 3253 3278 3283
subst 3256 3254 3253 3284 3282
+ 109 13
+ 291 3143
= 3287 1
+ 5 3245
= 3289 8
refl 3133
law 3291
subst 3290 2253 2762 3280 3292
all 3103
spec 34 109 466
spec 3294 1 3295
spec 2267 5 3296
subst 3288 3133 3253 3293 3297
= 3242 1094
refl 3164
law 3300
subst 3299 8 13 2539 3301
subst 3243 3286 3253 3298 3302
subst 3243 3253 3254 3285 3303
subst 3244 2253 94 3252 3304
subst 3243 95 17 2749 3305
mp 3240 3241 3306
intro 3307
mp 1098 466 3308
intro 3309
gen 3310
mp 98 466 3311
intro 3312
dne 3313
mp 3239 466 3314
intro 3315
gen 3316
mp 98 466 3317
intro 3318
dne 3319
intro 3320
intro 3321
gen 3322
gen 3323
gen 3324
mp 108 3235 3325
intro 3326
= 2282 1
spec 88 0 466
= 2359 1
subst 3330 5 1 466 2527
mp 3328 3329 3331
intro 3332
intro 3333
gen 3334
gen 3335
mp 93 3327 3336
intro 3337
spec 82 1 466
mp 3 3339 757
intro 3340
gen 3341
mp 85 3338 3342
intro 3343
= 2280 1
spec 77 0 466
mp 3345 3346 2286
intro 3347
gen 3348
mp 80 3344 3349
intro 3350
+ 94 17
* 3352 5
= 3353 1
* 1 18
* 5 3352
= 3356 1
+ 646 57
+ 2724 2768
= 3359 1
+ 63 57
+ 130 2768
= 3362 477
spec 59 1 466
spec 58 5 3364
refl 3361
law 3366
subst 3363 57 52 3365 3367
+ 1 2768
= 3359 3369
spec 58 17 3364
refl 3358
law 3372
subst 3370 646 63 3371 3373
subst 3360 3361 70 3368 3374
* 5 95
+ 2724 52
= 3376 3377
spec 67 1 466
spec 66 17 3379
spec 3378 5 3380
subst 3357 3358 70 3375 3381
* 3352 1
* 1 3352
= 3383 3384
spec 59 18 466
spec 3385 1 3386
subst 3354 3355 70 3382 3387
gen 3388
gen 3389
gen 3390
mp 74 3351 3391
intro 3392
* 17 2507
* 17 166
+ 62 3395
= 3394 3396
imp 65 3397
all 3398
* 5 2280
+ 52 1769
= 3400 3401
ind 65
* 17 2282
= 3404 1
= 62 1
+ 52 0
+ 62 0
= 3408 225
* 17 0
= 1 3410
mul0 5
law 3412
refl 1769
law 3414
subst 3411 1769 0 3413 3415
refl 3407
law 3417
subst 3409 0 1769 3416 3418
= 1 3408
add0 52
law 3421
subst 3420 3407 52 3422 3418
subst 3406 3407 3401 3419 3423
= 3404 63
refl 3400
law 3426
subst 3425 2280 1 2286 3427
subst 3405 52 3401 3424 3428
mp 3402 3403 3429
* 94 2521
= 3431 1
* 17 9
s 18
* 94 3434
= 3435 1
+ 61 17
* 94 18
+ 3438 94
= 3439 1
+ 64 17
+ 250 130
+ 3442 94
= 3443 1
+ 63 17
+ 62 3445
+ 130 94
+ 250 3447
= 3448 251
* 94 6
= 1 3450
mulS 17 1
law 3452
refl 3395
law 3454
subst 3451 3395 3445 3453 3455
refl 3446
law 3457
subst 3449 3445 3395 3456 3458
+ 3442 1
+ 250 477
= 3460 3461
+ 824 1
+ 317 8
= 3463 3464
all 3465
spec 23 62 466
spec 3466 63 3467
spec 3462 17 3468
subst 3444 3446 3396 3459 3469
= 3439 2242
refl 3437
law 3472
subst 3471 61 64 466 3473
subst 3440 3441 3396 3470 3474
mulS 17 8
law 3476
subst 3436 3437 3396 3475 3477
= 3431 348
addS 5 1
law 3480
refl 3394
law 3482
subst 3479 2507 9 3481 3483
subst 3432 3433 3396 3478 3484
intro 3485
gen 3486
mp 3399 3430 3487
gen 3488
gen 3489
mp 68 3393 3490
intro 3491
* 5 166
* 166 5
= 3493 3494
imp 58 3495
all 3496
* 1 0
= 3498 48
ind 58
= 1769 1
= 1 760
spec 49 1 466
refl 48
law 3504
subst 3502 48 0 3503 3505
mul0 1
law 3507
subst 3501 0 48 3506 3508
mp 3499 3500 3509
* 17 6
= 3511 1
+ 52 5
+ 62 17
= 3514 1
+ 57 5
* 6 17
= 1 3517
spec 55 1 466
spec 54 5 3519
refl 3494
law 3521
subst 3518 3494 3516 3520 3522
= 3514 42
refl 3513
law 3525
subst 3524 52 57 466 3526
subst 3515 3516 3494 3523 3527
mulS 5 1
law 3529
subst 3512 3513 3494 3528 3530
intro 3531
gen 3532
mp 3497 3510 3533
gen 3534
mp 60 3492 3535
intro 3536
* 6 166
+ 3493 166
= 3538 3539
imp 54 3540
all 3541
+ 3498 0
= 1996 3543
ind 54
= 2000 1
+ 1769 0
= 1 3547
add0 3498
law 3549
refl 3543
law 3551
subst 3548 3543 3498 3550 3552
= 1 1769
refl 3498
law 3555
subst 3554 3498 0 3508 3556
subst 723 3498 3543 3553 3557
subst 3546 0 3543 3558 2004
mp 3544 3545 3559
* 141 6
= 3561 1
+ 1133 141
= 3563 1
+ 53 6
+ 62 5
+ 3566 141
= 3567 1
+ 53 5
s 3569
+ 3566 17
s 3571
= 3572 1
+ 3513 1
s 3574
+ 3514 5
s 3576
= 3577 1
+ 3513 166
+ 3514 6
= 3580 2509
= 1 3511
refl 3493
law 3583
subst 3582 3493 3513 3530 3584
refl 3579
law 3586
subst 3581 3513 3493 3585 3587
= 1 3580
addS 3513 1
law 3590
subst 3589 3579 3575 3591 3587
subst 3578 3579 3539 3588 3592
= 3572 166
+ 3566 1
+ 225 5
= 3595 3596
+ 748 1
+ 251 5
= 3598 3599
all 3600
spec 29 52 466
spec 3601 1 3602
spec 3597 5 3603
refl 3570
law 3605
subst 3594 3569 3574 3604 3606
subst 3573 3575 3539 3593 3607
addS 53 5
law 3609
subst 3568 3570 3539 3608 3610
= 3563 2513
subst 3612 51 53 466 2135
subst 3564 3565 3539 3611 3613
mulS 6 1
law 3615
subst 3562 2133 3539 3614 3616
intro 3617
gen 3618
mp 3542 3560 3619
gen 3620
mp 56 3537 3621
intro 3622
* 0 166
= 3624 0
imp 49 3625
all 3626
* 0 0
= 3628 0
ind 49
mul0 0
law 3631
mp 3629 3630 3632
* 0 6
= 3634 1
+ 48 0
+ 760 0
= 3637 1
add0 48
law 3639
subst 3638 48 0 466 3640
mulS 0 1
law 3642
subst 3635 3636 0 3641 3643
intro 3644
gen 3645
mp 3627 3633 3646
mp 50 3623 3647
intro 3648
= 95 25
= 94 17
imp 3650 3651
= 110 8
imp 3653 844
all 3654
spec 40 17 466
spec 3655 5 3656
spec 3652 1 3657
= 117 1
= 2617 1
spec 14 5 2276
subst 3660 13 8 3661 466
subst 3659 42 8 3662 2660
mp 36 3658 3663
intro 3664
gen 3665
gen 3666
gen 3667
mp 47 3649 3668
intro 3669
+ 17 166
= 3671 2507
imp 3672 37
imp 38 3673
all 3674
= 2282 2280
imp 3676 86
ind 38
subst 3330 2280 1 2286 466
subst 334 2282 1 3679 2530
intro 3680
mp 3677 3678 3681
= 2612 9
inj 25 8
law 3684
+ 94 6
= 3686 1
subst 3687 2507 9 3481 466
= 1 3686
addS 17 1
law 3690
refl 3671
law 3692
subst 3689 3671 2612 3691 3693
subst 2615 3671 9 3688 3694
mp 3683 3685 3695
mp 36 466 3696
intro 3697
intro 3698
gen 3699
mp 3675 3682 3700
gen 3701
gen 3702
mp 41 3670 3703
intro 3704
+ 94 18
= 3706 1
+ 3352 5
= 3708 1
+ 3143 1
+ 17 94
+ 3711 1
+ 17 95
= 3712 3713
spec 3121 17 3122
spec 3714 1 3715
= 3708 13
spec 2628 5 2629
refl 19
law 3719
subst 3717 18 3143 3718 3720
subst 3709 3710 31 3716 3721
= 1 3708
+ 3352 1
+ 94 25
= 3724 3725
= 3254 3164
all 3727
spec 23 17 466
spec 3728 5 3729
spec 3726 1 3730
subst 3723 19 20 3731 3720
subst 3707 19 31 3722 3732
gen 3733
gen 3734
gen 3735
mp 35 3705 3736
intro 3737
+ 17 13
+ 117 17
= 1 3740
spec 3728 1 3729
spec 3120 5 3742
refl 26
law 3744
subst 3741 26 3739 3743 3745
= 3706 95
refl 20
law 3748
subst 3747 8 13 2539 3749
subst 3707 3739 26 3746 3750
subst 3709 20 26 3751 3731
gen 3752
gen 3753
gen 3754
mp 30 3738 3755
intro 3756
+ 18 166
+ 17 2507
= 3758 3759
imp 21 3760
all 3761
+ 8 0
+ 5 2280
= 3763 3764
ind 21
+ 18 0
= 3767 1
= 18 25
= 1 2282
refl 2280
law 3771
subst 3770 2280 1 2286 3772
refl 8
law 3774
subst 3769 1 2280 3773 3775
add0 8
law 3777
subst 3768 8 3764 3776 3778
mp 3765 3766 3779
+ 3352 6
= 3781 1
s 19
s 3708
= 3784 1
s 20
s 3706
= 3787 1
+ 17 9
+ 94 3434
= 3790 95
= 1 2521
subst 3792 2507 9 3481 2585
refl 3789
law 3794
subst 3791 9 2507 3793 3795
= 1 3790
addS 17 8
law 3798
subst 3797 3789 3786 3799 3795
subst 3788 3789 3759 3796 3800
= 3784 166
refl 3783
law 3803
subst 3802 19 20 466 3804
subst 3785 3786 3759 3801 3805
addS 18 1
law 3807
subst 3782 3783 3759 3806 3808
intro 3809
gen 3810
mp 3762 3780 3811
gen 3812
gen 3813
mp 24 3757 3814
intro 3815
+ 166 5
= 2507 3817
imp 14 3818
all 3819
= 2280 2
ind 14
+ 0 5
= 1 3823
refl 2
law 3825
subst 3824 2 1 757 3826
subst 3328 1 2 3827 2286
mp 3821 3822 3828
= 3434 1
s 13
+ 6 17
= 1 3832
spec 11 1 466
spec 10 5 3834
refl 3817
law 3836
subst 3833 3817 3831 3835 3837
= 3434 166
refl 9
law 3840
subst 3839 8 13 466 3841
subst 3830 3831 3817 3838 3842
subst 2522 9 3817 3843 3481
intro 3844
gen 3845
mp 3820 3829 3846
gen 3847
mp 16 3816 3848
intro 3849
+ 6 166
s 2507
= 3851 3852
imp 10 3853
all 3854
+ 166 0
= 3856 2281
ind 10
+ 6 0
= 3859 1
subst 2461 1 2280 3773 2483
add0 166
law 3862
subst 3860 166 2281 3861 3863
mp 3857 3858 3864
+ 141 6
= 3866 1
s 7
s 2523
= 3869 1
s 9
s 3434
= 3872 166
refl 3871
law 3874
subst 3873 9 2507 3793 3875
= 3869 166
refl 3868
law 3878
subst 3877 7 9 466 3879
subst 3870 3871 3852 3876 3880
addS 6 1
law 3882
subst 3867 3868 3852 3881 3883
intro 3884
gen 3885
mp 3855 3865 3886
gen 3887
mp 12 3850 3888
intro 3889
+ 0 166
= 3891 166
imp 3 3892
all 3893
+ 0 0
= 3895 0
ind 3
add0 0
law 3898
mp 3896 3897 3899
+ 0 6
= 3901 1
s 2
s 3823
= 3904 166
refl 3903
law 3906
subst 3905 2 1 466 3907
addS 0 1
law 3909
subst 3902 3903 166 3908 3910
intro 3911
gen 3912
mp 3894 3900 3913
mp 4 3890 3914"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((n0 + (Nat.succ 0)) * n2) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n1)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (n0 + (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((n0 + (Nat.succ 0)) * n2) + n1) = 0))))) → (n1 = n1)))) :=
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
