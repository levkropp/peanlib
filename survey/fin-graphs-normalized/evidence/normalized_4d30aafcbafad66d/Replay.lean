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
= 5 0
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
= 23 9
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
imp 34 6
all 35
all 36"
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
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 20
+ 135 0
* 101 8
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 20
+ 148 0
= 149 9
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 10 8
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 8
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 0 1
imp 171 83
s 0
= 8 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 11 20
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
+ 54 0
= 196 8
imp 197 83
all 198
imp 199 83
imp 200 177
all 201
= 196 9
imp 203 83
all 204
imp 205 83
all 206
s 101
= 10 208
imp 209 83
all 210
imp 211 83
* 208 0
+ 213 8
= 214 20
imp 215 83
all 216
imp 217 83
imp 218 83
imp 212 219
imp 220 83
imp 221 83
all 222
imp 223 83
all 224
all 225
= 10 101
imp 227 83
all 228
imp 229 83
+ 69 0
= 231 101
imp 232 83
imp 230 233
imp 234 83
imp 235 83
all 236
imp 237 83
imp 238 83
all 239
imp 240 83
imp 200 241
all 242
all 243
= 20 1
= 8 1
imp 245 246
= 196 101
imp 248 83
all 249
imp 250 83
= 10 116
imp 252 83
all 253
imp 254 83
* 101 20
+ 256 0
= 257 116
imp 258 83
imp 255 259
imp 260 83
imp 261 83
all 262
imp 263 83
imp 251 264
imp 265 83
imp 247 266
imp 267 83
imp 235 268
all 269
all 270
all 271
all 272
imp 246 171
= 196 20
imp 275 83
all 276
imp 277 83
imp 278 238
imp 279 83
imp 274 280
imp 281 83
imp 282 83
all 283
imp 284 83
all 285
all 286
= 10 20
imp 288 83
all 289
imp 290 83
imp 180 291
all 292
all 293
s 116
+ 295 0
v n5
s 297
= 296 298
imp 299 83
all 300
imp 301 83
* 295 8
+ 303 101
= 304 297
* 295 0
+ 306 20
= 307 297
imp 308 184
imp 305 309
imp 302 310
all 311
all 312
all 313
all 314
all 315
all 316
+ 208 0
= 318 297
imp 319 83
all 320
imp 321 83
* 116 101
+ 323 20
= 324 297
imp 325 83
imp 322 326
imp 327 83
= 10 297
imp 329 83
all 330
imp 331 83
* 116 8
+ 333 0
= 334 297
imp 335 83
imp 332 336
imp 337 83
= 101 8
= 20 0
imp 340 83
imp 339 341
imp 342 83
imp 338 343
imp 328 344
all 345
all 346
all 347
all 348
all 349
all 350
= 0 101
imp 245 352
* 101 0
+ 354 8
= 355 116
imp 356 83
all 357
imp 358 83
imp 359 83
imp 230 360
imp 361 83
imp 251 362
imp 363 83
imp 353 364
imp 365 83
imp 366 235
imp 268 367
imp 251 368
all 369
all 370
all 371
all 372
imp 366 232
imp 268 374
all 375
all 376
all 377
all 378
= 0 20
imp 246 380
+ 70 8
= 382 101
imp 383 83
all 384
imp 385 83
imp 386 83
imp 291 387
imp 388 83
imp 278 389
imp 390 83
imp 381 391
imp 392 83
= 11 101
imp 394 83
all 395
imp 396 83
imp 393 397
all 398
all 399
all 400
= 8 101
imp 245 402
= 149 101
imp 404 83
all 405
imp 406 83
+ 354 20
= 408 116
imp 409 83
all 410
imp 411 83
imp 412 83
imp 407 413
imp 414 83
imp 251 415
imp 416 83
imp 403 417
imp 418 83
imp 366 93
imp 419 420
all 421
all 422
all 423
all 424
+ 101 20
= 426 11
imp 340 427
imp 339 428
all 429
all 430
all 431
all 432
= 173 196
all 434
* 1 20
+ 436 0
= 8 437
imp 93 438
all 439
all 440
all 441
v n6
+ 443 297
= 444 20
+ 116 101
= 446 8
* 443 0
+ 448 116
* 297 0
+ 450 101
+ 449 451
= 452 382
imp 447 453
imp 445 454
all 455
all 456
all 457
all 458
all 459
all 460
all 461
+ 8 54
= 463 1
= 8 8
imp 464 465
+ 20 54
= 196 467
imp 468 83
all 469
imp 470 83
= 149 467
imp 472 83
all 473
imp 474 83
* 467 0
+ 476 20
= 477 20
imp 478 83
all 479
imp 480 83
imp 481 83
imp 475 482
imp 483 83
imp 471 484
imp 485 83
imp 466 486
imp 487 83
= 0 8
imp 464 489
= 10 467
imp 491 83
all 492
imp 493 83
+ 476 8
= 495 20
imp 496 83
all 497
imp 498 83
imp 499 83
imp 494 500
imp 501 83
imp 471 502
imp 503 83
imp 490 504
imp 505 83
= 467 1
= 8 20
imp 507 508
+ 101 54
= 196 510
imp 511 83
all 512
imp 513 83
= 149 510
imp 515 83
all 516
imp 517 83
* 510 0
+ 519 20
= 520 101
imp 521 83
all 522
imp 523 83
imp 524 83
imp 518 525
imp 526 83
imp 514 527
imp 528 83
imp 509 529
imp 530 83
imp 507 380
= 10 510
imp 533 83
all 534
imp 535 83
+ 519 8
= 537 101
imp 538 83
all 539
imp 540 83
imp 541 83
imp 536 542
imp 543 83
imp 514 544
imp 545 83
imp 532 546
imp 547 83
imp 548 93
imp 531 549
= 510 1
imp 551 402
+ 116 54
= 196 553
imp 554 83
all 555
imp 556 83
= 149 553
imp 558 83
all 559
imp 560 83
* 553 0
+ 562 20
= 563 116
imp 564 83
all 565
imp 566 83
imp 567 83
imp 561 568
imp 569 83
imp 557 570
imp 571 83
imp 552 572
imp 573 83
imp 551 352
= 10 553
imp 576 83
all 577
imp 578 83
+ 562 8
= 580 116
imp 581 83
all 582
imp 583 83
imp 584 83
imp 579 585
imp 586 83
imp 557 587
imp 588 83
imp 575 589
imp 590 83
imp 591 93
imp 574 592
all 593
= 8 116
imp 245 595
= 408 297
imp 597 83
all 598
imp 599 83
imp 600 83
imp 407 601
imp 602 83
imp 251 603
imp 604 83
imp 596 605
imp 606 83
= 0 116
imp 245 608
= 355 297
imp 610 83
all 611
imp 612 83
imp 613 83
imp 230 614
imp 615 83
imp 251 616
imp 617 83
imp 609 618
imp 619 83
imp 620 93
imp 607 621
all 622
all 623
hyp
spec 424 8 625
spec 624 463 626
spec 594 0 627
spec 550 8 628
mp 506 629 625
refl 8
law 631
intro 632
mp 466 625 633
+ 467 0
= 635 20
imp 636 83
all 637
imp 638 83
imp 639 83
+ 510 0
= 641 8
imp 642 83
all 643
imp 644 83
imp 645 83
imp 646 536
spec 293 463 625
spec 647 8 648
= 149 20
imp 650 83
all 651
imp 652 83
spec 161 8 625
= 318 510
imp 655 83
all 656
imp 657 83
= 318 8
imp 659 83
all 660
imp 661 83
imp 645 662
imp 658 663
= 296 20
imp 665 83
all 666
imp 667 83
= 296 8
imp 669 83
all 670
imp 671 83
imp 97 672
imp 668 673
all 674
spec 114 9 625
spec 675 463 676
spec 664 8 677
+ 9 1
= 679 463
spec 473 1 625
+ 148 1
= 682 0
* 54 8
+ 684 54
+ 51 685
= 0 467
= 467 0
+ 684 1
+ 51 689
* 1 8
+ 691 54
+ 51 692
+ 690 693
+ 689 692
= 695 685
+ 1 1
= 697 1
* 54 20
+ 699 1
+ 436 54
+ 700 701
+ 699 54
= 702 703
+ 51 700
+ 51 701
+ 705 706
+ 51 703
= 707 708
imp 704 709
imp 698 710
* 54 101
+ 712 1
* 1 101
+ 714 54
+ 713 715
= 716 8
+ 51 713
+ 51 715
+ 718 719
+ 51 8
= 720 721
imp 717 722
imp 698 723
all 724
= 697 20
* 54 116
+ 727 1
* 1 116
+ 729 54
+ 728 730
= 731 8
+ 51 728
+ 51 730
+ 733 734
= 735 382
imp 732 736
imp 726 737
all 738
all 739
* 54 297
+ 741 1
+ 742 101
= 743 8
+ 51 742
+ 51 101
+ 745 746
= 747 382
imp 744 748
imp 726 749
all 750
all 751
all 752
+ 51 116
+ 754 746
= 755 382
imp 447 756
imp 726 757
all 758
all 759
all 760
all 761
+ 1 297
= 763 20
+ 754 451
= 765 382
imp 447 766
imp 764 767
all 768
all 769
all 770
all 771
all 772
spec 461 1 625
spec 773 1 774
spec 762 689 775
spec 753 692 776
spec 740 1 777
spec 725 685 778
spec 711 0 779
spec 3 1 625
mp 698 780 781
+ 1 54
= 783 54
+ 54 1
= 785 54
+ 55 1
+ 51 54
+ 787 788
+ 55 54
= 789 790
imp 784 791
imp 786 792
= 783 8
+ 55 8
= 789 795
imp 794 796
imp 786 797
all 798
= 785 20
= 789 382
imp 794 801
imp 800 802
all 803
all 804
+ 1 101
= 806 8
+ 787 746
= 808 382
imp 807 809
imp 800 810
all 811
all 812
all 813
+ 55 116
+ 815 746
= 816 382
imp 447 817
imp 800 818
all 819
all 820
all 821
all 822
+ 54 297
= 824 20
+ 815 451
= 826 382
imp 447 827
imp 825 828
all 829
all 830
all 831
all 832
all 833
spec 461 54 625
spec 834 1 835
spec 823 1 836
spec 814 54 837
spec 805 54 838
spec 799 54 839
spec 793 8 840
spec 3 54 625
mp 786 841 842
spec 6 54 625
mp 784 843 844
mp 696 782 845
= 54 693
= 8 690
+ 691 700
= 20 849
= 54 0
+ 849 0
= 467 852
imp 851 853
imp 850 854
= 510 11
imp 851 856
imp 339 857
all 858
= 116 8
= 122 11
imp 340 861
imp 860 862
all 863
all 864
spec 432 8 625
spec 865 54 866
spec 859 690 867
spec 855 693 868
= 0 849
= 849 0
+ 1 8
spec 6 8 625
+ 1 689
+ 1 700
= 875 5
= 700 0
+ 8 1
add0 8
law 879
= 700 2
spec 56 8 625
refl 689
law 883
subst 881 684 8 882 884
subst 877 878 8 880 885
refl 874
law 887
subst 876 689 8 886 888
+ 0 700
= 849 890
spec 52 0 625
refl 690
law 893
subst 891 51 1 892 894
subst 871 874 872 889 895
subst 871 872 8 873 896
subst 870 690 8 897 894
mp 848 869 898
= 54 692
+ 691 0
= 54 901
imp 851 902
spec 441 0 625
spec 440 54 904
spec 903 692 905
= 54 54
= 54 437
imp 851 908
+ 714 0
= 8 910
imp 93 911
all 912
spec 441 8 625
spec 913 54 914
spec 909 54 915
refl 54
law 917
mp 907 916 918
mp 900 906 919
mp 847 899 920
subst 688 694 686 846 921
refl 463
law 923
subst 687 463 686 922 924
+ 691 1
+ 51 926
+ 686 927
+ 685 926
= 929 685
+ 436 1
+ 703 931
= 932 703
+ 51 931
+ 708 934
= 935 708
imp 933 936
imp 698 937
+ 712 54
+ 714 1
+ 939 940
= 941 8
+ 51 939
+ 51 940
+ 943 944
= 945 721
imp 942 946
imp 698 947
all 948
+ 727 54
+ 729 1
+ 950 951
= 952 8
+ 51 950
+ 51 951
+ 954 955
= 956 382
imp 953 957
imp 726 958
all 959
all 960
+ 741 54
+ 962 101
= 963 8
+ 51 962
+ 965 746
= 966 382
imp 964 967
imp 726 968
all 969
all 970
all 971
spec 762 685 775
spec 972 926 973
spec 961 1 974
spec 949 685 975
spec 938 0 976
mp 698 977 781
+ 51 1
+ 790 979
= 980 790
imp 786 981
imp 786 982
= 785 8
= 980 795
imp 984 985
imp 786 986
all 987
= 980 382
imp 984 989
imp 800 990
all 991
all 992
+ 54 101
= 994 8
+ 790 746
= 996 382
imp 995 997
imp 800 998
all 999
all 1000
all 1001
spec 823 54 836
spec 1002 1 1003
spec 993 54 1004
spec 988 54 1005
spec 983 8 1006
mp 786 1007 842
mp 786 1008 842
mp 930 978 1009
= 1 927
= 9 686
+ 691 703
= 148 1013
= 1 0
+ 1013 0
= 682 1016
imp 1015 1017
imp 1014 1018
= 208 8
+ 208 1
= 1021 11
imp 1015 1022
imp 1020 1023
all 1024
= 295 8
+ 295 20
= 1027 11
imp 340 1028
imp 1026 1029
all 1030
all 1031
spec 432 9 625
spec 1032 1 1033
spec 1025 686 1034
spec 1019 927 1035
= 148 0
+ 54 8
+ 54 20
= 1039 0
+ 693 690
+ 692 689
= 1042 685
+ 701 700
= 1044 703
+ 706 705
= 1046 708
imp 1045 1047
imp 698 1048
+ 715 713
= 1050 8
+ 719 718
= 1052 721
imp 1051 1053
imp 698 1054
all 1055
+ 730 728
= 1057 8
+ 734 733
= 1059 382
imp 1058 1060
imp 726 1061
all 1062
all 1063
* 1 297
+ 1065 54
+ 1066 101
= 1067 8
+ 51 1066
+ 1069 746
= 1070 382
imp 1068 1071
imp 726 1072
all 1073
all 1074
all 1075
spec 762 692 775
spec 1076 689 1077
spec 1064 1 1078
spec 1056 685 1079
spec 1049 0 1080
mp 698 1081 781
+ 788 787
= 1083 790
imp 786 1084
imp 784 1085
= 1083 795
imp 984 1087
imp 784 1088
all 1089
= 783 20
= 1083 382
imp 984 1092
imp 1091 1093
all 1094
all 1095
+ 55 101
+ 788 1097
= 1098 382
imp 995 1099
imp 1091 1100
all 1101
all 1102
all 1103
+ 754 1097
= 1105 382
imp 447 1106
imp 1091 1107
all 1108
all 1109
all 1110
all 1111
spec 773 54 774
spec 1112 54 1113
spec 1104 1 1114
spec 1096 54 1115
spec 1090 54 1116
spec 1086 8 1117
mp 784 1118 844
mp 786 1119 842
mp 1043 1082 1120
+ 691 701
= 54 1122
+ 1122 0
= 1039 1124
imp 340 1125
imp 1123 1126
= 54 8
= 101 0
= 994 11
imp 1129 1130
imp 1128 1131
all 1132
= 1039 11
imp 340 1134
imp 1128 1135
all 1136
all 1137
spec 432 54 625
spec 1138 8 1139
spec 1133 693 1140
spec 1127 690 1141
mp 847 1142 920
mp 848 1143 898
subst 1040 1041 686 1121 1144
spec 434 8 625
subst 1037 1038 686 1145 1146
mp 1012 1036 1147
= 1 926
= 1 901
imp 1015 1150
spec 440 1 904
spec 1151 926 1152
= 1 1
= 1 437
imp 1015 1155
spec 913 1 914
spec 1156 1 1157
refl 1
law 1159
mp 1154 1158 1160
mp 1149 1153 1161
mp 1011 1148 1162
subst 683 928 686 1010 1163
subst 683 686 463 925 1164
mp 680 681 1165
intro 1166
mp 475 678 1167
mp 639 1168 625
mp 653 654 1169
intro 1170
mp 640 649 1171
mp 475 625 1172
* 463 1
+ 1174 8
= 1175 8
spec 479 1 625
* 467 1
+ 1178 20
= 1179 0
= 1179 45
= 1178 0
* 1038 1
mul0 1038
law 1184
* 0 1
= 1178 1186
= 28 45
spec 18 8 625
spec 1188 54 1189
refl 1174
law 1191
subst 1187 463 1038 1190 1192
subst 1182 1183 1 1185 1193
refl 1175
law 1195
subst 1181 1174 1 1194 1196
subst 1180 872 8 873 1197
mp 1176 1177 1198
intro 1199
mp 481 1173 1200
intro 1201
intro 1202
mp 485 634 1203
intro 1204
mp 488 630 1205
intro 1206
imp 548 397
imp 246 352
= 382 116
imp 1210 83
all 1211
imp 1212 83
imp 1213 83
imp 291 1214
imp 1215 83
imp 278 1216
imp 1217 83
imp 1209 1218
imp 1219 83
= 11 116
imp 1221 83
all 1222
imp 1223 83
imp 1220 1224
all 1225
spec 400 8 625
spec 1226 463 1227
spec 1208 0 1228
mp 506 1229 625
mp 184 1207 1230
intro 1231
gen 1232
gen 1233
intro 1234
v n7
* 1236 8
+ 1237 297
* 443 8
+ 1239 116
+ 1238 1240
= 1241 0
* 444 0
+ 1243 446
+ 1236 443
* 1245 8
+ 297 116
+ 1246 1247
= 1248 0
+ 70 446
+ 137 1247
+ 137 0
= 1251 1252
refl 1250
law 1254
subst 1253 446 8 625 1255
+ 64 1247
= 1248 1257
refl 1244
law 1259
subst 1258 444 20 625 1260
subst 1249 1250 382 1256 1261
* 0 297
* 0 443
+ 101 116
+ 1264 1265
+ 1263 1266
= 0 1248
+ 1263 1264
+ 1269 1265
* 8 443
* 8 1236
+ 1271 1272
+ 1273 0
+ 1272 0
+ 1271 1275
= 1274 1276
* 20 1236
+ 1278 8
+ 1279 0
+ 1278 11
= 1280 1281
all 1282
spec 26 1263 625
spec 1283 1264 1284
spec 1277 1265 1285
+ 1269 446
+ 1273 1247
= 1288 1274
+ 297 0
+ 0 297
= 1290 1291
spec 18 116 625
spec 1292 101 1293
refl 1287
law 1295
subst 1289 446 1265 1294 1296
+ 0 1247
= 1248 1298
= 1246 0
+ 297 443
* 1301 0
+ 443 1236
* 1303 8
= 1304 0
+ 450 448
+ 1239 1237
= 1307 0
+ 1263 448
+ 1271 1237
+ 1271 0
= 1310 1311
* 1236 0
* 0 1236
= 1313 1314
spec 66 443 625
spec 1315 0 1316
refl 1309
law 1318
subst 1312 448 1264 1317 1319
+ 0 1237
= 1307 1321
= 448 1264
spec 66 297 625
spec 1323 0 1324
refl 1306
law 1326
subst 1322 450 1263 1325 1327
subst 1308 1309 1269 1320 1328
* 1303 0
+ 448 1313
= 1330 1331
+ 1236 8
* 1333 0
+ 1313 59
= 1334 1335
all 1336
spec 80 297 625
spec 1337 443 1338
spec 1332 0 1339
subst 1305 1306 1269 1329 1340
= 1246 64
+ 1236 0
+ 0 1236
= 1343 1344
spec 18 443 625
spec 1345 297 1346
refl 1243
law 1348
subst 1342 444 1301 1347 1349
subst 1300 1302 1269 1341 1350
subst 1299 1243 1269 1351 1260
subst 1249 1287 1270 1297 1352
subst 1249 1270 1267 1286 1353
subst 1268 1244 1267 1354 1260
+ 1264 116
+ 1263 101
+ 1356 1357
+ 1272 297
+ 1271 116
+ 1359 1360
= 1361 0
+ 1263 1265
+ 1264 1363
+ 1272 1311
= 1365 1276
v n8
* 20 1367
+ 1368 11
+ 1368 0
+ 8 1370
= 1369 1371
all 1372
spec 37 1264 625
spec 1373 1263 1374
spec 1366 1265 1375
+ 116 1357
+ 1264 1377
+ 297 1360
+ 1272 1379
= 1380 1275
= 1379 0
+ 1263 446
+ 1271 1247
= 1384 1311
refl 1383
law 1386
subst 1385 446 1265 1294 1387
+ 297 1311
+ 1271 1290
= 1389 1390
+ 443 11
+ 443 0
+ 8 1393
= 1392 1394
all 1395
spec 37 116 625
spec 1396 1263 1397
spec 1391 101 1398
subst 1382 1383 1363 1388 1399
refl 1378
law 1401
subst 1381 1377 1363 1400 1402
+ 1359 0
+ 1272 1290
= 1404 1405
+ 1368 8
+ 1407 0
= 1408 1369
all 1409
spec 26 1264 625
spec 1410 116 1411
spec 1406 1357 1412
subst 1362 1378 1364 1403 1413
subst 1362 1364 1267 1376 1414
+ 1356 451
+ 1359 1240
= 1417 1404
+ 0 116
= 1240 1419
refl 451
law 1421
subst 1420 450 1263 1325 1422
refl 1416
law 1424
subst 1418 451 1357 1423 1425
+ 0 1240
= 1241 1427
= 1238 1291
refl 449
law 1430
subst 1429 448 1264 1317 1431
refl 452
law 1433
subst 1428 449 1356 1432 1434
subst 1242 1416 1358 1426 1435
subst 1242 1358 1267 1415 1436
subst 1242 1267 1244 1355 1437
subst 1242 1244 382 1262 1438
intro 1439
intro 1440
gen 1441
gen 1442
gen 1443
gen 1444
gen 1445
gen 1446
gen 1447
mp 462 1235 1448
intro 1449
+ 714 8
= 0 1451
= 1451 0
spec 6 0 625
= 1451 16
spec 52 20 625
refl 437
law 1457
subst 1455 436 1 1456 1458
subst 1453 5 0 1454 1459
subst 1452 437 0 1460 1458
subst 340 0 437 1461 625
intro 1462
gen 1463
gen 1464
gen 1465
mp 442 1450 1466
intro 1467
= 9 0
+ 0 54
spec 18 0 625
spec 17 54 1471
= 0 463
= 463 0
s 2
s 878
= 1476 173
add0 0
law 1478
refl 1475
law 1480
subst 1477 2 0 1479 1481
addS 0 1
law 1483
subst 1474 1475 173 1482 1484
refl 1470
law 1486
subst 1473 1470 173 1485 1487
subst 1469 1470 196 1472 1488
gen 1489
mp 435 1468 1490
intro 1491
= 446 0
+ 8 20
+ 20 101
= 1495 28
refl 1494
law 1497
subst 1496 20 0 625 1498
+ 0 101
= 446 1500
refl 426
law 1502
subst 1501 101 8 625 1503
subst 1493 1494 11 1499 1504
intro 1505
intro 1506
gen 1507
gen 1508
gen 1509
gen 1510
mp 433 1492 1511
intro 1512
imp 245 83
= 318 116
imp 1515 83
all 1516
imp 1517 83
imp 1518 410
imp 1519 83
= 149 116
imp 1521 83
all 1522
imp 1523 83
* 116 0
+ 1525 20
= 1526 297
imp 1527 83
all 1528
imp 1529 83
imp 1530 83
imp 1524 1531
imp 1532 83
= 101 20
imp 322 1528
imp 1535 83
imp 1534 83
imp 93 1537
= 296 297
imp 1539 83
all 1540
imp 1541 83
+ 333 101
= 1543 297
imp 1544 83
imp 1542 1545
imp 1546 83
+ 298 0
= 1548 443
imp 1549 83
all 1550
imp 1551 83
* 297 20
+ 1553 116
= 1554 443
imp 1555 83
imp 1552 1556
imp 1557 83
= 10 443
imp 1559 83
all 1560
imp 1561 83
* 297 8
+ 1563 0
= 1564 443
imp 1565 83
imp 1562 1566
imp 1567 83
= 116 0
imp 1569 83
imp 40 1570
imp 1571 83
imp 1568 1572
imp 1558 1573
s 443
+ 1575 0
= 1576 1236
imp 1577 83
all 1578
imp 1579 83
* 443 101
+ 1581 297
= 1582 1236
imp 1583 83
imp 1580 1584
imp 1585 83
= 10 1236
imp 1587 83
all 1588
imp 1589 83
+ 1239 0
= 1591 1236
imp 1592 83
imp 1590 1593
imp 1594 83
= 297 0
imp 1596 83
imp 339 1597
imp 1598 83
imp 1595 1599
imp 1586 1600
all 1601
= 318 1367
imp 1603 83
all 1604
imp 1605 83
* 1236 116
+ 1607 20
= 1608 1367
imp 1609 83
imp 1606 1610
imp 1611 83
= 10 1367
imp 1613 83
all 1614
imp 1615 83
+ 1237 0
= 1617 1367
imp 1618 83
imp 1616 1619
imp 1620 83
imp 860 341
imp 1622 83
imp 1621 1623
imp 1612 1624
all 1625
all 1626
v n9
= 318 1628
imp 1629 83
all 1630
imp 1631 83
* 1367 101
+ 1633 20
= 1634 1628
imp 1635 83
imp 1632 1636
imp 1637 83
= 10 1628
imp 1639 83
all 1640
imp 1641 83
* 1367 8
+ 1643 0
= 1644 1628
imp 1645 83
imp 1642 1646
imp 1647 83
imp 1648 343
imp 1638 1649
all 1650
all 1651
all 1652
v n10
= 324 1654
imp 1655 83
imp 322 1656
imp 1657 83
= 334 1654
imp 1659 83
imp 332 1660
imp 1661 83
imp 1662 343
imp 1658 1663
all 1664
all 1665
all 1666
all 1667
spec 350 297 625
spec 1668 116 1669
spec 1653 8 1670
spec 1627 101 1671
spec 1602 0 1672
spec 1574 20 1673
mp 1547 1674 625
mp 1536 1675 625
mp 1534 625 625
intro 1677
intro 1678
mp 1538 1676 1679
intro 1680
dne 1681
intro 1682
mp 322 625 625
mp 1527 1684 625
intro 1685
mp 1536 1683 1686
mp 1534 625 1687
intro 1688
gen 1689
mp 1529 625 1690
intro 1691
dne 1692
intro 1693
mp 1530 625 625
intro 1695
intro 1696
mp 1532 625 1697
intro 1698
dne 1699
mp 1530 1694 1700
intro 1701
mp 1524 625 625
intro 1703
intro 1704
mp 1532 625 1705
intro 1706
dne 1707
mp 1524 1702 1708
intro 1709
= 196 116
imp 1711 83
all 1712
imp 1713 83
= 101 1
imp 1715 595
imp 1714 1533
imp 1717 83
imp 1716 1718
mp 1717 625 625
intro 1720
intro 1721
mp 1719 625 1722
intro 1723
dne 1724
= 1 101
imp 1726 83
= 5 116
imp 1728 83
all 1729
imp 1730 83
imp 1015 83
imp 1732 200
imp 91 1733
spec 190 1 625
spec 1734 101 1735
spec 91 101 625
mp 1731 1736 1737
subst 171 1 101 625 1160
mp 1715 625 1739
intro 1740
mp 1727 1738 1741
mp 1714 1725 1742
mp 1533 1710 1743
intro 1744
mp 1518 625 625
mp 409 1746 625
intro 1747
mp 1520 1745 1748
mp 40 625 1749
intro 1750
gen 1751
mp 411 625 1752
intro 1753
dne 1754
intro 1755
mp 412 625 625
intro 1757
intro 1758
mp 414 625 1759
intro 1760
dne 1761
mp 412 1756 1762
intro 1763
mp 407 625 625
intro 1765
intro 1766
mp 414 625 1767
intro 1768
dne 1769
mp 407 1764 1770
intro 1771
mp 416 625 625
intro 1773
intro 1774
mp 418 625 1775
intro 1776
dne 1777
= 1 20
imp 1779 83
= 5 101
imp 1781 83
all 1782
imp 1783 83
spec 1734 20 1735
spec 91 20 625
mp 1784 1785 1786
subst 171 1 20 625 1160
mp 245 625 1788
intro 1789
mp 1780 1787 1790
mp 251 1778 1791
mp 415 1772 1792
mp 93 625 1793
intro 1794
mp 353 625 625
intro 1796
intro 1797
mp 365 625 1798
intro 1799
dne 1800
mp 245 1801 625
refl 0
law 1803
subst 489 0 101 1802 1804
mp 403 625 625
intro 1806
intro 1807
mp 418 625 1808
intro 1809
dne 1810
mp 245 1811 625
subst 340 101 0 1805 1812
mp 93 625 1813
intro 1814
mp 1514 1795 1815
intro 1816
dne 1817
intro 1818
intro 1819
gen 1820
gen 1821
gen 1822
gen 1823
mp 425 1513 1824
intro 1825
imp 245 171
= 1252 116
imp 1828 83
imp 255 1829
imp 1830 83
imp 1831 83
all 1832
imp 1833 83
imp 251 1834
imp 1835 83
imp 1827 1836
imp 1837 83
imp 1838 83
all 1839
= 231 297
imp 1841 83
imp 230 1842
imp 1843 83
imp 1844 83
all 1845
imp 1846 83
imp 278 1847
imp 1848 83
imp 274 1849
imp 1850 83
imp 1851 83
all 1852
imp 1853 83
spec 286 20 625
spec 1854 8 1855
= 28 116
imp 1857 83
all 1858
imp 1859 83
+ 8 70
= 1861 101
spec 1858 70 625
+ 20 137
= 1864 0
imp 1715 246
= 136 297
imp 1867 83
imp 332 1868
imp 1869 83
imp 1870 83
all 1871
imp 1872 83
imp 1714 1873
imp 1874 83
imp 1866 1875
imp 1876 83
imp 1715 608
+ 1525 8
= 1879 297
imp 1880 83
all 1881
imp 1882 83
imp 1883 83
imp 255 1884
imp 1885 83
imp 1714 1886
imp 1887 83
imp 1878 1888
imp 1889 83
imp 1890 1828
imp 1877 1891
= 116 1
imp 1893 246
= 196 297
imp 1895 83
all 1896
imp 1897 83
+ 1553 0
= 1899 443
imp 1900 83
imp 1562 1901
imp 1902 83
imp 1903 83
all 1904
imp 1905 83
imp 1898 1906
imp 1907 83
imp 1894 1908
imp 1909 83
= 0 297
imp 1893 1911
+ 450 8
= 1913 443
imp 1914 83
all 1915
imp 1916 83
imp 1917 83
imp 332 1918
imp 1919 83
imp 1898 1920
imp 1921 83
imp 1912 1922
imp 1923 83
imp 1924 335
imp 1910 1925
all 1926
= 257 1236
imp 1928 83
imp 255 1929
imp 1930 83
imp 1931 83
all 1932
imp 1933 83
imp 251 1934
imp 1935 83
imp 247 1936
imp 1937 83
= 0 443
imp 245 1939
= 355 1236
imp 1941 83
all 1942
imp 1943 83
imp 1944 83
imp 230 1945
imp 1946 83
imp 251 1947
imp 1948 83
imp 1940 1949
imp 1950 83
= 231 443
imp 1951 1952
imp 1938 1953
all 1954
all 1955
spec 378 101 625
spec 1956 20 1957
spec 1927 0 1958
spec 1892 8 1959
mp 1838 1960 625
mp 419 1961 625
* 0 20
+ 1963 8
+ 137 20
= 0 1965
= 1965 45
* 0 101
= 354 1968
spec 66 20 625
spec 1969 0 1970
refl 382
law 1972
subst 1967 70 1963 1971 1973
subst 1966 382 1964 1974 1973
+ 8 1963
spec 1188 1963 1189
= 1864 28
refl 1861
law 1979
subst 1978 70 1963 1971 1980
subst 1865 1976 1964 1977 1981
subst 1865 1964 382 1975 1982
subst 1865 382 101 1962 1983
mp 1862 1863 1984
intro 1985
mp 1860 625 1986
intro 1987
gen 1988
mp 1840 1856 1989
intro 1990
dne 1991
intro 1992
gen 1993
gen 1994
gen 1995
mp 401 1826 1996
intro 1997
imp 1715 245
+ 323 0
= 2000 297
imp 2001 83
imp 332 2002
imp 2003 83
imp 2004 83
all 2005
imp 2006 83
imp 1714 2007
imp 2008 83
imp 1999 2009
imp 2010 83
imp 1890 261
imp 2011 2012
imp 1714 2013
imp 1924 338
imp 1910 2015
imp 1898 2016
all 2017
imp 1952 83
imp 230 2019
imp 2020 83
imp 1951 2021
imp 1938 2022
imp 251 2023
all 2024
all 2025
spec 372 101 625
spec 2026 20 2027
spec 2018 8 2028
spec 2014 0 2029
mp 251 2030 1791
mp 268 2031 625
mp 366 2032 625
mp 232 625 625
intro 2034
intro 2035
mp 234 2033 2036
intro 2037
dne 2038
mp 232 625 2039
intro 2040
+ 256 8
= 2042 0
= 2042 16
= 256 0
spec 52 8 625
= 256 1963
refl 69
law 2048
subst 2047 20 1 625 2049
subst 2045 691 1 2046 2050
refl 231
law 2052
subst 2044 69 1 2051 2053
subst 2043 5 0 1454 2054
subst 2043 0 101 1802 2055
mp 232 625 2056
intro 2057
mp 1514 2041 2058
intro 2059
dne 2060
intro 2061
intro 2062
gen 2063
gen 2064
gen 2065
gen 2066
mp 379 1998 2067
intro 2068
mp 265 625 625
intro 2070
intro 2071
mp 267 625 2072
intro 2073
dne 2074
mp 251 2075 625
= 2042 116
imp 2077 83
imp 1524 2078
imp 2079 83
* 297 116
+ 2081 0
= 2082 443
imp 2083 83
imp 1562 2084
imp 2085 83
imp 508 83
imp 1129 2087
= 149 297
imp 2089 83
all 2090
imp 2091 83
+ 323 8
= 2093 297
imp 2094 83
imp 2092 2095
imp 2096 83
= 318 443
imp 2098 83
all 2099
imp 2100 83
+ 2081 20
= 2102 443
imp 2103 83
imp 2101 2104
imp 2105 83
imp 1568 1623
imp 2106 2107
= 296 1236
imp 2109 83
all 2110
imp 2111 83
* 443 297
+ 2113 101
= 2114 1236
imp 2115 83
imp 2112 2116
imp 2117 83
= 297 8
imp 1129 83
imp 2119 2120
imp 2121 83
imp 1595 2122
imp 2118 2123
all 2124
* 1236 443
+ 2126 20
= 2127 1367
imp 2128 83
imp 1606 2129
imp 2130 83
= 443 8
imp 2132 341
imp 2133 83
imp 1621 2134
imp 2131 2135
all 2136
all 2137
spec 1653 101 1670
spec 2138 8 2139
spec 2125 0 2140
spec 2108 20 2141
mp 2097 2142 625
mp 1536 2143 625
mp 508 625 625
intro 2145
intro 2146
mp 2088 2144 2147
intro 2148
dne 2149
subst 2086 8 20 2150 625
intro 2151
mp 1536 2152 1686
mp 328 625 2153
intro 2154
gen 2155
mp 1529 625 2156
intro 2157
dne 2158
intro 2159
mp 1530 2160 1700
intro 2161
mp 1524 2162 1708
intro 2163
mp 1714 1725 625
mp 1533 2164 2165
intro 2166
mp 258 625 625
intro 2168
intro 2169
mp 260 625 2170
intro 2171
dne 2172
mp 258 2167 2173
intro 2174
mp 255 625 625
intro 2176
intro 2177
mp 260 625 2178
intro 2179
dne 2180
mp 255 2175 2181
intro 2182
mp 261 2183 625
mp 2080 625 2184
intro 2185
gen 2186
mp 263 2076 2187
intro 2188
dne 2189
intro 2190
intro 2191
intro 2192
gen 2193
gen 2194
gen 2195
gen 2196
mp 373 2069 2197
intro 2198
= 297 173
imp 2200 83
all 2201
spec 201 116 625
= 196 208
imp 2204 83
all 2205
imp 2206 83
= 196 295
imp 2208 83
all 2209
imp 2210 83
imp 672 200
imp 2211 2212
imp 97 200
imp 278 2214
all 2215
spec 114 54 625
spec 2216 148 2217
spec 2213 116 2218
imp 91 206
spec 155 1 625
spec 2220 20 2221
mp 1784 2222 1786
mp 2207 2219 2223
intro 1684
intro 2225
mp 327 625 2226
intro 2227
dne 2228
mp 322 2224 2229
mp 1898 2203 2230
= 116 20
imp 339 83
imp 2232 2233
imp 2234 83
= 296 9
imp 2236 83
all 2237
imp 2238 83
* 173 116
+ 2240 101
= 2241 443
imp 2242 83
imp 2239 2243
imp 2244 83
* 173 20
+ 2246 8
= 2247 443
imp 2248 83
imp 153 2249
imp 2250 83
= 102 297
imp 2252 83
all 2253
imp 2254 83
= 1290 101
imp 2256 83
all 2257
imp 2258 83
= 1393 8
imp 2260 83
all 2261
imp 2262 83
= 11 443
imp 2264 83
all 2265
imp 2266 83
imp 2267 1596
imp 2263 2268
spec 194 116 625
spec 2269 20 2270
= 318 148
imp 2272 83
all 2273
imp 2274 83
* 9 101
+ 2276 20
= 2277 1236
+ 58 116
= 2279 1236
imp 2280 1224
imp 2278 2281
imp 2275 2282
= 296 208
imp 2284 83
all 2285
imp 2286 83
* 148 8
+ 2288 101
= 2289 1367
* 148 0
+ 2291 297
= 2292 1367
imp 2293 184
imp 2290 2294
imp 2287 2295
all 2296
= 1548 295
imp 2298 83
all 2299
imp 2300 83
* 208 8
+ 2302 116
= 2303 1628
+ 213 20
= 2305 1628
imp 2306 184
imp 2304 2307
imp 2301 2308
all 2309
all 2310
= 304 1654
= 307 1654
imp 2313 184
imp 2312 2314
imp 302 2315
all 2316
all 2317
all 2318
v n11
= 304 2320
= 307 2320
imp 2322 184
imp 2321 2323
imp 302 2324
all 2325
all 2326
all 2327
all 2328
spec 316 443 625
spec 2329 0 2330
spec 2319 8 2331
spec 2311 101 2332
spec 2297 20 2333
spec 2283 116 2334
mp 153 2335 625
mp 2248 2336 625
mp 2242 2337 625
mp 2259 2271 2338
= 1548 148
imp 2340 83
all 2341
imp 2342 83
* 9 297
+ 2344 116
= 2345 1236
+ 58 20
= 2347 1236
imp 2348 2267
imp 2346 2349
imp 2343 2350
= 1576 208
imp 2352 83
all 2353
imp 2354 83
+ 2288 297
= 2356 1367
+ 2291 101
= 2358 1367
imp 2359 184
imp 2357 2360
imp 2355 2361
all 2362
s 1236
+ 2364 0
= 2365 295
imp 2366 83
all 2367
imp 2368 83
+ 2302 443
= 2370 1628
imp 2371 2307
imp 2369 2372
all 2373
all 2374
spec 2319 101 2331
spec 2375 8 2376
spec 2363 116 2377
spec 2351 20 2378
mp 2239 2379 625
mp 2242 2380 625
mp 2248 2381 625
mp 2255 2339 2382
mp 2232 625 2383
+ 2240 8
= 2241 2385
= 1419 45
imp 2387 2232
= 1291 16
imp 2389 2119
all 2390
spec 49 101 625
spec 2391 8 2392
spec 2388 2240 2393
= 2345 0
= 1236 0
= 2277 2347
refl 116
law 2398
subst 1911 116 20 2383 2399
refl 2247
law 2401
subst 2397 20 116 2400 2402
= 0 2277
subst 2404 2247 443 625 2402
subst 2396 2247 2385 2403 2405
subst 2395 443 2385 2406 625
mp 2386 2394 2407
mp 339 2384 2408
intro 2409
intro 2410
mp 2248 625 625
intro 2412
intro 2413
mp 2250 625 2414
intro 2415
dne 2416
mp 2248 2411 2417
intro 2418
mp 153 625 625
intro 2420
intro 2421
mp 2250 625 2422
intro 2423
dne 2424
mp 153 2419 2425
intro 2426
+ 1968 20
= 2428 1236
imp 2429 83
imp 662 2430
imp 2431 83
subst 2432 297 173 625 625
mp 2251 2427 2433
intro 2434
mp 2242 625 625
intro 2436
intro 2437
mp 2244 625 2438
intro 2439
dne 2440
mp 2242 2435 2441
intro 2442
mp 2239 625 625
intro 2444
intro 2445
mp 2244 625 2446
intro 2447
dne 2448
mp 2239 2443 2449
intro 2450
= 1548 8
imp 2452 83
all 2453
imp 2454 83
+ 1263 116
= 2456 1236
imp 2457 83
imp 2455 2458
imp 2459 83
subst 2460 297 173 625 625
mp 2245 2451 2461
mp 2235 625 2462
intro 2463
gen 2464
mp 2202 2231 2465
intro 2466
dne 2467
intro 2468
intro 2469
gen 2470
gen 2471
gen 2472
gen 2473
gen 2474
gen 2475
mp 351 2199 2476
intro 2477
* 298 20
+ 2479 116
s 2480
+ 2481 0
= 2482 2480
imp 2483 83
all 2484
imp 2485 83
spec 161 304 625
* 298 8
+ 2488 101
+ 2489 0
= 2490 2480
imp 2491 83
all 2492
imp 2493 83
= 2482 2489
imp 2495 83
all 2496
imp 2497 83
* 1575 101
+ 2499 297
s 2500
+ 2501 0
* 1575 20
+ 2503 116
= 2502 2504
imp 2505 83
all 2506
imp 2507 83
+ 2504 0
= 2509 8
imp 2510 83
all 2511
imp 2512 83
= 2502 8
imp 2514 83
all 2515
imp 2516 83
imp 2513 2517
imp 2508 2518
* 2364 116
+ 2520 443
s 2521
+ 2522 0
= 2523 20
imp 2524 83
all 2525
imp 2526 83
= 2523 8
imp 2528 83
all 2529
imp 2530 83
imp 97 2531
imp 2527 2532
all 2533
s 304
spec 114 2535 625
spec 2534 307 2536
spec 2519 304 2537
+ 2479 298
+ 2539 0
= 2540 2489
imp 2541 83
all 2542
imp 2543 83
= 2482 2539
imp 2545 83
all 2546
imp 2547 83
+ 2499 1575
= 2502 2549
imp 2550 83
all 2551
imp 2552 83
+ 2549 0
= 2554 8
imp 2555 83
all 2556
imp 2557 83
imp 2558 2517
imp 2553 2559
+ 303 295
spec 2534 2561 2536
spec 2560 307 2562
+ 2479 295
+ 2564 0
= 2565 2539
imp 2566 83
all 2567
imp 2568 83
= 2482 2564
imp 2570 83
all 2571
imp 2572 83
+ 2499 298
= 2502 2574
imp 2575 83
all 2576
imp 2577 83
+ 2574 0
= 2579 8
imp 2580 83
all 2581
imp 2582 83
imp 2583 2517
imp 2578 2584
+ 303 208
spec 2534 2586 2536
spec 2585 2561 2587
= 2535 2586
= 2481 0
imp 2590 2517
spec 99 2535 625
spec 2591 2586 2592
= 0 2564
addS 303 101
law 2595
refl 2586
law 2597
subst 2594 2586 2535 2596 2598
mp 2589 2593 2599
mp 2573 2588 2600
+ 2479 0
= 2602 2479
imp 2603 83
all 2604
imp 2605 83
+ 2499 0
= 2607 2499
imp 2608 83
all 2609
imp 2610 83
+ 2499 8
= 2579 2612
imp 2613 83
all 2614
imp 2615 83
imp 2455 2616
imp 2611 2617
+ 2520 0
= 2619 2520
imp 2620 83
all 2621
imp 2622 83
+ 2520 20
+ 2624 0
+ 2520 8
= 2625 2626
imp 2627 83
all 2628
imp 2629 83
imp 97 2630
imp 2623 2631
all 2632
s 1367
* 2634 297
+ 2635 0
= 2636 101
imp 2637 83
all 2638
imp 2639 83
+ 2635 20
+ 2641 0
= 2642 124
imp 2643 83
all 2644
imp 2645 83
imp 97 2646
imp 2640 2647
all 2648
all 2649
spec 133 303 625
spec 2650 303 2651
spec 2633 208 2652
spec 2618 295 2653
spec 86 303 625
mp 2606 2654 2655
mp 302 2656 625
mp 2569 2601 2657
mp 2548 2563 2658
+ 2488 0
= 2660 2489
imp 2661 83
all 2662
imp 2663 83
= 2540 2488
imp 2665 83
all 2666
imp 2667 83
= 2554 2503
imp 2669 83
all 2670
imp 2671 83
+ 2503 0
= 2673 8
imp 2674 83
all 2675
imp 2676 83
imp 2677 2558
imp 2672 2678
+ 2520 2364
+ 2680 0
= 2681 20
imp 2682 83
all 2683
imp 2684 83
= 2681 8
imp 2686 83
all 2687
imp 2688 83
imp 97 2689
imp 2685 2690
all 2691
spec 114 2561 625
spec 2692 306 2693
spec 2679 307 2694
* 298 148
+ 2696 0
= 2697 2488
imp 2698 83
all 2699
imp 2700 83
= 2540 2696
imp 2702 83
all 2703
imp 2704 83
* 1575 208
= 2554 2706
imp 2707 83
all 2708
imp 2709 83
+ 2706 0
= 2711 8
imp 2712 83
all 2713
imp 2714 83
imp 2715 2558
imp 2710 2716
* 295 9
spec 2692 2718 2693
spec 2717 306 2719
= 2561 2718
= 2539 0
imp 2722 2558
spec 99 2561 625
spec 2723 2718 2724
= 0 2696
mulS 295 8
law 2727
refl 2718
law 2729
subst 2726 2718 2561 2728 2730
mp 2721 2725 2731
mp 2705 2720 2732
= 1548 298
imp 2734 83
all 2735
imp 2736 83
= 1576 1575
imp 2738 83
all 2739
imp 2740 83
* 1575 8
= 2711 2742
imp 2743 83
all 2744
imp 2745 83
imp 662 2746
imp 2741 2747
= 2365 2364
imp 2749 83
all 2750
imp 2751 83
* 2364 20
+ 2753 0
* 2364 8
= 2754 2755
imp 2756 83
all 2757
imp 2758 83
imp 97 2759
imp 2752 2760
all 2761
+ 2634 0
= 2763 101
imp 2764 83
all 2765
imp 2766 83
* 2634 20
+ 2768 0
= 2769 137
imp 2770 83
all 2771
imp 2772 83
imp 97 2773
imp 2767 2774
all 2775
all 2776
spec 146 295 625
spec 2777 295 2778
spec 2762 9 2779
spec 2748 0 2780
spec 86 295 625
mp 2737 2781 2782
mp 166 2783 625
mp 2701 2733 2784
mp 2668 2695 2785
= 307 307
spec 2662 20 625
refl 307
law 2789
mp 2787 2788 2790
intro 2791
mp 2664 2786 2792
mp 2544 2659 2793
mp 2498 2538 2794
= 307 304
= 2489 0
imp 2797 2513
spec 99 307 625
spec 2798 304 2799
= 0 2480
refl 304
law 2802
subst 2801 304 297 625 2803
subst 2797 297 304 2804 625
mp 2796 2800 2805
mp 2494 2795 2806
mp 2486 2487 2807
intro 2808
imp 184 83
spec 293 0 625
spec 292 8 2811
mp 2810 2812 625
mp 166 2809 2813
intro 2814
dne 2815
intro 2816
intro 2817
intro 2818
gen 2819
gen 2820
gen 2821
gen 2822
gen 2823
gen 2824
mp 317 2478 2825
intro 2826
imp 489 83
spec 190 0 625
spec 189 8 2829
imp 110 83
imp 2831 397
spec 186 8 625
spec 2832 0 2833
mp 180 2834 625
mp 184 2830 2835
imp 340 110
spec 99 8 625
spec 2837 0 2838
subst 489 0 8 625 1804
mp 93 2839 2840
mp 97 625 2841
intro 2842
mp 2828 2836 2843
intro 2844
gen 2845
gen 2846
mp 294 2827 2847
intro 2848
= 231 116
imp 2850 83
imp 230 2851
imp 2852 83
imp 2853 83
all 2854
imp 2855 83
imp 2856 83
all 2857
imp 2858 83
imp 200 2859
spec 243 8 625
spec 2860 0 2861
spec 1734 0 1735
spec 91 0 625
mp 91 2863 2864
subst 171 1 0 625 1160
mp 171 625 2866
intro 2867
mp 1732 2865 2868
mp 200 2862 2869
imp 1840 83
imp 1715 171
imp 338 83
all 2873
imp 2874 83
imp 1714 2875
imp 2876 83
imp 2872 2877
imp 2878 83
imp 2879 83
all 2880
imp 2881 83
spec 2880 8 625
imp 261 2011
imp 338 1910
all 2885
imp 2021 1938
all 2887
all 2888
spec 272 101 625
spec 2889 20 2890
spec 2886 8 2891
spec 2884 0 2892
mp 235 2893 625
mp 268 2883 2894
intro 2895
mp 2882 625 2896
intro 2897
gen 2898
mp 237 625 2899
intro 2900
dne 2901
mp 2871 625 2902
intro 2903
gen 2904
mp 240 2870 2905
intro 2906
dne 2907
mp 285 625 2908
intro 2909
imp 171 1154
* 8 1
+ 2912 0
= 2913 20
imp 2914 83
imp 291 2915
imp 2916 83
imp 2917 83
all 2918
imp 2919 83
imp 200 2920
imp 2921 83
imp 2911 2922
imp 2923 83
spec 283 1 625
intro 1160
mp 2911 625 2926
imp 200 1732
spec 169 1 625
spec 2928 0 2929
mp 200 2930 625
subst 489 0 1 625 1804
mp 1015 2931 2932
intro 2933
dne 2934
intro 2935
mp 2921 2927 2936
intro 2937
mp 2924 2925 2938
intro 2939
mp 285 625 2940
intro 2941
mp 172 2910 2942
intro 2943
dne 2944
gen 2945
gen 2946
mp 287 2849 2947
intro 2948
spec 2928 20 2929
= 196 148
imp 2951 83
all 2952
imp 2953 83
imp 166 200
imp 2954 2955
spec 2216 173 2217
spec 2956 20 2957
spec 2220 0 2221
mp 91 2959 2864
mp 206 2958 2960
mp 230 625 625
intro 2962
intro 2963
mp 234 625 2964
intro 2965
dne 2966
mp 230 2961 2967
mp 251 2950 2968
refl 20
law 2970
subst 352 20 1 625 2971
mp 1779 2969 2972
intro 2973
dne 2974
intro 2975
mp 247 625 2976
spec 262 0 625
mp 235 2978 625
intro 2979
intro 2980
mp 265 2977 2981
intro 2982
intro 2983
gen 2984
gen 2985
gen 2986
gen 2987
mp 273 2949 2988
intro 2989
spec 201 0 625
mp 200 2991 625
imp 1834 83
all 2993
imp 2994 83
imp 1847 83
all 2996
imp 2997 83
subst 380 8 173 625 632
= 10 148
imp 3000 83
all 3001
imp 3002 83
+ 2291 8
= 3004 116
imp 3005 83
all 3006
imp 3007 83
imp 3008 83
imp 3003 3009
imp 3010 83
imp 3011 83
all 3012
spec 225 0 625
spec 224 20 3014
= 10 295
imp 3016 83
all 3017
imp 3018 83
+ 2302 0
= 3020 297
imp 3021 83
imp 3019 3022
imp 3023 83
imp 3024 83
all 3025
imp 3026 83
imp 3027 83
all 3028
imp 3029 83
= 10 298
imp 3031 83
all 3032
imp 3033 83
+ 303 0
= 3035 443
imp 3036 83
imp 3034 3037
imp 3038 83
imp 3039 83
all 3040
imp 3041 83
imp 3042 83
all 3043
imp 3044 83
spec 3043 0 625
= 149 208
imp 3047 83
all 3048
imp 3049 83
imp 3050 3006
imp 3051 83
spec 3025 8 625
mp 3050 625 625
mp 3005 3054 625
intro 3055
mp 3052 3053 3056
intro 3057
mp 3027 3046 3058
intro 3059
mp 3045 625 3060
intro 3061
gen 3062
mp 3007 625 3063
intro 3064
dne 3065
intro 3066
mp 3008 625 625
intro 3068
intro 3069
mp 3010 625 3070
intro 3071
dne 3072
mp 3008 3067 3073
intro 3074
mp 3003 625 625
intro 3076
intro 3077
mp 3010 625 3078
intro 3079
dne 3080
mp 3003 3075 3081
intro 3082
mp 3011 3083 625
mp 3030 625 3084
intro 3085
gen 3086
mp 3013 3015 3087
intro 3088
dne 3089
subst 2998 173 8 2999 3090
mp 2995 625 3091
intro 3092
gen 3093
mp 176 2992 3094
intro 3095
dne 3096
intro 3097
gen 3098
gen 3099
mp 244 2990 3100
intro 3101
= 214 148
imp 3103 83
all 3104
imp 3105 83
imp 3106 83
imp 212 3107
imp 3108 83
imp 3109 83
all 3110
imp 3111 83
imp 224 3112
all 3113
= 3004 1
imp 3115 83
all 3116
imp 3117 83
imp 3118 83
imp 3003 3119
imp 3120 83
imp 3121 83
all 3122
imp 3123 83
ind 224
+ 58 1
= 3126 1
imp 3127 83
all 3128
imp 3129 83
imp 3130 83
imp 206 3131
imp 3132 83
spec 3122 1 625
spec 206 0 625
mp 206 625 3135
* 173 1
+ 3137 1
= 3138 1
spec 3128 1 625
* 9 1
+ 3141 1
= 3142 0
mul0 173
law 3144
add0 3137
law 3146
subst 3143 3137 1 3145 3147
mp 3139 3140 3148
intro 3149
mp 3130 3136 3150
intro 3151
mp 3133 3134 3152
intro 3153
mp 3124 3125 3154
+ 306 8
= 3156 208
imp 3157 83
all 3158
imp 3159 83
imp 3160 83
imp 3019 3161
imp 3162 83
imp 3163 83
all 3164
imp 3165 83
mp 218 625 625
intro 3167
intro 3168
mp 220 625 3169
intro 3170
dne 3171
* 298 0
+ 3173 8
= 3174 295
imp 3175 83
all 3176
imp 3177 83
imp 3178 83
imp 3034 3179
imp 3180 83
imp 3181 83
all 3182
imp 3183 83
= 9 208
imp 3185 83
s 148
+ 3187 0
= 3188 295
imp 3189 83
all 3190
imp 3191 83
+ 306 148
= 3193 208
imp 3194 83
all 3195
imp 3196 83
imp 3197 83
imp 3192 3198
imp 3199 83
spec 3182 9 625
= 149 295
imp 3202 83
all 3203
imp 3204 83
imp 1037 83
s 208
+ 3207 0
= 3208 8
imp 3209 83
all 3210
imp 3211 83
imp 3206 3212
imp 662 3213
spec 190 9 625
spec 3214 208 3215
mp 3205 3216 625
mp 3186 3217 625
mp 3192 625 3218
+ 213 9
= 3220 148
spec 3195 0 625
+ 303 148
= 3223 0
s 214
+ 303 20
s 3226
= 3227 173
refl 3225
law 3229
subst 3228 214 20 625 3230
addS 213 8
law 3232
subst 3224 3225 148 3231 3233
mp 3221 3222 3234
intro 3235
mp 3197 3219 3236
intro 3237
mp 3200 3201 3238
intro 3239
mp 3184 625 3240
intro 3241
+ 306 1
= 3243 208
imp 3244 83
all 3245
imp 3246 83
imp 3247 83
imp 2211 3248
imp 3249 83
spec 3182 1 625
spec 206 101 625
mp 2211 625 3252
* 208 173
+ 3254 1
= 3255 148
spec 3245 173 625
+ 2718 1
= 3258 0
+ 213 208
= 2561 0
+ 64 0
+ 64 148
= 3262 3263
= 0 295
= 0 148
refl 9
law 3267
subst 3266 9 208 625 3268
refl 208
law 3270
subst 3265 208 9 3269 3271
+ 58 9
refl 3273
law 3274
subst 3264 9 208 3272 3275
subst 3261 3220 148 3234 3276
mulS 208 0
law 3278
add0 3254
law 3280
subst 3259 3254 3260 3279 3281
subst 3259 3260 148 3277 3282
mp 3256 3257 3283
intro 3284
mp 3247 3253 3285
intro 3286
mp 3250 3251 3287
intro 3288
mp 3184 625 3289
intro 3290
mp 3186 3242 3291
intro 3292
dne 3293
mp 3184 625 3294
intro 3295
gen 3296
mp 217 3172 3297
intro 3298
dne 3299
intro 3300
mp 212 625 625
intro 3302
intro 3303
mp 220 625 3304
intro 3305
dne 3306
mp 212 3301 3307
mp 3166 625 3308
intro 3309
gen 3310
mp 223 625 3311
intro 3312
dne 3313
intro 3314
gen 3315
mp 3114 3155 3316
gen 3317
mp 226 3102 3318
intro 3319
gen 2960
mp 207 3320 3321
intro 3322
spec 178 0 625
mp 172 3324 2934
intro 3325
gen 3326
mp 202 3323 3327
intro 3328
= 318 20
imp 3330 83
all 3331
imp 3332 83
imp 97 662
imp 3333 3334
spec 675 0 676
spec 3335 8 3336
imp 341 662
imp 110 3338
spec 190 8 625
spec 3339 0 3340
mp 97 3341 625
mp 167 3342 625
mp 166 3337 3343
mp 184 3344 625
mp 653 654 3345
intro 3346
dne 3347
intro 3348
intro 3349
gen 3350
gen 3351
mp 195 3329 3352
intro 3353
mp 172 3324 625
= 296 101
imp 3356 83
all 3357
imp 3358 83
spec 3357 0 625
+ 295 8
= 3361 0
= 0 122
refl 124
law 3364
subst 3363 124 20 625 3365
subst 352 20 124 3366 2971
= 3361 117
+ 54 1500
+ 101 173
+ 116 9
= 0 3371
= 3371 0
+ 101 196
+ 116 1038
= 3375 0
+ 54 102
+ 116 8
+ 54 3378
= 3379 196
= 117 1419
spec 18 101 625
spec 3381 0 3382
refl 3377
law 3384
subst 3380 102 1500 3383 3385
+ 116 196
+ 54 117
= 3387 3388
+ 297 11
+ 8 1290
= 3390 3391
all 3392
spec 37 101 625
spec 3393 54 3394
spec 3389 0 3395
subst 3376 3377 3369 3386 3396
= 3371 117
refl 3370
law 3399
subst 3398 173 196 1489 3400
subst 3373 3374 3369 3397 3401
subst 3372 3370 3369 3402 3400
+ 994 0
+ 54 116
+ 3405 8
= 3406 0
+ 3405 0
= 3408 3388
+ 1038 0
+ 54 11
= 3410 3411
all 3412
spec 26 54 625
spec 3413 101 3414
spec 3409 0 3415
subst 3407 3377 3369 3386 3416
= 3361 16
= 295 0
spec 3381 54 3382
= 0 553
= 553 0
+ 101 1
s 3423
+ 116 1
s 3425
= 3426 173
add0 101
law 3428
refl 3424
law 3430
subst 3427 3423 101 3429 3431
addS 101 1
law 3433
subst 3422 3424 208 3432 3434
refl 510
law 3436
subst 3421 510 208 3435 3437
subst 3419 510 994 3420 3438
refl 318
law 3440
subst 3418 208 994 3439 3441
subst 3362 3404 3369 3417 3442
subst 3362 3369 3370 3403 3443
subst 3368 173 8 2999 3444
subst 3362 124 20 3367 3445
mp 3330 3360 3446
intro 3447
mp 3359 625 3448
intro 3449
gen 3450
mp 176 3355 3451
intro 3452
dne 3453
mp 3333 625 3454
intro 3455
= 101 102
= 0 3423
+ 20 1
add0 20
law 3460
refl 3459
law 3462
subst 3458 3459 20 3461 3463
subst 3457 1 0 2932 3464
subst 1129 28 8 625 3465
mp 40 625 3466
intro 3467
dne 3468
mp 3333 625 3469
intro 3470
mp 172 3456 3471
intro 3472
dne 3473
mp 3333 625 3474
intro 3475
gen 3476
mp 96 625 3477
intro 3478
dne 3479
intro 3480
intro 3481
gen 3482
gen 3483
mp 191 3354 3484
intro 3485
imp 166 83
= 11 148
imp 3488 83
all 3489
imp 3490 83
imp 3487 3491
all 3492
imp 186 3493
all 3494
imp 91 83
= 11 1
imp 3497 83
all 3498
imp 3499 83
imp 3496 3500
all 3501
ind 186
mp 91 625 2864
intro 3504
dne 3505
intro 3506
gen 3507
mp 3502 3503 3508
= 28 208
imp 3510 83
all 3511
imp 3512 83
= 11 295
imp 3514 83
all 3515
imp 3516 83
spec 155 0 625
spec 154 20 3518
= 117 8
imp 3520 83
all 3521
imp 3522 83
imp 3523 83
imp 3524 1224
spec 3525 0 625
imp 3523 2239
spec 155 20 625
spec 3527 0 3528
mp 110 3529 625
subst 672 173 8 2999 3530
mp 3333 625 3531
intro 3532
mp 2831 3526 3533
mp 397 3519 3534
subst 3517 173 8 2999 3535
mp 3513 625 3536
intro 3537
gen 3538
mp 176 3355 3539
intro 3540
dne 3541
mp 3491 625 3542
intro 3543
= 11 208
imp 3545 83
all 3546
imp 3547 83
spec 91 9 625
subst 3548 1 0 2932 3549
mp 3491 625 3550
intro 3551
mp 172 3544 3552
intro 3553
dne 3554
intro 3555
gen 3556
intro 3557
gen 3558
mp 3495 3509 3559
mp 187 3486 3560
intro 3561
= 173 1
imp 3563 83
= 9 173
imp 3565 83
all 3566
imp 3567 83
imp 3564 3568
imp 178 3569
all 3570
imp 1154 83
= 1 173
imp 3573 83
all 3574
imp 3575 83
imp 3572 3576
ind 178
mp 1154 625 1160
intro 3579
dne 3580
intro 3581
mp 3577 3578 3582
= 173 173
spec 3566 0 625
refl 173
law 3586
mp 3584 3585 3587
intro 3588
intro 3589
intro 3590
gen 3591
mp 3571 3583 3592
mp 179 3562 3593
intro 3594
mp 166 3337 625
spec 99 0 625
spec 98 8 3597
subst 380 8 0 625 632
mp 489 3598 3599
mp 184 3596 3600
mp 653 654 3601
intro 3602
intro 3603
gen 3604
gen 3605
mp 170 3595 3606
intro 3607
nz 0
law 3609
+ 8 173
= 3611 878
+ 0 9
= 3613 2
= 9 1
imp 3614 3615
+ 0 148
= 3617 16
= 148 8
imp 3618 3619
all 3620
spec 49 173 625
spec 3621 1 3622
spec 3616 8 3623
+ 20 9
= 3625 0
+ 148 8
= 3627 0
= 0 3459
refl 878
law 3630
subst 3629 878 8 880 3631
subst 3628 8 878 3632 625
+ 54 16
= 0 3627
+ 1039 8
= 3636 0
+ 54 21
= 3638 196
spec 1188 0 1189
refl 3411
law 3641
subst 3639 11 16 3640 3642
+ 1039 0
+ 54 28
= 3644 3645
spec 3413 8 3414
spec 3646 0 3647
subst 3637 3411 3634 3643 3648
= 3627 16
s 3459
= 3651 173
refl 1476
law 3653
subst 3652 878 8 880 3654
addS 8 1
law 3656
subst 688 1476 9 3655 3657
subst 687 463 9 3658 924
subst 1037 463 1038 1190 3659
refl 10
law 3661
subst 3650 9 1038 3660 3662
subst 3628 3410 3634 3649 3663
subst 3635 10 3634 3664 3662
+ 8 196
+ 20 1038
= 3667 0
+ 20 196
= 3669 3645
+ 101 11
+ 8 102
= 3671 3672
all 3673
spec 37 8 625
spec 3674 54 3675
spec 3670 0 3676
subst 3668 3411 3634 3643 3677
= 3625 28
refl 3611
law 3680
subst 3679 173 196 1489 3681
subst 3626 3666 3634 3678 3682
subst 3626 3634 10 3665 3683
subst 3626 10 878 3633 3684
mp 3612 3624 3685
mp 3563 3610 3686
mp 83 625 3687
intro 3688
gen 3689
mp 159 625 3690
intro 3691
dne 3692
intro 3693
gen 3694
mp 162 3608 3695
intro 3696
spec 2273 0 625
+ 208 8
= 3699 173
= 0 124
refl 28
law 3702
subst 3701 28 8 625 3703
subst 380 8 28 3704 632
= 3699 0
+ 54 45
s 28
s 124
= 0 3709
= 3709 0
+ 45 54
+ 8 101
+ 3713 54
= 3714 0
+ 0 1039
= 3666 3411
spec 37 0 625
spec 36 54 3718
spec 3717 20 3719
+ 0 467
+ 8 510
= 3722 11
= 102 1500
spec 18 20 625
spec 3724 54 3725
refl 3721
law 3727
subst 3723 467 1039 3726 3728
+ 3713 0
= 3730 3672
spec 26 0 625
spec 25 20 3732
spec 3731 54 3733
subst 3715 3721 3716 3729 3734
subst 3715 3716 3707 3720 3735
s 45
= 0 3714
+ 45 1
s 3739
+ 3713 1
s 3741
= 3742 173
add0 45
law 3744
refl 3740
law 3746
subst 3743 3739 45 3745 3747
addS 45 1
law 3749
subst 3715 3740 3737 3748 3750
refl 3712
law 3752
subst 3738 3712 3737 3751 3753
= 3709 173
spec 3724 0 3725
refl 3708
law 3757
subst 3755 28 45 3756 3758
subst 3711 3737 3712 3754 3759
subst 3711 3712 3707 3736 3760
subst 3710 3708 3707 3761 3758
+ 994 8
= 3763 0
+ 54 124
= 3765 196
refl 3645
law 3767
subst 3766 28 45 3756 3768
= 3404 3377
spec 3413 20 3414
spec 3770 0 3771
subst 3764 3645 3707 3769 3772
= 3699 16
= 208 0
= 0 510
= 510 0
= 3424 173
refl 3651
law 3779
subst 3778 3459 20 3461 3780
addS 20 1
law 3782
subst 3777 3651 148 3781 3783
refl 467
law 3785
subst 3776 467 148 3784 3786
subst 3775 467 1039 3726 3787
refl 149
law 3789
subst 3774 148 1039 3788 3790
subst 3706 3644 3707 3773 3791
subst 3706 3707 3708 3762 3792
subst 3700 28 8 3705 3793
mp 150 3698 3794
intro 3795
mp 2275 625 3796
intro 3797
gen 3798
mp 96 625 3799
intro 3800
dne 3801
intro 3802
gen 3803
gen 3804
mp 156 3697 3805
intro 3806
* 297 101
+ 3808 0
= 3809 135
imp 3810 83
all 3811
imp 3812 83
* 443 116
+ 3814 0
= 3815 3808
imp 3816 83
all 3817
imp 3818 83
* 8 101
+ 3820 1525
+ 3808 3821
= 3822 135
spec 3817 3821 625
* 20 116
+ 3825 64
+ 3814 3826
= 3827 1968
+ 297 8
+ 443 20
= 0 3830
refl 3829
law 3832
subst 3831 3829 116 625 3833
subst 1911 116 3829 3834 2399
* 3830 8
+ 3825 3836
+ 3814 3837
* 3830 0
= 3838 3839
= 0 3378
refl 102
law 3842
subst 3841 102 20 625 3843
subst 352 20 102 3844 2971
= 3838 0
* 101 297
+ 3820 3847
+ 1263 3848
+ 64 3849
* 3829 102
* 3830 3378
= 0 3852
= 3852 0
+ 8 297
* 3855 1500
+ 20 443
+ 8 116
* 3857 3858
= 3859 0
+ 64 3820
+ 1263 3847
+ 3861 3862
* 8 20
+ 3864 3825
* 116 443
+ 1271 3866
+ 3865 3867
= 3868 0
+ 3820 3862
+ 64 3870
+ 3825 3867
+ 3864 3872
+ 3864 0
= 3873 3874
+ 3825 1311
+ 3825 0
+ 1271 3877
= 3876 3878
+ 3847 11
+ 3847 0
+ 8 3881
= 3880 3882
all 3883
spec 37 3820 625
spec 3884 1263 3885
spec 3879 3847 3886
refl 3871
law 3888
subst 3875 3870 3849 3887 3889
+ 3865 0
+ 3864 3877
= 3891 3892
* 20 101
+ 3894 8
+ 3895 0
+ 3894 11
= 3896 3897
all 3898
spec 26 64 625
spec 3899 3820 3900
spec 3893 3862 3901
subst 3869 3871 3850 3890 3902
* 8 1500
* 297 1500
+ 3904 3905
* 20 3858
* 443 3858
+ 3907 3908
= 3909 0
+ 3861 3905
+ 3865 3908
= 3912 3891
= 3908 0
+ 450 3808
+ 1239 3814
= 3916 0
+ 1263 3808
+ 1271 3814
= 3919 1311
spec 1323 101 1324
refl 3918
law 3922
subst 3920 3808 3847 3921 3923
+ 0 3814
= 3916 3925
refl 3915
law 3927
subst 3926 450 1263 1325 3928
subst 3917 3918 3862 3924 3929
* 443 11
+ 1239 448
= 3931 3932
* 1236 11
+ 1237 1313
= 3934 3935
all 3936
spec 74 297 625
spec 3937 0 3938
spec 3933 101 3939
subst 3914 3915 3862 3930 3940
refl 3911
law 3942
subst 3913 3905 3862 3941 3943
+ 0 3908
= 3909 3945
= 3907 0
+ 59 3820
+ 69 3825
+ 0 3825
= 3949 3950
= 70 1963
spec 66 8 625
spec 3952 0 3953
refl 3948
law 3955
subst 3951 59 64 3954 3956
* 101 11
+ 137 354
= 3958 3959
all 3960
spec 74 8 625
spec 3961 0 3962
spec 72 101 3963
subst 3947 3948 3861 3957 3964
refl 3906
law 3966
subst 3946 3904 3861 3965 3967
subst 3910 3911 3863 3944 3968
* 3857 0
+ 70 448
= 3970 3971
* 124 0
+ 354 59
= 3973 3974
all 3975
spec 80 8 625
spec 3976 297 3977
spec 3972 1500 3978
subst 3860 3906 3863 3969 3979
subst 3860 3863 3850 3903 3980
* 3855 102
* 3857 3378
= 3983 3970
refl 3982
law 3985
subst 3984 102 1500 3383 3986
* 0 3378
= 3852 3988
+ 0 443
= 1393 3990
spec 18 297 625
spec 3991 8 3992
refl 3851
law 3994
subst 3989 3829 3855 3993 3995
subst 3854 3982 3856 3987 3996
subst 3854 3856 3850 3981 3997
subst 3853 3851 3850 3998 3995
+ 1263 3820
+ 64 4000
+ 3847 4001
+ 1271 3825
+ 3864 4003
+ 3866 4004
= 4005 0
+ 3847 4000
+ 64 4007
+ 3866 4003
+ 3864 4009
= 4010 3874
= 4009 0
+ 3847 3820
+ 1263 4013
+ 3866 3825
+ 1271 4015
= 4016 1311
+ 3866 0
+ 0 3866
= 4018 4019
spec 18 3847 625
spec 4020 3820 4021
refl 4014
law 4023
subst 4017 4013 3848 4022 4024
+ 3866 1311
+ 1271 4018
= 4026 4027
* 297 1236
+ 4029 11
+ 4029 0
+ 8 4031
= 4030 4032
all 4033
spec 37 3847 625
spec 4034 1263 4035
spec 4028 3820 4036
subst 4012 4014 3849 4025 4037
refl 4008
law 4039
subst 4011 4007 3849 4038 4040
+ 3866 3874
+ 3864 4018
= 4042 4043
spec 4034 64 4035
spec 4044 4000 4045
subst 4006 4008 3850 4041 4046
* 3829 0
+ 3820 4048
+ 3847 4049
+ 3866 3837
= 4051 4018
= 3837 0
+ 64 1263
+ 3820 4054
+ 3864 1271
+ 3825 4056
= 4057 0
+ 3820 1263
+ 64 4059
+ 3825 1271
+ 3864 4061
= 4062 3874
= 3877 3950
spec 18 3820 625
spec 4064 1263 4065
refl 4060
law 4067
subst 4063 4059 4000 4066 4068
+ 3825 3874
= 4070 3892
spec 3884 64 3885
spec 4071 1263 4072
subst 4058 4060 4001 4069 4073
= 3837 3877
= 3836 0
* 3855 0
* 3857 8
= 4078 0
+ 59 450
+ 69 1239
= 4081 0
+ 64 450
+ 3864 1239
= 4084 3874
refl 4083
law 4086
subst 4085 450 1263 1325 4087
+ 0 1239
= 4081 4089
refl 4080
law 4091
subst 4090 59 64 3954 4092
subst 4082 4083 4054 4088 4093
spec 3972 0 3978
subst 4079 4080 4054 4094 4095
= 3836 64
refl 4048
law 4098
subst 4097 3829 3855 3993 4099
subst 4076 4077 4054 4096 4100
refl 4049
law 4102
subst 4075 4048 4054 4101 4103
subst 4053 4055 4001 4074 4104
refl 4050
law 4106
subst 4052 4049 4001 4105 4107
+ 0 3837
= 3838 4109
+ 3808 4049
refl 4111
law 4112
subst 4110 3808 3847 3921 4113
subst 3846 4050 4002 4108 4114
subst 3846 4002 3850 4047 4115
subst 3846 3850 3851 3999 4116
subst 3840 102 20 3845 4117
subst 3828 3829 116 3835 4118
mp 3823 3824 4119
intro 4120
mp 3819 625 4121
intro 4122
gen 4123
mp 105 625 4124
intro 4125
dne 4126
mp 3813 625 4127
intro 4128
gen 4129
mp 120 625 4130
intro 4131
dne 4132
intro 4133
intro 4134
gen 4135
gen 4136
gen 4137
gen 4138
mp 147 3807 4139
intro 4140
+ 297 101
+ 4142 0
= 4143 122
imp 4144 83
all 4145
imp 4146 83
+ 443 116
+ 4148 0
= 4149 4142
imp 4150 83
all 4151
imp 4152 83
+ 4142 11
= 4154 122
spec 4151 11 625
+ 4148 21
= 4157 1500
+ 3830 0
= 4157 4159
= 4157 0
+ 101 297
+ 8 4162
+ 0 4163
+ 3829 102
+ 3830 3378
= 0 4166
= 4166 0
+ 3855 1500
+ 3857 3858
= 4170 0
+ 0 4162
+ 8 4172
spec 3674 0 3675
spec 35 4162 4174
+ 297 1500
+ 8 4176
+ 443 3858
+ 20 4178
= 4179 28
= 4178 0
+ 0 4142
+ 8 4148
= 4183 11
spec 3991 101 3992
refl 4182
law 4186
subst 4184 4142 4162 4185 4187
+ 1236 11
+ 8 1343
= 4189 4190
all 4191
spec 37 297 625
spec 4192 0 4193
spec 1395 101 4194
subst 4181 4182 4172 4188 4195
refl 4177
law 4197
subst 4180 4176 4172 4196 4198
+ 3857 0
+ 20 1393
= 4200 4201
+ 124 0
= 4203 3671
all 4204
spec 26 8 625
spec 4205 297 4206
spec 4202 1500 4207
subst 4171 4177 4173 4199 4208
subst 4171 4173 4164 4175 4209
+ 3855 102
+ 3857 3378
= 4212 4200
refl 4211
law 4214
subst 4213 102 1500 3383 4215
+ 0 3378
= 4166 4217
refl 4165
law 4219
subst 4218 3829 3855 3993 4220
subst 4168 4211 4169 4216 4221
subst 4168 4169 4164 4210 4222
subst 4167 4165 4164 4223 4220
+ 4162 16
+ 116 443
+ 4226 1494
= 4227 0
+ 0 3855
+ 101 4229
+ 8 3857
+ 116 4231
= 4232 0
+ 101 3855
+ 0 4234
+ 116 3857
+ 8 4236
= 4237 11
+ 116 28
+ 20 117
= 4239 4240
spec 3393 8 3394
spec 4241 297 4242
refl 4235
law 4244
subst 4238 4234 4163 4243 4245
+ 116 11
+ 8 117
= 4247 4248
spec 3393 0 3394
spec 4249 3855 4250
subst 4233 4235 4164 4246 4251
+ 297 16
+ 101 4253
+ 443 1494
+ 116 4255
= 4256 117
= 4255 0
+ 0 3829
+ 8 3830
= 4260 11
refl 4259
law 4262
subst 4261 3829 3855 3993 4263
spec 1395 8 4194
subst 4258 4259 4229 4264 4265
refl 4254
law 4267
subst 4257 4253 4229 4266 4268
+ 4226 0
+ 116 1393
= 4270 4271
+ 3829 0
= 4273 3390
all 4274
spec 26 101 625
spec 4275 297 4276
spec 4272 16 4277
subst 4228 4254 4230 4269 4278
subst 4228 4230 4164 4252 4279
+ 4162 11
+ 4226 21
= 4282 4270
refl 4281
law 4284
subst 4283 11 16 3640 4285
+ 0 21
= 4157 4287
refl 4154
law 4289
subst 4288 4142 4162 4185 4290
subst 4161 4281 4225 4286 4291
subst 4161 4225 4164 4280 4292
subst 4161 4164 4165 4224 4293
subst 4160 102 20 3845 4294
subst 4158 3829 116 3835 4295
mp 4155 4156 4296
intro 4297
mp 4153 625 4298
intro 4299
gen 4300
mp 105 625 4301
intro 4302
dne 4303
mp 4147 625 4304
intro 4305
gen 4306
mp 120 625 4307
intro 4308
dne 4309
intro 4310
intro 4311
gen 4312
gen 4313
gen 4314
gen 4315
mp 134 4141 4316
intro 4317
= 117 20
imp 4319 83
all 4320
imp 4321 83
= 4247 20
spec 2257 11 625
+ 297 21
= 4325 0
= 4325 16
+ 297 20
= 0 4328
refl 3378
law 4330
subst 4329 3378 101 625 4331
refl 101
law 4333
subst 608 101 3378 4332 4334
+ 0 3858
+ 3378 0
+ 4328 8
= 0 4338
= 4338 0
+ 3858 0
+ 20 297
+ 4342 8
= 4343 0
+ 8 1419
spec 35 116 4174
+ 20 3829
= 4347 28
spec 1292 0 1293
refl 4248
law 4350
subst 4348 117 1419 4349 4351
+ 4342 0
+ 20 1290
= 4353 4354
spec 4205 116 4206
spec 4355 0 4356
subst 4344 4248 4345 4352 4357
subst 4344 4345 4336 4346 4358
= 4338 16
spec 1292 8 1293
refl 4337
law 4362
subst 4360 3378 3858 4361 4363
subst 4340 4341 4336 4359 4364
subst 4339 4337 4336 4365 4363
+ 116 16
+ 297 1494
= 4368 0
+ 8 4328
= 4370 11
refl 4217
law 4372
subst 4371 3378 3858 4361 4373
spec 1396 0 1397
spec 3392 8 4375
subst 4369 4217 4336 4374 4376
= 4325 1290
refl 4247
law 4379
subst 4378 11 16 3640 4380
subst 4326 4367 4336 4377 4381
subst 4326 4336 4337 4366 4382
subst 4327 3378 101 4335 4383
subst 4326 102 20 3845 4384
mp 4323 4324 4385
intro 4386
mp 2259 625 4387
intro 4388
gen 4389
mp 105 625 4390
intro 4391
dne 4392
mp 4322 625 4393
intro 4394
gen 4395
mp 105 625 4396
intro 4397
dne 4398
intro 4399
intro 4400
gen 4401
gen 4402
gen 4403
mp 115 4318 4404
intro 4405
= 878 0
spec 95 1 625
= 3459 0
subst 4409 8 0 625 880
mp 4407 4408 4410
intro 4411
intro 4412
gen 4413
gen 4414
mp 100 4406 4415
intro 4416
spec 89 0 625
mp 6 4418 1454
intro 4419
gen 4420
mp 92 4417 4421
intro 4422
spec 84 1 625
mp 3 4424 1479
intro 4425
gen 4426
mp 87 4423 4427
intro 4428
* 426 8
= 4430 0
* 0 21
* 8 426
= 4433 0
+ 1963 64
+ 3820 3864
= 4436 0
+ 70 64
+ 137 3864
= 4439 1252
spec 66 0 625
spec 65 8 4441
refl 4438
law 4443
subst 4440 64 59 4442 4444
+ 0 3864
= 4436 4446
spec 65 20 4441
refl 4435
law 4449
subst 4447 1963 70 4448 4450
subst 4437 4438 77 4445 4451
* 8 102
+ 3820 59
= 4453 4454
spec 74 0 625
spec 73 20 4456
spec 4455 8 4457
subst 4434 4435 77 4452 4458
* 426 0
* 0 426
= 4460 4461
spec 66 21 625
spec 4462 0 4463
subst 4431 4432 77 4459 4464
gen 4465
gen 4466
gen 4467
mp 81 4429 4468
intro 4469
* 20 3611
* 20 173
+ 69 4472
= 4471 4473
imp 72 4474
all 4475
* 8 2
+ 59 2912
= 4477 4478
ind 72
* 20 878
= 4481 0
= 69 0
+ 59 1
+ 69 1
= 4485 231
* 20 1
= 0 4487
mul0 8
law 4489
refl 2912
law 4491
subst 4488 2912 1 4490 4492
refl 4484
law 4494
subst 4486 1 2912 4493 4495
= 0 4485
add0 59
law 4498
subst 4497 4484 59 4499 4495
subst 4483 4484 4478 4496 4500
= 4481 70
refl 4477
law 4503
subst 4502 2 0 1479 4504
subst 4482 59 4478 4501 4505
mp 4479 4480 4506
* 101 3625
= 4508 0
* 20 12
s 21
* 101 4511
= 4512 0
+ 68 20
* 101 21
+ 4515 101
= 4516 0
+ 71 20
+ 256 137
+ 4519 101
= 4520 0
+ 70 20
+ 69 4522
+ 137 101
+ 256 4524
= 4525 257
* 101 9
= 0 4527
mulS 20 0
law 4529
refl 4472
law 4531
subst 4528 4472 4522 4530 4532
refl 4523
law 4534
subst 4526 4522 4472 4533 4535
+ 4519 0
+ 256 1252
= 4537 4538
+ 2093 0
+ 323 11
= 4540 4541
all 4542
spec 26 69 625
spec 4543 70 4544
spec 4539 20 4545
subst 4521 4523 4473 4536 4546
= 4516 1500
refl 4514
law 4549
subst 4548 68 71 625 4550
subst 4517 4518 4473 4547 4551
mulS 20 11
law 4553
subst 4513 4514 4473 4552 4554
= 4508 354
addS 8 0
law 4557
refl 4471
law 4559
subst 4556 3611 12 4558 4560
subst 4509 4510 4473 4555 4561
intro 4562
gen 4563
mp 4476 4507 4564
gen 4565
gen 4566
mp 75 4470 4567
intro 4568
* 8 173
* 173 8
= 4570 4571
imp 65 4572
all 4573
= 1186 51
ind 65
= 2912 0
= 0 691
refl 51
law 4579
subst 4578 51 1 892 4580
mul0 0
law 4582
subst 4577 1 51 4581 4583
mp 4575 4576 4584
* 20 9
= 4586 0
+ 59 8
+ 69 20
= 4589 0
+ 64 8
* 9 20
= 0 4592
spec 62 0 625
spec 61 8 4594
refl 4571
law 4596
subst 4593 4571 4591 4595 4597
= 4589 45
refl 4588
law 4600
subst 4599 59 64 625 4601
subst 4590 4591 4571 4598 4602
mulS 8 0
law 4604
subst 4587 4588 4571 4603 4605
intro 4606
gen 4607
mp 4574 4585 4608
gen 4609
mp 67 4569 4610
intro 4611
* 9 173
+ 4570 173
= 4613 4614
imp 61 4615
all 4616
+ 1186 1
= 3137 4618
ind 61
= 3141 0
+ 2912 1
= 0 4622
add0 1186
law 4624
refl 4618
law 4626
subst 4623 4618 1186 4625 4627
= 0 2912
refl 1186
law 4630
subst 4629 1186 1 4583 4631
subst 1015 1186 4618 4628 4632
subst 4621 1 4618 4633 3145
mp 4619 4620 4634
* 148 9
= 4636 0
+ 2288 148
= 4638 0
+ 60 9
+ 69 8
+ 4641 148
= 4642 0
+ 60 8
s 4644
+ 4641 20
s 4646
= 4647 0
+ 4588 0
s 4649
+ 4589 8
s 4651
= 4652 0
+ 4588 173
+ 4589 9
= 4655 3613
= 0 4586
refl 4570
law 4658
subst 4657 4570 4588 4605 4659
refl 4654
law 4661
subst 4656 4588 4570 4660 4662
= 0 4655
addS 4588 0
law 4665
subst 4664 4654 4650 4666 4662
subst 4653 4654 4614 4663 4667
= 4647 173
+ 4641 0
+ 231 8
= 4670 4671
+ 2042 0
+ 257 8
= 4673 4674
all 4675
spec 32 59 625
spec 4676 0 4677
spec 4672 8 4678
refl 4645
law 4680
subst 4669 4644 4649 4679 4681
subst 4648 4650 4614 4668 4682
addS 60 8
law 4684
subst 4643 4645 4614 4683 4685
= 4638 3617
subst 4687 58 60 625 3275
subst 4639 4640 4614 4686 4688
mulS 9 0
law 4690
subst 4637 3273 4614 4689 4691
intro 4692
gen 4693
mp 4617 4635 4694
gen 4695
mp 63 4612 4696
intro 4697
* 54 173
= 4699 173
imp 56 4700
all 4701
* 54 1
= 4703 1
ind 56
mul0 54
law 4706
mp 4704 4705 4707
* 54 9
= 4709 0
= 685 0
s 787
s 689
= 4713 0
s 55
s 684
= 4716 173
refl 4715
law 4718
subst 4717 55 0 625 4719
= 4713 173
add0 55
law 4722
refl 4712
law 4724
subst 4721 787 55 4723 4725
subst 4714 4715 173 4720 4726
addS 55 1
law 4728
subst 4711 4712 173 4727 4729
mulS 54 0
law 4731
subst 4710 790 173 4730 4732
intro 4733
gen 4734
mp 4702 4708 4735
mp 57 4698 4736
intro 4737
* 1 173
= 4739 1
imp 52 4740
all 4741
* 1 1
= 4743 1
ind 52
mul0 1
law 4746
mp 4744 4745 4747
* 1 9
= 4749 0
= 926 0
add0 51
law 4752
subst 4751 51 1 625 4753
mulS 1 0
law 4755
subst 4750 979 1 4754 4756
intro 4757
gen 4758
mp 4742 4748 4759
mp 53 4738 4760
intro 4761
= 102 28
imp 4763 1534
= 117 11
imp 4765 860
all 4766
spec 43 20 625
spec 4767 8 4768
spec 4764 0 4769
= 124 0
= 3713 0
spec 17 8 1471
subst 4772 16 11 4773 625
subst 4771 45 11 4774 3756
mp 39 4770 4775
intro 4776
gen 4777
gen 4778
gen 4779
mp 50 4762 4780
intro 4781
+ 20 173
= 4783 3611
imp 4784 40
imp 41 4785
all 4786
= 878 2
imp 4788 93
ind 41
subst 4409 2 0 1479 625
subst 340 878 0 4791 3632
intro 4792
mp 4789 4790 4793
= 3708 12
inj 28 11
law 4796
+ 101 9
= 4798 0
subst 4799 3611 12 4558 625
= 0 4798
addS 20 0
law 4802
refl 4783
law 4804
subst 4801 4783 3708 4803 4805
subst 3711 4783 12 4800 4806
mp 4795 4797 4807
mp 39 625 4808
intro 4809
intro 4810
gen 4811
mp 4787 4794 4812
gen 4813
gen 4814
mp 44 4782 4815
intro 4816
+ 101 21
= 4818 0
+ 426 8
= 4820 0
+ 1494 0
+ 1495 0
+ 20 102
= 4823 4824
spec 4205 20 4206
spec 4825 0 4826
= 4820 16
spec 3724 8 3725
refl 22
law 4830
subst 4828 21 1494 4829 4831
subst 4821 4822 34 4827 4832
= 0 4820
+ 426 0
+ 101 28
= 4835 4836
= 4337 4247
all 4838
spec 26 20 625
spec 4839 8 4840
spec 4837 0 4841
subst 4834 22 23 4842 4831
subst 4819 22 34 4833 4843
gen 4844
gen 4845
gen 4846
mp 38 4817 4847
intro 4848
+ 20 16
+ 124 20
= 0 4851
spec 4839 0 4840
spec 4204 8 4853
refl 29
law 4855
subst 4852 29 4850 4854 4856
= 4818 102
refl 23
law 4859
subst 4858 11 16 3640 4860
subst 4819 4850 29 4857 4861
subst 4821 23 29 4862 4842
gen 4863
gen 4864
gen 4865
mp 33 4849 4866
intro 4867
+ 21 173
+ 20 3611
= 4869 4870
imp 24 4871
all 4872
+ 11 1
+ 8 2
= 4874 4875
ind 24
+ 21 1
= 4878 0
= 21 28
= 0 878
refl 2
law 4882
subst 4881 2 0 1479 4883
refl 11
law 4885
subst 4880 0 2 4884 4886
add0 11
law 4888
subst 4879 11 4875 4887 4889
mp 4876 4877 4890
+ 426 9
= 4892 0
s 22
s 4820
= 4895 0
s 23
s 4818
= 4898 0
+ 20 12
+ 101 4511
= 4901 102
= 0 3625
subst 4903 3611 12 4558 3681
refl 4900
law 4905
subst 4902 12 3611 4904 4906
= 0 4901
addS 20 11
law 4909
subst 4908 4900 4897 4910 4906
subst 4899 4900 4870 4907 4911
= 4895 173
refl 4894
law 4914
subst 4913 22 23 625 4915
subst 4896 4897 4870 4912 4916
addS 21 0
law 4918
subst 4893 4894 4870 4917 4919
intro 4920
gen 4921
mp 4873 4891 4922
gen 4923
gen 4924
mp 27 4868 4925
intro 4926
+ 173 8
= 3611 4928
imp 17 4929
all 4930
= 2 5
ind 17
= 0 872
refl 5
law 4935
subst 4934 5 0 1454 4936
subst 4407 0 5 4937 1479
mp 4932 4933 4938
= 4511 0
s 16
+ 9 20
= 0 4942
spec 14 0 625
spec 13 8 4944
refl 4928
law 4946
subst 4943 4928 4941 4945 4947
= 4511 173
refl 12
law 4950
subst 4949 11 16 625 4951
subst 4940 4941 4928 4948 4952
subst 3626 12 4928 4953 4558
intro 4954
gen 4955
mp 4931 4939 4956
gen 4957
mp 19 4927 4958
intro 4959
+ 9 173
s 3611
= 4961 4962
imp 13 4963
all 4964
+ 173 1
= 4966 1475
ind 13
= 679 0
subst 3565 0 2 4884 3587
add0 173
law 4971
subst 4969 173 1475 4970 4972
mp 4967 4968 4973
+ 148 9
= 4975 0
s 10
s 3627
= 4978 0
s 12
s 4511
= 4981 173
refl 4980
law 4983
subst 4982 12 3611 4904 4984
= 4978 173
refl 4977
law 4987
subst 4986 10 12 625 4988
subst 4979 4980 4962 4985 4989
addS 9 0
law 4991
subst 4976 4977 4962 4990 4992
intro 4993
gen 4994
mp 4965 4974 4995
gen 4996
mp 15 4960 4997
intro 4998
+ 1 173
= 5000 173
imp 6 5001
all 5002
ind 6
add0 1
law 5005
mp 698 5004 5006
+ 1 9
= 5008 0
s 5
s 872
= 5011 173
refl 5010
law 5013
subst 5012 5 0 625 5014
addS 1 0
law 5016
subst 5009 5010 173 5015 5017
intro 5018
gen 5019
mp 5003 5007 5020
mp 7 4999 5021
intro 5022
gen 1479
mp 4 5023 5024"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((n0 + (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (n0 + (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((n0 + (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = n0)))) :=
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
