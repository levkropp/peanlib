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
  peanis_table% "v n2
z
s 1
+ 0 2
= 3 1
v n1
= 5 1
imp 4 6
v n0
+ 2 8
v n3
+ 10 2
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 0
+ 17 8
= 18 11
imp 19 13
all 20
imp 21 13
* 11 8
+ 23 0
= 24 1
imp 25 13
all 26
imp 27 13
imp 28 13
imp 22 29
imp 30 13
imp 16 31
imp 32 13
imp 7 33
imp 34 13
+ 3 2
= 36 1
= 8 1
imp 37 38
+ 11 2
= 9 40
imp 41 13
all 42
imp 43 13
s 5
+ 45 8
= 46 40
imp 47 13
all 48
imp 49 13
* 40 8
+ 51 5
= 52 1
imp 53 13
all 54
imp 55 13
imp 56 13
imp 50 57
imp 58 13
imp 44 59
imp 60 13
imp 39 61
imp 62 13
= 5 8
imp 63 64
imp 35 65
all 66
all 67
all 68"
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
imp 166 83
imp 402 184
all 403
all 404
+ 101 20
= 406 11
imp 340 407
imp 339 408
all 409
all 410
all 411
all 412
= 173 196
all 414
* 1 20
+ 416 0
= 8 417
imp 93 418
all 419
all 420
all 421
v n6
+ 423 297
= 424 20
+ 116 101
= 426 8
* 423 0
+ 428 116
* 297 0
+ 430 101
+ 429 431
= 432 382
imp 427 433
imp 425 434
all 435
all 436
all 437
all 438
all 439
all 440
all 441
= 28 1
imp 443 83
all 444
imp 445 83
= 11 1
imp 447 83
all 448
imp 449 83
imp 397 340
imp 110 451
hyp
spec 194 8 453
spec 452 0 454
imp 291 83
spec 404 0 453
spec 403 8 457
+ 1 20
s 459
+ 460 0
= 461 459
imp 462 83
all 463
imp 464 83
+ 1 8
spec 161 466 453
+ 20 9
+ 468 0
= 469 459
imp 470 83
all 471
imp 472 83
= 461 468
imp 474 83
all 475
imp 476 83
+ 1 101
s 478
+ 479 0
+ 101 148
= 480 481
imp 482 83
all 483
imp 484 83
+ 481 0
= 486 8
imp 487 83
all 488
imp 489 83
= 480 8
imp 491 83
all 492
imp 493 83
imp 490 494
imp 485 495
+ 1 116
s 497
+ 498 0
= 499 20
imp 500 83
all 501
imp 502 83
= 499 8
imp 504 83
all 505
imp 506 83
imp 97 507
imp 503 508
all 509
+ 8 173
s 466
spec 114 512 453
spec 510 511 513
spec 496 466 514
+ 512 0
= 516 511
spec 475 0 453
+ 460 8
= 519 0
* 54 8
+ 416 54
+ 521 522
+ 55 523
= 0 468
= 468 0
+ 416 1
+ 521 527
+ 51 528
* 1 8
+ 530 522
+ 55 531
+ 529 532
+ 528 531
= 534 523
+ 1 54
= 536 54
* 54 20
* 1 101
+ 539 1
+ 538 540
+ 539 54
+ 416 542
+ 541 543
+ 538 542
= 544 545
+ 51 541
+ 55 543
+ 547 548
+ 55 545
= 549 550
imp 546 551
imp 537 552
* 54 101
* 1 116
+ 555 1
+ 554 556
+ 555 54
+ 539 558
+ 557 559
= 560 8
+ 51 557
+ 55 559
+ 562 563
+ 55 8
= 564 565
imp 561 566
imp 537 567
all 568
= 536 20
* 54 116
* 1 297
+ 572 1
+ 571 573
+ 572 54
+ 555 575
+ 574 576
= 577 8
+ 51 574
+ 55 576
+ 579 580
= 581 382
imp 578 582
imp 570 583
all 584
all 585
* 54 297
* 1 423
+ 588 1
+ 587 589
+ 590 101
= 591 8
+ 51 590
+ 55 101
+ 593 594
= 595 382
imp 592 596
imp 570 597
all 598
all 599
all 600
+ 51 116
+ 602 594
= 603 382
imp 427 604
imp 570 605
all 606
all 607
all 608
all 609
+ 1 297
= 611 20
+ 602 431
= 613 382
imp 427 614
imp 612 615
all 616
all 617
all 618
all 619
all 620
spec 441 1 453
spec 621 54 622
spec 610 528 623
spec 601 531 624
spec 586 54 625
spec 569 523 626
spec 553 0 627
spec 6 54 453
mp 537 628 629
+ 527 522
= 631 522
+ 54 1
= 633 54
+ 540 542
= 635 542
+ 55 540
+ 51 542
+ 637 638
+ 55 542
= 639 640
imp 636 641
imp 634 642
+ 556 558
= 644 8
+ 55 556
+ 51 558
+ 646 647
= 648 565
imp 645 649
imp 634 650
all 651
= 633 20
+ 573 575
= 654 8
+ 55 573
+ 51 575
+ 656 657
= 658 382
imp 655 659
imp 653 660
all 661
all 662
+ 589 101
= 664 8
+ 55 589
+ 51 101
+ 666 667
= 668 382
imp 665 669
imp 653 670
all 671
all 672
all 673
+ 55 116
+ 675 667
= 676 382
imp 427 677
imp 653 678
all 679
all 680
all 681
all 682
+ 54 297
= 684 20
+ 675 431
= 686 382
imp 427 687
imp 685 688
all 689
all 690
all 691
all 692
all 693
spec 441 54 453
spec 694 1 695
spec 683 527 696
spec 674 522 697
spec 663 54 698
spec 652 522 699
spec 643 8 700
spec 3 54 453
mp 634 701 702
+ 1 1
= 704 1
+ 51 1
+ 51 54
+ 706 707
= 708 707
imp 537 709
imp 705 710
= 536 8
+ 51 8
= 708 713
imp 712 714
imp 705 715
all 716
= 704 20
= 708 382
imp 712 719
imp 718 720
all 721
all 722
= 478 8
+ 706 667
= 725 382
imp 724 726
imp 718 727
all 728
all 729
all 730
+ 602 667
= 732 382
imp 427 733
imp 718 734
all 735
all 736
all 737
all 738
spec 621 1 622
spec 739 1 740
spec 731 54 741
spec 723 1 742
spec 717 54 743
spec 711 20 744
spec 3 1 453
mp 705 745 746
mp 537 747 629
mp 632 703 748
mp 535 630 749
= 173 532
= 8 529
+ 530 541
= 20 753
= 9 0
+ 753 0
= 468 756
imp 755 757
imp 754 758
= 148 0
= 481 11
imp 760 761
imp 339 762
all 763
= 116 8
= 122 11
imp 340 766
imp 765 767
all 768
all 769
spec 412 8 453
spec 770 173 771
spec 764 529 772
spec 759 532 773
= 0 753
= 753 0
spec 6 8 453
+ 1 528
+ 1 541
= 779 5
= 541 0
+ 8 1
add0 8
law 783
+ 8 527
+ 20 540
= 786 28
= 540 0
add0 1
law 789
= 540 2
spec 52 20 453
refl 527
law 793
subst 791 416 1 792 794
subst 788 704 1 790 795
refl 785
law 797
subst 787 527 1 796 798
+ 0 540
= 541 800
spec 56 8 453
refl 528
law 803
subst 801 521 8 802 804
subst 781 785 782 799 805
subst 781 782 8 784 806
refl 778
law 808
subst 780 528 8 807 809
+ 0 541
= 753 811
spec 52 0 453
refl 529
law 814
subst 812 51 1 813 815
subst 776 778 466 810 816
subst 776 466 8 777 817
subst 775 529 8 818 815
mp 752 774 819
+ 54 8
= 821 0
+ 51 531
+ 530 527
+ 55 824
+ 823 825
+ 531 824
= 827 531
+ 416 540
+ 543 829
= 830 543
+ 51 543
+ 55 829
+ 832 833
= 834 548
imp 831 835
imp 537 836
+ 539 556
+ 559 838
= 839 8
+ 51 559
+ 55 838
+ 841 842
= 843 565
imp 840 844
imp 537 845
all 846
+ 555 573
+ 576 848
= 849 8
+ 51 576
+ 55 848
+ 851 852
= 853 382
imp 850 854
imp 570 855
all 856
all 857
+ 588 54
+ 572 859
+ 860 101
= 861 8
+ 51 860
+ 863 594
= 864 382
imp 862 865
imp 570 866
all 867
all 868
all 869
spec 610 531 623
spec 870 824 871
spec 858 54 872
spec 847 531 873
spec 837 0 874
mp 537 875 629
+ 522 527
= 877 522
+ 542 540
= 879 542
+ 51 540
+ 638 881
= 882 638
imp 880 883
imp 705 884
+ 558 556
= 886 8
+ 51 556
+ 647 888
= 889 713
imp 887 890
imp 705 891
all 892
+ 575 573
= 894 8
+ 51 573
+ 657 896
= 897 382
imp 895 898
imp 718 899
all 900
all 901
+ 859 101
= 903 8
+ 51 859
+ 905 667
= 906 382
imp 904 907
imp 718 908
all 909
all 910
all 911
spec 739 522 740
spec 912 527 913
spec 902 1 914
spec 893 522 915
spec 885 8 916
mp 705 917 746
+ 707 706
= 919 707
imp 634 920
imp 705 921
= 633 8
= 919 713
imp 923 924
imp 705 925
all 926
= 919 382
imp 923 928
imp 718 929
all 930
all 931
+ 54 101
= 933 8
+ 707 667
= 935 382
imp 934 936
imp 718 937
all 938
all 939
all 940
spec 739 54 740
spec 941 1 942
spec 932 1 943
spec 927 54 944
spec 922 20 945
mp 705 946 746
mp 634 947 702
mp 878 918 948
mp 828 876 949
= 0 825
= 54 823
+ 530 543
= 54 953
+ 953 0
= 821 955
imp 93 956
imp 954 957
= 54 8
+ 54 20
= 960 11
imp 340 961
imp 959 962
all 963
all 964
spec 412 54 453
spec 965 0 966
spec 964 823 967
spec 958 825 968
= 54 531
= 54 0
+ 530 0
= 54 972
imp 971 973
spec 421 0 453
spec 420 54 975
spec 974 531 976
= 54 522
= 54 417
imp 971 979
+ 539 0
= 8 981
imp 93 982
all 983
spec 421 8 453
spec 984 54 985
spec 980 522 986
= 54 54
= 54 981
imp 971 989
+ 555 0
= 8 991
imp 93 992
all 993
spec 421 20 453
spec 994 54 995
spec 990 54 996
refl 54
law 998
mp 988 997 999
mp 978 987 1000
mp 970 977 1001
mp 952 969 1002
+ 521 829
= 0 1004
= 1004 0
add0 0
law 1007
+ 0 824
+ 8 829
= 1010 11
= 829 0
+ 1 527
+ 1 540
= 1014 5
refl 1013
law 1016
subst 1015 527 1 796 1017
= 829 800
spec 52 8 453
refl 824
law 1021
subst 1019 530 1 1020 1022
subst 1012 1013 704 1018 1023
subst 1012 704 1 790 1024
refl 1009
law 1026
subst 1011 824 1 1025 1027
+ 0 829
= 1004 1029
spec 56 0 453
refl 825
law 1032
subst 1030 55 0 1031 1033
subst 1006 1009 2 1028 1034
subst 1006 2 0 1008 1035
subst 1005 825 0 1036 1033
mp 951 1003 1037
subst 822 826 532 950 1038
spec 414 0 453
subst 755 196 532 1039 1040
mp 751 820 1041
subst 526 533 524 750 1042
refl 511
law 1044
subst 525 511 524 1043 1045
+ 51 523
+ 1047 825
+ 523 824
= 1049 523
+ 545 829
= 1051 545
+ 51 545
+ 1053 833
= 1054 550
imp 1052 1055
imp 537 1056
+ 554 558
+ 1058 838
= 1059 8
+ 51 1058
+ 1061 842
= 1062 565
imp 1060 1063
imp 537 1064
all 1065
+ 571 575
+ 1067 848
= 1068 8
+ 51 1067
+ 1070 852
= 1071 382
imp 1069 1072
imp 570 1073
all 1074
all 1075
+ 587 859
+ 1077 101
= 1078 8
+ 51 1077
+ 1080 594
= 1081 382
imp 1079 1082
imp 570 1083
all 1084
all 1085
all 1086
spec 610 523 623
spec 1087 824 1088
spec 1076 54 1089
spec 1066 523 1090
spec 1057 0 1091
mp 537 1092 629
+ 640 881
= 1094 640
imp 880 1095
imp 634 1096
+ 55 558
+ 1098 888
= 1099 565
imp 887 1100
imp 634 1101
all 1102
+ 55 575
+ 1104 896
= 1105 382
imp 895 1106
imp 653 1107
all 1108
all 1109
+ 55 859
+ 1111 667
= 1112 382
imp 904 1113
imp 653 1114
all 1115
all 1116
all 1117
spec 683 522 696
spec 1118 527 1119
spec 1110 54 1120
spec 1103 522 1121
spec 1097 8 1122
mp 634 1123 702
mp 878 1124 948
mp 1050 1093 1125
= 512 1047
+ 530 545
= 460 1128
+ 1128 0
= 519 1130
imp 93 1131
imp 1129 1132
= 479 8
+ 479 20
= 1135 11
imp 340 1136
imp 1134 1137
all 1138
= 498 8
+ 498 20
= 1141 11
imp 340 1142
imp 1140 1143
all 1144
all 1145
spec 412 512 453
spec 1146 0 1147
spec 1139 1047 1148
spec 1133 825 1149
= 460 0
+ 54 466
+ 54 459
= 1153 0
+ 823 529
+ 531 528
= 1156 523
+ 543 541
= 1158 545
+ 832 547
= 1160 1053
imp 1159 1161
imp 705 1162
+ 559 557
= 1164 8
+ 841 562
= 1166 713
imp 1165 1167
imp 705 1168
all 1169
+ 576 574
= 1171 8
+ 851 579
= 1173 382
imp 1172 1174
imp 718 1175
all 1176
all 1177
+ 863 667
= 1179 382
imp 862 1180
imp 718 1181
all 1182
all 1183
all 1184
spec 739 531 740
spec 1185 528 1186
spec 1178 1 1187
spec 1170 523 1188
spec 1163 0 1189
mp 705 1190 746
+ 638 637
= 1192 640
imp 880 1193
imp 537 1194
+ 647 646
= 1196 565
imp 887 1197
imp 537 1198
all 1199
+ 657 656
= 1201 382
imp 895 1202
imp 570 1203
all 1204
all 1205
+ 905 594
= 1207 382
imp 904 1208
imp 570 1209
all 1210
all 1211
all 1212
spec 610 522 623
spec 1213 527 1214
spec 1206 54 1215
spec 1200 522 1216
spec 1195 8 1217
mp 537 1218 629
mp 878 1219 948
mp 1157 1191 1220
= 466 529
= 459 0
= 1153 955
imp 1223 1224
imp 954 1225
= 478 0
+ 54 478
= 1228 11
imp 1227 1229
imp 959 1230
all 1231
spec 965 466 966
spec 1232 823 1233
spec 1226 529 1234
mp 952 1235 1002
+ 51 824
+ 1237 529
+ 824 528
= 1239 528
+ 829 541
= 1241 541
+ 51 829
+ 1243 547
= 1244 547
imp 1242 1245
imp 705 1246
+ 838 557
= 1248 8
+ 51 838
+ 1250 562
= 1251 713
imp 1249 1252
imp 705 1253
all 1254
+ 848 574
= 1256 8
+ 51 848
+ 1258 579
= 1259 382
imp 1257 1260
imp 718 1261
all 1262
all 1263
+ 572 589
+ 1265 101
= 1266 8
+ 51 1265
+ 1268 667
= 1269 382
imp 1267 1270
imp 718 1271
all 1272
all 1273
all 1274
spec 739 824 740
spec 1275 528 1276
spec 1264 1 1277
spec 1255 528 1278
spec 1247 0 1279
mp 705 1280 746
+ 527 527
= 1282 527
+ 540 540
= 1284 540
+ 881 637
= 1286 637
imp 1285 1287
imp 537 1288
+ 556 556
= 1290 8
+ 888 646
= 1292 565
imp 1291 1293
imp 537 1294
all 1295
+ 573 573
= 1297 8
+ 896 656
= 1299 382
imp 1298 1300
imp 570 1301
all 1302
all 1303
+ 51 589
+ 1305 594
= 1306 382
imp 665 1307
imp 570 1308
all 1309
all 1310
all 1311
spec 610 527 623
spec 1312 527 1313
spec 1304 54 1314
spec 1296 527 1315
spec 1289 8 1316
mp 537 1317 629
+ 706 706
= 1319 706
imp 705 1320
imp 705 1321
= 704 8
= 1319 713
imp 1323 1324
imp 705 1325
all 1326
= 1319 382
imp 1323 1328
imp 718 1329
all 1330
all 1331
spec 731 1 741
spec 1332 1 1333
spec 1327 1 1334
spec 1322 20 1335
mp 705 1336 746
mp 705 1337 746
mp 1283 1318 1338
mp 1240 1281 1339
= 1 1237
+ 530 829
= 1 1342
+ 1342 0
= 459 1344
imp 340 1345
imp 1343 1346
= 1 8
= 101 0
= 478 11
imp 1349 1350
imp 1348 1351
all 1352
= 459 11
imp 340 1354
imp 1348 1355
all 1356
all 1357
spec 412 1 453
spec 1358 8 1359
spec 1353 1237 1360
spec 1347 529 1361
= 1 824
= 1 0
= 1 972
imp 1364 1365
spec 420 1 975
spec 1366 824 1367
= 1 527
= 1 417
imp 1364 1370
spec 984 1 985
spec 1371 527 1372
= 1 1
= 1 981
imp 1364 1375
spec 994 1 995
spec 1376 1 1377
refl 1
law 1379
mp 1374 1378 1380
mp 1369 1373 1381
mp 1363 1368 1382
mp 1341 1362 1383
mp 752 1384 819
subst 1223 1238 529 1340 1385
mp 1222 1236 1386
subst 1154 1155 1047 1221 1387
spec 414 466 453
subst 1151 1152 1047 1388 1389
mp 1127 1150 1390
mp 951 1391 1037
subst 520 1048 524 1126 1392
subst 520 524 511 1046 1393
mp 517 518 1394
intro 1395
mp 477 515 1396
= 102 1
imp 1398 83
all 1399
imp 1400 83
= 486 466
imp 1402 83
all 1403
imp 1404 83
imp 166 1405
imp 1401 1406
= 117 1
imp 1408 83
all 1409
imp 1410 83
= 123 466
imp 1412 83
all 1413
imp 1414 83
imp 97 1415
imp 1411 1416
all 1417
+ 297 0
= 1419 101
imp 1420 83
all 1421
imp 1422 83
+ 297 20
+ 1424 0
= 1425 124
imp 1426 83
all 1427
imp 1428 83
imp 97 1429
imp 1423 1430
all 1431
all 1432
spec 133 8 453
spec 1433 1 1434
spec 1418 173 1435
spec 1407 8 1436
mp 446 1437 453
mp 291 1438 453
mp 473 1397 1439
mp 465 467 1440
intro 1441
mp 456 458 1442
mp 97 455 1443
= 318 8
imp 1445 83
all 1446
imp 1447 83
imp 1448 83
imp 1449 397
spec 404 8 453
spec 1450 0 1451
= 516 466
imp 1453 83
all 1454
imp 1455 83
spec 161 5 453
+ 8 148
+ 1458 0
= 1459 466
imp 1460 83
all 1461
imp 1462 83
= 516 1458
imp 1464 83
all 1465
imp 1466 83
+ 20 208
= 461 1468
imp 1469 83
all 1470
imp 1471 83
+ 1468 0
= 1473 8
imp 1474 83
all 1475
imp 1476 83
= 461 8
imp 1478 83
all 1479
imp 1480 83
imp 1477 1481
imp 1472 1482
= 480 20
imp 1484 83
all 1485
imp 1486 83
imp 97 494
imp 1487 1488
all 1489
+ 0 9
s 5
spec 114 1492 453
spec 1490 1491 1493
spec 1483 5 1494
+ 1492 8
= 1496 1491
spec 1465 8 453
+ 512 20
= 1499 0
= 0 1458
= 1458 0
+ 825 1047
+ 824 523
= 1504 523
+ 829 545
= 1506 545
+ 833 1053
= 1508 550
imp 1507 1509
imp 634 1510
+ 838 1058
= 1512 8
+ 842 1061
= 1514 565
imp 1513 1515
imp 634 1516
all 1517
+ 848 1067
= 1519 8
+ 852 1070
= 1521 382
imp 1520 1522
imp 653 1523
all 1524
all 1525
+ 55 1265
+ 1527 667
= 1528 382
imp 1267 1529
imp 653 1530
all 1531
all 1532
all 1533
spec 683 824 696
spec 1534 523 1535
spec 1526 54 1536
spec 1518 523 1537
spec 1511 0 1538
mp 634 1539 702
+ 881 640
= 1541 640
imp 636 1542
imp 537 1543
+ 888 1098
= 1545 565
imp 645 1546
imp 537 1547
all 1548
+ 896 1104
= 1550 382
imp 655 1551
imp 570 1552
all 1553
all 1554
spec 1312 522 1313
spec 1555 54 1556
spec 1549 522 1557
spec 1544 8 1558
mp 537 1559 629
mp 632 1560 748
mp 1505 1540 1561
= 9 1047
= 8 1004
+ 1004 0
= 1458 1565
imp 760 1566
imp 1564 1567
= 208 0
= 1468 11
imp 1569 1570
imp 40 1571
all 1572
spec 412 0 453
spec 411 9 1574
spec 1573 825 1575
spec 1568 1047 1576
mp 951 1577 1037
= 960 0
= 960 955
imp 340 1580
imp 954 1581
= 933 11
imp 1349 1583
imp 959 1584
all 1585
spec 965 8 966
spec 1586 823 1587
spec 1582 529 1588
mp 952 1589 1002
mp 752 1590 819
subst 1579 1155 1047 1221 1591
spec 414 8 453
subst 760 821 1047 1592 1593
mp 1563 1578 1594
subst 1502 1503 524 1562 1595
refl 1491
law 1597
subst 1501 1491 524 1596 1598
+ 532 529
+ 548 547
= 1601 550
imp 1159 1602
imp 634 1603
+ 563 562
= 1605 565
imp 1165 1606
imp 634 1607
all 1608
+ 580 579
= 1610 382
imp 1172 1611
imp 653 1612
all 1613
all 1614
+ 55 860
+ 1616 667
= 1617 382
imp 862 1618
imp 653 1619
all 1620
all 1621
all 1622
spec 683 531 696
spec 1623 528 1624
spec 1615 54 1625
spec 1609 523 1626
spec 1604 0 1627
mp 634 1628 702
mp 1157 1629 1220
= 1492 532
+ 521 543
= 512 1632
+ 1632 0
= 1499 1634
imp 340 1635
imp 1633 1636
= 460 8
+ 460 101
= 1639 11
imp 1349 1640
imp 1638 1641
all 1642
all 1139
spec 412 1492 453
spec 1644 8 1645
spec 1643 532 1646
spec 1637 529 1647
= 512 0
+ 54 5
= 1152 0
= 5 825
= 466 0
= 1152 955
imp 1653 1654
imp 954 1655
= 1153 11
imp 1223 1657
imp 959 1658
all 1659
spec 965 5 966
spec 1660 823 1661
spec 1656 825 1662
mp 952 1663 1002
+ 1237 825
+ 824 824
= 1666 824
+ 829 829
= 1668 829
+ 1243 833
= 1670 833
imp 1669 1671
imp 537 1672
+ 838 838
= 1674 8
+ 1250 842
= 1676 565
imp 1675 1677
imp 537 1678
all 1679
+ 848 848
= 1681 8
+ 1258 852
= 1683 382
imp 1682 1684
imp 570 1685
all 1686
all 1687
+ 1268 594
= 1689 382
imp 1267 1690
imp 570 1691
all 1692
all 1693
all 1694
spec 610 824 623
spec 1695 824 1696
spec 1688 54 1697
spec 1680 824 1698
spec 1673 0 1699
mp 537 1700 629
+ 881 881
= 1702 881
imp 1285 1703
imp 705 1704
+ 888 888
= 1706 713
imp 1291 1707
imp 705 1708
all 1709
+ 896 896
= 1711 382
imp 1298 1712
imp 718 1713
all 1714
all 1715
+ 1305 667
= 1717 382
imp 665 1718
imp 718 1719
all 1720
all 1721
all 1722
spec 739 527 740
spec 1723 527 1724
spec 1716 1 1725
spec 1710 527 1726
spec 1705 8 1727
mp 705 1728 746
mp 1283 1729 1338
mp 1667 1701 1730
= 466 1344
imp 93 1732
imp 1343 1733
spec 1358 0 1359
spec 1357 1237 1735
spec 1734 825 1736
mp 1341 1737 1383
mp 951 1738 1037
subst 1653 1665 825 1731 1739
mp 1652 1664 1740
subst 1651 826 532 950 1741
spec 414 5 453
subst 1649 1650 532 1742 1743
mp 1631 1648 1744
mp 752 1745 819
subst 1500 1600 524 1630 1746
subst 1500 524 1491 1599 1747
mp 1497 1498 1748
intro 1749
mp 1467 1495 1750
= 1473 466
imp 1752 83
all 1753
imp 1754 83
imp 1448 1755
imp 446 1756
+ 406 0
= 1758 466
imp 1759 83
all 1760
imp 1761 83
imp 97 1762
imp 1401 1763
all 1764
spec 133 0 453
spec 132 1 1766
spec 1765 9 1767
spec 1757 0 1768
mp 450 1769 453
mp 166 1770 453
mp 1463 1751 1771
mp 1456 1457 1772
intro 1773
mp 402 1452 1774
mp 184 1444 1775
intro 1776
+ 20 54
+ 1778 54
= 1779 1
imp 1780 171
+ 101 54
+ 1782 54
= 196 1783
imp 1784 83
all 1785
imp 1786 83
= 10 1783
imp 1788 83
all 1789
imp 1790 83
* 1783 0
+ 1792 8
= 1793 1
imp 1794 83
all 1795
imp 1796 83
imp 1797 83
imp 1791 1798
imp 1799 83
imp 1787 1800
imp 1801 83
imp 1781 1802
imp 1803 83
= 1783 1
imp 1805 171
+ 116 54
+ 1807 54
= 196 1808
imp 1809 83
all 1810
imp 1811 83
= 10 1808
imp 1813 83
all 1814
imp 1815 83
* 1808 0
+ 1817 8
= 1818 1
imp 1819 83
all 1820
imp 1821 83
imp 1822 83
imp 1816 1823
imp 1824 83
imp 1812 1825
imp 1826 83
imp 1806 1827
imp 1828 83
imp 1829 450
= 382 1
imp 1831 83
all 1832
imp 1833 83
imp 1834 83
imp 291 1835
imp 1836 83
imp 278 1837
imp 1838 83
imp 274 1839
imp 1840 83
imp 1841 450
all 1842
spec 400 1 453
spec 1843 1779 1844
spec 1830 0 1845
mp 1804 1846 453
mp 450 1777 1847
intro 1848
= 1778 1
imp 1850 246
= 196 1782
imp 1852 83
all 1853
imp 1854 83
= 149 1782
imp 1856 83
all 1857
imp 1858 83
* 1782 0
+ 1860 20
= 1861 1
imp 1862 83
all 1863
imp 1864 83
imp 1865 83
imp 1859 1866
imp 1867 83
imp 1855 1868
imp 1869 83
imp 1851 1870
imp 1871 83
= 1782 1
imp 1873 171
= 196 1807
imp 1875 83
all 1876
imp 1877 83
= 10 1807
imp 1879 83
all 1880
imp 1881 83
* 1807 0
+ 1883 8
= 1884 1
imp 1885 83
all 1886
imp 1887 83
imp 1888 83
imp 1882 1889
imp 1890 83
imp 1878 1891
imp 1892 83
imp 1874 1893
imp 1894 83
imp 1895 450
spec 1843 1778 1844
spec 1896 8 1897
mp 1872 1898 453
mp 446 1849 1899
intro 1900
intro 1901
gen 1902
gen 1903
gen 1904
intro 1905
v n7
* 1907 8
+ 1908 297
* 423 8
+ 1910 116
+ 1909 1911
= 1912 0
* 424 0
+ 1914 426
+ 1907 423
* 1916 8
+ 297 116
+ 1917 1918
= 1919 0
+ 70 426
+ 137 1918
+ 137 0
= 1922 1923
refl 1921
law 1925
subst 1924 426 8 453 1926
+ 64 1918
= 1919 1928
refl 1915
law 1930
subst 1929 424 20 453 1931
subst 1920 1921 382 1927 1932
* 0 297
* 0 423
+ 101 116
+ 1935 1936
+ 1934 1937
= 0 1919
+ 1934 1935
+ 1940 1936
* 8 423
* 8 1907
+ 1942 1943
+ 1944 0
+ 1943 0
+ 1942 1946
= 1945 1947
* 20 1907
+ 1949 8
+ 1950 0
+ 1949 11
= 1951 1952
all 1953
spec 26 1934 453
spec 1954 1935 1955
spec 1948 1936 1956
+ 1940 426
+ 1944 1918
= 1959 1945
+ 0 297
= 1419 1961
spec 18 116 453
spec 1962 101 1963
refl 1958
law 1965
subst 1960 426 1936 1964 1966
+ 0 1918
= 1919 1968
= 1917 0
+ 297 423
* 1971 0
+ 423 1907
* 1973 8
= 1974 0
+ 430 428
+ 1910 1908
= 1977 0
+ 1934 428
+ 1942 1908
+ 1942 0
= 1980 1981
* 1907 0
* 0 1907
= 1983 1984
spec 66 423 453
spec 1985 0 1986
refl 1979
law 1988
subst 1982 428 1935 1987 1989
+ 0 1908
= 1977 1991
= 428 1935
spec 66 297 453
spec 1993 0 1994
refl 1976
law 1996
subst 1992 430 1934 1995 1997
subst 1978 1979 1940 1990 1998
* 1973 0
+ 428 1983
= 2000 2001
+ 1907 8
* 2003 0
+ 1983 59
= 2004 2005
all 2006
spec 80 297 453
spec 2007 423 2008
spec 2002 0 2009
subst 1975 1976 1940 1999 2010
= 1917 64
+ 1907 0
+ 0 1907
= 2013 2014
spec 18 423 453
spec 2015 297 2016
refl 1914
law 2018
subst 2012 424 1971 2017 2019
subst 1970 1972 1940 2011 2020
subst 1969 1914 1940 2021 1931
subst 1920 1958 1941 1967 2022
subst 1920 1941 1938 1957 2023
subst 1939 1915 1938 2024 1931
+ 1935 116
+ 1934 101
+ 2026 2027
+ 1943 297
+ 1942 116
+ 2029 2030
= 2031 0
+ 1934 1936
+ 1935 2033
+ 1943 1981
= 2035 1947
v n8
* 20 2037
+ 2038 11
+ 2038 0
+ 8 2040
= 2039 2041
all 2042
spec 37 1935 453
spec 2043 1934 2044
spec 2036 1936 2045
+ 116 2027
+ 1935 2047
+ 297 2030
+ 1943 2049
= 2050 1946
= 2049 0
+ 1934 426
+ 1942 1918
= 2054 1981
refl 2053
law 2056
subst 2055 426 1936 1964 2057
+ 297 1981
+ 1942 1419
= 2059 2060
+ 423 11
+ 423 0
+ 8 2063
= 2062 2064
all 2065
spec 37 116 453
spec 2066 1934 2067
spec 2061 101 2068
subst 2052 2053 2033 2058 2069
refl 2048
law 2071
subst 2051 2047 2033 2070 2072
+ 2029 0
+ 1943 1419
= 2074 2075
+ 2038 8
+ 2077 0
= 2078 2039
all 2079
spec 26 1935 453
spec 2080 116 2081
spec 2076 2027 2082
subst 2032 2048 2034 2073 2083
subst 2032 2034 1938 2046 2084
+ 2026 431
+ 2029 1911
= 2087 2074
+ 0 116
= 1911 2089
refl 431
law 2091
subst 2090 430 1934 1995 2092
refl 2086
law 2094
subst 2088 431 2027 2093 2095
+ 0 1911
= 1912 2097
= 1909 1961
refl 429
law 2100
subst 2099 428 1935 1987 2101
refl 432
law 2103
subst 2098 429 2026 2102 2104
subst 1913 2086 2028 2096 2105
subst 1913 2028 1938 2085 2106
subst 1913 1938 1915 2025 2107
subst 1913 1915 382 1933 2108
intro 2109
intro 2110
gen 2111
gen 2112
gen 2113
gen 2114
gen 2115
gen 2116
gen 2117
mp 442 1906 2118
intro 2119
+ 539 8
= 0 2121
= 2121 0
spec 6 0 453
= 2121 16
refl 417
law 2126
subst 2125 416 1 792 2127
subst 2123 5 0 2124 2128
subst 2122 417 0 2129 2127
subst 340 0 417 2130 453
intro 2131
gen 2132
gen 2133
gen 2134
mp 422 2120 2135
intro 2136
+ 0 54
spec 18 0 453
spec 17 54 2139
+ 8 54
= 0 2141
= 2141 0
s 2
s 782
= 2145 173
refl 2144
law 2147
subst 2146 2 0 1008 2148
addS 0 1
law 2150
subst 2143 2144 173 2149 2151
refl 2138
law 2153
subst 2142 2138 173 2152 2154
subst 755 2138 196 2140 2155
gen 2156
mp 415 2137 2157
intro 2158
= 426 0
+ 8 20
+ 20 101
= 2162 28
refl 2161
law 2164
subst 2163 20 0 453 2165
+ 0 101
= 426 2167
refl 406
law 2169
subst 2168 101 8 453 2170
subst 2160 2161 11 2166 2171
intro 2172
intro 2173
gen 2174
gen 2175
gen 2176
gen 2177
mp 413 2159 2178
intro 2179
imp 184 83
spec 293 0 453
spec 292 8 2182
mp 2181 2183 453
mp 166 453 2184
intro 2185
dne 2186
intro 2187
gen 2188
gen 2189
mp 405 2180 2190
intro 2191
imp 245 171
= 1923 116
imp 2194 83
imp 255 2195
imp 2196 83
imp 2197 83
all 2198
imp 2199 83
imp 251 2200
imp 2201 83
imp 2193 2202
imp 2203 83
imp 2204 83
all 2205
= 231 297
imp 2207 83
imp 230 2208
imp 2209 83
imp 2210 83
all 2211
imp 2212 83
imp 278 2213
imp 2214 83
imp 274 2215
imp 2216 83
imp 2217 83
all 2218
imp 2219 83
spec 286 20 453
spec 2220 8 2221
= 28 116
imp 2223 83
all 2224
imp 2225 83
+ 8 70
= 2227 101
spec 2224 70 453
+ 20 137
= 2230 0
= 8 101
imp 245 2232
= 149 101
imp 2234 83
all 2235
imp 2236 83
+ 354 20
= 2238 116
imp 2239 83
all 2240
imp 2241 83
imp 2242 83
imp 2237 2243
imp 2244 83
imp 251 2245
imp 2246 83
imp 2233 2247
imp 2248 83
= 101 1
imp 2250 246
= 196 116
imp 2252 83
all 2253
imp 2254 83
= 136 297
imp 2256 83
imp 332 2257
imp 2258 83
imp 2259 83
all 2260
imp 2261 83
imp 2255 2262
imp 2263 83
imp 2251 2264
imp 2265 83
= 0 116
imp 2250 2267
* 116 0
+ 2269 8
= 2270 297
imp 2271 83
all 2272
imp 2273 83
imp 2274 83
imp 255 2275
imp 2276 83
imp 2255 2277
imp 2278 83
imp 2268 2279
imp 2280 83
imp 2281 2194
imp 2266 2282
= 116 1
imp 2284 246
= 196 297
imp 2286 83
all 2287
imp 2288 83
= 10 423
imp 2290 83
all 2291
imp 2292 83
* 297 20
+ 2294 0
= 2295 423
imp 2296 83
imp 2293 2297
imp 2298 83
imp 2299 83
all 2300
imp 2301 83
imp 2289 2302
imp 2303 83
imp 2285 2304
imp 2305 83
= 0 297
imp 2284 2307
+ 430 8
= 2309 423
imp 2310 83
all 2311
imp 2312 83
imp 2313 83
imp 332 2314
imp 2315 83
imp 2289 2316
imp 2317 83
imp 2308 2318
imp 2319 83
imp 2320 335
imp 2306 2321
all 2322
= 257 1907
imp 2324 83
imp 255 2325
imp 2326 83
imp 2327 83
all 2328
imp 2329 83
imp 251 2330
imp 2331 83
imp 247 2332
imp 2333 83
= 0 423
imp 245 2335
= 355 1907
imp 2337 83
all 2338
imp 2339 83
imp 2340 83
imp 230 2341
imp 2342 83
imp 251 2343
imp 2344 83
imp 2336 2345
imp 2346 83
= 231 423
imp 2347 2348
imp 2334 2349
all 2350
all 2351
spec 378 101 453
spec 2352 20 2353
spec 2323 0 2354
spec 2283 8 2355
mp 2204 2356 453
mp 2249 2357 453
* 0 20
+ 2359 8
+ 137 20
= 0 2361
= 2361 45
* 0 101
= 354 2364
spec 66 20 453
spec 2365 0 2366
refl 382
law 2368
subst 2363 70 2359 2367 2369
subst 2362 382 2360 2370 2369
+ 8 2359
= 28 45
spec 18 8 453
spec 2373 2359 2374
= 2230 28
refl 2227
law 2377
subst 2376 70 2359 2367 2378
subst 2231 2372 2360 2375 2379
subst 2231 2360 382 2371 2380
subst 2231 382 101 2358 2381
mp 2228 2229 2382
intro 2383
mp 2226 453 2384
intro 2385
gen 2386
mp 2206 2222 2387
intro 2388
dne 2389
intro 2390
gen 2391
gen 2392
gen 2393
mp 401 2192 2394
intro 2395
imp 245 83
imp 2250 245
+ 323 0
= 2399 297
imp 2400 83
imp 332 2401
imp 2402 83
imp 2403 83
all 2404
imp 2405 83
imp 2255 2406
imp 2407 83
imp 2398 2408
imp 2409 83
imp 2281 261
imp 2410 2411
imp 2255 2412
imp 2320 338
imp 2306 2414
imp 2289 2415
all 2416
imp 2348 83
imp 230 2418
imp 2419 83
imp 2347 2420
imp 2334 2421
imp 251 2422
all 2423
all 2424
spec 372 101 453
spec 2425 20 2426
spec 2417 8 2427
spec 2413 0 2428
= 1 20
imp 2430 83
= 5 101
imp 2432 83
all 2433
imp 2434 83
imp 1364 83
imp 2436 200
imp 91 2437
spec 190 1 453
spec 2438 20 2439
spec 91 20 453
mp 2435 2440 2441
subst 171 1 20 453 1380
mp 245 453 2443
intro 2444
mp 2431 2442 2445
mp 251 2429 2446
mp 268 2447 453
mp 366 2448 453
mp 232 453 453
intro 2450
intro 2451
mp 234 2449 2452
intro 2453
dne 2454
mp 232 453 2455
intro 2456
+ 256 8
= 2458 0
mp 353 453 453
intro 2460
intro 2461
mp 365 453 2462
intro 2463
dne 2464
mp 245 2465 453
= 2458 16
= 256 0
= 256 2359
refl 69
law 2470
subst 2469 20 1 453 2471
subst 2468 530 1 1020 2472
refl 231
law 2474
subst 2467 69 1 2473 2475
subst 2459 5 0 2124 2476
subst 2459 0 101 2466 2477
mp 232 453 2478
intro 2479
mp 2397 2457 2480
intro 2481
dne 2482
intro 2483
intro 2484
gen 2485
gen 2486
gen 2487
gen 2488
mp 379 2396 2489
intro 2490
mp 265 453 453
intro 2492
intro 2493
mp 267 453 2494
intro 2495
dne 2496
mp 251 2497 453
= 149 116
imp 2499 83
all 2500
imp 2501 83
= 2458 116
imp 2503 83
imp 2502 2504
imp 2505 83
+ 2269 20
= 2507 297
imp 2508 83
all 2509
imp 2510 83
imp 2511 83
imp 2502 2512
imp 2513 83
imp 322 2509
imp 2515 83
* 297 116
+ 2517 0
= 2518 423
imp 2519 83
imp 2293 2520
imp 2521 83
= 8 20
imp 2523 83
imp 1349 2524
= 149 297
imp 2526 83
all 2527
imp 2528 83
+ 323 8
= 2530 297
imp 2531 83
imp 2529 2532
imp 2533 83
= 318 423
imp 2535 83
all 2536
imp 2537 83
+ 2517 20
= 2539 423
imp 2540 83
imp 2538 2541
imp 2542 83
* 297 8
+ 2544 0
= 2545 423
imp 2546 83
imp 2293 2547
imp 2548 83
imp 765 341
imp 2550 83
imp 2549 2551
imp 2543 2552
= 296 1907
imp 2554 83
all 2555
imp 2556 83
* 423 297
+ 2558 101
= 2559 1907
imp 2560 83
imp 2557 2561
imp 2562 83
= 10 1907
imp 2564 83
all 2565
imp 2566 83
+ 1910 0
= 2568 1907
imp 2569 83
imp 2567 2570
imp 2571 83
= 297 8
imp 1349 83
imp 2573 2574
imp 2575 83
imp 2572 2576
imp 2563 2577
all 2578
= 318 2037
imp 2580 83
all 2581
imp 2582 83
* 1907 423
+ 2584 20
= 2585 2037
imp 2586 83
imp 2583 2587
imp 2588 83
= 10 2037
imp 2590 83
all 2591
imp 2592 83
+ 1908 0
= 2594 2037
imp 2595 83
imp 2593 2596
imp 2597 83
= 423 8
imp 2599 341
imp 2600 83
imp 2598 2601
imp 2589 2602
all 2603
all 2604
v n9
= 318 2606
imp 2607 83
all 2608
imp 2609 83
* 2037 101
+ 2611 20
= 2612 2606
imp 2613 83
imp 2610 2614
imp 2615 83
= 10 2606
imp 2617 83
all 2618
imp 2619 83
* 2037 8
+ 2621 0
= 2622 2606
imp 2623 83
imp 2620 2624
imp 2625 83
imp 2626 343
imp 2616 2627
all 2628
all 2629
all 2630
v n10
= 324 2632
imp 2633 83
imp 322 2634
imp 2635 83
= 334 2632
imp 2637 83
imp 332 2638
imp 2639 83
imp 2640 343
imp 2636 2641
all 2642
all 2643
all 2644
all 2645
spec 350 297 453
spec 2646 116 2647
spec 2631 101 2648
spec 2605 8 2649
spec 2579 0 2650
spec 2553 20 2651
mp 2534 2652 453
mp 2516 2653 453
mp 2523 453 453
intro 2655
intro 2656
mp 2525 2654 2657
intro 2658
dne 2659
subst 2522 8 20 2660 453
intro 2661
mp 322 453 453
mp 2508 2663 453
intro 2664
mp 2516 2662 2665
mp 328 453 2666
intro 2667
gen 2668
mp 2510 453 2669
intro 2670
dne 2671
intro 2672
mp 2511 453 453
intro 2674
intro 2675
mp 2513 453 2676
intro 2677
dne 2678
mp 2511 2673 2679
intro 2680
mp 2502 453 453
intro 2682
intro 2683
mp 2513 453 2684
intro 2685
dne 2686
mp 2502 2681 2687
intro 2688
= 8 116
imp 2250 2690
imp 2255 2514
imp 2692 83
imp 2691 2693
mp 2692 453 453
intro 2695
intro 2696
mp 2694 453 2697
intro 2698
dne 2699
mp 2255 2700 453
mp 2514 2689 2701
intro 2702
mp 258 453 453
intro 2704
intro 2705
mp 260 453 2706
intro 2707
dne 2708
mp 258 2703 2709
intro 2710
mp 255 453 453
intro 2712
intro 2713
mp 260 453 2714
intro 2715
dne 2716
mp 255 2711 2717
intro 2718
mp 261 2719 453
mp 2506 453 2720
intro 2721
gen 2722
mp 263 2498 2723
intro 2724
dne 2725
intro 2726
intro 2727
intro 2728
gen 2729
gen 2730
gen 2731
gen 2732
mp 373 2491 2733
intro 2734
= 297 173
imp 2736 83
all 2737
spec 201 116 453
= 196 208
imp 2740 83
all 2741
imp 2742 83
= 196 295
imp 2744 83
all 2745
imp 2746 83
= 296 8
imp 2748 83
all 2749
imp 2750 83
imp 2751 200
imp 2747 2752
imp 97 200
imp 278 2754
all 2755
spec 114 54 453
spec 2756 148 2757
spec 2753 116 2758
imp 91 206
spec 155 1 453
spec 2760 20 2761
mp 2435 2762 2441
mp 2743 2759 2763
intro 2663
intro 2765
mp 327 453 2766
intro 2767
dne 2768
mp 322 2764 2769
mp 2289 2739 2770
= 116 20
imp 339 83
imp 2772 2773
imp 2774 83
= 296 9
imp 2776 83
all 2777
imp 2778 83
* 173 116
+ 2780 101
= 2781 423
imp 2782 83
imp 2779 2783
imp 2784 83
* 173 20
+ 2786 8
= 2787 423
imp 2788 83
imp 153 2789
imp 2790 83
= 102 297
imp 2792 83
all 2793
imp 2794 83
= 2063 8
imp 2796 83
all 2797
imp 2798 83
= 11 423
imp 2800 83
all 2801
imp 2802 83
= 297 0
imp 2803 2804
imp 2799 2805
spec 194 116 453
spec 2806 20 2807
= 318 148
imp 2809 83
all 2810
imp 2811 83
* 9 101
+ 2813 20
= 2814 1907
+ 58 116
= 2816 1907
= 11 116
imp 2818 83
all 2819
imp 2820 83
imp 2817 2821
imp 2815 2822
imp 2812 2823
= 296 208
imp 2825 83
all 2826
imp 2827 83
* 148 8
+ 2829 101
= 2830 2037
* 148 0
+ 2832 297
= 2833 2037
imp 2834 184
imp 2831 2835
imp 2828 2836
all 2837
+ 298 0
= 2839 295
imp 2840 83
all 2841
imp 2842 83
* 208 8
+ 2844 116
= 2845 2606
+ 213 20
= 2847 2606
imp 2848 184
imp 2846 2849
imp 2843 2850
all 2851
all 2852
= 304 2632
= 307 2632
imp 2855 184
imp 2854 2856
imp 302 2857
all 2858
all 2859
all 2860
v n11
= 304 2862
= 307 2862
imp 2864 184
imp 2863 2865
imp 302 2866
all 2867
all 2868
all 2869
all 2870
spec 316 423 453
spec 2871 0 2872
spec 2861 8 2873
spec 2853 101 2874
spec 2838 20 2875
spec 2824 116 2876
mp 153 2877 453
mp 2788 2878 453
mp 2782 2879 453
mp 1423 2808 2880
= 2839 148
imp 2882 83
all 2883
imp 2884 83
* 9 297
+ 2886 116
= 2887 1907
+ 58 20
= 2889 1907
imp 2890 2803
imp 2888 2891
imp 2885 2892
s 423
+ 2894 0
= 2895 208
imp 2896 83
all 2897
imp 2898 83
+ 2829 297
= 2900 2037
+ 2832 101
= 2902 2037
imp 2903 184
imp 2901 2904
imp 2899 2905
all 2906
s 1907
+ 2908 0
= 2909 295
imp 2910 83
all 2911
imp 2912 83
+ 2844 423
= 2914 2606
imp 2915 2849
imp 2913 2916
all 2917
all 2918
spec 2861 101 2873
spec 2919 8 2920
spec 2907 116 2921
spec 2893 20 2922
mp 2779 2923 453
mp 2782 2924 453
mp 2788 2925 453
mp 2795 2881 2926
mp 2772 453 2927
+ 2780 8
= 2781 2929
= 2089 45
imp 2931 2772
= 1961 16
imp 2933 2573
all 2934
spec 49 101 453
spec 2935 8 2936
spec 2932 2780 2937
= 2887 0
= 1907 0
= 2814 2889
refl 116
law 2942
subst 2307 116 20 2927 2943
refl 2787
law 2945
subst 2941 20 116 2944 2946
= 0 2814
subst 2948 2787 423 453 2946
subst 2940 2787 2929 2947 2949
subst 2939 423 2929 2950 453
mp 2930 2938 2951
mp 339 2928 2952
intro 2953
intro 2954
mp 2788 453 453
intro 2956
intro 2957
mp 2790 453 2958
intro 2959
dne 2960
mp 2788 2955 2961
intro 2962
mp 153 453 453
intro 2964
intro 2965
mp 2790 453 2966
intro 2967
dne 2968
mp 153 2963 2969
intro 2970
+ 2364 20
= 2972 1907
imp 2973 83
imp 1448 2974
imp 2975 83
subst 2976 297 173 453 453
mp 2791 2971 2977
intro 2978
mp 2782 453 453
intro 2980
intro 2981
mp 2784 453 2982
intro 2983
dne 2984
mp 2782 2979 2985
intro 2986
mp 2779 453 453
intro 2988
intro 2989
mp 2784 453 2990
intro 2991
dne 2992
mp 2779 2987 2993
intro 2994
= 2839 8
imp 2996 83
all 2997
imp 2998 83
+ 1934 116
= 3000 1907
imp 3001 83
imp 2999 3002
imp 3003 83
subst 3004 297 173 453 453
mp 2785 2995 3005
mp 2775 453 3006
intro 3007
gen 3008
mp 2738 2771 3009
intro 3010
dne 3011
intro 3012
intro 3013
gen 3014
gen 3015
gen 3016
gen 3017
gen 3018
gen 3019
mp 351 2735 3020
intro 3021
* 298 20
+ 3023 116
s 3024
+ 3025 0
= 3026 3024
imp 3027 83
all 3028
imp 3029 83
spec 161 304 453
* 298 8
+ 3032 101
+ 3033 0
= 3034 3024
imp 3035 83
all 3036
imp 3037 83
= 3026 3033
imp 3039 83
all 3040
imp 3041 83
* 2894 101
+ 3043 297
s 3044
+ 3045 0
* 2894 20
+ 3047 116
= 3046 3048
imp 3049 83
all 3050
imp 3051 83
+ 3048 0
= 3053 8
imp 3054 83
all 3055
imp 3056 83
= 3046 8
imp 3058 83
all 3059
imp 3060 83
imp 3057 3061
imp 3052 3062
* 2908 116
+ 3064 423
s 3065
+ 3066 0
= 3067 20
imp 3068 83
all 3069
imp 3070 83
= 3067 8
imp 3072 83
all 3073
imp 3074 83
imp 97 3075
imp 3071 3076
all 3077
s 304
spec 114 3079 453
spec 3078 307 3080
spec 3063 304 3081
+ 3023 298
+ 3083 0
= 3084 3033
imp 3085 83
all 3086
imp 3087 83
= 3026 3083
imp 3089 83
all 3090
imp 3091 83
+ 3043 2894
= 3046 3093
imp 3094 83
all 3095
imp 3096 83
+ 3093 0
= 3098 8
imp 3099 83
all 3100
imp 3101 83
imp 3102 3061
imp 3097 3103
+ 303 295
spec 3078 3105 3080
spec 3104 307 3106
+ 3023 295
+ 3108 0
= 3109 3083
imp 3110 83
all 3111
imp 3112 83
= 3026 3108
imp 3114 83
all 3115
imp 3116 83
+ 3043 298
= 3046 3118
imp 3119 83
all 3120
imp 3121 83
+ 3118 0
= 3123 8
imp 3124 83
all 3125
imp 3126 83
imp 3127 3061
imp 3122 3128
+ 303 208
spec 3078 3130 3080
spec 3129 3105 3131
= 3079 3130
= 3025 0
imp 3134 3061
spec 99 3079 453
spec 3135 3130 3136
= 0 3108
addS 303 101
law 3139
refl 3130
law 3141
subst 3138 3130 3079 3140 3142
mp 3133 3137 3143
mp 3117 3132 3144
+ 3023 0
= 3146 3023
imp 3147 83
all 3148
imp 3149 83
+ 3043 0
= 3151 3043
imp 3152 83
all 3153
imp 3154 83
+ 3043 8
= 3123 3156
imp 3157 83
all 3158
imp 3159 83
imp 2999 3160
imp 3155 3161
+ 3064 0
= 3163 3064
imp 3164 83
all 3165
imp 3166 83
+ 3064 20
+ 3168 0
+ 3064 8
= 3169 3170
imp 3171 83
all 3172
imp 3173 83
imp 97 3174
imp 3167 3175
all 3176
s 2037
* 3178 297
+ 3179 0
= 3180 101
imp 3181 83
all 3182
imp 3183 83
+ 3179 20
+ 3185 0
= 3186 124
imp 3187 83
all 3188
imp 3189 83
imp 97 3190
imp 3184 3191
all 3192
all 3193
spec 133 303 453
spec 3194 303 3195
spec 3177 208 3196
spec 3162 295 3197
spec 86 303 453
mp 3150 3198 3199
mp 302 3200 453
mp 3113 3145 3201
mp 3092 3107 3202
+ 3032 0
= 3204 3033
imp 3205 83
all 3206
imp 3207 83
= 3084 3032
imp 3209 83
all 3210
imp 3211 83
= 3098 3047
imp 3213 83
all 3214
imp 3215 83
+ 3047 0
= 3217 8
imp 3218 83
all 3219
imp 3220 83
imp 3221 3102
imp 3216 3222
+ 3064 2908
+ 3224 0
= 3225 20
imp 3226 83
all 3227
imp 3228 83
= 3225 8
imp 3230 83
all 3231
imp 3232 83
imp 97 3233
imp 3229 3234
all 3235
spec 114 3105 453
spec 3236 306 3237
spec 3223 307 3238
* 298 148
+ 3240 0
= 3241 3032
imp 3242 83
all 3243
imp 3244 83
= 3084 3240
imp 3246 83
all 3247
imp 3248 83
* 2894 208
= 3098 3250
imp 3251 83
all 3252
imp 3253 83
+ 3250 0
= 3255 8
imp 3256 83
all 3257
imp 3258 83
imp 3259 3102
imp 3254 3260
* 295 9
spec 3236 3262 3237
spec 3261 306 3263
= 3105 3262
= 3083 0
imp 3266 3102
spec 99 3105 453
spec 3267 3262 3268
= 0 3240
mulS 295 8
law 3271
refl 3262
law 3273
subst 3270 3262 3105 3272 3274
mp 3265 3269 3275
mp 3249 3264 3276
= 2839 298
imp 3278 83
all 3279
imp 3280 83
= 2895 2894
imp 3282 83
all 3283
imp 3284 83
* 2894 8
= 3255 3286
imp 3287 83
all 3288
imp 3289 83
imp 1448 3290
imp 3285 3291
= 2909 2908
imp 3293 83
all 3294
imp 3295 83
* 2908 20
+ 3297 0
* 2908 8
= 3298 3299
imp 3300 83
all 3301
imp 3302 83
imp 97 3303
imp 3296 3304
all 3305
+ 3178 0
= 3307 101
imp 3308 83
all 3309
imp 3310 83
* 3178 20
+ 3312 0
= 3313 137
imp 3314 83
all 3315
imp 3316 83
imp 97 3317
imp 3311 3318
all 3319
all 3320
spec 146 295 453
spec 3321 295 3322
spec 3306 9 3323
spec 3292 0 3324
spec 86 295 453
mp 3281 3325 3326
mp 166 3327 453
mp 3245 3277 3328
mp 3212 3239 3329
= 307 307
spec 3206 20 453
refl 307
law 3333
mp 3331 3332 3334
intro 3335
mp 3208 3330 3336
mp 3088 3203 3337
mp 3042 3082 3338
= 307 304
= 3033 0
imp 3341 3057
spec 99 307 453
spec 3342 304 3343
= 0 3024
refl 304
law 3346
subst 3345 304 297 453 3347
subst 3341 297 304 3348 453
mp 3340 3344 3349
mp 3038 3339 3350
mp 3030 3031 3351
intro 3352
mp 166 3353 2184
intro 3354
dne 3355
intro 3356
intro 3357
intro 3358
gen 3359
gen 3360
gen 3361
gen 3362
gen 3363
gen 3364
mp 317 3022 3365
intro 3366
= 0 8
imp 3368 83
spec 190 0 453
spec 189 8 3370
imp 110 83
imp 3372 397
spec 186 8 453
spec 3373 0 3374
mp 180 3375 453
mp 184 3371 3376
imp 340 110
spec 99 8 453
spec 3378 0 3379
refl 0
law 3381
subst 3368 0 8 453 3382
mp 93 3380 3383
mp 97 453 3384
intro 3385
mp 3369 3377 3386
intro 3387
gen 3388
gen 3389
mp 294 3367 3390
intro 3391
= 231 116
imp 3393 83
imp 230 3394
imp 3395 83
imp 3396 83
all 3397
imp 3398 83
imp 3399 83
all 3400
imp 3401 83
imp 200 3402
spec 243 8 453
spec 3403 0 3404
spec 2438 0 2439
spec 91 0 453
mp 91 3406 3407
subst 171 1 0 453 1380
mp 171 453 3409
intro 3410
mp 2436 3408 3411
mp 200 3405 3412
imp 2206 83
imp 2250 171
imp 338 83
all 3416
imp 3417 83
imp 2255 3418
imp 3419 83
imp 3415 3420
imp 3421 83
imp 3422 83
all 3423
imp 3424 83
spec 3423 8 453
imp 261 2410
imp 338 2306
all 3428
imp 2420 2334
all 3430
all 3431
spec 272 101 453
spec 3432 20 3433
spec 3429 8 3434
spec 3427 0 3435
mp 235 3436 453
mp 268 3426 3437
intro 3438
mp 3425 453 3439
intro 3440
gen 3441
mp 237 453 3442
intro 3443
dne 3444
mp 3414 453 3445
intro 3446
gen 3447
mp 240 3413 3448
intro 3449
dne 3450
mp 285 453 3451
intro 3452
imp 171 1374
* 8 1
+ 3455 0
= 3456 20
imp 3457 83
imp 291 3458
imp 3459 83
imp 3460 83
all 3461
imp 3462 83
imp 200 3463
imp 3464 83
imp 3454 3465
imp 3466 83
spec 283 1 453
intro 1380
mp 3454 453 3469
imp 200 2436
spec 169 1 453
spec 3471 0 3472
mp 200 3473 453
subst 3368 0 1 453 3382
mp 1364 3474 3475
intro 3476
dne 3477
intro 3478
mp 3464 3470 3479
intro 3480
mp 3467 3468 3481
intro 3482
mp 285 453 3483
intro 3484
mp 172 3453 3485
intro 3486
dne 3487
gen 3488
gen 3489
mp 287 3392 3490
intro 3491
spec 3471 20 3472
= 196 148
imp 3494 83
all 3495
imp 3496 83
imp 166 200
imp 3497 3498
spec 2756 173 2757
spec 3499 20 3500
spec 2760 0 2761
mp 91 3502 3407
mp 206 3501 3503
mp 230 453 453
intro 3505
intro 3506
mp 234 453 3507
intro 3508
dne 3509
mp 230 3504 3510
mp 251 3493 3511
refl 20
law 3513
subst 352 20 1 453 3514
mp 2430 3512 3515
intro 3516
dne 3517
intro 3518
mp 247 453 3519
spec 262 0 453
mp 235 3521 453
intro 3522
intro 3523
mp 265 3520 3524
intro 3525
intro 3526
gen 3527
gen 3528
gen 3529
gen 3530
mp 273 3492 3531
intro 3532
spec 201 0 453
mp 200 3534 453
imp 2200 83
all 3536
imp 3537 83
imp 2213 83
all 3539
imp 3540 83
refl 8
law 3542
subst 380 8 173 453 3543
= 10 148
imp 3545 83
all 3546
imp 3547 83
+ 2832 8
= 3549 116
imp 3550 83
all 3551
imp 3552 83
imp 3553 83
imp 3548 3554
imp 3555 83
imp 3556 83
all 3557
spec 225 0 453
spec 224 20 3559
= 10 295
imp 3561 83
all 3562
imp 3563 83
+ 2844 0
= 3565 297
imp 3566 83
imp 3564 3567
imp 3568 83
imp 3569 83
all 3570
imp 3571 83
imp 3572 83
all 3573
imp 3574 83
= 10 298
imp 3576 83
all 3577
imp 3578 83
+ 303 0
= 3580 423
imp 3581 83
imp 3579 3582
imp 3583 83
imp 3584 83
all 3585
imp 3586 83
imp 3587 83
all 3588
imp 3589 83
spec 3588 0 453
= 149 208
imp 3592 83
all 3593
imp 3594 83
imp 3595 3551
imp 3596 83
spec 3570 8 453
mp 3595 453 453
mp 3550 3599 453
intro 3600
mp 3597 3598 3601
intro 3602
mp 3572 3591 3603
intro 3604
mp 3590 453 3605
intro 3606
gen 3607
mp 3552 453 3608
intro 3609
dne 3610
intro 3611
mp 3553 453 453
intro 3613
intro 3614
mp 3555 453 3615
intro 3616
dne 3617
mp 3553 3612 3618
intro 3619
mp 3548 453 453
intro 3621
intro 3622
mp 3555 453 3623
intro 3624
dne 3625
mp 3548 3620 3626
intro 3627
mp 3556 3628 453
mp 3575 453 3629
intro 3630
gen 3631
mp 3558 3560 3632
intro 3633
dne 3634
subst 3541 173 8 3544 3635
mp 3538 453 3636
intro 3637
gen 3638
mp 176 3535 3639
intro 3640
dne 3641
intro 3642
gen 3643
gen 3644
mp 244 3533 3645
intro 3646
= 214 148
imp 3648 83
all 3649
imp 3650 83
imp 3651 83
imp 212 3652
imp 3653 83
imp 3654 83
all 3655
imp 3656 83
imp 224 3657
all 3658
= 3549 1
imp 3660 83
all 3661
imp 3662 83
imp 3663 83
imp 3548 3664
imp 3665 83
imp 3666 83
all 3667
imp 3668 83
ind 224
+ 58 1
= 3671 1
imp 3672 83
all 3673
imp 3674 83
imp 3675 83
imp 206 3676
imp 3677 83
spec 3667 1 453
spec 206 0 453
mp 206 453 3680
* 173 1
+ 3682 1
= 3683 1
spec 3673 1 453
* 9 1
+ 3686 1
= 3687 0
mul0 173
law 3689
add0 3682
law 3691
subst 3688 3682 1 3690 3692
mp 3684 3685 3693
intro 3694
mp 3675 3681 3695
intro 3696
mp 3678 3679 3697
intro 3698
mp 3669 3670 3699
+ 306 8
= 3701 208
imp 3702 83
all 3703
imp 3704 83
imp 3705 83
imp 3564 3706
imp 3707 83
imp 3708 83
all 3709
imp 3710 83
mp 218 453 453
intro 3712
intro 3713
mp 220 453 3714
intro 3715
dne 3716
* 298 0
+ 3718 8
= 3719 295
imp 3720 83
all 3721
imp 3722 83
imp 3723 83
imp 3579 3724
imp 3725 83
imp 3726 83
all 3727
imp 3728 83
= 9 208
imp 3730 83
s 148
+ 3732 0
= 3733 295
imp 3734 83
all 3735
imp 3736 83
+ 306 148
= 3738 208
imp 3739 83
all 3740
imp 3741 83
imp 3742 83
imp 3737 3743
imp 3744 83
spec 3727 9 453
= 149 295
imp 3747 83
all 3748
imp 3749 83
imp 760 83
s 208
+ 3752 0
= 3753 8
imp 3754 83
all 3755
imp 3756 83
imp 3751 3757
imp 1448 3758
spec 190 9 453
spec 3759 208 3760
mp 3750 3761 453
mp 3731 3762 453
mp 3737 453 3763
+ 213 9
= 3765 148
spec 3740 0 453
+ 303 148
= 3768 0
s 214
+ 303 20
s 3771
= 3772 173
refl 3770
law 3774
subst 3773 214 20 453 3775
addS 213 8
law 3777
subst 3769 3770 148 3776 3778
mp 3766 3767 3779
intro 3780
mp 3742 3764 3781
intro 3782
mp 3745 3746 3783
intro 3784
mp 3729 453 3785
intro 3786
+ 306 1
= 3788 208
imp 3789 83
all 3790
imp 3791 83
imp 3792 83
imp 2747 3793
imp 3794 83
spec 3727 1 453
spec 206 101 453
mp 2747 453 3797
* 208 173
+ 3799 1
= 3800 148
spec 3790 173 453
+ 3262 1
= 3803 0
+ 213 208
= 3105 0
+ 64 0
+ 64 148
= 3807 3808
= 0 295
= 0 148
refl 9
law 3812
subst 3811 9 208 453 3813
refl 208
law 3815
subst 3810 208 9 3814 3816
+ 58 9
refl 3818
law 3819
subst 3809 9 208 3817 3820
subst 3806 3765 148 3779 3821
mulS 208 0
law 3823
add0 3799
law 3825
subst 3804 3799 3805 3824 3826
subst 3804 3805 148 3822 3827
mp 3801 3802 3828
intro 3829
mp 3792 3798 3830
intro 3831
mp 3795 3796 3832
intro 3833
mp 3729 453 3834
intro 3835
mp 3731 3787 3836
intro 3837
dne 3838
mp 3729 453 3839
intro 3840
gen 3841
mp 217 3717 3842
intro 3843
dne 3844
intro 3845
mp 212 453 453
intro 3847
intro 3848
mp 220 453 3849
intro 3850
dne 3851
mp 212 3846 3852
mp 3711 453 3853
intro 3854
gen 3855
mp 223 453 3856
intro 3857
dne 3858
intro 3859
gen 3860
mp 3659 3700 3861
gen 3862
mp 226 3647 3863
intro 3864
gen 3503
mp 207 3865 3866
intro 3867
spec 178 0 453
mp 172 3869 3477
intro 3870
gen 3871
mp 202 3868 3872
intro 3873
= 149 20
imp 3875 83
all 3876
imp 3877 83
spec 161 8 453
= 318 20
imp 3880 83
all 3881
imp 3882 83
imp 97 1448
imp 3883 3884
= 296 20
imp 3886 83
all 3887
imp 3888 83
imp 97 2751
imp 3889 3890
all 3891
spec 114 9 453
spec 3892 0 3893
spec 3885 8 3894
imp 341 1448
imp 110 3896
spec 190 8 453
spec 3897 0 3898
mp 97 3899 453
mp 167 3900 453
mp 166 3895 3901
mp 184 3902 453
mp 3878 3879 3903
intro 3904
dne 3905
intro 3906
intro 3907
gen 3908
gen 3909
mp 195 3874 3910
intro 3911
mp 172 3869 453
= 296 101
imp 3914 83
all 3915
imp 3916 83
spec 3915 0 453
+ 295 8
= 3919 0
= 0 122
refl 124
law 3922
subst 3921 124 20 453 3923
subst 352 20 124 3924 3514
= 3919 117
+ 54 2167
+ 101 173
+ 116 9
= 0 3929
= 3929 0
+ 101 196
+ 116 821
= 3933 0
+ 54 102
+ 116 8
+ 54 3936
= 3937 196
= 117 2089
spec 18 101 453
spec 3939 0 3940
refl 3935
law 3942
subst 3938 102 2167 3941 3943
+ 116 196
+ 54 117
= 3945 3946
+ 297 11
+ 8 1419
= 3948 3949
all 3950
spec 37 101 453
spec 3951 54 3952
spec 3947 0 3953
subst 3934 3935 3927 3944 3954
= 3929 117
refl 3928
law 3957
subst 3956 173 196 2156 3958
subst 3931 3932 3927 3955 3959
subst 3930 3928 3927 3960 3958
+ 933 0
+ 54 116
+ 3963 8
= 3964 0
+ 3963 0
= 3966 3946
+ 821 0
+ 54 11
= 3968 3969
all 3970
spec 26 54 453
spec 3971 101 3972
spec 3967 0 3973
subst 3965 3935 3927 3944 3974
= 3919 16
= 295 0
spec 3939 54 3940
= 0 1807
= 1807 0
+ 101 1
s 3981
+ 116 1
s 3983
= 3984 173
add0 101
law 3986
refl 3982
law 3988
subst 3985 3981 101 3987 3989
addS 101 1
law 3991
subst 3980 3982 208 3990 3992
refl 1782
law 3994
subst 3979 1782 208 3993 3995
subst 3977 1782 933 3978 3996
refl 318
law 3998
subst 3976 208 933 3997 3999
subst 3920 3962 3927 3975 4000
subst 3920 3927 3928 3961 4001
subst 3926 173 8 3544 4002
subst 3920 124 20 3925 4003
mp 3880 3918 4004
intro 4005
mp 3917 453 4006
intro 4007
gen 4008
mp 176 3913 4009
intro 4010
dne 4011
mp 3883 453 4012
intro 4013
= 101 102
= 0 3981
+ 20 1
add0 20
law 4018
refl 4017
law 4020
subst 4016 4017 20 4019 4021
subst 4015 1 0 3475 4022
subst 1349 28 8 453 4023
mp 40 453 4024
intro 4025
dne 4026
mp 3883 453 4027
intro 4028
mp 172 4014 4029
intro 4030
dne 4031
mp 3883 453 4032
intro 4033
gen 4034
mp 96 453 4035
intro 4036
dne 4037
intro 4038
intro 4039
gen 4040
gen 4041
mp 191 3912 4042
intro 4043
= 11 148
imp 4045 83
all 4046
imp 4047 83
imp 402 4048
all 4049
imp 186 4050
all 4051
imp 91 83
imp 4053 450
all 4054
ind 186
mp 91 453 3407
intro 4057
dne 4058
intro 4059
gen 4060
mp 4055 4056 4061
= 28 208
imp 4063 83
all 4064
imp 4065 83
= 11 295
imp 4067 83
all 4068
imp 4069 83
spec 155 0 453
spec 154 20 4071
= 117 8
imp 4073 83
all 4074
imp 4075 83
imp 4076 83
imp 4077 2821
spec 4078 0 453
imp 4076 2779
spec 155 20 453
spec 4080 0 4081
mp 110 4082 453
subst 2751 173 8 3544 4083
mp 3883 453 4084
intro 4085
mp 3372 4079 4086
mp 397 4072 4087
subst 4070 173 8 3544 4088
mp 4066 453 4089
intro 4090
gen 4091
mp 176 3913 4092
intro 4093
dne 4094
mp 4048 453 4095
intro 4096
= 11 208
imp 4098 83
all 4099
imp 4100 83
spec 91 9 453
subst 4101 1 0 3475 4102
mp 4048 453 4103
intro 4104
mp 172 4097 4105
intro 4106
dne 4107
intro 4108
gen 4109
intro 4110
gen 4111
mp 4052 4062 4112
mp 187 4044 4113
intro 4114
= 173 1
imp 4116 83
= 9 173
imp 4118 83
all 4119
imp 4120 83
imp 4117 4121
imp 178 4122
all 4123
imp 1374 83
= 1 173
imp 4126 83
all 4127
imp 4128 83
imp 4125 4129
ind 178
mp 1374 453 1380
intro 4132
dne 4133
intro 4134
mp 4130 4131 4135
= 173 173
spec 4119 0 453
refl 173
law 4139
mp 4137 4138 4140
intro 4141
intro 4142
intro 4143
gen 4144
mp 4124 4136 4145
mp 179 4115 4146
intro 4147
mp 166 3895 453
spec 99 0 453
spec 98 8 4150
subst 380 8 0 453 3543
mp 3368 4151 4152
mp 184 4149 4153
mp 3878 3879 4154
intro 4155
intro 4156
gen 4157
gen 4158
mp 170 4148 4159
intro 4160
nz 0
law 4162
= 511 782
= 1491 2
= 9 1
imp 4165 4166
+ 0 148
= 4168 16
= 148 8
imp 4169 4170
all 4171
spec 49 173 453
spec 4172 1 4173
spec 4167 8 4174
+ 148 8
= 4176 0
= 0 4017
refl 782
law 4179
subst 4178 782 8 784 4180
subst 4177 8 782 4181 453
+ 54 16
= 0 4176
+ 960 8
= 4185 0
+ 54 21
= 4187 196
spec 2373 0 2374
refl 3969
law 4190
subst 4188 11 16 4189 4191
+ 960 0
+ 54 28
= 4193 4194
spec 3971 8 3972
spec 4195 0 4196
subst 4186 3969 4183 4192 4197
= 4176 16
spec 2373 54 2374
= 0 1778
= 1778 0
s 4017
= 4203 173
refl 2145
law 4205
subst 4204 782 8 784 4206
addS 8 1
law 4208
subst 4202 2145 9 4207 4209
refl 2141
law 4211
subst 4201 2141 9 4210 4212
subst 760 2141 821 4200 4213
refl 10
law 4215
subst 4199 9 821 4214 4216
subst 4177 3968 4183 4198 4217
subst 4184 10 4183 4218 4216
+ 8 196
+ 20 821
= 4221 0
+ 20 196
= 4223 4194
+ 101 11
+ 8 102
= 4225 4226
all 4227
spec 37 8 453
spec 4228 54 4229
spec 4224 0 4230
subst 4222 3969 4183 4192 4231
= 468 28
subst 4233 173 196 2156 1045
subst 526 4220 4183 4232 4234
subst 526 4183 10 4219 4235
subst 526 10 782 4182 4236
mp 4164 4175 4237
mp 4116 4163 4238
mp 83 453 4239
intro 4240
gen 4241
mp 159 453 4242
intro 4243
dne 4244
intro 4245
gen 4246
mp 162 4161 4247
intro 4248
spec 2810 0 453
+ 208 8
= 4251 173
= 0 124
refl 28
law 4254
subst 4253 28 8 453 4255
subst 380 8 28 4256 3543
= 4251 0
+ 54 45
s 28
s 124
= 0 4261
= 4261 0
+ 45 54
+ 8 101
+ 4265 54
= 4266 0
+ 0 960
= 4220 3969
spec 37 0 453
spec 36 54 4270
spec 4269 20 4271
+ 0 1778
+ 8 1782
= 4274 11
= 102 2167
spec 18 20 453
spec 4276 54 4277
refl 4273
law 4279
subst 4275 1778 960 4278 4280
+ 4265 0
= 4282 4226
spec 26 0 453
spec 25 20 4284
spec 4283 54 4285
subst 4267 4273 4268 4281 4286
subst 4267 4268 4259 4272 4287
s 45
= 0 4266
+ 45 1
s 4291
+ 4265 1
s 4293
= 4294 173
add0 45
law 4296
refl 4292
law 4298
subst 4295 4291 45 4297 4299
addS 45 1
law 4301
subst 4267 4292 4289 4300 4302
refl 4264
law 4304
subst 4290 4264 4289 4303 4305
= 4261 173
spec 4276 0 4277
refl 4260
law 4309
subst 4307 28 45 4308 4310
subst 4263 4289 4264 4306 4311
subst 4263 4264 4259 4288 4312
subst 4262 4260 4259 4313 4310
+ 933 8
= 4315 0
+ 54 124
= 4317 196
refl 4194
law 4319
subst 4318 28 45 4308 4320
= 3962 3935
spec 3971 20 3972
spec 4322 0 4323
subst 4316 4194 4259 4321 4324
= 4251 16
= 0 1782
= 1782 0
= 3982 173
refl 4203
law 4330
subst 4329 4017 20 4019 4331
addS 20 1
law 4333
subst 4328 4203 148 4332 4334
refl 1778
law 4336
subst 4327 1778 148 4335 4337
subst 1569 1778 960 4278 4338
refl 149
law 4340
subst 4326 148 960 4339 4341
subst 4258 4193 4259 4325 4342
subst 4258 4259 4260 4314 4343
subst 4252 28 8 4257 4344
mp 150 4250 4345
intro 4346
mp 2812 453 4347
intro 4348
gen 4349
mp 96 453 4350
intro 4351
dne 4352
intro 4353
gen 4354
gen 4355
mp 156 4249 4356
intro 4357
* 297 101
+ 4359 0
= 4360 135
imp 4361 83
all 4362
imp 4363 83
* 423 116
+ 4365 0
= 4366 4359
imp 4367 83
all 4368
imp 4369 83
* 8 101
+ 4371 2269
+ 4359 4372
= 4373 135
spec 4368 4372 453
* 20 116
+ 4376 64
+ 4365 4377
= 4378 2364
+ 297 8
+ 423 20
= 0 4381
refl 4380
law 4383
subst 4382 4380 116 453 4384
subst 2307 116 4380 4385 2943
* 4381 8
+ 4376 4387
+ 4365 4388
* 4381 0
= 4389 4390
= 0 3936
refl 102
law 4393
subst 4392 102 20 453 4394
subst 352 20 102 4395 3514
= 4389 0
* 101 297
+ 4371 4398
+ 1934 4399
+ 64 4400
* 4380 102
* 4381 3936
= 0 4403
= 4403 0
+ 8 297
* 4406 2167
+ 20 423
+ 8 116
* 4408 4409
= 4410 0
+ 64 4371
+ 1934 4398
+ 4412 4413
* 8 20
+ 4415 4376
* 116 423
+ 1942 4417
+ 4416 4418
= 4419 0
+ 4371 4413
+ 64 4421
+ 4376 4418
+ 4415 4423
+ 4415 0
= 4424 4425
+ 4376 1981
+ 4376 0
+ 1942 4428
= 4427 4429
+ 4398 11
+ 4398 0
+ 8 4432
= 4431 4433
all 4434
spec 37 4371 453
spec 4435 1934 4436
spec 4430 4398 4437
refl 4422
law 4439
subst 4426 4421 4400 4438 4440
+ 4416 0
+ 4415 4428
= 4442 4443
* 20 101
+ 4445 8
+ 4446 0
+ 4445 11
= 4447 4448
all 4449
spec 26 64 453
spec 4450 4371 4451
spec 4444 4413 4452
subst 4420 4422 4401 4441 4453
* 8 2167
* 297 2167
+ 4455 4456
* 20 4409
* 423 4409
+ 4458 4459
= 4460 0
+ 4412 4456
+ 4416 4459
= 4463 4442
= 4459 0
+ 430 4359
+ 1910 4365
= 4467 0
+ 1934 4359
+ 1942 4365
= 4470 1981
spec 1993 101 1994
refl 4469
law 4473
subst 4471 4359 4398 4472 4474
+ 0 4365
= 4467 4476
refl 4466
law 4478
subst 4477 430 1934 1995 4479
subst 4468 4469 4413 4475 4480
* 423 11
+ 1910 428
= 4482 4483
* 1907 11
+ 1908 1983
= 4485 4486
all 4487
spec 74 297 453
spec 4488 0 4489
spec 4484 101 4490
subst 4465 4466 4413 4481 4491
refl 4462
law 4493
subst 4464 4456 4413 4492 4494
+ 0 4459
= 4460 4496
= 4458 0
+ 59 4371
+ 69 4376
+ 0 4376
= 4500 4501
= 70 2359
spec 66 8 453
spec 4503 0 4504
refl 4499
law 4506
subst 4502 59 64 4505 4507
* 101 11
+ 137 354
= 4509 4510
all 4511
spec 74 8 453
spec 4512 0 4513
spec 72 101 4514
subst 4498 4499 4412 4508 4515
refl 4457
law 4517
subst 4497 4455 4412 4516 4518
subst 4461 4462 4414 4495 4519
* 4408 0
+ 70 428
= 4521 4522
* 124 0
+ 354 59
= 4524 4525
all 4526
spec 80 8 453
spec 4527 297 4528
spec 4523 2167 4529
subst 4411 4457 4414 4520 4530
subst 4411 4414 4401 4454 4531
* 4406 102
* 4408 3936
= 4534 4521
refl 4533
law 4536
subst 4535 102 2167 3941 4537
* 0 3936
= 4403 4539
+ 0 423
= 2063 4541
spec 18 297 453
spec 4542 8 4543
refl 4402
law 4545
subst 4540 4380 4406 4544 4546
subst 4405 4533 4407 4538 4547
subst 4405 4407 4401 4532 4548
subst 4404 4402 4401 4549 4546
+ 1934 4371
+ 64 4551
+ 4398 4552
+ 1942 4376
+ 4415 4554
+ 4417 4555
= 4556 0
+ 4398 4551
+ 64 4558
+ 4417 4554
+ 4415 4560
= 4561 4425
= 4560 0
+ 4398 4371
+ 1934 4564
+ 4417 4376
+ 1942 4566
= 4567 1981
+ 4417 0
+ 0 4417
= 4569 4570
spec 18 4398 453
spec 4571 4371 4572
refl 4565
law 4574
subst 4568 4564 4399 4573 4575
+ 4417 1981
+ 1942 4569
= 4577 4578
* 297 1907
+ 4580 11
+ 4580 0
+ 8 4582
= 4581 4583
all 4584
spec 37 4398 453
spec 4585 1934 4586
spec 4579 4371 4587
subst 4563 4565 4400 4576 4588
refl 4559
law 4590
subst 4562 4558 4400 4589 4591
+ 4417 4425
+ 4415 4569
= 4593 4594
spec 4585 64 4586
spec 4595 4551 4596
subst 4557 4559 4401 4592 4597
* 4380 0
+ 4371 4599
+ 4398 4600
+ 4417 4388
= 4602 4569
= 4388 0
+ 64 1934
+ 4371 4605
+ 4415 1942
+ 4376 4607
= 4608 0
+ 4371 1934
+ 64 4610
+ 4376 1942
+ 4415 4612
= 4613 4425
= 4428 4501
spec 18 4371 453
spec 4615 1934 4616
refl 4611
law 4618
subst 4614 4610 4551 4617 4619
+ 4376 4425
= 4621 4443
spec 4435 64 4436
spec 4622 1934 4623
subst 4609 4611 4552 4620 4624
= 4388 4428
= 4387 0
* 4406 0
* 4408 8
= 4629 0
+ 59 430
+ 69 1910
= 4632 0
+ 64 430
+ 4415 1910
= 4635 4425
refl 4634
law 4637
subst 4636 430 1934 1995 4638
+ 0 1910
= 4632 4640
refl 4631
law 4642
subst 4641 59 64 4505 4643
subst 4633 4634 4605 4639 4644
spec 4523 0 4529
subst 4630 4631 4605 4645 4646
= 4387 64
refl 4599
law 4649
subst 4648 4380 4406 4544 4650
subst 4627 4628 4605 4647 4651
refl 4600
law 4653
subst 4626 4599 4605 4652 4654
subst 4604 4606 4552 4625 4655
refl 4601
law 4657
subst 4603 4600 4552 4656 4658
+ 0 4388
= 4389 4660
+ 4359 4600
refl 4662
law 4663
subst 4661 4359 4398 4472 4664
subst 4397 4601 4553 4659 4665
subst 4397 4553 4401 4598 4666
subst 4397 4401 4402 4550 4667
subst 4391 102 20 4396 4668
subst 4379 4380 116 4386 4669
mp 4374 4375 4670
intro 4671
mp 4370 453 4672
intro 4673
gen 4674
mp 105 453 4675
intro 4676
dne 4677
mp 4364 453 4678
intro 4679
gen 4680
mp 120 453 4681
intro 4682
dne 4683
intro 4684
intro 4685
gen 4686
gen 4687
gen 4688
gen 4689
mp 147 4358 4690
intro 4691
+ 297 101
+ 4693 0
= 4694 122
imp 4695 83
all 4696
imp 4697 83
+ 423 116
+ 4699 0
= 4700 4693
imp 4701 83
all 4702
imp 4703 83
+ 4693 11
= 4705 122
spec 4702 11 453
+ 4699 21
= 4708 2167
+ 4381 0
= 4708 4710
= 4708 0
+ 101 297
+ 8 4713
+ 0 4714
+ 4380 102
+ 4381 3936
= 0 4717
= 4717 0
+ 4406 2167
+ 4408 4409
= 4721 0
+ 0 4713
+ 8 4723
spec 4228 0 4229
spec 35 4713 4725
+ 297 2167
+ 8 4727
+ 423 4409
+ 20 4729
= 4730 28
= 4729 0
+ 0 4693
+ 8 4699
= 4734 11
spec 4542 101 4543
refl 4733
law 4737
subst 4735 4693 4713 4736 4738
+ 1907 11
+ 8 2013
= 4740 4741
all 4742
spec 37 297 453
spec 4743 0 4744
spec 2065 101 4745
subst 4732 4733 4723 4739 4746
refl 4728
law 4748
subst 4731 4727 4723 4747 4749
+ 4408 0
+ 20 2063
= 4751 4752
+ 124 0
= 4754 4225
all 4755
spec 26 8 453
spec 4756 297 4757
spec 4753 2167 4758
subst 4722 4728 4724 4750 4759
subst 4722 4724 4715 4726 4760
+ 4406 102
+ 4408 3936
= 4763 4751
refl 4762
law 4765
subst 4764 102 2167 3941 4766
+ 0 3936
= 4717 4768
refl 4716
law 4770
subst 4769 4380 4406 4544 4771
subst 4719 4762 4720 4767 4772
subst 4719 4720 4715 4761 4773
subst 4718 4716 4715 4774 4771
+ 4713 16
+ 116 423
+ 4777 2161
= 4778 0
+ 0 4406
+ 101 4780
+ 8 4408
+ 116 4782
= 4783 0
+ 101 4406
+ 0 4785
+ 116 4408
+ 8 4787
= 4788 11
+ 116 28
+ 20 117
= 4790 4791
spec 3951 8 3952
spec 4792 297 4793
refl 4786
law 4795
subst 4789 4785 4714 4794 4796
+ 116 11
+ 8 117
= 4798 4799
spec 3951 0 3952
spec 4800 4406 4801
subst 4784 4786 4715 4797 4802
+ 297 16
+ 101 4804
+ 423 2161
+ 116 4806
= 4807 117
= 4806 0
+ 0 4380
+ 8 4381
= 4811 11
refl 4810
law 4813
subst 4812 4380 4406 4544 4814
spec 2065 8 4745
subst 4809 4810 4780 4815 4816
refl 4805
law 4818
subst 4808 4804 4780 4817 4819
+ 4777 0
+ 116 2063
= 4821 4822
+ 4380 0
= 4824 3948
all 4825
spec 26 101 453
spec 4826 297 4827
spec 4823 16 4828
subst 4779 4805 4781 4820 4829
subst 4779 4781 4715 4803 4830
+ 4713 11
+ 4777 21
= 4833 4821
refl 4832
law 4835
subst 4834 11 16 4189 4836
+ 0 21
= 4708 4838
refl 4705
law 4840
subst 4839 4693 4713 4736 4841
subst 4712 4832 4776 4837 4842
subst 4712 4776 4715 4831 4843
subst 4712 4715 4716 4775 4844
subst 4711 102 20 4396 4845
subst 4709 4380 116 4386 4846
mp 4706 4707 4847
intro 4848
mp 4704 453 4849
intro 4850
gen 4851
mp 105 453 4852
intro 4853
dne 4854
mp 4698 453 4855
intro 4856
gen 4857
mp 120 453 4858
intro 4859
dne 4860
intro 4861
intro 4862
gen 4863
gen 4864
gen 4865
gen 4866
mp 134 4692 4867
intro 4868
= 117 20
imp 4870 83
all 4871
imp 4872 83
= 4798 20
spec 1421 11 453
+ 297 21
= 4876 0
= 4876 16
= 0 1424
refl 3936
law 4880
subst 4879 3936 101 453 4881
refl 101
law 4883
subst 2267 101 3936 4882 4884
+ 0 4409
+ 3936 0
+ 1424 8
= 0 4888
= 4888 0
+ 4409 0
+ 20 297
+ 4892 8
= 4893 0
+ 8 2089
spec 35 116 4725
+ 20 4380
= 4897 28
spec 1962 0 1963
refl 4799
law 4900
subst 4898 117 2089 4899 4901
+ 4892 0
+ 20 1419
= 4903 4904
spec 4756 116 4757
spec 4905 0 4906
subst 4894 4799 4895 4902 4907
subst 4894 4895 4886 4896 4908
= 4888 16
spec 1962 8 1963
refl 4887
law 4912
subst 4910 3936 4409 4911 4913
subst 4890 4891 4886 4909 4914
subst 4889 4887 4886 4915 4913
+ 116 16
+ 297 2161
= 4918 0
+ 8 1424
= 4920 11
refl 4768
law 4922
subst 4921 3936 4409 4911 4923
spec 2066 0 2067
spec 3950 8 4925
subst 4919 4768 4886 4924 4926
= 4876 1419
refl 4798
law 4929
subst 4928 11 16 4189 4930
subst 4877 4917 4886 4927 4931
subst 4877 4886 4887 4916 4932
subst 4878 3936 101 4885 4933
subst 4877 102 20 4396 4934
mp 4874 4875 4935
intro 4936
mp 1423 453 4937
intro 4938
gen 4939
mp 105 453 4940
intro 4941
dne 4942
mp 4873 453 4943
intro 4944
gen 4945
mp 105 453 4946
intro 4947
dne 4948
intro 4949
intro 4950
gen 4951
gen 4952
gen 4953
mp 115 4869 4954
intro 4955
= 782 0
spec 95 1 453
= 4017 0
subst 4959 8 0 453 784
mp 4957 4958 4960
intro 4961
intro 4962
gen 4963
gen 4964
mp 100 4956 4965
intro 4966
spec 89 0 453
mp 6 4968 2124
intro 4969
gen 4970
mp 92 4967 4971
intro 4972
spec 84 1 453
mp 3 4974 1008
intro 4975
gen 4976
mp 87 4973 4977
intro 4978
* 406 8
= 4980 0
* 0 21
* 8 406
= 4983 0
+ 2359 64
+ 4371 4415
= 4986 0
+ 70 64
+ 137 4415
= 4989 1923
spec 66 0 453
spec 65 8 4991
refl 4988
law 4993
subst 4990 64 59 4992 4994
+ 0 4415
= 4986 4996
spec 65 20 4991
refl 4985
law 4999
subst 4997 2359 70 4998 5000
subst 4987 4988 77 4995 5001
* 8 102
+ 4371 59
= 5003 5004
spec 74 0 453
spec 73 20 5006
spec 5005 8 5007
subst 4984 4985 77 5002 5008
* 406 0
* 0 406
= 5010 5011
spec 66 21 453
spec 5012 0 5013
subst 4981 4982 77 5009 5014
gen 5015
gen 5016
gen 5017
mp 81 4979 5018
intro 5019
* 20 511
* 20 173
+ 69 5022
= 5021 5023
imp 72 5024
all 5025
* 8 2
+ 59 3455
= 5027 5028
ind 72
* 20 782
= 5031 0
= 69 0
+ 59 1
+ 69 1
= 5035 231
* 20 1
= 0 5037
mul0 8
law 5039
refl 3455
law 5041
subst 5038 3455 1 5040 5042
refl 5034
law 5044
subst 5036 1 3455 5043 5045
= 0 5035
add0 59
law 5048
subst 5047 5034 59 5049 5045
subst 5033 5034 5028 5046 5050
= 5031 70
refl 5027
law 5053
subst 5052 2 0 1008 5054
subst 5032 59 5028 5051 5055
mp 5029 5030 5056
* 101 468
= 5058 0
* 20 12
s 21
* 101 5061
= 5062 0
+ 68 20
* 101 21
+ 5065 101
= 5066 0
+ 71 20
+ 256 137
+ 5069 101
= 5070 0
+ 70 20
+ 69 5072
+ 137 101
+ 256 5074
= 5075 257
* 101 9
= 0 5077
mulS 20 0
law 5079
refl 5022
law 5081
subst 5078 5022 5072 5080 5082
refl 5073
law 5084
subst 5076 5072 5022 5083 5085
+ 5069 0
+ 256 1923
= 5087 5088
+ 2530 0
+ 323 11
= 5090 5091
all 5092
spec 26 69 453
spec 5093 70 5094
spec 5089 20 5095
subst 5071 5073 5023 5086 5096
= 5066 2167
refl 5064
law 5099
subst 5098 68 71 453 5100
subst 5067 5068 5023 5097 5101
mulS 20 11
law 5103
subst 5063 5064 5023 5102 5104
= 5058 354
addS 8 0
law 5107
refl 5021
law 5109
subst 5106 511 12 5108 5110
subst 5059 5060 5023 5105 5111
intro 5112
gen 5113
mp 5026 5057 5114
gen 5115
gen 5116
mp 75 5020 5117
intro 5118
* 8 173
* 173 8
= 5120 5121
imp 65 5122
all 5123
* 0 1
= 5125 51
ind 65
= 3455 0
= 0 530
refl 51
law 5130
subst 5129 51 1 813 5131
mul0 0
law 5133
subst 5128 1 51 5132 5134
mp 5126 5127 5135
* 20 9
= 5137 0
+ 59 8
+ 69 20
= 5140 0
+ 64 8
* 9 20
= 0 5143
spec 62 0 453
spec 61 8 5145
refl 5121
law 5147
subst 5144 5121 5142 5146 5148
= 5140 45
refl 5139
law 5151
subst 5150 59 64 453 5152
subst 5141 5142 5121 5149 5153
mulS 8 0
law 5155
subst 5138 5139 5121 5154 5156
intro 5157
gen 5158
mp 5124 5136 5159
gen 5160
mp 67 5119 5161
intro 5162
* 9 173
+ 5120 173
= 5164 5165
imp 61 5166
all 5167
+ 5125 1
= 3682 5169
ind 61
= 3686 0
+ 3455 1
= 0 5173
add0 5125
law 5175
refl 5169
law 5177
subst 5174 5169 5125 5176 5178
= 0 3455
refl 5125
law 5181
subst 5180 5125 1 5134 5182
subst 1364 5125 5169 5179 5183
subst 5172 1 5169 5184 3690
mp 5170 5171 5185
* 148 9
= 5187 0
+ 2829 148
= 5189 0
+ 60 9
+ 69 8
+ 5192 148
= 5193 0
+ 60 8
s 5195
+ 5192 20
s 5197
= 5198 0
+ 5139 0
s 5200
+ 5140 8
s 5202
= 5203 0
+ 5139 173
+ 5140 9
= 5206 1491
= 0 5137
refl 5120
law 5209
subst 5208 5120 5139 5156 5210
refl 5205
law 5212
subst 5207 5139 5120 5211 5213
= 0 5206
addS 5139 0
law 5216
subst 5215 5205 5201 5217 5213
subst 5204 5205 5165 5214 5218
= 5198 173
+ 5192 0
+ 231 8
= 5221 5222
+ 2458 0
+ 257 8
= 5224 5225
all 5226
spec 32 59 453
spec 5227 0 5228
spec 5223 8 5229
refl 5196
law 5231
subst 5220 5195 5200 5230 5232
subst 5199 5201 5165 5219 5233
addS 60 8
law 5235
subst 5194 5196 5165 5234 5236
= 5189 4168
subst 5238 58 60 453 3820
subst 5190 5191 5165 5237 5239
mulS 9 0
law 5241
subst 5188 3818 5165 5240 5242
intro 5243
gen 5244
mp 5168 5186 5245
gen 5246
mp 63 5163 5247
intro 5248
* 54 173
= 5250 173
imp 56 5251
all 5252
* 54 1
= 5254 1
ind 56
mul0 54
law 5257
mp 5255 5256 5258
* 54 9
= 5260 0
+ 55 54
+ 521 54
= 5263 0
+ 55 1
s 5265
+ 521 1
s 5267
= 5268 0
s 55
s 521
= 5271 173
refl 5270
law 5273
subst 5272 55 0 453 5274
= 5268 173
add0 55
law 5277
refl 5266
law 5279
subst 5276 5265 55 5278 5280
subst 5269 5270 173 5275 5281
addS 55 1
law 5283
subst 5264 5266 173 5282 5284
mulS 54 0
law 5286
subst 5261 5262 173 5285 5287
intro 5288
gen 5289
mp 5253 5259 5290
mp 57 5249 5291
intro 5292
* 1 173
= 5294 1
imp 52 5295
all 5296
* 1 1
= 5298 1
ind 52
mul0 1
law 5301
mp 5299 5300 5302
* 1 9
= 5304 0
+ 530 1
= 5306 0
add0 51
law 5308
subst 5307 51 1 453 5309
mulS 1 0
law 5311
subst 5305 706 1 5310 5312
intro 5313
gen 5314
mp 5297 5303 5315
mp 53 5293 5316
intro 5317
= 102 28
= 101 20
imp 5319 5320
= 117 11
imp 5322 765
all 5323
spec 43 20 453
spec 5324 8 5325
spec 5321 0 5326
= 124 0
= 4265 0
spec 17 8 2139
subst 5329 16 11 5330 453
subst 5328 45 11 5331 4308
mp 39 5327 5332
intro 5333
gen 5334
gen 5335
gen 5336
mp 50 5318 5337
intro 5338
+ 20 173
= 5340 511
imp 5341 40
imp 41 5342
all 5343
= 782 2
imp 5345 93
ind 41
subst 4959 2 0 1008 453
subst 340 782 0 5348 4181
intro 5349
mp 5346 5347 5350
= 4260 12
inj 28 11
law 5353
+ 101 9
= 5355 0
subst 5356 511 12 5108 453
= 0 5355
addS 20 0
law 5359
refl 5340
law 5361
subst 5358 5340 4260 5360 5362
subst 4263 5340 12 5357 5363
mp 5352 5354 5364
mp 39 453 5365
intro 5366
intro 5367
gen 5368
mp 5344 5351 5369
gen 5370
gen 5371
mp 44 5339 5372
intro 5373
+ 101 21
= 5375 0
+ 406 8
= 5377 0
+ 2161 0
+ 2162 0
+ 20 102
= 5380 5381
spec 4756 20 4757
spec 5382 0 5383
= 5377 16
spec 4276 8 4277
refl 22
law 5387
subst 5385 21 2161 5386 5388
subst 5378 5379 34 5384 5389
= 0 5377
+ 101 28
= 1758 5392
= 4887 4798
all 5394
spec 26 20 453
spec 5395 8 5396
spec 5393 0 5397
subst 5391 22 23 5398 5388
subst 5376 22 34 5390 5399
gen 5400
gen 5401
gen 5402
mp 38 5374 5403
intro 5404
+ 20 16
+ 124 20
= 0 5407
spec 5395 0 5396
spec 4755 8 5409
refl 29
law 5411
subst 5408 29 5406 5410 5412
= 5375 102
refl 23
law 5415
subst 5414 11 16 4189 5416
subst 5376 5406 29 5413 5417
subst 5378 23 29 5418 5398
gen 5419
gen 5420
gen 5421
mp 33 5405 5422
intro 5423
+ 21 173
+ 20 511
= 5425 5426
imp 24 5427
all 5428
+ 11 1
+ 8 2
= 5430 5431
ind 24
+ 21 1
= 5434 0
= 21 28
= 0 782
refl 2
law 5438
subst 5437 2 0 1008 5439
refl 11
law 5441
subst 5436 0 2 5440 5442
add0 11
law 5444
subst 5435 11 5431 5443 5445
mp 5432 5433 5446
+ 406 9
= 5448 0
s 22
s 5377
= 5451 0
s 23
s 5375
= 5454 0
+ 20 12
+ 101 5061
= 5457 102
subst 525 511 12 5108 1045
refl 5456
law 5460
subst 5458 12 511 5459 5461
= 0 5457
addS 20 11
law 5464
subst 5463 5456 5453 5465 5461
subst 5455 5456 5426 5462 5466
= 5451 173
refl 5450
law 5469
subst 5468 22 23 453 5470
subst 5452 5453 5426 5467 5471
addS 21 0
law 5473
subst 5449 5450 5426 5472 5474
intro 5475
gen 5476
mp 5429 5447 5477
gen 5478
gen 5479
mp 27 5424 5480
intro 5481
+ 173 8
= 511 5483
imp 17 5484
all 5485
= 2 5
ind 17
= 0 466
refl 5
law 5490
subst 5489 5 0 2124 5491
subst 4957 0 5 5492 1008
mp 5487 5488 5493
= 5061 0
s 16
+ 9 20
= 0 5497
spec 14 0 453
spec 13 8 5499
refl 5483
law 5501
subst 5498 5483 5496 5500 5502
= 5061 173
refl 12
law 5505
subst 5504 11 16 453 5506
subst 5495 5496 5483 5503 5507
subst 526 12 5483 5508 5108
intro 5509
gen 5510
mp 5486 5494 5511
gen 5512
mp 19 5482 5513
intro 5514
+ 9 173
s 511
= 5516 5517
imp 13 5518
all 5519
+ 173 1
= 5521 2144
ind 13
+ 9 1
= 5524 0
subst 4118 0 2 5440 4140
add0 173
law 5527
subst 5525 173 2144 5526 5528
mp 5522 5523 5529
+ 148 9
= 5531 0
s 10
s 4176
= 5534 0
s 12
s 5061
= 5537 173
refl 5536
law 5539
subst 5538 12 511 5459 5540
= 5534 173
refl 5533
law 5543
subst 5542 10 12 453 5544
subst 5535 5536 5517 5541 5545
addS 9 0
law 5547
subst 5532 5533 5517 5546 5548
intro 5549
gen 5550
mp 5520 5530 5551
gen 5552
mp 15 5515 5553
intro 5554
+ 1 173
= 5556 173
imp 6 5557
all 5558
ind 6
mp 705 5560 790
+ 1 9
= 5562 0
= 512 173
refl 1492
law 5565
subst 5564 5 0 453 5566
addS 1 0
law 5568
subst 5563 1492 173 5567 5569
intro 5570
gen 5571
mp 5559 5561 5572
mp 7 5555 5573
intro 5574
gen 1008
mp 4 5575 5576"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((n0 + (Nat.succ 0)) * n3) + n1) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = ((n0 + (Nat.succ 0)) + (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((n0 + (Nat.succ 0)) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) * n3) + n2) = 0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (n0 + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((n0 + (Nat.succ 0)) * n3) + n1) = 0))))) → ((((((n0 + (Nat.succ 0)) + (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = ((n0 + (Nat.succ 0)) + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((n0 + (Nat.succ 0)) + (Nat.succ 0)))) ∧ (∃ n3 : Nat, (((((n0 + (Nat.succ 0)) + (Nat.succ 0)) * n3) + n2) = 0))))) → (n1 = n2)))))) :=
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
