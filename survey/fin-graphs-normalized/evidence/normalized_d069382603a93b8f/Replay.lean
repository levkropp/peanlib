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
z
s 1
+ 0 2
= 3 1
v n0
= 5 1
imp 4 6
+ 2 5
v n4
+ 9 2
= 8 10
bot
imp 11 12
all 13
imp 14 12
v n1
s 16
+ 17 5
= 18 10
imp 19 12
all 20
imp 21 12
* 10 5
+ 23 16
= 24 1
imp 25 12
all 26
imp 27 12
imp 28 12
imp 22 29
imp 30 12
imp 15 31
imp 32 12
imp 7 33
imp 34 12
s 0
+ 36 5
= 37 10
imp 38 12
all 39
imp 40 12
v n2
s 42
+ 43 5
= 44 10
imp 45 12
all 46
imp 47 12
= 37 42
imp 49 12
all 50
imp 51 12
= 16 5
imp 53 12
imp 52 54
imp 48 55
imp 41 56
imp 35 57
all 58
all 59
all 60
all 61"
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
+ 101 20
= 402 11
imp 340 403
imp 339 404
all 405
all 406
all 407
all 408
= 173 196
all 410
* 1 20
+ 412 0
= 8 413
imp 93 414
all 415
all 416
all 417
v n6
+ 419 297
= 420 20
+ 116 101
= 422 8
* 419 0
+ 424 116
* 297 0
+ 426 101
+ 425 427
= 428 382
imp 423 429
imp 421 430
all 431
all 432
all 433
all 434
all 435
all 436
all 437
= 11 1
imp 439 83
all 440
imp 441 83
+ 20 1
+ 443 8
s 444
+ 445 0
= 446 444
imp 447 83
all 448
imp 449 83
+ 8 1
+ 451 0
hyp
spec 161 452 453
+ 208 8
+ 455 20
+ 456 0
= 457 444
imp 458 83
all 459
imp 460 83
= 446 456
imp 462 83
all 463
imp 464 83
+ 101 1
+ 466 20
s 467
+ 468 0
+ 295 20
+ 470 101
= 469 471
imp 472 83
all 473
imp 474 83
+ 471 0
= 476 8
imp 477 83
all 478
imp 479 83
= 469 8
imp 481 83
all 482
imp 483 83
imp 480 484
imp 475 485
+ 116 1
+ 487 101
s 488
+ 489 0
= 490 20
imp 491 83
all 492
imp 493 83
= 490 8
imp 495 83
all 496
imp 497 83
imp 97 498
imp 494 499
all 500
+ 149 8
s 452
spec 114 503 453
spec 501 502 504
spec 486 452 505
+ 503 20
= 507 502
spec 463 20 453
+ 445 101
= 510 0
* 54 8
* 54 20
* 1 101
+ 514 54
+ 513 515
+ 512 516
+ 55 517
= 0 456
= 456 0
* 1 8
+ 521 516
+ 55 522
+ 514 1
+ 412 524
+ 512 525
+ 51 526
+ 523 527
+ 522 526
= 529 517
+ 54 1
= 531 54
* 54 101
* 1 116
+ 534 54
+ 533 535
+ 412 536
+ 534 1
+ 514 538
+ 513 539
+ 537 540
+ 513 536
= 541 542
+ 55 537
+ 51 540
+ 544 545
+ 55 542
= 546 547
imp 543 548
imp 532 549
* 54 116
* 1 297
+ 552 54
+ 551 553
+ 514 554
+ 552 1
+ 534 556
+ 533 557
+ 555 558
= 559 8
+ 55 555
+ 51 558
+ 561 562
+ 55 8
= 563 564
imp 560 565
imp 532 566
all 567
= 531 20
* 54 297
* 1 419
+ 571 54
+ 570 572
+ 534 573
+ 571 1
+ 552 575
+ 551 576
+ 574 577
= 578 8
+ 55 574
+ 51 577
+ 580 581
= 582 382
imp 579 583
imp 569 584
all 585
all 586
* 54 419
v n7
* 1 589
+ 590 54
+ 588 591
+ 552 592
+ 593 101
= 594 8
+ 55 593
+ 51 101
+ 596 597
= 598 382
imp 595 599
imp 569 600
all 601
all 602
all 603
+ 55 116
+ 605 597
= 606 382
imp 423 607
imp 569 608
all 609
all 610
all 611
all 612
+ 54 297
= 614 20
+ 605 427
= 616 382
imp 423 617
imp 615 618
all 619
all 620
all 621
all 622
all 623
spec 437 54 453
spec 624 1 625
spec 613 522 626
spec 604 526 627
spec 587 54 628
spec 568 517 629
spec 550 0 630
spec 3 54 453
mp 532 631 632
+ 516 525
= 634 516
+ 1 54
= 636 54
+ 536 539
= 638 536
+ 51 536
+ 55 539
+ 640 641
+ 55 536
= 642 643
imp 639 644
imp 637 645
+ 554 557
= 647 8
+ 51 554
+ 55 557
+ 649 650
= 651 564
imp 648 652
imp 637 653
all 654
= 636 20
+ 573 576
= 657 8
+ 51 573
+ 55 576
+ 659 660
= 661 382
imp 658 662
imp 656 663
all 664
all 665
+ 592 101
= 667 8
+ 51 592
+ 55 101
+ 669 670
= 671 382
imp 668 672
imp 656 673
all 674
all 675
all 676
+ 51 116
+ 678 670
= 679 382
imp 423 680
imp 656 681
all 682
all 683
all 684
all 685
+ 1 297
= 687 20
+ 678 427
= 689 382
imp 423 690
imp 688 691
all 692
all 693
all 694
all 695
all 696
spec 437 1 453
spec 697 54 698
spec 686 516 699
spec 677 525 700
spec 666 54 701
spec 655 516 702
spec 646 8 703
spec 6 54 453
mp 637 704 705
+ 515 524
= 707 515
+ 535 538
= 709 535
+ 55 535
+ 51 538
+ 711 712
= 713 711
imp 710 714
imp 532 715
+ 553 556
= 717 8
+ 55 553
+ 51 556
+ 719 720
= 721 564
imp 718 722
imp 532 723
all 724
+ 572 575
= 726 8
+ 55 572
+ 51 575
+ 728 729
= 730 382
imp 727 731
imp 569 732
all 733
all 734
+ 591 101
= 736 8
+ 55 591
+ 738 597
= 739 382
imp 737 740
imp 569 741
all 742
all 743
all 744
spec 613 515 626
spec 745 524 746
spec 735 54 747
spec 725 515 748
spec 716 20 749
mp 532 750 632
+ 1 1
= 752 1
+ 51 54
+ 51 1
+ 754 755
= 756 754
imp 532 757
imp 753 758
= 531 8
+ 51 8
= 756 761
imp 760 762
imp 753 763
all 764
= 752 20
= 756 382
imp 760 767
imp 766 768
all 769
all 770
+ 54 101
= 772 8
+ 754 597
= 774 382
imp 773 775
imp 766 776
all 777
all 778
all 779
+ 678 597
= 781 382
imp 423 782
imp 766 783
all 784
all 785
all 786
all 787
spec 697 1 698
spec 788 54 789
spec 780 1 790
spec 771 1 791
spec 765 54 792
spec 759 101 793
spec 3 1 453
mp 753 794 795
mp 532 796 632
mp 708 751 797
mp 635 706 798
mp 530 633 799
= 8 527
= 149 523
+ 512 537
= 455 803
+ 803 0
= 456 805
imp 340 806
imp 804 807
= 470 8
= 101 0
= 471 11
imp 810 811
imp 809 812
all 813
+ 298 101
= 815 8
+ 815 20
= 817 11
imp 340 818
imp 816 819
all 820
all 821
spec 408 149 453
spec 822 8 823
spec 814 523 824
spec 808 527 825
= 455 0
+ 51 522
+ 521 525
+ 55 829
+ 828 830
+ 522 829
= 832 522
+ 412 539
+ 537 834
= 835 537
+ 51 537
+ 55 834
+ 837 838
= 839 544
imp 836 840
imp 637 841
+ 514 557
+ 555 843
= 844 8
+ 51 555
+ 55 843
+ 846 847
= 848 564
imp 845 849
imp 637 850
all 851
+ 534 576
+ 574 853
= 854 8
+ 51 574
+ 55 853
+ 856 857
= 858 382
imp 855 859
imp 656 860
all 861
all 862
+ 51 593
+ 864 670
= 865 382
imp 595 866
imp 656 867
all 868
all 869
all 870
spec 686 522 699
spec 871 829 872
spec 863 54 873
spec 852 522 874
spec 842 0 875
mp 637 876 705
+ 51 539
+ 640 878
= 879 640
imp 639 880
imp 753 881
+ 51 557
+ 649 883
= 884 761
imp 648 885
imp 753 886
all 887
+ 51 576
+ 659 889
= 890 382
imp 658 891
imp 766 892
all 893
all 894
+ 669 597
= 896 382
imp 668 897
imp 766 898
all 899
all 900
all 901
spec 788 516 789
spec 902 525 903
spec 895 1 904
spec 888 516 905
spec 882 8 906
mp 753 907 795
mp 635 908 798
mp 833 877 909
= 0 830
= 148 828
+ 521 537
= 208 913
+ 913 0
= 455 915
imp 93 916
imp 914 917
= 295 8
= 470 11
imp 340 920
imp 919 921
all 922
= 298 8
+ 298 20
= 925 11
imp 340 926
imp 924 927
all 928
all 929
spec 408 148 453
spec 930 0 931
spec 923 828 932
spec 918 830 933
= 208 0
+ 54 20
= 772 0
+ 412 515
+ 521 938
+ 51 939
+ 513 524
+ 521 941
+ 51 942
+ 940 943
+ 939 942
= 945 522
+ 514 535
+ 412 947
+ 533 538
+ 412 949
+ 948 950
= 951 537
+ 51 948
+ 51 950
+ 953 954
= 955 837
imp 952 956
imp 753 957
+ 534 553
+ 514 959
+ 551 556
+ 514 961
+ 960 962
= 963 8
+ 51 960
+ 51 962
+ 965 966
= 967 761
imp 964 968
imp 753 969
all 970
+ 552 572
+ 534 972
+ 570 575
+ 534 974
+ 973 975
= 976 8
+ 51 973
+ 51 975
+ 978 979
= 980 382
imp 977 981
imp 766 982
all 983
all 984
+ 571 591
+ 552 986
+ 987 101
= 988 8
+ 51 987
+ 990 597
= 991 382
imp 989 992
imp 766 993
all 994
all 995
all 996
spec 788 939 789
spec 997 942 998
spec 985 1 999
spec 971 522 1000
spec 958 0 1001
mp 753 1002 795
+ 938 941
= 1004 516
+ 947 949
= 1006 536
+ 51 947
+ 51 949
+ 1008 1009
= 1010 640
imp 1007 1011
imp 753 1012
+ 959 961
= 1014 8
+ 51 959
+ 51 961
+ 1016 1017
= 1018 761
imp 1015 1019
imp 753 1020
all 1021
+ 972 974
= 1023 8
+ 51 972
+ 51 974
+ 1025 1026
= 1027 382
imp 1024 1028
imp 766 1029
all 1030
all 1031
+ 986 101
= 1033 8
+ 51 986
+ 1035 597
= 1036 382
imp 1034 1037
imp 766 1038
all 1039
all 1040
all 1041
spec 788 938 789
spec 1042 941 1043
spec 1032 1 1044
spec 1022 516 1045
spec 1013 8 1046
mp 753 1047 795
+ 51 535
+ 55 538
+ 1049 1050
= 1051 711
imp 710 1052
imp 637 1053
+ 51 553
+ 55 556
+ 1055 1056
= 1057 564
imp 718 1058
imp 637 1059
all 1060
+ 51 572
+ 55 575
+ 1062 1063
= 1064 382
imp 727 1065
imp 656 1066
all 1067
all 1068
+ 51 591
+ 1070 670
= 1071 382
imp 737 1072
imp 656 1073
all 1074
all 1075
all 1076
spec 686 515 699
spec 1077 524 1078
spec 1069 54 1079
spec 1061 515 1080
spec 1054 20 1081
mp 637 1082 705
mp 708 1083 797
mp 1005 1048 1084
mp 946 1003 1085
= 20 943
= 54 940
+ 521 948
= 54 1089
+ 1089 0
= 772 1091
imp 810 1092
imp 1090 1093
= 54 8
= 116 0
+ 54 116
= 1097 11
imp 1096 1098
imp 1095 1099
all 1100
= 936 11
imp 340 1102
imp 1095 1103
all 1104
all 1105
spec 408 54 453
spec 1106 20 1107
spec 1101 940 1108
spec 1094 943 1109
= 54 939
= 54 0
+ 521 0
= 54 1113
imp 1112 1114
spec 417 0 453
spec 416 54 1116
spec 1115 939 1117
= 54 938
= 54 413
imp 1112 1120
+ 514 0
= 8 1122
imp 93 1123
all 1124
spec 417 8 453
spec 1125 54 1126
spec 1121 938 1127
= 54 515
= 54 1122
imp 1112 1130
+ 534 0
= 8 1132
imp 93 1133
all 1134
spec 417 20 453
spec 1135 54 1136
spec 1131 515 1137
= 54 54
= 54 1132
imp 1112 1140
+ 552 0
= 8 1142
imp 93 1143
all 1144
spec 417 101 453
spec 1145 54 1146
spec 1141 54 1147
refl 54
law 1149
mp 1139 1148 1150
mp 1129 1138 1151
mp 1119 1128 1152
mp 1111 1118 1153
mp 1088 1110 1154
+ 521 950
= 0 1156
= 1156 0
+ 1 20
spec 6 20 453
+ 1 942
+ 1 950
= 1162 5
= 950 0
+ 1 941
+ 1 949
= 1166 5
= 949 0
add0 20
law 1169
+ 20 524
+ 101 538
= 1172 102
= 538 0
add0 1
law 1175
= 538 2
spec 52 101 453
refl 524
law 1179
subst 1177 514 1 1178 1180
subst 1174 752 1 1176 1181
refl 1171
law 1183
subst 1173 524 1 1182 1184
+ 0 538
= 949 1186
spec 56 20 453
refl 941
law 1189
subst 1187 513 20 1188 1190
subst 1168 1171 443 1185 1191
subst 1168 443 20 1170 1192
refl 1165
law 1194
subst 1167 941 20 1193 1195
+ 0 949
= 950 1197
spec 52 8 453
refl 942
law 1200
subst 1198 521 1 1199 1201
subst 1164 1165 1159 1196 1202
subst 1164 1159 20 1160 1203
refl 1161
law 1205
subst 1163 942 20 1204 1206
+ 0 950
= 1156 1208
spec 52 0 453
refl 943
law 1211
subst 1209 51 1 1210 1212
subst 1158 1161 1159 1207 1213
subst 1158 1159 20 1160 1214
subst 1157 943 20 1215 1212
mp 1087 1155 1216
subst 937 944 828 1086 1217
spec 410 20 453
subst 935 936 828 1218 1219
mp 912 934 1220
+ 512 834
= 0 1222
= 1222 0
add0 0
law 1225
+ 0 829
+ 8 834
= 1228 11
= 834 0
+ 1 525
+ 1 539
= 1232 5
= 539 0
+ 1 524
+ 1 538
= 1236 5
refl 1235
law 1238
subst 1237 524 1 1182 1239
= 539 1186
spec 52 20 453
refl 525
law 1243
subst 1241 412 1 1242 1244
subst 1234 1235 752 1240 1245
subst 1234 752 1 1176 1246
refl 1231
law 1248
subst 1233 525 1 1247 1249
+ 0 539
= 834 1251
refl 829
law 1253
subst 1252 521 1 1199 1254
subst 1230 1231 752 1250 1255
subst 1230 752 1 1176 1256
refl 1227
law 1258
subst 1229 829 1 1257 1259
+ 0 834
= 1222 1261
spec 56 0 453
refl 830
law 1264
subst 1262 55 0 1263 1265
subst 1224 1227 2 1260 1266
subst 1224 2 0 1226 1267
subst 1223 830 0 1268 1265
mp 911 1221 1269
subst 827 831 523 910 1270
mp 802 826 1271
+ 521 540
= 0 1273
= 1273 0
+ 1 8
spec 6 8 453
+ 1 526
+ 1 540
= 1279 5
= 540 0
add0 8
law 1282
+ 8 525
+ 20 539
= 1285 28
refl 1284
law 1287
subst 1286 525 1 1247 1288
= 540 1251
spec 56 8 453
refl 526
law 1292
subst 1290 512 8 1291 1293
subst 1281 1284 451 1289 1294
subst 1281 451 8 1283 1295
refl 1278
law 1297
subst 1280 526 8 1296 1298
+ 0 540
= 1273 1300
refl 527
law 1302
subst 1301 51 1 1210 1303
subst 1275 1278 1276 1299 1304
subst 1275 1276 8 1277 1305
subst 1274 527 8 1306 1303
mp 801 1272 1307
subst 520 528 518 800 1308
refl 502
law 1310
subst 519 502 518 1309 1311
+ 512 938
+ 55 1313
+ 1314 943
+ 1313 942
= 1316 517
+ 513 947
+ 1318 950
= 1319 542
+ 55 1318
+ 1321 954
= 1322 547
imp 1320 1323
imp 532 1324
+ 533 959
+ 1326 962
= 1327 8
+ 55 1326
+ 1329 966
= 1330 564
imp 1328 1331
imp 532 1332
all 1333
+ 551 972
+ 1335 975
= 1336 8
+ 55 1335
+ 1338 979
= 1339 382
imp 1337 1340
imp 569 1341
all 1342
all 1343
+ 570 986
+ 1345 101
= 1346 8
+ 55 1345
+ 1348 597
= 1349 382
imp 1347 1350
imp 569 1351
all 1352
all 1353
all 1354
spec 613 1313 626
spec 1355 942 1356
spec 1344 54 1357
spec 1334 517 1358
spec 1325 0 1359
mp 532 1360 632
+ 55 947
+ 1362 1009
= 1363 643
imp 1007 1364
imp 532 1365
+ 55 959
+ 1367 1017
= 1368 564
imp 1015 1369
imp 532 1370
all 1371
+ 55 972
+ 1373 1026
= 1374 382
imp 1024 1375
imp 569 1376
all 1377
all 1378
+ 55 986
+ 1380 597
= 1381 382
imp 1034 1382
imp 569 1383
all 1384
all 1385
all 1386
spec 613 938 626
spec 1387 941 1388
spec 1379 54 1389
spec 1372 516 1390
spec 1366 8 1391
mp 532 1392 632
mp 1005 1393 1084
mp 1317 1361 1394
= 503 1314
+ 512 1318
= 445 1397
+ 1397 0
= 510 1399
imp 810 1400
imp 1398 1401
= 468 8
+ 468 116
= 1404 11
imp 1096 1405
imp 1403 1406
all 1407
= 489 8
+ 489 20
= 1410 11
imp 340 1411
imp 1409 1412
all 1413
all 1414
spec 408 503 453
spec 1415 20 1416
spec 1408 1314 1417
spec 1402 943 1418
= 445 0
+ 54 452
+ 54 444
= 1422 0
+ 55 526
+ 940 1424
+ 939 526
= 1426 1313
+ 948 540
= 1428 1318
+ 55 540
+ 953 1430
= 1431 1321
imp 1429 1432
imp 637 1433
+ 960 558
= 1435 8
+ 55 558
+ 965 1437
= 1438 564
imp 1436 1439
imp 637 1440
all 1441
+ 973 577
= 1443 8
+ 55 577
+ 978 1445
= 1446 382
imp 1444 1447
imp 656 1448
all 1449
all 1450
+ 990 670
= 1452 382
imp 989 1453
imp 656 1454
all 1455
all 1456
all 1457
spec 686 939 699
spec 1458 526 1459
spec 1451 54 1460
spec 1442 1313 1461
spec 1434 0 1462
mp 637 1463 705
+ 938 525
= 1465 938
+ 947 539
= 1467 947
+ 1008 641
= 1469 1362
imp 1468 1470
imp 637 1471
+ 959 557
= 1473 8
+ 1016 650
= 1475 564
imp 1474 1476
imp 637 1477
all 1478
+ 972 576
= 1480 8
+ 1025 660
= 1482 382
imp 1481 1483
imp 656 1484
all 1485
all 1486
+ 1035 670
= 1488 382
imp 1034 1489
imp 656 1490
all 1491
all 1492
all 1493
spec 686 938 699
spec 1494 525 1495
spec 1487 54 1496
spec 1479 938 1497
spec 1472 8 1498
mp 637 1499 705
+ 1049 712
= 1501 1049
imp 710 1502
imp 753 1503
+ 1055 720
= 1505 761
imp 718 1506
imp 753 1507
all 1508
+ 1062 729
= 1510 382
imp 727 1511
imp 766 1512
all 1513
all 1514
+ 1070 597
= 1516 382
imp 737 1517
imp 766 1518
all 1519
all 1520
all 1521
spec 788 515 789
spec 1522 524 1523
spec 1515 1 1524
spec 1509 515 1525
spec 1504 20 1526
mp 753 1527 795
mp 708 1528 797
mp 1466 1500 1529
mp 1427 1464 1530
= 452 1424
= 444 0
= 1422 1091
imp 1533 1534
imp 1090 1535
= 467 0
+ 54 467
= 1538 11
imp 1537 1539
imp 1095 1540
all 1541
spec 1106 452 1107
spec 1542 940 1543
spec 1536 1424 1544
mp 1088 1545 1154
+ 527 830
+ 526 829
= 1548 526
+ 540 834
= 1550 540
+ 545 838
= 1552 1430
imp 1551 1553
imp 637 1554
+ 558 843
= 1556 8
+ 562 847
= 1558 564
imp 1557 1559
imp 637 1560
all 1561
+ 577 853
= 1563 8
+ 581 857
= 1565 382
imp 1564 1566
imp 656 1567
all 1568
all 1569
+ 590 1
+ 571 1571
+ 570 1572
+ 1573 101
= 1574 8
+ 51 1573
+ 1576 670
= 1577 382
imp 1575 1578
imp 656 1579
all 1580
all 1581
all 1582
spec 686 526 699
spec 1583 829 1584
spec 1570 54 1585
spec 1562 526 1586
spec 1555 0 1587
mp 637 1588 705
+ 525 525
= 1590 525
+ 539 539
= 1592 539
+ 641 878
= 1594 641
imp 1593 1595
imp 532 1596
+ 557 557
= 1598 8
+ 650 883
= 1600 564
imp 1599 1601
imp 532 1602
all 1603
+ 576 576
= 1605 8
+ 660 889
= 1607 382
imp 1606 1608
imp 569 1609
all 1610
all 1611
+ 1572 101
= 1613 8
+ 55 1572
+ 1615 597
= 1616 382
imp 1614 1617
imp 569 1618
all 1619
all 1620
all 1621
spec 613 525 626
spec 1622 525 1623
spec 1612 54 1624
spec 1604 525 1625
spec 1597 8 1626
mp 532 1627 632
+ 524 524
= 1629 524
+ 538 538
= 1631 538
+ 712 712
= 1633 712
imp 1632 1634
imp 753 1635
+ 556 556
= 1637 8
+ 720 720
= 1639 761
imp 1638 1640
imp 753 1641
all 1642
+ 575 575
= 1644 8
+ 729 729
= 1646 382
imp 1645 1647
imp 766 1648
all 1649
all 1650
+ 1571 101
= 1652 8
+ 51 1571
+ 1654 597
= 1655 382
imp 1653 1656
imp 766 1657
all 1658
all 1659
all 1660
spec 788 524 789
spec 1661 524 1662
spec 1651 1 1663
spec 1643 524 1664
spec 1636 20 1665
mp 753 1666 795
+ 755 755
= 1668 755
imp 753 1669
imp 753 1670
= 752 8
= 1668 761
imp 1672 1673
imp 753 1674
all 1675
= 1668 382
imp 1672 1677
imp 766 1678
all 1679
all 1680
+ 1 101
= 1682 8
+ 755 597
= 1684 382
imp 1683 1685
imp 766 1686
all 1687
all 1688
all 1689
spec 788 1 789
spec 1690 1 1691
spec 1681 1 1692
spec 1676 1 1693
spec 1671 101 1694
mp 753 1695 795
mp 753 1696 795
mp 1630 1667 1697
mp 1591 1628 1698
mp 1549 1589 1699
= 451 527
= 443 1273
+ 1273 0
= 444 1703
imp 93 1704
imp 1702 1705
= 466 8
= 467 11
imp 340 1708
imp 1707 1709
all 1710
= 487 8
+ 487 20
= 1713 11
imp 340 1714
imp 1712 1715
all 1716
all 1717
spec 408 451 453
spec 1718 0 1719
spec 1711 527 1720
spec 1706 830 1721
= 443 0
+ 51 829
+ 527 1724
+ 51 834
+ 545 1726
= 1727 545
imp 1551 1728
imp 753 1729
+ 51 843
+ 562 1731
= 1732 761
imp 1557 1733
imp 753 1734
all 1735
+ 51 853
+ 581 1737
= 1738 382
imp 1564 1739
imp 766 1740
all 1741
all 1742
+ 1576 597
= 1744 382
imp 1575 1745
imp 766 1746
all 1747
all 1748
all 1749
spec 788 526 789
spec 1750 829 1751
spec 1743 1 1752
spec 1736 526 1753
spec 1730 0 1754
mp 753 1755 795
mp 1549 1756 1699
= 1 1724
= 20 1273
= 1 0
= 443 1703
imp 1760 1761
imp 1759 1762
= 466 11
imp 1760 1764
imp 339 1765
all 1766
= 116 8
= 122 11
imp 340 1769
imp 1768 1770
all 1771
all 1772
spec 408 8 453
spec 1773 1 1774
spec 1767 527 1775
spec 1763 1724 1776
mp 801 1777 1307
= 1 829
= 1 1113
imp 1760 1780
spec 416 1 1116
spec 1781 829 1782
= 1 525
= 1 413
imp 1760 1785
spec 1125 1 1126
spec 1786 525 1787
= 1 524
= 1 1122
imp 1760 1790
spec 1135 1 1136
spec 1791 524 1792
= 1 1
= 1 1132
imp 1760 1795
spec 1145 1 1146
spec 1796 1 1797
refl 1
law 1799
mp 1794 1798 1800
mp 1789 1793 1801
mp 1784 1788 1802
mp 1779 1783 1803
mp 1758 1778 1804
subst 1723 1725 527 1757 1805
mp 1701 1722 1806
mp 911 1807 1269
subst 1533 1547 1424 1700 1808
mp 1532 1546 1809
subst 1423 1425 1314 1531 1810
spec 410 452 453
subst 1420 1421 1314 1811 1812
mp 1396 1419 1813
mp 1087 1814 1216
subst 511 1315 518 1395 1815
subst 511 518 502 1312 1816
mp 508 509 1817
intro 1818
mp 465 506 1819
+ 455 0
= 1821 443
imp 1822 83
all 1823
imp 1824 83
+ 470 0
= 1826 466
imp 1827 83
all 1828
imp 1829 83
+ 466 8
= 476 1831
imp 1832 83
all 1833
imp 1834 83
imp 110 1835
imp 1830 1836
+ 815 0
= 1838 487
imp 1839 83
all 1840
imp 1841 83
+ 817 0
+ 487 8
= 1843 1844
imp 1845 83
all 1846
imp 1847 83
imp 97 1848
imp 1842 1849
all 1850
s 419
+ 1852 116
+ 1853 0
= 1854 101
imp 1855 83
all 1856
imp 1857 83
+ 1853 20
+ 1859 0
= 1860 124
imp 1861 83
all 1862
imp 1863 83
imp 97 1864
imp 1858 1865
all 1866
all 1867
spec 133 149 453
spec 1868 451 1869
spec 1851 8 1870
spec 1837 0 1871
= 318 20
imp 1873 83
all 1874
imp 1875 83
= 296 101
imp 1877 83
all 1878
imp 1879 83
= 1826 124
imp 1881 83
all 1882
imp 1883 83
imp 97 1884
imp 1880 1885
+ 298 0
= 1887 116
imp 1888 83
all 1889
imp 1890 83
+ 925 0
+ 116 8
= 1892 1893
imp 1894 83
all 1895
imp 1896 83
imp 97 1897
imp 1891 1898
all 1899
+ 1852 0
= 1901 101
imp 1902 83
all 1903
imp 1904 83
+ 1852 20
+ 1906 0
= 1907 124
imp 1908 83
all 1909
imp 1910 83
imp 97 1911
imp 1905 1912
all 1913
all 1914
spec 133 148 453
spec 1915 8 1916
spec 1900 0 1917
spec 1886 1 1918
mp 1876 1919 453
mp 442 1920 453
mp 1825 1872 1921
imp 340 110
spec 99 8 453
spec 1923 0 1924
mp 93 1925 453
mp 97 1922 1926
mp 461 1820 1927
mp 450 454 1928
intro 1929
intro 1930
+ 101 54
= 1932 1
imp 1933 171
+ 116 54
= 196 1935
imp 1936 83
all 1937
imp 1938 83
= 10 1935
imp 1940 83
all 1941
imp 1942 83
* 1935 0
+ 1944 8
= 1945 1
imp 1946 83
all 1947
imp 1948 83
imp 1949 83
imp 1943 1950
imp 1951 83
imp 1939 1952
imp 1953 83
imp 1934 1954
imp 1955 83
= 1935 1
imp 1957 171
+ 297 54
= 196 1959
imp 1960 83
all 1961
imp 1962 83
= 10 1959
imp 1964 83
all 1965
imp 1966 83
* 1959 0
+ 1968 8
= 1969 1
imp 1970 83
all 1971
imp 1972 83
imp 1973 83
imp 1967 1974
imp 1975 83
imp 1963 1976
imp 1977 83
imp 1958 1978
imp 1979 83
imp 1980 442
= 382 1
imp 1982 83
all 1983
imp 1984 83
imp 1985 83
imp 291 1986
imp 1987 83
imp 278 1988
imp 1989 83
imp 274 1990
imp 1991 83
imp 1992 442
all 1993
spec 400 1 453
spec 1994 1932 1995
spec 1981 0 1996
mp 1956 1997 453
mp 442 1931 1998
intro 1999
intro 2000
intro 2001
intro 2002
gen 2003
gen 2004
gen 2005
gen 2006
intro 2007
* 589 8
+ 2009 297
* 419 8
+ 2011 116
+ 2010 2012
= 2013 0
* 420 0
+ 2015 422
+ 589 419
* 2017 8
+ 297 116
+ 2018 2019
= 2020 0
+ 70 422
+ 137 2019
+ 137 0
= 2023 2024
refl 2022
law 2026
subst 2025 422 8 453 2027
+ 64 2019
= 2020 2029
refl 2016
law 2031
subst 2030 420 20 453 2032
subst 2021 2022 382 2028 2033
* 0 297
* 0 419
+ 101 116
+ 2036 2037
+ 2035 2038
= 0 2020
+ 2035 2036
+ 2041 2037
* 8 419
* 8 589
+ 2043 2044
+ 2045 0
+ 2044 0
+ 2043 2047
= 2046 2048
* 20 589
+ 2050 8
+ 2051 0
+ 2050 11
= 2052 2053
all 2054
spec 26 2035 453
spec 2055 2036 2056
spec 2049 2037 2057
+ 2041 422
+ 2045 2019
= 2060 2046
+ 297 0
+ 0 297
= 2062 2063
spec 18 116 453
spec 2064 101 2065
refl 2059
law 2067
subst 2061 422 2037 2066 2068
+ 0 2019
= 2020 2070
= 2018 0
+ 297 419
* 2073 0
+ 419 589
* 2075 8
= 2076 0
+ 426 424
+ 2011 2009
= 2079 0
+ 2035 424
+ 2043 2009
+ 2043 0
= 2082 2083
* 589 0
* 0 589
= 2085 2086
spec 66 419 453
spec 2087 0 2088
refl 2081
law 2090
subst 2084 424 2036 2089 2091
+ 0 2009
= 2079 2093
= 424 2036
spec 66 297 453
spec 2095 0 2096
refl 2078
law 2098
subst 2094 426 2035 2097 2099
subst 2080 2081 2041 2092 2100
* 2075 0
+ 424 2085
= 2102 2103
+ 589 8
* 2105 0
+ 2085 59
= 2106 2107
all 2108
spec 80 297 453
spec 2109 419 2110
spec 2104 0 2111
subst 2077 2078 2041 2101 2112
= 2018 64
+ 589 0
+ 0 589
= 2115 2116
spec 18 419 453
spec 2117 297 2118
refl 2015
law 2120
subst 2114 420 2073 2119 2121
subst 2072 2074 2041 2113 2122
subst 2071 2015 2041 2123 2032
subst 2021 2059 2042 2069 2124
subst 2021 2042 2039 2058 2125
subst 2040 2016 2039 2126 2032
+ 2036 116
+ 2035 101
+ 2128 2129
+ 2044 297
+ 2043 116
+ 2131 2132
= 2133 0
+ 2035 2037
+ 2036 2135
+ 2044 2083
= 2137 2048
v n8
* 20 2139
+ 2140 11
+ 2140 0
+ 8 2142
= 2141 2143
all 2144
spec 37 2036 453
spec 2145 2035 2146
spec 2138 2037 2147
+ 116 2129
+ 2036 2149
+ 297 2132
+ 2044 2151
= 2152 2047
= 2151 0
+ 2035 422
+ 2043 2019
= 2156 2083
refl 2155
law 2158
subst 2157 422 2037 2066 2159
+ 297 2083
+ 2043 2062
= 2161 2162
+ 419 11
+ 419 0
+ 8 2165
= 2164 2166
all 2167
spec 37 116 453
spec 2168 2035 2169
spec 2163 101 2170
subst 2154 2155 2135 2160 2171
refl 2150
law 2173
subst 2153 2149 2135 2172 2174
+ 2131 0
+ 2044 2062
= 2176 2177
+ 2140 8
+ 2179 0
= 2180 2141
all 2181
spec 26 2036 453
spec 2182 116 2183
spec 2178 2129 2184
subst 2134 2150 2136 2175 2185
subst 2134 2136 2039 2148 2186
+ 2128 427
+ 2131 2012
= 2189 2176
+ 0 116
= 2012 2191
refl 427
law 2193
subst 2192 426 2035 2097 2194
refl 2188
law 2196
subst 2190 427 2129 2195 2197
+ 0 2012
= 2013 2199
= 2010 2063
refl 425
law 2202
subst 2201 424 2036 2089 2203
refl 428
law 2205
subst 2200 425 2128 2204 2206
subst 2014 2188 2130 2198 2207
subst 2014 2130 2039 2187 2208
subst 2014 2039 2016 2127 2209
subst 2014 2016 382 2034 2210
intro 2211
intro 2212
gen 2213
gen 2214
gen 2215
gen 2216
gen 2217
gen 2218
gen 2219
mp 438 2008 2220
intro 2221
+ 514 8
= 0 2223
= 2223 0
spec 6 0 453
= 2223 16
refl 413
law 2228
subst 2227 412 1 1242 2229
subst 2225 5 0 2226 2230
subst 2224 413 0 2231 2229
subst 340 0 413 2232 453
intro 2233
gen 2234
gen 2235
gen 2236
mp 418 2222 2237
intro 2238
= 9 0
+ 0 54
spec 18 0 453
spec 17 54 2242
+ 8 54
= 0 2244
= 2244 0
s 2
s 451
= 2248 173
refl 2247
law 2250
subst 2249 2 0 1226 2251
addS 0 1
law 2253
subst 2246 2247 173 2252 2254
refl 2241
law 2256
subst 2245 2241 173 2255 2257
subst 2240 2241 196 2243 2258
gen 2259
mp 411 2239 2260
intro 2261
= 422 0
+ 8 20
+ 20 101
= 2265 28
refl 2264
law 2267
subst 2266 20 0 453 2268
+ 0 101
= 422 2270
refl 402
law 2272
subst 2271 101 8 453 2273
subst 2263 2264 11 2269 2274
intro 2275
intro 2276
gen 2277
gen 2278
gen 2279
gen 2280
mp 409 2262 2281
intro 2282
imp 245 171
= 2024 116
imp 2285 83
imp 255 2286
imp 2287 83
imp 2288 83
all 2289
imp 2290 83
imp 251 2291
imp 2292 83
imp 2284 2293
imp 2294 83
imp 2295 83
all 2296
= 231 297
imp 2298 83
imp 230 2299
imp 2300 83
imp 2301 83
all 2302
imp 2303 83
imp 278 2304
imp 2305 83
imp 274 2306
imp 2307 83
imp 2308 83
all 2309
imp 2310 83
spec 286 20 453
spec 2311 8 2312
= 28 116
imp 2314 83
all 2315
imp 2316 83
+ 8 70
= 2318 101
spec 2315 70 453
+ 20 137
= 2321 0
= 8 101
imp 245 2323
= 149 101
imp 2325 83
all 2326
imp 2327 83
+ 354 20
= 2329 116
imp 2330 83
all 2331
imp 2332 83
imp 2333 83
imp 2328 2334
imp 2335 83
imp 251 2336
imp 2337 83
imp 2324 2338
imp 2339 83
= 101 1
imp 2341 246
= 196 116
imp 2343 83
all 2344
imp 2345 83
= 136 297
imp 2347 83
imp 332 2348
imp 2349 83
imp 2350 83
all 2351
imp 2352 83
imp 2346 2353
imp 2354 83
imp 2342 2355
imp 2356 83
= 0 116
imp 2341 2358
* 116 0
+ 2360 8
= 2361 297
imp 2362 83
all 2363
imp 2364 83
imp 2365 83
imp 255 2366
imp 2367 83
imp 2346 2368
imp 2369 83
imp 2359 2370
imp 2371 83
imp 2372 2285
imp 2357 2373
= 116 1
imp 2375 246
= 196 297
imp 2377 83
all 2378
imp 2379 83
= 10 419
imp 2381 83
all 2382
imp 2383 83
* 297 20
+ 2385 0
= 2386 419
imp 2387 83
imp 2384 2388
imp 2389 83
imp 2390 83
all 2391
imp 2392 83
imp 2380 2393
imp 2394 83
imp 2376 2395
imp 2396 83
= 0 297
imp 2375 2398
+ 426 8
= 2400 419
imp 2401 83
all 2402
imp 2403 83
imp 2404 83
imp 332 2405
imp 2406 83
imp 2380 2407
imp 2408 83
imp 2399 2409
imp 2410 83
imp 2411 335
imp 2397 2412
all 2413
= 257 589
imp 2415 83
imp 255 2416
imp 2417 83
imp 2418 83
all 2419
imp 2420 83
imp 251 2421
imp 2422 83
imp 247 2423
imp 2424 83
= 0 419
imp 245 2426
= 355 589
imp 2428 83
all 2429
imp 2430 83
imp 2431 83
imp 230 2432
imp 2433 83
imp 251 2434
imp 2435 83
imp 2427 2436
imp 2437 83
= 231 419
imp 2438 2439
imp 2425 2440
all 2441
all 2442
spec 378 101 453
spec 2443 20 2444
spec 2414 0 2445
spec 2374 8 2446
mp 2295 2447 453
mp 2340 2448 453
* 0 20
+ 2450 8
+ 137 20
= 0 2452
= 2452 45
* 0 101
= 354 2455
spec 66 20 453
spec 2456 0 2457
refl 382
law 2459
subst 2454 70 2450 2458 2460
subst 2453 382 2451 2461 2460
+ 8 2450
= 28 45
spec 18 8 453
spec 2464 2450 2465
= 2321 28
refl 2318
law 2468
subst 2467 70 2450 2458 2469
subst 2322 2463 2451 2466 2470
subst 2322 2451 382 2462 2471
subst 2322 382 101 2449 2472
mp 2319 2320 2473
intro 2474
mp 2317 453 2475
intro 2476
gen 2477
mp 2297 2313 2478
intro 2479
dne 2480
intro 2481
gen 2482
gen 2483
gen 2484
mp 401 2283 2485
intro 2486
imp 245 83
imp 2341 245
+ 323 0
= 2490 297
imp 2491 83
imp 332 2492
imp 2493 83
imp 2494 83
all 2495
imp 2496 83
imp 2346 2497
imp 2498 83
imp 2489 2499
imp 2500 83
imp 2372 261
imp 2501 2502
imp 2346 2503
imp 2411 338
imp 2397 2505
imp 2380 2506
all 2507
imp 2439 83
imp 230 2509
imp 2510 83
imp 2438 2511
imp 2425 2512
imp 251 2513
all 2514
all 2515
spec 372 101 453
spec 2516 20 2517
spec 2508 8 2518
spec 2504 0 2519
= 1 20
imp 2521 83
= 5 101
imp 2523 83
all 2524
imp 2525 83
imp 1760 83
imp 2527 200
imp 91 2528
spec 190 1 453
spec 2529 20 2530
spec 91 20 453
mp 2526 2531 2532
subst 171 1 20 453 1800
mp 245 453 2534
intro 2535
mp 2522 2533 2536
mp 251 2520 2537
mp 268 2538 453
mp 366 2539 453
mp 232 453 453
intro 2541
intro 2542
mp 234 2540 2543
intro 2544
dne 2545
mp 232 453 2546
intro 2547
+ 256 8
= 2549 0
mp 353 453 453
intro 2551
intro 2552
mp 365 453 2553
intro 2554
dne 2555
mp 245 2556 453
= 2549 16
= 256 0
= 256 2450
refl 69
law 2561
subst 2560 20 1 453 2562
subst 2559 521 1 1199 2563
refl 231
law 2565
subst 2558 69 1 2564 2566
subst 2550 5 0 2226 2567
subst 2550 0 101 2557 2568
mp 232 453 2569
intro 2570
mp 2488 2548 2571
intro 2572
dne 2573
intro 2574
intro 2575
gen 2576
gen 2577
gen 2578
gen 2579
mp 379 2487 2580
intro 2581
mp 265 453 453
intro 2583
intro 2584
mp 267 453 2585
intro 2586
dne 2587
mp 251 2588 453
= 149 116
imp 2590 83
all 2591
imp 2592 83
= 2549 116
imp 2594 83
imp 2593 2595
imp 2596 83
+ 2360 20
= 2598 297
imp 2599 83
all 2600
imp 2601 83
imp 2602 83
imp 2593 2603
imp 2604 83
imp 322 2600
imp 2606 83
* 297 116
+ 2608 0
= 2609 419
imp 2610 83
imp 2384 2611
imp 2612 83
= 8 20
imp 2614 83
imp 810 2615
= 149 297
imp 2617 83
all 2618
imp 2619 83
+ 323 8
= 2621 297
imp 2622 83
imp 2620 2623
imp 2624 83
= 318 419
imp 2626 83
all 2627
imp 2628 83
+ 2608 20
= 2630 419
imp 2631 83
imp 2629 2632
imp 2633 83
* 297 8
+ 2635 0
= 2636 419
imp 2637 83
imp 2384 2638
imp 2639 83
imp 1768 341
imp 2641 83
imp 2640 2642
imp 2634 2643
= 296 589
imp 2645 83
all 2646
imp 2647 83
* 419 297
+ 2649 101
= 2650 589
imp 2651 83
imp 2648 2652
imp 2653 83
= 10 589
imp 2655 83
all 2656
imp 2657 83
+ 2011 0
= 2659 589
imp 2660 83
imp 2658 2661
imp 2662 83
= 297 8
imp 810 83
imp 2664 2665
imp 2666 83
imp 2663 2667
imp 2654 2668
all 2669
= 318 2139
imp 2671 83
all 2672
imp 2673 83
* 589 419
+ 2675 20
= 2676 2139
imp 2677 83
imp 2674 2678
imp 2679 83
= 10 2139
imp 2681 83
all 2682
imp 2683 83
+ 2009 0
= 2685 2139
imp 2686 83
imp 2684 2687
imp 2688 83
= 419 8
imp 2690 341
imp 2691 83
imp 2689 2692
imp 2680 2693
all 2694
all 2695
v n9
= 318 2697
imp 2698 83
all 2699
imp 2700 83
* 2139 101
+ 2702 20
= 2703 2697
imp 2704 83
imp 2701 2705
imp 2706 83
= 10 2697
imp 2708 83
all 2709
imp 2710 83
* 2139 8
+ 2712 0
= 2713 2697
imp 2714 83
imp 2711 2715
imp 2716 83
imp 2717 343
imp 2707 2718
all 2719
all 2720
all 2721
v n10
= 324 2723
imp 2724 83
imp 322 2725
imp 2726 83
= 334 2723
imp 2728 83
imp 332 2729
imp 2730 83
imp 2731 343
imp 2727 2732
all 2733
all 2734
all 2735
all 2736
spec 350 297 453
spec 2737 116 2738
spec 2722 101 2739
spec 2696 8 2740
spec 2670 0 2741
spec 2644 20 2742
mp 2625 2743 453
mp 2607 2744 453
mp 2614 453 453
intro 2746
intro 2747
mp 2616 2745 2748
intro 2749
dne 2750
subst 2613 8 20 2751 453
intro 2752
mp 322 453 453
mp 2599 2754 453
intro 2755
mp 2607 2753 2756
mp 328 453 2757
intro 2758
gen 2759
mp 2601 453 2760
intro 2761
dne 2762
intro 2763
mp 2602 453 453
intro 2765
intro 2766
mp 2604 453 2767
intro 2768
dne 2769
mp 2602 2764 2770
intro 2771
mp 2593 453 453
intro 2773
intro 2774
mp 2604 453 2775
intro 2776
dne 2777
mp 2593 2772 2778
intro 2779
= 8 116
imp 2341 2781
imp 2346 2605
imp 2783 83
imp 2782 2784
mp 2783 453 453
intro 2786
intro 2787
mp 2785 453 2788
intro 2789
dne 2790
mp 2346 2791 453
mp 2605 2780 2792
intro 2793
mp 258 453 453
intro 2795
intro 2796
mp 260 453 2797
intro 2798
dne 2799
mp 258 2794 2800
intro 2801
mp 255 453 453
intro 2803
intro 2804
mp 260 453 2805
intro 2806
dne 2807
mp 255 2802 2808
intro 2809
mp 261 2810 453
mp 2597 453 2811
intro 2812
gen 2813
mp 263 2589 2814
intro 2815
dne 2816
intro 2817
intro 2818
intro 2819
gen 2820
gen 2821
gen 2822
gen 2823
mp 373 2582 2824
intro 2825
= 297 173
imp 2827 83
all 2828
spec 201 116 453
= 196 208
imp 2831 83
all 2832
imp 2833 83
= 196 295
imp 2835 83
all 2836
imp 2837 83
= 296 8
imp 2839 83
all 2840
imp 2841 83
imp 2842 200
imp 2838 2843
imp 97 200
imp 278 2845
all 2846
spec 114 54 453
spec 2847 148 2848
spec 2844 116 2849
imp 91 206
spec 155 1 453
spec 2851 20 2852
mp 2526 2853 2532
mp 2834 2850 2854
intro 2754
intro 2856
mp 327 453 2857
intro 2858
dne 2859
mp 322 2855 2860
mp 2380 2830 2861
= 116 20
imp 339 83
imp 2863 2864
imp 2865 83
= 296 9
imp 2867 83
all 2868
imp 2869 83
* 173 116
+ 2871 101
= 2872 419
imp 2873 83
imp 2870 2874
imp 2875 83
* 173 20
+ 2877 8
= 2878 419
imp 2879 83
imp 153 2880
imp 2881 83
= 102 297
imp 2883 83
all 2884
imp 2885 83
= 2062 101
imp 2887 83
all 2888
imp 2889 83
= 2165 8
imp 2891 83
all 2892
imp 2893 83
= 11 419
imp 2895 83
all 2896
imp 2897 83
= 297 0
imp 2898 2899
imp 2894 2900
spec 194 116 453
spec 2901 20 2902
= 318 148
imp 2904 83
all 2905
imp 2906 83
* 9 101
+ 2908 20
= 2909 589
+ 58 116
= 2911 589
= 11 116
imp 2913 83
all 2914
imp 2915 83
imp 2912 2916
imp 2910 2917
imp 2907 2918
= 296 208
imp 2920 83
all 2921
imp 2922 83
* 148 8
+ 2924 101
= 2925 2139
* 148 0
+ 2927 297
= 2928 2139
imp 2929 184
imp 2926 2930
imp 2923 2931
all 2932
= 1887 295
imp 2934 83
all 2935
imp 2936 83
* 208 8
+ 2938 116
= 2939 2697
+ 213 20
= 2941 2697
imp 2942 184
imp 2940 2943
imp 2937 2944
all 2945
all 2946
= 304 2723
= 307 2723
imp 2949 184
imp 2948 2950
imp 302 2951
all 2952
all 2953
all 2954
v n11
= 304 2956
= 307 2956
imp 2958 184
imp 2957 2959
imp 302 2960
all 2961
all 2962
all 2963
all 2964
spec 316 419 453
spec 2965 0 2966
spec 2955 8 2967
spec 2947 101 2968
spec 2933 20 2969
spec 2919 116 2970
mp 153 2971 453
mp 2879 2972 453
mp 2873 2973 453
mp 2890 2903 2974
= 1887 148
imp 2976 83
all 2977
imp 2978 83
* 9 297
+ 2980 116
= 2981 589
+ 58 20
= 2983 589
imp 2984 2898
imp 2982 2985
imp 2979 2986
= 1901 208
imp 2988 83
all 2989
imp 2990 83
+ 2924 297
= 2992 2139
+ 2927 101
= 2994 2139
imp 2995 184
imp 2993 2996
imp 2991 2997
all 2998
s 589
+ 3000 0
= 3001 295
imp 3002 83
all 3003
imp 3004 83
+ 2938 419
= 3006 2697
imp 3007 2943
imp 3005 3008
all 3009
all 3010
spec 2955 101 2967
spec 3011 8 3012
spec 2999 116 3013
spec 2987 20 3014
mp 2870 3015 453
mp 2873 3016 453
mp 2879 3017 453
mp 2886 2975 3018
mp 2863 453 3019
+ 2871 8
= 2872 3021
= 2191 45
imp 3023 2863
= 2063 16
imp 3025 2664
all 3026
spec 49 101 453
spec 3027 8 3028
spec 3024 2871 3029
= 2981 0
= 589 0
= 2909 2983
refl 116
law 3034
subst 2398 116 20 3019 3035
refl 2878
law 3037
subst 3033 20 116 3036 3038
= 0 2909
subst 3040 2878 419 453 3038
subst 3032 2878 3021 3039 3041
subst 3031 419 3021 3042 453
mp 3022 3030 3043
mp 339 3020 3044
intro 3045
intro 3046
mp 2879 453 453
intro 3048
intro 3049
mp 2881 453 3050
intro 3051
dne 3052
mp 2879 3047 3053
intro 3054
mp 153 453 453
intro 3056
intro 3057
mp 2881 453 3058
intro 3059
dne 3060
mp 153 3055 3061
intro 3062
= 318 8
imp 3064 83
all 3065
imp 3066 83
+ 2455 20
= 3068 589
imp 3069 83
imp 3067 3070
imp 3071 83
subst 3072 297 173 453 453
mp 2882 3063 3073
intro 3074
mp 2873 453 453
intro 3076
intro 3077
mp 2875 453 3078
intro 3079
dne 3080
mp 2873 3075 3081
intro 3082
mp 2870 453 453
intro 3084
intro 3085
mp 2875 453 3086
intro 3087
dne 3088
mp 2870 3083 3089
intro 3090
= 1887 8
imp 3092 83
all 3093
imp 3094 83
+ 2035 116
= 3096 589
imp 3097 83
imp 3095 3098
imp 3099 83
subst 3100 297 173 453 453
mp 2876 3091 3101
mp 2866 453 3102
intro 3103
gen 3104
mp 2829 2862 3105
intro 3106
dne 3107
intro 3108
intro 3109
gen 3110
gen 3111
gen 3112
gen 3113
gen 3114
gen 3115
mp 351 2826 3116
intro 3117
* 298 20
+ 3119 116
s 3120
+ 3121 0
= 3122 3120
imp 3123 83
all 3124
imp 3125 83
spec 161 304 453
* 298 8
+ 3128 101
+ 3129 0
= 3130 3120
imp 3131 83
all 3132
imp 3133 83
= 3122 3129
imp 3135 83
all 3136
imp 3137 83
* 1852 101
+ 3139 297
s 3140
+ 3141 0
* 1852 20
+ 3143 116
= 3142 3144
imp 3145 83
all 3146
imp 3147 83
+ 3144 0
= 3149 8
imp 3150 83
all 3151
imp 3152 83
= 3142 8
imp 3154 83
all 3155
imp 3156 83
imp 3153 3157
imp 3148 3158
* 3000 116
+ 3160 419
s 3161
+ 3162 0
= 3163 20
imp 3164 83
all 3165
imp 3166 83
= 3163 8
imp 3168 83
all 3169
imp 3170 83
imp 97 3171
imp 3167 3172
all 3173
s 304
spec 114 3175 453
spec 3174 307 3176
spec 3159 304 3177
+ 3119 298
+ 3179 0
= 3180 3129
imp 3181 83
all 3182
imp 3183 83
= 3122 3179
imp 3185 83
all 3186
imp 3187 83
+ 3139 1852
= 3142 3189
imp 3190 83
all 3191
imp 3192 83
+ 3189 0
= 3194 8
imp 3195 83
all 3196
imp 3197 83
imp 3198 3157
imp 3193 3199
+ 303 295
spec 3174 3201 3176
spec 3200 307 3202
+ 3119 295
+ 3204 0
= 3205 3179
imp 3206 83
all 3207
imp 3208 83
= 3122 3204
imp 3210 83
all 3211
imp 3212 83
+ 3139 298
= 3142 3214
imp 3215 83
all 3216
imp 3217 83
+ 3214 0
= 3219 8
imp 3220 83
all 3221
imp 3222 83
imp 3223 3157
imp 3218 3224
+ 303 208
spec 3174 3226 3176
spec 3225 3201 3227
= 3175 3226
= 3121 0
imp 3230 3157
spec 99 3175 453
spec 3231 3226 3232
= 0 3204
addS 303 101
law 3235
refl 3226
law 3237
subst 3234 3226 3175 3236 3238
mp 3229 3233 3239
mp 3213 3228 3240
+ 3119 0
= 3242 3119
imp 3243 83
all 3244
imp 3245 83
+ 3139 0
= 3247 3139
imp 3248 83
all 3249
imp 3250 83
+ 3139 8
= 3219 3252
imp 3253 83
all 3254
imp 3255 83
imp 3095 3256
imp 3251 3257
+ 3160 0
= 3259 3160
imp 3260 83
all 3261
imp 3262 83
+ 3160 20
+ 3264 0
+ 3160 8
= 3265 3266
imp 3267 83
all 3268
imp 3269 83
imp 97 3270
imp 3263 3271
all 3272
s 2139
* 3274 297
+ 3275 0
= 3276 101
imp 3277 83
all 3278
imp 3279 83
+ 3275 20
+ 3281 0
= 3282 124
imp 3283 83
all 3284
imp 3285 83
imp 97 3286
imp 3280 3287
all 3288
all 3289
spec 133 303 453
spec 3290 303 3291
spec 3273 208 3292
spec 3258 295 3293
spec 86 303 453
mp 3246 3294 3295
mp 302 3296 453
mp 3209 3241 3297
mp 3188 3203 3298
+ 3128 0
= 3300 3129
imp 3301 83
all 3302
imp 3303 83
= 3180 3128
imp 3305 83
all 3306
imp 3307 83
= 3194 3143
imp 3309 83
all 3310
imp 3311 83
+ 3143 0
= 3313 8
imp 3314 83
all 3315
imp 3316 83
imp 3317 3198
imp 3312 3318
+ 3160 3000
+ 3320 0
= 3321 20
imp 3322 83
all 3323
imp 3324 83
= 3321 8
imp 3326 83
all 3327
imp 3328 83
imp 97 3329
imp 3325 3330
all 3331
spec 114 3201 453
spec 3332 306 3333
spec 3319 307 3334
* 298 148
+ 3336 0
= 3337 3128
imp 3338 83
all 3339
imp 3340 83
= 3180 3336
imp 3342 83
all 3343
imp 3344 83
* 1852 208
= 3194 3346
imp 3347 83
all 3348
imp 3349 83
+ 3346 0
= 3351 8
imp 3352 83
all 3353
imp 3354 83
imp 3355 3198
imp 3350 3356
* 295 9
spec 3332 3358 3333
spec 3357 306 3359
= 3201 3358
= 3179 0
imp 3362 3198
spec 99 3201 453
spec 3363 3358 3364
= 0 3336
mulS 295 8
law 3367
refl 3358
law 3369
subst 3366 3358 3201 3368 3370
mp 3361 3365 3371
mp 3345 3360 3372
= 1887 298
imp 3374 83
all 3375
imp 3376 83
= 1901 1852
imp 3378 83
all 3379
imp 3380 83
* 1852 8
= 3351 3382
imp 3383 83
all 3384
imp 3385 83
imp 3067 3386
imp 3381 3387
= 3001 3000
imp 3389 83
all 3390
imp 3391 83
* 3000 20
+ 3393 0
* 3000 8
= 3394 3395
imp 3396 83
all 3397
imp 3398 83
imp 97 3399
imp 3392 3400
all 3401
+ 3274 0
= 3403 101
imp 3404 83
all 3405
imp 3406 83
* 3274 20
+ 3408 0
= 3409 137
imp 3410 83
all 3411
imp 3412 83
imp 97 3413
imp 3407 3414
all 3415
all 3416
spec 146 295 453
spec 3417 295 3418
spec 3402 9 3419
spec 3388 0 3420
spec 86 295 453
mp 3377 3421 3422
mp 166 3423 453
mp 3341 3373 3424
mp 3308 3335 3425
= 307 307
spec 3302 20 453
refl 307
law 3429
mp 3427 3428 3430
intro 3431
mp 3304 3426 3432
mp 3184 3299 3433
mp 3138 3178 3434
= 307 304
= 3129 0
imp 3437 3153
spec 99 307 453
spec 3438 304 3439
= 0 3120
refl 304
law 3442
subst 3441 304 297 453 3443
subst 3437 297 304 3444 453
mp 3436 3440 3445
mp 3134 3435 3446
mp 3126 3127 3447
intro 3448
imp 184 83
spec 293 0 453
spec 292 8 3451
mp 3450 3452 453
mp 166 3449 3453
intro 3454
dne 3455
intro 3456
intro 3457
intro 3458
gen 3459
gen 3460
gen 3461
gen 3462
gen 3463
gen 3464
mp 317 3118 3465
intro 3466
= 0 8
imp 3468 83
spec 190 0 453
spec 189 8 3470
imp 110 83
imp 3472 397
spec 186 8 453
spec 3473 0 3474
mp 180 3475 453
mp 184 3471 3476
refl 0
law 3478
subst 3468 0 8 453 3479
mp 93 1925 3480
mp 97 453 3481
intro 3482
mp 3469 3477 3483
intro 3484
gen 3485
gen 3486
mp 294 3467 3487
intro 3488
= 231 116
imp 3490 83
imp 230 3491
imp 3492 83
imp 3493 83
all 3494
imp 3495 83
imp 3496 83
all 3497
imp 3498 83
imp 200 3499
spec 243 8 453
spec 3500 0 3501
spec 2529 0 2530
spec 91 0 453
mp 91 3503 3504
subst 171 1 0 453 1800
mp 171 453 3506
intro 3507
mp 2527 3505 3508
mp 200 3502 3509
imp 2297 83
imp 2341 171
imp 338 83
all 3513
imp 3514 83
imp 2346 3515
imp 3516 83
imp 3512 3517
imp 3518 83
imp 3519 83
all 3520
imp 3521 83
spec 3520 8 453
imp 261 2501
imp 338 2397
all 3525
imp 2511 2425
all 3527
all 3528
spec 272 101 453
spec 3529 20 3530
spec 3526 8 3531
spec 3524 0 3532
mp 235 3533 453
mp 268 3523 3534
intro 3535
mp 3522 453 3536
intro 3537
gen 3538
mp 237 453 3539
intro 3540
dne 3541
mp 3511 453 3542
intro 3543
gen 3544
mp 240 3510 3545
intro 3546
dne 3547
mp 285 453 3548
intro 3549
imp 171 1794
* 8 1
+ 3552 0
= 3553 20
imp 3554 83
imp 291 3555
imp 3556 83
imp 3557 83
all 3558
imp 3559 83
imp 200 3560
imp 3561 83
imp 3551 3562
imp 3563 83
spec 283 1 453
intro 1800
mp 3551 453 3566
imp 200 2527
spec 169 1 453
spec 3568 0 3569
mp 200 3570 453
subst 3468 0 1 453 3479
mp 1760 3571 3572
intro 3573
dne 3574
intro 3575
mp 3561 3567 3576
intro 3577
mp 3564 3565 3578
intro 3579
mp 285 453 3580
intro 3581
mp 172 3550 3582
intro 3583
dne 3584
gen 3585
gen 3586
mp 287 3489 3587
intro 3588
spec 3568 20 3569
= 196 148
imp 3591 83
all 3592
imp 3593 83
imp 166 200
imp 3594 3595
spec 2847 173 2848
spec 3596 20 3597
spec 2851 0 2852
mp 91 3599 3504
mp 206 3598 3600
mp 230 453 453
intro 3602
intro 3603
mp 234 453 3604
intro 3605
dne 3606
mp 230 3601 3607
mp 251 3590 3608
refl 20
law 3610
subst 352 20 1 453 3611
mp 2521 3609 3612
intro 3613
dne 3614
intro 3615
mp 247 453 3616
spec 262 0 453
mp 235 3618 453
intro 3619
intro 3620
mp 265 3617 3621
intro 3622
intro 3623
gen 3624
gen 3625
gen 3626
gen 3627
mp 273 3589 3628
intro 3629
spec 201 0 453
mp 200 3631 453
imp 2291 83
all 3633
imp 3634 83
imp 2304 83
all 3636
imp 3637 83
refl 8
law 3639
subst 380 8 173 453 3640
= 10 148
imp 3642 83
all 3643
imp 3644 83
+ 2927 8
= 3646 116
imp 3647 83
all 3648
imp 3649 83
imp 3650 83
imp 3645 3651
imp 3652 83
imp 3653 83
all 3654
spec 225 0 453
spec 224 20 3656
= 10 295
imp 3658 83
all 3659
imp 3660 83
+ 2938 0
= 3662 297
imp 3663 83
imp 3661 3664
imp 3665 83
imp 3666 83
all 3667
imp 3668 83
imp 3669 83
all 3670
imp 3671 83
= 10 298
imp 3673 83
all 3674
imp 3675 83
+ 303 0
= 3677 419
imp 3678 83
imp 3676 3679
imp 3680 83
imp 3681 83
all 3682
imp 3683 83
imp 3684 83
all 3685
imp 3686 83
spec 3685 0 453
= 149 208
imp 3689 83
all 3690
imp 3691 83
imp 3692 3648
imp 3693 83
spec 3667 8 453
mp 3692 453 453
mp 3647 3696 453
intro 3697
mp 3694 3695 3698
intro 3699
mp 3669 3688 3700
intro 3701
mp 3687 453 3702
intro 3703
gen 3704
mp 3649 453 3705
intro 3706
dne 3707
intro 3708
mp 3650 453 453
intro 3710
intro 3711
mp 3652 453 3712
intro 3713
dne 3714
mp 3650 3709 3715
intro 3716
mp 3645 453 453
intro 3718
intro 3719
mp 3652 453 3720
intro 3721
dne 3722
mp 3645 3717 3723
intro 3724
mp 3653 3725 453
mp 3672 453 3726
intro 3727
gen 3728
mp 3655 3657 3729
intro 3730
dne 3731
subst 3638 173 8 3641 3732
mp 3635 453 3733
intro 3734
gen 3735
mp 176 3632 3736
intro 3737
dne 3738
intro 3739
gen 3740
gen 3741
mp 244 3630 3742
intro 3743
= 214 148
imp 3745 83
all 3746
imp 3747 83
imp 3748 83
imp 212 3749
imp 3750 83
imp 3751 83
all 3752
imp 3753 83
imp 224 3754
all 3755
= 3646 1
imp 3757 83
all 3758
imp 3759 83
imp 3760 83
imp 3645 3761
imp 3762 83
imp 3763 83
all 3764
imp 3765 83
ind 224
+ 58 1
= 3768 1
imp 3769 83
all 3770
imp 3771 83
imp 3772 83
imp 206 3773
imp 3774 83
spec 3764 1 453
spec 206 0 453
mp 206 453 3777
* 173 1
+ 3779 1
= 3780 1
spec 3770 1 453
* 9 1
+ 3783 1
= 3784 0
mul0 173
law 3786
add0 3779
law 3788
subst 3785 3779 1 3787 3789
mp 3781 3782 3790
intro 3791
mp 3772 3778 3792
intro 3793
mp 3775 3776 3794
intro 3795
mp 3766 3767 3796
+ 306 8
= 3798 208
imp 3799 83
all 3800
imp 3801 83
imp 3802 83
imp 3661 3803
imp 3804 83
imp 3805 83
all 3806
imp 3807 83
mp 218 453 453
intro 3809
intro 3810
mp 220 453 3811
intro 3812
dne 3813
* 298 0
+ 3815 8
= 3816 295
imp 3817 83
all 3818
imp 3819 83
imp 3820 83
imp 3676 3821
imp 3822 83
imp 3823 83
all 3824
imp 3825 83
= 9 208
imp 3827 83
s 148
+ 3829 0
= 3830 295
imp 3831 83
all 3832
imp 3833 83
+ 306 148
= 3835 208
imp 3836 83
all 3837
imp 3838 83
imp 3839 83
imp 3834 3840
imp 3841 83
spec 3824 9 453
= 149 295
imp 3844 83
all 3845
imp 3846 83
= 148 0
imp 3848 83
s 208
+ 3850 0
= 3851 8
imp 3852 83
all 3853
imp 3854 83
imp 3849 3855
imp 3067 3856
spec 190 9 453
spec 3857 208 3858
mp 3847 3859 453
mp 3828 3860 453
mp 3834 453 3861
+ 213 9
= 3863 148
spec 3837 0 453
+ 303 148
= 3866 0
s 214
+ 303 20
s 3869
= 3870 173
refl 3868
law 3872
subst 3871 214 20 453 3873
addS 213 8
law 3875
subst 3867 3868 148 3874 3876
mp 3864 3865 3877
intro 3878
mp 3839 3862 3879
intro 3880
mp 3842 3843 3881
intro 3882
mp 3826 453 3883
intro 3884
+ 306 1
= 3886 208
imp 3887 83
all 3888
imp 3889 83
imp 3890 83
imp 2838 3891
imp 3892 83
spec 3824 1 453
spec 206 101 453
mp 2838 453 3895
* 208 173
+ 3897 1
= 3898 148
spec 3888 173 453
+ 3358 1
= 3901 0
+ 213 208
= 3201 0
+ 64 0
+ 64 148
= 3905 3906
= 0 295
= 0 148
refl 9
law 3910
subst 3909 9 208 453 3911
refl 208
law 3913
subst 3908 208 9 3912 3914
+ 58 9
refl 3916
law 3917
subst 3907 9 208 3915 3918
subst 3904 3863 148 3877 3919
mulS 208 0
law 3921
add0 3897
law 3923
subst 3902 3897 3903 3922 3924
subst 3902 3903 148 3920 3925
mp 3899 3900 3926
intro 3927
mp 3890 3896 3928
intro 3929
mp 3893 3894 3930
intro 3931
mp 3826 453 3932
intro 3933
mp 3828 3885 3934
intro 3935
dne 3936
mp 3826 453 3937
intro 3938
gen 3939
mp 217 3814 3940
intro 3941
dne 3942
intro 3943
mp 212 453 453
intro 3945
intro 3946
mp 220 453 3947
intro 3948
dne 3949
mp 212 3944 3950
mp 3808 453 3951
intro 3952
gen 3953
mp 223 453 3954
intro 3955
dne 3956
intro 3957
gen 3958
mp 3756 3797 3959
gen 3960
mp 226 3744 3961
intro 3962
gen 3600
mp 207 3963 3964
intro 3965
spec 178 0 453
mp 172 3967 3574
intro 3968
gen 3969
mp 202 3966 3970
intro 3971
= 149 20
imp 3973 83
all 3974
imp 3975 83
spec 161 8 453
imp 97 3067
imp 1876 3978
= 296 20
imp 3980 83
all 3981
imp 3982 83
imp 97 2842
imp 3983 3984
all 3985
spec 114 9 453
spec 3986 0 3987
spec 3979 8 3988
imp 341 3067
imp 110 3990
spec 190 8 453
spec 3991 0 3992
mp 97 3993 453
mp 167 3994 453
mp 166 3989 3995
mp 184 3996 453
mp 3976 3977 3997
intro 3998
dne 3999
intro 4000
intro 4001
gen 4002
gen 4003
mp 195 3972 4004
intro 4005
mp 172 3967 453
spec 1878 0 453
+ 295 8
= 4009 0
= 0 122
refl 124
law 4012
subst 4011 124 20 453 4013
subst 352 20 124 4014 3611
= 4009 117
+ 54 2270
+ 101 173
+ 116 9
= 0 4019
= 4019 0
+ 101 196
+ 54 8
+ 116 4023
= 4024 0
+ 54 102
+ 54 1893
= 4027 196
= 117 2191
spec 18 101 453
spec 4029 0 4030
refl 4026
law 4032
subst 4028 102 2270 4031 4033
+ 116 196
+ 54 117
= 4035 4036
+ 297 11
+ 8 2062
= 4038 4039
all 4040
spec 37 101 453
spec 4041 54 4042
spec 4037 0 4043
subst 4025 4026 4017 4034 4044
= 4019 117
refl 4018
law 4047
subst 4046 173 196 2259 4048
subst 4021 4022 4017 4045 4049
subst 4020 4018 4017 4050 4048
+ 772 0
+ 1097 8
= 4053 0
+ 1097 0
= 4055 4036
+ 4023 0
+ 54 11
= 4057 4058
all 4059
spec 26 54 453
spec 4060 101 4061
spec 4056 0 4062
subst 4054 4026 4017 4034 4063
= 4009 16
= 295 0
spec 4029 54 4030
= 0 1935
= 1935 0
s 466
s 487
= 4071 173
add0 101
law 4073
refl 4070
law 4075
subst 4072 466 101 4074 4076
addS 101 1
law 4078
subst 4069 4070 208 4077 4079
refl 1932
law 4081
subst 4068 1932 208 4080 4082
subst 4066 1932 772 4067 4083
refl 318
law 4085
subst 4065 208 772 4084 4086
subst 4010 4052 4017 4064 4087
subst 4010 4017 4018 4051 4088
subst 4016 173 8 3641 4089
subst 4010 124 20 4015 4090
mp 1873 4008 4091
intro 4092
mp 1880 453 4093
intro 4094
gen 4095
mp 176 4007 4096
intro 4097
dne 4098
mp 1876 453 4099
intro 4100
= 101 102
= 0 466
refl 443
law 4104
subst 4103 443 20 1170 4105
subst 4102 1 0 3572 4106
subst 810 28 8 453 4107
mp 40 453 4108
intro 4109
dne 4110
mp 1876 453 4111
intro 4112
mp 172 4101 4113
intro 4114
dne 4115
mp 1876 453 4116
intro 4117
gen 4118
mp 96 453 4119
intro 4120
dne 4121
intro 4122
intro 4123
gen 4124
gen 4125
mp 191 4006 4126
intro 4127
imp 166 83
= 11 148
imp 4130 83
all 4131
imp 4132 83
imp 4129 4133
all 4134
imp 186 4135
all 4136
imp 91 83
imp 4138 442
all 4139
ind 186
mp 91 453 3504
intro 4142
dne 4143
intro 4144
gen 4145
mp 4140 4141 4146
= 28 208
imp 4148 83
all 4149
imp 4150 83
= 11 295
imp 4152 83
all 4153
imp 4154 83
spec 155 0 453
spec 154 20 4156
= 117 8
imp 4158 83
all 4159
imp 4160 83
imp 4161 83
imp 4162 2916
spec 4163 0 453
imp 4161 2870
spec 155 20 453
spec 4165 0 4166
mp 110 4167 453
subst 2842 173 8 3641 4168
mp 1876 453 4169
intro 4170
mp 3472 4164 4171
mp 397 4157 4172
subst 4155 173 8 3641 4173
mp 4151 453 4174
intro 4175
gen 4176
mp 176 4007 4177
intro 4178
dne 4179
mp 4133 453 4180
intro 4181
= 11 208
imp 4183 83
all 4184
imp 4185 83
spec 91 9 453
subst 4186 1 0 3572 4187
mp 4133 453 4188
intro 4189
mp 172 4182 4190
intro 4191
dne 4192
intro 4193
gen 4194
intro 4195
gen 4196
mp 4137 4147 4197
mp 187 4128 4198
intro 4199
= 173 1
imp 4201 83
= 9 173
imp 4203 83
all 4204
imp 4205 83
imp 4202 4206
imp 178 4207
all 4208
imp 1794 83
= 1 173
imp 4211 83
all 4212
imp 4213 83
imp 4210 4214
ind 178
mp 1794 453 1800
intro 4217
dne 4218
intro 4219
mp 4215 4216 4220
= 173 173
spec 4204 0 453
refl 173
law 4224
mp 4222 4223 4225
intro 4226
intro 4227
intro 4228
gen 4229
mp 4209 4221 4230
mp 179 4200 4231
intro 4232
mp 166 3989 453
spec 99 0 453
spec 98 8 4235
subst 380 8 0 453 3640
mp 3468 4236 4237
mp 184 4234 4238
mp 3976 3977 4239
intro 4240
intro 4241
gen 4242
gen 4243
mp 170 4233 4244
intro 4245
nz 0
law 4247
+ 8 173
= 4249 451
+ 0 9
= 4251 2
= 9 1
imp 4252 4253
+ 0 148
= 4255 16
= 148 8
imp 4256 4257
all 4258
spec 49 173 453
spec 4259 1 4260
spec 4254 8 4261
+ 20 9
= 4263 0
+ 148 8
= 4265 0
= 0 443
refl 451
law 4268
subst 4267 451 8 1283 4269
subst 4266 8 451 4270 453
+ 54 16
= 0 4265
+ 936 8
= 4274 0
+ 54 21
= 4276 196
spec 2464 0 2465
refl 4058
law 4279
subst 4277 11 16 4278 4280
+ 936 0
+ 54 28
= 4282 4283
spec 4060 8 4061
spec 4284 0 4285
subst 4275 4058 4272 4281 4286
= 4265 16
spec 2464 54 2465
+ 20 54
= 0 4290
= 4290 0
s 443
= 4293 173
refl 2248
law 4295
subst 4294 451 8 1283 4296
addS 8 1
law 4298
subst 4292 2248 9 4297 4299
refl 2244
law 4301
subst 4291 2244 9 4300 4302
subst 3848 2244 4023 4289 4303
refl 10
law 4305
subst 4288 9 4023 4304 4306
subst 4266 4057 4272 4287 4307
subst 4273 10 4272 4308 4306
+ 8 196
+ 20 4023
= 4311 0
+ 20 196
= 4313 4283
+ 101 11
+ 8 102
= 4315 4316
all 4317
spec 37 8 453
spec 4318 54 4319
spec 4314 0 4320
subst 4312 4058 4272 4281 4321
= 4263 28
refl 4249
law 4324
subst 4323 173 196 2259 4325
subst 4264 4310 4272 4322 4326
subst 4264 4272 10 4309 4327
subst 4264 10 451 4271 4328
mp 4250 4262 4329
mp 4201 4248 4330
mp 83 453 4331
intro 4332
gen 4333
mp 159 453 4334
intro 4335
dne 4336
intro 4337
gen 4338
mp 162 4246 4339
intro 4340
spec 2905 0 453
= 455 173
= 0 124
refl 28
law 4345
subst 4344 28 8 453 4346
subst 380 8 28 4347 3640
+ 54 45
s 28
s 124
= 0 4351
= 4351 0
+ 45 54
+ 8 101
+ 4355 54
= 4356 0
+ 0 936
= 4310 4058
spec 37 0 453
spec 36 54 4360
spec 4359 20 4361
+ 0 4290
+ 8 1932
= 4364 11
= 102 2270
spec 18 20 453
spec 4366 54 4367
refl 4363
law 4369
subst 4365 4290 936 4368 4370
+ 4355 0
= 4372 4316
spec 26 0 453
spec 25 20 4374
spec 4373 54 4375
subst 4357 4363 4358 4371 4376
subst 4357 4358 4349 4362 4377
s 45
= 0 4356
+ 45 1
s 4381
+ 4355 1
s 4383
= 4384 173
add0 45
law 4386
refl 4382
law 4388
subst 4385 4381 45 4387 4389
addS 45 1
law 4391
subst 4357 4382 4379 4390 4392
refl 4354
law 4394
subst 4380 4354 4379 4393 4395
= 4351 173
spec 4366 0 4367
refl 4350
law 4399
subst 4397 28 45 4398 4400
subst 4353 4379 4354 4396 4401
subst 4353 4354 4349 4378 4402
subst 4352 4350 4349 4403 4400
+ 772 8
= 4405 0
+ 54 124
= 4407 196
refl 4283
law 4409
subst 4408 28 45 4398 4410
= 4052 4026
spec 4060 20 4061
spec 4412 0 4413
subst 4406 4283 4349 4411 4414
= 455 16
= 0 1932
= 1932 0
= 4070 173
refl 4293
law 4420
subst 4419 443 20 1170 4421
addS 20 1
law 4423
subst 4418 4293 148 4422 4424
refl 4290
law 4426
subst 4417 4290 148 4425 4427
subst 935 4290 936 4368 4428
refl 149
law 4430
subst 4416 148 936 4429 4431
subst 827 4282 4349 4415 4432
subst 827 4349 4350 4404 4433
subst 4343 28 8 4348 4434
mp 150 4342 4435
intro 4436
mp 2907 453 4437
intro 4438
gen 4439
mp 96 453 4440
intro 4441
dne 4442
intro 4443
gen 4444
gen 4445
mp 156 4341 4446
intro 4447
* 297 101
+ 4449 0
= 4450 135
imp 4451 83
all 4452
imp 4453 83
* 419 116
+ 4455 0
= 4456 4449
imp 4457 83
all 4458
imp 4459 83
* 8 101
+ 4461 2360
+ 4449 4462
= 4463 135
spec 4458 4462 453
* 20 116
+ 4466 64
+ 4455 4467
= 4468 2455
+ 297 8
+ 419 20
= 0 4471
refl 4470
law 4473
subst 4472 4470 116 453 4474
subst 2398 116 4470 4475 3035
* 4471 8
+ 4466 4477
+ 4455 4478
* 4471 0
= 4479 4480
= 0 1893
refl 102
law 4483
subst 4482 102 20 453 4484
subst 352 20 102 4485 3611
= 4479 0
* 101 297
+ 4461 4488
+ 2035 4489
+ 64 4490
* 4470 102
* 4471 1893
= 0 4493
= 4493 0
+ 8 297
* 4496 2270
+ 20 419
+ 8 116
* 4498 4499
= 4500 0
+ 64 4461
+ 2035 4488
+ 4502 4503
* 8 20
+ 4505 4466
* 116 419
+ 2043 4507
+ 4506 4508
= 4509 0
+ 4461 4503
+ 64 4511
+ 4466 4508
+ 4505 4513
+ 4505 0
= 4514 4515
+ 4466 2083
+ 4466 0
+ 2043 4518
= 4517 4519
+ 4488 11
+ 4488 0
+ 8 4522
= 4521 4523
all 4524
spec 37 4461 453
spec 4525 2035 4526
spec 4520 4488 4527
refl 4512
law 4529
subst 4516 4511 4490 4528 4530
+ 4506 0
+ 4505 4518
= 4532 4533
* 20 101
+ 4535 8
+ 4536 0
+ 4535 11
= 4537 4538
all 4539
spec 26 64 453
spec 4540 4461 4541
spec 4534 4503 4542
subst 4510 4512 4491 4531 4543
* 8 2270
* 297 2270
+ 4545 4546
* 20 4499
* 419 4499
+ 4548 4549
= 4550 0
+ 4502 4546
+ 4506 4549
= 4553 4532
= 4549 0
+ 426 4449
+ 2011 4455
= 4557 0
+ 2035 4449
+ 2043 4455
= 4560 2083
spec 2095 101 2096
refl 4559
law 4563
subst 4561 4449 4488 4562 4564
+ 0 4455
= 4557 4566
refl 4556
law 4568
subst 4567 426 2035 2097 4569
subst 4558 4559 4503 4565 4570
* 419 11
+ 2011 424
= 4572 4573
* 589 11
+ 2009 2085
= 4575 4576
all 4577
spec 74 297 453
spec 4578 0 4579
spec 4574 101 4580
subst 4555 4556 4503 4571 4581
refl 4552
law 4583
subst 4554 4546 4503 4582 4584
+ 0 4549
= 4550 4586
= 4548 0
+ 59 4461
+ 69 4466
+ 0 4466
= 4590 4591
= 70 2450
spec 66 8 453
spec 4593 0 4594
refl 4589
law 4596
subst 4592 59 64 4595 4597
* 101 11
+ 137 354
= 4599 4600
all 4601
spec 74 8 453
spec 4602 0 4603
spec 72 101 4604
subst 4588 4589 4502 4598 4605
refl 4547
law 4607
subst 4587 4545 4502 4606 4608
subst 4551 4552 4504 4585 4609
* 4498 0
+ 70 424
= 4611 4612
* 124 0
+ 354 59
= 4614 4615
all 4616
spec 80 8 453
spec 4617 297 4618
spec 4613 2270 4619
subst 4501 4547 4504 4610 4620
subst 4501 4504 4491 4544 4621
* 4496 102
* 4498 1893
= 4624 4611
refl 4623
law 4626
subst 4625 102 2270 4031 4627
* 0 1893
= 4493 4629
+ 0 419
= 2165 4631
spec 18 297 453
spec 4632 8 4633
refl 4492
law 4635
subst 4630 4470 4496 4634 4636
subst 4495 4623 4497 4628 4637
subst 4495 4497 4491 4622 4638
subst 4494 4492 4491 4639 4636
+ 2035 4461
+ 64 4641
+ 4488 4642
+ 2043 4466
+ 4505 4644
+ 4507 4645
= 4646 0
+ 4488 4641
+ 64 4648
+ 4507 4644
+ 4505 4650
= 4651 4515
= 4650 0
+ 4488 4461
+ 2035 4654
+ 4507 4466
+ 2043 4656
= 4657 2083
+ 4507 0
+ 0 4507
= 4659 4660
spec 18 4488 453
spec 4661 4461 4662
refl 4655
law 4664
subst 4658 4654 4489 4663 4665
+ 4507 2083
+ 2043 4659
= 4667 4668
* 297 589
+ 4670 11
+ 4670 0
+ 8 4672
= 4671 4673
all 4674
spec 37 4488 453
spec 4675 2035 4676
spec 4669 4461 4677
subst 4653 4655 4490 4666 4678
refl 4649
law 4680
subst 4652 4648 4490 4679 4681
+ 4507 4515
+ 4505 4659
= 4683 4684
spec 4675 64 4676
spec 4685 4641 4686
subst 4647 4649 4491 4682 4687
* 4470 0
+ 4461 4689
+ 4488 4690
+ 4507 4478
= 4692 4659
= 4478 0
+ 64 2035
+ 4461 4695
+ 4505 2043
+ 4466 4697
= 4698 0
+ 4461 2035
+ 64 4700
+ 4466 2043
+ 4505 4702
= 4703 4515
= 4518 4591
spec 18 4461 453
spec 4705 2035 4706
refl 4701
law 4708
subst 4704 4700 4641 4707 4709
+ 4466 4515
= 4711 4533
spec 4525 64 4526
spec 4712 2035 4713
subst 4699 4701 4642 4710 4714
= 4478 4518
= 4477 0
* 4496 0
* 4498 8
= 4719 0
+ 59 426
+ 69 2011
= 4722 0
+ 64 426
+ 4505 2011
= 4725 4515
refl 4724
law 4727
subst 4726 426 2035 2097 4728
+ 0 2011
= 4722 4730
refl 4721
law 4732
subst 4731 59 64 4595 4733
subst 4723 4724 4695 4729 4734
spec 4613 0 4619
subst 4720 4721 4695 4735 4736
= 4477 64
refl 4689
law 4739
subst 4738 4470 4496 4634 4740
subst 4717 4718 4695 4737 4741
refl 4690
law 4743
subst 4716 4689 4695 4742 4744
subst 4694 4696 4642 4715 4745
refl 4691
law 4747
subst 4693 4690 4642 4746 4748
+ 0 4478
= 4479 4750
+ 4449 4690
refl 4752
law 4753
subst 4751 4449 4488 4562 4754
subst 4487 4691 4643 4749 4755
subst 4487 4643 4491 4688 4756
subst 4487 4491 4492 4640 4757
subst 4481 102 20 4486 4758
subst 4469 4470 116 4476 4759
mp 4464 4465 4760
intro 4761
mp 4460 453 4762
intro 4763
gen 4764
mp 105 453 4765
intro 4766
dne 4767
mp 4454 453 4768
intro 4769
gen 4770
mp 120 453 4771
intro 4772
dne 4773
intro 4774
intro 4775
gen 4776
gen 4777
gen 4778
gen 4779
mp 147 4448 4780
intro 4781
+ 297 101
+ 4783 0
= 4784 122
imp 4785 83
all 4786
imp 4787 83
+ 419 116
+ 4789 0
= 4790 4783
imp 4791 83
all 4792
imp 4793 83
+ 4783 11
= 4795 122
spec 4792 11 453
+ 4789 21
= 4798 2270
+ 4471 0
= 4798 4800
= 4798 0
+ 101 297
+ 8 4803
+ 0 4804
+ 4470 102
+ 4471 1893
= 0 4807
= 4807 0
+ 4496 2270
+ 4498 4499
= 4811 0
+ 0 4803
+ 8 4813
spec 4318 0 4319
spec 35 4803 4815
+ 297 2270
+ 8 4817
+ 419 4499
+ 20 4819
= 4820 28
= 4819 0
+ 0 4783
+ 8 4789
= 4824 11
spec 4632 101 4633
refl 4823
law 4827
subst 4825 4783 4803 4826 4828
+ 589 11
+ 8 2115
= 4830 4831
all 4832
spec 37 297 453
spec 4833 0 4834
spec 2167 101 4835
subst 4822 4823 4813 4829 4836
refl 4818
law 4838
subst 4821 4817 4813 4837 4839
+ 4498 0
+ 20 2165
= 4841 4842
+ 124 0
= 4844 4315
all 4845
spec 26 8 453
spec 4846 297 4847
spec 4843 2270 4848
subst 4812 4818 4814 4840 4849
subst 4812 4814 4805 4816 4850
+ 4496 102
+ 4498 1893
= 4853 4841
refl 4852
law 4855
subst 4854 102 2270 4031 4856
+ 0 1893
= 4807 4858
refl 4806
law 4860
subst 4859 4470 4496 4634 4861
subst 4809 4852 4810 4857 4862
subst 4809 4810 4805 4851 4863
subst 4808 4806 4805 4864 4861
+ 4803 16
+ 116 419
+ 4867 2264
= 4868 0
+ 0 4496
+ 101 4870
+ 8 4498
+ 116 4872
= 4873 0
+ 101 4496
+ 0 4875
+ 116 4498
+ 8 4877
= 4878 11
+ 116 28
+ 20 117
= 4880 4881
spec 4041 8 4042
spec 4882 297 4883
refl 4876
law 4885
subst 4879 4875 4804 4884 4886
+ 116 11
+ 8 117
= 4888 4889
spec 4041 0 4042
spec 4890 4496 4891
subst 4874 4876 4805 4887 4892
+ 297 16
+ 101 4894
+ 419 2264
+ 116 4896
= 4897 117
= 4896 0
+ 0 4470
+ 8 4471
= 4901 11
refl 4900
law 4903
subst 4902 4470 4496 4634 4904
spec 2167 8 4835
subst 4899 4900 4870 4905 4906
refl 4895
law 4908
subst 4898 4894 4870 4907 4909
+ 4867 0
+ 116 2165
= 4911 4912
+ 4470 0
= 4914 4038
all 4915
spec 26 101 453
spec 4916 297 4917
spec 4913 16 4918
subst 4869 4895 4871 4910 4919
subst 4869 4871 4805 4893 4920
+ 4803 11
+ 4867 21
= 4923 4911
refl 4922
law 4925
subst 4924 11 16 4278 4926
+ 0 21
= 4798 4928
refl 4795
law 4930
subst 4929 4783 4803 4826 4931
subst 4802 4922 4866 4927 4932
subst 4802 4866 4805 4921 4933
subst 4802 4805 4806 4865 4934
subst 4801 102 20 4486 4935
subst 4799 4470 116 4476 4936
mp 4796 4797 4937
intro 4938
mp 4794 453 4939
intro 4940
gen 4941
mp 105 453 4942
intro 4943
dne 4944
mp 4788 453 4945
intro 4946
gen 4947
mp 120 453 4948
intro 4949
dne 4950
intro 4951
intro 4952
gen 4953
gen 4954
gen 4955
gen 4956
mp 134 4782 4957
intro 4958
= 117 20
imp 4960 83
all 4961
imp 4962 83
= 4888 20
spec 2888 11 453
+ 297 21
= 4966 0
= 4966 16
+ 297 20
= 0 4969
refl 1893
law 4971
subst 4970 1893 101 453 4972
refl 101
law 4974
subst 2358 101 1893 4973 4975
+ 0 4499
+ 1893 0
+ 4969 8
= 0 4979
= 4979 0
+ 4499 0
+ 20 297
+ 4983 8
= 4984 0
+ 8 2191
spec 35 116 4815
+ 20 4470
= 4988 28
spec 2064 0 2065
refl 4889
law 4991
subst 4989 117 2191 4990 4992
+ 4983 0
+ 20 2062
= 4994 4995
spec 4846 116 4847
spec 4996 0 4997
subst 4985 4889 4986 4993 4998
subst 4985 4986 4977 4987 4999
= 4979 16
spec 2064 8 2065
refl 4978
law 5003
subst 5001 1893 4499 5002 5004
subst 4981 4982 4977 5000 5005
subst 4980 4978 4977 5006 5004
+ 116 16
+ 297 2264
= 5009 0
+ 8 4969
= 5011 11
refl 4858
law 5013
subst 5012 1893 4499 5002 5014
spec 2168 0 2169
spec 4040 8 5016
subst 5010 4858 4977 5015 5017
= 4966 2062
refl 4888
law 5020
subst 5019 11 16 4278 5021
subst 4967 5008 4977 5018 5022
subst 4967 4977 4978 5007 5023
subst 4968 1893 101 4976 5024
subst 4967 102 20 4486 5025
mp 4964 4965 5026
intro 5027
mp 2890 453 5028
intro 5029
gen 5030
mp 105 453 5031
intro 5032
dne 5033
mp 4963 453 5034
intro 5035
gen 5036
mp 105 453 5037
intro 5038
dne 5039
intro 5040
intro 5041
gen 5042
gen 5043
gen 5044
mp 115 4959 5045
intro 5046
= 451 0
spec 95 1 453
subst 1723 8 0 453 1283
mp 5048 5049 5050
intro 5051
intro 5052
gen 5053
gen 5054
mp 100 5047 5055
intro 5056
spec 89 0 453
mp 6 5058 2226
intro 5059
gen 5060
mp 92 5057 5061
intro 5062
spec 84 1 453
mp 3 5064 1226
intro 5065
gen 5066
mp 87 5063 5067
intro 5068
* 402 8
= 5070 0
* 0 21
* 8 402
= 5073 0
+ 2450 64
+ 4461 4505
= 5076 0
+ 70 64
+ 137 4505
= 5079 2024
spec 66 0 453
spec 65 8 5081
refl 5078
law 5083
subst 5080 64 59 5082 5084
+ 0 4505
= 5076 5086
spec 65 20 5081
refl 5075
law 5089
subst 5087 2450 70 5088 5090
subst 5077 5078 77 5085 5091
* 8 102
+ 4461 59
= 5093 5094
spec 74 0 453
spec 73 20 5096
spec 5095 8 5097
subst 5074 5075 77 5092 5098
* 402 0
* 0 402
= 5100 5101
spec 66 21 453
spec 5102 0 5103
subst 5071 5072 77 5099 5104
gen 5105
gen 5106
gen 5107
mp 81 5069 5108
intro 5109
* 20 4249
* 20 173
+ 69 5112
= 5111 5113
imp 72 5114
all 5115
* 8 2
+ 59 3552
= 5117 5118
ind 72
* 20 451
= 5121 0
= 69 0
+ 59 1
+ 69 1
= 5125 231
* 20 1
= 0 5127
mul0 8
law 5129
refl 3552
law 5131
subst 5128 3552 1 5130 5132
refl 5124
law 5134
subst 5126 1 3552 5133 5135
= 0 5125
add0 59
law 5138
subst 5137 5124 59 5139 5135
subst 5123 5124 5118 5136 5140
= 5121 70
refl 5117
law 5143
subst 5142 2 0 1226 5144
subst 5122 59 5118 5141 5145
mp 5119 5120 5146
* 101 4263
= 5148 0
* 20 12
s 21
* 101 5151
= 5152 0
+ 68 20
* 101 21
+ 5155 101
= 5156 0
+ 71 20
+ 256 137
+ 5159 101
= 5160 0
+ 70 20
+ 69 5162
+ 137 101
+ 256 5164
= 5165 257
* 101 9
= 0 5167
mulS 20 0
law 5169
refl 5112
law 5171
subst 5168 5112 5162 5170 5172
refl 5163
law 5174
subst 5166 5162 5112 5173 5175
+ 5159 0
+ 256 2024
= 5177 5178
+ 2621 0
+ 323 11
= 5180 5181
all 5182
spec 26 69 453
spec 5183 70 5184
spec 5179 20 5185
subst 5161 5163 5113 5176 5186
= 5156 2270
refl 5154
law 5189
subst 5188 68 71 453 5190
subst 5157 5158 5113 5187 5191
mulS 20 11
law 5193
subst 5153 5154 5113 5192 5194
= 5148 354
addS 8 0
law 5197
refl 5111
law 5199
subst 5196 4249 12 5198 5200
subst 5149 5150 5113 5195 5201
intro 5202
gen 5203
mp 5116 5147 5204
gen 5205
gen 5206
mp 75 5110 5207
intro 5208
* 8 173
* 173 8
= 5210 5211
imp 65 5212
all 5213
* 0 1
= 5215 51
ind 65
= 3552 0
= 0 521
refl 51
law 5220
subst 5219 51 1 1210 5221
mul0 0
law 5223
subst 5218 1 51 5222 5224
mp 5216 5217 5225
* 20 9
= 5227 0
+ 59 8
+ 69 20
= 5230 0
+ 64 8
* 9 20
= 0 5233
spec 62 0 453
spec 61 8 5235
refl 5211
law 5237
subst 5234 5211 5232 5236 5238
= 5230 45
refl 5229
law 5241
subst 5240 59 64 453 5242
subst 5231 5232 5211 5239 5243
mulS 8 0
law 5245
subst 5228 5229 5211 5244 5246
intro 5247
gen 5248
mp 5214 5226 5249
gen 5250
mp 67 5209 5251
intro 5252
* 9 173
+ 5210 173
= 5254 5255
imp 61 5256
all 5257
+ 5215 1
= 3779 5259
ind 61
= 3783 0
+ 3552 1
= 0 5263
add0 5215
law 5265
refl 5259
law 5267
subst 5264 5259 5215 5266 5268
= 0 3552
refl 5215
law 5271
subst 5270 5215 1 5224 5272
subst 1760 5215 5259 5269 5273
subst 5262 1 5259 5274 3787
mp 5260 5261 5275
* 148 9
= 5277 0
+ 2924 148
= 5279 0
+ 60 9
+ 69 8
+ 5282 148
= 5283 0
+ 60 8
s 5285
+ 5282 20
s 5287
= 5288 0
+ 5229 0
s 5290
+ 5230 8
s 5292
= 5293 0
+ 5229 173
+ 5230 9
= 5296 4251
= 0 5227
refl 5210
law 5299
subst 5298 5210 5229 5246 5300
refl 5295
law 5302
subst 5297 5229 5210 5301 5303
= 0 5296
addS 5229 0
law 5306
subst 5305 5295 5291 5307 5303
subst 5294 5295 5255 5304 5308
= 5288 173
+ 5282 0
+ 231 8
= 5311 5312
+ 2549 0
+ 257 8
= 5314 5315
all 5316
spec 32 59 453
spec 5317 0 5318
spec 5313 8 5319
refl 5286
law 5321
subst 5310 5285 5290 5320 5322
subst 5289 5291 5255 5309 5323
addS 60 8
law 5325
subst 5284 5286 5255 5324 5326
= 5279 4255
subst 5328 58 60 453 3918
subst 5280 5281 5255 5327 5329
mulS 9 0
law 5331
subst 5278 3916 5255 5330 5332
intro 5333
gen 5334
mp 5258 5276 5335
gen 5336
mp 63 5253 5337
intro 5338
* 54 173
= 5340 173
imp 56 5341
all 5342
* 54 1
= 5344 1
ind 56
mul0 54
law 5347
mp 5345 5346 5348
* 54 9
= 5350 0
+ 55 54
+ 512 54
= 5353 0
+ 55 1
s 5355
+ 512 1
s 5357
= 5358 0
s 55
s 512
= 5361 173
refl 5360
law 5363
subst 5362 55 0 453 5364
= 5358 173
add0 55
law 5367
refl 5356
law 5369
subst 5366 5355 55 5368 5370
subst 5359 5360 173 5365 5371
addS 55 1
law 5373
subst 5354 5356 173 5372 5374
mulS 54 0
law 5376
subst 5351 5352 173 5375 5377
intro 5378
gen 5379
mp 5343 5349 5380
mp 57 5339 5381
intro 5382
* 1 173
= 5384 1
imp 52 5385
all 5386
* 1 1
= 5388 1
ind 52
mul0 1
law 5391
mp 5389 5390 5392
* 1 9
= 5394 0
+ 521 1
= 5396 0
add0 51
law 5398
subst 5397 51 1 453 5399
mulS 1 0
law 5401
subst 5395 755 1 5400 5402
intro 5403
gen 5404
mp 5387 5393 5405
mp 53 5383 5406
intro 5407
= 102 28
= 101 20
imp 5409 5410
= 117 11
imp 5412 1768
all 5413
spec 43 20 453
spec 5414 8 5415
spec 5411 0 5416
= 124 0
= 4355 0
spec 17 8 2242
subst 5419 16 11 5420 453
subst 5418 45 11 5421 4398
mp 39 5417 5422
intro 5423
gen 5424
gen 5425
gen 5426
mp 50 5408 5427
intro 5428
+ 20 173
= 5430 4249
imp 5431 40
imp 41 5432
all 5433
= 451 2
imp 5435 93
ind 41
subst 1723 2 0 1226 453
subst 340 451 0 5438 4270
intro 5439
mp 5436 5437 5440
= 4350 12
inj 28 11
law 5443
+ 101 9
= 5445 0
subst 5446 4249 12 5198 453
= 0 5445
addS 20 0
law 5449
refl 5430
law 5451
subst 5448 5430 4350 5450 5452
subst 4353 5430 12 5447 5453
mp 5442 5444 5454
mp 39 453 5455
intro 5456
intro 5457
gen 5458
mp 5434 5441 5459
gen 5460
gen 5461
mp 44 5429 5462
intro 5463
+ 101 21
= 5465 0
+ 402 8
= 5467 0
+ 2264 0
+ 2265 0
+ 20 102
= 5470 5471
spec 4846 20 4847
spec 5472 0 5473
= 5467 16
spec 4366 8 4367
refl 22
law 5477
subst 5475 21 2264 5476 5478
subst 5468 5469 34 5474 5479
= 0 5467
+ 402 0
+ 101 28
= 5482 5483
= 4978 4888
all 5485
spec 26 20 453
spec 5486 8 5487
spec 5484 0 5488
subst 5481 22 23 5489 5478
subst 5466 22 34 5480 5490
gen 5491
gen 5492
gen 5493
mp 38 5464 5494
intro 5495
+ 20 16
+ 124 20
= 0 5498
spec 5486 0 5487
spec 4845 8 5500
refl 29
law 5502
subst 5499 29 5497 5501 5503
= 5465 102
refl 23
law 5506
subst 5505 11 16 4278 5507
subst 5466 5497 29 5504 5508
subst 5468 23 29 5509 5489
gen 5510
gen 5511
gen 5512
mp 33 5496 5513
intro 5514
+ 21 173
+ 20 4249
= 5516 5517
imp 24 5518
all 5519
+ 11 1
+ 8 2
= 5521 5522
ind 24
+ 21 1
= 5525 0
= 21 28
= 0 451
refl 2
law 5529
subst 5528 2 0 1226 5530
refl 11
law 5532
subst 5527 0 2 5531 5533
add0 11
law 5535
subst 5526 11 5522 5534 5536
mp 5523 5524 5537
+ 402 9
= 5539 0
s 22
s 5467
= 5542 0
s 23
s 5465
= 5545 0
+ 20 12
+ 101 5151
= 5548 102
= 0 4263
subst 5550 4249 12 5198 4325
refl 5547
law 5552
subst 5549 12 4249 5551 5553
= 0 5548
addS 20 11
law 5556
subst 5555 5547 5544 5557 5553
subst 5546 5547 5517 5554 5558
= 5542 173
refl 5541
law 5561
subst 5560 22 23 453 5562
subst 5543 5544 5517 5559 5563
addS 21 0
law 5565
subst 5540 5541 5517 5564 5566
intro 5567
gen 5568
mp 5520 5538 5569
gen 5570
gen 5571
mp 27 5515 5572
intro 5573
+ 173 8
= 4249 5575
imp 17 5576
all 5577
= 2 5
ind 17
= 0 1276
refl 5
law 5582
subst 5581 5 0 2226 5583
subst 5048 0 5 5584 1226
mp 5579 5580 5585
= 5151 0
s 16
+ 9 20
= 0 5589
spec 14 0 453
spec 13 8 5591
refl 5575
law 5593
subst 5590 5575 5588 5592 5594
= 5151 173
refl 12
law 5597
subst 5596 11 16 453 5598
subst 5587 5588 5575 5595 5599
subst 4264 12 5575 5600 5198
intro 5601
gen 5602
mp 5578 5586 5603
gen 5604
mp 19 5574 5605
intro 5606
+ 9 173
s 4249
= 5608 5609
imp 13 5610
all 5611
+ 173 1
= 5613 2247
ind 13
+ 9 1
= 5616 0
subst 4203 0 2 5531 4225
add0 173
law 5619
subst 5617 173 2247 5618 5620
mp 5614 5615 5621
+ 148 9
= 5623 0
s 10
s 4265
= 5626 0
s 12
s 5151
= 5629 173
refl 5628
law 5631
subst 5630 12 4249 5551 5632
= 5626 173
refl 5625
law 5635
subst 5634 10 12 453 5636
subst 5627 5628 5609 5633 5637
addS 9 0
law 5639
subst 5624 5625 5609 5638 5640
intro 5641
gen 5642
mp 5612 5622 5643
gen 5644
mp 15 5607 5645
intro 5646
+ 1 173
= 5648 173
imp 6 5649
all 5650
ind 6
mp 753 5652 1176
+ 1 9
= 5654 0
s 5
s 1276
= 5657 173
refl 5656
law 5659
subst 5658 5 0 453 5660
addS 1 0
law 5662
subst 5655 5656 173 5661 5663
intro 5664
gen 5665
mp 5651 5653 5666
mp 7 5647 5667
intro 5668
gen 1226
mp 4 5669 5670"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) * n4) + n3) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False) → ((n2 = n3) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n0 + (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ 0)) * n4) + n3) = 0))))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)) → ((n2 = n3) → False))))))))) :=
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
