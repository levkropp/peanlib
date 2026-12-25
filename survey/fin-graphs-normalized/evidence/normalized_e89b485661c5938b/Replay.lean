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
= 1 3
imp 8 9
+ 3 1
= 11 0
imp 12 5
all 13
imp 14 5
v n1
= 1 16
imp 15 17
imp 18 5
imp 10 19
imp 20 5
imp 21 18
all 22
all 23
all 24"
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
= 0 20
imp 101 224
= 28 96
imp 226 83
all 227
imp 228 83
= 0 8
imp 229 230
hyp
intro 232
s 96
+ 234 0
= 235 20
imp 236 83
all 237
imp 238 83
imp 239 83
s 111
+ 241 0
= 242 8
imp 243 83
all 244
imp 245 83
imp 246 83
= 11 111
imp 248 83
all 249
imp 250 83
imp 247 251
spec 180 20 232
spec 252 8 253
s 184
+ 255 0
= 256 184
imp 257 83
all 258
imp 259 83
spec 143 21 232
+ 20 234
+ 262 0
= 263 184
imp 264 83
all 265
imp 266 83
= 256 262
imp 268 83
all 269
imp 270 83
s 206
+ 272 0
+ 96 241
= 273 274
imp 275 83
all 276
imp 277 83
+ 274 0
= 279 8
imp 280 83
all 281
imp 282 83
= 273 8
imp 284 83
all 285
imp 286 83
imp 283 287
imp 278 288
+ 203 111
s 290
+ 291 0
= 292 20
imp 293 83
all 294
imp 295 83
= 292 8
imp 297 83
all 298
imp 299 83
imp 92 300
imp 296 301
all 302
+ 8 130
s 21
spec 109 305 232
spec 303 304 306
spec 289 21 307
+ 305 1
= 309 304
spec 269 1 232
+ 255 1
= 312 0
* 54 8
* 54 20
+ 315 54
+ 314 316
+ 51 317
= 0 262
= 262 0
+ 195 1
+ 314 321
+ 51 322
* 1 8
+ 324 316
+ 51 325
+ 323 326
+ 322 325
= 328 317
+ 1 1
= 330 1
* 1 96
+ 332 1
+ 315 333
* 54 96
+ 335 54
+ 195 336
+ 334 337
+ 315 336
= 338 339
+ 51 334
+ 51 337
+ 341 342
+ 51 339
= 343 344
imp 340 345
imp 331 346
* 1 111
+ 348 1
+ 335 349
* 54 111
+ 351 54
+ 332 352
+ 350 353
= 354 8
+ 51 350
+ 51 353
+ 356 357
+ 51 8
= 358 359
imp 355 360
imp 331 361
all 362
= 330 20
* 1 203
+ 365 1
+ 351 366
* 54 203
+ 368 54
+ 348 369
+ 367 370
= 371 8
+ 51 367
+ 51 370
+ 373 374
= 375 213
imp 372 376
imp 364 377
all 378
all 379
* 1 202
+ 381 1
+ 368 382
+ 383 96
= 384 8
+ 51 383
+ 51 96
+ 386 387
= 388 213
imp 385 389
imp 364 390
all 391
all 392
all 393
+ 51 111
+ 395 387
= 396 213
imp 207 397
imp 364 398
all 399
all 400
all 401
all 402
+ 1 203
= 404 20
+ 395 211
= 406 213
imp 207 407
imp 405 408
all 409
all 410
all 411
all 412
all 413
spec 222 1 232
spec 414 1 415
spec 403 322 416
spec 394 325 417
spec 380 1 418
spec 363 317 419
spec 347 0 420
spec 3 1 232
mp 331 421 422
+ 321 316
= 424 316
+ 54 1
= 426 54
+ 333 336
= 428 336
+ 55 333
+ 51 336
+ 430 431
+ 55 336
= 432 433
imp 429 434
imp 427 435
+ 349 352
= 437 8
+ 55 349
+ 51 352
+ 439 440
+ 55 8
= 441 442
imp 438 443
imp 427 444
all 445
= 426 20
+ 366 369
= 448 8
+ 55 366
+ 51 369
+ 450 451
= 452 213
imp 449 453
imp 447 454
all 455
all 456
+ 382 96
= 458 8
+ 55 382
+ 460 387
= 461 213
imp 459 462
imp 447 463
all 464
all 465
all 466
+ 55 111
+ 468 387
= 469 213
imp 207 470
imp 447 471
all 472
all 473
all 474
all 475
+ 54 203
= 477 20
+ 468 211
= 479 213
imp 207 480
imp 478 481
all 482
all 483
all 484
all 485
all 486
spec 222 54 232
spec 487 1 488
spec 476 321 489
spec 467 316 490
spec 457 54 491
spec 446 316 492
spec 436 8 493
spec 3 54 232
mp 427 494 495
+ 1 54
= 497 54
+ 51 1
+ 55 54
+ 499 500
= 501 500
imp 498 502
imp 498 503
= 497 8
= 501 442
imp 505 506
imp 498 507
all 508
= 497 20
= 501 213
imp 505 511
imp 510 512
all 513
all 514
+ 1 96
= 516 8
+ 55 96
+ 499 518
= 519 213
imp 517 520
imp 510 521
all 522
all 523
all 524
+ 395 518
= 526 213
imp 207 527
imp 510 528
all 529
all 530
all 531
all 532
spec 414 54 415
spec 533 1 534
spec 525 54 535
spec 515 54 536
spec 509 54 537
spec 504 20 538
spec 6 54 232
mp 498 539 540
mp 498 541 540
mp 425 496 542
mp 329 423 543
= 130 326
= 8 323
+ 324 334
= 20 547
= 234 0
+ 547 0
= 262 550
imp 549 551
imp 548 552
= 241 0
= 274 11
imp 554 555
imp 182 556
all 557
= 111 8
= 117 11
imp 183 560
imp 559 561
all 562
all 563
spec 190 8 232
spec 564 130 565
spec 558 323 566
spec 553 326 567
= 0 547
= 547 0
+ 1 8
spec 6 8 232
+ 1 322
+ 1 334
= 574 5
= 334 0
+ 8 1
add0 8
law 578
+ 8 321
+ 20 333
= 581 28
= 333 0
add0 1
law 584
= 333 2
spec 52 20 232
refl 321
law 588
subst 586 195 1 587 589
subst 583 330 1 585 590
refl 580
law 592
subst 582 321 1 591 593
+ 0 333
= 334 595
spec 56 8 232
refl 322
law 598
subst 596 314 8 597 599
subst 576 580 577 594 600
subst 576 577 8 579 601
refl 573
law 603
subst 575 322 8 602 604
+ 0 334
= 547 606
spec 52 0 232
refl 323
law 609
subst 607 51 1 608 610
subst 570 573 571 605 611
subst 570 571 8 572 612
subst 569 323 8 613 610
mp 546 568 614
+ 54 20
+ 54 96
= 617 0
+ 195 54
+ 324 619
+ 51 620
+ 315 1
+ 324 622
+ 51 623
+ 621 624
+ 620 623
= 626 325
+ 332 54
+ 195 628
+ 335 1
+ 195 630
+ 629 631
= 632 337
+ 51 629
+ 51 631
+ 634 635
= 636 342
imp 633 637
imp 331 638
+ 348 54
+ 332 640
+ 351 1
+ 332 642
+ 641 643
= 644 8
+ 51 641
+ 51 643
+ 646 647
= 648 359
imp 645 649
imp 331 650
all 651
+ 365 54
+ 348 653
+ 368 1
+ 348 655
+ 654 656
= 657 8
+ 51 654
+ 51 656
+ 659 660
= 661 213
imp 658 662
imp 364 663
all 664
all 665
+ 381 54
+ 365 667
+ 668 96
= 669 8
+ 51 668
+ 671 387
= 672 213
imp 670 673
imp 364 674
all 675
all 676
all 677
spec 403 620 416
spec 678 623 679
spec 666 1 680
spec 652 325 681
spec 639 0 682
mp 331 683 422
+ 619 622
= 685 316
+ 628 630
= 687 336
+ 51 628
+ 51 630
+ 689 690
= 691 431
imp 688 692
imp 331 693
+ 640 642
= 695 8
+ 51 640
+ 51 642
+ 697 698
= 699 359
imp 696 700
imp 331 701
all 702
+ 653 655
= 704 8
+ 51 653
+ 51 655
+ 706 707
= 708 213
imp 705 709
imp 364 710
all 711
all 712
+ 667 96
= 714 8
+ 51 667
+ 716 387
= 717 213
imp 715 718
imp 364 719
all 720
all 721
all 722
spec 403 619 416
spec 723 622 724
spec 713 1 725
spec 703 316 726
spec 694 8 727
mp 331 728 422
+ 51 54
+ 55 1
+ 730 731
= 732 500
imp 427 733
imp 498 734
= 426 8
= 732 442
imp 736 737
imp 498 738
all 739
= 732 213
imp 736 741
imp 510 742
all 743
all 744
= 617 8
+ 730 518
= 747 213
imp 746 748
imp 510 749
all 750
all 751
all 752
spec 533 54 534
spec 753 1 754
spec 745 54 755
spec 740 54 756
spec 735 20 757
mp 498 758 540
mp 427 759 495
mp 686 729 760
mp 627 684 761
= 20 624
= 54 621
+ 324 629
= 54 765
= 96 0
+ 765 0
= 617 768
imp 767 769
imp 766 770
= 54 8
= 111 0
+ 54 111
= 774 11
imp 773 775
imp 772 776
all 777
= 616 11
imp 183 779
imp 772 780
all 781
all 782
spec 190 54 232
spec 783 20 784
spec 778 621 785
spec 771 624 786
= 54 620
= 54 0
+ 324 0
= 54 790
imp 789 791
spec 200 0 232
spec 199 54 793
spec 792 620 794
= 54 619
= 54 196
imp 789 797
+ 332 0
= 8 799
imp 88 800
all 801
spec 200 8 232
spec 802 54 803
spec 798 619 804
= 54 54
= 54 799
imp 789 807
+ 348 0
= 8 809
imp 88 810
all 811
spec 200 20 232
spec 812 54 813
spec 808 54 814
refl 54
law 816
mp 806 815 817
mp 796 805 818
mp 788 795 819
mp 764 787 820
+ 324 631
= 0 822
= 822 0
+ 1 20
spec 6 20 232
+ 1 623
+ 1 631
= 828 5
= 631 0
+ 1 622
+ 1 630
= 832 5
= 630 0
+ 20 1
add0 20
law 836
= 630 2
spec 56 20 232
refl 622
law 840
subst 838 315 20 839 841
subst 834 835 20 837 842
refl 831
law 844
subst 833 622 20 843 845
+ 0 630
= 631 847
spec 52 8 232
refl 623
law 850
subst 848 324 1 849 851
subst 830 831 825 846 852
subst 830 825 20 826 853
refl 827
law 855
subst 829 623 20 854 856
+ 0 631
= 822 858
refl 624
law 860
subst 859 51 1 608 861
subst 824 827 825 857 862
subst 824 825 20 826 863
subst 823 624 20 864 861
mp 763 821 865
subst 618 625 326 762 866
spec 193 20 232
subst 549 616 326 867 868
mp 545 615 869
subst 320 327 318 544 870
refl 304
law 872
subst 319 304 318 871 873
+ 324 321
+ 51 875
+ 318 876
+ 317 875
= 878 317
+ 195 333
+ 339 880
= 881 339
+ 51 880
+ 344 883
= 884 344
imp 882 885
imp 331 886
+ 335 352
+ 332 349
+ 888 889
= 890 8
+ 51 888
+ 51 889
+ 892 893
= 894 359
imp 891 895
imp 331 896
all 897
+ 351 369
+ 348 366
+ 899 900
= 901 8
+ 51 899
+ 51 900
+ 903 904
= 905 213
imp 902 906
imp 364 907
all 908
all 909
* 54 202
+ 911 54
+ 368 912
+ 913 96
= 914 8
+ 51 913
+ 916 387
= 917 213
imp 915 918
imp 364 919
all 920
all 921
all 922
spec 403 317 416
spec 923 875 924
spec 910 1 925
spec 898 317 926
spec 887 0 927
mp 331 928 422
+ 316 321
= 930 316
+ 336 333
= 932 336
+ 51 333
+ 433 934
= 935 433
imp 933 936
imp 427 937
+ 352 349
= 939 8
+ 55 352
+ 51 349
+ 941 942
= 943 442
imp 940 944
imp 427 945
all 946
+ 369 366
= 948 8
+ 55 369
+ 51 366
+ 950 951
= 952 213
imp 949 953
imp 447 954
all 955
all 956
+ 912 96
= 958 8
+ 55 912
+ 960 387
= 961 213
imp 959 962
imp 447 963
all 964
all 965
all 966
spec 476 316 489
spec 967 321 968
spec 957 54 969
spec 947 316 970
spec 938 8 971
mp 427 972 495
+ 500 499
= 974 500
imp 427 975
imp 427 976
= 974 442
imp 736 978
imp 427 979
all 980
= 974 213
imp 736 982
imp 447 983
all 984
all 985
+ 500 387
= 987 213
imp 746 988
imp 447 989
all 990
all 991
all 992
spec 476 54 489
spec 993 1 994
spec 986 54 995
spec 981 54 996
spec 977 20 997
mp 427 998 495
mp 427 999 495
mp 931 973 1000
mp 879 929 1001
= 1 876
= 305 318
+ 324 339
= 255 1005
= 1 0
+ 1005 0
= 312 1008
imp 1007 1009
imp 1006 1010
= 272 8
+ 272 1
= 1013 11
imp 1007 1014
imp 1012 1015
all 1016
= 291 8
+ 291 20
= 1019 11
imp 183 1020
imp 1018 1021
all 1022
all 1023
spec 190 305 232
spec 1024 1 1025
spec 1017 318 1026
spec 1011 876 1027
= 255 0
+ 54 21
+ 54 184
= 1031 0
+ 314 622
+ 51 1033
+ 621 1034
+ 620 1033
= 1036 317
+ 315 630
+ 629 1038
= 1039 339
+ 51 1038
+ 634 1041
= 1042 344
imp 1040 1043
imp 331 1044
+ 335 642
+ 641 1046
= 1047 8
+ 51 1046
+ 646 1049
= 1050 359
imp 1048 1051
imp 331 1052
all 1053
+ 351 655
+ 654 1055
= 1056 8
+ 51 1055
+ 659 1058
= 1059 213
imp 1057 1060
imp 364 1061
all 1062
all 1063
spec 678 1033 679
spec 1064 1 1065
spec 1054 317 1066
spec 1045 0 1067
mp 331 1068 422
+ 55 630
+ 689 1070
= 1071 433
imp 688 1072
imp 498 1073
+ 55 642
+ 697 1075
= 1076 442
imp 696 1077
imp 498 1078
all 1079
+ 55 655
+ 706 1081
= 1082 213
imp 705 1083
imp 510 1084
all 1085
all 1086
+ 716 518
= 1088 213
imp 715 1089
imp 510 1090
all 1091
all 1092
all 1093
spec 533 619 534
spec 1094 622 1095
spec 1087 54 1096
spec 1080 316 1097
spec 1074 8 1098
mp 498 1099 540
mp 686 1100 760
mp 1037 1069 1101
= 21 1034
= 184 0
= 1031 768
imp 1104 1105
imp 766 1106
= 206 0
+ 54 206
= 1109 11
imp 1108 1110
imp 772 1111
all 1112
spec 783 21 784
spec 1113 621 1114
spec 1107 1034 1115
mp 764 1116 820
+ 624 323
+ 623 322
= 1119 1033
+ 631 334
= 1121 1038
+ 635 341
= 1123 1041
imp 1122 1124
imp 331 1125
+ 643 350
= 1127 8
+ 647 356
= 1129 359
imp 1128 1130
imp 331 1131
all 1132
+ 656 367
= 1134 8
+ 660 373
= 1136 213
imp 1135 1137
imp 364 1138
all 1139
all 1140
+ 911 1
+ 365 1142
+ 1143 96
= 1144 8
+ 51 1143
+ 1146 387
= 1147 213
imp 1145 1148
imp 364 1149
all 1150
all 1151
all 1152
spec 403 623 416
spec 1153 322 1154
spec 1141 1 1155
spec 1133 1033 1156
spec 1126 0 1157
mp 331 1158 422
+ 622 321
= 1160 622
+ 630 333
= 1162 630
+ 690 430
= 1164 1070
imp 1163 1165
imp 498 1166
+ 642 349
= 1168 8
+ 698 439
= 1170 442
imp 1169 1171
imp 498 1172
all 1173
+ 655 366
= 1175 8
+ 707 450
= 1177 213
imp 1176 1178
imp 510 1179
all 1180
all 1181
+ 1142 96
= 1183 8
+ 51 1142
+ 1185 518
= 1186 213
imp 1184 1187
imp 510 1188
all 1189
all 1190
all 1191
spec 533 622 534
spec 1192 321 1193
spec 1182 54 1194
spec 1174 622 1195
spec 1167 8 1196
mp 498 1197 540
+ 731 499
= 1199 731
imp 331 1200
imp 427 1201
= 330 8
= 1199 442
imp 1203 1204
imp 427 1205
all 1206
= 1199 213
imp 1203 1208
imp 447 1209
all 1210
all 1211
+ 731 387
= 1213 213
imp 517 1214
imp 447 1215
all 1216
all 1217
all 1218
spec 476 1 489
spec 1219 1 1220
spec 1212 54 1221
spec 1207 1 1222
spec 1202 20 1223
mp 427 1224 495
mp 331 1225 422
mp 1161 1198 1226
mp 1120 1159 1227
= 96 822
+ 822 0
= 184 1230
imp 183 1231
imp 1229 1232
= 206 11
imp 767 1234
imp 559 1235
all 1236
= 203 8
+ 203 20
= 1239 11
imp 183 1240
imp 1238 1241
all 1242
all 1243
spec 190 20 232
spec 1244 8 1245
spec 1237 624 1246
spec 1233 323 1247
mp 763 1248 865
mp 546 1249 614
subst 1104 1118 1034 1228 1250
mp 1103 1117 1251
subst 1032 1035 318 1102 1252
spec 193 21 232
subst 1029 1030 318 1253 1254
mp 1004 1028 1255
= 1 875
= 1 790
imp 1007 1258
spec 199 1 793
spec 1259 875 1260
= 1 321
= 1 196
imp 1007 1263
spec 802 1 803
spec 1264 321 1265
= 1 1
= 1 799
imp 1007 1268
spec 812 1 813
spec 1269 1 1270
refl 1
law 1272
mp 1267 1271 1273
mp 1262 1266 1274
mp 1257 1261 1275
mp 1003 1256 1276
subst 313 877 318 1002 1277
subst 313 318 304 874 1278
mp 310 311 1279
intro 1280
mp 271 308 1281
= 97 111
imp 1283 83
all 1284
imp 1285 83
+ 111 8
= 279 1287
imp 1288 83
all 1289
imp 1290 83
imp 246 1291
imp 1286 1292
= 112 203
imp 1294 83
all 1295
imp 1296 83
+ 203 8
= 118 1298
imp 1299 83
all 1300
imp 1301 83
imp 92 1302
imp 1297 1303
all 1304
+ 203 0
= 1306 96
imp 1307 83
all 1308
imp 1309 83
+ 1239 0
= 1311 119
imp 1312 83
all 1313
imp 1314 83
imp 92 1315
imp 1310 1316
all 1317
all 1318
spec 128 8 232
spec 1319 20 1320
spec 1305 130 1321
spec 1293 8 1322
mp 229 1323 232
mp 239 1324 232
mp 267 1282 1325
mp 260 261 1326
intro 1327
mp 240 254 1328
mp 229 232 1329
mp 230 233 1330
intro 1331
imp 231 83
imp 225 1333
mp 231 232 232
intro 1335
intro 1336
mp 1334 232 1337
intro 1338
dne 1339
mp 231 1332 1340
intro 1341
mp 225 232 232
intro 1343
intro 1344
mp 1334 232 1345
intro 1346
dne 1347
mp 225 1342 1348
intro 1349
intro 1350
gen 1351
gen 1352
gen 1353
intro 1354
v n7
* 1356 8
+ 1357 203
* 202 8
+ 1359 111
+ 1358 1360
= 1361 0
* 204 0
+ 1363 206
+ 1356 202
* 1365 8
+ 1366 290
= 1367 0
+ 70 206
* 96 8
+ 1370 290
+ 1370 0
= 1371 1372
refl 1369
law 1374
subst 1373 206 8 232 1375
+ 64 290
= 1367 1377
refl 1364
law 1379
subst 1378 204 20 232 1380
subst 1368 1369 213 1376 1381
* 0 203
* 0 202
+ 96 111
+ 1384 1385
+ 1383 1386
= 0 1367
+ 1383 1384
+ 1389 1385
* 8 202
* 8 1356
+ 1391 1392
+ 1393 0
+ 1392 0
+ 1391 1395
= 1394 1396
* 20 1356
+ 1398 8
+ 1399 0
+ 1398 11
= 1400 1401
all 1402
spec 26 1383 232
spec 1403 1384 1404
spec 1397 1385 1405
+ 1389 206
+ 1393 290
= 1408 1394
+ 0 203
= 1306 1410
spec 18 111 232
spec 1411 96 1412
refl 1407
law 1414
subst 1409 206 1385 1413 1415
+ 0 290
= 1367 1417
= 1366 0
+ 203 202
* 1420 0
+ 202 1356
* 1422 8
= 1423 0
+ 210 208
+ 1359 1357
= 1426 0
+ 1383 208
+ 1391 1357
+ 1391 0
= 1429 1430
* 1356 0
* 0 1356
= 1432 1433
spec 66 202 232
spec 1434 0 1435
refl 1428
law 1437
subst 1431 208 1384 1436 1438
+ 0 1357
= 1426 1440
= 208 1384
spec 66 203 232
spec 1442 0 1443
refl 1425
law 1445
subst 1441 210 1383 1444 1446
subst 1427 1428 1389 1439 1447
* 1422 0
+ 208 1432
= 1449 1450
+ 1356 8
* 1452 0
+ 1432 59
= 1453 1454
all 1455
spec 80 203 232
spec 1456 202 1457
spec 1451 0 1458
subst 1424 1425 1389 1448 1459
= 1366 64
+ 1356 0
+ 0 1356
= 1462 1463
spec 18 202 232
spec 1464 203 1465
refl 1363
law 1467
subst 1461 204 1420 1466 1468
subst 1419 1421 1389 1460 1469
subst 1418 1363 1389 1470 1380
subst 1368 1407 1390 1416 1471
subst 1368 1390 1387 1406 1472
subst 1388 1364 1387 1473 1380
+ 1384 111
+ 1383 96
+ 1475 1476
+ 1392 203
+ 1391 111
+ 1478 1479
= 1480 0
+ 1383 1385
+ 1384 1482
+ 1392 1430
= 1484 1396
v n8
* 20 1486
+ 1487 11
+ 1487 0
+ 8 1489
= 1488 1490
all 1491
spec 37 1384 232
spec 1492 1383 1493
spec 1485 1385 1494
+ 111 1476
+ 1384 1496
+ 203 1479
+ 1392 1498
= 1499 1395
= 1498 0
+ 1383 206
+ 1391 290
= 1503 1430
refl 1502
law 1505
subst 1504 206 1385 1413 1506
+ 203 1430
+ 1391 1306
= 1508 1509
+ 202 11
+ 202 0
+ 8 1512
= 1511 1513
all 1514
spec 37 111 232
spec 1515 1383 1516
spec 1510 96 1517
subst 1501 1502 1482 1507 1518
refl 1497
law 1520
subst 1500 1496 1482 1519 1521
+ 1478 0
+ 1392 1306
= 1523 1524
+ 1487 8
+ 1526 0
= 1527 1488
all 1528
spec 26 1384 232
spec 1529 111 1530
spec 1525 1476 1531
subst 1481 1497 1483 1522 1532
subst 1481 1483 1387 1495 1533
+ 1475 211
+ 1478 1360
= 1536 1523
+ 0 111
= 1360 1538
refl 211
law 1540
subst 1539 210 1383 1444 1541
refl 1535
law 1543
subst 1537 211 1476 1542 1544
+ 0 1360
= 1361 1546
= 1358 1410
refl 209
law 1549
subst 1548 208 1384 1436 1550
refl 212
law 1552
subst 1547 209 1475 1551 1553
subst 1362 1535 1477 1545 1554
subst 1362 1477 1387 1534 1555
subst 1362 1387 1364 1474 1556
subst 1362 1364 213 1382 1557
intro 1558
intro 1559
gen 1560
gen 1561
gen 1562
gen 1563
gen 1564
gen 1565
gen 1566
mp 223 1355 1567
intro 1568
+ 332 8
= 0 1570
= 1570 0
spec 6 0 232
= 1570 16
refl 196
law 1575
subst 1574 195 1 587 1576
subst 1572 5 0 1573 1577
subst 1571 196 0 1578 1576
subst 183 0 196 1579 232
intro 1580
gen 1581
gen 1582
gen 1583
mp 201 1569 1584
intro 1585
= 9 0
+ 0 54
spec 18 0 232
spec 17 54 1589
+ 8 54
= 0 1591
= 1591 0
s 2
s 577
= 1595 147
add0 0
law 1597
refl 1594
law 1599
subst 1596 2 0 1598 1600
addS 0 1
law 1602
subst 1593 1594 147 1601 1603
refl 1588
law 1605
subst 1592 1588 147 1604 1606
subst 1587 1588 192 1590 1607
gen 1608
mp 194 1586 1609
intro 1610
+ 8 20
+ 20 96
= 1613 28
refl 1612
law 1615
subst 1614 20 0 232 1616
+ 0 96
= 206 1618
refl 184
law 1620
subst 1619 96 8 232 1621
subst 1108 1612 11 1617 1622
intro 1623
intro 1624
gen 1625
gen 1626
gen 1627
gen 1628
mp 191 1611 1629
intro 1630
imp 158 83
spec 176 0 232
spec 175 8 1633
mp 1632 1634 232
mp 166 232 1635
intro 1636
dne 1637
intro 1638
gen 1639
gen 1640
mp 181 1631 1641
intro 1642
imp 230 83
spec 169 0 232
spec 168 8 1645
imp 105 83
= 11 96
imp 1648 83
all 1649
imp 1650 83
imp 1647 1651
spec 160 8 232
spec 1652 0 1653
mp 154 1654 232
mp 158 1646 1655
imp 183 105
spec 94 8 232
spec 1657 0 1658
refl 0
law 1660
subst 230 0 8 232 1661
mp 88 1659 1662
mp 92 232 1663
intro 1664
mp 1644 1656 1665
intro 1666
gen 1667
gen 1668
mp 177 1643 1669
intro 1670
spec 152 0 232
mp 146 1672 232
= 242 96
imp 1674 83
all 1675
imp 1676 83
spec 1675 0 232
+ 241 8
= 1679 0
= 0 96
= 0 117
refl 119
law 1683
subst 1682 119 20 232 1684
refl 20
law 1686
subst 1681 20 119 1685 1687
= 1679 112
refl 8
law 1690
subst 224 8 147 232 1691
+ 54 1618
+ 96 147
+ 111 9
= 0 1695
= 1695 0
+ 96 192
+ 54 8
+ 111 1699
= 1700 0
+ 54 97
+ 54 1287
= 1703 192
= 112 1538
spec 18 96 232
spec 1705 0 1706
refl 1702
law 1708
subst 1704 97 1618 1707 1709
+ 111 192
+ 54 112
= 1711 1712
+ 203 11
+ 8 1306
= 1714 1715
all 1716
spec 37 96 232
spec 1717 54 1718
spec 1713 0 1719
subst 1701 1702 1693 1710 1720
= 1695 112
refl 1694
law 1723
subst 1722 147 192 1608 1724
subst 1697 1698 1693 1721 1725
subst 1696 1694 1693 1726 1724
+ 617 0
+ 774 8
= 1729 0
+ 774 0
= 1731 1712
+ 1699 0
+ 54 11
= 1733 1734
all 1735
spec 26 54 232
spec 1736 96 1737
spec 1732 0 1738
subst 1730 1702 1693 1710 1739
= 1679 16
+ 96 54
spec 1705 54 1706
+ 111 54
= 0 1744
= 1744 0
+ 96 1
s 1747
+ 111 1
s 1749
= 1750 147
add0 96
law 1752
refl 1748
law 1754
subst 1751 1747 96 1753 1755
addS 96 1
law 1757
subst 1746 1748 234 1756 1758
refl 1742
law 1760
subst 1745 1742 234 1759 1761
subst 554 1742 617 1743 1762
refl 235
law 1764
subst 1741 234 617 1763 1765
subst 1680 1728 1693 1740 1766
subst 1680 1693 1694 1727 1767
subst 1689 147 8 1692 1768
subst 1680 119 20 1688 1769
mp 236 1678 1770
intro 1771
mp 1677 232 1772
intro 1773
gen 1774
mp 150 1673 1775
intro 1776
dne 1777
mp 239 232 1778
intro 1779
= 96 97
subst 230 0 1 232 1661
= 0 1747
refl 835
law 1784
subst 1783 835 20 837 1785
subst 1781 1 0 1782 1786
subst 767 28 8 232 1787
mp 40 232 1788
intro 1789
dne 1790
mp 239 232 1791
intro 1792
mp 146 1780 1793
intro 1794
dne 1795
mp 239 232 1796
intro 1797
gen 1798
mp 91 232 1799
intro 1800
dne 1801
intro 1802
intro 1803
gen 1804
gen 1805
mp 170 1671 1806
intro 1807
= 11 130
imp 1809 83
all 1810
imp 1811 83
imp 178 1812
all 1813
imp 160 1814
all 1815
imp 86 83
= 11 1
imp 1818 83
all 1819
imp 1820 83
imp 1817 1821
all 1822
ind 160
spec 86 0 232
mp 86 232 1825
intro 1826
dne 1827
intro 1828
gen 1829
mp 1823 1824 1830
= 28 234
imp 1832 83
all 1833
imp 1834 83
= 11 241
imp 1836 83
all 1837
imp 1838 83
spec 137 0 232
spec 136 20 1840
= 112 8
imp 1842 83
all 1843
imp 1844 83
imp 1845 83
imp 1846 251
spec 1847 0 232
= 242 9
imp 1849 83
all 1850
imp 1851 83
imp 1845 1852
spec 137 20 232
spec 1853 0 1854
mp 105 1855 232
subst 246 147 8 1692 1856
mp 239 232 1857
intro 1858
mp 1647 1848 1859
mp 1651 1841 1860
subst 1839 147 8 1692 1861
mp 1835 232 1862
intro 1863
gen 1864
mp 150 1673 1865
intro 1866
dne 1867
mp 1812 232 1868
intro 1869
= 11 234
imp 1871 83
all 1872
imp 1873 83
spec 86 9 232
subst 1874 1 0 1782 1875
mp 1812 232 1876
intro 1877
mp 146 1870 1878
intro 1879
dne 1880
intro 1881
gen 1882
intro 1883
gen 1884
mp 1816 1831 1885
mp 161 1808 1886
intro 1887
= 147 1
imp 1889 83
= 9 147
imp 1891 83
all 1892
imp 1893 83
imp 1890 1894
imp 152 1895
all 1896
imp 1267 83
= 1 147
imp 1899 83
all 1900
imp 1901 83
imp 1898 1902
ind 152
mp 1267 232 1273
intro 1905
dne 1906
intro 1907
mp 1903 1904 1908
= 147 147
spec 1892 0 232
refl 147
law 1912
mp 1910 1911 1913
intro 1914
intro 1915
intro 1916
gen 1917
mp 1897 1909 1918
mp 153 1888 1919
intro 1920
nz 0
law 1922
+ 8 147
= 1924 577
+ 0 9
= 1926 2
= 9 1
imp 1927 1928
+ 0 130
= 1930 16
= 130 8
imp 1931 1932
all 1933
spec 49 147 232
spec 1934 1 1935
spec 1929 8 1936
+ 20 9
= 1938 0
+ 130 8
= 1940 0
= 0 835
refl 577
law 1943
subst 1942 577 8 579 1944
subst 1941 8 577 1945 232
+ 54 16
= 0 1940
+ 616 8
= 1949 0
= 1030 192
= 28 45
spec 18 8 232
spec 1952 0 1953
refl 1734
law 1955
subst 1951 11 16 1954 1956
+ 616 0
+ 54 28
= 1958 1959
spec 1736 8 1737
spec 1960 0 1961
subst 1950 1734 1947 1957 1962
= 1940 16
= 130 0
spec 1952 54 1953
+ 20 54
= 0 1967
= 1967 0
s 835
= 1970 147
refl 1595
law 1972
subst 1971 577 8 579 1973
addS 8 1
law 1975
subst 1969 1595 9 1974 1976
refl 1591
law 1978
subst 1968 1591 9 1977 1979
subst 1965 1591 1699 1966 1980
refl 10
law 1982
subst 1964 9 1699 1981 1983
subst 1941 1733 1947 1963 1984
subst 1948 10 1947 1985 1983
+ 8 192
+ 20 1699
= 1988 0
+ 20 192
= 1990 1959
+ 96 11
+ 8 97
= 1992 1993
all 1994
spec 37 8 232
spec 1995 54 1996
spec 1991 0 1997
subst 1989 1734 1947 1957 1998
= 1938 28
refl 1924
law 2001
subst 2000 147 192 1608 2002
subst 1939 1987 1947 1999 2003
subst 1939 1947 10 1986 2004
subst 1939 10 577 1946 2005
mp 1925 1937 2006
mp 1889 1923 2007
mp 83 232 2008
intro 2009
gen 2010
mp 141 232 2011
intro 2012
dne 2013
intro 2014
gen 2015
mp 144 1921 2016
intro 2017
= 235 130
imp 2019 83
all 2020
imp 2021 83
spec 2020 0 232
+ 234 8
= 2024 147
= 0 119
refl 28
law 2027
subst 2026 28 8 232 2028
subst 224 8 28 2029 1691
= 2024 0
+ 54 45
s 28
s 119
= 0 2034
= 2034 0
+ 45 54
+ 8 96
+ 2038 54
= 2039 0
+ 0 616
= 1987 1734
spec 37 0 232
spec 36 54 2043
spec 2042 20 2044
+ 0 1967
+ 8 1742
= 2047 11
= 97 1618
spec 18 20 232
spec 2049 54 2050
refl 2046
law 2052
subst 2048 1967 616 2051 2053
+ 2038 0
= 2055 1993
spec 26 0 232
spec 25 20 2057
spec 2056 54 2058
subst 2040 2046 2041 2054 2059
subst 2040 2041 2032 2045 2060
s 45
= 0 2039
+ 45 1
s 2064
+ 2038 1
s 2066
= 2067 147
add0 45
law 2069
refl 2065
law 2071
subst 2068 2064 45 2070 2072
addS 45 1
law 2074
subst 2040 2065 2062 2073 2075
refl 2037
law 2077
subst 2063 2037 2062 2076 2078
= 2034 147
spec 2049 0 2050
refl 2033
law 2082
subst 2080 28 45 2081 2083
subst 2036 2062 2037 2079 2084
subst 2036 2037 2032 2061 2085
subst 2035 2033 2032 2086 2083
+ 617 8
= 2088 0
+ 54 119
= 2090 192
refl 1959
law 2092
subst 2091 28 45 2081 2093
= 1728 1702
spec 1736 20 1737
spec 2095 0 2096
subst 2089 1959 2032 2094 2097
= 2024 16
= 0 1742
= 1742 0
= 1748 147
refl 1970
law 2103
subst 2102 835 20 837 2104
addS 20 1
law 2106
subst 2101 1970 130 2105 2107
refl 1967
law 2109
subst 2100 1967 130 2108 2110
subst 549 1967 616 2051 2111
refl 131
law 2113
subst 2099 130 616 2112 2114
subst 2031 1958 2032 2098 2115
subst 2031 2032 2033 2087 2116
subst 2025 28 8 2030 2117
mp 132 2023 2118
intro 2119
mp 2022 232 2120
intro 2121
gen 2122
mp 91 232 2123
intro 2124
dne 2125
intro 2126
gen 2127
gen 2128
mp 138 2018 2129
intro 2130
+ 203 96
+ 2132 0
= 2133 117
imp 2134 83
all 2135
imp 2136 83
+ 202 111
+ 2138 0
= 2139 2132
imp 2140 83
all 2141
imp 2142 83
+ 2132 11
= 2144 117
spec 2141 11 232
+ 2138 21
= 2147 1618
= 0 203
+ 202 20
= 0 2150
refl 1298
law 2152
subst 2151 1298 111 232 2153
refl 111
law 2155
subst 2149 111 1298 2154 2156
+ 2150 0
= 2147 2158
= 0 1287
refl 97
law 2161
subst 2160 97 20 232 2162
subst 1681 20 97 2163 1687
= 2147 0
+ 96 203
+ 8 2166
+ 0 2167
+ 1298 97
+ 2150 1287
= 0 2170
= 2170 0
+ 8 203
+ 2173 1618
+ 20 202
+ 8 111
+ 2175 2176
= 2177 0
+ 0 2166
+ 8 2179
spec 1995 0 1996
spec 35 2166 2181
+ 203 1618
+ 8 2183
+ 202 2176
+ 20 2185
= 2186 28
= 2185 0
+ 0 2132
+ 8 2138
= 2190 11
+ 0 202
= 1512 2192
spec 18 203 232
spec 2193 96 2194
refl 2189
law 2196
subst 2191 2132 2166 2195 2197
+ 1356 11
+ 8 1462
= 2199 2200
all 2201
spec 37 203 232
spec 2202 0 2203
spec 1514 96 2204
subst 2188 2189 2179 2198 2205
refl 2184
law 2207
subst 2187 2183 2179 2206 2208
+ 2175 0
+ 20 1512
= 2210 2211
+ 119 0
= 2213 1992
all 2214
spec 26 8 232
spec 2215 203 2216
spec 2212 1618 2217
subst 2178 2184 2180 2209 2218
subst 2178 2180 2168 2182 2219
+ 2173 97
+ 2175 1287
= 2222 2210
refl 2221
law 2224
subst 2223 97 1618 1707 2225
+ 0 1287
= 2170 2227
spec 2193 8 2194
refl 2169
law 2230
subst 2228 1298 2173 2229 2231
subst 2172 2221 2174 2226 2232
subst 2172 2174 2168 2220 2233
subst 2171 2169 2168 2234 2231
+ 2166 16
+ 111 202
+ 2237 1612
= 2238 0
+ 0 2173
+ 96 2240
+ 8 2175
+ 111 2242
= 2243 0
+ 96 2173
+ 0 2245
+ 111 2175
+ 8 2247
= 2248 11
+ 111 28
+ 20 112
= 2250 2251
spec 1717 8 1718
spec 2252 203 2253
refl 2246
law 2255
subst 2249 2245 2167 2254 2256
+ 111 11
+ 8 112
= 2258 2259
spec 1717 0 1718
spec 2260 2173 2261
subst 2244 2246 2168 2257 2262
+ 203 16
+ 96 2264
+ 202 1612
+ 111 2266
= 2267 112
= 2266 0
+ 0 1298
+ 8 2150
= 2271 11
refl 2270
law 2273
subst 2272 1298 2173 2229 2274
spec 1514 8 2204
subst 2269 2270 2240 2275 2276
refl 2265
law 2278
subst 2268 2264 2240 2277 2279
+ 2237 0
+ 111 1512
= 2281 2282
+ 1298 0
= 2284 1714
all 2285
spec 26 96 232
spec 2286 203 2287
spec 2283 16 2288
subst 2239 2265 2241 2280 2289
subst 2239 2241 2168 2263 2290
+ 2166 11
+ 2237 21
= 2293 2281
refl 2292
law 2295
subst 2294 11 16 1954 2296
+ 0 21
= 2147 2298
refl 2144
law 2300
subst 2299 2132 2166 2195 2301
subst 2165 2292 2236 2297 2302
subst 2165 2236 2168 2291 2303
subst 2165 2168 2169 2235 2304
subst 2159 97 20 2164 2305
subst 2148 1298 111 2157 2306
mp 2145 2146 2307
intro 2308
mp 2143 232 2309
intro 2310
gen 2311
mp 100 232 2312
intro 2313
dne 2314
mp 2137 232 2315
intro 2316
gen 2317
mp 115 232 2318
intro 2319
dne 2320
intro 2321
intro 2322
gen 2323
gen 2324
gen 2325
gen 2326
mp 129 2131 2327
intro 2328
= 112 20
imp 2330 83
all 2331
imp 2332 83
= 2258 20
spec 1308 11 232
+ 203 21
= 2336 0
= 2336 16
= 0 111
= 0 1239
refl 1287
law 2341
subst 2340 1287 96 232 2342
refl 96
law 2344
subst 2339 96 1287 2343 2345
+ 0 2176
+ 1287 0
+ 1239 8
= 0 2349
= 2349 0
+ 2176 0
+ 20 203
+ 2353 8
= 2354 0
+ 8 1538
spec 35 111 2181
+ 20 1298
= 2358 28
spec 1411 0 1412
refl 2259
law 2361
subst 2359 112 1538 2360 2362
+ 2353 0
+ 20 1306
= 2364 2365
spec 2215 111 2216
spec 2366 0 2367
subst 2355 2259 2356 2363 2368
subst 2355 2356 2347 2357 2369
= 2349 16
spec 1411 8 1412
refl 2348
law 2373
subst 2371 1287 2176 2372 2374
subst 2351 2352 2347 2370 2375
subst 2350 2348 2347 2376 2374
+ 111 16
+ 203 1612
= 2379 0
+ 8 1239
= 2381 11
refl 2227
law 2383
subst 2382 1287 2176 2372 2384
spec 1515 0 1516
spec 1716 8 2386
subst 2380 2227 2347 2385 2387
= 2336 1306
refl 2258
law 2390
subst 2389 11 16 1954 2391
subst 2337 2378 2347 2388 2392
subst 2337 2347 2348 2377 2393
subst 2338 1287 96 2346 2394
subst 2337 97 20 2164 2395
mp 2334 2335 2396
intro 2397
mp 1310 232 2398
intro 2399
gen 2400
mp 100 232 2401
intro 2402
dne 2403
mp 2333 232 2404
intro 2405
gen 2406
mp 100 232 2407
intro 2408
dne 2409
intro 2410
intro 2411
gen 2412
gen 2413
gen 2414
mp 110 2329 2415
intro 2416
= 577 0
spec 90 1 232
= 835 0
subst 2420 8 0 232 579
mp 2418 2419 2421
intro 2422
intro 2423
gen 2424
gen 2425
mp 95 2417 2426
intro 2427
spec 84 0 232
mp 6 2429 1573
intro 2430
gen 2431
mp 87 2428 2432
intro 2433
* 184 8
= 2435 0
* 0 21
* 8 184
= 2438 0
* 0 20
+ 2440 64
* 8 96
* 8 20
+ 2442 2443
= 2444 0
+ 70 64
+ 1370 2443
= 2447 1372
spec 66 0 232
spec 65 8 2449
refl 2446
law 2451
subst 2448 64 59 2450 2452
+ 0 2443
= 2444 2454
spec 65 20 2449
refl 2441
law 2457
subst 2455 2440 70 2456 2458
subst 2445 2446 77 2453 2459
* 8 97
+ 2442 59
= 2461 2462
spec 74 0 232
spec 73 20 2464
spec 2463 8 2465
subst 2439 2441 77 2460 2466
* 184 0
* 0 184
= 2468 2469
spec 66 21 232
spec 2470 0 2471
subst 2436 2437 77 2467 2472
gen 2473
gen 2474
gen 2475
mp 81 2434 2476
intro 2477
* 20 1924
* 20 147
+ 69 2480
= 2479 2481
imp 72 2482
all 2483
* 8 2
* 8 1
+ 59 2486
= 2485 2487
ind 72
* 20 577
= 2490 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2494 2495
* 20 1
= 0 2497
mul0 8
law 2499
refl 2486
law 2501
subst 2498 2486 1 2500 2502
refl 2493
law 2504
subst 2496 1 2486 2503 2505
= 0 2494
add0 59
law 2508
subst 2507 2493 59 2509 2505
subst 2492 2493 2487 2506 2510
= 2490 70
refl 2485
law 2513
subst 2512 2 0 1598 2514
subst 2491 59 2487 2511 2515
mp 2488 2489 2516
* 96 1938
= 2518 0
* 20 12
* 96 305
= 2521 0
+ 68 20
* 96 21
+ 2524 96
= 2525 0
+ 71 20
* 96 20
+ 2528 1370
+ 2529 96
= 2530 0
+ 70 20
+ 69 2532
+ 1370 96
+ 2528 2534
+ 2528 0
= 2535 2536
* 96 9
= 0 2538
mulS 20 0
law 2540
refl 2480
law 2542
subst 2539 2480 2532 2541 2543
refl 2533
law 2545
subst 2537 2532 2480 2544 2546
+ 2529 0
+ 2528 1372
= 2548 2549
* 111 96
+ 2551 8
+ 2552 0
+ 2551 11
= 2553 2554
all 2555
spec 26 69 232
spec 2556 70 2557
spec 2550 20 2558
subst 2531 2533 2481 2547 2559
= 2525 1618
refl 2523
law 2562
subst 2561 68 71 232 2563
subst 2526 2527 2481 2560 2564
mulS 20 11
law 2566
subst 2522 2523 2481 2565 2567
* 96 0
= 2518 2569
addS 8 0
law 2571
refl 2479
law 2573
subst 2570 1924 12 2572 2574
subst 2519 2520 2481 2568 2575
intro 2576
gen 2577
mp 2484 2517 2578
gen 2579
gen 2580
mp 75 2478 2581
intro 2582
* 8 147
* 147 8
= 2584 2585
imp 65 2586
all 2587
* 0 1
= 2589 51
ind 65
= 2486 0
= 0 324
refl 51
law 2594
subst 2593 51 1 608 2595
mul0 0
law 2597
subst 2592 1 51 2596 2598
mp 2590 2591 2599
* 20 9
= 2601 0
+ 59 8
+ 69 20
= 2604 0
+ 64 8
* 9 20
= 0 2607
spec 62 0 232
spec 61 8 2609
refl 2585
law 2611
subst 2608 2585 2606 2610 2612
= 2604 45
refl 2603
law 2615
subst 2614 59 64 232 2616
subst 2605 2606 2585 2613 2617
mulS 8 0
law 2619
subst 2602 2603 2585 2618 2620
intro 2621
gen 2622
mp 2588 2600 2623
gen 2624
mp 67 2583 2625
intro 2626
* 9 147
+ 2584 147
= 2628 2629
imp 61 2630
all 2631
* 147 1
+ 2589 1
= 2633 2634
ind 61
* 9 1
= 2637 0
+ 2486 1
= 0 2639
add0 2589
law 2641
refl 2634
law 2643
subst 2640 2634 2589 2642 2644
= 0 2486
refl 2589
law 2647
subst 2646 2589 1 2598 2648
subst 1007 2589 2634 2645 2649
mul0 147
law 2651
subst 2638 1 2634 2650 2652
mp 2635 2636 2653
* 130 9
= 2655 0
+ 58 9
* 130 8
+ 2658 130
= 2659 0
+ 60 9
+ 69 8
+ 2662 130
= 2663 0
+ 60 8
s 2665
+ 2662 20
s 2667
= 2668 0
+ 2603 0
s 2670
+ 2604 8
s 2672
= 2673 0
+ 2603 147
+ 2604 9
= 2676 1926
= 0 2601
refl 2584
law 2679
subst 2678 2584 2603 2620 2680
refl 2675
law 2682
subst 2677 2603 2584 2681 2683
= 0 2676
addS 2603 0
law 2686
subst 2685 2675 2671 2687 2683
subst 2674 2675 2629 2684 2688
= 2668 147
+ 2662 0
+ 2495 8
= 2691 2692
+ 2528 8
+ 2694 0
+ 2536 8
= 2695 2696
all 2697
spec 32 59 232
spec 2698 0 2699
spec 2693 8 2700
refl 2666
law 2702
subst 2690 2665 2670 2701 2703
subst 2669 2671 2629 2689 2704
addS 60 8
law 2706
subst 2664 2666 2629 2705 2707
= 2659 1930
refl 2657
law 2710
subst 2709 58 60 232 2711
subst 2660 2661 2629 2708 2712
mulS 9 0
law 2714
subst 2656 2657 2629 2713 2715
intro 2716
gen 2717
mp 2632 2654 2718
gen 2719
mp 63 2627 2720
intro 2721
* 54 147
= 2723 147
imp 56 2724
all 2725
* 54 1
= 2727 1
ind 56
mul0 54
law 2730
mp 2728 2729 2731
* 54 9
= 2733 0
+ 314 54
= 2735 0
s 731
+ 314 1
s 2738
= 2739 0
s 55
s 314
= 2742 147
refl 2741
law 2744
subst 2743 55 0 232 2745
= 2739 147
add0 55
law 2748
refl 2737
law 2750
subst 2747 731 55 2749 2751
subst 2740 2741 147 2746 2752
addS 55 1
law 2754
subst 2736 2737 147 2753 2755
mulS 54 0
law 2757
subst 2734 500 147 2756 2758
intro 2759
gen 2760
mp 2726 2732 2761
mp 57 2722 2762
intro 2763
* 1 147
= 2765 1
imp 52 2766
all 2767
* 1 1
= 2769 1
ind 52
mul0 1
law 2772
mp 2770 2771 2773
* 1 9
= 2775 0
+ 324 1
= 2777 0
add0 51
law 2779
subst 2778 51 1 232 2780
mulS 1 0
law 2782
subst 2776 499 1 2781 2783
intro 2784
gen 2785
mp 2768 2774 2786
mp 53 2764 2787
intro 2788
= 97 28
= 96 20
imp 2790 2791
= 112 11
imp 2793 559
all 2794
spec 43 20 232
spec 2795 8 2796
spec 2792 0 2797
= 119 0
= 2038 0
spec 17 8 1589
subst 2800 16 11 2801 232
subst 2799 45 11 2802 2081
mp 39 2798 2803
intro 2804
gen 2805
gen 2806
gen 2807
mp 50 2789 2808
intro 2809
+ 20 147
= 2811 1924
imp 2812 40
imp 41 2813
all 2814
= 577 2
imp 2816 88
ind 41
subst 2420 2 0 1598 232
subst 183 577 0 2819 1945
intro 2820
mp 2817 2818 2821
= 2033 12
inj 28 11
law 2824
+ 96 9
= 2826 0
subst 2827 1924 12 2572 232
= 0 2826
addS 20 0
law 2830
refl 2811
law 2832
subst 2829 2811 2033 2831 2833
subst 2036 2811 12 2828 2834
mp 2823 2825 2835
mp 39 232 2836
intro 2837
intro 2838
gen 2839
mp 2815 2822 2840
gen 2841
gen 2842
mp 44 2810 2843
intro 2844
+ 96 21
= 2846 0
+ 184 8
= 2848 0
+ 1612 0
+ 1613 0
+ 20 97
= 2851 2852
spec 2215 20 2216
spec 2853 0 2854
= 2848 16
spec 2049 8 2050
refl 22
law 2858
subst 2856 21 1612 2857 2859
subst 2849 2850 34 2855 2860
= 0 2848
+ 184 0
+ 96 28
= 2863 2864
= 2348 2258
all 2866
spec 26 20 232
spec 2867 8 2868
spec 2865 0 2869
subst 2862 22 23 2870 2859
subst 2847 22 34 2861 2871
gen 2872
gen 2873
gen 2874
mp 38 2845 2875
intro 2876
+ 20 16
+ 119 20
= 0 2879
spec 2867 0 2868
spec 2214 8 2881
refl 29
law 2883
subst 2880 29 2878 2882 2884
= 2846 97
refl 23
law 2887
subst 2886 11 16 1954 2888
subst 2847 2878 29 2885 2889
subst 2849 23 29 2890 2870
gen 2891
gen 2892
gen 2893
mp 33 2877 2894
intro 2895
+ 21 147
+ 20 1924
= 2897 2898
imp 24 2899
all 2900
+ 11 1
+ 8 2
= 2902 2903
ind 24
+ 21 1
= 2906 0
= 21 28
= 0 577
refl 2
law 2910
subst 2909 2 0 1598 2911
refl 11
law 2913
subst 2908 0 2 2912 2914
add0 11
law 2916
subst 2907 11 2903 2915 2917
mp 2904 2905 2918
+ 184 9
= 2920 0
s 22
s 2848
= 2923 0
s 23
s 2846
= 2926 0
+ 20 12
+ 96 305
= 2929 97
= 0 1938
subst 2931 1924 12 2572 2002
refl 2928
law 2933
subst 2930 12 1924 2932 2934
= 0 2929
addS 20 11
law 2937
subst 2936 2928 2925 2938 2934
subst 2927 2928 2898 2935 2939
= 2923 147
refl 2922
law 2942
subst 2941 22 23 232 2943
subst 2924 2925 2898 2940 2944
addS 21 0
law 2946
subst 2921 2922 2898 2945 2947
intro 2948
gen 2949
mp 2901 2919 2950
gen 2951
gen 2952
mp 27 2896 2953
intro 2954
+ 147 8
= 1924 2956
imp 17 2957
all 2958
= 2 5
ind 17
= 0 571
refl 5
law 2963
subst 2962 5 0 1573 2964
subst 2418 0 5 2965 1598
mp 2960 2961 2966
= 305 0
s 16
+ 9 20
= 0 2970
spec 14 0 232
spec 13 8 2972
refl 2956
law 2974
subst 2971 2956 2969 2973 2975
= 305 147
refl 12
law 2978
subst 2977 11 16 232 2979
subst 2968 2969 2956 2976 2980
subst 1939 12 2956 2981 2572
intro 2982
gen 2983
mp 2959 2967 2984
gen 2985
mp 19 2955 2986
intro 2987
+ 9 147
s 1924
= 2989 2990
imp 13 2991
all 2992
+ 147 1
= 2994 1594
ind 13
+ 9 1
= 2997 0
subst 1891 0 2 2912 1913
add0 147
law 3000
subst 2998 147 1594 2999 3001
mp 2995 2996 3002
+ 130 9
= 3004 0
s 10
s 1940
= 3007 0
s 12
s 305
= 3010 147
refl 3009
law 3012
subst 3011 12 1924 2932 3013
= 3007 147
refl 3006
law 3016
subst 3015 10 12 232 3017
subst 3008 3009 2990 3014 3018
addS 9 0
law 3020
subst 3005 3006 2990 3019 3021
intro 3022
gen 3023
mp 2993 3003 3024
gen 3025
mp 15 2988 3026
intro 3027
+ 1 147
= 3029 147
imp 6 3030
all 3031
ind 6
mp 331 3033 585
+ 1 9
= 3035 0
s 5
s 571
= 3038 147
refl 3037
law 3040
subst 3039 5 0 232 3041
addS 1 0
law 3043
subst 3036 3037 147 3042 3044
intro 3045
gen 3046
mp 3032 3034 3047
mp 7 3028 3048
intro 3049
gen 1598
mp 4 3050 3051"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1)))))) :=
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
