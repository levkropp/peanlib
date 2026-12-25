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
  peanis_table% "z
s 0
s 1
= 2 0
v n0
= 4 0
imp 3 5
+ 1 4
= 7 2
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 4
= 15 2
imp 16 9
all 17
imp 18 9
* 2 13
+ 20 4
v n2
* 2 22
+ 23 1
= 21 24
imp 25 9
imp 19 26
imp 27 9
imp 28 9
all 29
imp 30 9
imp 12 31
imp 32 9
imp 6 33
imp 34 9
= 4 13
imp 35 36
all 37
all 38"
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
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 161 8
imp 175 95
all 176
imp 177 95
imp 105 95
imp 178 179
all 180
all 181
= 0 1
imp 183 95
s 0
= 8 185
imp 186 95
all 187
imp 188 95
imp 184 189
all 190
imp 109 95
= 11 20
imp 193 95
all 194
imp 195 95
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
imp 196 105
imp 109 204
all 205
all 206
+ 57 0
= 208 8
imp 209 95
all 210
imp 211 95
imp 212 189
all 213
= 208 9
imp 215 95
all 216
imp 217 95
all 218
s 113
= 10 220
imp 221 95
all 222
imp 223 95
* 220 0
+ 225 8
= 226 20
imp 227 95
all 228
imp 229 95
imp 230 95
imp 224 231
imp 232 95
imp 233 95
all 234
imp 235 95
all 236
all 237
= 10 113
imp 239 95
all 240
imp 241 95
+ 75 0
= 243 113
imp 244 95
imp 242 245
imp 246 95
imp 247 95
all 248
imp 249 95
imp 250 95
all 251
imp 252 95
imp 212 253
all 254
all 255
= 20 1
= 0 113
imp 257 258
= 208 113
imp 260 95
all 261
imp 262 95
* 113 0
+ 264 8
= 265 128
imp 266 95
all 267
imp 268 95
imp 269 95
imp 242 270
imp 271 95
imp 263 272
imp 273 95
imp 259 274
imp 275 95
imp 247 276
all 277
all 278
all 279
all 280
= 8 1
= 0 20
imp 282 283
= 208 20
imp 285 95
all 286
imp 287 95
= 10 20
imp 289 95
all 290
imp 291 95
+ 76 8
= 293 113
imp 294 95
all 295
imp 296 95
imp 297 95
imp 292 298
imp 299 95
imp 288 300
imp 301 95
imp 284 302
imp 303 95
imp 304 95
all 305
imp 306 95
all 307
all 308
imp 192 292
all 310
all 311
s 128
+ 313 0
v n5
s 315
= 314 316
imp 317 95
all 318
imp 319 95
* 313 8
+ 321 113
= 322 315
* 313 0
+ 324 20
= 325 315
imp 326 196
imp 323 327
imp 320 328
all 329
all 330
all 331
all 332
all 333
all 334
+ 220 0
= 336 315
imp 337 95
all 338
imp 339 95
* 128 113
+ 341 20
= 342 315
imp 343 95
imp 340 344
imp 345 95
= 10 315
imp 347 95
all 348
imp 349 95
* 128 8
+ 351 0
= 352 315
imp 353 95
imp 350 354
imp 355 95
= 113 8
= 20 0
imp 358 95
imp 357 359
imp 360 95
imp 356 361
imp 346 362
all 363
all 364
all 365
all 366
all 367
all 368
imp 257 282
= 10 128
imp 371 95
all 372
imp 373 95
* 113 20
+ 375 0
= 376 128
imp 377 95
imp 374 378
imp 379 95
imp 380 95
all 381
imp 382 95
imp 263 383
imp 384 95
imp 370 385
imp 386 95
imp 276 247
imp 387 388
imp 263 389
all 390
all 391
all 392
all 393
imp 276 244
imp 387 395
all 396
all 397
all 398
all 399
imp 282 183
imp 288 250
imp 402 95
imp 401 403
imp 404 95
all 245
imp 406 95
imp 405 407
all 408
all 409
all 410
+ 113 20
= 412 11
imp 358 413
imp 357 414
all 415
all 416
all 417
all 418
= 185 208
all 420
* 1 20
+ 422 0
= 8 423
imp 105 424
all 425
all 426
all 427
v n6
+ 429 315
= 430 20
+ 128 113
= 432 8
* 429 0
+ 434 128
* 315 0
+ 436 113
+ 435 437
= 438 293
imp 433 439
imp 431 440
all 441
all 442
all 443
all 444
all 445
all 446
all 447
imp 178 95
imp 449 196
all 450
all 451
= 375 65
imp 358 453
imp 357 454
all 455
all 456
all 457
all 458
* 315 128
= 460 20
* 315 113
= 462 8
* 128 0
+ 464 113
* 315 465
= 466 293
imp 463 467
imp 461 468
all 469
all 470
all 471
all 472
all 473
all 474
s 57
* 476 8
+ 477 0
* 476 20
+ 479 57
= 478 480
imp 481 95
all 482
imp 483 95
= 476 1
imp 485 183
= 208 476
imp 487 95
all 488
imp 489 95
= 10 476
imp 491 95
all 492
imp 493 95
imp 494 482
imp 495 95
imp 496 95
all 497
imp 498 95
imp 490 499
hyp
= 8 20
= 28 113
imp 503 95
all 504
imp 505 95
= 11 113
imp 507 95
all 508
imp 509 95
imp 510 358
imp 122 511
spec 206 8 501
spec 512 20 513
= 336 20
imp 515 95
all 516
imp 517 95
imp 518 95
= 314 8
imp 520 95
all 521
imp 522 95
imp 523 95
= 11 128
imp 525 95
all 526
imp 527 95
imp 524 528
spec 451 20 501
spec 529 8 530
* 476 113
+ 532 57
* 20 476
+ 533 534
s 535
+ 536 0
= 537 535
imp 538 95
all 539
imp 540 95
* 8 476
+ 480 542
spec 173 543 501
* 220 476
+ 479 545
+ 546 0
= 547 535
imp 548 95
all 549
imp 550 95
= 537 546
imp 552 95
all 553
imp 554 95
* 476 128
+ 556 57
* 113 476
+ 557 558
s 559
+ 560 0
* 313 476
+ 532 562
= 561 563
imp 564 95
all 565
imp 566 95
+ 563 0
= 568 8
imp 569 95
all 570
imp 571 95
= 561 8
imp 573 95
all 574
imp 575 95
imp 572 576
imp 567 577
* 476 315
+ 579 57
* 128 476
+ 580 581
s 582
+ 583 0
= 584 20
imp 585 95
all 586
imp 587 95
= 584 8
imp 589 95
all 590
imp 591 95
imp 109 592
imp 588 593
all 594
* 160 476
+ 477 596
s 543
spec 126 598 501
spec 595 597 599
spec 578 543 600
+ 598 1
= 602 597
spec 553 1 501
+ 536 1
= 605 0
+ 479 476
+ 477 607
+ 54 608
= 0 546
= 546 0
+ 422 1
+ 477 612
+ 54 613
* 1 8
+ 615 607
+ 54 616
+ 614 617
+ 613 616
= 619 608
+ 1 1
= 621 1
* 1 113
+ 623 1
+ 479 624
+ 532 476
+ 422 626
+ 625 627
+ 479 626
= 628 629
+ 54 625
+ 54 627
+ 631 632
+ 54 629
= 633 634
imp 630 635
imp 622 636
* 1 128
+ 638 1
+ 532 639
+ 556 476
+ 623 641
+ 640 642
= 643 8
+ 54 640
+ 54 642
+ 645 646
+ 54 8
= 647 648
imp 644 649
imp 622 650
all 651
= 621 20
* 1 315
+ 654 1
+ 556 655
+ 579 476
+ 638 657
+ 656 658
= 659 8
+ 54 656
+ 54 658
+ 661 662
= 663 293
imp 660 664
imp 653 665
all 666
all 667
* 1 429
+ 669 1
+ 579 670
+ 671 113
= 672 8
+ 54 671
+ 54 113
+ 674 675
= 676 293
imp 673 677
imp 653 678
all 679
all 680
all 681
+ 54 128
+ 683 675
= 684 293
imp 433 685
imp 653 686
all 687
all 688
all 689
all 690
+ 1 315
= 692 20
+ 683 437
= 694 293
imp 433 695
imp 693 696
all 697
all 698
all 699
all 700
all 701
spec 447 1 501
spec 702 1 703
spec 691 613 704
spec 682 616 705
spec 668 1 706
spec 652 608 707
spec 637 0 708
spec 3 1 501
mp 622 709 710
+ 612 607
= 712 607
+ 476 1
= 714 476
+ 624 626
= 716 626
* 476 0
+ 718 624
+ 54 626
+ 719 720
+ 718 626
= 721 722
imp 717 723
imp 715 724
+ 639 641
= 726 8
+ 718 639
+ 54 641
+ 728 729
+ 718 8
= 730 731
imp 727 732
imp 715 733
all 734
= 714 20
+ 655 657
= 737 8
+ 718 655
+ 54 657
+ 739 740
= 741 293
imp 738 742
imp 736 743
all 744
all 745
+ 670 113
= 747 8
+ 718 670
+ 749 675
= 750 293
imp 748 751
imp 736 752
all 753
all 754
all 755
+ 718 128
+ 757 675
= 758 293
imp 433 759
imp 736 760
all 761
all 762
all 763
all 764
+ 476 315
= 766 20
+ 757 437
= 768 293
imp 433 769
imp 767 770
all 771
all 772
all 773
all 774
all 775
spec 447 476 501
spec 776 1 777
spec 765 612 778
spec 756 607 779
spec 746 476 780
spec 735 607 781
spec 725 8 782
spec 3 476 501
mp 715 783 784
+ 1 476
= 786 476
+ 54 1
+ 718 476
+ 788 789
= 790 789
imp 787 791
imp 787 792
= 786 8
= 790 731
imp 794 795
imp 787 796
all 797
= 786 20
= 790 293
imp 794 800
imp 799 801
all 802
all 803
+ 1 113
= 805 8
+ 718 113
+ 788 807
= 808 293
imp 806 809
imp 799 810
all 811
all 812
all 813
+ 683 807
= 815 293
imp 433 816
imp 799 817
all 818
all 819
all 820
all 821
spec 702 476 703
spec 822 1 823
spec 814 476 824
spec 804 476 825
spec 798 476 826
spec 793 20 827
spec 6 476 501
mp 787 828 829
mp 787 830 829
mp 713 785 831
mp 620 711 832
= 596 617
= 477 614
+ 615 625
= 479 836
= 545 0
+ 836 0
= 546 839
imp 838 840
imp 837 841
= 532 8
= 562 0
= 563 11
imp 844 845
imp 843 846
all 847
= 556 8
+ 556 20
= 850 11
imp 358 851
imp 849 852
all 853
all 854
spec 418 477 501
spec 855 596 856
spec 848 614 857
spec 842 617 858
= 479 0
* 57 8
+ 861 612
+ 54 862
* 476 863
* 476 862
= 865 613
* 476 1
= 867 1
* 57 20
+ 869 624
* 476 870
= 871 625
+ 54 870
* 476 873
= 874 631
imp 872 875
imp 868 876
* 57 113
+ 878 639
* 476 879
= 880 8
+ 54 879
* 476 882
= 883 648
imp 881 884
imp 868 885
all 886
= 867 20
* 57 128
+ 889 655
* 476 890
= 891 8
+ 54 890
* 476 893
= 894 293
imp 892 895
imp 888 896
all 897
all 898
* 476 675
= 900 293
imp 843 901
imp 888 902
all 903
all 904
all 905
= 556 20
* 476 465
= 908 293
imp 843 909
imp 907 910
all 911
all 912
all 913
all 914
spec 474 476 501
spec 915 1 916
spec 906 862 917
spec 899 1 918
spec 887 613 919
spec 877 0 920
spec 52 476 501
mp 868 921 922
* 476 612
= 924 612
* 476 57
= 926 476
* 476 624
= 928 624
+ 61 624
* 476 930
= 931 719
imp 929 932
imp 927 933
* 476 639
= 935 8
+ 61 639
* 476 937
= 938 731
imp 936 939
imp 927 940
all 941
= 926 20
* 476 655
= 944 8
+ 61 655
* 476 946
= 947 293
imp 945 948
imp 943 949
all 950
all 951
+ 61 113
* 476 953
= 954 293
imp 843 955
imp 943 956
all 957
all 958
all 959
spec 915 57 916
spec 960 612 961
spec 952 476 962
spec 942 612 963
spec 934 8 964
spec 59 476 501
mp 927 965 966
* 476 788
= 968 788
imp 868 969
imp 868 970
= 867 8
= 968 648
imp 972 973
imp 868 974
all 975
= 968 293
imp 972 977
imp 888 978
all 979
all 980
spec 906 1 917
spec 981 1 982
spec 976 1 983
spec 971 20 984
mp 868 985 922
mp 868 986 922
mp 925 967 987
mp 866 923 988
= 8 863
= 476 476
= 479 718
imp 358 992
imp 991 993
= 476 8
= 113 0
= 532 65
imp 996 997
imp 995 998
all 999
= 479 65
imp 358 1001
imp 995 1002
all 1003
all 1004
spec 458 476 501
spec 1005 8 1006
spec 1000 476 1007
spec 994 863 1008
refl 476
law 1010
mp 991 1009 1011
+ 615 870
= 0 1013
= 1013 0
+ 1 8
spec 6 8 501
+ 1 862
+ 1 870
= 1019 5
= 870 0
+ 8 1
add0 8
law 1023
+ 8 612
+ 20 624
= 1026 28
= 624 0
add0 1
law 1029
= 624 2
spec 55 20 501
refl 612
law 1033
subst 1031 422 1 1032 1034
subst 1028 621 1 1030 1035
refl 1025
law 1037
subst 1027 612 1 1036 1038
+ 0 624
= 870 1040
spec 62 8 501
refl 862
law 1043
subst 1041 861 8 1042 1044
subst 1021 1025 1022 1039 1045
subst 1021 1022 8 1024 1046
refl 1018
law 1048
subst 1020 862 8 1047 1049
+ 0 870
= 1013 1051
spec 55 0 501
refl 863
law 1054
subst 1052 54 1 1053 1055
subst 1015 1018 1016 1050 1056
subst 1015 1016 8 1017 1057
subst 1014 863 8 1058 1055
mp 990 1012 1059
subst 860 864 614 989 1060
mp 835 859 1061
* 476 160
* 476 220
= 1064 0
+ 869 57
+ 615 1066
+ 54 1067
* 476 1068
* 476 1067
= 1070 616
+ 878 57
+ 422 1072
* 476 1073
= 1074 627
+ 54 1073
* 476 1076
= 1077 632
imp 1075 1078
imp 868 1079
+ 889 57
+ 623 1081
* 476 1082
= 1083 8
+ 54 1082
* 476 1085
= 1086 648
imp 1084 1087
imp 868 1088
all 1089
* 57 315
+ 1091 57
+ 638 1092
* 476 1093
= 1094 8
+ 54 1093
* 476 1096
= 1097 293
imp 1095 1098
imp 888 1099
all 1100
all 1101
spec 906 1067 917
spec 1102 1 1103
spec 1090 616 1104
spec 1080 0 1105
mp 868 1106 922
* 476 1066
= 1108 607
* 476 1072
= 1110 626
+ 54 1072
* 476 1112
= 1113 720
imp 1111 1114
imp 868 1115
* 476 1081
= 1117 8
+ 54 1081
* 476 1119
= 1120 648
imp 1118 1121
imp 868 1122
all 1123
* 476 1092
= 1125 8
+ 54 1092
* 476 1127
= 1128 293
imp 1126 1129
imp 888 1130
all 1131
all 1132
spec 906 1066 917
spec 1133 1 1134
spec 1124 607 1135
spec 1116 8 1136
mp 868 1137 922
+ 61 57
* 476 1139
= 1140 789
imp 927 1141
imp 927 1142
= 926 8
= 1140 731
imp 1144 1145
imp 927 1146
all 1147
= 1140 293
imp 1144 1149
imp 943 1150
all 1151
all 1152
spec 960 57 961
spec 1153 476 1154
spec 1148 476 1155
spec 1143 20 1156
mp 927 1157 966
mp 927 1158 966
mp 1109 1138 1159
mp 1071 1107 1160
= 160 1068
= 220 0
= 1064 718
imp 1163 1164
imp 991 1165
= 313 0
* 476 313
= 1168 65
imp 1167 1169
imp 995 1170
all 1171
spec 1005 160 1006
spec 1172 476 1173
spec 1166 1068 1174
mp 991 1175 1011
+ 57 20
+ 57 113
= 1178 0
+ 422 57
+ 615 1180
+ 54 1181
+ 869 1
+ 615 1183
+ 54 1184
+ 1182 1185
+ 1181 1184
= 1187 1067
+ 623 57
+ 422 1189
+ 878 1
+ 422 1191
+ 1190 1192
= 1193 1073
+ 54 1190
+ 54 1192
+ 1195 1196
= 1197 1076
imp 1194 1198
imp 622 1199
+ 638 57
+ 623 1201
+ 889 1
+ 623 1203
+ 1202 1204
= 1205 8
+ 54 1202
+ 54 1204
+ 1207 1208
= 1209 648
imp 1206 1210
imp 622 1211
all 1212
+ 654 57
+ 638 1214
+ 1091 1
+ 638 1216
+ 1215 1217
= 1218 8
+ 54 1215
+ 54 1217
+ 1220 1221
= 1222 293
imp 1219 1223
imp 653 1224
all 1225
all 1226
+ 669 57
+ 654 1228
+ 1229 113
= 1230 8
+ 54 1229
+ 1232 675
= 1233 293
imp 1231 1234
imp 653 1235
all 1236
all 1237
all 1238
spec 691 1181 704
spec 1239 1184 1240
spec 1227 1 1241
spec 1213 1067 1242
spec 1200 0 1243
mp 622 1244 710
+ 1180 1183
= 1246 1066
+ 1189 1191
= 1248 1072
+ 54 1189
+ 54 1191
+ 1250 1251
= 1252 1112
imp 1249 1253
imp 622 1254
+ 1201 1203
= 1256 8
+ 54 1201
+ 54 1203
+ 1258 1259
= 1260 648
imp 1257 1261
imp 622 1262
all 1263
+ 1214 1216
= 1265 8
+ 54 1214
+ 54 1216
+ 1267 1268
= 1269 293
imp 1266 1270
imp 653 1271
all 1272
all 1273
+ 1228 113
= 1275 8
+ 54 1228
+ 1277 675
= 1278 293
imp 1276 1279
imp 653 1280
all 1281
all 1282
all 1283
spec 691 1180 704
spec 1284 1183 1285
spec 1274 1 1286
spec 1264 1066 1287
spec 1255 8 1288
mp 622 1289 710
+ 57 1
= 1291 57
+ 1 57
= 1293 57
+ 54 57
+ 61 1
+ 1295 1296
= 1297 1139
imp 1292 1298
imp 1294 1299
= 1291 8
+ 61 8
= 1297 1302
imp 1301 1303
imp 1294 1304
all 1305
= 1293 20
= 1297 293
imp 1301 1308
imp 1307 1309
all 1310
all 1311
= 1178 8
+ 1295 953
= 1314 293
imp 1313 1315
imp 1307 1316
all 1317
all 1318
all 1319
+ 683 953
= 1321 293
imp 433 1322
imp 1307 1323
all 1324
all 1325
all 1326
all 1327
spec 702 57 703
spec 1328 57 1329
spec 1320 1 1330
spec 1312 57 1331
spec 1306 57 1332
spec 1300 20 1333
spec 6 57 501
mp 1294 1334 1335
spec 3 57 501
mp 1292 1336 1337
mp 1247 1290 1338
mp 1188 1245 1339
= 20 1185
= 57 1182
+ 615 1190
= 57 1343
+ 1343 0
= 1178 1345
imp 996 1346
imp 1344 1347
= 57 8
= 128 0
+ 57 128
= 1351 11
imp 1350 1352
imp 1349 1353
all 1354
= 1177 11
imp 358 1356
imp 1349 1357
all 1358
all 1359
spec 418 57 501
spec 1360 20 1361
spec 1355 1182 1362
spec 1348 1185 1363
= 57 1181
= 57 0
+ 615 0
= 57 1367
imp 1366 1368
spec 427 0 501
spec 426 57 1370
spec 1369 1181 1371
= 57 1180
= 57 423
imp 1366 1374
+ 623 0
= 8 1376
imp 105 1377
all 1378
spec 427 8 501
spec 1379 57 1380
spec 1375 1180 1381
= 57 57
= 57 1376
imp 1366 1384
+ 638 0
= 8 1386
imp 105 1387
all 1388
spec 427 20 501
spec 1389 57 1390
spec 1385 57 1391
refl 57
law 1393
mp 1383 1392 1394
mp 1373 1382 1395
mp 1365 1372 1396
mp 1342 1364 1397
+ 615 1192
= 0 1399
= 1399 0
+ 1 20
spec 6 20 501
+ 1 1184
+ 1 1192
= 1405 5
= 1192 0
+ 1 1183
+ 1 1191
= 1409 5
= 1191 0
+ 20 1
add0 20
law 1413
= 1191 2
spec 62 20 501
refl 1183
law 1417
subst 1415 869 20 1416 1418
subst 1411 1412 20 1414 1419
refl 1408
law 1421
subst 1410 1183 20 1420 1422
+ 0 1191
= 1192 1424
spec 55 8 501
refl 1184
law 1427
subst 1425 615 1 1426 1428
subst 1407 1408 1402 1423 1429
subst 1407 1402 20 1403 1430
refl 1404
law 1432
subst 1406 1184 20 1431 1433
+ 0 1192
= 1399 1435
refl 1185
law 1437
subst 1436 54 1 1053 1438
subst 1401 1404 1402 1434 1439
subst 1401 1402 20 1403 1440
subst 1400 1185 20 1441 1438
mp 1341 1398 1442
subst 1179 1186 1068 1340 1443
spec 420 20 501
subst 1163 1177 1068 1444 1445
mp 1162 1176 1446
subst 1065 1069 617 1161 1447
* 0 220
= 225 1449
spec 72 160 501
spec 1450 476 1451
subst 838 1063 617 1448 1452
mp 834 1062 1453
subst 611 618 609 833 1454
refl 597
law 1456
subst 610 597 609 1455 1457
+ 615 612
+ 54 1459
+ 609 1460
+ 608 1459
= 1462 608
+ 422 624
+ 629 1464
= 1465 629
+ 54 1464
+ 634 1467
= 1468 634
imp 1466 1469
imp 622 1470
+ 532 641
+ 623 639
+ 1472 1473
= 1474 8
+ 54 1472
+ 54 1473
+ 1476 1477
= 1478 648
imp 1475 1479
imp 622 1480
all 1481
+ 556 657
+ 638 655
+ 1483 1484
= 1485 8
+ 54 1483
+ 54 1484
+ 1487 1488
= 1489 293
imp 1486 1490
imp 653 1491
all 1492
all 1493
* 476 429
+ 1495 476
+ 579 1496
+ 1497 113
= 1498 8
+ 54 1497
+ 1500 675
= 1501 293
imp 1499 1502
imp 653 1503
all 1504
all 1505
all 1506
spec 691 608 704
spec 1507 1459 1508
spec 1494 1 1509
spec 1482 608 1510
spec 1471 0 1511
mp 622 1512 710
+ 607 612
= 1514 607
+ 626 624
= 1516 626
+ 54 624
+ 722 1518
= 1519 722
imp 1517 1520
imp 715 1521
+ 641 639
= 1523 8
+ 718 641
+ 54 639
+ 1525 1526
= 1527 731
imp 1524 1528
imp 715 1529
all 1530
+ 657 655
= 1532 8
+ 718 657
+ 54 655
+ 1534 1535
= 1536 293
imp 1533 1537
imp 736 1538
all 1539
all 1540
+ 1496 113
= 1542 8
+ 718 1496
+ 1544 675
= 1545 293
imp 1543 1546
imp 736 1547
all 1548
all 1549
all 1550
spec 765 607 778
spec 1551 612 1552
spec 1541 476 1553
spec 1531 607 1554
spec 1522 8 1555
mp 715 1556 784
+ 789 788
= 1558 789
imp 715 1559
imp 715 1560
= 714 8
= 1558 731
imp 1562 1563
imp 715 1564
all 1565
= 1558 293
imp 1562 1567
imp 736 1568
all 1569
all 1570
+ 476 113
= 1572 8
+ 789 675
= 1574 293
imp 1573 1575
imp 736 1576
all 1577
all 1578
all 1579
spec 765 476 778
spec 1580 1 1581
spec 1571 476 1582
spec 1566 476 1583
spec 1561 20 1584
mp 715 1585 784
mp 715 1586 784
mp 1515 1557 1587
mp 1463 1513 1588
= 1 1460
= 598 609
+ 615 629
= 536 1592
= 1 0
+ 1592 0
= 605 1595
imp 1594 1596
imp 1593 1597
= 560 8
+ 560 1
= 1600 11
imp 1594 1601
imp 1599 1602
all 1603
= 583 8
+ 583 20
= 1606 11
imp 358 1607
imp 1605 1608
all 1609
all 1610
spec 418 598 501
spec 1611 1 1612
spec 1604 609 1613
spec 1598 1460 1614
= 536 0
+ 57 543
+ 57 535
= 1618 0
+ 477 480
+ 54 1620
+ 1182 1621
+ 1181 1620
= 1623 608
+ 479 533
+ 1190 1625
= 1626 629
+ 54 1625
+ 1195 1628
= 1629 634
imp 1627 1630
imp 622 1631
+ 532 557
+ 1202 1633
= 1634 8
+ 54 1633
+ 1207 1636
= 1637 648
imp 1635 1638
imp 622 1639
all 1640
+ 556 580
+ 1215 1642
= 1643 8
+ 54 1642
+ 1220 1645
= 1646 293
imp 1644 1647
imp 653 1648
all 1649
all 1650
spec 1239 1620 1240
spec 1651 1 1652
spec 1641 608 1653
spec 1632 0 1654
mp 622 1655 710
+ 1180 480
= 1657 607
+ 1189 533
= 1659 626
+ 718 533
+ 1250 1661
= 1662 722
imp 1660 1663
imp 787 1664
+ 1201 557
= 1666 8
+ 718 557
+ 1258 1668
= 1669 731
imp 1667 1670
imp 787 1671
all 1672
+ 1214 580
= 1674 8
+ 718 580
+ 1267 1676
= 1677 293
imp 1675 1678
imp 799 1679
all 1680
all 1681
+ 1277 807
= 1683 293
imp 1276 1684
imp 799 1685
all 1686
all 1687
all 1688
spec 822 1180 823
spec 1689 480 1690
spec 1682 476 1691
spec 1673 607 1692
spec 1665 8 1693
mp 787 1694 829
+ 57 57
= 1696 476
+ 718 57
+ 1295 1698
= 1699 789
imp 1697 1700
imp 787 1701
= 1696 8
= 1699 731
imp 1703 1704
imp 787 1705
all 1706
= 1699 293
imp 1703 1708
imp 799 1709
all 1710
all 1711
+ 1295 807
= 1713 293
imp 1313 1714
imp 799 1715
all 1716
all 1717
all 1718
spec 822 57 823
spec 1719 57 1720
spec 1712 476 1721
spec 1707 476 1722
spec 1702 20 1723
mp 787 1724 829
= 1696 0
s 1291
= 1727 185
refl 1727
law 1729
subst 1728 1291 57 1337 1730
addS 57 1
law 1732
subst 1726 1727 476 1731 1733
mp 1697 1725 1734
mp 1658 1695 1735
mp 1624 1656 1736
= 543 1621
= 535 0
= 1618 1345
imp 1739 1740
imp 1344 1741
= 559 0
+ 57 559
= 1744 11
imp 1743 1745
imp 1349 1746
all 1747
spec 1360 543 1361
spec 1748 1182 1749
spec 1742 1621 1750
mp 1342 1751 1397
+ 615 480
+ 54 1753
+ 1754 614
+ 1753 613
= 1756 1620
+ 422 533
+ 1758 625
= 1759 1625
+ 54 1758
+ 1761 631
= 1762 1628
imp 1760 1763
imp 622 1764
+ 623 557
+ 1766 640
= 1767 8
+ 54 1766
+ 1769 645
= 1770 648
imp 1768 1771
imp 622 1772
all 1773
+ 638 580
+ 1775 656
= 1776 8
+ 54 1775
+ 1778 661
= 1779 293
imp 1777 1780
imp 653 1781
all 1782
all 1783
+ 1495 57
+ 654 1785
+ 1786 113
= 1787 8
+ 54 1786
+ 1789 675
= 1790 293
imp 1788 1791
imp 653 1792
all 1793
all 1794
all 1795
spec 691 1753 704
spec 1796 613 1797
spec 1784 1 1798
spec 1774 1620 1799
spec 1765 0 1800
mp 622 1801 710
+ 480 612
= 1803 480
+ 533 624
= 1805 533
+ 54 533
+ 1807 719
= 1808 1661
imp 1806 1809
imp 787 1810
+ 557 639
= 1812 8
+ 54 557
+ 1814 728
= 1815 731
imp 1813 1816
imp 787 1817
all 1818
+ 580 655
= 1820 8
+ 54 580
+ 1822 739
= 1823 293
imp 1821 1824
imp 799 1825
all 1826
all 1827
+ 1785 113
= 1829 8
+ 54 1785
+ 1831 807
= 1832 293
imp 1830 1833
imp 799 1834
all 1835
all 1836
all 1837
spec 822 480 823
spec 1838 612 1839
spec 1828 476 1840
spec 1819 480 1841
spec 1811 8 1842
mp 787 1843 829
+ 1698 788
= 1845 1698
imp 1292 1846
imp 715 1847
= 1845 731
imp 1301 1849
imp 715 1850
all 1851
= 1845 293
imp 1301 1853
imp 736 1854
all 1855
all 1856
+ 1698 675
= 1858 293
imp 1313 1859
imp 736 1860
all 1861
all 1862
all 1863
spec 765 57 778
spec 1864 1 1865
spec 1857 476 1866
spec 1852 57 1867
spec 1848 20 1868
mp 715 1869 784
mp 1292 1870 1337
mp 1804 1844 1871
mp 1757 1802 1872
= 542 614
= 480 1754
+ 615 1758
= 533 1876
= 534 0
+ 1876 0
= 535 1879
imp 1878 1880
imp 1877 1881
= 557 8
= 558 0
= 559 11
imp 1884 1885
imp 1883 1886
all 1887
= 580 8
+ 580 20
= 1890 11
imp 358 1891
imp 1889 1892
all 1893
all 1894
spec 418 480 501
spec 1895 542 1896
spec 1888 1754 1897
spec 1882 614 1898
= 533 0
+ 479 1
+ 615 1901
+ 54 1902
+ 1903 1182
+ 1902 1181
= 1905 1753
+ 532 1
+ 422 1907
+ 1908 1190
= 1909 1758
+ 54 1908
+ 1911 1195
= 1912 1761
imp 1910 1913
imp 622 1914
+ 556 1
+ 623 1916
+ 1917 1202
= 1918 8
+ 54 1917
+ 1920 1207
= 1921 648
imp 1919 1922
imp 622 1923
all 1924
+ 579 1
+ 638 1926
+ 1927 1215
= 1928 8
+ 54 1927
+ 1930 1220
= 1931 293
imp 1929 1932
imp 653 1933
all 1934
all 1935
+ 1495 1
+ 654 1937
+ 1938 113
= 1939 8
+ 54 1938
+ 1941 675
= 1942 293
imp 1940 1943
imp 653 1944
all 1945
all 1946
all 1947
spec 691 1902 704
spec 1948 1181 1949
spec 1936 1 1950
spec 1925 1753 1951
spec 1915 0 1952
mp 622 1953 710
+ 1901 1180
= 1955 480
+ 1907 1189
= 1957 533
+ 54 1907
+ 1959 1250
= 1960 1807
imp 1958 1961
imp 622 1962
+ 1916 1201
= 1964 8
+ 54 1916
+ 1966 1258
= 1967 648
imp 1965 1968
imp 622 1969
all 1970
+ 1926 1214
= 1972 8
+ 54 1926
+ 1974 1267
= 1975 293
imp 1973 1976
imp 653 1977
all 1978
all 1979
+ 1937 113
= 1981 8
+ 54 1937
+ 1983 675
= 1984 293
imp 1982 1985
imp 653 1986
all 1987
all 1988
all 1989
spec 691 1901 704
spec 1990 1180 1991
spec 1980 1 1992
spec 1971 480 1993
spec 1963 8 1994
mp 622 1995 710
+ 718 1
+ 1997 1295
= 1998 1698
imp 1294 1999
imp 715 2000
= 1293 8
= 1998 731
imp 2002 2003
imp 715 2004
all 2005
= 1998 293
imp 2002 2007
imp 736 2008
all 2009
all 2010
+ 1997 675
= 2012 293
imp 806 2013
imp 736 2014
all 2015
all 2016
all 2017
spec 765 1 778
spec 2018 57 2019
spec 2011 476 2020
spec 2006 57 2021
spec 2001 20 2022
mp 715 2023 784
mp 1294 2024 1335
mp 1956 1996 2025
mp 1906 1954 2026
= 479 1903
+ 615 1908
= 532 2029
+ 2029 0
= 533 2031
imp 1366 2032
imp 2030 2033
= 557 11
imp 1366 2035
imp 849 2036
all 2037
= 579 8
+ 579 20
= 2040 11
imp 358 2041
imp 2039 2042
all 2043
all 2044
spec 418 479 501
spec 2045 57 2046
spec 2038 1903 2047
spec 2034 1182 2048
= 532 0
* 476 1185
* 476 1184
= 2052 1902
* 476 1192
= 2054 1908
* 476 1196
= 2056 1911
imp 2055 2057
imp 868 2058
* 476 1204
= 2060 8
* 476 1208
= 2062 648
imp 2061 2063
imp 868 2064
all 2065
* 476 1217
= 2067 8
* 476 1221
= 2069 293
imp 2068 2070
imp 888 2071
all 2072
all 2073
spec 906 1184 917
spec 2074 1 2075
spec 2066 1902 2076
spec 2059 0 2077
mp 868 2078 922
* 476 1183
= 2080 1901
* 476 1191
= 2082 1907
* 476 1251
= 2084 1959
imp 2083 2085
imp 868 2086
* 476 1203
= 2088 8
* 476 1259
= 2090 648
imp 2089 2091
imp 868 2092
all 2093
* 476 1216
= 2095 8
* 476 1268
= 2097 293
imp 2096 2098
imp 888 2099
all 2100
all 2101
spec 906 1183 917
spec 2102 1 2103
spec 2094 1901 2104
spec 2087 8 2105
mp 868 2106 922
* 476 1296
= 2108 1997
imp 868 2109
imp 927 2110
= 2108 731
imp 972 2112
imp 927 2113
all 2114
= 2108 293
imp 972 2116
imp 943 2117
all 2118
all 2119
spec 960 1 961
spec 2120 476 2121
spec 2115 1 2122
spec 2111 20 2123
mp 927 2124 966
mp 868 2125 922
mp 2081 2107 2126
mp 2053 2079 2127
= 532 718
imp 996 2129
imp 991 2130
= 556 65
imp 1350 2132
imp 995 2133
all 2134
spec 1005 20 1006
spec 2135 476 2136
spec 2131 1185 2137
mp 991 2138 1011
mp 1341 2139 1442
subst 2050 2051 1903 2128 2140
mp 2028 2049 2141
mp 1342 2142 1397
subst 1900 1904 1754 2027 2143
mp 1875 1899 2144
* 0 20
= 76 2146
spec 72 8 501
spec 2147 476 2148
subst 1878 477 614 1061 2149
mp 1874 2145 2150
subst 1739 1755 1621 1873 2151
mp 1738 1752 2152
subst 1619 1622 609 1737 2153
spec 420 543 501
subst 1616 1617 609 2154 2155
mp 1591 1615 2156
= 1 1459
= 1 1367
imp 1594 2159
spec 426 1 1370
spec 2160 1459 2161
= 1 612
= 1 423
imp 1594 2164
spec 1379 1 1380
spec 2165 612 2166
= 1 1
= 1 1376
imp 1594 2169
spec 1389 1 1390
spec 2170 1 2171
refl 1
law 2173
mp 2168 2172 2174
mp 2163 2167 2175
mp 2158 2162 2176
mp 1590 2157 2177
subst 606 1461 609 1589 2178
subst 606 609 597 1458 2179
mp 603 604 2180
intro 2181
mp 555 601 2182
+ 545 0
= 2184 534
imp 2185 95
all 2186
imp 2187 95
+ 479 0
= 2189 533
imp 2190 95
all 2191
imp 2192 95
+ 532 0
= 2194 557
imp 2195 95
all 2196
imp 2197 95
+ 562 0
= 2199 8
imp 2200 95
all 2201
imp 2202 95
+ 557 8
= 568 2204
imp 2205 95
all 2206
imp 2207 95
imp 2203 2208
imp 2198 2209
+ 556 0
= 2211 580
imp 2212 95
all 2213
imp 2214 95
+ 850 0
+ 580 8
= 2216 2217
imp 2218 95
all 2219
imp 2220 95
imp 109 2221
imp 2215 2222
all 2223
+ 579 0
= 2225 113
imp 2226 95
all 2227
imp 2228 95
+ 2040 0
= 2230 136
imp 2231 95
all 2232
imp 2233 95
imp 109 2234
imp 2229 2235
all 2236
all 2237
spec 145 477 501
spec 2238 480 2239
spec 2224 596 2240
spec 2210 542 2241
mp 2193 2242 501
+ 476 0
= 2244 476
imp 2245 95
all 2246
imp 2247 95
= 314 113
imp 2249 95
all 2250
imp 2251 95
= 2244 8
imp 2253 95
all 2254
imp 2255 95
= 2199 149
imp 2257 95
all 2258
imp 2259 95
imp 2256 2260
imp 2252 2261
+ 316 0
= 2263 128
imp 2264 95
all 2265
imp 2266 95
* 316 20
+ 2268 0
= 2269 351
imp 2270 95
all 2271
imp 2272 95
imp 109 2273
imp 2267 2274
all 2275
s 429
+ 2277 0
= 2278 113
imp 2279 95
all 2280
imp 2281 95
* 2277 20
+ 2283 0
= 2284 149
imp 2285 95
all 2286
imp 2287 95
imp 109 2288
imp 2282 2289
all 2290
all 2291
spec 158 160 501
spec 2292 8 2293
spec 2276 476 2294
spec 2262 476 2295
mp 518 2296 501
spec 98 476 501
mp 2248 2297 2298
mp 2188 2243 2299
mp 551 2183 2300
mp 541 544 2301
intro 2302
mp 519 531 2303
mp 506 514 2304
= 161 113
imp 2306 95
all 2307
imp 2308 95
imp 2309 95
= 336 8
imp 2311 95
all 2312
imp 2313 95
imp 2314 95
imp 2315 510
spec 451 8 501
spec 2316 20 2317
+ 479 8
+ 476 2319
+ 2320 558
s 2321
+ 2322 0
= 2323 2321
imp 2324 95
all 2325
imp 2326 95
+ 476 478
+ 2328 534
spec 173 2329 501
+ 9 533
+ 2331 596
+ 2332 0
= 2333 2321
imp 2334 95
all 2335
imp 2336 95
= 2323 2332
imp 2338 95
all 2339
imp 2340 95
+ 532 20
+ 476 2342
+ 2343 581
s 2344
+ 2345 0
+ 160 557
+ 2347 545
= 2346 2348
imp 2349 95
all 2350
imp 2351 95
+ 2348 0
= 2353 8
imp 2354 95
all 2355
imp 2356 95
= 2346 8
imp 2358 95
all 2359
imp 2360 95
imp 2357 2361
imp 2352 2362
+ 556 113
+ 476 2364
* 315 476
+ 2365 2366
s 2367
+ 2368 0
= 2369 20
imp 2370 95
all 2371
imp 2372 95
= 2369 8
imp 2374 95
all 2375
imp 2376 95
imp 109 2377
imp 2373 2378
all 2379
+ 185 480
* 9 476
+ 2381 2382
s 2329
spec 126 2384 501
spec 2380 2383 2385
spec 2363 2329 2386
+ 2384 57
= 2388 2383
spec 2339 57 501
+ 2322 57
= 2391 0
s 476
s 2393
+ 479 2394
+ 477 2395
+ 61 2396
= 0 2332
= 2332 0
+ 61 616
+ 422 476
+ 477 2401
+ 54 2402
+ 2400 2403
+ 616 2402
= 2405 2396
+ 623 476
+ 479 2407
+ 627 2408
+ 532 2394
+ 479 2410
= 2409 2411
+ 61 627
+ 54 2408
+ 2413 2414
+ 61 2411
= 2415 2416
imp 2412 2417
imp 1292 2418
+ 638 476
+ 532 2420
+ 642 2421
= 2422 8
+ 61 642
+ 54 2421
+ 2424 2425
= 2426 1302
imp 2423 2427
imp 1292 2428
all 2429
= 1291 20
+ 654 476
+ 556 2432
+ 658 2433
= 2434 8
+ 61 658
+ 54 2433
+ 2436 2437
= 2438 293
imp 2435 2439
imp 2431 2440
all 2441
all 2442
+ 654 1496
+ 2444 113
= 2445 8
+ 61 2444
+ 2447 675
= 2448 293
imp 2446 2449
imp 2431 2450
all 2451
all 2452
all 2453
+ 61 128
+ 2455 675
= 2456 293
imp 433 2457
imp 2431 2458
all 2459
all 2460
all 2461
all 2462
+ 57 315
= 2464 20
+ 2455 437
= 2466 293
imp 433 2467
imp 2465 2468
all 2469
all 2470
all 2471
all 2472
all 2473
spec 447 57 501
spec 2474 1 2475
spec 2463 616 2476
spec 2454 2402 2477
spec 2443 57 2478
spec 2430 2396 2479
spec 2419 0 2480
mp 1292 2481 1337
+ 607 2401
= 2483 2395
+ 626 2407
= 2485 2410
+ 718 2407
+ 720 2487
+ 718 2410
= 2488 2489
imp 2486 2490
imp 787 2491
+ 641 2420
= 2493 8
+ 718 2420
+ 729 2495
= 2496 731
imp 2494 2497
imp 787 2498
all 2499
+ 657 2432
= 2501 8
+ 718 2432
+ 740 2503
= 2504 293
imp 2502 2505
imp 799 2506
all 2507
all 2508
+ 54 1496
+ 2510 807
= 2511 293
imp 1543 2512
imp 799 2513
all 2514
all 2515
all 2516
spec 822 607 823
spec 2517 2401 2518
spec 2509 476 2519
spec 2500 2395 2520
spec 2492 8 2521
mp 787 2522 829
+ 476 476
= 2524 2394
+ 54 476
+ 789 2526
+ 718 2394
= 2527 2528
imp 2525 2529
imp 715 2530
= 2524 8
= 2527 731
imp 2532 2533
imp 715 2534
all 2535
= 2527 293
imp 2532 2537
imp 736 2538
all 2539
all 2540
spec 1580 476 1581
spec 2541 476 2542
spec 2536 2394 2543
spec 2531 20 2544
mp 715 2545 784
= 2524 0
+ 476 57
s 2548
= 2549 185
= 2548 0
s 714
= 2552 185
refl 2552
law 2554
subst 2553 714 476 784 2555
addS 476 1
law 2557
subst 2551 2552 2393 2556 2558
refl 2549
law 2560
subst 2550 2548 2393 2559 2561
addS 476 57
law 2563
subst 2547 2549 2394 2562 2564
mp 2525 2546 2565
mp 2484 2523 2566
mp 2406 2482 2567
= 2382 2403
= 2381 2400
+ 861 627
= 2331 2571
= 596 0
+ 2571 0
= 2332 2574
imp 2573 2575
imp 2572 2576
= 2347 8
= 2348 11
imp 838 2579
imp 2578 2580
all 2581
+ 220 580
= 2583 8
+ 2583 20
= 2585 11
imp 358 2586
imp 2584 2587
all 2588
all 2589
spec 418 2381 501
spec 2590 2382 2591
spec 2582 2400 2592
spec 2577 2403 2593
= 2331 0
+ 61 1181
+ 2596 1754
+ 1181 1753
= 2598 616
+ 1190 1758
= 2600 627
+ 61 1190
+ 2602 1761
= 2603 2413
imp 2601 2604
imp 1292 2605
+ 1202 1766
= 2607 8
+ 61 1202
+ 2609 1769
= 2610 1302
imp 2608 2611
imp 1292 2612
all 2613
+ 1215 1775
= 2615 8
+ 61 1215
+ 2617 1778
= 2618 293
imp 2616 2619
imp 2431 2620
all 2621
all 2622
+ 61 1229
+ 2624 675
= 2625 293
imp 1231 2626
imp 2431 2627
all 2628
all 2629
all 2630
spec 2463 1181 2476
spec 2631 1753 2632
spec 2623 57 2633
spec 2614 616 2634
spec 2606 0 2635
mp 1292 2636 1337
+ 1250 1807
= 2638 720
imp 1660 2639
imp 622 2640
+ 1258 1814
= 2642 648
imp 1667 2643
imp 622 2644
all 2645
+ 1267 1822
= 2647 293
imp 1675 2648
imp 653 2649
all 2650
all 2651
spec 1284 480 1285
spec 2652 1 2653
spec 2646 607 2654
spec 2641 8 2655
mp 622 2656 710
mp 1658 2657 1735
mp 2599 2637 2658
= 185 2596
+ 861 1190
= 9 2661
+ 2661 0
= 2331 2663
imp 1900 2664
imp 2662 2665
= 160 8
= 557 0
= 2347 11
imp 2668 2669
imp 2667 2670
all 2671
= 220 8
+ 220 20
= 2674 11
imp 358 2675
imp 2673 2676
all 2677
all 2678
spec 418 185 501
spec 2679 480 2680
spec 2672 2596 2681
spec 2666 1754 2682
= 9 0
+ 57 8
= 2685 0
+ 61 1459
+ 1182 2687
+ 1181 1459
= 2689 1181
+ 1190 1464
= 2691 1190
+ 61 1464
+ 1195 2693
= 2694 2602
imp 2692 2695
imp 1294 2696
+ 1202 1473
= 2698 8
+ 61 1473
+ 1207 2700
= 2701 1302
imp 2699 2702
imp 1294 2703
all 2704
+ 1215 1484
= 2706 8
+ 61 1484
+ 1220 2708
= 2709 293
imp 2707 2710
imp 1307 2711
all 2712
all 2713
+ 1232 953
= 2715 293
imp 1231 2716
imp 1307 2717
all 2718
all 2719
all 2720
spec 1328 1181 1329
spec 2721 1459 2722
spec 2714 57 2723
spec 2705 1181 2724
spec 2697 0 2725
mp 1294 2726 1335
+ 1180 612
= 2728 1180
+ 1189 624
= 2730 1189
+ 1250 1518
= 2732 1250
imp 2731 2733
imp 622 2734
+ 1201 639
= 2736 8
+ 1258 1526
= 2738 648
imp 2737 2739
imp 622 2740
all 2741
+ 1214 655
= 2743 8
+ 1267 1535
= 2745 293
imp 2744 2746
imp 653 2747
all 2748
all 2749
spec 1284 612 1285
spec 2750 1 2751
spec 2742 1180 2752
spec 2735 8 2753
mp 622 2754 710
+ 1295 788
= 2756 1295
imp 1292 2757
imp 622 2758
= 2756 648
imp 1301 2760
imp 622 2761
all 2762
= 2756 293
imp 1301 2764
imp 653 2765
all 2766
all 2767
+ 1295 675
= 2769 293
imp 1313 2770
imp 653 2771
all 2772
all 2773
all 2774
spec 691 57 704
spec 2775 1 2776
spec 2768 1 2777
spec 2763 57 2778
spec 2759 20 2779
mp 622 2780 710
mp 1292 2781 1337
mp 2729 2755 2782
mp 2690 2727 2783
= 0 2687
= 2685 1345
imp 105 2786
imp 1344 2787
spec 1360 0 1361
spec 1359 1182 2789
spec 2788 2687 2790
mp 1342 2791 1397
+ 861 1464
= 0 2793
= 2793 0
add0 0
law 2796
+ 0 1459
+ 8 1464
= 2799 11
= 1464 0
+ 1 612
+ 1 624
= 2803 5
refl 2802
law 2805
subst 2804 612 1 1036 2806
= 1464 1040
refl 1459
law 2809
subst 2808 615 1 1426 2810
subst 2801 2802 621 2807 2811
subst 2801 621 1 1030 2812
refl 2798
law 2814
subst 2800 1459 1 2813 2815
+ 0 1464
= 2793 2817
spec 62 0 501
refl 2687
law 2820
subst 2818 61 0 2819 2821
subst 2795 2798 2 2816 2822
subst 2795 2 0 2797 2823
subst 2794 2687 0 2824 2821
mp 2785 2792 2825
subst 2686 2688 2596 2784 2826
spec 420 0 501
subst 2684 208 2596 2827 2828
mp 2660 2683 2829
mp 1875 2830 2144
subst 2595 2597 2400 2659 2831
mp 2570 2594 2832
* 476 9
= 1063 0
+ 861 1180
+ 54 2836
* 476 2837
* 476 2836
= 2839 2402
+ 869 1189
* 476 2841
= 2842 2408
+ 54 2841
* 476 2844
= 2845 2414
imp 2843 2846
imp 868 2847
+ 878 1201
* 476 2849
= 2850 8
+ 54 2849
* 476 2852
= 2853 648
imp 2851 2854
imp 868 2855
all 2856
+ 889 1214
* 476 2858
= 2859 8
+ 54 2858
* 476 2861
= 2862 293
imp 2860 2863
imp 888 2864
all 2865
all 2866
spec 906 2836 917
spec 2867 1 2868
spec 2857 2402 2869
spec 2848 0 2870
mp 868 2871 922
* 476 1180
= 2873 2401
* 476 1189
= 2875 2407
+ 61 1189
* 476 2877
= 2878 2487
imp 2876 2879
imp 927 2880
* 476 1201
= 2882 8
+ 61 1201
* 476 2884
= 2885 731
imp 2883 2886
imp 927 2887
all 2888
* 476 1214
= 2890 8
+ 61 1214
* 476 2892
= 2893 293
imp 2891 2894
imp 943 2895
all 2896
all 2897
spec 960 1180 961
spec 2898 476 2899
spec 2889 2401 2900
spec 2881 8 2901
mp 927 2902 966
* 476 1295
= 2904 2526
imp 927 2905
imp 868 2906
= 2904 648
imp 1144 2908
imp 868 2909
all 2910
= 2904 293
imp 1144 2912
imp 888 2913
all 2914
all 2915
spec 906 57 917
spec 2916 1 2917
spec 2911 476 2918
spec 2907 20 2919
mp 868 2920 922
mp 927 2921 966
mp 2874 2903 2922
mp 2840 2872 2923
= 9 2837
= 160 0
= 1063 718
imp 2926 2927
imp 991 2928
= 1064 65
imp 1163 2930
imp 995 2931
all 2932
spec 1005 9 1006
spec 2933 476 2934
spec 2929 2837 2935
mp 991 2936 1011
= 1177 0
+ 1182 863
+ 1181 862
= 2940 2836
+ 1190 870
= 2942 2841
+ 1195 873
= 2944 2844
imp 2943 2945
imp 622 2946
+ 1202 879
= 2948 8
+ 1207 882
= 2950 648
imp 2949 2951
imp 622 2952
all 2953
+ 1215 890
= 2955 8
+ 1220 893
= 2957 293
imp 2956 2958
imp 653 2959
all 2960
all 2961
spec 1239 862 1240
spec 2962 1 2963
spec 2954 2836 2964
spec 2947 0 2965
mp 622 2966 710
+ 1250 930
= 2968 2877
imp 2731 2969
imp 1294 2970
+ 1258 937
= 2972 1302
imp 2737 2973
imp 1294 2974
all 2975
+ 1267 946
= 2977 293
imp 2744 2978
imp 1307 2979
all 2980
all 2981
+ 1277 953
= 2983 293
imp 1276 2984
imp 1307 2985
all 2986
all 2987
all 2988
spec 1328 1180 1329
spec 2989 612 2990
spec 2982 57 2991
spec 2976 1180 2992
spec 2971 8 2993
mp 1294 2994 1335
mp 2729 2995 2782
mp 2941 2967 2996
= 1177 1345
imp 358 2998
imp 1344 2999
= 1178 11
imp 996 3001
imp 1349 3002
all 3003
spec 1360 8 1361
spec 3004 1182 3005
spec 3000 863 3006
mp 1342 3007 1397
mp 990 3008 1059
subst 2938 2939 2837 2997 3009
spec 420 8 501
subst 2926 2685 2837 3010 3011
mp 2925 2937 3012
subst 2835 2838 2403 2924 3013
* 160 0
* 0 160
= 3015 3016
spec 72 9 501
spec 3017 476 3018
subst 2573 2834 2403 3014 3019
mp 2569 2833 3020
subst 2399 2404 2397 2568 3021
refl 2383
law 3023
subst 2398 2383 2397 3022 3024
+ 479 2393
+ 477 3026
+ 61 3027
+ 3028 1182
+ 3027 1181
= 3030 2396
+ 532 2393
+ 479 3032
+ 3033 1190
= 3034 2411
+ 61 3033
+ 3036 1195
= 3037 2416
imp 3035 3038
imp 1292 3039
+ 556 2393
+ 532 3041
+ 3042 1202
= 3043 8
+ 61 3042
+ 3045 1207
= 3046 1302
imp 3044 3047
imp 1292 3048
all 3049
+ 579 2393
+ 556 3051
+ 3052 1215
= 3053 8
+ 61 3052
+ 3055 1220
= 3056 293
imp 3054 3057
imp 2431 3058
all 3059
all 3060
+ 1495 2393
+ 579 3062
+ 3063 113
= 3064 8
+ 61 3063
+ 3066 675
= 3067 293
imp 3065 3068
imp 2431 3069
all 3070
all 3071
all 3072
spec 2463 3027 2476
spec 3073 1181 3074
spec 3061 57 3075
spec 3050 2396 3076
spec 3040 0 3077
mp 1292 3078 1337
+ 3026 1180
= 3080 2395
+ 3032 1189
= 3082 2410
+ 718 3032
+ 3084 1250
= 3085 2489
imp 3083 3086
imp 715 3087
+ 3041 1201
= 3089 8
+ 718 3041
+ 3091 1258
= 3092 731
imp 3090 3093
imp 715 3094
all 3095
+ 3051 1214
= 3097 8
+ 718 3051
+ 3099 1267
= 3100 293
imp 3098 3101
imp 736 3102
all 3103
all 3104
+ 3062 113
= 3106 8
+ 718 3062
+ 3108 675
= 3109 293
imp 3107 3110
imp 736 3111
all 3112
all 3113
all 3114
spec 765 3026 778
spec 3115 1180 3116
spec 3105 476 3117
spec 3096 2395 3118
spec 3088 8 3119
mp 715 3120 784
+ 2393 57
= 3122 2394
+ 718 2393
+ 3124 1295
= 3125 2528
imp 3123 3126
imp 715 3127
= 3122 8
= 3125 731
imp 3129 3130
imp 715 3131
all 3132
= 3125 293
imp 3129 3134
imp 736 3135
all 3136
all 3137
+ 2393 113
= 3139 8
+ 3124 675
= 3141 293
imp 3140 3142
imp 736 3143
all 3144
all 3145
all 3146
spec 765 2393 778
spec 3147 57 3148
spec 3138 476 3149
spec 3133 2394 3150
spec 3128 20 3151
mp 715 3152 784
= 3122 0
+ 2393 1
s 3155
= 3156 185
spec 3 2393 501
refl 3156
law 3159
subst 3157 3155 2393 3158 3160
addS 2393 1
law 3162
subst 3154 3156 2394 3161 3163
mp 3123 3153 3164
mp 3081 3121 3165
mp 3031 3079 3166
= 2384 3028
+ 861 3033
= 2322 3169
+ 3169 0
= 2391 3171
imp 1366 3172
imp 3170 3173
= 2345 8
+ 2345 57
= 3176 11
imp 1366 3177
imp 3175 3178
all 3179
= 2368 8
+ 2368 20
= 3182 11
imp 358 3183
imp 3181 3184
all 3185
all 3186
spec 418 2384 501
spec 3187 57 3188
spec 3180 3028 3189
spec 3174 1182 3190
= 2322 0
+ 57 2329
+ 57 2321
= 3194 0
+ 61 608
+ 1182 3196
+ 1181 608
= 3198 3027
+ 1190 629
= 3200 3033
+ 61 629
+ 1195 3202
= 3203 3036
imp 3201 3204
imp 1294 3205
+ 1202 1472
= 3207 8
+ 61 1472
+ 1207 3209
= 3210 1302
imp 3208 3211
imp 1294 3212
all 3213
+ 1215 1483
= 3215 8
+ 61 1483
+ 1220 3217
= 3218 293
imp 3216 3219
imp 1307 3220
all 3221
all 3222
spec 2721 608 2722
spec 3223 57 3224
spec 3214 3027 3225
spec 3206 0 3226
mp 1294 3227 1335
+ 1180 607
= 3229 3026
+ 1189 626
= 3231 3032
+ 1250 722
= 3233 3084
imp 3232 3234
imp 787 3235
+ 1201 641
= 3237 8
+ 1258 1525
= 3239 731
imp 3238 3240
imp 787 3241
all 3242
+ 1214 657
= 3244 8
+ 1267 1534
= 3246 293
imp 3245 3247
imp 799 3248
all 3249
all 3250
spec 1689 607 1690
spec 3251 476 3252
spec 3243 3026 3253
spec 3236 8 3254
mp 787 3255 829
+ 57 476
= 3257 2393
+ 1295 789
= 3259 3124
imp 3258 3260
imp 787 3261
= 3257 8
= 3259 731
imp 3263 3264
imp 787 3265
all 3266
= 3259 293
imp 3263 3268
imp 799 3269
all 3270
all 3271
spec 1719 476 1720
spec 3272 476 3273
spec 3267 2393 3274
spec 3262 20 3275
mp 787 3276 829
= 3257 0
+ 0 57
= 208 3279
spec 18 57 501
spec 3280 476 3281
subst 3278 2548 2393 2559 3282
mp 3258 3277 3283
mp 3230 3256 3284
mp 3199 3228 3285
= 2329 3196
= 2321 0
= 3194 1345
imp 3288 3289
imp 1344 3290
= 2344 0
+ 57 2344
= 3293 11
imp 3292 3294
imp 1349 3295
all 3296
spec 1360 2329 1361
spec 3297 1182 3298
spec 3291 3196 3299
mp 1342 3300 1397
+ 61 2402
+ 3302 1903
+ 2402 1902
= 3304 608
+ 2408 1908
= 3306 629
+ 61 2408
+ 3308 1911
= 3309 3202
imp 3307 3310
imp 1292 3311
+ 2421 1917
= 3313 8
+ 61 2421
+ 3315 1920
= 3316 1302
imp 3314 3317
imp 1292 3318
all 3319
+ 2433 1927
= 3321 8
+ 61 2433
+ 3323 1930
= 3324 293
imp 3322 3325
imp 2431 3326
all 3327
all 3328
+ 669 476
+ 579 3330
+ 3331 113
= 3332 8
+ 61 3331
+ 3334 675
= 3335 293
imp 3333 3336
imp 2431 3337
all 3338
all 3339
all 3340
spec 2463 2402 2476
spec 3341 1902 3342
spec 3329 57 3343
spec 3320 608 3344
spec 3312 0 3345
mp 1292 3346 1337
+ 2401 1901
= 3348 607
+ 2407 1907
= 3350 626
+ 2487 1959
= 3352 722
imp 3351 3353
imp 715 3354
+ 2420 1916
= 3356 8
+ 2495 1966
= 3358 731
imp 3357 3359
imp 715 3360
all 3361
+ 2432 1926
= 3363 8
+ 2503 1974
= 3365 293
imp 3364 3366
imp 736 3367
all 3368
all 3369
+ 3330 113
= 3371 8
+ 718 3330
+ 3373 675
= 3374 293
imp 3372 3375
imp 736 3376
all 3377
all 3378
all 3379
spec 765 2401 778
spec 3380 1901 3381
spec 3370 476 3382
spec 3362 607 3383
spec 3355 8 3384
mp 715 3385 784
+ 2526 1997
= 3387 789
imp 715 3388
imp 787 3389
= 3387 731
imp 1562 3391
imp 787 3392
all 3393
= 3387 293
imp 1562 3395
imp 799 3396
all 3397
all 3398
+ 2526 807
= 3400 293
imp 1573 3401
imp 799 3402
all 3403
all 3404
all 3405
spec 822 476 823
spec 3406 1 3407
spec 3399 476 3408
spec 3394 476 3409
spec 3390 20 3410
mp 787 3411 829
mp 715 3412 784
mp 3349 3386 3413
mp 3305 3347 3414
= 534 1903
= 2328 3302
+ 861 2408
= 2320 3418
+ 3418 0
= 2321 3420
imp 1884 3421
imp 3419 3422
= 2343 8
= 581 0
= 2344 11
imp 3425 3426
imp 3424 3427
all 3428
= 2365 8
+ 2365 20
= 3431 11
imp 358 3432
imp 3430 3433
all 3434
all 3435
spec 418 2328 501
spec 3436 534 3437
spec 3429 3302 3438
spec 3423 1903 3439
= 2320 0
+ 615 2401
+ 54 3442
+ 61 613
+ 3443 3444
+ 3442 613
= 3446 2402
+ 422 2407
+ 3448 625
= 3449 2408
+ 54 3448
+ 61 625
+ 3451 3452
= 3453 3308
imp 3450 3454
imp 1294 3455
+ 623 2420
+ 3457 640
= 3458 8
+ 54 3457
+ 61 640
+ 3460 3461
= 3462 1302
imp 3459 3463
imp 1294 3464
all 3465
+ 638 2432
+ 3467 656
= 3468 8
+ 54 3467
+ 61 656
+ 3470 3471
= 3472 293
imp 3469 3473
imp 1307 3474
all 3475
all 3476
+ 654 3330
+ 3478 113
= 3479 8
+ 54 3478
+ 3481 953
= 3482 293
imp 3480 3483
imp 1307 3484
all 3485
all 3486
all 3487
spec 1328 3442 1329
spec 3488 613 3489
spec 3477 57 3490
spec 3466 2402 3491
spec 3456 0 3492
mp 1294 3493 1335
+ 2401 612
= 3495 2401
+ 2407 624
= 3497 2407
+ 54 2407
+ 3499 719
= 3500 2487
imp 3498 3501
imp 787 3502
+ 2420 639
= 3504 8
+ 54 2420
+ 3506 728
= 3507 731
imp 3505 3508
imp 787 3509
all 3510
+ 2432 655
= 3512 8
+ 54 2432
+ 3514 739
= 3515 293
imp 3513 3516
imp 799 3517
all 3518
all 3519
+ 54 3330
+ 3521 807
= 3522 293
imp 3372 3523
imp 799 3524
all 3525
all 3526
all 3527
spec 822 2401 823
spec 3528 612 3529
spec 3520 476 3530
spec 3511 2401 3531
spec 3503 8 3532
mp 787 3533 829
+ 2526 788
= 3535 2526
imp 715 3536
imp 622 3537
= 3535 648
imp 1562 3539
imp 622 3540
all 3541
= 3535 293
imp 1562 3543
imp 653 3544
all 3545
all 3546
+ 2526 675
= 3548 293
imp 1573 3549
imp 653 3550
all 3551
all 3552
all 3553
spec 691 476 704
spec 3554 1 3555
spec 3547 1 3556
spec 3542 476 3557
spec 3538 20 3558
mp 622 3559 710
mp 715 3560 784
mp 3496 3534 3561
mp 3447 3494 3562
= 478 3444
= 476 3443
+ 615 3448
= 476 3566
= 2319 0
+ 3566 0
= 2320 3569
imp 3568 3570
imp 3567 3571
= 2342 0
= 2343 11
imp 3573 3574
imp 995 3575
all 3576
+ 476 20
= 3578 11
imp 358 3579
imp 995 3580
all 3581
all 3582
spec 418 476 501
spec 3583 478 3584
spec 3577 3443 3585
spec 3572 3444 3586
= 476 3442
= 476 0
= 476 1367
imp 3589 3590
spec 426 476 1370
spec 3591 3442 3592
= 476 2401
= 476 423
imp 3589 3595
spec 1379 476 1380
spec 3596 2401 3597
= 476 1376
imp 3589 3599
spec 1389 476 1390
spec 3600 476 3601
mp 991 3602 1011
mp 3594 3598 3603
mp 3588 3593 3604
mp 3565 3587 3605
+ 614 2687
+ 613 1459
= 3608 613
+ 625 1464
= 3610 625
+ 631 2693
= 3612 3452
imp 3611 3613
imp 1294 3614
+ 640 1473
= 3616 8
+ 645 2700
= 3618 1302
imp 3617 3619
imp 1294 3620
all 3621
+ 656 1484
= 3623 8
+ 661 2708
= 3625 293
imp 3624 3626
imp 1307 3627
all 3628
all 3629
+ 674 953
= 3631 293
imp 673 3632
imp 1307 3633
all 3634
all 3635
all 3636
spec 1328 613 1329
spec 3637 1459 3638
spec 3630 57 3639
spec 3622 613 3640
spec 3615 0 3641
mp 1294 3642 1335
+ 612 612
= 3644 612
+ 624 624
= 3646 624
+ 719 1518
= 3648 719
imp 3647 3649
imp 715 3650
+ 639 639
= 3652 8
+ 728 1526
= 3654 731
imp 3653 3655
imp 715 3656
all 3657
+ 655 655
= 3659 8
+ 739 1535
= 3661 293
imp 3660 3662
imp 736 3663
all 3664
all 3665
spec 756 612 779
spec 3666 476 3667
spec 3658 612 3668
spec 3651 8 3669
mp 715 3670 784
+ 788 788
= 3672 788
imp 622 3673
imp 622 3674
= 621 8
= 3672 648
imp 3676 3677
imp 622 3678
all 3679
= 3672 293
imp 3676 3681
imp 653 3682
all 3683
all 3684
+ 788 675
= 3686 293
imp 806 3687
imp 653 3688
all 3689
all 3690
all 3691
spec 691 1 704
spec 3692 1 3693
spec 3685 1 3694
spec 3680 1 3695
spec 3675 20 3696
mp 622 3697 710
mp 622 3698 710
mp 3645 3671 3699
mp 3609 3643 3700
= 2319 839
imp 105 3702
imp 837 3703
= 2342 11
imp 358 3705
imp 843 3706
all 3707
spec 855 0 856
spec 3708 614 3709
spec 3704 2687 3710
mp 835 3711 1061
mp 2785 3712 2825
subst 3568 3607 3444 3701 3713
mp 3564 3606 3714
subst 3441 3445 3302 3563 3715
mp 3417 3440 3716
* 0 113
= 264 3718
spec 72 20 501
spec 3719 476 3720
subst 1884 479 1903 2141 3721
mp 3416 3717 3722
subst 3288 3303 3196 3415 3723
mp 3287 3301 3724
subst 3195 3197 3028 3286 3725
spec 420 2329 501
subst 3192 3193 3028 3726 3727
mp 3168 3191 3728
mp 1342 3729 1397
subst 2392 3029 2397 3167 3730
subst 2392 2397 2383 3025 3731
mp 2389 2390 3732
intro 3733
mp 2341 2387 3734
+ 596 0
= 3736 558
imp 3737 95
all 3738
imp 3739 95
+ 2331 0
= 3741 2320
imp 3742 95
all 3743
imp 3744 95
+ 2347 0
= 3746 2343
imp 3747 95
all 3748
imp 3749 95
= 2184 8
imp 3751 95
all 3752
imp 3753 95
+ 2343 8
= 2353 3755
imp 3756 95
all 3757
imp 3758 95
imp 3754 3759
imp 3750 3760
+ 2583 0
= 3762 2365
imp 3763 95
all 3764
imp 3765 95
+ 2585 0
+ 2365 8
= 3767 3768
imp 3769 95
all 3770
imp 3771 95
imp 109 3772
imp 3766 3773
all 3774
+ 313 1785
+ 3776 0
= 3777 113
imp 3778 95
all 3779
imp 3780 95
+ 3776 20
+ 3782 0
= 3783 136
imp 3784 95
all 3785
imp 3786 95
imp 109 3787
imp 3781 3788
all 3789
all 3790
spec 145 2381 501
spec 3791 2328 3792
spec 3775 2382 3793
spec 3761 534 3794
+ 533 0
= 3796 2319
imp 3797 95
all 3798
imp 3799 95
= 161 476
imp 3801 95
all 3802
imp 3803 95
+ 557 0
= 3805 8
imp 3806 95
all 3807
imp 3808 95
+ 476 8
= 3746 3810
imp 3811 95
all 3812
imp 3813 95
imp 3809 3814
imp 3804 3815
= 336 476
imp 3817 95
all 3818
imp 3819 95
+ 2674 0
= 3821 3810
imp 3822 95
all 3823
imp 3824 95
imp 109 3825
imp 3820 3826
all 3827
+ 313 20
+ 3829 0
= 3830 136
imp 3831 95
all 3832
imp 3833 95
imp 109 3834
imp 2252 3835
all 3836
all 3837
spec 145 185 501
spec 3838 476 3839
spec 3828 480 3840
spec 3816 478 3841
mp 494 3842 501
= 480 478
imp 1900 3809
spec 111 480 501
spec 3845 478 3846
= 0 2319
refl 478
law 3849
subst 3848 478 480 501 3850
mp 3844 3847 3851
mp 3800 3843 3852
mp 3745 3795 3853
= 336 128
imp 3855 95
all 3856
imp 3857 95
= 2184 351
imp 3859 95
all 3860
imp 3861 95
imp 2256 3862
imp 3858 3863
= 314 315
imp 3865 95
all 3866
imp 3867 95
* 313 20
+ 3869 0
* 315 8
= 3870 3871
imp 3872 95
all 3873
imp 3874 95
imp 109 3875
imp 3868 3876
all 3877
= 2263 113
imp 3879 95
all 3880
imp 3881 95
= 2269 149
imp 3883 95
all 3884
imp 3885 95
imp 109 3886
imp 3882 3887
all 3888
all 3889
spec 158 9 501
spec 3890 20 3891
spec 3878 476 3892
spec 3864 476 3893
mp 2309 3894 501
mp 2248 3895 2298
mp 3740 3854 3896
mp 2337 3735 3897
mp 2327 2330 3898
intro 3899
mp 2310 2318 3900
mp 118 2305 3901
intro 3902
mp 481 501 501
intro 3904
intro 3905
mp 495 501 3906
intro 3907
dne 3908
mp 481 3903 3909
intro 3910
mp 494 501 501
intro 3912
intro 3913
mp 495 501 3914
intro 3915
dne 3916
mp 494 3911 3917
mp 502 501 3918
intro 3919
gen 3920
mp 498 501 3921
intro 3922
dne 3923
intro 3924
= 2244 1
imp 3926 95
all 3927
imp 3928 95
imp 3929 95
imp 2256 95
imp 3931 494
spec 311 476 501
spec 3932 1 3933
= 208 1
imp 3935 95
all 3936
imp 3937 95
spec 173 1 501
imp 2256 212
imp 490 3940
imp 109 212
imp 288 3942
all 3943
spec 126 57 501
spec 3944 476 3945
spec 3941 1 3946
spec 488 57 501
+ 615 476
+ 54 3949
= 0 476
= 476 3949
spec 3591 3949 3592
spec 3596 476 3597
mp 991 3954 1011
mp 3952 3953 3955
subst 3951 476 3950 3956 1011
+ 615 57
+ 54 3958
+ 3959 3959
+ 3958 3958
= 3961 3949
+ 1180 1180
= 3963 2401
+ 54 1180
+ 3965 3965
+ 54 2401
= 3966 3967
imp 3964 3968
imp 622 3969
+ 1189 1189
= 3971 8
+ 1250 1250
= 3973 648
imp 3972 3974
imp 622 3975
all 3976
+ 1201 1201
= 3978 8
+ 1258 1258
= 3980 293
imp 3979 3981
imp 653 3982
all 3983
all 3984
+ 1214 113
= 3986 8
+ 1267 675
= 3988 293
imp 3987 3989
imp 653 3990
all 3991
all 3992
all 3993
spec 691 3958 704
spec 3994 3958 3995
spec 3985 1 3996
spec 3977 3949 3997
spec 3970 0 3998
mp 622 3999 710
+ 1295 1295
= 4001 2526
imp 1697 4002
imp 622 4003
= 4001 648
imp 1703 4005
imp 622 4006
all 4007
= 4001 293
imp 1703 4009
imp 653 4010
all 4011
all 4012
spec 2775 57 2776
spec 4013 1 4014
spec 4008 476 4015
spec 4004 8 4016
mp 622 4017 710
mp 1697 4018 1734
mp 3962 4000 4019
= 57 3959
+ 1181 0
= 1696 4022
imp 1366 4023
imp 1365 4024
= 1696 11
imp 1366 4026
imp 1349 4027
all 4028
spec 1360 57 1361
spec 4029 3959 4030
spec 4025 3959 4031
= 1291 0
+ 615 1
+ 54 4034
+ 3959 4035
+ 3958 4034
= 4037 3958
+ 54 612
+ 3965 4039
= 4040 3965
imp 2729 4041
imp 622 4042
= 2730 8
= 2732 648
imp 4044 4045
imp 622 4046
all 4047
= 2738 293
imp 2737 4049
imp 653 4050
all 4051
all 4052
spec 3994 4034 3995
spec 4053 1 4054
spec 4048 3958 4055
spec 4043 0 4056
mp 622 4057 710
spec 2759 8 2779
mp 622 4059 710
mp 1292 4060 1337
mp 4038 4058 4061
= 1 4035
= 1291 4022
imp 1594 4064
imp 1365 4065
= 1291 11
imp 1594 4067
imp 1349 4068
all 4069
spec 1360 1 1361
spec 4070 3959 4071
spec 4066 4035 4072
= 57 3958
spec 1369 3958 1371
spec 1375 57 1381
mp 1383 4076 1394
mp 4074 4075 4077
mp 4021 4073 4078
= 1 4034
spec 2160 4034 2161
spec 2165 1 2166
mp 2168 4082 2174
mp 4080 4081 4083
mp 4063 4079 4084
subst 4033 4036 3959 4062 4085
spec 420 1 501
subst 1366 1291 3959 4086 4087
mp 4021 4032 4088
mp 4021 4089 4078
subst 1726 3960 3950 4020 4090
subst 1726 3950 476 3957 4091
mp 1697 3948 4092
intro 4093
mp 490 3947 4094
mp 3929 4095 501
mp 3938 3939 4096
intro 4097
mp 3930 3934 4098
mp 490 501 4099
mp 499 3925 4100
intro 4101
imp 500 95
imp 486 4103
mp 500 501 501
intro 4105
intro 4106
mp 4104 501 4107
intro 4108
dne 4109
mp 500 4102 4110
intro 4111
mp 486 501 501
intro 4113
intro 4114
mp 4104 501 4115
intro 4116
dne 4117
mp 486 4112 4118
intro 4119
imp 4104 95
= 478 533
imp 4122 95
imp 494 4123
imp 4124 95
imp 4125 95
all 4126
imp 4127 95
imp 490 4128
imp 4129 95
imp 486 4130
imp 4131 95
all 4123
imp 4133 95
imp 4132 4134
= 243 557
imp 4136 95
imp 242 4137
imp 4138 95
imp 4139 95
all 4140
imp 4141 95
imp 288 4142
imp 4143 95
imp 401 4144
imp 4145 95
all 4137
imp 4147 95
imp 4146 4148
all 4149
+ 477 57
spec 410 4151 501
spec 4150 476 4152
spec 4135 0 4153
mp 4121 4154 501
mp 484 4120 4155
intro 4156
gen 4157
gen 4158
intro 4159
+ 3871 128
* 429 4161
= 4162 0
* 460 0
+ 4164 462
* 429 315
* 4166 8
* 429 128
+ 4167 4168
= 4169 0
+ 76 462
+ 149 4168
+ 149 0
= 4172 4173
refl 4171
law 4175
subst 4174 462 8 501 4176
+ 70 4168
= 4169 4178
refl 4165
law 4180
subst 4179 460 20 501 4181
subst 4170 4171 293 4177 4182
* 128 315
* 0 4184
* 113 315
+ 4185 4186
= 0 4169
+ 4185 462
* 315 429
* 8 4190
+ 4191 4168
+ 4191 0
= 4192 4193
* 0 429
= 434 4195
spec 72 315 501
spec 4196 113 4197
refl 4189
law 4199
subst 4194 462 4186 4198 4200
+ 0 4168
= 4169 4202
= 4167 0
* 4184 0
* 4190 8
= 4206 0
* 0 315
* 128 4208
* 8 429
* 315 4210
= 4211 0
* 0 128
* 4213 315
* 8 315
* 4215 0
* 8 436
= 4216 4217
spec 92 0 501
spec 91 128 4219
spec 4218 315 4220
* 464 315
* 3871 429
= 4223 4195
= 436 4208
spec 72 128 501
spec 4225 0 4226
refl 4222
law 4228
subst 4224 464 4213 4227 4229
= 0 4223
* 3871 0
* 315 65
= 4232 4233
* 429 8
* 4235 0
* 429 65
= 4236 4237
all 4238
spec 92 128 501
spec 4239 0 4240
spec 4234 315 4241
subst 4231 4222 4209 4242 4229
subst 4212 4222 4214 4230 4243
subst 4212 4214 4185 4221 4244
* 128 436
* 315 4235
= 4247 436
spec 4196 0 4197
refl 4246
law 4250
subst 4248 436 4208 4249 4251
* 4190 0
* 315 434
= 4253 4254
spec 4239 315 4240
spec 4255 0 4256
subst 4207 4246 4209 4252 4257
subst 4207 4209 4185 4245 4258
= 4167 70
spec 4196 128 4197
refl 4164
law 4262
subst 4260 460 4184 4261 4263
subst 4204 4205 4185 4259 4264
subst 4203 4164 4185 4265 4181
subst 4170 4189 4187 4201 4266
subst 4188 4165 4187 4267 4181
+ 4213 113
* 315 4269
+ 4215 128
* 429 4271
= 4272 0
* 315 4213
+ 4274 462
* 429 4215
+ 4276 4168
= 4277 0
= 4277 4202
= 4276 0
* 0 460
* 8 4166
= 4282 65
refl 4281
law 4284
subst 4283 460 4184 4261 4285
* 4208 128
* 4210 0
* 8 434
= 4288 4289
spec 91 315 4219
spec 4290 128 4291
* 436 128
* 4235 315
= 4294 4208
refl 4293
law 4296
subst 4295 436 4208 4249 4297
= 0 4294
v n7
* 4300 8
* 4301 0
* 4300 65
= 4302 4303
all 4304
spec 92 315 501
spec 4305 0 4306
spec 4238 128 4307
subst 4299 4293 4274 4308 4297
subst 4280 4293 4287 4298 4309
subst 4280 4287 4281 4292 4310
subst 4280 4281 4185 4286 4311
refl 4275
law 4313
subst 4279 4274 4185 4312 4314
subst 4278 4189 4187 4201 4315
+ 4215 0
* 429 4317
+ 4276 434
= 4318 4319
* 4300 11
* 4300 0
+ 4301 4322
= 4321 4323
all 4324
spec 80 315 501
spec 4325 4213 4326
spec 4320 113 4327
subst 4273 4275 4187 4316 4328
= 4162 434
+ 0 128
= 4161 4331
refl 465
law 4333
subst 4332 464 4213 4227 4334
refl 466
law 4336
subst 4330 465 4269 4335 4337
subst 4163 4270 4187 4329 4338
subst 4163 4187 4165 4268 4339
subst 4163 4165 293 4183 4340
intro 4341
intro 4342
gen 4343
gen 4344
gen 4345
gen 4346
gen 4347
gen 4348
mp 475 4160 4349
intro 4350
= 341 0
* 8 20
* 20 113
= 4354 76
refl 4353
law 4356
subst 4355 20 0 501 4357
= 341 3718
refl 375
law 4360
subst 4359 113 8 501 4361
subst 4352 4353 65 4358 4362
intro 4363
intro 4364
gen 4365
gen 4366
gen 4367
gen 4368
mp 459 4351 4369
intro 4370
imp 196 95
spec 311 0 501
spec 310 8 4373
mp 4372 4374 501
mp 178 501 4375
intro 4376
dne 4377
intro 4378
gen 4379
gen 4380
mp 452 4371 4381
intro 4382
+ 4301 315
+ 4235 128
+ 4384 4385
= 4386 0
* 430 0
+ 4388 432
+ 4300 429
* 4390 8
+ 315 128
+ 4391 4392
= 4393 0
+ 76 432
+ 149 4392
= 4396 4173
refl 4395
law 4398
subst 4397 432 8 501 4399
+ 70 4392
= 4393 4401
refl 4389
law 4403
subst 4402 430 20 501 4404
subst 4394 4395 293 4400 4405
+ 113 128
+ 4195 4407
+ 4208 4408
= 0 4393
+ 4208 4195
+ 4411 4407
* 8 4300
+ 4210 4413
+ 4414 0
+ 4413 0
+ 4210 4416
= 4415 4417
* 20 4300
+ 4419 8
+ 4420 0
+ 4419 11
= 4421 4422
all 4423
spec 26 4208 501
spec 4424 4195 4425
spec 4418 4407 4426
+ 4411 432
+ 4414 4392
= 4429 4415
+ 315 0
+ 0 315
= 4431 4432
spec 18 128 501
spec 4433 113 4434
refl 4428
law 4436
subst 4430 432 4407 4435 4437
+ 0 4392
= 4393 4439
= 4391 0
+ 315 429
* 4442 0
+ 429 4300
* 4444 8
= 4445 0
+ 436 434
+ 4235 4301
= 4448 0
+ 4208 434
+ 4210 4301
+ 4210 0
= 4451 4452
* 0 4300
= 4322 4454
spec 72 429 501
spec 4455 0 4456
refl 4450
law 4458
subst 4453 434 4195 4457 4459
+ 0 4301
= 4448 4461
refl 4447
law 4463
subst 4462 436 4208 4249 4464
subst 4449 4450 4411 4460 4465
* 4444 0
+ 434 4322
= 4467 4468
+ 4300 8
* 4470 0
+ 4322 65
= 4471 4472
all 4473
spec 86 315 501
spec 4474 429 4475
spec 4469 0 4476
subst 4446 4447 4411 4466 4477
= 4391 70
+ 4300 0
+ 0 4300
= 4480 4481
spec 18 429 501
spec 4482 315 4483
refl 4388
law 4485
subst 4479 430 4442 4484 4486
subst 4441 4443 4411 4478 4487
subst 4440 4388 4411 4488 4404
subst 4394 4428 4412 4438 4489
subst 4394 4412 4409 4427 4490
subst 4410 4389 4409 4491 4404
+ 4195 128
+ 4208 113
+ 4493 4494
+ 4413 315
+ 4210 128
+ 4496 4497
= 4498 0
+ 4208 4407
+ 4195 4500
+ 4413 4452
= 4502 4417
v n8
* 20 4504
+ 4505 11
+ 4505 0
+ 8 4507
= 4506 4508
all 4509
spec 37 4195 501
spec 4510 4208 4511
spec 4503 4407 4512
+ 128 4494
+ 4195 4514
+ 315 4497
+ 4413 4516
= 4517 4416
= 4516 0
+ 4208 432
+ 4210 4392
= 4521 4452
refl 4520
law 4523
subst 4522 432 4407 4435 4524
+ 315 4452
+ 4210 4431
= 4526 4527
+ 429 11
+ 429 0
+ 8 4530
= 4529 4531
all 4532
spec 37 128 501
spec 4533 4208 4534
spec 4528 113 4535
subst 4519 4520 4500 4525 4536
refl 4515
law 4538
subst 4518 4514 4500 4537 4539
+ 4496 0
+ 4413 4431
= 4541 4542
+ 4505 8
+ 4544 0
= 4545 4506
all 4546
spec 26 4195 501
spec 4547 128 4548
spec 4543 4494 4549
subst 4499 4515 4501 4540 4550
subst 4499 4501 4409 4513 4551
+ 4493 437
+ 4496 4385
= 4554 4541
= 4385 4331
refl 437
law 4557
subst 4556 436 4208 4249 4558
refl 4553
law 4560
subst 4555 437 4494 4559 4561
+ 0 4385
= 4386 4563
= 4384 4432
refl 435
law 4566
subst 4565 434 4195 4457 4567
refl 438
law 4569
subst 4564 435 4493 4568 4570
subst 4387 4553 4495 4562 4571
subst 4387 4495 4409 4552 4572
subst 4387 4409 4389 4492 4573
subst 4387 4389 293 4406 4574
intro 4575
intro 4576
gen 4577
gen 4578
gen 4579
gen 4580
gen 4581
gen 4582
gen 4583
mp 448 4383 4584
intro 4585
+ 623 8
= 0 4587
= 4587 0
spec 6 0 501
= 4587 16
refl 423
law 4592
subst 4591 422 1 1032 4593
subst 4589 5 0 4590 4594
subst 4588 423 0 4595 4593
subst 358 0 423 4596 501
intro 4597
gen 4598
gen 4599
gen 4600
mp 428 4586 4601
intro 4602
spec 18 0 501
spec 17 57 4604
+ 8 57
= 0 4606
= 4606 0
s 2
s 1022
= 4610 185
refl 4609
law 4612
subst 4611 2 0 2797 4613
addS 0 1
law 4615
subst 4608 4609 185 4614 4616
refl 3279
law 4618
subst 4607 3279 185 4617 4619
subst 2684 3279 208 4605 4620
gen 4621
mp 421 4603 4622
intro 4623
= 432 0
+ 8 20
+ 20 113
= 4627 28
refl 4626
law 4629
subst 4628 20 0 501 4630
+ 0 113
= 432 4632
refl 412
law 4634
subst 4633 113 8 501 4635
subst 4625 4626 11 4631 4636
intro 4637
intro 4638
gen 4639
gen 4640
gen 4641
gen 4642
mp 419 4624 4643
intro 4644
imp 276 95
all 4646
= 0 128
imp 282 4648
= 293 315
imp 4650 95
all 4651
imp 4652 95
imp 4653 95
imp 292 4654
imp 4655 95
imp 288 4656
imp 4657 95
imp 4649 4658
imp 4659 95
imp 4660 95
all 4661
imp 4662 95
spec 308 20 501
spec 4663 8 4664
all 378
imp 4666 95
spec 378 0 501
= 113 1
imp 4669 257
= 208 128
imp 4671 95
all 4672
imp 4673 95
+ 341 0
= 4675 315
imp 4676 95
imp 350 4677
imp 4678 95
imp 4679 95
all 4680
imp 4681 95
imp 4674 4682
imp 4683 95
imp 4670 4684
imp 4685 95
imp 4669 4648
+ 464 8
= 4688 315
imp 4689 95
all 4690
imp 4691 95
imp 4692 95
imp 374 4693
imp 4694 95
imp 4674 4695
imp 4696 95
imp 4687 4697
imp 4698 95
imp 4699 377
imp 4686 4700
= 128 1
imp 4702 282
= 208 315
imp 4704 95
all 4705
imp 4706 95
= 10 429
imp 4708 95
all 4709
imp 4710 95
* 315 20
+ 4712 0
= 4713 429
imp 4714 95
imp 4711 4715
imp 4716 95
imp 4717 95
all 4718
imp 4719 95
imp 4707 4720
imp 4721 95
imp 4703 4722
imp 4723 95
= 0 315
imp 4702 4725
+ 436 8
= 4727 429
imp 4728 95
all 4729
imp 4730 95
imp 4731 95
imp 350 4732
imp 4733 95
imp 4707 4734
imp 4735 95
imp 4726 4736
imp 4737 95
imp 4738 353
imp 4724 4739
all 4740
= 376 4300
imp 4742 95
imp 374 4743
imp 4744 95
imp 4745 95
all 4746
imp 4747 95
imp 263 4748
imp 4749 95
imp 370 4750
imp 4751 95
= 0 429
imp 257 4753
= 265 4300
imp 4755 95
all 4756
imp 4757 95
imp 4758 95
imp 242 4759
imp 4760 95
imp 263 4761
imp 4762 95
imp 4754 4763
imp 4764 95
= 243 429
imp 4765 4766
imp 4752 4767
all 4768
all 4769
spec 399 113 501
spec 4770 20 4771
spec 4741 8 4772
spec 4701 0 4773
mp 387 4774 501
mp 276 4775 501
mp 244 4668 4776
intro 4777
mp 4667 501 4778
intro 4779
gen 4780
mp 4647 4665 4781
intro 4782
dne 4783
intro 4784
gen 4785
gen 4786
gen 4787
mp 411 4645 4788
intro 4789
imp 257 95
imp 4699 380
imp 4686 4792
imp 4674 4793
imp 4738 356
imp 4724 4795
imp 4707 4796
all 4797
imp 4766 95
imp 242 4799
imp 4800 95
imp 4765 4801
imp 4752 4802
imp 263 4803
all 4804
all 4805
spec 393 113 501
spec 4806 20 4807
spec 4798 8 4808
spec 4794 0 4809
= 1 20
imp 4811 95
= 5 113
imp 4813 95
all 4814
imp 4815 95
imp 1594 95
imp 4817 212
imp 103 4818
spec 202 1 501
spec 4819 20 4820
spec 103 20 501
mp 4816 4821 4822
subst 183 1 20 501 2174
mp 257 501 4824
intro 4825
mp 4812 4823 4826
mp 263 4810 4827
mp 387 4828 501
mp 276 4829 501
mp 244 501 501
intro 4831
intro 4832
mp 246 4830 4833
intro 4834
dne 4835
mp 244 501 4836
intro 4837
+ 375 8
= 4839 0
mp 259 501 501
intro 4841
intro 4842
mp 275 501 4843
intro 4844
dne 4845
mp 257 4846 501
= 4839 16
= 375 0
= 375 2146
refl 75
law 4851
subst 4850 20 1 501 4852
subst 4849 615 1 1426 4853
refl 243
law 4855
subst 4848 75 1 4854 4856
subst 4840 5 0 4590 4857
subst 4840 0 113 4847 4858
mp 244 501 4859
intro 4860
mp 4791 4838 4861
intro 4862
dne 4863
intro 4864
intro 4865
gen 4866
gen 4867
gen 4868
gen 4869
mp 400 4790 4870
intro 4871
mp 384 501 501
intro 4873
intro 4874
mp 386 501 4875
intro 4876
dne 4877
mp 263 4878 501
= 161 128
imp 4880 95
all 4881
imp 4882 95
= 4839 128
imp 4884 95
imp 4883 4885
imp 4886 95
+ 464 20
= 4888 315
imp 4889 95
all 4890
imp 4891 95
imp 4892 95
imp 4883 4893
imp 4894 95
imp 340 4890
imp 4896 95
+ 460 0
= 4898 429
imp 4899 95
imp 4711 4900
imp 4901 95
imp 502 95
imp 996 4903
= 161 315
imp 4905 95
all 4906
imp 4907 95
+ 341 8
= 4909 315
imp 4910 95
imp 4908 4911
imp 4912 95
= 336 429
imp 4914 95
all 4915
imp 4916 95
+ 460 20
= 4918 429
imp 4919 95
imp 4917 4920
imp 4921 95
+ 3871 0
= 4923 429
imp 4924 95
imp 4711 4925
imp 4926 95
= 128 8
imp 4928 359
imp 4929 95
imp 4927 4930
imp 4922 4931
= 314 4300
imp 4933 95
all 4934
imp 4935 95
+ 4166 113
= 4937 4300
imp 4938 95
imp 4936 4939
imp 4940 95
= 10 4300
imp 4942 95
all 4943
imp 4944 95
+ 4235 0
= 4946 4300
imp 4947 95
imp 4945 4948
imp 4949 95
= 315 8
imp 996 95
imp 4951 4952
imp 4953 95
imp 4950 4954
imp 4941 4955
all 4956
= 336 4504
imp 4958 95
all 4959
imp 4960 95
* 4300 429
+ 4962 20
= 4963 4504
imp 4964 95
imp 4961 4965
imp 4966 95
= 10 4504
imp 4968 95
all 4969
imp 4970 95
+ 4301 0
= 4972 4504
imp 4973 95
imp 4971 4974
imp 4975 95
= 429 8
imp 4977 359
imp 4978 95
imp 4976 4979
imp 4967 4980
all 4981
all 4982
v n9
= 336 4984
imp 4985 95
all 4986
imp 4987 95
* 4504 113
+ 4989 20
= 4990 4984
imp 4991 95
imp 4988 4992
imp 4993 95
= 10 4984
imp 4995 95
all 4996
imp 4997 95
* 4504 8
+ 4999 0
= 5000 4984
imp 5001 95
imp 4998 5002
imp 5003 95
imp 5004 361
imp 4994 5005
all 5006
all 5007
all 5008
v n10
= 342 5010
imp 5011 95
imp 340 5012
imp 5013 95
= 352 5010
imp 5015 95
imp 350 5016
imp 5017 95
imp 5018 361
imp 5014 5019
all 5020
all 5021
all 5022
all 5023
spec 368 315 501
spec 5024 128 5025
spec 5009 113 5026
spec 4983 8 5027
spec 4957 0 5028
spec 4932 20 5029
mp 4913 5030 501
mp 4897 5031 501
mp 502 501 501
intro 5033
intro 5034
mp 4904 5032 5035
intro 5036
dne 5037
subst 4902 8 20 5038 501
intro 5039
mp 340 501 501
mp 4889 5041 501
intro 5042
mp 4897 5040 5043
mp 346 501 5044
intro 5045
gen 5046
mp 4891 501 5047
intro 5048
dne 5049
intro 5050
mp 4892 501 501
intro 5052
intro 5053
mp 4894 501 5054
intro 5055
dne 5056
mp 4892 5051 5057
intro 5058
mp 4883 501 501
intro 5060
intro 5061
mp 4894 501 5062
intro 5063
dne 5064
mp 4883 5059 5065
intro 5066
= 8 128
imp 4669 5068
imp 4674 4895
imp 5070 95
imp 5069 5071
mp 5070 501 501
intro 5073
intro 5074
mp 5072 501 5075
intro 5076
dne 5077
mp 4674 5078 501
mp 4895 5067 5079
intro 5080
mp 377 501 501
intro 5082
intro 5083
mp 379 501 5084
intro 5085
dne 5086
mp 377 5081 5087
intro 5088
mp 374 501 501
intro 5090
intro 5091
mp 379 501 5092
intro 5093
dne 5094
mp 374 5089 5095
intro 5096
mp 380 5097 501
mp 4887 501 5098
intro 5099
gen 5100
mp 382 4879 5101
intro 5102
dne 5103
intro 5104
intro 5105
intro 5106
gen 5107
gen 5108
gen 5109
gen 5110
mp 394 4872 5111
intro 5112
= 315 185
imp 5114 95
all 5115
spec 213 128 501
= 208 220
imp 5118 95
all 5119
imp 5120 95
= 208 313
imp 5122 95
all 5123
imp 5124 95
imp 523 212
imp 5125 5126
spec 3944 160 3945
spec 5127 128 5128
imp 103 218
spec 167 1 501
spec 5130 20 5131
mp 4816 5132 4822
mp 5121 5129 5133
intro 5041
intro 5135
mp 345 501 5136
intro 5137
dne 5138
mp 340 5134 5139
mp 4707 5117 5140
= 128 20
imp 357 95
imp 5142 5143
imp 5144 95
= 314 9
imp 5146 95
all 5147
imp 5148 95
* 185 128
+ 5150 113
= 5151 429
imp 5152 95
imp 5149 5153
imp 5154 95
* 185 20
+ 5156 8
= 5157 429
imp 5158 95
imp 165 5159
imp 5160 95
= 114 315
imp 5162 95
all 5163
imp 5164 95
= 4431 113
imp 5166 95
all 5167
imp 5168 95
= 4530 8
imp 5170 95
all 5171
imp 5172 95
= 11 429
imp 5174 95
all 5175
imp 5176 95
= 315 0
imp 5177 5178
imp 5173 5179
spec 206 128 501
spec 5180 20 5181
= 336 160
imp 5183 95
all 5184
imp 5185 95
* 9 113
+ 5187 20
= 5188 4300
+ 64 128
= 5190 4300
imp 5191 528
imp 5189 5192
imp 5186 5193
= 314 220
imp 5195 95
all 5196
imp 5197 95
* 160 8
+ 5199 113
= 5200 4504
+ 3015 315
= 5202 4504
imp 5203 196
imp 5201 5204
imp 5198 5205
all 5206
= 2263 313
imp 5208 95
all 5209
imp 5210 95
* 220 8
+ 5212 128
= 5213 4984
+ 225 20
= 5215 4984
imp 5216 196
imp 5214 5217
imp 5211 5218
all 5219
all 5220
= 322 5010
= 325 5010
imp 5223 196
imp 5222 5224
imp 320 5225
all 5226
all 5227
all 5228
v n11
= 322 5230
= 325 5230
imp 5232 196
imp 5231 5233
imp 320 5234
all 5235
all 5236
all 5237
all 5238
spec 334 429 501
spec 5239 0 5240
spec 5229 8 5241
spec 5221 113 5242
spec 5207 20 5243
spec 5194 128 5244
mp 165 5245 501
mp 5158 5246 501
mp 5152 5247 501
mp 5169 5182 5248
= 2263 160
imp 5250 95
all 5251
imp 5252 95
* 9 315
+ 5254 128
= 5255 4300
+ 64 20
= 5257 4300
imp 5258 5177
imp 5256 5259
imp 5253 5260
= 2278 220
imp 5262 95
all 5263
imp 5264 95
+ 5199 315
= 5266 4504
+ 3015 113
= 5268 4504
imp 5269 196
imp 5267 5270
imp 5265 5271
all 5272
s 4300
+ 5274 0
= 5275 313
imp 5276 95
all 5277
imp 5278 95
+ 5212 429
= 5280 4984
imp 5281 5217
imp 5279 5282
all 5283
all 5284
spec 5229 113 5241
spec 5285 8 5286
spec 5273 128 5287
spec 5261 20 5288
mp 5149 5289 501
mp 5152 5290 501
mp 5158 5291 501
mp 5165 5249 5292
mp 5142 501 5293
+ 5150 8
= 5151 5295
= 4331 45
imp 5297 5142
= 4432 16
imp 5299 4951
all 5300
spec 49 113 501
spec 5301 8 5302
spec 5298 5150 5303
= 5255 0
= 4300 0
= 5188 5257
refl 128
law 5308
subst 4725 128 20 5293 5309
refl 5157
law 5311
subst 5307 20 128 5310 5312
= 0 5188
subst 5314 5157 429 501 5312
subst 5306 5157 5295 5313 5315
subst 5305 429 5295 5316 501
mp 5296 5304 5317
mp 357 5294 5318
intro 5319
intro 5320
mp 5158 501 501
intro 5322
intro 5323
mp 5160 501 5324
intro 5325
dne 5326
mp 5158 5321 5327
intro 5328
mp 165 501 501
intro 5330
intro 5331
mp 5160 501 5332
intro 5333
dne 5334
mp 165 5329 5335
intro 5336
+ 3718 20
= 5338 4300
imp 5339 95
imp 2314 5340
imp 5341 95
subst 5342 315 185 501 501
mp 5161 5337 5343
intro 5344
mp 5152 501 501
intro 5346
intro 5347
mp 5154 501 5348
intro 5349
dne 5350
mp 5152 5345 5351
intro 5352
mp 5149 501 501
intro 5354
intro 5355
mp 5154 501 5356
intro 5357
dne 5358
mp 5149 5353 5359
intro 5360
= 2263 8
imp 5362 95
all 5363
imp 5364 95
+ 4208 128
= 5366 4300
imp 5367 95
imp 5365 5368
imp 5369 95
subst 5370 315 185 501 501
mp 5155 5361 5371
mp 5145 501 5372
intro 5373
gen 5374
mp 5116 5141 5375
intro 5376
dne 5377
intro 5378
intro 5379
gen 5380
gen 5381
gen 5382
gen 5383
gen 5384
gen 5385
mp 369 5113 5386
intro 5387
+ 2268 128
s 5389
+ 5390 0
= 5391 5389
imp 5392 95
all 5393
imp 5394 95
spec 173 322 501
* 316 8
+ 5397 113
+ 5398 0
= 5399 5389
imp 5400 95
all 5401
imp 5402 95
= 5391 5398
imp 5404 95
all 5405
imp 5406 95
* 2277 113
+ 5408 315
s 5409
+ 5410 0
+ 2283 128
= 5411 5412
imp 5413 95
all 5414
imp 5415 95
+ 5412 0
= 5417 8
imp 5418 95
all 5419
imp 5420 95
= 5411 8
imp 5422 95
all 5423
imp 5424 95
imp 5421 5425
imp 5416 5426
* 5274 128
+ 5428 429
s 5429
+ 5430 0
= 5431 20
imp 5432 95
all 5433
imp 5434 95
= 5431 8
imp 5436 95
all 5437
imp 5438 95
imp 109 5439
imp 5435 5440
all 5441
s 322
spec 126 5443 501
spec 5442 325 5444
spec 5427 322 5445
+ 2268 316
+ 5447 0
= 5448 5398
imp 5449 95
all 5450
imp 5451 95
= 5391 5447
imp 5453 95
all 5454
imp 5455 95
+ 5408 2277
= 5411 5457
imp 5458 95
all 5459
imp 5460 95
+ 5457 0
= 5462 8
imp 5463 95
all 5464
imp 5465 95
imp 5466 5425
imp 5461 5467
+ 321 313
spec 5442 5469 5444
spec 5468 325 5470
+ 2268 313
+ 5472 0
= 5473 5447
imp 5474 95
all 5475
imp 5476 95
= 5391 5472
imp 5478 95
all 5479
imp 5480 95
+ 5408 316
= 5411 5482
imp 5483 95
all 5484
imp 5485 95
+ 5482 0
= 5487 8
imp 5488 95
all 5489
imp 5490 95
imp 5491 5425
imp 5486 5492
+ 321 220
spec 5442 5494 5444
spec 5493 5469 5495
= 5443 5494
= 5390 0
imp 5498 5425
spec 111 5443 501
spec 5499 5494 5500
= 0 5472
addS 321 113
law 5503
refl 5494
law 5505
subst 5502 5494 5443 5504 5506
mp 5497 5501 5507
mp 5481 5496 5508
= 2269 2268
imp 5510 95
all 5511
imp 5512 95
+ 5408 0
= 5514 5408
imp 5515 95
all 5516
imp 5517 95
+ 5408 8
= 5487 5519
imp 5520 95
all 5521
imp 5522 95
imp 5365 5523
imp 5518 5524
+ 5428 0
= 5526 5428
imp 5527 95
all 5528
imp 5529 95
+ 5428 20
+ 5531 0
+ 5428 8
= 5532 5533
imp 5534 95
all 5535
imp 5536 95
imp 109 5537
imp 5530 5538
all 5539
s 4504
* 5541 315
+ 5542 0
= 5543 113
imp 5544 95
all 5545
imp 5546 95
+ 5542 20
+ 5548 0
= 5549 136
imp 5550 95
all 5551
imp 5552 95
imp 109 5553
imp 5547 5554
all 5555
all 5556
spec 145 321 501
spec 5557 321 5558
spec 5540 220 5559
spec 5525 313 5560
spec 98 321 501
mp 5513 5561 5562
mp 320 5563 501
mp 5477 5509 5564
mp 5456 5471 5565
+ 5397 0
= 5567 5398
imp 5568 95
all 5569
imp 5570 95
= 5448 5397
imp 5572 95
all 5573
imp 5574 95
= 5462 2283
imp 5576 95
all 5577
imp 5578 95
= 2284 8
imp 5580 95
all 5581
imp 5582 95
imp 5583 5466
imp 5579 5584
+ 5428 5274
+ 5586 0
= 5587 20
imp 5588 95
all 5589
imp 5590 95
= 5587 8
imp 5592 95
all 5593
imp 5594 95
imp 109 5595
imp 5591 5596
all 5597
spec 126 5469 501
spec 5598 324 5599
spec 5585 325 5600
* 316 160
+ 5602 0
= 5603 5397
imp 5604 95
all 5605
imp 5606 95
= 5448 5602
imp 5608 95
all 5609
imp 5610 95
* 2277 220
= 5462 5612
imp 5613 95
all 5614
imp 5615 95
+ 5612 0
= 5617 8
imp 5618 95
all 5619
imp 5620 95
imp 5621 5466
imp 5616 5622
* 313 9
spec 5598 5624 5599
spec 5623 324 5625
= 5469 5624
= 5447 0
imp 5628 5466
spec 111 5469 501
spec 5629 5624 5630
= 0 5602
mulS 313 8
law 5633
refl 5624
law 5635
subst 5632 5624 5469 5634 5636
mp 5627 5631 5637
mp 5611 5626 5638
= 2263 316
imp 5640 95
all 5641
imp 5642 95
= 2278 2277
imp 5644 95
all 5645
imp 5646 95
* 2277 8
= 5617 5648
imp 5649 95
all 5650
imp 5651 95
imp 2314 5652
imp 5647 5653
= 5275 5274
imp 5655 95
all 5656
imp 5657 95
* 5274 20
+ 5659 0
* 5274 8
= 5660 5661
imp 5662 95
all 5663
imp 5664 95
imp 109 5665
imp 5658 5666
all 5667
+ 5541 0
= 5669 113
imp 5670 95
all 5671
imp 5672 95
* 5541 20
+ 5674 0
= 5675 149
imp 5676 95
all 5677
imp 5678 95
imp 109 5679
imp 5673 5680
all 5681
all 5682
spec 158 313 501
spec 5683 313 5684
spec 5668 9 5685
spec 5654 0 5686
spec 98 313 501
mp 5643 5687 5688
mp 178 5689 501
mp 5607 5639 5690
mp 5575 5601 5691
= 325 325
spec 5569 20 501
refl 325
law 5695
mp 5693 5694 5696
intro 5697
mp 5571 5692 5698
mp 5452 5566 5699
mp 5407 5446 5700
= 325 322
= 5398 0
imp 5703 5421
spec 111 325 501
spec 5704 322 5705
= 0 5389
refl 322
law 5708
subst 5707 322 315 501 5709
subst 5703 315 322 5710 501
mp 5702 5706 5711
mp 5403 5701 5712
mp 5395 5396 5713
intro 5714
mp 178 5715 4375
intro 5716
dne 5717
intro 5718
intro 5719
intro 5720
gen 5721
gen 5722
gen 5723
gen 5724
gen 5725
gen 5726
mp 335 5388 5727
intro 5728
= 0 8
imp 5730 95
spec 202 0 501
spec 201 8 5732
imp 122 95
imp 5734 510
spec 198 8 501
spec 5735 0 5736
mp 192 5737 501
mp 196 5733 5738
imp 358 122
spec 111 8 501
spec 5740 0 5741
refl 0
law 5743
subst 5730 0 8 501 5744
mp 105 5742 5745
mp 109 501 5746
intro 5747
mp 5731 5739 5748
intro 5749
gen 5750
gen 5751
mp 312 5729 5752
intro 5753
= 243 128
imp 5755 95
imp 242 5756
imp 5757 95
imp 5758 95
all 5759
imp 5760 95
imp 5761 95
all 5762
imp 5763 95
imp 212 5764
spec 255 8 501
spec 5765 0 5766
spec 4819 0 4820
spec 103 0 501
mp 103 5768 5769
subst 183 1 0 501 2174
mp 183 501 5771
intro 5772
mp 4817 5770 5773
mp 212 5767 5774
imp 4647 95
imp 4699 95
all 5777
imp 5778 95
spec 5777 0 501
imp 380 4699
imp 356 4738
all 5782
imp 4801 4765
all 5784
all 5785
spec 280 113 501
spec 5786 20 5787
spec 5783 8 5788
spec 5781 0 5789
mp 247 5790 501
mp 276 5780 5791
intro 5792
mp 5779 501 5793
intro 5794
gen 5795
mp 249 501 5796
intro 5797
dne 5798
mp 5776 501 5799
intro 5800
gen 5801
mp 252 5775 5802
intro 5803
dne 5804
mp 307 501 5805
intro 5806
= 8 8
imp 183 5808
+ 65 20
= 5810 20
imp 5811 95
all 5812
imp 5813 95
imp 5814 95
imp 178 5815
imp 5816 95
imp 212 5817
imp 5818 95
imp 5809 5819
imp 5820 95
spec 305 8 501
refl 8
law 5823
intro 5824
mp 5809 501 5825
imp 212 4817
spec 181 1 501
spec 5827 0 5828
mp 212 5829 501
subst 5730 0 1 501 5744
mp 1594 5830 5831
intro 5832
dne 5833
intro 5834
mp 5818 5826 5835
intro 5836
mp 5821 5822 5837
intro 5838
mp 307 501 5839
intro 5840
mp 184 5807 5841
intro 5842
dne 5843
gen 5844
gen 5845
mp 309 5754 5846
intro 5847
spec 5827 20 5828
= 208 160
imp 5850 95
all 5851
imp 5852 95
imp 178 212
imp 5853 5854
spec 3944 185 3945
spec 5855 20 5856
spec 5130 0 5131
mp 103 5858 5769
mp 218 5857 5859
mp 242 501 501
intro 5861
intro 5862
mp 246 501 5863
intro 5864
dne 5865
mp 242 5860 5866
mp 263 5849 5867
refl 20
law 5869
subst 258 20 1 501 5870
mp 4811 5868 5871
intro 5872
dne 5873
intro 5874
mp 259 501 5875
mp 242 501 5866
spec 267 8 501
mp 246 501 4833
intro 5879
dne 5880
mp 244 5878 5881
intro 5882
mp 269 5877 5883
intro 5884
intro 5885
mp 273 5876 5886
intro 5887
intro 5888
gen 5889
gen 5890
gen 5891
gen 5892
mp 281 5848 5893
intro 5894
spec 213 0 501
mp 212 5896 501
= 4173 128
imp 5898 95
imp 374 5899
imp 5900 95
imp 5901 95
all 5902
imp 5903 95
imp 5904 95
all 5905
imp 5906 95
= 243 315
imp 5908 95
imp 242 5909
imp 5910 95
imp 5911 95
all 5912
imp 5913 95
imp 5914 95
all 5915
imp 5916 95
subst 283 8 185 501 5824
= 10 160
imp 5919 95
all 5920
imp 5921 95
+ 3015 8
= 5923 128
imp 5924 95
all 5925
imp 5926 95
imp 5927 95
imp 5922 5928
imp 5929 95
imp 5930 95
all 5931
spec 237 0 501
spec 236 20 5933
= 10 313
imp 5935 95
all 5936
imp 5937 95
+ 5212 0
= 5939 315
imp 5940 95
imp 5938 5941
imp 5942 95
imp 5943 95
all 5944
imp 5945 95
imp 5946 95
all 5947
imp 5948 95
= 10 316
imp 5950 95
all 5951
imp 5952 95
+ 321 0
= 5954 429
imp 5955 95
imp 5953 5956
imp 5957 95
imp 5958 95
all 5959
imp 5960 95
imp 5961 95
all 5962
imp 5963 95
spec 5962 0 501
= 161 220
imp 5966 95
all 5967
imp 5968 95
imp 5969 5925
imp 5970 95
spec 5944 8 501
mp 5969 501 501
mp 5924 5973 501
intro 5974
mp 5971 5972 5975
intro 5976
mp 5946 5965 5977
intro 5978
mp 5964 501 5979
intro 5980
gen 5981
mp 5926 501 5982
intro 5983
dne 5984
intro 5985
mp 5927 501 501
intro 5987
intro 5988
mp 5929 501 5989
intro 5990
dne 5991
mp 5927 5986 5992
intro 5993
mp 5922 501 501
intro 5995
intro 5996
mp 5929 501 5997
intro 5998
dne 5999
mp 5922 5994 6000
intro 6001
mp 5930 6002 501
mp 5949 501 6003
intro 6004
gen 6005
mp 5932 5934 6006
intro 6007
dne 6008
subst 5917 185 8 5918 6009
mp 5907 501 6010
intro 6011
gen 6012
mp 188 5897 6013
intro 6014
dne 6015
intro 6016
gen 6017
gen 6018
mp 256 5895 6019
intro 6020
= 226 160
imp 6022 95
all 6023
imp 6024 95
imp 6025 95
imp 224 6026
imp 6027 95
imp 6028 95
all 6029
imp 6030 95
imp 236 6031
all 6032
= 5923 1
imp 6034 95
all 6035
imp 6036 95
imp 6037 95
imp 5922 6038
imp 6039 95
imp 6040 95
all 6041
imp 6042 95
ind 236
+ 64 1
= 6045 1
imp 6046 95
all 6047
imp 6048 95
imp 6049 95
imp 218 6050
imp 6051 95
spec 6041 1 501
spec 218 0 501
mp 218 501 6054
* 185 1
+ 6056 1
= 6057 1
spec 6047 1 501
* 9 1
+ 6060 1
= 6061 0
mul0 185
law 6063
add0 6056
law 6065
subst 6062 6056 1 6064 6066
mp 6058 6059 6067
intro 6068
mp 6049 6055 6069
intro 6070
mp 6052 6053 6071
intro 6072
mp 6043 6044 6073
+ 324 8
= 6075 220
imp 6076 95
all 6077
imp 6078 95
imp 6079 95
imp 5938 6080
imp 6081 95
imp 6082 95
all 6083
imp 6084 95
mp 230 501 501
intro 6086
intro 6087
mp 232 501 6088
intro 6089
dne 6090
* 316 0
+ 6092 8
= 6093 313
imp 6094 95
all 6095
imp 6096 95
imp 6097 95
imp 5953 6098
imp 6099 95
imp 6100 95
all 6101
imp 6102 95
= 9 220
imp 6104 95
s 160
+ 6106 0
= 6107 313
imp 6108 95
all 6109
imp 6110 95
+ 324 160
= 6112 220
imp 6113 95
all 6114
imp 6115 95
imp 6116 95
imp 6111 6117
imp 6118 95
spec 6101 9 501
= 161 313
imp 6121 95
all 6122
imp 6123 95
imp 2926 95
s 220
+ 6126 0
= 6127 8
imp 6128 95
all 6129
imp 6130 95
imp 6125 6131
imp 2314 6132
spec 202 9 501
spec 6133 220 6134
mp 6124 6135 501
mp 6105 6136 501
mp 6111 501 6137
+ 225 9
= 6139 160
spec 6114 0 501
+ 321 160
= 6142 0
s 226
+ 321 20
s 6145
= 6146 185
refl 6144
law 6148
subst 6147 226 20 501 6149
addS 225 8
law 6151
subst 6143 6144 160 6150 6152
mp 6140 6141 6153
intro 6154
mp 6116 6138 6155
intro 6156
mp 6119 6120 6157
intro 6158
mp 6103 501 6159
intro 6160
+ 324 1
= 6162 220
imp 6163 95
all 6164
imp 6165 95
imp 6166 95
imp 5125 6167
imp 6168 95
spec 6101 1 501
spec 218 113 501
mp 5125 501 6171
* 220 185
+ 6173 1
= 6174 160
spec 6164 185 501
+ 5624 1
= 6177 0
+ 225 220
= 5469 0
+ 70 0
+ 70 160
= 6181 6182
= 0 313
= 0 160
refl 9
law 6186
subst 6185 9 220 501 6187
refl 220
law 6189
subst 6184 220 9 6188 6190
+ 64 9
refl 6192
law 6193
subst 6183 9 220 6191 6194
subst 6180 6139 160 6153 6195
mulS 220 0
law 6197
add0 6173
law 6199
subst 6178 6173 6179 6198 6200
subst 6178 6179 160 6196 6201
mp 6175 6176 6202
intro 6203
mp 6166 6172 6204
intro 6205
mp 6169 6170 6206
intro 6207
mp 6103 501 6208
intro 6209
mp 6105 6161 6210
intro 6211
dne 6212
mp 6103 501 6213
intro 6214
gen 6215
mp 229 6091 6216
intro 6217
dne 6218
intro 6219
mp 224 501 501
intro 6221
intro 6222
mp 232 501 6223
intro 6224
dne 6225
mp 224 6220 6226
mp 6085 501 6227
intro 6228
gen 6229
mp 235 501 6230
intro 6231
dne 6232
intro 6233
gen 6234
mp 6033 6074 6235
gen 6236
mp 238 6021 6237
intro 6238
gen 5859
mp 219 6239 6240
intro 6241
spec 190 0 501
mp 184 6243 5833
intro 6244
gen 6245
mp 214 6242 6246
intro 6247
= 161 20
imp 6249 95
all 6250
imp 6251 95
spec 173 8 501
imp 109 2314
imp 518 6254
= 314 20
imp 6256 95
all 6257
imp 6258 95
imp 109 523
imp 6259 6260
all 6261
spec 126 9 501
spec 6262 0 6263
spec 6255 8 6264
imp 359 2314
imp 122 6266
spec 202 8 501
spec 6267 0 6268
mp 109 6269 501
mp 179 6270 501
mp 178 6265 6271
mp 196 6272 501
mp 6252 6253 6273
intro 6274
dne 6275
intro 6276
intro 6277
gen 6278
gen 6279
mp 207 6248 6280
intro 6281
mp 184 6243 501
spec 2250 0 501
+ 313 8
= 6285 0
= 0 134
refl 136
law 6288
subst 6287 136 20 501 6289
subst 258 20 136 6290 5870
= 6285 129
+ 57 4632
+ 113 185
+ 128 9
= 0 6295
= 6295 0
+ 113 208
+ 128 2685
= 6299 0
+ 57 114
+ 128 8
+ 57 6302
= 6303 208
= 129 4331
spec 18 113 501
spec 6305 0 6306
refl 6301
law 6308
subst 6304 114 4632 6307 6309
+ 128 208
+ 57 129
= 6311 6312
+ 315 11
+ 8 4431
= 6314 6315
all 6316
spec 37 113 501
spec 6317 57 6318
spec 6313 0 6319
subst 6300 6301 6293 6310 6320
= 6295 129
refl 6294
law 6323
subst 6322 185 208 4621 6324
subst 6297 6298 6293 6321 6325
subst 6296 6294 6293 6326 6324
+ 1178 0
+ 1351 8
= 6329 0
+ 1351 0
= 6331 6312
+ 2685 0
+ 57 11
= 6333 6334
all 6335
spec 26 57 501
spec 6336 113 6337
spec 6332 0 6338
subst 6330 6301 6293 6310 6339
= 6285 16
+ 113 57
spec 6305 57 6306
+ 128 57
= 0 6344
= 6344 0
+ 113 1
s 6347
+ 128 1
s 6349
= 6350 185
add0 113
law 6352
refl 6348
law 6354
subst 6351 6347 113 6353 6355
addS 113 1
law 6357
subst 6346 6348 220 6356 6358
refl 6342
law 6360
subst 6345 6342 220 6359 6361
subst 1167 6342 1178 6343 6362
refl 336
law 6364
subst 6341 220 1178 6363 6365
subst 6286 6328 6293 6340 6366
subst 6286 6293 6294 6327 6367
subst 6292 185 8 5918 6368
subst 6286 136 20 6291 6369
mp 515 6284 6370
intro 6371
mp 2252 501 6372
intro 6373
gen 6374
mp 188 6283 6375
intro 6376
dne 6377
mp 518 501 6378
intro 6379
= 113 114
= 0 6347
refl 1412
law 6383
subst 6382 1412 20 1414 6384
subst 6381 1 0 5831 6385
subst 996 28 8 501 6386
mp 40 501 6387
intro 6388
dne 6389
mp 518 501 6390
intro 6391
mp 184 6380 6392
intro 6393
dne 6394
mp 518 501 6395
intro 6396
gen 6397
mp 108 501 6398
intro 6399
dne 6400
intro 6401
intro 6402
gen 6403
gen 6404
mp 203 6282 6405
intro 6406
= 11 160
imp 6408 95
all 6409
imp 6410 95
imp 449 6411
all 6412
imp 198 6413
all 6414
imp 103 95
= 11 1
imp 6417 95
all 6418
imp 6419 95
imp 6416 6420
all 6421
ind 198
mp 103 501 5769
intro 6424
dne 6425
intro 6426
gen 6427
mp 6422 6423 6428
= 28 220
imp 6430 95
all 6431
imp 6432 95
= 11 313
imp 6434 95
all 6435
imp 6436 95
spec 167 0 501
spec 166 20 6438
= 129 8
imp 6440 95
all 6441
imp 6442 95
imp 6443 95
imp 6444 528
spec 6445 0 501
imp 6443 5149
spec 167 20 501
spec 6447 0 6448
mp 122 6449 501
subst 523 185 8 5918 6450
mp 518 501 6451
intro 6452
mp 5734 6446 6453
mp 510 6439 6454
subst 6437 185 8 5918 6455
mp 6433 501 6456
intro 6457
gen 6458
mp 188 6283 6459
intro 6460
dne 6461
mp 6411 501 6462
intro 6463
= 11 220
imp 6465 95
all 6466
imp 6467 95
spec 103 9 501
subst 6468 1 0 5831 6469
mp 6411 501 6470
intro 6471
mp 184 6464 6472
intro 6473
dne 6474
intro 6475
gen 6476
intro 6477
gen 6478
mp 6415 6429 6479
mp 199 6407 6480
intro 6481
= 185 1
imp 6483 95
= 9 185
imp 6485 95
all 6486
imp 6487 95
imp 6484 6488
imp 190 6489
all 6490
imp 2168 95
= 1 185
imp 6493 95
all 6494
imp 6495 95
imp 6492 6496
ind 190
mp 2168 501 2174
intro 6499
dne 6500
intro 6501
mp 6497 6498 6502
= 185 185
spec 6486 0 501
refl 185
law 6506
mp 6504 6505 6507
intro 6508
intro 6509
intro 6510
gen 6511
mp 6491 6503 6512
mp 191 6482 6513
intro 6514
mp 178 6265 501
spec 111 0 501
spec 110 8 6517
subst 283 8 0 501 5824
mp 5730 6518 6519
mp 196 6516 6520
mp 6252 6253 6521
intro 6522
intro 6523
gen 6524
gen 6525
mp 182 6515 6526
intro 6527
nz 0
law 6529
+ 8 185
= 6531 1022
+ 0 9
= 6533 2
= 9 1
imp 6534 6535
+ 0 160
= 6537 16
imp 6538 2667
all 6539
spec 49 185 501
spec 6540 1 6541
spec 6536 8 6542
+ 20 9
= 6544 0
+ 160 8
= 6546 0
= 0 1412
refl 1022
law 6549
subst 6548 1022 8 1024 6550
subst 6547 8 1022 6551 501
+ 57 16
= 0 6546
+ 1177 8
= 6555 0
+ 57 21
= 6557 208
= 28 45
spec 18 8 501
spec 6559 0 6560
refl 6334
law 6562
subst 6558 11 16 6561 6563
+ 1177 0
+ 57 28
= 6565 6566
spec 6336 8 6337
spec 6567 0 6568
subst 6556 6334 6553 6564 6569
= 6546 16
spec 6559 57 6560
+ 20 57
= 0 6573
= 6573 0
s 1412
= 6576 185
refl 4610
law 6578
subst 6577 1022 8 1024 6579
addS 8 1
law 6581
subst 6575 4610 9 6580 6582
refl 4606
law 6584
subst 6574 4606 9 6583 6585
subst 2926 4606 2685 6572 6586
refl 10
law 6588
subst 6571 9 2685 6587 6589
subst 6547 6333 6553 6570 6590
subst 6554 10 6553 6591 6589
+ 8 208
+ 20 2685
= 6594 0
+ 20 208
= 6596 6566
+ 113 11
+ 8 114
= 6598 6599
all 6600
spec 37 8 501
spec 6601 57 6602
spec 6597 0 6603
subst 6595 6334 6553 6564 6604
= 6544 28
refl 6531
law 6607
subst 6606 185 208 4621 6608
subst 6545 6593 6553 6605 6609
subst 6545 6553 10 6592 6610
subst 6545 10 1022 6552 6611
mp 6532 6543 6612
mp 6483 6530 6613
mp 95 501 6614
intro 6615
gen 6616
mp 171 501 6617
intro 6618
dne 6619
intro 6620
gen 6621
mp 174 6528 6622
intro 6623
spec 5184 0 501
+ 220 8
= 6626 185
= 0 136
refl 28
law 6629
subst 6628 28 8 501 6630
subst 283 8 28 6631 5824
= 6626 0
+ 57 45
s 28
s 136
= 0 6636
= 6636 0
+ 45 57
+ 8 113
+ 6640 57
= 6641 0
+ 0 1177
= 6593 6334
spec 37 0 501
spec 36 57 6645
spec 6644 20 6646
+ 0 6573
+ 8 6342
= 6649 11
= 114 4632
spec 18 20 501
spec 6651 57 6652
refl 6648
law 6654
subst 6650 6573 1177 6653 6655
+ 6640 0
= 6657 6599
spec 26 0 501
spec 25 20 6659
spec 6658 57 6660
subst 6642 6648 6643 6656 6661
subst 6642 6643 6634 6647 6662
s 45
= 0 6641
+ 45 1
s 6666
+ 6640 1
s 6668
= 6669 185
add0 45
law 6671
refl 6667
law 6673
subst 6670 6666 45 6672 6674
addS 45 1
law 6676
subst 6642 6667 6664 6675 6677
refl 6639
law 6679
subst 6665 6639 6664 6678 6680
= 6636 185
spec 6651 0 6652
refl 6635
law 6684
subst 6682 28 45 6683 6685
subst 6638 6664 6639 6681 6686
subst 6638 6639 6634 6663 6687
subst 6637 6635 6634 6688 6685
+ 1178 8
= 6690 0
+ 57 136
= 6692 208
refl 6566
law 6694
subst 6693 28 45 6683 6695
= 6328 6301
spec 6336 20 6337
spec 6697 0 6698
subst 6691 6566 6634 6696 6699
= 6626 16
= 0 6342
= 6342 0
= 6348 185
refl 6576
law 6705
subst 6704 1412 20 1414 6706
addS 20 1
law 6708
subst 6703 6576 160 6707 6709
refl 6573
law 6711
subst 6702 6573 160 6710 6712
subst 1163 6573 1177 6653 6713
refl 161
law 6715
subst 6701 160 1177 6714 6716
subst 6633 6565 6634 6700 6717
subst 6633 6634 6635 6689 6718
subst 6627 28 8 6632 6719
mp 162 6625 6720
intro 6721
mp 5186 501 6722
intro 6723
gen 6724
mp 108 501 6725
intro 6726
dne 6727
intro 6728
gen 6729
gen 6730
mp 168 6624 6731
intro 6732
+ 462 0
= 6734 147
imp 6735 95
all 6736
imp 6737 95
+ 4168 0
= 6739 462
imp 6740 95
all 6741
imp 6742 95
* 8 113
+ 6744 464
+ 462 6745
= 6746 147
spec 6741 6745 501
* 20 128
+ 6749 70
+ 4168 6750
= 6751 3718
+ 315 8
+ 429 20
= 0 6754
refl 6753
law 6756
subst 6755 6753 128 501 6757
subst 4725 128 6753 6758 5309
* 6754 8
+ 6749 6760
+ 4168 6761
* 6754 0
= 6762 6763
= 0 6302
refl 114
law 6766
subst 6765 114 20 501 6767
subst 258 20 114 6768 5870
= 6762 0
+ 6744 4186
+ 4208 6771
+ 70 6772
* 6753 114
* 6754 6302
= 0 6775
= 6775 0
+ 8 315
* 6778 4632
+ 20 429
+ 8 128
* 6780 6781
= 6782 0
+ 70 6744
+ 4208 4186
+ 6784 6785
+ 4353 6749
* 128 429
+ 4210 6788
+ 6787 6789
= 6790 0
+ 6744 6785
+ 70 6792
+ 6749 6789
+ 4353 6794
+ 4353 0
= 6795 6796
+ 6749 4452
+ 6749 0
+ 4210 6799
= 6798 6800
+ 4186 11
+ 4186 0
+ 8 6803
= 6802 6804
all 6805
spec 37 6744 501
spec 6806 4208 6807
spec 6801 4186 6808
refl 6793
law 6810
subst 6797 6792 6772 6809 6811
+ 6787 0
+ 4353 6799
= 6813 6814
+ 4354 8
+ 6816 0
+ 4354 11
= 6817 6818
all 6819
spec 26 70 501
spec 6820 6744 6821
spec 6815 6785 6822
subst 6791 6793 6773 6812 6823
* 8 4632
* 315 4632
+ 6825 6826
* 20 6781
* 429 6781
+ 6828 6829
= 6830 0
+ 6784 6826
+ 6787 6829
= 6833 6813
= 6829 0
+ 436 462
+ 4235 4168
= 6837 0
+ 4208 462
+ 4210 4168
= 6840 4452
refl 6839
law 6842
subst 6841 462 4186 4198 6843
= 6837 4202
refl 6836
law 6846
subst 6845 436 4208 4249 6847
subst 6838 6839 6785 6844 6848
* 429 11
+ 4235 434
= 6850 6851
spec 4325 0 4326
spec 6852 113 6853
subst 6835 6836 6785 6849 6854
refl 6832
law 6856
subst 6834 6826 6785 6855 6857
+ 0 6829
= 6830 6859
= 6828 0
+ 65 6744
+ 75 6749
+ 0 6749
= 6863 6864
spec 2147 0 2148
refl 6862
law 6867
subst 6865 65 70 6866 6868
* 113 11
+ 149 264
= 6870 6871
all 6872
spec 80 8 501
spec 6873 0 6874
spec 78 113 6875
subst 6861 6862 6784 6869 6876
refl 6827
law 6878
subst 6860 6825 6784 6877 6879
subst 6831 6832 6786 6858 6880
* 6780 0
+ 76 434
= 6882 6883
* 136 0
+ 264 65
= 6885 6886
all 6887
spec 86 8 501
spec 6888 315 6889
spec 6884 4632 6890
subst 6783 6827 6786 6881 6891
subst 6783 6786 6773 6824 6892
* 6778 114
* 6780 6302
= 6895 6882
refl 6894
law 6897
subst 6896 114 4632 6307 6898
* 0 6302
= 6775 6900
+ 0 429
= 4530 6902
spec 18 315 501
spec 6903 8 6904
refl 6774
law 6906
subst 6901 6753 6778 6905 6907
subst 6777 6894 6779 6899 6908
subst 6777 6779 6773 6893 6909
subst 6776 6774 6773 6910 6907
+ 4208 6744
+ 70 6912
+ 4186 6913
+ 4210 6749
+ 4353 6915
+ 6788 6916
= 6917 0
+ 4186 6912
+ 70 6919
+ 6788 6915
+ 4353 6921
= 6922 6796
= 6921 0
+ 4186 6744
+ 4208 6925
+ 6788 6749
+ 4210 6927
= 6928 4452
+ 6788 0
+ 0 6788
= 6930 6931
spec 18 4186 501
spec 6932 6744 6933
refl 6926
law 6935
subst 6929 6925 6771 6934 6936
+ 6788 4452
+ 4210 6930
= 6938 6939
* 315 4300
+ 6941 11
+ 6941 0
+ 8 6943
= 6942 6944
all 6945
spec 37 4186 501
spec 6946 4208 6947
spec 6940 6744 6948
subst 6924 6926 6772 6937 6949
refl 6920
law 6951
subst 6923 6919 6772 6950 6952
+ 6788 6796
+ 4353 6930
= 6954 6955
spec 6946 70 6947
spec 6956 6912 6957
subst 6918 6920 6773 6953 6958
* 6753 0
+ 6744 6960
+ 4186 6961
+ 6788 6761
= 6963 6930
= 6761 0
+ 70 4208
+ 6744 6966
+ 4353 4210
+ 6749 6968
= 6969 0
+ 6744 4208
+ 70 6971
+ 6749 4210
+ 4353 6973
= 6974 6796
= 6799 6864
spec 18 6744 501
spec 6976 4208 6977
refl 6972
law 6979
subst 6975 6971 6912 6978 6980
+ 6749 6796
= 6982 6814
spec 6806 70 6807
spec 6983 4208 6984
subst 6970 6972 6913 6981 6985
= 6761 6799
= 6760 0
* 6778 0
* 6780 8
= 6990 0
+ 65 436
+ 75 4235
= 6993 0
+ 70 436
+ 4353 4235
= 6996 6796
refl 6995
law 6998
subst 6997 436 4208 4249 6999
+ 0 4235
= 6993 7001
refl 6992
law 7003
subst 7002 65 70 6866 7004
subst 6994 6995 6966 7000 7005
spec 6884 0 6890
subst 6991 6992 6966 7006 7007
= 6760 70
refl 6960
law 7010
subst 7009 6753 6778 6905 7011
subst 6988 6989 6966 7008 7012
refl 6961
law 7014
subst 6987 6960 6966 7013 7015
subst 6965 6967 6913 6986 7016
refl 6962
law 7018
subst 6964 6961 6913 7017 7019
+ 0 6761
= 6762 7021
+ 462 6961
refl 7023
law 7024
subst 7022 462 4186 4198 7025
subst 6770 6962 6914 7020 7026
subst 6770 6914 6773 6959 7027
subst 6770 6773 6774 6911 7028
subst 6764 114 20 6769 7029
subst 6752 6753 128 6759 7030
mp 6747 6748 7031
intro 7032
mp 6743 501 7033
intro 7034
gen 7035
mp 117 501 7036
intro 7037
dne 7038
mp 6738 501 7039
intro 7040
gen 7041
mp 132 501 7042
intro 7043
dne 7044
intro 7045
intro 7046
gen 7047
gen 7048
gen 7049
gen 7050
mp 159 6733 7051
intro 7052
+ 315 113
+ 7054 0
= 7055 134
imp 7056 95
all 7057
imp 7058 95
+ 429 128
+ 7060 0
= 7061 7054
imp 7062 95
all 7063
imp 7064 95
+ 7054 11
= 7066 134
spec 7063 11 501
+ 7060 21
= 7069 4632
+ 6754 0
= 7069 7071
= 7069 0
+ 113 315
+ 8 7074
+ 0 7075
+ 6753 114
+ 6754 6302
= 0 7078
= 7078 0
+ 6778 4632
+ 6780 6781
= 7082 0
+ 0 7074
+ 8 7084
spec 6601 0 6602
spec 35 7074 7086
+ 315 4632
+ 8 7088
+ 429 6781
+ 20 7090
= 7091 28
= 7090 0
+ 0 7054
+ 8 7060
= 7095 11
spec 6903 113 6904
refl 7094
law 7098
subst 7096 7054 7074 7097 7099
+ 4300 11
+ 8 4480
= 7101 7102
all 7103
spec 37 315 501
spec 7104 0 7105
spec 4532 113 7106
subst 7093 7094 7084 7100 7107
refl 7089
law 7109
subst 7092 7088 7084 7108 7110
+ 6780 0
+ 20 4530
= 7112 7113
+ 136 0
= 7115 6598
all 7116
spec 26 8 501
spec 7117 315 7118
spec 7114 4632 7119
subst 7083 7089 7085 7111 7120
subst 7083 7085 7076 7087 7121
+ 6778 114
+ 6780 6302
= 7124 7112
refl 7123
law 7126
subst 7125 114 4632 6307 7127
+ 0 6302
= 7078 7129
refl 7077
law 7131
subst 7130 6753 6778 6905 7132
subst 7080 7123 7081 7128 7133
subst 7080 7081 7076 7122 7134
subst 7079 7077 7076 7135 7132
+ 7074 16
+ 128 429
+ 7138 4626
= 7139 0
+ 0 6778
+ 113 7141
+ 8 6780
+ 128 7143
= 7144 0
+ 113 6778
+ 0 7146
+ 128 6780
+ 8 7148
= 7149 11
+ 128 28
+ 20 129
= 7151 7152
spec 6317 8 6318
spec 7153 315 7154
refl 7147
law 7156
subst 7150 7146 7075 7155 7157
+ 128 11
+ 8 129
= 7159 7160
spec 6317 0 6318
spec 7161 6778 7162
subst 7145 7147 7076 7158 7163
+ 315 16
+ 113 7165
+ 429 4626
+ 128 7167
= 7168 129
= 7167 0
+ 0 6753
+ 8 6754
= 7172 11
refl 7171
law 7174
subst 7173 6753 6778 6905 7175
spec 4532 8 7106
subst 7170 7171 7141 7176 7177
refl 7166
law 7179
subst 7169 7165 7141 7178 7180
+ 7138 0
+ 128 4530
= 7182 7183
+ 6753 0
= 7185 6314
all 7186
spec 26 113 501
spec 7187 315 7188
spec 7184 16 7189
subst 7140 7166 7142 7181 7190
subst 7140 7142 7076 7164 7191
+ 7074 11
+ 7138 21
= 7194 7182
refl 7193
law 7196
subst 7195 11 16 6561 7197
+ 0 21
= 7069 7199
refl 7066
law 7201
subst 7200 7054 7074 7097 7202
subst 7073 7193 7137 7198 7203
subst 7073 7137 7076 7192 7204
subst 7073 7076 7077 7136 7205
subst 7072 114 20 6769 7206
subst 7070 6753 128 6759 7207
mp 7067 7068 7208
intro 7209
mp 7065 501 7210
intro 7211
gen 7212
mp 117 501 7213
intro 7214
dne 7215
mp 7059 501 7216
intro 7217
gen 7218
mp 132 501 7219
intro 7220
dne 7221
intro 7222
intro 7223
gen 7224
gen 7225
gen 7226
gen 7227
mp 146 7053 7228
intro 7229
= 129 20
imp 7231 95
all 7232
imp 7233 95
= 7159 20
spec 5167 11 501
+ 315 21
= 7237 0
= 7237 16
+ 315 20
= 0 7240
refl 6302
law 7242
subst 7241 6302 113 501 7243
refl 113
law 7245
subst 4648 113 6302 7244 7246
+ 0 6781
+ 6302 0
+ 7240 8
= 0 7250
= 7250 0
+ 6781 0
+ 20 315
+ 7254 8
= 7255 0
+ 8 4331
spec 35 128 7086
+ 20 6753
= 7259 28
spec 4433 0 4434
refl 7160
law 7262
subst 7260 129 4331 7261 7263
+ 7254 0
+ 20 4431
= 7265 7266
spec 7117 128 7118
spec 7267 0 7268
subst 7256 7160 7257 7264 7269
subst 7256 7257 7248 7258 7270
= 7250 16
spec 4433 8 4434
refl 7249
law 7274
subst 7272 6302 6781 7273 7275
subst 7252 7253 7248 7271 7276
subst 7251 7249 7248 7277 7275
+ 128 16
+ 315 4626
= 7280 0
+ 8 7240
= 7282 11
refl 7129
law 7284
subst 7283 6302 6781 7273 7285
spec 4533 0 4534
spec 6316 8 7287
subst 7281 7129 7248 7286 7288
= 7237 4431
refl 7159
law 7291
subst 7290 11 16 6561 7292
subst 7238 7279 7248 7289 7293
subst 7238 7248 7249 7278 7294
subst 7239 6302 113 7247 7295
subst 7238 114 20 6769 7296
mp 7235 7236 7297
intro 7298
mp 5169 501 7299
intro 7300
gen 7301
mp 117 501 7302
intro 7303
dne 7304
mp 7234 501 7305
intro 7306
gen 7307
mp 117 501 7308
intro 7309
dne 7310
intro 7311
intro 7312
gen 7313
gen 7314
gen 7315
mp 127 7230 7316
intro 7317
= 1022 0
spec 107 1 501
= 1412 0
subst 7321 8 0 501 1024
mp 7319 7320 7322
intro 7323
intro 7324
gen 7325
gen 7326
mp 112 7318 7327
intro 7328
spec 101 0 501
mp 6 7330 4590
intro 7331
gen 7332
mp 104 7329 7333
intro 7334
spec 96 1 501
mp 3 7336 2797
intro 7337
gen 7338
mp 99 7335 7339
intro 7340
* 75 185
* 8 185
* 20 7343
= 7342 7344
imp 90 7345
all 7346
* 65 1
* 8 51
= 7348 7349
ind 90
* 75 1
= 7352 0
* 8 1
* 20 1
= 7355 76
= 0 7354
mul0 0
law 7358
refl 51
law 7360
subst 7357 51 1 7359 7361
refl 7354
law 7363
subst 7356 1 51 7362 7364
= 0 7355
mul0 8
law 7367
subst 7366 7354 1 7368 7364
subst 1594 7354 7349 7365 7369
mul0 65
law 7371
subst 7353 1 7349 7370 7372
mp 7350 7351 7373
* 375 9
= 7375 0
+ 88 75
* 375 8
+ 7378 375
= 7379 0
+ 89 75
* 113 75
+ 7382 375
= 7383 0
+ 65 8
* 20 7385
+ 75 20
* 113 7387
= 7388 264
* 20 9
= 0 7390
mulS 8 0
law 7392
refl 7343
law 7394
subst 7391 7343 7385 7393 7395
refl 7386
law 7397
subst 7389 7385 7343 7396 7398
= 0 7388
* 113 243
+ 7382 264
= 7401 7402
* 128 11
+ 351 464
= 7404 7405
all 7406
spec 80 20 501
spec 7407 65 7408
spec 7403 8 7409
subst 7400 7386 7381 7410 7398
subst 7384 7386 7344 7399 7411
+ 0 375
= 7379 7413
refl 7377
law 7415
subst 7414 88 89 501 7416
subst 7380 7381 7344 7412 7417
mulS 75 0
law 7419
subst 7376 7377 7344 7418 7420
intro 7421
gen 7422
mp 7347 7374 7423
gen 7424
gen 7425
mp 93 7341 7426
intro 7427
* 412 8
= 7429 0
* 0 21
* 8 412
= 7432 0
+ 2146 70
+ 6744 4353
= 7435 0
+ 76 70
+ 149 4353
= 7438 4173
spec 72 0 501
spec 71 8 7440
refl 7437
law 7442
subst 7439 70 65 7441 7443
+ 0 4353
= 7435 7445
spec 71 20 7440
refl 7434
law 7448
subst 7446 2146 76 7447 7449
subst 7436 7437 83 7444 7450
* 8 114
+ 6744 65
= 7452 7453
spec 80 0 501
spec 79 20 7455
spec 7454 8 7456
subst 7433 7434 83 7451 7457
* 412 0
* 0 412
= 7459 7460
spec 72 21 501
spec 7461 0 7462
subst 7430 7431 83 7458 7463
gen 7464
gen 7465
gen 7466
mp 87 7428 7467
intro 7468
* 20 6531
* 20 185
+ 75 7471
= 7470 7472
imp 78 7473
all 7474
* 8 2
+ 65 7354
= 7476 7477
ind 78
* 20 1022
= 7480 0
= 75 0
+ 65 1
+ 75 1
= 7484 243
refl 7483
law 7486
subst 7485 1 7354 7369 7487
= 0 7484
add0 65
law 7490
subst 7489 7483 65 7491 7487
subst 7482 7483 7477 7488 7492
= 7480 76
refl 7476
law 7495
subst 7494 2 0 2797 7496
subst 7481 65 7477 7493 7497
mp 7478 7479 7498
* 113 6544
= 7500 0
* 20 12
s 21
* 113 7503
= 7504 0
+ 74 20
* 113 21
+ 7507 113
= 7508 0
+ 77 20
+ 375 149
+ 7511 113
= 7512 0
+ 76 20
+ 75 7514
+ 149 113
+ 375 7516
= 7517 376
* 113 9
= 0 7519
mulS 20 0
law 7521
refl 7471
law 7523
subst 7520 7471 7514 7522 7524
refl 7515
law 7526
subst 7518 7514 7471 7525 7527
+ 7511 0
+ 375 4173
= 7529 7530
+ 4909 0
+ 341 11
= 7532 7533
all 7534
spec 26 75 501
spec 7535 76 7536
spec 7531 20 7537
subst 7513 7515 7472 7528 7538
= 7508 4632
refl 7506
law 7541
subst 7540 74 77 501 7542
subst 7509 7510 7472 7539 7543
mulS 20 11
law 7545
subst 7505 7506 7472 7544 7546
= 7500 264
addS 8 0
law 7549
refl 7470
law 7551
subst 7548 6531 12 7550 7552
subst 7501 7502 7472 7547 7553
intro 7554
gen 7555
mp 7475 7499 7556
gen 7557
gen 7558
mp 81 7469 7559
intro 7560
* 185 8
= 7343 7562
imp 71 7563
all 7564
= 51 54
ind 71
= 7354 0
= 0 615
refl 54
law 7570
subst 7569 54 1 1053 7571
subst 7568 1 54 7572 7359
mp 7566 7567 7573
= 7390 0
= 7387 0
+ 70 8
* 9 20
= 0 7578
spec 68 0 501
spec 67 8 7580
refl 7562
law 7582
subst 7579 7562 7577 7581 7583
= 7387 45
refl 7385
law 7586
subst 7585 65 70 501 7587
subst 7576 7577 7562 7584 7588
subst 7575 7385 7562 7589 7393
intro 7590
gen 7591
mp 7565 7574 7592
gen 7593
mp 73 7561 7594
intro 7595
* 9 185
+ 7343 185
= 7597 7598
imp 67 7599
all 7600
+ 51 1
= 6056 7602
ind 67
= 6060 0
+ 7354 1
= 0 7606
add0 51
law 7608
refl 7602
law 7610
subst 7607 7602 51 7609 7611
subst 1594 51 7602 7612 7362
subst 7605 1 7602 7613 6064
mp 7603 7604 7614
* 160 9
= 7616 0
+ 5199 160
= 7618 0
+ 66 9
+ 75 8
+ 7621 160
= 7622 0
+ 66 8
s 7624
+ 7621 20
s 7626
= 7627 0
+ 7385 0
s 7629
+ 7387 8
s 7631
= 7632 0
+ 7385 185
+ 7387 9
= 7635 6533
refl 7634
law 7637
subst 7636 7385 7343 7396 7638
= 0 7635
addS 7385 0
law 7641
subst 7640 7634 7630 7642 7638
subst 7633 7634 7598 7639 7643
= 7627 185
+ 7621 0
+ 243 8
= 7646 7647
+ 4839 0
+ 376 8
= 7649 7650
all 7651
spec 32 65 501
spec 7652 0 7653
spec 7648 8 7654
refl 7625
law 7656
subst 7645 7624 7629 7655 7657
subst 7628 7630 7598 7644 7658
addS 66 8
law 7660
subst 7623 7625 7598 7659 7661
= 7618 6537
subst 7663 64 66 501 6194
subst 7619 7620 7598 7662 7664
mulS 9 0
law 7666
subst 7617 6192 7598 7665 7667
intro 7668
gen 7669
mp 7601 7615 7670
gen 7671
mp 69 7596 7672
intro 7673
* 57 185
= 7675 185
imp 62 7676
all 7677
* 57 1
= 7679 1
ind 62
mul0 57
law 7682
mp 7680 7681 7683
* 57 9
= 7685 0
+ 861 57
= 7687 0
s 1296
+ 861 1
s 7690
= 7691 0
s 61
s 861
= 7694 185
refl 7693
law 7696
subst 7695 61 0 501 7697
= 7691 185
add0 61
law 7700
refl 7689
law 7702
subst 7699 1296 61 7701 7703
subst 7692 7693 185 7698 7704
addS 61 1
law 7706
subst 7688 7689 185 7705 7707
mulS 57 0
law 7709
subst 7686 1139 185 7708 7710
intro 7711
gen 7712
mp 7678 7684 7713
mp 63 7674 7714
intro 7715
* 8 57
= 7717 0
+ 51 0
+ 7354 8
= 7720 0
= 7720 16
refl 7719
law 7723
subst 7722 51 1 7359 7724
subst 7721 5 0 4590 7725
mulS 0 1
law 7727
subst 7718 7719 0 7726 7728
gen 7729
mp 60 7716 7730
intro 7731
* 1 185
= 7733 1
imp 55 7734
all 7735
* 1 1
= 7737 1
ind 55
mul0 1
law 7740
mp 7738 7739 7741
* 1 9
= 7743 0
= 4034 0
add0 54
law 7746
subst 7745 54 1 501 7747
mulS 1 0
law 7749
subst 7744 788 1 7748 7750
intro 7751
gen 7752
mp 7736 7742 7753
mp 56 7732 7754
intro 7755
gen 7359
mp 53 7756 7757
intro 7758
= 114 28
= 113 20
imp 7760 7761
= 129 11
imp 7763 4928
all 7764
spec 43 20 501
spec 7765 8 7766
spec 7762 0 7767
= 136 0
= 6640 0
spec 17 8 4604
subst 7770 16 11 7771 501
subst 7769 45 11 7772 6683
mp 39 7768 7773
intro 7774
gen 7775
gen 7776
gen 7777
mp 50 7759 7778
intro 7779
+ 20 185
= 7781 6531
imp 7782 40
imp 41 7783
all 7784
= 1022 2
imp 7786 105
ind 41
subst 7321 2 0 2797 501
subst 358 1022 0 7789 6551
intro 7790
mp 7787 7788 7791
= 6635 12
inj 28 11
law 7794
+ 113 9
= 7796 0
subst 7797 6531 12 7550 501
= 0 7796
addS 20 0
law 7800
refl 7781
law 7802
subst 7799 7781 6635 7801 7803
subst 6638 7781 12 7798 7804
mp 7793 7795 7805
mp 39 501 7806
intro 7807
intro 7808
gen 7809
mp 7785 7792 7810
gen 7811
gen 7812
mp 44 7780 7813
intro 7814
+ 113 21
= 7816 0
+ 412 8
= 7818 0
+ 4626 0
+ 4627 0
+ 20 114
= 7821 7822
spec 7117 20 7118
spec 7823 0 7824
= 7818 16
spec 6651 8 6652
refl 22
law 7828
subst 7826 21 4626 7827 7829
subst 7819 7820 34 7825 7830
= 0 7818
+ 412 0
+ 113 28
= 7833 7834
= 7249 7159
all 7836
spec 26 20 501
spec 7837 8 7838
spec 7835 0 7839
subst 7832 22 23 7840 7829
subst 7817 22 34 7831 7841
gen 7842
gen 7843
gen 7844
mp 38 7815 7845
intro 7846
+ 20 16
+ 136 20
= 0 7849
spec 7837 0 7838
spec 7116 8 7851
refl 29
law 7853
subst 7850 29 7848 7852 7854
= 7816 114
refl 23
law 7857
subst 7856 11 16 6561 7858
subst 7817 7848 29 7855 7859
subst 7819 23 29 7860 7840
gen 7861
gen 7862
gen 7863
mp 33 7847 7864
intro 7865
+ 21 185
+ 20 6531
= 7867 7868
imp 24 7869
all 7870
+ 11 1
+ 8 2
= 7872 7873
ind 24
+ 21 1
= 7876 0
= 21 28
= 0 1022
refl 2
law 7880
subst 7879 2 0 2797 7881
refl 11
law 7883
subst 7878 0 2 7882 7884
add0 11
law 7886
subst 7877 11 7873 7885 7887
mp 7874 7875 7888
+ 412 9
= 7890 0
s 22
s 7818
= 7893 0
s 23
s 7816
= 7896 0
+ 20 12
+ 113 7503
= 7899 114
= 0 6544
subst 7901 6531 12 7550 6608
refl 7898
law 7903
subst 7900 12 6531 7902 7904
= 0 7899
addS 20 11
law 7907
subst 7906 7898 7895 7908 7904
subst 7897 7898 7868 7905 7909
= 7893 185
refl 7892
law 7912
subst 7911 22 23 501 7913
subst 7894 7895 7868 7910 7914
addS 21 0
law 7916
subst 7891 7892 7868 7915 7917
intro 7918
gen 7919
mp 7871 7889 7920
gen 7921
gen 7922
mp 27 7866 7923
intro 7924
+ 185 8
= 6531 7926
imp 17 7927
all 7928
= 2 5
ind 17
= 0 1016
refl 5
law 7933
subst 7932 5 0 4590 7934
subst 7319 0 5 7935 2797
mp 7930 7931 7936
= 7503 0
s 16
+ 9 20
= 0 7940
spec 14 0 501
spec 13 8 7942
refl 7926
law 7944
subst 7941 7926 7939 7943 7945
= 7503 185
refl 12
law 7948
subst 7947 11 16 501 7949
subst 7938 7939 7926 7946 7950
subst 6545 12 7926 7951 7550
intro 7952
gen 7953
mp 7929 7937 7954
gen 7955
mp 19 7925 7956
intro 7957
+ 9 185
s 6531
= 7959 7960
imp 13 7961
all 7962
+ 185 1
= 7964 4609
ind 13
+ 9 1
= 7967 0
subst 6485 0 2 7882 6507
add0 185
law 7970
subst 7968 185 4609 7969 7971
mp 7965 7966 7972
+ 160 9
= 7974 0
s 10
s 6546
= 7977 0
s 12
s 7503
= 7980 185
refl 7979
law 7982
subst 7981 12 6531 7902 7983
= 7977 185
refl 7976
law 7986
subst 7985 10 12 501 7987
subst 7978 7979 7960 7984 7988
addS 9 0
law 7990
subst 7975 7976 7960 7989 7991
intro 7992
gen 7993
mp 7963 7973 7994
gen 7995
mp 15 7958 7996
intro 7997
+ 1 185
= 7999 185
imp 6 8000
all 8001
ind 6
mp 622 8003 1030
+ 1 9
= 8005 0
s 5
s 1016
= 8008 185
refl 8007
law 8010
subst 8009 5 0 501 8011
addS 1 0
law 8013
subst 8006 8007 185 8012 8014
intro 8015
gen 8016
mp 8002 8004 8017
mp 7 7998 8018
intro 8019
gen 2797
mp 4 8020 8021"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))))))) → (n1 = n0)))) :=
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
