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
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
= 1 9
imp 8 10
+ 3 1
= 12 0
imp 13 5
all 14
imp 15 5
= 1 0
imp 16 17
imp 18 5
imp 11 19
imp 20 5
s 0
+ 22 1
= 23 3
imp 24 5
all 25
imp 26 5
imp 27 10
imp 21 28
all 29
all 30
all 31"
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
= 28 96
imp 224 83
all 225
imp 226 83
= 0 8
imp 227 228
= 0 20
imp 101 230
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
+ 130 234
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
+ 234 241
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
+ 9 130
s 21
spec 109 305 232
spec 303 304 306
spec 289 21 307
+ 305 54
= 309 304
spec 269 54 232
+ 255 54
= 312 0
* 54 8
* 54 20
s 54
+ 315 316
+ 314 317
+ 51 318
= 0 262
= 262 0
+ 195 54
+ 314 322
+ 51 323
* 1 8
+ 315 54
+ 325 326
+ 51 327
+ 324 328
+ 323 327
= 330 318
+ 1 1
= 332 1
* 1 96
+ 334 54
+ 315 335
* 54 96
+ 337 54
+ 195 338
+ 336 339
+ 337 316
+ 315 341
= 340 342
+ 51 336
+ 51 339
+ 344 345
+ 51 342
= 346 347
imp 343 348
imp 333 349
* 1 111
+ 351 54
+ 337 352
* 54 111
+ 354 54
+ 334 355
+ 353 356
= 357 8
+ 51 353
+ 51 356
+ 359 360
+ 51 8
= 361 362
imp 358 363
imp 333 364
all 365
= 332 20
* 1 203
+ 368 54
+ 354 369
* 54 203
+ 371 54
+ 351 372
+ 370 373
= 374 8
+ 51 370
+ 51 373
+ 376 377
= 378 213
imp 375 379
imp 367 380
all 381
all 382
* 1 202
+ 384 54
+ 371 385
+ 386 96
= 387 8
+ 51 386
+ 51 96
+ 389 390
= 391 213
imp 388 392
imp 367 393
all 394
all 395
all 396
+ 51 111
+ 398 390
= 399 213
imp 207 400
imp 367 401
all 402
all 403
all 404
all 405
+ 1 203
= 407 20
+ 398 211
= 409 213
imp 207 410
imp 408 411
all 412
all 413
all 414
all 415
all 416
spec 222 1 232
spec 417 1 418
spec 406 323 419
spec 397 327 420
spec 383 1 421
spec 366 318 422
spec 350 0 423
spec 3 1 232
mp 333 424 425
+ 322 326
= 427 317
+ 54 1
= 429 54
+ 335 338
= 431 341
+ 55 335
+ 51 338
+ 433 434
+ 55 341
= 435 436
imp 432 437
imp 430 438
+ 352 355
= 440 8
+ 55 352
+ 51 355
+ 442 443
+ 55 8
= 444 445
imp 441 446
imp 430 447
all 448
= 429 20
+ 369 372
= 451 8
+ 55 369
+ 51 372
+ 453 454
= 455 213
imp 452 456
imp 450 457
all 458
all 459
+ 385 96
= 461 8
+ 55 385
+ 463 390
= 464 213
imp 462 465
imp 450 466
all 467
all 468
all 469
+ 55 111
+ 471 390
= 472 213
imp 207 473
imp 450 474
all 475
all 476
all 477
all 478
+ 54 203
= 480 20
+ 471 211
= 482 213
imp 207 483
imp 481 484
all 485
all 486
all 487
all 488
all 489
spec 222 54 232
spec 490 1 491
spec 479 322 492
spec 470 326 493
spec 460 54 494
spec 449 317 495
spec 439 8 496
spec 3 54 232
mp 430 497 498
+ 54 54
= 500 316
+ 1 54
= 502 54
+ 51 54
+ 55 54
+ 504 505
+ 55 316
= 506 507
imp 501 508
imp 503 509
= 500 8
= 506 445
imp 511 512
imp 503 513
all 514
= 502 20
= 506 213
imp 511 517
imp 516 518
all 519
all 520
+ 54 96
= 522 8
+ 55 96
+ 504 524
= 525 213
imp 523 526
imp 516 527
all 528
all 529
all 530
+ 398 524
= 532 213
imp 207 533
imp 516 534
all 535
all 536
all 537
all 538
spec 417 54 418
spec 539 54 540
spec 531 54 541
spec 521 54 542
spec 515 316 543
spec 510 20 544
spec 6 54 232
mp 503 545 546
= 500 0
s 429
= 549 147
refl 549
law 551
subst 550 429 54 498 552
addS 54 1
law 554
subst 548 549 316 553 555
mp 501 547 556
mp 428 499 557
mp 331 426 558
= 130 328
= 9 324
+ 325 336
= 130 562
= 234 0
+ 562 0
= 262 565
imp 564 566
imp 563 567
= 234 8
= 241 0
= 274 11
imp 570 571
imp 569 572
all 573
= 241 8
+ 241 20
= 576 11
imp 183 577
imp 575 578
all 579
all 580
spec 190 9 232
spec 581 130 582
spec 574 324 583
spec 568 328 584
= 130 0
+ 54 8
+ 54 20
= 588 0
+ 325 322
+ 51 590
+ 195 1
+ 314 592
+ 51 593
+ 591 594
+ 590 593
= 596 323
+ 195 335
+ 334 1
+ 315 599
+ 598 600
= 601 336
+ 51 598
+ 51 600
+ 603 604
= 605 344
imp 602 606
imp 333 607
+ 334 352
+ 351 1
+ 337 610
+ 609 611
= 612 8
+ 51 609
+ 51 611
+ 614 615
= 616 362
imp 613 617
imp 333 618
all 619
+ 351 369
+ 368 1
+ 354 622
+ 621 623
= 624 8
+ 51 621
+ 51 623
+ 626 627
= 628 213
imp 625 629
imp 367 630
all 631
all 632
+ 368 385
+ 634 96
= 635 8
+ 51 634
+ 637 390
= 638 213
imp 636 639
imp 367 640
all 641
all 642
all 643
spec 406 590 419
spec 644 593 645
spec 633 1 646
spec 620 323 647
spec 608 0 648
mp 333 649 425
+ 322 592
= 651 322
+ 335 599
= 653 335
+ 51 335
+ 55 599
+ 655 656
= 657 433
imp 654 658
imp 503 659
+ 352 610
= 661 8
+ 51 352
+ 55 610
+ 663 664
= 665 445
imp 662 666
imp 503 667
all 668
+ 369 622
= 670 8
+ 51 369
+ 55 622
+ 672 673
= 674 213
imp 671 675
imp 516 676
all 677
all 678
+ 51 385
+ 680 524
= 681 213
imp 462 682
imp 516 683
all 684
all 685
all 686
spec 539 322 540
spec 687 592 688
spec 679 54 689
spec 669 322 690
spec 660 8 691
mp 503 692 546
+ 51 1
+ 504 694
= 695 504
imp 430 696
imp 333 697
= 429 8
= 695 362
imp 699 700
imp 333 701
all 702
= 695 213
imp 699 704
imp 367 705
all 706
all 707
+ 504 390
= 709 213
imp 523 710
imp 367 711
all 712
all 713
all 714
spec 406 54 419
spec 715 1 716
spec 708 1 717
spec 703 54 718
spec 698 20 719
mp 333 720 425
mp 430 721 498
mp 652 693 722
mp 597 650 723
= 8 594
= 54 591
+ 325 598
= 54 727
+ 727 0
= 588 729
imp 183 730
imp 728 731
= 54 8
= 96 0
= 522 11
imp 734 735
imp 733 736
all 737
= 588 11
imp 183 739
imp 733 740
all 741
all 742
spec 190 54 232
spec 743 8 744
spec 738 591 745
spec 732 594 746
= 54 590
= 54 0
+ 325 0
= 54 750
imp 749 751
spec 200 0 232
spec 199 54 753
spec 752 590 754
= 54 322
= 54 196
imp 749 757
+ 334 0
= 8 759
imp 88 760
all 761
spec 200 8 232
spec 762 54 763
spec 758 322 764
= 54 54
= 54 759
imp 749 767
+ 351 0
= 8 769
imp 88 770
all 771
spec 200 20 232
spec 772 54 773
spec 768 54 774
refl 54
law 776
mp 766 775 777
mp 756 765 778
mp 748 755 779
mp 726 747 780
+ 325 600
= 0 782
= 782 0
+ 1 8
spec 6 8 232
+ 1 593
+ 1 600
= 788 5
= 600 0
+ 8 1
add0 8
law 792
+ 8 592
+ 20 599
= 795 28
= 599 0
add0 1
law 798
= 599 2
spec 52 20 232
refl 592
law 802
subst 800 195 1 801 803
subst 797 332 1 799 804
refl 794
law 806
subst 796 592 1 805 807
+ 0 599
= 600 809
spec 56 8 232
refl 593
law 812
subst 810 314 8 811 813
subst 790 794 791 808 814
subst 790 791 8 793 815
refl 787
law 817
subst 789 593 8 816 818
+ 0 600
= 782 820
spec 52 0 232
refl 594
law 823
subst 821 51 1 822 824
subst 784 787 785 819 825
subst 784 785 8 786 826
subst 783 594 8 827 824
mp 725 781 828
subst 589 595 324 724 829
spec 193 8 232
subst 586 587 324 830 831
mp 561 585 832
= 522 0
+ 315 1
+ 325 835
+ 51 836
+ 591 837
+ 590 836
= 839 327
+ 337 1
+ 195 841
+ 598 842
= 843 339
+ 51 842
+ 603 845
= 846 345
imp 844 847
imp 333 848
+ 354 1
+ 334 850
+ 609 851
= 852 8
+ 51 851
+ 614 854
= 855 362
imp 853 856
imp 333 857
all 858
+ 371 1
+ 351 860
+ 621 861
= 862 8
+ 51 861
+ 626 864
= 865 213
imp 863 866
imp 367 867
all 868
all 869
spec 644 836 645
spec 870 1 871
spec 859 327 872
spec 849 0 873
mp 333 874 425
+ 322 835
= 876 326
+ 335 841
= 878 338
+ 51 841
+ 655 880
= 881 434
imp 879 882
imp 333 883
+ 352 850
= 885 8
+ 51 850
+ 663 887
= 888 362
imp 886 889
imp 333 890
all 891
+ 369 860
= 893 8
+ 51 860
+ 672 895
= 896 213
imp 894 897
imp 367 898
all 899
all 900
+ 680 390
= 902 213
imp 462 903
imp 367 904
all 905
all 906
all 907
spec 406 322 419
spec 908 835 909
spec 901 1 910
spec 892 326 911
spec 884 8 912
mp 333 913 425
+ 55 1
+ 504 915
= 916 505
imp 430 917
imp 503 918
= 916 445
imp 699 920
imp 503 921
all 922
= 916 213
imp 699 924
imp 516 925
all 926
all 927
spec 531 1 541
spec 928 54 929
spec 923 54 930
spec 919 20 931
mp 503 932 546
mp 430 933 498
mp 877 914 934
mp 840 875 935
= 20 837
= 522 729
imp 734 938
imp 728 939
= 111 0
+ 54 111
= 942 11
imp 941 943
imp 733 944
all 945
spec 743 20 744
spec 946 591 947
spec 940 837 948
mp 726 949 780
+ 325 842
= 0 951
= 951 0
+ 1 20
spec 6 20 232
+ 1 836
+ 1 842
= 957 5
= 842 0
+ 1 835
+ 1 841
= 961 5
= 841 0
+ 20 1
add0 20
law 965
= 841 2
spec 56 20 232
refl 835
law 969
subst 967 315 20 968 970
subst 963 964 20 966 971
refl 960
law 973
subst 962 835 20 972 974
+ 0 841
= 842 976
spec 52 8 232
refl 836
law 979
subst 977 325 1 978 980
subst 959 960 954 975 981
subst 959 954 20 955 982
refl 956
law 984
subst 958 836 20 983 985
+ 0 842
= 951 987
refl 837
law 989
subst 988 51 1 822 990
subst 953 956 954 986 991
subst 953 954 20 955 992
subst 952 837 20 993 990
mp 937 950 994
subst 834 838 328 936 995
spec 193 20 232
subst 564 588 328 996 997
mp 560 833 998
subst 321 329 319 559 999
refl 304
law 1001
subst 320 304 319 1000 1002
+ 314 326
+ 51 1004
+ 1005 591
+ 1004 590
= 1007 318
+ 315 338
+ 1009 598
= 1010 342
+ 51 1009
+ 1012 603
= 1013 347
imp 1011 1014
imp 333 1015
+ 337 355
+ 1017 609
= 1018 8
+ 51 1017
+ 1020 614
= 1021 362
imp 1019 1022
imp 333 1023
all 1024
+ 354 372
+ 1026 621
= 1027 8
+ 51 1026
+ 1029 626
= 1030 213
imp 1028 1031
imp 367 1032
all 1033
all 1034
* 54 202
+ 1036 54
+ 371 1037
+ 1038 96
= 1039 8
+ 51 1038
+ 1041 390
= 1042 213
imp 1040 1043
imp 367 1044
all 1045
all 1046
all 1047
spec 406 1004 419
spec 1048 590 1049
spec 1035 1 1050
spec 1025 318 1051
spec 1016 0 1052
mp 333 1053 425
+ 326 322
= 1055 317
+ 338 335
= 1057 341
+ 55 338
+ 1059 655
= 1060 436
imp 1058 1061
imp 430 1062
+ 355 352
= 1064 8
+ 55 355
+ 1066 663
= 1067 445
imp 1065 1068
imp 430 1069
all 1070
+ 372 369
= 1072 8
+ 55 372
+ 1074 672
= 1075 213
imp 1073 1076
imp 450 1077
all 1078
all 1079
+ 1037 96
= 1081 8
+ 55 1037
+ 1083 390
= 1084 213
imp 1082 1085
imp 450 1086
all 1087
all 1088
all 1089
spec 479 326 492
spec 1090 322 1091
spec 1080 54 1092
spec 1071 317 1093
spec 1063 8 1094
mp 430 1095 498
+ 505 504
= 1097 507
imp 501 1098
imp 430 1099
= 1097 445
imp 511 1101
imp 430 1102
all 1103
= 1097 213
imp 511 1105
imp 450 1106
all 1107
all 1108
+ 505 390
= 1110 213
imp 523 1111
imp 450 1112
all 1113
all 1114
all 1115
spec 479 54 492
spec 1116 54 1117
spec 1109 54 1118
spec 1104 316 1119
spec 1100 20 1120
mp 430 1121 498
mp 501 1122 556
mp 1056 1096 1123
mp 1008 1054 1124
= 305 1005
+ 325 1009
= 255 1127
+ 1127 0
= 312 1129
imp 749 1130
imp 1128 1131
= 272 8
+ 272 54
= 1134 11
imp 749 1135
imp 1133 1136
all 1137
= 291 8
+ 291 20
= 1140 11
imp 183 1141
imp 1139 1142
all 1143
all 1144
spec 190 305 232
spec 1145 54 1146
spec 1138 1005 1147
spec 1132 591 1148
= 255 0
+ 54 21
+ 54 184
= 1152 0
+ 314 835
+ 51 1154
+ 591 1155
+ 590 1154
= 1157 1004
+ 315 841
+ 598 1159
= 1160 1009
+ 51 1159
+ 603 1162
= 1163 1012
imp 1161 1164
imp 333 1165
+ 337 850
+ 609 1167
= 1168 8
+ 51 1167
+ 614 1170
= 1171 362
imp 1169 1172
imp 333 1173
all 1174
+ 354 860
+ 621 1176
= 1177 8
+ 51 1176
+ 626 1179
= 1180 213
imp 1178 1181
imp 367 1182
all 1183
all 1184
spec 644 1154 645
spec 1185 1 1186
spec 1175 1004 1187
spec 1166 0 1188
mp 333 1189 425
+ 55 841
+ 655 1191
= 1192 1059
imp 879 1193
imp 503 1194
+ 55 850
+ 663 1196
= 1197 445
imp 886 1198
imp 503 1199
all 1200
+ 55 860
+ 672 1202
= 1203 213
imp 894 1204
imp 516 1205
all 1206
all 1207
spec 687 835 688
spec 1208 54 1209
spec 1201 326 1210
spec 1195 8 1211
mp 503 1212 546
mp 877 1213 934
mp 1158 1190 1214
= 21 1155
= 184 0
= 1152 729
imp 1217 1218
imp 728 1219
= 206 0
+ 54 206
= 1222 11
imp 1221 1223
imp 733 1224
all 1225
spec 743 21 744
spec 1226 591 1227
spec 1220 1155 1228
mp 726 1229 780
+ 837 594
+ 836 593
= 1232 1154
+ 842 600
= 1234 1159
+ 845 604
= 1236 1162
imp 1235 1237
imp 333 1238
+ 851 611
= 1240 8
+ 854 615
= 1242 362
imp 1241 1243
imp 333 1244
all 1245
+ 861 623
= 1247 8
+ 864 627
= 1249 213
imp 1248 1250
imp 367 1251
all 1252
all 1253
+ 1036 1
+ 368 1255
+ 1256 96
= 1257 8
+ 51 1256
+ 1259 390
= 1260 213
imp 1258 1261
imp 367 1262
all 1263
all 1264
all 1265
spec 406 836 419
spec 1266 593 1267
spec 1254 1 1268
spec 1246 1154 1269
spec 1239 0 1270
mp 333 1271 425
+ 835 592
= 1273 835
+ 841 599
= 1275 841
+ 880 656
= 1277 1191
imp 1276 1278
imp 503 1279
+ 850 610
= 1281 8
+ 887 664
= 1283 445
imp 1282 1284
imp 503 1285
all 1286
+ 860 622
= 1288 8
+ 895 673
= 1290 213
imp 1289 1291
imp 516 1292
all 1293
all 1294
+ 1255 96
= 1296 8
+ 51 1255
+ 1298 524
= 1299 213
imp 1297 1300
imp 516 1301
all 1302
all 1303
all 1304
spec 539 835 540
spec 1305 592 1306
spec 1295 54 1307
spec 1287 835 1308
spec 1280 8 1309
mp 503 1310 546
+ 915 694
= 1312 915
imp 333 1313
imp 430 1314
= 332 8
= 1312 445
imp 1316 1317
imp 430 1318
all 1319
= 1312 213
imp 1316 1321
imp 450 1322
all 1323
all 1324
+ 1 96
= 1326 8
+ 915 390
= 1328 213
imp 1327 1329
imp 450 1330
all 1331
all 1332
all 1333
spec 479 1 492
spec 1334 1 1335
spec 1325 54 1336
spec 1320 1 1337
spec 1315 20 1338
mp 430 1339 498
mp 333 1340 425
mp 1274 1311 1341
mp 1233 1272 1342
= 96 951
+ 951 0
= 184 1345
imp 183 1346
imp 1344 1347
= 111 8
= 206 11
imp 734 1350
imp 1349 1351
all 1352
= 203 8
+ 203 20
= 1355 11
imp 183 1356
imp 1354 1357
all 1358
all 1359
spec 190 20 232
spec 1360 8 1361
spec 1353 837 1362
spec 1348 594 1363
mp 937 1364 994
mp 725 1365 828
subst 1217 1231 1155 1343 1366
mp 1216 1230 1367
subst 1153 1156 1005 1215 1368
spec 193 21 232
subst 1150 1151 1005 1369 1370
mp 1126 1149 1371
mp 726 1372 780
subst 313 1006 319 1125 1373
subst 313 319 304 1003 1374
mp 310 311 1375
intro 1376
mp 271 308 1377
= 131 96
imp 1379 83
all 1380
imp 1381 83
= 235 111
imp 1383 83
all 1384
imp 1385 83
+ 111 8
= 279 1387
imp 1388 83
all 1389
imp 1390 83
imp 246 1391
imp 1386 1392
= 242 203
imp 1394 83
all 1395
imp 1396 83
+ 576 0
+ 203 8
= 1398 1399
imp 1400 83
all 1401
imp 1402 83
imp 92 1403
imp 1397 1404
all 1405
s 203
+ 1407 0
= 1408 96
imp 1409 83
all 1410
imp 1411 83
+ 1407 20
+ 1413 0
= 1414 119
imp 1415 83
all 1416
imp 1417 83
imp 92 1418
imp 1412 1419
all 1420
all 1421
spec 128 9 232
spec 1422 20 1423
spec 1406 130 1424
spec 1393 8 1425
mp 1382 1426 232
mp 239 1427 232
mp 267 1378 1428
mp 260 261 1429
intro 1430
mp 240 254 1431
mp 227 232 1432
mp 228 233 1433
intro 1434
imp 231 83
imp 229 1436
mp 231 232 232
intro 1438
intro 1439
mp 1437 232 1440
intro 1441
dne 1442
mp 231 1435 1443
intro 1444
mp 229 232 232
intro 1446
intro 1447
mp 1437 232 1448
intro 1449
dne 1450
mp 229 1445 1451
intro 1452
intro 1453
gen 1454
gen 1455
gen 1456
intro 1457
v n7
* 1459 8
+ 1460 203
* 202 8
+ 1462 111
+ 1461 1463
= 1464 0
* 204 0
+ 1466 206
+ 1459 202
* 1468 8
+ 1469 290
= 1470 0
+ 70 206
* 96 8
+ 1473 290
+ 1473 0
= 1474 1475
refl 1472
law 1477
subst 1476 206 8 232 1478
+ 64 290
= 1470 1480
refl 1467
law 1482
subst 1481 204 20 232 1483
subst 1471 1472 213 1479 1484
* 0 203
* 0 202
+ 96 111
+ 1487 1488
+ 1486 1489
= 0 1470
+ 1486 1487
+ 1492 1488
* 8 202
* 8 1459
+ 1494 1495
+ 1496 0
+ 1495 0
+ 1494 1498
= 1497 1499
* 20 1459
+ 1501 8
+ 1502 0
+ 1501 11
= 1503 1504
all 1505
spec 26 1486 232
spec 1506 1487 1507
spec 1500 1488 1508
+ 1492 206
+ 1496 290
= 1511 1497
+ 203 0
+ 0 203
= 1513 1514
spec 18 111 232
spec 1515 96 1516
refl 1510
law 1518
subst 1512 206 1488 1517 1519
+ 0 290
= 1470 1521
= 1469 0
+ 203 202
* 1524 0
+ 202 1459
* 1526 8
= 1527 0
+ 210 208
+ 1462 1460
= 1530 0
+ 1486 208
+ 1494 1460
+ 1494 0
= 1533 1534
* 1459 0
* 0 1459
= 1536 1537
spec 66 202 232
spec 1538 0 1539
refl 1532
law 1541
subst 1535 208 1487 1540 1542
+ 0 1460
= 1530 1544
= 208 1487
spec 66 203 232
spec 1546 0 1547
refl 1529
law 1549
subst 1545 210 1486 1548 1550
subst 1531 1532 1492 1543 1551
* 1526 0
+ 208 1536
= 1553 1554
+ 1459 8
* 1556 0
+ 1536 59
= 1557 1558
all 1559
spec 80 203 232
spec 1560 202 1561
spec 1555 0 1562
subst 1528 1529 1492 1552 1563
= 1469 64
+ 1459 0
+ 0 1459
= 1566 1567
spec 18 202 232
spec 1568 203 1569
refl 1466
law 1571
subst 1565 204 1524 1570 1572
subst 1523 1525 1492 1564 1573
subst 1522 1466 1492 1574 1483
subst 1471 1510 1493 1520 1575
subst 1471 1493 1490 1509 1576
subst 1491 1467 1490 1577 1483
+ 1487 111
+ 1486 96
+ 1579 1580
+ 1495 203
+ 1494 111
+ 1582 1583
= 1584 0
+ 1486 1488
+ 1487 1586
+ 1495 1534
= 1588 1499
v n8
* 20 1590
+ 1591 11
+ 1591 0
+ 8 1593
= 1592 1594
all 1595
spec 37 1487 232
spec 1596 1486 1597
spec 1589 1488 1598
+ 111 1580
+ 1487 1600
+ 203 1583
+ 1495 1602
= 1603 1498
= 1602 0
+ 1486 206
+ 1494 290
= 1607 1534
refl 1606
law 1609
subst 1608 206 1488 1517 1610
+ 203 1534
+ 1494 1513
= 1612 1613
+ 202 11
+ 202 0
+ 8 1616
= 1615 1617
all 1618
spec 37 111 232
spec 1619 1486 1620
spec 1614 96 1621
subst 1605 1606 1586 1611 1622
refl 1601
law 1624
subst 1604 1600 1586 1623 1625
+ 1582 0
+ 1495 1513
= 1627 1628
+ 1591 8
+ 1630 0
= 1631 1592
all 1632
spec 26 1487 232
spec 1633 111 1634
spec 1629 1580 1635
subst 1585 1601 1587 1626 1636
subst 1585 1587 1490 1599 1637
+ 1579 211
+ 1582 1463
= 1640 1627
+ 0 111
= 1463 1642
refl 211
law 1644
subst 1643 210 1486 1548 1645
refl 1639
law 1647
subst 1641 211 1580 1646 1648
+ 0 1463
= 1464 1650
= 1461 1514
refl 209
law 1653
subst 1652 208 1487 1540 1654
refl 212
law 1656
subst 1651 209 1579 1655 1657
subst 1465 1639 1581 1649 1658
subst 1465 1581 1490 1638 1659
subst 1465 1490 1467 1578 1660
subst 1465 1467 213 1485 1661
intro 1662
intro 1663
gen 1664
gen 1665
gen 1666
gen 1667
gen 1668
gen 1669
gen 1670
mp 223 1458 1671
intro 1672
+ 334 8
= 0 1674
= 1674 0
spec 6 0 232
= 1674 16
refl 196
law 1679
subst 1678 195 1 801 1680
subst 1676 5 0 1677 1681
subst 1675 196 0 1682 1680
subst 183 0 196 1683 232
intro 1684
gen 1685
gen 1686
gen 1687
mp 201 1673 1688
intro 1689
= 9 0
+ 0 54
spec 18 0 232
spec 17 54 1693
+ 8 54
= 0 1695
= 1695 0
s 2
s 791
= 1699 147
add0 0
law 1701
refl 1698
law 1703
subst 1700 2 0 1702 1704
addS 0 1
law 1706
subst 1697 1698 147 1705 1707
refl 1692
law 1709
subst 1696 1692 147 1708 1710
subst 1691 1692 192 1694 1711
gen 1712
mp 194 1690 1713
intro 1714
+ 8 20
+ 20 96
= 1717 28
refl 1716
law 1719
subst 1718 20 0 232 1720
+ 0 96
= 206 1722
refl 184
law 1724
subst 1723 96 8 232 1725
subst 1221 1716 11 1721 1726
intro 1727
intro 1728
gen 1729
gen 1730
gen 1731
gen 1732
mp 191 1715 1733
intro 1734
imp 158 83
spec 176 0 232
spec 175 8 1737
mp 1736 1738 232
mp 166 232 1739
intro 1740
dne 1741
intro 1742
gen 1743
gen 1744
mp 181 1735 1745
intro 1746
imp 228 83
spec 169 0 232
spec 168 8 1749
imp 105 83
= 11 96
imp 1752 83
all 1753
imp 1754 83
imp 1751 1755
spec 160 8 232
spec 1756 0 1757
mp 154 1758 232
mp 158 1750 1759
imp 183 105
spec 94 8 232
spec 1761 0 1762
refl 0
law 1764
subst 228 0 8 232 1765
mp 88 1763 1766
mp 92 232 1767
intro 1768
mp 1748 1760 1769
intro 1770
gen 1771
gen 1772
mp 177 1747 1773
intro 1774
spec 152 0 232
mp 146 1776 232
= 242 96
imp 1778 83
all 1779
imp 1780 83
spec 1779 0 232
+ 241 8
= 1783 0
= 0 96
= 0 117
refl 119
law 1787
subst 1786 119 20 232 1788
refl 20
law 1790
subst 1785 20 119 1789 1791
= 1783 112
refl 8
law 1794
subst 230 8 147 232 1795
+ 54 1722
+ 96 147
+ 111 9
= 0 1799
= 1799 0
+ 96 192
+ 111 587
= 1803 0
+ 54 97
+ 54 1387
= 1806 192
= 112 1642
spec 18 96 232
spec 1808 0 1809
refl 1805
law 1811
subst 1807 97 1722 1810 1812
+ 111 192
+ 54 112
= 1814 1815
+ 203 11
+ 8 1513
= 1817 1818
all 1819
spec 37 96 232
spec 1820 54 1821
spec 1816 0 1822
subst 1804 1805 1797 1813 1823
= 1799 112
refl 1798
law 1826
subst 1825 147 192 1712 1827
subst 1801 1802 1797 1824 1828
subst 1800 1798 1797 1829 1827
+ 522 0
+ 942 8
= 1832 0
+ 942 0
= 1834 1815
+ 587 0
+ 54 11
= 1836 1837
all 1838
spec 26 54 232
spec 1839 96 1840
spec 1835 0 1841
subst 1833 1805 1797 1813 1842
= 1783 16
+ 96 54
spec 1808 54 1809
+ 111 54
= 0 1847
= 1847 0
+ 96 1
s 1850
+ 111 1
s 1852
= 1853 147
add0 96
law 1855
refl 1851
law 1857
subst 1854 1850 96 1856 1858
addS 96 1
law 1860
subst 1849 1851 234 1859 1861
refl 1845
law 1863
subst 1848 1845 234 1862 1864
subst 570 1845 522 1846 1865
refl 235
law 1867
subst 1844 234 522 1866 1868
subst 1784 1831 1797 1843 1869
subst 1784 1797 1798 1830 1870
subst 1793 147 8 1796 1871
subst 1784 119 20 1792 1872
mp 236 1782 1873
intro 1874
mp 1781 232 1875
intro 1876
gen 1877
mp 150 1777 1878
intro 1879
dne 1880
mp 239 232 1881
intro 1882
= 96 97
subst 228 0 1 232 1765
= 0 1850
refl 964
law 1887
subst 1886 964 20 966 1888
subst 1884 1 0 1885 1889
subst 734 28 8 232 1890
mp 40 232 1891
intro 1892
dne 1893
mp 239 232 1894
intro 1895
mp 146 1883 1896
intro 1897
dne 1898
mp 239 232 1899
intro 1900
gen 1901
mp 91 232 1902
intro 1903
dne 1904
intro 1905
intro 1906
gen 1907
gen 1908
mp 170 1775 1909
intro 1910
= 11 130
imp 1912 83
all 1913
imp 1914 83
imp 178 1915
all 1916
imp 160 1917
all 1918
imp 86 83
= 11 1
imp 1921 83
all 1922
imp 1923 83
imp 1920 1924
all 1925
ind 160
spec 86 0 232
mp 86 232 1928
intro 1929
dne 1930
intro 1931
gen 1932
mp 1926 1927 1933
= 28 234
imp 1935 83
all 1936
imp 1937 83
= 11 241
imp 1939 83
all 1940
imp 1941 83
spec 137 0 232
spec 136 20 1943
= 112 8
imp 1945 83
all 1946
imp 1947 83
imp 1948 83
imp 1949 251
spec 1950 0 232
= 242 9
imp 1952 83
all 1953
imp 1954 83
imp 1948 1955
spec 137 20 232
spec 1956 0 1957
mp 105 1958 232
subst 246 147 8 1796 1959
mp 239 232 1960
intro 1961
mp 1751 1951 1962
mp 1755 1944 1963
subst 1942 147 8 1796 1964
mp 1938 232 1965
intro 1966
gen 1967
mp 150 1777 1968
intro 1969
dne 1970
mp 1915 232 1971
intro 1972
= 11 234
imp 1974 83
all 1975
imp 1976 83
spec 86 9 232
subst 1977 1 0 1885 1978
mp 1915 232 1979
intro 1980
mp 146 1973 1981
intro 1982
dne 1983
intro 1984
gen 1985
intro 1986
gen 1987
mp 1919 1934 1988
mp 161 1911 1989
intro 1990
= 147 1
imp 1992 83
= 9 147
imp 1994 83
all 1995
imp 1996 83
imp 1993 1997
imp 152 1998
all 1999
= 1 1
imp 2001 83
= 1 147
imp 2003 83
all 2004
imp 2005 83
imp 2002 2006
ind 152
refl 1
law 2009
mp 2001 232 2010
intro 2011
dne 2012
intro 2013
mp 2007 2008 2014
= 147 147
spec 1995 0 232
refl 147
law 2018
mp 2016 2017 2019
intro 2020
intro 2021
intro 2022
gen 2023
mp 2000 2015 2024
mp 153 1991 2025
intro 2026
nz 0
law 2028
+ 8 147
= 2030 791
+ 0 9
= 2032 2
= 9 1
imp 2033 2034
+ 0 130
= 2036 16
= 130 8
imp 2037 2038
all 2039
spec 49 147 232
spec 2040 1 2041
spec 2035 8 2042
+ 20 9
= 2044 0
+ 130 8
= 2046 0
= 0 964
refl 791
law 2049
subst 2048 791 8 793 2050
subst 2047 8 791 2051 232
+ 54 16
= 0 2046
+ 588 8
= 2055 0
= 1151 192
= 28 45
spec 18 8 232
spec 2058 0 2059
refl 1837
law 2061
subst 2057 11 16 2060 2062
+ 588 0
+ 54 28
= 2064 2065
spec 1839 8 1840
spec 2066 0 2067
subst 2056 1837 2053 2063 2068
= 2046 16
spec 2058 54 2059
+ 20 54
= 0 2072
= 2072 0
s 964
= 2075 147
refl 1699
law 2077
subst 2076 791 8 793 2078
addS 8 1
law 2080
subst 2074 1699 9 2079 2081
refl 1695
law 2083
subst 2073 1695 9 2082 2084
subst 586 1695 587 2071 2085
refl 10
law 2087
subst 2070 9 587 2086 2088
subst 2047 1836 2053 2069 2089
subst 2054 10 2053 2090 2088
+ 8 192
+ 20 587
= 2093 0
+ 20 192
= 2095 2065
+ 96 11
+ 8 97
= 2097 2098
all 2099
spec 37 8 232
spec 2100 54 2101
spec 2096 0 2102
subst 2094 1837 2053 2063 2103
= 2044 28
refl 2030
law 2106
subst 2105 147 192 1712 2107
subst 2045 2092 2053 2104 2108
subst 2045 2053 10 2091 2109
subst 2045 10 791 2052 2110
mp 2031 2043 2111
mp 1992 2029 2112
mp 83 232 2113
intro 2114
gen 2115
mp 141 232 2116
intro 2117
dne 2118
intro 2119
gen 2120
mp 144 2027 2121
intro 2122
= 235 130
imp 2124 83
all 2125
imp 2126 83
spec 2125 0 232
+ 234 8
= 2129 147
= 0 119
refl 28
law 2132
subst 2131 28 8 232 2133
subst 230 8 28 2134 1795
= 2129 0
+ 54 45
s 28
s 119
= 0 2139
= 2139 0
+ 45 54
+ 8 96
+ 2143 54
= 2144 0
+ 0 588
= 2092 1837
spec 37 0 232
spec 36 54 2148
spec 2147 20 2149
+ 0 2072
+ 8 1845
= 2152 11
= 97 1722
spec 18 20 232
spec 2154 54 2155
refl 2151
law 2157
subst 2153 2072 588 2156 2158
+ 2143 0
= 2160 2098
spec 26 0 232
spec 25 20 2162
spec 2161 54 2163
subst 2145 2151 2146 2159 2164
subst 2145 2146 2137 2150 2165
s 45
= 0 2144
+ 45 1
s 2169
+ 2143 1
s 2171
= 2172 147
add0 45
law 2174
refl 2170
law 2176
subst 2173 2169 45 2175 2177
addS 45 1
law 2179
subst 2145 2170 2167 2178 2180
refl 2142
law 2182
subst 2168 2142 2167 2181 2183
= 2139 147
spec 2154 0 2155
refl 2138
law 2187
subst 2185 28 45 2186 2188
subst 2141 2167 2142 2184 2189
subst 2141 2142 2137 2166 2190
subst 2140 2138 2137 2191 2188
+ 522 8
= 2193 0
+ 54 119
= 2195 192
refl 2065
law 2197
subst 2196 28 45 2186 2198
= 1831 1805
spec 1839 20 1840
spec 2200 0 2201
subst 2194 2065 2137 2199 2202
= 2129 16
= 0 1845
= 1845 0
= 1851 147
refl 2075
law 2208
subst 2207 964 20 966 2209
addS 20 1
law 2211
subst 2206 2075 130 2210 2212
refl 2072
law 2214
subst 2205 2072 130 2213 2215
subst 564 2072 588 2156 2216
refl 131
law 2218
subst 2204 130 588 2217 2219
subst 2136 2064 2137 2203 2220
subst 2136 2137 2138 2192 2221
subst 2130 28 8 2135 2222
mp 132 2128 2223
intro 2224
mp 2127 232 2225
intro 2226
gen 2227
mp 91 232 2228
intro 2229
dne 2230
intro 2231
gen 2232
gen 2233
mp 138 2123 2234
intro 2235
+ 203 96
+ 2237 0
= 2238 117
imp 2239 83
all 2240
imp 2241 83
+ 202 111
+ 2243 0
= 2244 2237
imp 2245 83
all 2246
imp 2247 83
+ 2237 11
= 2249 117
spec 2246 11 232
+ 2243 21
= 2252 1722
= 0 203
+ 202 20
= 0 2255
refl 1399
law 2257
subst 2256 1399 111 232 2258
refl 111
law 2260
subst 2254 111 1399 2259 2261
+ 2255 0
= 2252 2263
= 0 1387
refl 97
law 2266
subst 2265 97 20 232 2267
subst 1785 20 97 2268 1791
= 2252 0
+ 96 203
+ 8 2271
+ 0 2272
+ 1399 97
+ 2255 1387
= 0 2275
= 2275 0
+ 8 203
+ 2278 1722
+ 20 202
+ 8 111
+ 2280 2281
= 2282 0
+ 0 2271
+ 8 2284
spec 2100 0 2101
spec 35 2271 2286
+ 203 1722
+ 8 2288
+ 202 2281
+ 20 2290
= 2291 28
= 2290 0
+ 0 2237
+ 8 2243
= 2295 11
+ 0 202
= 1616 2297
spec 18 203 232
spec 2298 96 2299
refl 2294
law 2301
subst 2296 2237 2271 2300 2302
+ 1459 11
+ 8 1566
= 2304 2305
all 2306
spec 37 203 232
spec 2307 0 2308
spec 1618 96 2309
subst 2293 2294 2284 2303 2310
refl 2289
law 2312
subst 2292 2288 2284 2311 2313
+ 2280 0
+ 20 1616
= 2315 2316
+ 119 0
= 2318 2097
all 2319
spec 26 8 232
spec 2320 203 2321
spec 2317 1722 2322
subst 2283 2289 2285 2314 2323
subst 2283 2285 2273 2287 2324
+ 2278 97
+ 2280 1387
= 2327 2315
refl 2326
law 2329
subst 2328 97 1722 1810 2330
+ 0 1387
= 2275 2332
spec 2298 8 2299
refl 2274
law 2335
subst 2333 1399 2278 2334 2336
subst 2277 2326 2279 2331 2337
subst 2277 2279 2273 2325 2338
subst 2276 2274 2273 2339 2336
+ 2271 16
+ 111 202
+ 2342 1716
= 2343 0
+ 0 2278
+ 96 2345
+ 8 2280
+ 111 2347
= 2348 0
+ 96 2278
+ 0 2350
+ 111 2280
+ 8 2352
= 2353 11
+ 111 28
+ 20 112
= 2355 2356
spec 1820 8 1821
spec 2357 203 2358
refl 2351
law 2360
subst 2354 2350 2272 2359 2361
+ 111 11
+ 8 112
= 2363 2364
spec 1820 0 1821
spec 2365 2278 2366
subst 2349 2351 2273 2362 2367
+ 203 16
+ 96 2369
+ 202 1716
+ 111 2371
= 2372 112
= 2371 0
+ 0 1399
+ 8 2255
= 2376 11
refl 2375
law 2378
subst 2377 1399 2278 2334 2379
spec 1618 8 2309
subst 2374 2375 2345 2380 2381
refl 2370
law 2383
subst 2373 2369 2345 2382 2384
+ 2342 0
+ 111 1616
= 2386 2387
+ 1399 0
= 2389 1817
all 2390
spec 26 96 232
spec 2391 203 2392
spec 2388 16 2393
subst 2344 2370 2346 2385 2394
subst 2344 2346 2273 2368 2395
+ 2271 11
+ 2342 21
= 2398 2386
refl 2397
law 2400
subst 2399 11 16 2060 2401
+ 0 21
= 2252 2403
refl 2249
law 2405
subst 2404 2237 2271 2300 2406
subst 2270 2397 2341 2402 2407
subst 2270 2341 2273 2396 2408
subst 2270 2273 2274 2340 2409
subst 2264 97 20 2269 2410
subst 2253 1399 111 2262 2411
mp 2250 2251 2412
intro 2413
mp 2248 232 2414
intro 2415
gen 2416
mp 100 232 2417
intro 2418
dne 2419
mp 2242 232 2420
intro 2421
gen 2422
mp 115 232 2423
intro 2424
dne 2425
intro 2426
intro 2427
gen 2428
gen 2429
gen 2430
gen 2431
mp 129 2236 2432
intro 2433
= 112 20
imp 2435 83
all 2436
imp 2437 83
= 1513 96
imp 2439 83
all 2440
imp 2441 83
= 2363 20
spec 2440 11 232
+ 203 21
= 2445 0
= 2445 16
= 0 111
= 0 1355
refl 1387
law 2450
subst 2449 1387 96 232 2451
refl 96
law 2453
subst 2448 96 1387 2452 2454
+ 0 2281
+ 1387 0
+ 1355 8
= 0 2458
= 2458 0
+ 2281 0
+ 20 203
+ 2462 8
= 2463 0
+ 8 1642
spec 35 111 2286
+ 20 1399
= 2467 28
spec 1515 0 1516
refl 2364
law 2470
subst 2468 112 1642 2469 2471
+ 2462 0
+ 20 1513
= 2473 2474
spec 2320 111 2321
spec 2475 0 2476
subst 2464 2364 2465 2472 2477
subst 2464 2465 2456 2466 2478
= 2458 16
spec 1515 8 1516
refl 2457
law 2482
subst 2480 1387 2281 2481 2483
subst 2460 2461 2456 2479 2484
subst 2459 2457 2456 2485 2483
+ 111 16
+ 203 1716
= 2488 0
+ 8 1355
= 2490 11
refl 2332
law 2492
subst 2491 1387 2281 2481 2493
spec 1619 0 1620
spec 1819 8 2495
subst 2489 2332 2456 2494 2496
= 2445 1513
refl 2363
law 2499
subst 2498 11 16 2060 2500
subst 2446 2487 2456 2497 2501
subst 2446 2456 2457 2486 2502
subst 2447 1387 96 2455 2503
subst 2446 97 20 2269 2504
mp 2443 2444 2505
intro 2506
mp 2442 232 2507
intro 2508
gen 2509
mp 100 232 2510
intro 2511
dne 2512
mp 2438 232 2513
intro 2514
gen 2515
mp 100 232 2516
intro 2517
dne 2518
intro 2519
intro 2520
gen 2521
gen 2522
gen 2523
mp 110 2434 2524
intro 2525
= 791 0
spec 90 1 232
= 964 0
subst 2529 8 0 232 793
mp 2527 2528 2530
intro 2531
intro 2532
gen 2533
gen 2534
mp 95 2526 2535
intro 2536
spec 84 0 232
mp 6 2538 1677
intro 2539
gen 2540
mp 87 2537 2541
intro 2542
* 184 8
= 2544 0
* 0 21
* 8 184
= 2547 0
* 0 20
+ 2549 64
* 8 96
* 8 20
+ 2551 2552
= 2553 0
+ 70 64
+ 1473 2552
= 2556 1475
spec 66 0 232
spec 65 8 2558
refl 2555
law 2560
subst 2557 64 59 2559 2561
+ 0 2552
= 2553 2563
spec 65 20 2558
refl 2550
law 2566
subst 2564 2549 70 2565 2567
subst 2554 2555 77 2562 2568
* 8 97
+ 2551 59
= 2570 2571
spec 74 0 232
spec 73 20 2573
spec 2572 8 2574
subst 2548 2550 77 2569 2575
* 184 0
* 0 184
= 2577 2578
spec 66 21 232
spec 2579 0 2580
subst 2545 2546 77 2576 2581
gen 2582
gen 2583
gen 2584
mp 81 2543 2585
intro 2586
* 20 2030
* 20 147
+ 69 2589
= 2588 2590
imp 72 2591
all 2592
* 8 2
* 8 1
+ 59 2595
= 2594 2596
ind 72
* 20 791
= 2599 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2603 2604
* 20 1
= 0 2606
mul0 8
law 2608
refl 2595
law 2610
subst 2607 2595 1 2609 2611
refl 2602
law 2613
subst 2605 1 2595 2612 2614
= 0 2603
add0 59
law 2617
subst 2616 2602 59 2618 2614
subst 2601 2602 2596 2615 2619
= 2599 70
refl 2594
law 2622
subst 2621 2 0 1702 2623
subst 2600 59 2596 2620 2624
mp 2597 2598 2625
* 96 2044
= 2627 0
* 20 12
* 96 305
= 2630 0
+ 68 20
* 96 21
+ 2633 96
= 2634 0
+ 71 20
* 96 20
+ 2637 1473
+ 2638 96
= 2639 0
+ 70 20
+ 69 2641
+ 1473 96
+ 2637 2643
+ 2637 0
= 2644 2645
* 96 9
= 0 2647
mulS 20 0
law 2649
refl 2589
law 2651
subst 2648 2589 2641 2650 2652
refl 2642
law 2654
subst 2646 2641 2589 2653 2655
+ 2638 0
+ 2637 1475
= 2657 2658
* 111 96
+ 2660 8
+ 2661 0
+ 2660 11
= 2662 2663
all 2664
spec 26 69 232
spec 2665 70 2666
spec 2659 20 2667
subst 2640 2642 2590 2656 2668
= 2634 1722
refl 2632
law 2671
subst 2670 68 71 232 2672
subst 2635 2636 2590 2669 2673
mulS 20 11
law 2675
subst 2631 2632 2590 2674 2676
* 96 0
= 2627 2678
addS 8 0
law 2680
refl 2588
law 2682
subst 2679 2030 12 2681 2683
subst 2628 2629 2590 2677 2684
intro 2685
gen 2686
mp 2593 2626 2687
gen 2688
gen 2689
mp 75 2587 2690
intro 2691
* 8 147
* 147 8
= 2693 2694
imp 65 2695
all 2696
* 0 1
= 2698 51
ind 65
= 2595 0
= 0 325
refl 51
law 2703
subst 2702 51 1 822 2704
mul0 0
law 2706
subst 2701 1 51 2705 2707
mp 2699 2700 2708
* 20 9
= 2710 0
+ 59 8
+ 69 20
= 2713 0
+ 64 8
* 9 20
= 0 2716
spec 62 0 232
spec 61 8 2718
refl 2694
law 2720
subst 2717 2694 2715 2719 2721
= 2713 45
refl 2712
law 2724
subst 2723 59 64 232 2725
subst 2714 2715 2694 2722 2726
mulS 8 0
law 2728
subst 2711 2712 2694 2727 2729
intro 2730
gen 2731
mp 2697 2709 2732
gen 2733
mp 67 2692 2734
intro 2735
* 9 147
+ 2693 147
= 2737 2738
imp 61 2739
all 2740
* 147 1
+ 2698 1
= 2742 2743
ind 61
* 9 1
= 2746 0
= 1 0
+ 2595 1
= 0 2749
add0 2698
law 2751
refl 2743
law 2753
subst 2750 2743 2698 2752 2754
= 0 2595
refl 2698
law 2757
subst 2756 2698 1 2707 2758
subst 2748 2698 2743 2755 2759
mul0 147
law 2761
subst 2747 1 2743 2760 2762
mp 2744 2745 2763
* 130 9
= 2765 0
+ 58 9
* 130 8
+ 2768 130
= 2769 0
+ 60 9
+ 69 8
+ 2772 130
= 2773 0
+ 60 8
s 2775
+ 2772 20
s 2777
= 2778 0
+ 2712 0
s 2780
+ 2713 8
s 2782
= 2783 0
+ 2712 147
+ 2713 9
= 2786 2032
= 0 2710
refl 2693
law 2789
subst 2788 2693 2712 2729 2790
refl 2785
law 2792
subst 2787 2712 2693 2791 2793
= 0 2786
addS 2712 0
law 2796
subst 2795 2785 2781 2797 2793
subst 2784 2785 2738 2794 2798
= 2778 147
+ 2772 0
+ 2604 8
= 2801 2802
+ 2637 8
+ 2804 0
+ 2645 8
= 2805 2806
all 2807
spec 32 59 232
spec 2808 0 2809
spec 2803 8 2810
refl 2776
law 2812
subst 2800 2775 2780 2811 2813
subst 2779 2781 2738 2799 2814
addS 60 8
law 2816
subst 2774 2776 2738 2815 2817
= 2769 2036
refl 2767
law 2820
subst 2819 58 60 232 2821
subst 2770 2771 2738 2818 2822
mulS 9 0
law 2824
subst 2766 2767 2738 2823 2825
intro 2826
gen 2827
mp 2741 2764 2828
gen 2829
mp 63 2736 2830
intro 2831
* 54 147
= 2833 147
imp 56 2834
all 2835
* 54 1
= 2837 1
ind 56
mul0 54
law 2840
mp 2838 2839 2841
* 54 9
= 2843 0
+ 314 54
= 2845 0
s 915
+ 314 1
s 2848
= 2849 0
s 55
s 314
= 2852 147
refl 2851
law 2854
subst 2853 55 0 232 2855
= 2849 147
add0 55
law 2858
refl 2847
law 2860
subst 2857 915 55 2859 2861
subst 2850 2851 147 2856 2862
addS 55 1
law 2864
subst 2846 2847 147 2863 2865
mulS 54 0
law 2867
subst 2844 505 147 2866 2868
intro 2869
gen 2870
mp 2836 2842 2871
mp 57 2832 2872
intro 2873
* 1 147
= 2875 1
imp 52 2876
all 2877
* 1 1
= 2879 1
ind 52
mul0 1
law 2882
mp 2880 2881 2883
* 1 9
= 2885 0
+ 325 1
= 2887 0
add0 51
law 2889
subst 2888 51 1 232 2890
mulS 1 0
law 2892
subst 2886 694 1 2891 2893
intro 2894
gen 2895
mp 2878 2884 2896
mp 53 2874 2897
intro 2898
= 97 28
= 96 20
imp 2900 2901
= 112 11
imp 2903 1349
all 2904
spec 43 20 232
spec 2905 8 2906
spec 2902 0 2907
= 119 0
= 2143 0
spec 17 8 1693
subst 2910 16 11 2911 232
subst 2909 45 11 2912 2186
mp 39 2908 2913
intro 2914
gen 2915
gen 2916
gen 2917
mp 50 2899 2918
intro 2919
+ 20 147
= 2921 2030
imp 2922 40
imp 41 2923
all 2924
= 791 2
imp 2926 88
ind 41
subst 2529 2 0 1702 232
subst 183 791 0 2929 2051
intro 2930
mp 2927 2928 2931
= 2138 12
inj 28 11
law 2934
+ 96 9
= 2936 0
subst 2937 2030 12 2681 232
= 0 2936
addS 20 0
law 2940
refl 2921
law 2942
subst 2939 2921 2138 2941 2943
subst 2141 2921 12 2938 2944
mp 2933 2935 2945
mp 39 232 2946
intro 2947
intro 2948
gen 2949
mp 2925 2932 2950
gen 2951
gen 2952
mp 44 2920 2953
intro 2954
+ 96 21
= 2956 0
+ 184 8
= 2958 0
+ 1716 0
+ 1717 0
+ 20 97
= 2961 2962
spec 2320 20 2321
spec 2963 0 2964
= 2958 16
spec 2154 8 2155
refl 22
law 2968
subst 2966 21 1716 2967 2969
subst 2959 2960 34 2965 2970
= 0 2958
+ 184 0
+ 96 28
= 2973 2974
= 2457 2363
all 2976
spec 26 20 232
spec 2977 8 2978
spec 2975 0 2979
subst 2972 22 23 2980 2969
subst 2957 22 34 2971 2981
gen 2982
gen 2983
gen 2984
mp 38 2955 2985
intro 2986
+ 20 16
+ 119 20
= 0 2989
spec 2977 0 2978
spec 2319 8 2991
refl 29
law 2993
subst 2990 29 2988 2992 2994
= 2956 97
refl 23
law 2997
subst 2996 11 16 2060 2998
subst 2957 2988 29 2995 2999
subst 2959 23 29 3000 2980
gen 3001
gen 3002
gen 3003
mp 33 2987 3004
intro 3005
+ 21 147
+ 20 2030
= 3007 3008
imp 24 3009
all 3010
+ 11 1
+ 8 2
= 3012 3013
ind 24
+ 21 1
= 3016 0
= 21 28
= 0 791
refl 2
law 3020
subst 3019 2 0 1702 3021
refl 11
law 3023
subst 3018 0 2 3022 3024
add0 11
law 3026
subst 3017 11 3013 3025 3027
mp 3014 3015 3028
+ 184 9
= 3030 0
s 22
s 2958
= 3033 0
s 23
s 2956
= 3036 0
+ 20 12
+ 96 305
= 3039 97
= 0 2044
subst 3041 2030 12 2681 2107
refl 3038
law 3043
subst 3040 12 2030 3042 3044
= 0 3039
addS 20 11
law 3047
subst 3046 3038 3035 3048 3044
subst 3037 3038 3008 3045 3049
= 3033 147
refl 3032
law 3052
subst 3051 22 23 232 3053
subst 3034 3035 3008 3050 3054
addS 21 0
law 3056
subst 3031 3032 3008 3055 3057
intro 3058
gen 3059
mp 3011 3029 3060
gen 3061
gen 3062
mp 27 3006 3063
intro 3064
+ 147 8
= 2030 3066
imp 17 3067
all 3068
= 2 5
ind 17
= 0 785
refl 5
law 3073
subst 3072 5 0 1677 3074
subst 2527 0 5 3075 1702
mp 3070 3071 3076
= 305 0
s 16
+ 9 20
= 0 3080
spec 14 0 232
spec 13 8 3082
refl 3066
law 3084
subst 3081 3066 3079 3083 3085
= 305 147
refl 12
law 3088
subst 3087 11 16 232 3089
subst 3078 3079 3066 3086 3090
subst 2045 12 3066 3091 2681
intro 3092
gen 3093
mp 3069 3077 3094
gen 3095
mp 19 3065 3096
intro 3097
+ 9 147
s 2030
= 3099 3100
imp 13 3101
all 3102
+ 147 1
= 3104 1698
ind 13
+ 9 1
= 3107 0
subst 1994 0 2 3022 2019
add0 147
law 3110
subst 3108 147 1698 3109 3111
mp 3105 3106 3112
+ 130 9
= 3114 0
s 10
s 2046
= 3117 0
s 12
s 305
= 3120 147
refl 3119
law 3122
subst 3121 12 2030 3042 3123
= 3117 147
refl 3116
law 3126
subst 3125 10 12 232 3127
subst 3118 3119 3100 3124 3128
addS 9 0
law 3130
subst 3115 3116 3100 3129 3131
intro 3132
gen 3133
mp 3103 3113 3134
gen 3135
mp 15 3098 3136
intro 3137
+ 1 147
= 3139 147
imp 6 3140
all 3141
ind 6
mp 333 3143 799
+ 1 9
= 3145 0
s 5
s 785
= 3148 147
refl 3147
law 3150
subst 3149 5 0 232 3151
addS 1 0
law 3153
subst 3146 3147 147 3152 3154
intro 3155
gen 3156
mp 3142 3144 3157
mp 7 3138 3158
intro 3159
gen 1702
mp 4 3160 3161"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)))))) :=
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
