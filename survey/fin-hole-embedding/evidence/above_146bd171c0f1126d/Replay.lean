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
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
s 10
= 2 18
imp 17 19
imp 20 6
imp 12 21
imp 22 6
s 4
+ 24 2
= 25 1
imp 26 6
all 27
imp 28 6
imp 29 19
imp 23 30
all 31
all 32
all 33"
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
= 131 96
imp 224 83
all 225
imp 226 83
= 0 8
imp 227 228
= 0 9
imp 101 230
hyp
intro 232
imp 227 83
s 96
+ 235 0
= 236 8
imp 237 83
all 238
imp 239 83
imp 240 83
= 11 96
imp 242 83
all 243
imp 244 83
imp 241 245
spec 180 8 232
spec 246 20 247
+ 130 96
s 249
+ 250 0
= 251 249
imp 252 83
all 253
imp 254 83
+ 9 20
spec 143 256 232
+ 235 130
+ 258 0
= 259 249
imp 260 83
all 261
imp 262 83
= 251 258
imp 264 83
all 265
imp 266 83
+ 235 111
s 268
+ 269 0
s 111
+ 271 235
= 270 272
imp 273 83
all 274
imp 275 83
+ 272 0
= 277 8
imp 278 83
all 279
imp 280 83
= 270 8
imp 282 83
all 283
imp 284 83
imp 281 285
imp 276 286
+ 271 203
s 288
+ 289 0
= 290 20
imp 291 83
all 292
imp 293 83
= 290 8
imp 295 83
all 296
imp 297 83
imp 92 298
imp 294 299
all 300
+ 130 9
s 256
spec 109 303 232
spec 301 302 304
spec 287 256 305
+ 303 1
= 307 302
spec 265 1 232
+ 250 1
= 310 0
* 54 8
* 54 20
s 54
+ 313 314
+ 312 315
+ 51 316
= 0 258
= 258 0
* 1 8
+ 313 54
+ 320 321
+ 51 322
+ 195 54
+ 312 324
+ 51 325
+ 323 326
+ 322 325
= 328 316
+ 1 1
= 330 1
* 54 96
+ 332 54
+ 195 333
* 1 96
+ 335 54
+ 313 336
+ 334 337
+ 332 314
+ 313 339
= 338 340
+ 51 334
+ 51 337
+ 342 343
+ 51 340
= 344 345
imp 341 346
imp 331 347
* 54 111
+ 349 54
+ 335 350
* 1 111
+ 352 54
+ 332 353
+ 351 354
= 355 8
+ 51 351
+ 51 354
+ 357 358
+ 51 8
= 359 360
imp 356 361
imp 331 362
all 363
= 330 20
* 54 203
+ 366 54
+ 352 367
* 1 203
+ 369 54
+ 349 370
+ 368 371
= 372 8
+ 51 368
+ 51 371
+ 374 375
= 376 213
imp 373 377
imp 365 378
all 379
all 380
* 54 202
+ 382 54
+ 369 383
+ 384 96
= 385 8
+ 51 384
+ 51 96
+ 387 388
= 389 213
imp 386 390
imp 365 391
all 392
all 393
all 394
+ 51 111
+ 396 388
= 397 213
imp 207 398
imp 365 399
all 400
all 401
all 402
all 403
+ 1 203
= 405 20
+ 396 211
= 407 213
imp 207 408
imp 406 409
all 410
all 411
all 412
all 413
all 414
spec 222 1 232
spec 415 1 416
spec 404 322 417
spec 395 325 418
spec 381 1 419
spec 364 316 420
spec 348 0 421
spec 3 1 232
mp 331 422 423
+ 321 324
= 425 315
+ 1 54
= 427 54
+ 333 336
= 429 339
+ 51 333
+ 55 336
+ 431 432
+ 55 339
= 433 434
imp 430 435
imp 428 436
+ 350 353
= 438 8
+ 51 350
+ 55 353
+ 440 441
+ 55 8
= 442 443
imp 439 444
imp 428 445
all 446
= 427 20
+ 367 370
= 449 8
+ 51 367
+ 55 370
+ 451 452
= 453 213
imp 450 454
imp 448 455
all 456
all 457
+ 383 96
= 459 8
+ 51 383
+ 55 96
+ 461 462
= 463 213
imp 460 464
imp 448 465
all 466
all 467
all 468
+ 396 462
= 470 213
imp 207 471
imp 448 472
all 473
all 474
all 475
all 476
spec 415 54 416
spec 477 321 478
spec 469 324 479
spec 458 54 480
spec 447 315 481
spec 437 8 482
spec 6 54 232
mp 428 483 484
+ 54 54
= 486 314
+ 54 1
= 488 54
+ 55 54
+ 51 54
+ 490 491
+ 55 314
= 492 493
imp 487 494
imp 489 495
= 486 8
= 492 443
imp 497 498
imp 489 499
all 500
= 488 20
= 492 213
imp 497 503
imp 502 504
all 505
all 506
+ 54 96
= 508 8
+ 490 388
= 510 213
imp 509 511
imp 502 512
all 513
all 514
all 515
+ 55 111
+ 517 388
= 518 213
imp 207 519
imp 502 520
all 521
all 522
all 523
all 524
+ 54 203
= 526 20
+ 517 211
= 528 213
imp 207 529
imp 527 530
all 531
all 532
all 533
all 534
all 535
spec 222 54 232
spec 536 1 537
spec 525 54 538
spec 516 54 539
spec 507 54 540
spec 501 314 541
spec 496 20 542
spec 3 54 232
mp 489 543 544
= 486 0
s 488
= 547 147
refl 547
law 549
subst 548 488 54 544 550
addS 54 1
law 552
subst 546 547 314 551 553
mp 487 545 554
mp 426 485 555
mp 329 424 556
= 9 326
= 130 323
+ 320 334
= 235 560
= 130 0
+ 560 0
= 258 563
imp 562 564
imp 561 565
= 271 8
= 235 0
= 272 11
imp 568 569
imp 567 570
all 571
s 203
= 573 8
+ 573 20
= 575 11
imp 183 576
imp 574 577
all 578
all 579
spec 190 130 232
spec 580 9 581
spec 572 323 582
spec 566 326 583
+ 54 20
= 508 0
+ 320 324
+ 51 587
+ 313 1
+ 320 589
+ 51 590
+ 588 591
+ 587 590
= 593 322
+ 195 336
+ 332 1
+ 195 596
+ 595 597
= 598 334
+ 51 595
+ 51 597
+ 600 601
= 602 342
imp 599 603
imp 331 604
+ 335 353
+ 349 1
+ 335 607
+ 606 608
= 609 8
+ 51 606
+ 51 608
+ 611 612
= 613 360
imp 610 614
imp 331 615
all 616
+ 352 370
+ 366 1
+ 352 619
+ 618 620
= 621 8
+ 51 618
+ 51 620
+ 623 624
= 625 213
imp 622 626
imp 365 627
all 628
all 629
* 1 202
+ 631 54
+ 369 632
+ 633 96
= 634 8
+ 51 633
+ 636 388
= 637 213
imp 635 638
imp 365 639
all 640
all 641
all 642
spec 404 587 417
spec 643 590 644
spec 630 1 645
spec 617 322 646
spec 605 0 647
mp 331 648 423
+ 324 589
= 650 321
+ 336 596
= 652 333
+ 51 336
+ 51 596
+ 654 655
= 656 431
imp 653 657
imp 331 658
+ 353 607
= 660 8
+ 51 353
+ 51 607
+ 662 663
= 664 360
imp 661 665
imp 331 666
all 667
+ 370 619
= 669 8
+ 51 370
+ 51 619
+ 671 672
= 673 213
imp 670 674
imp 365 675
all 676
all 677
+ 632 96
= 679 8
+ 51 632
+ 681 388
= 682 213
imp 680 683
imp 365 684
all 685
all 686
all 687
spec 404 324 417
spec 688 589 689
spec 678 1 690
spec 668 321 691
spec 659 8 692
mp 331 693 423
+ 55 1
+ 491 695
= 696 490
imp 489 697
imp 428 698
= 488 8
= 696 443
imp 700 701
imp 428 702
all 703
= 696 213
imp 700 705
imp 448 706
all 707
all 708
+ 491 462
= 710 213
imp 509 711
imp 448 712
all 713
all 714
all 715
spec 477 54 478
spec 716 1 717
spec 709 54 718
spec 704 54 719
spec 699 20 720
mp 428 721 484
mp 489 722 544
mp 651 694 723
mp 594 649 724
= 20 591
= 54 588
+ 320 595
= 54 728
= 96 0
+ 728 0
= 508 731
imp 730 732
imp 729 733
= 54 8
= 111 0
+ 54 111
= 737 11
imp 736 738
imp 735 739
all 740
= 585 11
imp 183 742
imp 735 743
all 744
all 745
spec 190 54 232
spec 746 20 747
spec 741 588 748
spec 734 591 749
= 54 587
= 54 0
+ 320 0
= 54 753
imp 752 754
spec 200 0 232
spec 199 54 756
spec 755 587 757
= 54 324
= 54 196
imp 752 760
+ 335 0
= 8 762
imp 88 763
all 764
spec 200 8 232
spec 765 54 766
spec 761 324 767
= 54 54
= 54 762
imp 752 770
+ 352 0
= 8 772
imp 88 773
all 774
spec 200 20 232
spec 775 54 776
spec 771 54 777
refl 54
law 779
mp 769 778 780
mp 759 768 781
mp 751 758 782
mp 727 750 783
+ 320 597
= 0 785
= 785 0
+ 1 20
spec 6 20 232
+ 1 590
+ 1 597
= 791 5
= 597 0
+ 1 589
+ 1 596
= 795 5
= 596 0
+ 20 1
add0 20
law 799
= 596 2
spec 56 20 232
refl 589
law 803
subst 801 313 20 802 804
subst 797 798 20 800 805
refl 794
law 807
subst 796 589 20 806 808
+ 0 596
= 597 810
spec 52 8 232
refl 590
law 813
subst 811 320 1 812 814
subst 793 794 788 809 815
subst 793 788 20 789 816
refl 790
law 818
subst 792 590 20 817 819
+ 0 597
= 785 821
spec 52 0 232
refl 591
law 824
subst 822 51 1 823 825
subst 787 790 788 820 826
subst 787 788 20 789 827
subst 786 591 20 828 825
mp 726 784 829
subst 586 592 323 725 830
spec 193 20 232
subst 568 585 323 831 832
mp 559 584 833
+ 54 8
= 585 0
+ 195 1
+ 312 837
+ 51 838
+ 588 839
+ 587 838
= 841 325
+ 335 1
+ 313 843
+ 595 844
= 845 337
+ 51 844
+ 600 847
= 848 343
imp 846 849
imp 331 850
+ 352 1
+ 332 852
+ 606 853
= 854 8
+ 51 853
+ 611 856
= 857 360
imp 855 858
imp 331 859
all 860
+ 369 1
+ 349 862
+ 618 863
= 864 8
+ 51 863
+ 623 866
= 867 213
imp 865 868
imp 365 869
all 870
all 871
spec 643 838 644
spec 872 1 873
spec 861 325 874
spec 851 0 875
mp 331 876 423
+ 324 837
= 878 324
+ 336 843
= 880 336
+ 55 843
+ 654 882
= 883 432
imp 881 884
imp 428 885
+ 353 852
= 887 8
+ 55 852
+ 662 889
= 890 443
imp 888 891
imp 428 892
all 893
+ 370 862
= 895 8
+ 55 862
+ 671 897
= 898 213
imp 896 899
imp 448 900
all 901
all 902
+ 681 462
= 904 213
imp 680 905
imp 448 906
all 907
all 908
all 909
spec 477 324 478
spec 910 837 911
spec 903 54 912
spec 894 324 913
spec 886 8 914
mp 428 915 484
+ 51 1
+ 491 917
= 918 491
imp 489 919
imp 331 920
= 918 360
imp 700 922
imp 331 923
all 924
= 918 213
imp 700 926
imp 365 927
all 928
all 929
+ 491 388
= 931 213
imp 509 932
imp 365 933
all 934
all 935
all 936
spec 404 54 417
spec 937 1 938
spec 930 1 939
spec 925 54 940
spec 921 20 941
mp 331 942 423
mp 489 943 544
mp 879 916 944
mp 842 877 945
= 8 839
= 585 731
imp 183 948
imp 729 949
= 508 11
imp 730 951
imp 735 952
all 953
spec 746 8 747
spec 954 588 955
spec 950 839 956
mp 727 957 783
+ 320 844
= 0 959
= 959 0
+ 1 8
spec 6 8 232
+ 1 838
+ 1 844
= 965 5
= 844 0
+ 8 1
add0 8
law 969
+ 8 837
+ 20 843
= 972 28
= 843 0
add0 1
law 975
= 843 2
spec 52 20 232
refl 837
law 979
subst 977 195 1 978 980
subst 974 330 1 976 981
refl 971
law 983
subst 973 837 1 982 984
+ 0 843
= 844 986
spec 56 8 232
refl 838
law 989
subst 987 312 8 988 990
subst 967 971 968 985 991
subst 967 968 8 970 992
refl 964
law 994
subst 966 838 8 993 995
+ 0 844
= 959 997
refl 839
law 999
subst 998 51 1 823 1000
subst 961 964 962 996 1001
subst 961 962 8 963 1002
subst 960 839 8 1003 1000
mp 947 958 1004
subst 836 840 326 946 1005
spec 193 8 232
subst 562 835 326 1006 1007
mp 558 834 1008
subst 319 327 317 557 1009
refl 302
law 1011
subst 318 302 317 1010 1012
+ 320 837
+ 51 1014
+ 317 1015
+ 316 1014
= 1017 316
+ 195 843
+ 340 1019
= 1020 340
+ 51 1019
+ 345 1022
= 1023 345
imp 1021 1024
imp 331 1025
+ 349 314
+ 332 1027
+ 335 852
+ 1028 1029
= 1030 8
+ 51 1028
+ 51 1029
+ 1032 1033
= 1034 360
imp 1031 1035
imp 331 1036
all 1037
+ 366 314
+ 349 1039
+ 352 862
+ 1040 1041
= 1042 8
+ 51 1040
+ 51 1041
+ 1044 1045
= 1046 213
imp 1043 1047
imp 365 1048
all 1049
all 1050
+ 382 314
+ 366 1052
+ 1053 96
= 1054 8
+ 51 1053
+ 1056 388
= 1057 213
imp 1055 1058
imp 365 1059
all 1060
all 1061
all 1062
spec 404 316 417
spec 1063 1014 1064
spec 1051 1 1065
spec 1038 316 1066
spec 1026 0 1067
mp 331 1068 423
+ 315 837
= 1070 315
+ 339 843
= 1072 339
+ 51 843
+ 434 1074
= 1075 434
imp 1073 1076
imp 489 1077
+ 1027 852
= 1079 8
+ 55 1027
+ 51 852
+ 1081 1082
= 1083 443
imp 1080 1084
imp 489 1085
all 1086
+ 1039 862
= 1088 8
+ 55 1039
+ 51 862
+ 1090 1091
= 1092 213
imp 1089 1093
imp 502 1094
all 1095
all 1096
+ 1052 96
= 1098 8
+ 55 1052
+ 1100 388
= 1101 213
imp 1099 1102
imp 502 1103
all 1104
all 1105
all 1106
spec 525 315 538
spec 1107 837 1108
spec 1097 54 1109
spec 1087 315 1110
spec 1078 8 1111
mp 489 1112 544
+ 314 1
= 1114 314
+ 493 917
= 1116 493
imp 1115 1117
imp 489 1118
= 1114 8
= 1116 443
imp 1120 1121
imp 489 1122
all 1123
= 1116 213
imp 1120 1125
imp 502 1126
all 1127
all 1128
+ 314 96
= 1130 8
+ 493 388
= 1132 213
imp 1131 1133
imp 502 1134
all 1135
all 1136
all 1137
spec 525 314 538
spec 1138 1 1139
spec 1129 54 1140
spec 1124 314 1141
spec 1119 20 1142
mp 489 1143 544
spec 3 314 232
mp 1115 1144 1145
mp 1071 1113 1146
mp 1018 1069 1147
= 1 1015
= 303 317
+ 320 340
= 250 1151
= 1 0
+ 1151 0
= 310 1154
imp 1153 1155
imp 1152 1156
= 269 8
+ 269 1
= 1159 11
imp 1153 1160
imp 1158 1161
all 1162
= 289 8
+ 289 20
= 1165 11
imp 183 1166
imp 1164 1167
all 1168
all 1169
spec 190 303 232
spec 1170 1 1171
spec 1163 317 1172
spec 1157 1015 1173
= 250 0
+ 54 256
+ 54 249
= 1177 0
+ 312 321
+ 51 1179
+ 588 1180
+ 587 1179
= 1182 316
+ 313 333
+ 595 1184
= 1185 340
+ 51 1184
+ 600 1187
= 1188 345
imp 1186 1189
imp 331 1190
+ 332 350
+ 606 1192
= 1193 8
+ 51 1192
+ 611 1195
= 1196 360
imp 1194 1197
imp 331 1198
all 1199
+ 349 367
+ 618 1201
= 1202 8
+ 51 1201
+ 623 1204
= 1205 213
imp 1203 1206
imp 365 1207
all 1208
all 1209
spec 643 1179 644
spec 1210 1 1211
spec 1200 316 1212
spec 1191 0 1213
mp 331 1214 423
+ 324 321
= 1216 315
+ 336 333
= 1218 339
+ 55 333
+ 654 1220
= 1221 434
imp 1219 1222
imp 428 1223
+ 353 350
= 1225 8
+ 55 350
+ 662 1227
= 1228 443
imp 1226 1229
imp 428 1230
all 1231
+ 370 367
= 1233 8
+ 55 367
+ 671 1235
= 1236 213
imp 1234 1237
imp 448 1238
all 1239
all 1240
spec 910 321 911
spec 1241 54 1242
spec 1232 315 1243
spec 1224 8 1244
mp 428 1245 484
+ 491 490
= 1247 493
imp 487 1248
imp 428 1249
= 1247 443
imp 497 1251
imp 428 1252
all 1253
= 1247 213
imp 497 1255
imp 448 1256
all 1257
all 1258
spec 716 54 717
spec 1259 54 1260
spec 1254 314 1261
spec 1250 20 1262
mp 428 1263 484
mp 487 1264 554
mp 1217 1246 1265
mp 1183 1215 1266
= 256 1180
= 249 0
= 1177 731
imp 1269 1270
imp 729 1271
= 268 0
+ 54 268
= 1274 11
imp 1273 1275
imp 735 1276
all 1277
spec 746 256 747
spec 1278 588 1279
spec 1272 1180 1280
mp 727 1281 783
+ 326 591
+ 325 590
= 1284 1179
+ 337 597
= 1286 1184
+ 343 601
= 1288 1187
imp 1287 1289
imp 331 1290
+ 354 608
= 1292 8
+ 358 612
= 1294 360
imp 1293 1295
imp 331 1296
all 1297
+ 371 620
= 1299 8
+ 375 624
= 1301 213
imp 1300 1302
imp 365 1303
all 1304
all 1305
+ 366 632
+ 1307 96
= 1308 8
+ 51 1307
+ 1310 388
= 1311 213
imp 1309 1312
imp 365 1313
all 1314
all 1315
all 1316
spec 404 325 417
spec 1317 590 1318
spec 1306 1 1319
spec 1298 1179 1320
spec 1291 0 1321
mp 331 1322 423
+ 432 655
= 1324 1220
imp 653 1325
imp 489 1326
+ 441 663
= 1328 443
imp 661 1329
imp 489 1330
all 1331
+ 452 672
= 1333 213
imp 670 1334
imp 502 1335
all 1336
all 1337
+ 55 632
+ 1339 388
= 1340 213
imp 680 1341
imp 502 1342
all 1343
all 1344
all 1345
spec 525 324 538
spec 1346 589 1347
spec 1338 54 1348
spec 1332 321 1349
spec 1327 8 1350
mp 489 1351 544
mp 651 1352 723
mp 1285 1323 1353
+ 320 337
= 130 1355
+ 1355 0
= 249 1357
imp 730 1358
imp 1356 1359
= 235 8
= 268 11
imp 736 1362
imp 1361 1363
all 1364
+ 271 20
= 1366 11
imp 183 1367
imp 567 1368
all 1369
all 1370
spec 190 9 232
spec 1371 20 1372
spec 1365 326 1373
spec 1360 591 1374
mp 558 1375 1008
mp 726 1376 829
subst 1269 1283 1180 1354 1377
mp 1268 1282 1378
subst 1178 1181 317 1267 1379
spec 193 256 232
subst 1175 1176 317 1380 1381
mp 1150 1174 1382
= 1 1014
= 1 753
imp 1153 1385
spec 199 1 756
spec 1386 1014 1387
= 1 837
= 1 196
imp 1153 1390
spec 765 1 766
spec 1391 837 1392
= 1 1
= 1 762
imp 1153 1395
spec 775 1 776
spec 1396 1 1397
refl 1
law 1399
mp 1394 1398 1400
mp 1389 1393 1401
mp 1384 1388 1402
mp 1149 1383 1403
subst 311 1016 317 1148 1404
subst 311 317 302 1013 1405
mp 308 309 1406
intro 1407
mp 267 306 1408
= 236 130
imp 1410 83
all 1411
imp 1412 83
+ 271 0
= 1414 235
imp 1415 83
all 1416
imp 1417 83
+ 235 8
= 277 1419
imp 1420 83
all 1421
imp 1422 83
imp 240 1423
imp 1418 1424
+ 573 0
= 1426 271
imp 1427 83
all 1428
imp 1429 83
+ 575 0
+ 271 8
= 1431 1432
imp 1433 83
all 1434
imp 1435 83
imp 92 1436
imp 1430 1437
all 1438
s 202
+ 1440 0
= 1441 96
imp 1442 83
all 1443
imp 1444 83
+ 1440 20
+ 1446 0
= 1447 119
imp 1448 83
all 1449
imp 1450 83
imp 92 1451
imp 1445 1452
all 1453
all 1454
spec 128 130 232
spec 1455 9 1456
spec 1439 9 1457
spec 1425 20 1458
mp 1413 1459 232
mp 227 1460 232
mp 263 1409 1461
mp 255 257 1462
intro 1463
mp 234 248 1464
mp 101 232 1465
mp 230 233 1466
intro 1467
imp 231 83
imp 229 1469
mp 231 232 232
intro 1471
intro 1472
mp 1470 232 1473
intro 1474
dne 1475
mp 231 1468 1476
intro 1477
mp 229 232 232
intro 1479
intro 1480
mp 1470 232 1481
intro 1482
dne 1483
mp 229 1478 1484
intro 1485
intro 1486
gen 1487
gen 1488
gen 1489
intro 1490
v n7
* 1492 8
+ 1493 203
* 202 8
+ 1495 111
+ 1494 1496
= 1497 0
* 204 0
+ 1499 206
+ 1492 202
* 1501 8
+ 203 111
+ 1502 1503
= 1504 0
+ 70 206
* 96 8
+ 1507 1503
+ 1507 0
= 1508 1509
refl 1506
law 1511
subst 1510 206 8 232 1512
+ 64 1503
= 1504 1514
refl 1500
law 1516
subst 1515 204 20 232 1517
subst 1505 1506 213 1513 1518
* 0 203
* 0 202
+ 96 111
+ 1521 1522
+ 1520 1523
= 0 1504
+ 1520 1521
+ 1526 1522
* 8 202
* 8 1492
+ 1528 1529
+ 1530 0
+ 1529 0
+ 1528 1532
= 1531 1533
* 20 1492
+ 1535 8
+ 1536 0
+ 1535 11
= 1537 1538
all 1539
spec 26 1520 232
spec 1540 1521 1541
spec 1534 1522 1542
+ 1526 206
+ 1530 1503
= 1545 1531
+ 203 0
+ 0 203
= 1547 1548
spec 18 111 232
spec 1549 96 1550
refl 1544
law 1552
subst 1546 206 1522 1551 1553
+ 0 1503
= 1504 1555
= 1502 0
+ 203 202
* 1558 0
+ 202 1492
* 1560 8
= 1561 0
+ 210 208
+ 1495 1493
= 1564 0
+ 1520 208
+ 1528 1493
+ 1528 0
= 1567 1568
* 1492 0
* 0 1492
= 1570 1571
spec 66 202 232
spec 1572 0 1573
refl 1566
law 1575
subst 1569 208 1521 1574 1576
+ 0 1493
= 1564 1578
= 208 1521
spec 66 203 232
spec 1580 0 1581
refl 1563
law 1583
subst 1579 210 1520 1582 1584
subst 1565 1566 1526 1577 1585
* 1560 0
+ 208 1570
= 1587 1588
+ 1492 8
* 1590 0
+ 1570 59
= 1591 1592
all 1593
spec 80 203 232
spec 1594 202 1595
spec 1589 0 1596
subst 1562 1563 1526 1586 1597
= 1502 64
+ 1492 0
+ 0 1492
= 1600 1601
spec 18 202 232
spec 1602 203 1603
refl 1499
law 1605
subst 1599 204 1558 1604 1606
subst 1557 1559 1526 1598 1607
subst 1556 1499 1526 1608 1517
subst 1505 1544 1527 1554 1609
subst 1505 1527 1524 1543 1610
subst 1525 1500 1524 1611 1517
+ 1521 111
+ 1520 96
+ 1613 1614
+ 1529 203
+ 1528 111
+ 1616 1617
= 1618 0
+ 1520 1522
+ 1521 1620
+ 1529 1568
= 1622 1533
v n8
* 20 1624
+ 1625 11
+ 1625 0
+ 8 1627
= 1626 1628
all 1629
spec 37 1521 232
spec 1630 1520 1631
spec 1623 1522 1632
+ 111 1614
+ 1521 1634
+ 203 1617
+ 1529 1636
= 1637 1532
= 1636 0
+ 1520 206
+ 1528 1503
= 1641 1568
refl 1640
law 1643
subst 1642 206 1522 1551 1644
+ 203 1568
+ 1528 1547
= 1646 1647
+ 202 11
+ 202 0
+ 8 1650
= 1649 1651
all 1652
spec 37 111 232
spec 1653 1520 1654
spec 1648 96 1655
subst 1639 1640 1620 1645 1656
refl 1635
law 1658
subst 1638 1634 1620 1657 1659
+ 1616 0
+ 1529 1547
= 1661 1662
+ 1625 8
+ 1664 0
= 1665 1626
all 1666
spec 26 1521 232
spec 1667 111 1668
spec 1663 1614 1669
subst 1619 1635 1621 1660 1670
subst 1619 1621 1524 1633 1671
+ 1613 211
+ 1616 1496
= 1674 1661
+ 0 111
= 1496 1676
refl 211
law 1678
subst 1677 210 1520 1582 1679
refl 1673
law 1681
subst 1675 211 1614 1680 1682
+ 0 1496
= 1497 1684
= 1494 1548
refl 209
law 1687
subst 1686 208 1521 1574 1688
refl 212
law 1690
subst 1685 209 1613 1689 1691
subst 1498 1673 1615 1683 1692
subst 1498 1615 1524 1672 1693
subst 1498 1524 1500 1612 1694
subst 1498 1500 213 1519 1695
intro 1696
intro 1697
gen 1698
gen 1699
gen 1700
gen 1701
gen 1702
gen 1703
gen 1704
mp 223 1491 1705
intro 1706
+ 335 8
= 0 1708
= 1708 0
spec 6 0 232
= 1708 16
refl 196
law 1713
subst 1712 195 1 978 1714
subst 1710 5 0 1711 1715
subst 1709 196 0 1716 1714
subst 183 0 196 1717 232
intro 1718
gen 1719
gen 1720
gen 1721
mp 201 1707 1722
intro 1723
= 9 0
+ 0 54
spec 18 0 232
spec 17 54 1727
+ 8 54
= 0 1729
= 1729 0
s 2
s 968
= 1733 147
add0 0
law 1735
refl 1732
law 1737
subst 1734 2 0 1736 1738
addS 0 1
law 1740
subst 1731 1732 147 1739 1741
refl 1726
law 1743
subst 1730 1726 147 1742 1744
subst 1725 1726 192 1728 1745
gen 1746
mp 194 1724 1747
intro 1748
= 206 0
+ 8 20
+ 20 96
= 1752 28
refl 1751
law 1754
subst 1753 20 0 232 1755
+ 0 96
= 206 1757
refl 184
law 1759
subst 1758 96 8 232 1760
subst 1750 1751 11 1756 1761
intro 1762
intro 1763
gen 1764
gen 1765
gen 1766
gen 1767
mp 191 1749 1768
intro 1769
imp 158 83
spec 176 0 232
spec 175 8 1772
mp 1771 1773 232
mp 166 232 1774
intro 1775
dne 1776
intro 1777
gen 1778
gen 1779
mp 181 1770 1780
intro 1781
imp 228 83
spec 169 0 232
spec 168 8 1784
imp 105 83
imp 1786 245
spec 160 8 232
spec 1787 0 1788
mp 154 1789 232
mp 158 1785 1790
imp 183 105
spec 94 8 232
spec 1792 0 1793
refl 0
law 1795
subst 228 0 8 232 1796
mp 88 1794 1797
mp 92 232 1798
intro 1799
mp 1783 1791 1800
intro 1801
gen 1802
gen 1803
mp 177 1782 1804
intro 1805
= 236 20
imp 1807 83
all 1808
imp 1809 83
spec 152 0 232
mp 146 1811 232
= 1414 96
imp 1813 83
all 1814
imp 1815 83
spec 1814 0 232
= 1432 0
= 0 96
= 0 117
refl 119
law 1821
subst 1820 119 20 232 1822
refl 20
law 1824
subst 1819 20 119 1823 1825
= 1432 112
= 0 20
refl 8
law 1829
subst 1828 8 147 232 1830
+ 54 1757
+ 96 147
+ 111 9
= 0 1834
= 1834 0
+ 96 192
+ 111 835
= 1838 0
+ 54 97
+ 111 8
+ 54 1841
= 1842 192
= 112 1676
spec 18 96 232
spec 1844 0 1845
refl 1840
law 1847
subst 1843 97 1757 1846 1848
+ 111 192
+ 54 112
= 1850 1851
+ 203 11
+ 8 1547
= 1853 1854
all 1855
spec 37 96 232
spec 1856 54 1857
spec 1852 0 1858
subst 1839 1840 1832 1849 1859
= 1834 112
refl 1833
law 1862
subst 1861 147 192 1746 1863
subst 1836 1837 1832 1860 1864
subst 1835 1833 1832 1865 1863
+ 508 0
+ 737 8
= 1868 0
+ 737 0
= 1870 1851
+ 835 0
+ 54 11
= 1872 1873
all 1874
spec 26 54 232
spec 1875 96 1876
spec 1871 0 1877
subst 1869 1840 1832 1849 1878
= 1432 16
= 271 0
+ 96 54
spec 1844 54 1845
+ 111 54
= 0 1884
= 1884 0
+ 96 1
s 1887
+ 111 1
s 1889
= 1890 147
add0 96
law 1892
refl 1888
law 1894
subst 1891 1887 96 1893 1895
addS 96 1
law 1897
subst 1886 1888 235 1896 1898
refl 1882
law 1900
subst 1885 1882 235 1899 1901
subst 1881 1882 508 1883 1902
refl 236
law 1904
subst 1880 235 508 1903 1905
subst 1818 1867 1832 1879 1906
subst 1818 1832 1833 1866 1907
subst 1827 147 8 1831 1908
subst 1818 119 20 1826 1909
mp 1807 1817 1910
intro 1911
mp 1816 232 1912
intro 1913
gen 1914
mp 150 1812 1915
intro 1916
dne 1917
mp 1810 232 1918
intro 1919
= 96 97
subst 228 0 1 232 1796
= 0 1887
refl 798
law 1924
subst 1923 798 20 800 1925
subst 1921 1 0 1922 1926
subst 730 28 8 232 1927
mp 40 232 1928
intro 1929
dne 1930
mp 1810 232 1931
intro 1932
mp 146 1920 1933
intro 1934
dne 1935
mp 1810 232 1936
intro 1937
gen 1938
mp 91 232 1939
intro 1940
dne 1941
intro 1942
intro 1943
gen 1944
gen 1945
mp 170 1806 1946
intro 1947
= 11 130
imp 1949 83
all 1950
imp 1951 83
imp 178 1952
all 1953
imp 160 1954
all 1955
imp 86 83
= 11 1
imp 1958 83
all 1959
imp 1960 83
imp 1957 1961
all 1962
ind 160
spec 86 0 232
mp 86 232 1965
intro 1966
dne 1967
intro 1968
gen 1969
mp 1963 1964 1970
= 28 235
imp 1972 83
all 1973
imp 1974 83
= 11 271
imp 1976 83
all 1977
imp 1978 83
spec 137 0 232
spec 136 20 1980
= 112 8
imp 1982 83
all 1983
imp 1984 83
imp 1985 83
= 11 111
imp 1987 83
all 1988
imp 1989 83
imp 1986 1990
spec 1991 0 232
= 1414 8
imp 1993 83
all 1994
imp 1995 83
= 1414 9
imp 1997 83
all 1998
imp 1999 83
imp 1985 2000
spec 137 20 232
spec 2001 0 2002
mp 105 2003 232
subst 1996 147 8 1831 2004
mp 1810 232 2005
intro 2006
mp 1786 1992 2007
mp 245 1981 2008
subst 1979 147 8 1831 2009
mp 1975 232 2010
intro 2011
gen 2012
mp 150 1812 2013
intro 2014
dne 2015
mp 1952 232 2016
intro 2017
= 11 235
imp 2019 83
all 2020
imp 2021 83
spec 86 9 232
subst 2022 1 0 1922 2023
mp 1952 232 2024
intro 2025
mp 146 2018 2026
intro 2027
dne 2028
intro 2029
gen 2030
intro 2031
gen 2032
mp 1956 1971 2033
mp 161 1948 2034
intro 2035
= 147 1
imp 2037 83
= 9 147
imp 2039 83
all 2040
imp 2041 83
imp 2038 2042
imp 152 2043
all 2044
imp 1394 83
= 1 147
imp 2047 83
all 2048
imp 2049 83
imp 2046 2050
ind 152
mp 1394 232 1400
intro 2053
dne 2054
intro 2055
mp 2051 2052 2056
= 147 147
spec 2040 0 232
refl 147
law 2060
mp 2058 2059 2061
intro 2062
intro 2063
intro 2064
gen 2065
mp 2045 2057 2066
mp 153 2036 2067
intro 2068
nz 0
law 2070
+ 8 147
= 2072 968
+ 0 9
= 2074 2
= 9 1
imp 2075 2076
+ 0 130
= 2078 16
= 130 8
imp 2079 2080
all 2081
spec 49 147 232
spec 2082 1 2083
spec 2077 8 2084
+ 20 9
= 2086 0
+ 130 8
= 2088 0
= 0 798
refl 968
law 2091
subst 2090 968 8 970 2092
subst 2089 8 968 2093 232
+ 54 16
= 0 2088
+ 585 8
= 2097 0
+ 54 21
= 2099 192
= 28 45
spec 18 8 232
spec 2101 0 2102
refl 1873
law 2104
subst 2100 11 16 2103 2105
+ 585 0
+ 54 28
= 2107 2108
spec 1875 8 1876
spec 2109 0 2110
subst 2098 1873 2095 2106 2111
= 2088 16
spec 2101 54 2102
+ 20 54
= 0 2115
= 2115 0
s 798
= 2118 147
refl 1733
law 2120
subst 2119 968 8 970 2121
addS 8 1
law 2123
subst 2117 1733 9 2122 2124
refl 1729
law 2126
subst 2116 1729 9 2125 2127
subst 562 1729 835 2114 2128
refl 10
law 2130
subst 2113 9 835 2129 2131
subst 2089 1872 2095 2112 2132
subst 2096 10 2095 2133 2131
+ 8 192
+ 20 835
= 2136 0
+ 20 192
= 2138 2108
+ 96 11
+ 8 97
= 2140 2141
all 2142
spec 37 8 232
spec 2143 54 2144
spec 2139 0 2145
subst 2137 1873 2095 2106 2146
= 2086 28
refl 2072
law 2149
subst 2148 147 192 1746 2150
subst 2087 2135 2095 2147 2151
subst 2087 2095 10 2134 2152
subst 2087 10 968 2094 2153
mp 2073 2085 2154
mp 2037 2071 2155
mp 83 232 2156
intro 2157
gen 2158
mp 141 232 2159
intro 2160
dne 2161
intro 2162
gen 2163
mp 144 2069 2164
intro 2165
spec 1411 0 232
= 1419 147
= 0 119
refl 28
law 2170
subst 2169 28 8 232 2171
subst 1828 8 28 2172 1830
= 1419 0
+ 54 45
s 28
s 119
= 0 2177
= 2177 0
+ 45 54
+ 8 96
+ 2181 54
= 2182 0
+ 0 585
= 2135 1873
spec 37 0 232
spec 36 54 2186
spec 2185 20 2187
+ 0 2115
+ 8 1882
= 2190 11
= 97 1757
spec 18 20 232
spec 2192 54 2193
refl 2189
law 2195
subst 2191 2115 585 2194 2196
+ 2181 0
= 2198 2141
spec 26 0 232
spec 25 20 2200
spec 2199 54 2201
subst 2183 2189 2184 2197 2202
subst 2183 2184 2175 2188 2203
s 45
= 0 2182
+ 45 1
s 2207
+ 2181 1
s 2209
= 2210 147
add0 45
law 2212
refl 2208
law 2214
subst 2211 2207 45 2213 2215
addS 45 1
law 2217
subst 2183 2208 2205 2216 2218
refl 2180
law 2220
subst 2206 2180 2205 2219 2221
= 2177 147
spec 2192 0 2193
refl 2176
law 2225
subst 2223 28 45 2224 2226
subst 2179 2205 2180 2222 2227
subst 2179 2180 2175 2204 2228
subst 2178 2176 2175 2229 2226
+ 508 8
= 2231 0
+ 54 119
= 2233 192
refl 2108
law 2235
subst 2234 28 45 2224 2236
= 1867 1840
spec 1875 20 1876
spec 2238 0 2239
subst 2232 2108 2175 2237 2240
= 1419 16
= 0 1882
= 1882 0
= 1888 147
refl 2118
law 2246
subst 2245 798 20 800 2247
addS 20 1
law 2249
subst 2244 2118 130 2248 2250
refl 2115
law 2252
subst 2243 2115 130 2251 2253
subst 568 2115 585 2194 2254
refl 131
law 2256
subst 2242 130 585 2255 2257
subst 2174 2107 2175 2241 2258
subst 2174 2175 2176 2230 2259
subst 2168 28 8 2173 2260
mp 132 2167 2261
intro 2262
mp 1413 232 2263
intro 2264
gen 2265
mp 91 232 2266
intro 2267
dne 2268
intro 2269
gen 2270
gen 2271
mp 138 2166 2272
intro 2273
+ 203 96
+ 2275 0
= 2276 117
imp 2277 83
all 2278
imp 2279 83
+ 202 111
+ 2281 0
= 2282 2275
imp 2283 83
all 2284
imp 2285 83
+ 2275 11
= 2287 117
spec 2284 11 232
+ 2281 21
= 2290 1757
+ 203 8
= 0 203
+ 202 20
= 0 2294
refl 2292
law 2296
subst 2295 2292 111 232 2297
refl 111
law 2299
subst 2293 111 2292 2298 2300
+ 2294 0
= 2290 2302
= 0 1841
refl 97
law 2305
subst 2304 97 20 232 2306
subst 1819 20 97 2307 1825
= 2290 0
+ 96 203
+ 8 2310
+ 0 2311
+ 2292 97
+ 2294 1841
= 0 2314
= 2314 0
+ 8 203
+ 2317 1757
+ 20 202
+ 8 111
+ 2319 2320
= 2321 0
+ 0 2310
+ 8 2323
spec 2143 0 2144
spec 35 2310 2325
+ 203 1757
+ 8 2327
+ 202 2320
+ 20 2329
= 2330 28
= 2329 0
+ 0 2275
+ 8 2281
= 2334 11
+ 0 202
= 1650 2336
spec 18 203 232
spec 2337 96 2338
refl 2333
law 2340
subst 2335 2275 2310 2339 2341
+ 1492 11
+ 8 1600
= 2343 2344
all 2345
spec 37 203 232
spec 2346 0 2347
spec 1652 96 2348
subst 2332 2333 2323 2342 2349
refl 2328
law 2351
subst 2331 2327 2323 2350 2352
+ 2319 0
+ 20 1650
= 2354 2355
+ 119 0
= 2357 2140
all 2358
spec 26 8 232
spec 2359 203 2360
spec 2356 1757 2361
subst 2322 2328 2324 2353 2362
subst 2322 2324 2312 2326 2363
+ 2317 97
+ 2319 1841
= 2366 2354
refl 2365
law 2368
subst 2367 97 1757 1846 2369
+ 0 1841
= 2314 2371
spec 2337 8 2338
refl 2313
law 2374
subst 2372 2292 2317 2373 2375
subst 2316 2365 2318 2370 2376
subst 2316 2318 2312 2364 2377
subst 2315 2313 2312 2378 2375
+ 2310 16
+ 111 202
+ 2381 1751
= 2382 0
+ 0 2317
+ 96 2384
+ 8 2319
+ 111 2386
= 2387 0
+ 96 2317
+ 0 2389
+ 111 2319
+ 8 2391
= 2392 11
+ 111 28
+ 20 112
= 2394 2395
spec 1856 8 1857
spec 2396 203 2397
refl 2390
law 2399
subst 2393 2389 2311 2398 2400
+ 111 11
+ 8 112
= 2402 2403
spec 1856 0 1857
spec 2404 2317 2405
subst 2388 2390 2312 2401 2406
+ 203 16
+ 96 2408
+ 202 1751
+ 111 2410
= 2411 112
= 2410 0
+ 0 2292
+ 8 2294
= 2415 11
refl 2414
law 2417
subst 2416 2292 2317 2373 2418
spec 1652 8 2348
subst 2413 2414 2384 2419 2420
refl 2409
law 2422
subst 2412 2408 2384 2421 2423
+ 2381 0
+ 111 1650
= 2425 2426
+ 2292 0
= 2428 1853
all 2429
spec 26 96 232
spec 2430 203 2431
spec 2427 16 2432
subst 2383 2409 2385 2424 2433
subst 2383 2385 2312 2407 2434
+ 2310 11
+ 2381 21
= 2437 2425
refl 2436
law 2439
subst 2438 11 16 2103 2440
+ 0 21
= 2290 2442
refl 2287
law 2444
subst 2443 2275 2310 2339 2445
subst 2309 2436 2380 2441 2446
subst 2309 2380 2312 2435 2447
subst 2309 2312 2313 2379 2448
subst 2303 97 20 2308 2449
subst 2291 2292 111 2301 2450
mp 2288 2289 2451
intro 2452
mp 2286 232 2453
intro 2454
gen 2455
mp 100 232 2456
intro 2457
dne 2458
mp 2280 232 2459
intro 2460
gen 2461
mp 115 232 2462
intro 2463
dne 2464
intro 2465
intro 2466
gen 2467
gen 2468
gen 2469
gen 2470
mp 129 2274 2471
intro 2472
= 112 20
imp 2474 83
all 2475
imp 2476 83
= 1547 96
imp 2478 83
all 2479
imp 2480 83
= 2402 20
spec 2479 11 232
+ 203 21
= 2484 0
= 2484 16
= 0 111
+ 203 20
= 0 2488
refl 1841
law 2490
subst 2489 1841 96 232 2491
refl 96
law 2493
subst 2487 96 1841 2492 2494
+ 0 2320
+ 1841 0
+ 2488 8
= 0 2498
= 2498 0
+ 2320 0
+ 20 203
+ 2502 8
= 2503 0
+ 8 1676
spec 35 111 2325
+ 20 2292
= 2507 28
spec 1549 0 1550
refl 2403
law 2510
subst 2508 112 1676 2509 2511
+ 2502 0
+ 20 1547
= 2513 2514
spec 2359 111 2360
spec 2515 0 2516
subst 2504 2403 2505 2512 2517
subst 2504 2505 2496 2506 2518
= 2498 16
spec 1549 8 1550
refl 2497
law 2522
subst 2520 1841 2320 2521 2523
subst 2500 2501 2496 2519 2524
subst 2499 2497 2496 2525 2523
+ 111 16
+ 203 1751
= 2528 0
+ 8 2488
= 2530 11
refl 2371
law 2532
subst 2531 1841 2320 2521 2533
spec 1653 0 1654
spec 1855 8 2535
subst 2529 2371 2496 2534 2536
= 2484 1547
refl 2402
law 2539
subst 2538 11 16 2103 2540
subst 2485 2527 2496 2537 2541
subst 2485 2496 2497 2526 2542
subst 2486 1841 96 2495 2543
subst 2485 97 20 2308 2544
mp 2482 2483 2545
intro 2546
mp 2481 232 2547
intro 2548
gen 2549
mp 100 232 2550
intro 2551
dne 2552
mp 2477 232 2553
intro 2554
gen 2555
mp 100 232 2556
intro 2557
dne 2558
intro 2559
intro 2560
gen 2561
gen 2562
gen 2563
mp 110 2473 2564
intro 2565
= 968 0
spec 90 1 232
= 798 0
subst 2569 8 0 232 970
mp 2567 2568 2570
intro 2571
intro 2572
gen 2573
gen 2574
mp 95 2566 2575
intro 2576
spec 84 0 232
mp 6 2578 1711
intro 2579
gen 2580
mp 87 2577 2581
intro 2582
* 184 8
= 2584 0
* 0 21
* 8 184
= 2587 0
* 0 20
+ 2589 64
* 8 96
* 8 20
+ 2591 2592
= 2593 0
+ 70 64
+ 1507 2592
= 2596 1509
spec 66 0 232
spec 65 8 2598
refl 2595
law 2600
subst 2597 64 59 2599 2601
+ 0 2592
= 2593 2603
spec 65 20 2598
refl 2590
law 2606
subst 2604 2589 70 2605 2607
subst 2594 2595 77 2602 2608
* 8 97
+ 2591 59
= 2610 2611
spec 74 0 232
spec 73 20 2613
spec 2612 8 2614
subst 2588 2590 77 2609 2615
* 184 0
* 0 184
= 2617 2618
spec 66 21 232
spec 2619 0 2620
subst 2585 2586 77 2616 2621
gen 2622
gen 2623
gen 2624
mp 81 2583 2625
intro 2626
* 20 2072
* 20 147
+ 69 2629
= 2628 2630
imp 72 2631
all 2632
* 8 2
* 8 1
+ 59 2635
= 2634 2636
ind 72
* 20 968
= 2639 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2643 2644
* 20 1
= 0 2646
mul0 8
law 2648
refl 2635
law 2650
subst 2647 2635 1 2649 2651
refl 2642
law 2653
subst 2645 1 2635 2652 2654
= 0 2643
add0 59
law 2657
subst 2656 2642 59 2658 2654
subst 2641 2642 2636 2655 2659
= 2639 70
refl 2634
law 2662
subst 2661 2 0 1736 2663
subst 2640 59 2636 2660 2664
mp 2637 2638 2665
* 96 2086
= 2667 0
* 20 12
s 21
* 96 2670
= 2671 0
+ 68 20
* 96 21
+ 2674 96
= 2675 0
+ 71 20
* 96 20
+ 2678 1507
+ 2679 96
= 2680 0
+ 70 20
+ 69 2682
+ 1507 96
+ 2678 2684
+ 2678 0
= 2685 2686
* 96 9
= 0 2688
mulS 20 0
law 2690
refl 2629
law 2692
subst 2689 2629 2682 2691 2693
refl 2683
law 2695
subst 2687 2682 2629 2694 2696
+ 2679 0
+ 2678 1509
= 2698 2699
* 111 96
+ 2701 8
+ 2702 0
+ 2701 11
= 2703 2704
all 2705
spec 26 69 232
spec 2706 70 2707
spec 2700 20 2708
subst 2681 2683 2630 2697 2709
= 2675 1757
refl 2673
law 2712
subst 2711 68 71 232 2713
subst 2676 2677 2630 2710 2714
mulS 20 11
law 2716
subst 2672 2673 2630 2715 2717
* 96 0
= 2667 2719
addS 8 0
law 2721
refl 2628
law 2723
subst 2720 2072 12 2722 2724
subst 2668 2669 2630 2718 2725
intro 2726
gen 2727
mp 2633 2666 2728
gen 2729
gen 2730
mp 75 2627 2731
intro 2732
* 8 147
* 147 8
= 2734 2735
imp 65 2736
all 2737
* 0 1
= 2739 51
ind 65
= 2635 0
= 0 320
refl 51
law 2744
subst 2743 51 1 823 2745
mul0 0
law 2747
subst 2742 1 51 2746 2748
mp 2740 2741 2749
* 20 9
= 2751 0
+ 59 8
+ 69 20
= 2754 0
+ 64 8
* 9 20
= 0 2757
spec 62 0 232
spec 61 8 2759
refl 2735
law 2761
subst 2758 2735 2756 2760 2762
= 2754 45
refl 2753
law 2765
subst 2764 59 64 232 2766
subst 2755 2756 2735 2763 2767
mulS 8 0
law 2769
subst 2752 2753 2735 2768 2770
intro 2771
gen 2772
mp 2738 2750 2773
gen 2774
mp 67 2733 2775
intro 2776
* 9 147
+ 2734 147
= 2778 2779
imp 61 2780
all 2781
* 147 1
+ 2739 1
= 2783 2784
ind 61
* 9 1
= 2787 0
+ 2635 1
= 0 2789
add0 2739
law 2791
refl 2784
law 2793
subst 2790 2784 2739 2792 2794
= 0 2635
refl 2739
law 2797
subst 2796 2739 1 2748 2798
subst 1153 2739 2784 2795 2799
mul0 147
law 2801
subst 2788 1 2784 2800 2802
mp 2785 2786 2803
* 130 9
= 2805 0
+ 58 9
* 130 8
+ 2808 130
= 2809 0
+ 60 9
+ 69 8
+ 2812 130
= 2813 0
+ 60 8
s 2815
+ 2812 20
s 2817
= 2818 0
+ 2753 0
s 2820
+ 2754 8
s 2822
= 2823 0
+ 2753 147
+ 2754 9
= 2826 2074
= 0 2751
refl 2734
law 2829
subst 2828 2734 2753 2770 2830
refl 2825
law 2832
subst 2827 2753 2734 2831 2833
= 0 2826
addS 2753 0
law 2836
subst 2835 2825 2821 2837 2833
subst 2824 2825 2779 2834 2838
= 2818 147
+ 2812 0
+ 2644 8
= 2841 2842
+ 2678 8
+ 2844 0
+ 2686 8
= 2845 2846
all 2847
spec 32 59 232
spec 2848 0 2849
spec 2843 8 2850
refl 2816
law 2852
subst 2840 2815 2820 2851 2853
subst 2819 2821 2779 2839 2854
addS 60 8
law 2856
subst 2814 2816 2779 2855 2857
= 2809 2078
refl 2807
law 2860
subst 2859 58 60 232 2861
subst 2810 2811 2779 2858 2862
mulS 9 0
law 2864
subst 2806 2807 2779 2863 2865
intro 2866
gen 2867
mp 2782 2804 2868
gen 2869
mp 63 2777 2870
intro 2871
* 54 147
= 2873 147
imp 56 2874
all 2875
* 54 1
= 2877 1
ind 56
mul0 54
law 2880
mp 2878 2879 2881
* 54 9
= 2883 0
+ 312 54
= 2885 0
s 695
+ 312 1
s 2888
= 2889 0
s 55
s 312
= 2892 147
refl 2891
law 2894
subst 2893 55 0 232 2895
= 2889 147
add0 55
law 2898
refl 2887
law 2900
subst 2897 695 55 2899 2901
subst 2890 2891 147 2896 2902
addS 55 1
law 2904
subst 2886 2887 147 2903 2905
mulS 54 0
law 2907
subst 2884 490 147 2906 2908
intro 2909
gen 2910
mp 2876 2882 2911
mp 57 2872 2912
intro 2913
* 1 147
= 2915 1
imp 52 2916
all 2917
* 1 1
= 2919 1
ind 52
mul0 1
law 2922
mp 2920 2921 2923
* 1 9
= 2925 0
+ 320 1
= 2927 0
add0 51
law 2929
subst 2928 51 1 232 2930
mulS 1 0
law 2932
subst 2926 917 1 2931 2933
intro 2934
gen 2935
mp 2918 2924 2936
mp 53 2914 2937
intro 2938
= 97 28
= 96 20
imp 2940 2941
= 112 11
= 111 8
imp 2943 2944
all 2945
spec 43 20 232
spec 2946 8 2947
spec 2942 0 2948
= 119 0
= 2181 0
spec 17 8 1727
subst 2951 16 11 2952 232
subst 2950 45 11 2953 2224
mp 39 2949 2954
intro 2955
gen 2956
gen 2957
gen 2958
mp 50 2939 2959
intro 2960
+ 20 147
= 2962 2072
imp 2963 40
imp 41 2964
all 2965
= 968 2
imp 2967 88
ind 41
subst 2569 2 0 1736 232
subst 183 968 0 2970 2093
intro 2971
mp 2968 2969 2972
= 2176 12
inj 28 11
law 2975
+ 96 9
= 2977 0
subst 2978 2072 12 2722 232
= 0 2977
addS 20 0
law 2981
refl 2962
law 2983
subst 2980 2962 2176 2982 2984
subst 2179 2962 12 2979 2985
mp 2974 2976 2986
mp 39 232 2987
intro 2988
intro 2989
gen 2990
mp 2966 2973 2991
gen 2992
gen 2993
mp 44 2961 2994
intro 2995
+ 96 21
= 2997 0
+ 184 8
= 2999 0
+ 1751 0
+ 1752 0
+ 20 97
= 3002 3003
spec 2359 20 2360
spec 3004 0 3005
= 2999 16
spec 2192 8 2193
refl 22
law 3009
subst 3007 21 1751 3008 3010
subst 3000 3001 34 3006 3011
= 0 2999
+ 184 0
+ 96 28
= 3014 3015
= 2497 2402
all 3017
spec 26 20 232
spec 3018 8 3019
spec 3016 0 3020
subst 3013 22 23 3021 3010
subst 2998 22 34 3012 3022
gen 3023
gen 3024
gen 3025
mp 38 2996 3026
intro 3027
+ 20 16
+ 119 20
= 0 3030
spec 3018 0 3019
spec 2358 8 3032
refl 29
law 3034
subst 3031 29 3029 3033 3035
= 2997 97
refl 23
law 3038
subst 3037 11 16 2103 3039
subst 2998 3029 29 3036 3040
subst 3000 23 29 3041 3021
gen 3042
gen 3043
gen 3044
mp 33 3028 3045
intro 3046
+ 21 147
+ 20 2072
= 3048 3049
imp 24 3050
all 3051
+ 11 1
+ 8 2
= 3053 3054
ind 24
+ 21 1
= 3057 0
= 21 28
= 0 968
refl 2
law 3061
subst 3060 2 0 1736 3062
refl 11
law 3064
subst 3059 0 2 3063 3065
add0 11
law 3067
subst 3058 11 3054 3066 3068
mp 3055 3056 3069
+ 184 9
= 3071 0
s 22
s 2999
= 3074 0
s 23
s 2997
= 3077 0
+ 20 12
+ 96 2670
= 3080 97
= 0 2086
subst 3082 2072 12 2722 2150
refl 3079
law 3084
subst 3081 12 2072 3083 3085
= 0 3080
addS 20 11
law 3088
subst 3087 3079 3076 3089 3085
subst 3078 3079 3049 3086 3090
= 3074 147
refl 3073
law 3093
subst 3092 22 23 232 3094
subst 3075 3076 3049 3091 3095
addS 21 0
law 3097
subst 3072 3073 3049 3096 3098
intro 3099
gen 3100
mp 3052 3070 3101
gen 3102
gen 3103
mp 27 3047 3104
intro 3105
+ 147 8
= 2072 3107
imp 17 3108
all 3109
= 2 5
ind 17
= 0 962
refl 5
law 3114
subst 3113 5 0 1711 3115
subst 2567 0 5 3116 1736
mp 3111 3112 3117
= 2670 0
s 16
= 0 256
spec 14 0 232
spec 13 8 3122
refl 3107
law 3124
subst 3121 3107 3120 3123 3125
= 2670 147
refl 12
law 3128
subst 3127 11 16 232 3129
subst 3119 3120 3107 3126 3130
subst 2087 12 3107 3131 2722
intro 3132
gen 3133
mp 3110 3118 3134
gen 3135
mp 19 3106 3136
intro 3137
+ 9 147
s 2072
= 3139 3140
imp 13 3141
all 3142
+ 147 1
= 3144 1732
ind 13
+ 9 1
= 3147 0
subst 2039 0 2 3063 2061
add0 147
law 3150
subst 3148 147 1732 3149 3151
mp 3145 3146 3152
= 302 0
s 10
s 2088
= 3156 0
s 12
s 2670
= 3159 147
refl 3158
law 3161
subst 3160 12 2072 3083 3162
= 3156 147
refl 3155
law 3165
subst 3164 10 12 232 3166
subst 3157 3158 3140 3163 3167
addS 9 0
law 3169
subst 3154 3155 3140 3168 3170
intro 3171
gen 3172
mp 3143 3153 3173
gen 3174
mp 15 3138 3175
intro 3176
+ 1 147
= 3178 147
imp 6 3179
all 3180
ind 6
mp 331 3182 976
+ 1 9
= 3184 0
s 5
s 962
= 3187 147
refl 3186
law 3189
subst 3188 5 0 232 3190
addS 1 0
law 3192
subst 3185 3186 147 3191 3193
intro 3194
gen 3195
mp 3181 3183 3196
mp 7 3177 3197
intro 3198
gen 1736
mp 4 3199 3200"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ n1)) → False)) → False) → (n2 = (Nat.succ n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ n1))) → (n2 = (Nat.succ n1))))))) :=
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
