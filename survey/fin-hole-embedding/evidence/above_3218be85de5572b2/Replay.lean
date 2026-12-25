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
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n1
= 2 11
imp 10 12
+ 5 2
= 14 0
imp 15 7
all 16
imp 17 7
s 11
= 2 19
imp 18 20
imp 21 7
imp 13 22
imp 23 7
+ 0 2
= 25 4
imp 26 7
all 27
imp 28 7
imp 29 12
imp 24 30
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
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
s 96
= 131 220
imp 221 83
all 222
imp 223 83
= 0 8
imp 224 225
+ 220 0
= 227 20
imp 228 83
all 229
imp 230 83
= 0 9
imp 231 232
hyp
intro 234
imp 231 83
s 111
+ 237 0
= 238 8
imp 239 83
all 240
imp 241 83
imp 242 83
= 10 237
imp 244 83
all 245
imp 246 83
imp 243 247
spec 176 130 234
spec 248 8 249
s 180
+ 251 0
= 252 180
imp 253 83
all 254
imp 255 83
spec 143 21 234
+ 20 220
+ 258 0
= 259 180
imp 260 83
all 261
imp 262 83
= 252 258
imp 264 83
all 265
imp 266 83
s 202
+ 268 0
+ 96 237
= 269 270
imp 271 83
all 272
imp 273 83
+ 270 0
= 275 8
imp 276 83
all 277
imp 278 83
= 269 8
imp 280 83
all 281
imp 282 83
imp 279 283
imp 274 284
+ 199 111
s 286
+ 287 0
= 288 20
imp 289 83
all 290
imp 291 83
= 288 8
imp 293 83
all 294
imp 295 83
imp 92 296
imp 292 297
all 298
+ 8 130
s 21
spec 109 301 234
spec 299 300 302
spec 285 21 303
+ 301 1
= 305 300
spec 265 1 234
+ 251 1
= 308 0
* 54 8
* 54 20
+ 311 54
+ 310 312
+ 51 313
= 0 258
= 258 0
+ 191 1
+ 310 317
+ 51 318
* 1 8
+ 320 312
+ 51 321
+ 319 322
+ 318 321
= 324 313
+ 1 1
= 326 1
* 1 96
+ 328 1
+ 311 329
* 54 96
+ 331 54
+ 191 332
+ 330 333
+ 311 332
= 334 335
+ 51 330
+ 51 333
+ 337 338
+ 51 335
= 339 340
imp 336 341
imp 327 342
* 1 111
+ 344 1
+ 331 345
* 54 111
+ 347 54
+ 328 348
+ 346 349
= 350 8
+ 51 346
+ 51 349
+ 352 353
+ 51 8
= 354 355
imp 351 356
imp 327 357
all 358
= 326 20
* 1 199
+ 361 1
+ 347 362
* 54 199
+ 364 54
+ 344 365
+ 363 366
= 367 8
+ 51 363
+ 51 366
+ 369 370
= 371 209
imp 368 372
imp 360 373
all 374
all 375
* 1 198
+ 377 1
+ 364 378
+ 379 96
= 380 8
+ 51 379
+ 51 96
+ 382 383
= 384 209
imp 381 385
imp 360 386
all 387
all 388
all 389
+ 51 111
+ 391 383
= 392 209
imp 203 393
imp 360 394
all 395
all 396
all 397
all 398
+ 1 199
= 400 20
+ 391 207
= 402 209
imp 203 403
imp 401 404
all 405
all 406
all 407
all 408
all 409
spec 218 1 234
spec 410 1 411
spec 399 318 412
spec 390 321 413
spec 376 1 414
spec 359 313 415
spec 343 0 416
spec 3 1 234
mp 327 417 418
+ 317 312
= 420 312
+ 54 1
= 422 54
+ 329 332
= 424 332
+ 55 329
+ 51 332
+ 426 427
+ 55 332
= 428 429
imp 425 430
imp 423 431
+ 345 348
= 433 8
+ 55 345
+ 51 348
+ 435 436
+ 55 8
= 437 438
imp 434 439
imp 423 440
all 441
= 422 20
+ 362 365
= 444 8
+ 55 362
+ 51 365
+ 446 447
= 448 209
imp 445 449
imp 443 450
all 451
all 452
+ 378 96
= 454 8
+ 55 378
+ 456 383
= 457 209
imp 455 458
imp 443 459
all 460
all 461
all 462
+ 55 111
+ 464 383
= 465 209
imp 203 466
imp 443 467
all 468
all 469
all 470
all 471
+ 54 199
= 473 20
+ 464 207
= 475 209
imp 203 476
imp 474 477
all 478
all 479
all 480
all 481
all 482
spec 218 54 234
spec 483 1 484
spec 472 317 485
spec 463 312 486
spec 453 54 487
spec 442 312 488
spec 432 8 489
spec 3 54 234
mp 423 490 491
+ 1 54
= 493 54
+ 51 1
+ 55 54
+ 495 496
= 497 496
imp 494 498
imp 494 499
= 493 8
= 497 438
imp 501 502
imp 494 503
all 504
= 493 20
= 497 209
imp 501 507
imp 506 508
all 509
all 510
+ 1 96
= 512 8
+ 55 96
+ 495 514
= 515 209
imp 513 516
imp 506 517
all 518
all 519
all 520
+ 391 514
= 522 209
imp 203 523
imp 506 524
all 525
all 526
all 527
all 528
spec 410 54 411
spec 529 1 530
spec 521 54 531
spec 511 54 532
spec 505 54 533
spec 500 20 534
spec 6 54 234
mp 494 535 536
mp 494 537 536
mp 421 492 538
mp 325 419 539
= 130 322
= 8 319
+ 320 330
= 20 543
= 220 0
+ 543 0
= 258 546
imp 545 547
imp 544 548
= 237 0
= 270 11
imp 550 551
imp 178 552
all 553
= 111 8
= 117 11
imp 179 556
imp 555 557
all 558
all 559
spec 186 8 234
spec 560 130 561
spec 554 319 562
spec 549 322 563
= 0 543
= 543 0
+ 1 8
spec 6 8 234
+ 1 318
+ 1 330
= 570 5
= 330 0
+ 8 1
add0 8
law 574
+ 8 317
+ 20 329
= 577 28
= 329 0
add0 1
law 580
= 329 2
spec 52 20 234
refl 317
law 584
subst 582 191 1 583 585
subst 579 326 1 581 586
refl 576
law 588
subst 578 317 1 587 589
+ 0 329
= 330 591
spec 56 8 234
refl 318
law 594
subst 592 310 8 593 595
subst 572 576 573 590 596
subst 572 573 8 575 597
refl 569
law 599
subst 571 318 8 598 600
+ 0 330
= 543 602
spec 52 0 234
refl 319
law 605
subst 603 51 1 604 606
subst 566 569 567 601 607
subst 566 567 8 568 608
subst 565 319 8 609 606
mp 542 564 610
+ 54 20
+ 54 96
= 613 0
+ 191 54
+ 320 615
+ 51 616
+ 311 1
+ 320 618
+ 51 619
+ 617 620
+ 616 619
= 622 321
+ 328 54
+ 191 624
+ 331 1
+ 191 626
+ 625 627
= 628 333
+ 51 625
+ 51 627
+ 630 631
= 632 338
imp 629 633
imp 327 634
+ 344 54
+ 328 636
+ 347 1
+ 328 638
+ 637 639
= 640 8
+ 51 637
+ 51 639
+ 642 643
= 644 355
imp 641 645
imp 327 646
all 647
+ 361 54
+ 344 649
+ 364 1
+ 344 651
+ 650 652
= 653 8
+ 51 650
+ 51 652
+ 655 656
= 657 209
imp 654 658
imp 360 659
all 660
all 661
+ 377 54
+ 361 663
+ 664 96
= 665 8
+ 51 664
+ 667 383
= 668 209
imp 666 669
imp 360 670
all 671
all 672
all 673
spec 399 616 412
spec 674 619 675
spec 662 1 676
spec 648 321 677
spec 635 0 678
mp 327 679 418
+ 615 618
= 681 312
+ 624 626
= 683 332
+ 51 624
+ 51 626
+ 685 686
= 687 427
imp 684 688
imp 327 689
+ 636 638
= 691 8
+ 51 636
+ 51 638
+ 693 694
= 695 355
imp 692 696
imp 327 697
all 698
+ 649 651
= 700 8
+ 51 649
+ 51 651
+ 702 703
= 704 209
imp 701 705
imp 360 706
all 707
all 708
+ 663 96
= 710 8
+ 51 663
+ 712 383
= 713 209
imp 711 714
imp 360 715
all 716
all 717
all 718
spec 399 615 412
spec 719 618 720
spec 709 1 721
spec 699 312 722
spec 690 8 723
mp 327 724 418
+ 51 54
+ 55 1
+ 726 727
= 728 496
imp 423 729
imp 494 730
= 422 8
= 728 438
imp 732 733
imp 494 734
all 735
= 728 209
imp 732 737
imp 506 738
all 739
all 740
= 613 8
+ 726 514
= 743 209
imp 742 744
imp 506 745
all 746
all 747
all 748
spec 529 54 530
spec 749 1 750
spec 741 54 751
spec 736 54 752
spec 731 20 753
mp 494 754 536
mp 423 755 491
mp 682 725 756
mp 623 680 757
= 20 620
= 54 617
+ 320 625
= 54 761
= 96 0
+ 761 0
= 613 764
imp 763 765
imp 762 766
= 54 8
= 111 0
+ 54 111
= 770 11
imp 769 771
imp 768 772
all 773
= 612 11
imp 179 775
imp 768 776
all 777
all 778
spec 186 54 234
spec 779 20 780
spec 774 617 781
spec 767 620 782
= 54 616
= 54 0
+ 320 0
= 54 786
imp 785 787
spec 196 0 234
spec 195 54 789
spec 788 616 790
= 54 615
= 54 192
imp 785 793
+ 328 0
= 8 795
imp 88 796
all 797
spec 196 8 234
spec 798 54 799
spec 794 615 800
= 54 54
= 54 795
imp 785 803
+ 344 0
= 8 805
imp 88 806
all 807
spec 196 20 234
spec 808 54 809
spec 804 54 810
refl 54
law 812
mp 802 811 813
mp 792 801 814
mp 784 791 815
mp 760 783 816
+ 320 627
= 0 818
= 818 0
+ 1 20
spec 6 20 234
+ 1 619
+ 1 627
= 824 5
= 627 0
+ 1 618
+ 1 626
= 828 5
= 626 0
+ 20 1
add0 20
law 832
= 626 2
spec 56 20 234
refl 618
law 836
subst 834 311 20 835 837
subst 830 831 20 833 838
refl 827
law 840
subst 829 618 20 839 841
+ 0 626
= 627 843
spec 52 8 234
refl 619
law 846
subst 844 320 1 845 847
subst 826 827 821 842 848
subst 826 821 20 822 849
refl 823
law 851
subst 825 619 20 850 852
+ 0 627
= 818 854
refl 620
law 856
subst 855 51 1 604 857
subst 820 823 821 853 858
subst 820 821 20 822 859
subst 819 620 20 860 857
mp 759 817 861
subst 614 621 322 758 862
spec 189 20 234
subst 545 612 322 863 864
mp 541 611 865
subst 316 323 314 540 866
refl 300
law 868
subst 315 300 314 867 869
+ 320 317
+ 51 871
+ 314 872
+ 313 871
= 874 313
+ 191 329
+ 335 876
= 877 335
+ 51 876
+ 340 879
= 880 340
imp 878 881
imp 327 882
+ 331 348
+ 328 345
+ 884 885
= 886 8
+ 51 884
+ 51 885
+ 888 889
= 890 355
imp 887 891
imp 327 892
all 893
+ 347 365
+ 344 362
+ 895 896
= 897 8
+ 51 895
+ 51 896
+ 899 900
= 901 209
imp 898 902
imp 360 903
all 904
all 905
* 54 198
+ 907 54
+ 364 908
+ 909 96
= 910 8
+ 51 909
+ 912 383
= 913 209
imp 911 914
imp 360 915
all 916
all 917
all 918
spec 399 313 412
spec 919 871 920
spec 906 1 921
spec 894 313 922
spec 883 0 923
mp 327 924 418
+ 312 317
= 926 312
+ 332 329
= 928 332
+ 51 329
+ 429 930
= 931 429
imp 929 932
imp 423 933
+ 348 345
= 935 8
+ 55 348
+ 51 345
+ 937 938
= 939 438
imp 936 940
imp 423 941
all 942
+ 365 362
= 944 8
+ 55 365
+ 51 362
+ 946 947
= 948 209
imp 945 949
imp 443 950
all 951
all 952
+ 908 96
= 954 8
+ 55 908
+ 956 383
= 957 209
imp 955 958
imp 443 959
all 960
all 961
all 962
spec 472 312 485
spec 963 317 964
spec 953 54 965
spec 943 312 966
spec 934 8 967
mp 423 968 491
+ 496 495
= 970 496
imp 423 971
imp 423 972
= 970 438
imp 732 974
imp 423 975
all 976
= 970 209
imp 732 978
imp 443 979
all 980
all 981
+ 496 383
= 983 209
imp 742 984
imp 443 985
all 986
all 987
all 988
spec 472 54 485
spec 989 1 990
spec 982 54 991
spec 977 54 992
spec 973 20 993
mp 423 994 491
mp 423 995 491
mp 927 969 996
mp 875 925 997
= 1 872
= 301 314
+ 320 335
= 251 1001
= 1 0
+ 1001 0
= 308 1004
imp 1003 1005
imp 1002 1006
= 268 8
+ 268 1
= 1009 11
imp 1003 1010
imp 1008 1011
all 1012
= 287 8
+ 287 20
= 1015 11
imp 179 1016
imp 1014 1017
all 1018
all 1019
spec 186 301 234
spec 1020 1 1021
spec 1013 314 1022
spec 1007 872 1023
= 251 0
+ 54 21
+ 54 180
= 1027 0
+ 310 618
+ 51 1029
+ 617 1030
+ 616 1029
= 1032 313
+ 311 626
+ 625 1034
= 1035 335
+ 51 1034
+ 630 1037
= 1038 340
imp 1036 1039
imp 327 1040
+ 331 638
+ 637 1042
= 1043 8
+ 51 1042
+ 642 1045
= 1046 355
imp 1044 1047
imp 327 1048
all 1049
+ 347 651
+ 650 1051
= 1052 8
+ 51 1051
+ 655 1054
= 1055 209
imp 1053 1056
imp 360 1057
all 1058
all 1059
spec 674 1029 675
spec 1060 1 1061
spec 1050 313 1062
spec 1041 0 1063
mp 327 1064 418
+ 55 626
+ 685 1066
= 1067 429
imp 684 1068
imp 494 1069
+ 55 638
+ 693 1071
= 1072 438
imp 692 1073
imp 494 1074
all 1075
+ 55 651
+ 702 1077
= 1078 209
imp 701 1079
imp 506 1080
all 1081
all 1082
+ 712 514
= 1084 209
imp 711 1085
imp 506 1086
all 1087
all 1088
all 1089
spec 529 615 530
spec 1090 618 1091
spec 1083 54 1092
spec 1076 312 1093
spec 1070 8 1094
mp 494 1095 536
mp 682 1096 756
mp 1033 1065 1097
= 21 1030
= 180 0
= 1027 764
imp 1100 1101
imp 762 1102
= 202 0
+ 54 202
= 1105 11
imp 1104 1106
imp 768 1107
all 1108
spec 779 21 780
spec 1109 617 1110
spec 1103 1030 1111
mp 760 1112 816
+ 620 319
+ 619 318
= 1115 1029
+ 627 330
= 1117 1034
+ 631 337
= 1119 1037
imp 1118 1120
imp 327 1121
+ 639 346
= 1123 8
+ 643 352
= 1125 355
imp 1124 1126
imp 327 1127
all 1128
+ 652 363
= 1130 8
+ 656 369
= 1132 209
imp 1131 1133
imp 360 1134
all 1135
all 1136
+ 907 1
+ 361 1138
+ 1139 96
= 1140 8
+ 51 1139
+ 1142 383
= 1143 209
imp 1141 1144
imp 360 1145
all 1146
all 1147
all 1148
spec 399 619 412
spec 1149 318 1150
spec 1137 1 1151
spec 1129 1029 1152
spec 1122 0 1153
mp 327 1154 418
+ 618 317
= 1156 618
+ 626 329
= 1158 626
+ 686 426
= 1160 1066
imp 1159 1161
imp 494 1162
+ 638 345
= 1164 8
+ 694 435
= 1166 438
imp 1165 1167
imp 494 1168
all 1169
+ 651 362
= 1171 8
+ 703 446
= 1173 209
imp 1172 1174
imp 506 1175
all 1176
all 1177
+ 1138 96
= 1179 8
+ 51 1138
+ 1181 514
= 1182 209
imp 1180 1183
imp 506 1184
all 1185
all 1186
all 1187
spec 529 618 530
spec 1188 317 1189
spec 1178 54 1190
spec 1170 618 1191
spec 1163 8 1192
mp 494 1193 536
+ 727 495
= 1195 727
imp 327 1196
imp 423 1197
= 326 8
= 1195 438
imp 1199 1200
imp 423 1201
all 1202
= 1195 209
imp 1199 1204
imp 443 1205
all 1206
all 1207
+ 727 383
= 1209 209
imp 513 1210
imp 443 1211
all 1212
all 1213
all 1214
spec 472 1 485
spec 1215 1 1216
spec 1208 54 1217
spec 1203 1 1218
spec 1198 20 1219
mp 423 1220 491
mp 327 1221 418
mp 1157 1194 1222
mp 1116 1155 1223
= 96 818
+ 818 0
= 180 1226
imp 179 1227
imp 1225 1228
= 202 11
imp 763 1230
imp 555 1231
all 1232
= 199 8
+ 199 20
= 1235 11
imp 179 1236
imp 1234 1237
all 1238
all 1239
spec 186 20 234
spec 1240 8 1241
spec 1233 620 1242
spec 1229 319 1243
mp 759 1244 861
mp 542 1245 610
subst 1100 1114 1030 1224 1246
mp 1099 1113 1247
subst 1028 1031 314 1098 1248
spec 189 21 234
subst 1025 1026 314 1249 1250
mp 1000 1024 1251
= 1 871
= 1 786
imp 1003 1254
spec 195 1 789
spec 1255 871 1256
= 1 317
= 1 192
imp 1003 1259
spec 798 1 799
spec 1260 317 1261
= 1 1
= 1 795
imp 1003 1264
spec 808 1 809
spec 1265 1 1266
refl 1
law 1268
mp 1263 1267 1269
mp 1258 1262 1270
mp 1253 1257 1271
mp 999 1252 1272
subst 309 873 314 998 1273
subst 309 314 300 870 1274
mp 306 307 1275
intro 1276
mp 267 304 1277
= 28 96
imp 1279 83
all 1280
imp 1281 83
= 97 111
imp 1283 83
all 1284
imp 1285 83
+ 111 8
= 275 1287
imp 1288 83
all 1289
imp 1290 83
imp 242 1291
imp 1286 1292
= 112 199
imp 1294 83
all 1295
imp 1296 83
+ 199 8
= 118 1298
imp 1299 83
all 1300
imp 1301 83
imp 92 1302
imp 1297 1303
all 1304
+ 199 0
= 1306 96
imp 1307 83
all 1308
imp 1309 83
+ 1235 0
= 1311 119
imp 1312 83
all 1313
imp 1314 83
imp 92 1315
imp 1310 1316
all 1317
all 1318
spec 128 8 234
spec 1319 20 1320
spec 1305 130 1321
spec 1293 8 1322
mp 1282 1323 234
mp 231 1324 234
mp 263 1278 1325
mp 256 257 1326
intro 1327
mp 236 250 1328
mp 224 234 1329
mp 225 235 1330
intro 1331
imp 233 83
imp 226 1333
mp 233 234 234
intro 1335
intro 1336
mp 1334 234 1337
intro 1338
dne 1339
mp 233 1332 1340
intro 1341
mp 226 234 234
intro 1343
intro 1344
mp 1334 234 1345
intro 1346
dne 1347
mp 226 1342 1348
intro 1349
intro 1350
gen 1351
gen 1352
gen 1353
intro 1354
v n7
* 1356 8
+ 1357 199
* 198 8
+ 1359 111
+ 1358 1360
= 1361 0
* 200 0
+ 1363 202
+ 1356 198
* 1365 8
+ 1366 286
= 1367 0
+ 70 202
* 96 8
+ 1370 286
+ 1370 0
= 1371 1372
refl 1369
law 1374
subst 1373 202 8 234 1375
+ 64 286
= 1367 1377
refl 1364
law 1379
subst 1378 200 20 234 1380
subst 1368 1369 209 1376 1381
* 0 199
* 0 198
+ 96 111
+ 1384 1385
+ 1383 1386
= 0 1367
+ 1383 1384
+ 1389 1385
* 8 198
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
spec 26 1383 234
spec 1403 1384 1404
spec 1397 1385 1405
+ 1389 202
+ 1393 286
= 1408 1394
+ 0 199
= 1306 1410
spec 18 111 234
spec 1411 96 1412
refl 1407
law 1414
subst 1409 202 1385 1413 1415
+ 0 286
= 1367 1417
= 1366 0
+ 199 198
* 1420 0
+ 198 1356
* 1422 8
= 1423 0
+ 206 204
+ 1359 1357
= 1426 0
+ 1383 204
+ 1391 1357
+ 1391 0
= 1429 1430
* 1356 0
* 0 1356
= 1432 1433
spec 66 198 234
spec 1434 0 1435
refl 1428
law 1437
subst 1431 204 1384 1436 1438
+ 0 1357
= 1426 1440
= 204 1384
spec 66 199 234
spec 1442 0 1443
refl 1425
law 1445
subst 1441 206 1383 1444 1446
subst 1427 1428 1389 1439 1447
* 1422 0
+ 204 1432
= 1449 1450
+ 1356 8
* 1452 0
+ 1432 59
= 1453 1454
all 1455
spec 80 199 234
spec 1456 198 1457
spec 1451 0 1458
subst 1424 1425 1389 1448 1459
= 1366 64
+ 1356 0
+ 0 1356
= 1462 1463
spec 18 198 234
spec 1464 199 1465
refl 1363
law 1467
subst 1461 200 1420 1466 1468
subst 1419 1421 1389 1460 1469
subst 1418 1363 1389 1470 1380
subst 1368 1407 1390 1416 1471
subst 1368 1390 1387 1406 1472
subst 1388 1364 1387 1473 1380
+ 1384 111
+ 1383 96
+ 1475 1476
+ 1392 199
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
spec 37 1384 234
spec 1492 1383 1493
spec 1485 1385 1494
+ 111 1476
+ 1384 1496
+ 199 1479
+ 1392 1498
= 1499 1395
= 1498 0
+ 1383 202
+ 1391 286
= 1503 1430
refl 1502
law 1505
subst 1504 202 1385 1413 1506
+ 199 1430
+ 1391 1306
= 1508 1509
+ 198 11
+ 198 0
+ 8 1512
= 1511 1513
all 1514
spec 37 111 234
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
spec 26 1384 234
spec 1529 111 1530
spec 1525 1476 1531
subst 1481 1497 1483 1522 1532
subst 1481 1483 1387 1495 1533
+ 1475 207
+ 1478 1360
= 1536 1523
+ 0 111
= 1360 1538
refl 207
law 1540
subst 1539 206 1383 1444 1541
refl 1535
law 1543
subst 1537 207 1476 1542 1544
+ 0 1360
= 1361 1546
= 1358 1410
refl 205
law 1549
subst 1548 204 1384 1436 1550
refl 208
law 1552
subst 1547 205 1475 1551 1553
subst 1362 1535 1477 1545 1554
subst 1362 1477 1387 1534 1555
subst 1362 1387 1364 1474 1556
subst 1362 1364 209 1382 1557
intro 1558
intro 1559
gen 1560
gen 1561
gen 1562
gen 1563
gen 1564
gen 1565
gen 1566
mp 219 1355 1567
intro 1568
+ 328 8
= 0 1570
= 1570 0
spec 6 0 234
= 1570 16
refl 192
law 1575
subst 1574 191 1 583 1576
subst 1572 5 0 1573 1577
subst 1571 192 0 1578 1576
subst 179 0 192 1579 234
intro 1580
gen 1581
gen 1582
gen 1583
mp 197 1569 1584
intro 1585
= 9 0
+ 0 54
spec 18 0 234
spec 17 54 1589
+ 8 54
= 0 1591
= 1591 0
s 2
s 573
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
subst 1587 1588 188 1590 1607
gen 1608
mp 190 1586 1609
intro 1610
+ 8 20
+ 20 96
= 1613 28
refl 1612
law 1615
subst 1614 20 0 234 1616
+ 0 96
= 202 1618
refl 180
law 1620
subst 1619 96 8 234 1621
subst 1104 1612 11 1617 1622
intro 1623
intro 1624
gen 1625
gen 1626
gen 1627
gen 1628
mp 187 1611 1629
intro 1630
imp 225 83
spec 169 0 234
spec 168 8 1633
imp 105 83
= 11 96
imp 1636 83
all 1637
imp 1638 83
imp 1635 1639
spec 160 8 234
spec 1640 0 1641
mp 154 1642 234
mp 158 1634 1643
imp 179 105
spec 94 8 234
spec 1645 0 1646
refl 0
law 1648
subst 225 0 8 234 1649
mp 88 1647 1650
mp 92 234 1651
intro 1652
mp 1632 1644 1653
intro 1654
gen 1655
gen 1656
mp 177 1631 1657
intro 1658
spec 152 0 234
mp 146 1660 234
= 238 96
imp 1662 83
all 1663
imp 1664 83
spec 1663 0 234
+ 237 8
= 1667 0
= 0 96
= 0 117
refl 119
law 1671
subst 1670 119 20 234 1672
refl 20
law 1674
subst 1669 20 119 1673 1675
= 1667 112
= 0 20
refl 8
law 1679
subst 1678 8 147 234 1680
+ 54 1618
+ 96 147
+ 111 9
= 0 1684
= 1684 0
+ 96 188
+ 54 8
+ 111 1688
= 1689 0
+ 54 97
+ 54 1287
= 1692 188
= 112 1538
spec 18 96 234
spec 1694 0 1695
refl 1691
law 1697
subst 1693 97 1618 1696 1698
+ 111 188
+ 54 112
= 1700 1701
+ 199 11
+ 8 1306
= 1703 1704
all 1705
spec 37 96 234
spec 1706 54 1707
spec 1702 0 1708
subst 1690 1691 1682 1699 1709
= 1684 112
refl 1683
law 1712
subst 1711 147 188 1608 1713
subst 1686 1687 1682 1710 1714
subst 1685 1683 1682 1715 1713
+ 613 0
+ 770 8
= 1718 0
+ 770 0
= 1720 1701
+ 1688 0
+ 54 11
= 1722 1723
all 1724
spec 26 54 234
spec 1725 96 1726
spec 1721 0 1727
subst 1719 1691 1682 1699 1728
= 1667 16
+ 96 54
spec 1694 54 1695
+ 111 54
= 0 1733
= 1733 0
+ 96 1
s 1736
+ 111 1
s 1738
= 1739 147
add0 96
law 1741
refl 1737
law 1743
subst 1740 1736 96 1742 1744
addS 96 1
law 1746
subst 1735 1737 220 1745 1747
refl 1731
law 1749
subst 1734 1731 220 1748 1750
subst 550 1731 613 1732 1751
refl 227
law 1753
subst 1730 220 613 1752 1754
subst 1668 1717 1682 1729 1755
subst 1668 1682 1683 1716 1756
subst 1677 147 8 1681 1757
subst 1668 119 20 1676 1758
mp 228 1666 1759
intro 1760
mp 1665 234 1761
intro 1762
gen 1763
mp 150 1661 1764
intro 1765
dne 1766
mp 231 234 1767
intro 1768
= 96 97
subst 225 0 1 234 1649
= 0 1736
refl 831
law 1773
subst 1772 831 20 833 1774
subst 1770 1 0 1771 1775
subst 763 28 8 234 1776
mp 40 234 1777
intro 1778
dne 1779
mp 231 234 1780
intro 1781
mp 146 1769 1782
intro 1783
dne 1784
mp 231 234 1785
intro 1786
gen 1787
mp 91 234 1788
intro 1789
dne 1790
intro 1791
intro 1792
gen 1793
gen 1794
mp 170 1659 1795
intro 1796
imp 166 83
= 11 130
imp 1799 83
all 1800
imp 1801 83
imp 1798 1802
all 1803
imp 160 1804
all 1805
imp 86 83
= 11 1
imp 1808 83
all 1809
imp 1810 83
imp 1807 1811
all 1812
ind 160
spec 86 0 234
mp 86 234 1815
intro 1816
dne 1817
intro 1818
gen 1819
mp 1813 1814 1820
= 28 220
imp 1822 83
all 1823
imp 1824 83
= 11 237
imp 1826 83
all 1827
imp 1828 83
spec 137 0 234
spec 136 20 1830
= 112 8
imp 1832 83
all 1833
imp 1834 83
imp 1835 83
= 11 111
imp 1837 83
all 1838
imp 1839 83
imp 1836 1840
spec 1841 0 234
= 238 9
imp 1843 83
all 1844
imp 1845 83
imp 1835 1846
spec 137 20 234
spec 1847 0 1848
mp 105 1849 234
subst 242 147 8 1681 1850
mp 231 234 1851
intro 1852
mp 1635 1842 1853
mp 1639 1831 1854
subst 1829 147 8 1681 1855
mp 1825 234 1856
intro 1857
gen 1858
mp 150 1661 1859
intro 1860
dne 1861
mp 1802 234 1862
intro 1863
= 11 220
imp 1865 83
all 1866
imp 1867 83
spec 86 9 234
subst 1868 1 0 1771 1869
mp 1802 234 1870
intro 1871
mp 146 1864 1872
intro 1873
dne 1874
intro 1875
gen 1876
intro 1877
gen 1878
mp 1806 1821 1879
mp 161 1797 1880
intro 1881
= 147 1
imp 1883 83
= 9 147
imp 1885 83
all 1886
imp 1887 83
imp 1884 1888
imp 152 1889
all 1890
imp 1263 83
= 1 147
imp 1893 83
all 1894
imp 1895 83
imp 1892 1896
ind 152
mp 1263 234 1269
intro 1899
dne 1900
intro 1901
mp 1897 1898 1902
= 147 147
spec 1886 0 234
refl 147
law 1906
mp 1904 1905 1907
intro 1908
intro 1909
intro 1910
gen 1911
mp 1891 1903 1912
mp 153 1882 1913
intro 1914
nz 0
law 1916
+ 8 147
= 1918 573
+ 0 9
= 1920 2
= 9 1
imp 1921 1922
+ 0 130
= 1924 16
= 130 8
imp 1925 1926
all 1927
spec 49 147 234
spec 1928 1 1929
spec 1923 8 1930
+ 20 9
= 1932 0
+ 130 8
= 1934 0
= 0 831
refl 573
law 1937
subst 1936 573 8 575 1938
subst 1935 8 573 1939 234
+ 54 16
= 0 1934
+ 612 8
= 1943 0
= 1026 188
= 28 45
spec 18 8 234
spec 1946 0 1947
refl 1723
law 1949
subst 1945 11 16 1948 1950
+ 612 0
+ 54 28
= 1952 1953
spec 1725 8 1726
spec 1954 0 1955
subst 1944 1723 1941 1951 1956
= 1934 16
= 130 0
spec 1946 54 1947
+ 20 54
= 0 1961
= 1961 0
s 831
= 1964 147
refl 1595
law 1966
subst 1965 573 8 575 1967
addS 8 1
law 1969
subst 1963 1595 9 1968 1970
refl 1591
law 1972
subst 1962 1591 9 1971 1973
subst 1959 1591 1688 1960 1974
refl 10
law 1976
subst 1958 9 1688 1975 1977
subst 1935 1722 1941 1957 1978
subst 1942 10 1941 1979 1977
+ 8 188
+ 20 1688
= 1982 0
+ 20 188
= 1984 1953
+ 96 11
+ 8 97
= 1986 1987
all 1988
spec 37 8 234
spec 1989 54 1990
spec 1985 0 1991
subst 1983 1723 1941 1951 1992
= 1932 28
refl 1918
law 1995
subst 1994 147 188 1608 1996
subst 1933 1981 1941 1993 1997
subst 1933 1941 10 1980 1998
subst 1933 10 573 1940 1999
mp 1919 1931 2000
mp 1883 1917 2001
mp 83 234 2002
intro 2003
gen 2004
mp 141 234 2005
intro 2006
dne 2007
intro 2008
gen 2009
mp 144 1915 2010
intro 2011
= 227 130
imp 2013 83
all 2014
imp 2015 83
spec 2014 0 234
+ 220 8
= 2018 147
= 0 119
refl 28
law 2021
subst 2020 28 8 234 2022
subst 1678 8 28 2023 1680
= 2018 0
+ 54 45
s 28
s 119
= 0 2028
= 2028 0
+ 45 54
+ 8 96
+ 2032 54
= 2033 0
+ 0 612
= 1981 1723
spec 37 0 234
spec 36 54 2037
spec 2036 20 2038
+ 0 1961
+ 8 1731
= 2041 11
= 97 1618
spec 18 20 234
spec 2043 54 2044
refl 2040
law 2046
subst 2042 1961 612 2045 2047
+ 2032 0
= 2049 1987
spec 26 0 234
spec 25 20 2051
spec 2050 54 2052
subst 2034 2040 2035 2048 2053
subst 2034 2035 2026 2039 2054
s 45
= 0 2033
+ 45 1
s 2058
+ 2032 1
s 2060
= 2061 147
add0 45
law 2063
refl 2059
law 2065
subst 2062 2058 45 2064 2066
addS 45 1
law 2068
subst 2034 2059 2056 2067 2069
refl 2031
law 2071
subst 2057 2031 2056 2070 2072
= 2028 147
spec 2043 0 2044
refl 2027
law 2076
subst 2074 28 45 2075 2077
subst 2030 2056 2031 2073 2078
subst 2030 2031 2026 2055 2079
subst 2029 2027 2026 2080 2077
+ 613 8
= 2082 0
+ 54 119
= 2084 188
refl 1953
law 2086
subst 2085 28 45 2075 2087
= 1717 1691
spec 1725 20 1726
spec 2089 0 2090
subst 2083 1953 2026 2088 2091
= 2018 16
= 0 1731
= 1731 0
= 1737 147
refl 1964
law 2097
subst 2096 831 20 833 2098
addS 20 1
law 2100
subst 2095 1964 130 2099 2101
refl 1961
law 2103
subst 2094 1961 130 2102 2104
subst 545 1961 612 2045 2105
refl 131
law 2107
subst 2093 130 612 2106 2108
subst 2025 1952 2026 2092 2109
subst 2025 2026 2027 2081 2110
subst 2019 28 8 2024 2111
mp 132 2017 2112
intro 2113
mp 2016 234 2114
intro 2115
gen 2116
mp 91 234 2117
intro 2118
dne 2119
intro 2120
gen 2121
gen 2122
mp 138 2012 2123
intro 2124
+ 199 96
+ 2126 0
= 2127 117
imp 2128 83
all 2129
imp 2130 83
+ 198 111
+ 2132 0
= 2133 2126
imp 2134 83
all 2135
imp 2136 83
+ 2126 11
= 2138 117
spec 2135 11 234
+ 2132 21
= 2141 1618
= 0 199
+ 198 20
= 0 2144
refl 1298
law 2146
subst 2145 1298 111 234 2147
refl 111
law 2149
subst 2143 111 1298 2148 2150
+ 2144 0
= 2141 2152
= 0 1287
refl 97
law 2155
subst 2154 97 20 234 2156
subst 1669 20 97 2157 1675
= 2141 0
+ 96 199
+ 8 2160
+ 0 2161
+ 1298 97
+ 2144 1287
= 0 2164
= 2164 0
+ 8 199
+ 2167 1618
+ 20 198
+ 8 111
+ 2169 2170
= 2171 0
+ 0 2160
+ 8 2173
spec 1989 0 1990
spec 35 2160 2175
+ 199 1618
+ 8 2177
+ 198 2170
+ 20 2179
= 2180 28
= 2179 0
+ 0 2126
+ 8 2132
= 2184 11
+ 0 198
= 1512 2186
spec 18 199 234
spec 2187 96 2188
refl 2183
law 2190
subst 2185 2126 2160 2189 2191
+ 1356 11
+ 8 1462
= 2193 2194
all 2195
spec 37 199 234
spec 2196 0 2197
spec 1514 96 2198
subst 2182 2183 2173 2192 2199
refl 2178
law 2201
subst 2181 2177 2173 2200 2202
+ 2169 0
+ 20 1512
= 2204 2205
+ 119 0
= 2207 1986
all 2208
spec 26 8 234
spec 2209 199 2210
spec 2206 1618 2211
subst 2172 2178 2174 2203 2212
subst 2172 2174 2162 2176 2213
+ 2167 97
+ 2169 1287
= 2216 2204
refl 2215
law 2218
subst 2217 97 1618 1696 2219
+ 0 1287
= 2164 2221
spec 2187 8 2188
refl 2163
law 2224
subst 2222 1298 2167 2223 2225
subst 2166 2215 2168 2220 2226
subst 2166 2168 2162 2214 2227
subst 2165 2163 2162 2228 2225
+ 2160 16
+ 111 198
+ 2231 1612
= 2232 0
+ 0 2167
+ 96 2234
+ 8 2169
+ 111 2236
= 2237 0
+ 96 2167
+ 0 2239
+ 111 2169
+ 8 2241
= 2242 11
+ 111 28
+ 20 112
= 2244 2245
spec 1706 8 1707
spec 2246 199 2247
refl 2240
law 2249
subst 2243 2239 2161 2248 2250
+ 111 11
+ 8 112
= 2252 2253
spec 1706 0 1707
spec 2254 2167 2255
subst 2238 2240 2162 2251 2256
+ 199 16
+ 96 2258
+ 198 1612
+ 111 2260
= 2261 112
= 2260 0
+ 0 1298
+ 8 2144
= 2265 11
refl 2264
law 2267
subst 2266 1298 2167 2223 2268
spec 1514 8 2198
subst 2263 2264 2234 2269 2270
refl 2259
law 2272
subst 2262 2258 2234 2271 2273
+ 2231 0
+ 111 1512
= 2275 2276
+ 1298 0
= 2278 1703
all 2279
spec 26 96 234
spec 2280 199 2281
spec 2277 16 2282
subst 2233 2259 2235 2274 2283
subst 2233 2235 2162 2257 2284
+ 2160 11
+ 2231 21
= 2287 2275
refl 2286
law 2289
subst 2288 11 16 1948 2290
+ 0 21
= 2141 2292
refl 2138
law 2294
subst 2293 2126 2160 2189 2295
subst 2159 2286 2230 2291 2296
subst 2159 2230 2162 2285 2297
subst 2159 2162 2163 2229 2298
subst 2153 97 20 2158 2299
subst 2142 1298 111 2151 2300
mp 2139 2140 2301
intro 2302
mp 2137 234 2303
intro 2304
gen 2305
mp 100 234 2306
intro 2307
dne 2308
mp 2131 234 2309
intro 2310
gen 2311
mp 115 234 2312
intro 2313
dne 2314
intro 2315
intro 2316
gen 2317
gen 2318
gen 2319
gen 2320
mp 129 2125 2321
intro 2322
= 112 20
imp 2324 83
all 2325
imp 2326 83
= 2252 20
spec 1308 11 234
+ 199 21
= 2330 0
= 2330 16
= 0 111
= 0 1235
refl 1287
law 2335
subst 2334 1287 96 234 2336
refl 96
law 2338
subst 2333 96 1287 2337 2339
+ 0 2170
+ 1287 0
+ 1235 8
= 0 2343
= 2343 0
+ 2170 0
+ 20 199
+ 2347 8
= 2348 0
+ 8 1538
spec 35 111 2175
+ 20 1298
= 2352 28
spec 1411 0 1412
refl 2253
law 2355
subst 2353 112 1538 2354 2356
+ 2347 0
+ 20 1306
= 2358 2359
spec 2209 111 2210
spec 2360 0 2361
subst 2349 2253 2350 2357 2362
subst 2349 2350 2341 2351 2363
= 2343 16
spec 1411 8 1412
refl 2342
law 2367
subst 2365 1287 2170 2366 2368
subst 2345 2346 2341 2364 2369
subst 2344 2342 2341 2370 2368
+ 111 16
+ 199 1612
= 2373 0
+ 8 1235
= 2375 11
refl 2221
law 2377
subst 2376 1287 2170 2366 2378
spec 1515 0 1516
spec 1705 8 2380
subst 2374 2221 2341 2379 2381
= 2330 1306
refl 2252
law 2384
subst 2383 11 16 1948 2385
subst 2331 2372 2341 2382 2386
subst 2331 2341 2342 2371 2387
subst 2332 1287 96 2340 2388
subst 2331 97 20 2158 2389
mp 2328 2329 2390
intro 2391
mp 1310 234 2392
intro 2393
gen 2394
mp 100 234 2395
intro 2396
dne 2397
mp 2327 234 2398
intro 2399
gen 2400
mp 100 234 2401
intro 2402
dne 2403
intro 2404
intro 2405
gen 2406
gen 2407
gen 2408
mp 110 2323 2409
intro 2410
= 573 0
spec 90 1 234
= 831 0
subst 2414 8 0 234 575
mp 2412 2413 2415
intro 2416
intro 2417
gen 2418
gen 2419
mp 95 2411 2420
intro 2421
spec 84 0 234
mp 6 2423 1573
intro 2424
gen 2425
mp 87 2422 2426
intro 2427
* 180 8
= 2429 0
* 0 21
* 8 180
= 2432 0
* 0 20
+ 2434 64
* 8 96
* 8 20
+ 2436 2437
= 2438 0
+ 70 64
+ 1370 2437
= 2441 1372
spec 66 0 234
spec 65 8 2443
refl 2440
law 2445
subst 2442 64 59 2444 2446
+ 0 2437
= 2438 2448
spec 65 20 2443
refl 2435
law 2451
subst 2449 2434 70 2450 2452
subst 2439 2440 77 2447 2453
* 8 97
+ 2436 59
= 2455 2456
spec 74 0 234
spec 73 20 2458
spec 2457 8 2459
subst 2433 2435 77 2454 2460
* 180 0
* 0 180
= 2462 2463
spec 66 21 234
spec 2464 0 2465
subst 2430 2431 77 2461 2466
gen 2467
gen 2468
gen 2469
mp 81 2428 2470
intro 2471
* 20 1918
* 20 147
+ 69 2474
= 2473 2475
imp 72 2476
all 2477
* 8 2
* 8 1
+ 59 2480
= 2479 2481
ind 72
* 20 573
= 2484 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2488 2489
* 20 1
= 0 2491
mul0 8
law 2493
refl 2480
law 2495
subst 2492 2480 1 2494 2496
refl 2487
law 2498
subst 2490 1 2480 2497 2499
= 0 2488
add0 59
law 2502
subst 2501 2487 59 2503 2499
subst 2486 2487 2481 2500 2504
= 2484 70
refl 2479
law 2507
subst 2506 2 0 1598 2508
subst 2485 59 2481 2505 2509
mp 2482 2483 2510
* 96 1932
= 2512 0
* 20 12
* 96 301
= 2515 0
+ 68 20
* 96 21
+ 2518 96
= 2519 0
+ 71 20
* 96 20
+ 2522 1370
+ 2523 96
= 2524 0
+ 70 20
+ 69 2526
+ 1370 96
+ 2522 2528
+ 2522 0
= 2529 2530
* 96 9
= 0 2532
mulS 20 0
law 2534
refl 2474
law 2536
subst 2533 2474 2526 2535 2537
refl 2527
law 2539
subst 2531 2526 2474 2538 2540
+ 2523 0
+ 2522 1372
= 2542 2543
* 111 96
+ 2545 8
+ 2546 0
+ 2545 11
= 2547 2548
all 2549
spec 26 69 234
spec 2550 70 2551
spec 2544 20 2552
subst 2525 2527 2475 2541 2553
= 2519 1618
refl 2517
law 2556
subst 2555 68 71 234 2557
subst 2520 2521 2475 2554 2558
mulS 20 11
law 2560
subst 2516 2517 2475 2559 2561
* 96 0
= 2512 2563
addS 8 0
law 2565
refl 2473
law 2567
subst 2564 1918 12 2566 2568
subst 2513 2514 2475 2562 2569
intro 2570
gen 2571
mp 2478 2511 2572
gen 2573
gen 2574
mp 75 2472 2575
intro 2576
* 8 147
* 147 8
= 2578 2579
imp 65 2580
all 2581
* 0 1
= 2583 51
ind 65
= 2480 0
= 0 320
refl 51
law 2588
subst 2587 51 1 604 2589
mul0 0
law 2591
subst 2586 1 51 2590 2592
mp 2584 2585 2593
* 20 9
= 2595 0
+ 59 8
+ 69 20
= 2598 0
+ 64 8
* 9 20
= 0 2601
spec 62 0 234
spec 61 8 2603
refl 2579
law 2605
subst 2602 2579 2600 2604 2606
= 2598 45
refl 2597
law 2609
subst 2608 59 64 234 2610
subst 2599 2600 2579 2607 2611
mulS 8 0
law 2613
subst 2596 2597 2579 2612 2614
intro 2615
gen 2616
mp 2582 2594 2617
gen 2618
mp 67 2577 2619
intro 2620
* 9 147
+ 2578 147
= 2622 2623
imp 61 2624
all 2625
* 147 1
+ 2583 1
= 2627 2628
ind 61
* 9 1
= 2631 0
+ 2480 1
= 0 2633
add0 2583
law 2635
refl 2628
law 2637
subst 2634 2628 2583 2636 2638
= 0 2480
refl 2583
law 2641
subst 2640 2583 1 2592 2642
subst 1003 2583 2628 2639 2643
mul0 147
law 2645
subst 2632 1 2628 2644 2646
mp 2629 2630 2647
* 130 9
= 2649 0
+ 58 9
* 130 8
+ 2652 130
= 2653 0
+ 60 9
+ 69 8
+ 2656 130
= 2657 0
+ 60 8
s 2659
+ 2656 20
s 2661
= 2662 0
+ 2597 0
s 2664
+ 2598 8
s 2666
= 2667 0
+ 2597 147
+ 2598 9
= 2670 1920
= 0 2595
refl 2578
law 2673
subst 2672 2578 2597 2614 2674
refl 2669
law 2676
subst 2671 2597 2578 2675 2677
= 0 2670
addS 2597 0
law 2680
subst 2679 2669 2665 2681 2677
subst 2668 2669 2623 2678 2682
= 2662 147
+ 2656 0
+ 2489 8
= 2685 2686
+ 2522 8
+ 2688 0
+ 2530 8
= 2689 2690
all 2691
spec 32 59 234
spec 2692 0 2693
spec 2687 8 2694
refl 2660
law 2696
subst 2684 2659 2664 2695 2697
subst 2663 2665 2623 2683 2698
addS 60 8
law 2700
subst 2658 2660 2623 2699 2701
= 2653 1924
refl 2651
law 2704
subst 2703 58 60 234 2705
subst 2654 2655 2623 2702 2706
mulS 9 0
law 2708
subst 2650 2651 2623 2707 2709
intro 2710
gen 2711
mp 2626 2648 2712
gen 2713
mp 63 2621 2714
intro 2715
* 54 147
= 2717 147
imp 56 2718
all 2719
* 54 1
= 2721 1
ind 56
mul0 54
law 2724
mp 2722 2723 2725
* 54 9
= 2727 0
+ 310 54
= 2729 0
s 727
+ 310 1
s 2732
= 2733 0
s 55
s 310
= 2736 147
refl 2735
law 2738
subst 2737 55 0 234 2739
= 2733 147
add0 55
law 2742
refl 2731
law 2744
subst 2741 727 55 2743 2745
subst 2734 2735 147 2740 2746
addS 55 1
law 2748
subst 2730 2731 147 2747 2749
mulS 54 0
law 2751
subst 2728 496 147 2750 2752
intro 2753
gen 2754
mp 2720 2726 2755
mp 57 2716 2756
intro 2757
* 1 147
= 2759 1
imp 52 2760
all 2761
* 1 1
= 2763 1
ind 52
mul0 1
law 2766
mp 2764 2765 2767
* 1 9
= 2769 0
+ 320 1
= 2771 0
add0 51
law 2773
subst 2772 51 1 234 2774
mulS 1 0
law 2776
subst 2770 495 1 2775 2777
intro 2778
gen 2779
mp 2762 2768 2780
mp 53 2758 2781
intro 2782
= 97 28
= 96 20
imp 2784 2785
= 112 11
imp 2787 555
all 2788
spec 43 20 234
spec 2789 8 2790
spec 2786 0 2791
= 119 0
= 2032 0
spec 17 8 1589
subst 2794 16 11 2795 234
subst 2793 45 11 2796 2075
mp 39 2792 2797
intro 2798
gen 2799
gen 2800
gen 2801
mp 50 2783 2802
intro 2803
+ 20 147
= 2805 1918
imp 2806 40
imp 41 2807
all 2808
= 573 2
imp 2810 88
ind 41
subst 2414 2 0 1598 234
subst 179 573 0 2813 1939
intro 2814
mp 2811 2812 2815
= 2027 12
inj 28 11
law 2818
+ 96 9
= 2820 0
subst 2821 1918 12 2566 234
= 0 2820
addS 20 0
law 2824
refl 2805
law 2826
subst 2823 2805 2027 2825 2827
subst 2030 2805 12 2822 2828
mp 2817 2819 2829
mp 39 234 2830
intro 2831
intro 2832
gen 2833
mp 2809 2816 2834
gen 2835
gen 2836
mp 44 2804 2837
intro 2838
+ 96 21
= 2840 0
+ 180 8
= 2842 0
+ 1612 0
+ 1613 0
+ 20 97
= 2845 2846
spec 2209 20 2210
spec 2847 0 2848
= 2842 16
spec 2043 8 2044
refl 22
law 2852
subst 2850 21 1612 2851 2853
subst 2843 2844 34 2849 2854
= 0 2842
+ 180 0
+ 96 28
= 2857 2858
= 2342 2252
all 2860
spec 26 20 234
spec 2861 8 2862
spec 2859 0 2863
subst 2856 22 23 2864 2853
subst 2841 22 34 2855 2865
gen 2866
gen 2867
gen 2868
mp 38 2839 2869
intro 2870
+ 20 16
+ 119 20
= 0 2873
spec 2861 0 2862
spec 2208 8 2875
refl 29
law 2877
subst 2874 29 2872 2876 2878
= 2840 97
refl 23
law 2881
subst 2880 11 16 1948 2882
subst 2841 2872 29 2879 2883
subst 2843 23 29 2884 2864
gen 2885
gen 2886
gen 2887
mp 33 2871 2888
intro 2889
+ 21 147
+ 20 1918
= 2891 2892
imp 24 2893
all 2894
+ 11 1
+ 8 2
= 2896 2897
ind 24
+ 21 1
= 2900 0
= 21 28
= 0 573
refl 2
law 2904
subst 2903 2 0 1598 2905
refl 11
law 2907
subst 2902 0 2 2906 2908
add0 11
law 2910
subst 2901 11 2897 2909 2911
mp 2898 2899 2912
+ 180 9
= 2914 0
s 22
s 2842
= 2917 0
s 23
s 2840
= 2920 0
+ 20 12
+ 96 301
= 2923 97
= 0 1932
subst 2925 1918 12 2566 1996
refl 2922
law 2927
subst 2924 12 1918 2926 2928
= 0 2923
addS 20 11
law 2931
subst 2930 2922 2919 2932 2928
subst 2921 2922 2892 2929 2933
= 2917 147
refl 2916
law 2936
subst 2935 22 23 234 2937
subst 2918 2919 2892 2934 2938
addS 21 0
law 2940
subst 2915 2916 2892 2939 2941
intro 2942
gen 2943
mp 2895 2913 2944
gen 2945
gen 2946
mp 27 2890 2947
intro 2948
+ 147 8
= 1918 2950
imp 17 2951
all 2952
= 2 5
ind 17
= 0 567
refl 5
law 2957
subst 2956 5 0 1573 2958
subst 2412 0 5 2959 1598
mp 2954 2955 2960
= 301 0
s 16
+ 9 20
= 0 2964
spec 14 0 234
spec 13 8 2966
refl 2950
law 2968
subst 2965 2950 2963 2967 2969
= 301 147
refl 12
law 2972
subst 2971 11 16 234 2973
subst 2962 2963 2950 2970 2974
subst 1933 12 2950 2975 2566
intro 2976
gen 2977
mp 2953 2961 2978
gen 2979
mp 19 2949 2980
intro 2981
+ 9 147
s 1918
= 2983 2984
imp 13 2985
all 2986
+ 147 1
= 2988 1594
ind 13
+ 9 1
= 2991 0
subst 1885 0 2 2906 1907
add0 147
law 2994
subst 2992 147 1594 2993 2995
mp 2989 2990 2996
+ 130 9
= 2998 0
s 10
s 1934
= 3001 0
s 12
s 301
= 3004 147
refl 3003
law 3006
subst 3005 12 1918 2926 3007
= 3001 147
refl 3000
law 3010
subst 3009 10 12 234 3011
subst 3002 3003 2984 3008 3012
addS 9 0
law 3014
subst 2999 3000 2984 3013 3015
intro 3016
gen 3017
mp 2987 2997 3018
gen 3019
mp 15 2982 3020
intro 3021
+ 1 147
= 3023 147
imp 6 3024
all 3025
ind 6
mp 327 3027 581
+ 1 9
= 3029 0
s 5
s 567
= 3032 147
refl 3031
law 3034
subst 3033 5 0 234 3035
addS 1 0
law 3037
subst 3030 3031 147 3036 3038
intro 3039
gen 3040
mp 3026 3028 3041
mp 7 3022 3042
intro 3043
gen 1598
mp 4 3044 3045"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = (Nat.succ n1)))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1)))))) :=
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
