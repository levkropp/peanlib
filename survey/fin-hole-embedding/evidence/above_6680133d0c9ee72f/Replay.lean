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
= 3 1
bot
imp 4 5
all 6
imp 7 5
v n1
= 2 9
imp 8 10
= 3 0
imp 12 5
all 13
imp 14 5
s 9
= 2 16
imp 15 17
imp 18 5
imp 11 19
imp 20 5
imp 21 10
all 22
all 23"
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
s 20
+ 111 0
= 112 9
imp 113 83
all 114
imp 115 83
imp 92 116
all 117
all 118
= 10 8
imp 120 83
all 121
imp 122 83
imp 123 83
all 124
= 0 1
imp 126 83
s 0
= 8 128
imp 129 83
all 130
imp 131 83
imp 127 132
all 133
imp 92 83
= 11 20
imp 136 83
all 137
imp 138 83
imp 135 139
all 140
all 141
imp 88 83
= 112 8
imp 144 83
all 145
imp 146 83
imp 143 147
imp 92 148
all 149
all 150
= 10 20
imp 152 83
all 153
imp 154 83
imp 135 155
all 156
all 157
= 96 8
= 20 0
+ 96 20
= 161 11
imp 160 162
imp 159 163
all 164
all 165
all 166
all 167
+ 54 0
= 128 169
all 170
* 1 20
+ 172 0
= 8 173
imp 88 174
all 175
all 176
all 177
v n6
v n5
+ 179 180
= 181 20
v n4
+ 183 96
= 184 8
* 179 0
+ 186 183
* 180 0
+ 188 96
+ 187 189
+ 70 8
= 190 191
imp 185 192
imp 182 193
all 194
all 195
all 196
all 197
all 198
all 199
all 200
= 112 111
imp 202 83
all 203
imp 204 83
= 0 8
imp 205 206
= 112 20
imp 208 83
all 209
imp 210 83
= 0 9
imp 211 212
hyp
intro 214
imp 211 83
s 96
+ 217 0
= 218 8
imp 219 83
all 220
imp 221 83
imp 222 83
= 10 217
imp 224 83
all 225
imp 226 83
imp 223 227
spec 157 9 214
spec 228 8 229
spec 124 8 214
= 218 217
imp 232 83
all 233
imp 234 83
imp 222 222
imp 235 236
s 183
+ 238 0
= 239 20
imp 240 83
all 241
imp 242 83
= 239 8
imp 244 83
all 245
imp 246 83
imp 92 247
imp 243 248
all 249
spec 109 9 214
spec 250 9 251
spec 237 8 252
+ 9 1
= 254 9
spec 203 1 214
+ 111 1
= 257 0
* 54 8
+ 259 54
+ 51 260
= 0 111
= 111 0
+ 54 8
+ 54 20
= 265 0
* 1 8
+ 267 54
+ 51 268
+ 259 1
+ 51 270
+ 269 271
+ 268 270
= 273 260
+ 1 1
= 275 1
+ 172 54
* 54 20
+ 278 1
+ 277 279
+ 278 54
= 280 281
+ 51 277
+ 51 279
+ 283 284
+ 51 281
= 285 286
imp 282 287
imp 276 288
* 1 96
+ 290 54
* 54 96
+ 292 1
+ 291 293
= 294 8
+ 51 291
+ 51 293
+ 296 297
+ 51 8
= 298 299
imp 295 300
imp 276 301
all 302
= 275 20
* 1 183
+ 305 54
* 54 183
+ 307 1
+ 306 308
= 309 8
+ 51 306
+ 51 308
+ 311 312
= 313 191
imp 310 314
imp 304 315
all 316
all 317
* 1 180
+ 319 54
+ 320 96
= 321 8
+ 51 320
+ 51 96
+ 323 324
= 325 191
imp 322 326
imp 304 327
all 328
all 329
all 330
+ 51 183
+ 332 324
= 333 191
imp 185 334
imp 304 335
all 336
all 337
all 338
all 339
+ 1 180
= 341 20
+ 332 189
= 343 191
imp 185 344
imp 342 345
all 346
all 347
all 348
all 349
all 350
spec 200 1 214
spec 351 1 352
spec 340 268 353
spec 331 270 354
spec 318 1 355
spec 303 260 356
spec 289 0 357
spec 3 1 214
mp 276 358 359
+ 54 1
= 361 54
+ 1 54
= 363 54
+ 51 54
+ 55 1
+ 365 366
+ 55 54
= 367 368
imp 362 369
imp 364 370
= 361 8
+ 55 8
= 367 373
imp 372 374
imp 364 375
all 376
= 363 20
= 367 191
imp 372 379
imp 378 380
all 381
all 382
+ 54 96
= 384 8
+ 55 96
+ 365 386
= 387 191
imp 385 388
imp 378 389
all 390
all 391
all 392
+ 332 386
= 394 191
imp 185 395
imp 378 396
all 397
all 398
all 399
all 400
spec 351 54 352
spec 401 54 402
spec 393 1 403
spec 383 54 404
spec 377 54 405
spec 371 8 406
spec 6 54 214
mp 364 407 408
spec 3 54 214
mp 362 409 410
mp 274 360 411
= 8 271
= 54 269
+ 267 277
= 54 415
+ 415 0
= 265 417
imp 160 418
imp 416 419
= 54 8
= 96 0
= 384 11
imp 422 423
imp 421 424
all 425
= 265 11
imp 160 427
imp 421 428
all 429
all 430
spec 167 54 214
spec 431 8 432
spec 426 269 433
spec 420 271 434
= 54 268
= 54 0
+ 267 0
= 54 438
imp 437 439
spec 177 0 214
spec 176 54 441
spec 440 268 442
= 54 54
= 54 173
imp 437 445
+ 290 0
= 8 447
imp 88 448
all 449
spec 177 8 214
spec 450 54 451
spec 446 54 452
refl 54
law 454
mp 444 453 455
mp 436 443 456
mp 414 435 457
+ 267 279
= 0 459
= 459 0
+ 1 8
spec 6 8 214
+ 1 270
+ 1 279
= 465 5
= 279 0
+ 8 1
add0 8
law 469
= 279 2
spec 56 8 214
refl 270
law 473
subst 471 259 8 472 474
subst 467 468 8 470 475
refl 464
law 477
subst 466 270 8 476 478
+ 0 279
= 459 480
spec 52 0 214
refl 271
law 483
subst 481 51 1 482 484
subst 461 464 462 479 485
subst 461 462 8 463 486
subst 460 271 8 487 484
mp 413 458 488
subst 266 272 261 412 489
spec 170 8 214
subst 263 264 261 490 491
refl 9
law 493
subst 262 9 261 492 494
+ 267 1
+ 51 496
+ 261 497
+ 260 496
= 499 260
+ 172 1
+ 281 501
= 502 281
+ 51 501
+ 286 504
= 505 286
imp 503 506
imp 276 507
+ 292 54
+ 290 1
+ 509 510
= 511 8
+ 51 509
+ 51 510
+ 513 514
= 515 299
imp 512 516
imp 276 517
all 518
+ 307 54
+ 305 1
+ 520 521
= 522 8
+ 51 520
+ 51 521
+ 524 525
= 526 191
imp 523 527
imp 304 528
all 529
all 530
* 54 180
+ 532 54
+ 533 96
= 534 8
+ 51 533
+ 536 324
= 537 191
imp 535 538
imp 304 539
all 540
all 541
all 542
spec 340 260 353
spec 543 496 544
spec 531 1 545
spec 519 260 546
spec 508 0 547
mp 276 548 359
+ 51 1
+ 368 550
= 551 368
imp 362 552
imp 362 553
= 551 373
imp 372 555
imp 362 556
all 557
= 361 20
= 551 191
imp 372 560
imp 559 561
all 562
all 563
+ 368 324
= 565 191
imp 385 566
imp 559 567
all 568
all 569
all 570
+ 55 183
+ 572 324
= 573 191
imp 185 574
imp 559 575
all 576
all 577
all 578
all 579
+ 54 180
= 581 20
+ 572 189
= 583 191
imp 185 584
imp 582 585
all 586
all 587
all 588
all 589
all 590
spec 200 54 214
spec 591 1 592
spec 580 54 593
spec 571 1 594
spec 564 54 595
spec 558 54 596
spec 554 8 597
mp 362 598 410
mp 362 599 410
mp 500 549 600
= 1 497
= 9 261
+ 267 281
= 111 604
= 1 0
+ 604 0
= 257 607
imp 606 608
imp 605 609
= 217 8
+ 217 1
= 612 11
imp 606 613
imp 611 614
all 615
= 238 8
+ 238 20
= 618 11
imp 160 619
imp 617 620
all 621
all 622
spec 167 9 214
spec 623 1 624
spec 616 261 625
spec 610 497 626
mp 603 627 492
= 1 496
= 1 438
imp 606 630
spec 176 1 441
spec 631 496 632
= 1 1
= 1 173
imp 606 635
spec 450 1 451
spec 636 1 637
refl 1
law 639
mp 634 638 640
mp 629 633 641
mp 602 628 642
subst 258 498 261 601 643
subst 258 261 9 495 644
mp 255 256 645
intro 646
mp 205 253 647
mp 211 648 214
mp 211 231 649
intro 650
mp 216 230 651
mp 205 214 652
mp 206 215 653
intro 654
imp 213 83
imp 207 656
mp 213 214 214
intro 658
intro 659
mp 657 214 660
intro 661
dne 662
mp 213 655 663
intro 664
mp 207 214 214
intro 666
intro 667
mp 657 214 668
intro 669
dne 670
mp 207 665 671
intro 672
gen 673
gen 674
intro 675
v n7
* 677 8
+ 678 180
* 179 8
+ 680 183
+ 679 681
= 682 0
* 181 0
+ 684 184
+ 677 179
* 686 8
+ 180 183
+ 687 688
= 689 0
+ 70 184
* 96 8
+ 692 688
+ 692 0
= 693 694
refl 691
law 696
subst 695 184 8 214 697
+ 64 688
= 689 699
refl 685
law 701
subst 700 181 20 214 702
subst 690 691 191 698 703
* 0 180
* 0 179
+ 96 183
+ 706 707
+ 705 708
= 0 689
+ 705 706
+ 711 707
* 8 179
* 8 677
+ 713 714
+ 715 0
+ 714 0
+ 713 717
= 716 718
* 20 677
+ 720 8
+ 721 0
+ 720 11
= 722 723
all 724
spec 26 705 214
spec 725 706 726
spec 719 707 727
+ 711 184
+ 715 688
= 730 716
+ 180 0
+ 0 180
= 732 733
spec 18 183 214
spec 734 96 735
refl 729
law 737
subst 731 184 707 736 738
+ 0 688
= 689 740
= 687 0
+ 180 179
* 743 0
+ 179 677
* 745 8
= 746 0
+ 188 186
+ 680 678
= 749 0
+ 705 186
+ 713 678
+ 713 0
= 752 753
* 677 0
* 0 677
= 755 756
spec 66 179 214
spec 757 0 758
refl 751
law 760
subst 754 186 706 759 761
+ 0 678
= 749 763
= 186 706
spec 66 180 214
spec 765 0 766
refl 748
law 768
subst 764 188 705 767 769
subst 750 751 711 762 770
* 745 0
+ 186 755
= 772 773
+ 677 8
* 775 0
+ 755 59
= 776 777
all 778
spec 80 180 214
spec 779 179 780
spec 774 0 781
subst 747 748 711 771 782
= 687 64
+ 677 0
+ 0 677
= 785 786
spec 18 179 214
spec 787 180 788
refl 684
law 790
subst 784 181 743 789 791
subst 742 744 711 783 792
subst 741 684 711 793 702
subst 690 729 712 739 794
subst 690 712 709 728 795
subst 710 685 709 796 702
+ 706 183
+ 705 96
+ 798 799
+ 714 180
+ 713 183
+ 801 802
= 803 0
+ 705 707
+ 706 805
+ 714 753
= 807 718
v n8
* 20 809
+ 810 11
+ 810 0
+ 8 812
= 811 813
all 814
spec 37 706 214
spec 815 705 816
spec 808 707 817
+ 183 799
+ 706 819
+ 180 802
+ 714 821
= 822 717
= 821 0
+ 705 184
+ 713 688
= 826 753
refl 825
law 828
subst 827 184 707 736 829
+ 180 753
+ 713 732
= 831 832
+ 179 11
+ 179 0
+ 8 835
= 834 836
all 837
spec 37 183 214
spec 838 705 839
spec 833 96 840
subst 824 825 805 830 841
refl 820
law 843
subst 823 819 805 842 844
+ 801 0
+ 714 732
= 846 847
+ 810 8
+ 849 0
= 850 811
all 851
spec 26 706 214
spec 852 183 853
spec 848 799 854
subst 804 820 806 845 855
subst 804 806 709 818 856
+ 798 189
+ 801 681
= 859 846
+ 0 183
= 681 861
refl 189
law 863
subst 862 188 705 767 864
refl 858
law 866
subst 860 189 799 865 867
+ 0 681
= 682 869
= 679 733
refl 187
law 872
subst 871 186 706 759 873
refl 190
law 875
subst 870 187 798 874 876
subst 683 858 800 868 877
subst 683 800 709 857 878
subst 683 709 685 797 879
subst 683 685 191 704 880
intro 881
intro 882
gen 883
gen 884
gen 885
gen 886
gen 887
gen 888
gen 889
mp 201 676 890
intro 891
+ 290 8
= 0 893
= 893 0
spec 6 0 214
= 893 16
spec 52 20 214
refl 173
law 899
subst 897 172 1 898 900
subst 895 5 0 896 901
subst 894 173 0 902 900
subst 160 0 173 903 214
intro 904
gen 905
gen 906
gen 907
mp 178 892 908
intro 909
= 9 0
+ 0 54
spec 18 0 214
spec 17 54 913
+ 8 54
= 0 915
= 915 0
s 2
s 468
= 919 128
add0 0
law 921
refl 918
law 923
subst 920 2 0 922 924
addS 0 1
law 926
subst 917 918 128 925 927
refl 912
law 929
subst 916 912 128 928 930
subst 911 912 169 914 931
gen 932
mp 171 910 933
intro 934
= 184 0
+ 8 20
+ 20 96
= 938 28
refl 937
law 940
subst 939 20 0 214 941
+ 0 96
= 184 943
refl 161
law 945
subst 944 96 8 214 946
subst 936 937 11 942 947
intro 948
intro 949
gen 950
gen 951
gen 952
gen 953
mp 168 935 954
intro 955
imp 206 83
spec 150 0 214
spec 149 8 958
imp 105 83
= 11 96
imp 961 83
all 962
imp 963 83
imp 960 964
spec 141 8 214
spec 965 0 966
mp 135 967 214
mp 139 959 968
imp 160 105
spec 94 8 214
spec 970 0 971
refl 0
law 973
subst 206 0 8 214 974
mp 88 972 975
mp 92 214 976
intro 977
mp 957 969 978
intro 979
gen 980
gen 981
mp 158 956 982
intro 983
= 218 20
imp 985 83
all 986
imp 987 83
spec 133 0 214
mp 127 989 214
= 239 96
imp 991 83
all 992
imp 993 83
spec 992 0 214
+ 238 8
= 996 0
+ 96 8
= 0 96
+ 183 20
= 0 1000
refl 998
law 1002
subst 1001 998 20 214 1003
refl 20
law 1005
subst 999 20 998 1004 1006
+ 183 0
= 996 1008
= 0 20
refl 8
law 1011
subst 1010 8 128 214 1012
+ 54 943
+ 96 128
+ 183 9
= 0 1016
= 1016 0
+ 96 169
+ 183 264
= 1020 0
+ 54 97
+ 183 8
+ 54 1023
= 1024 169
= 1008 861
spec 18 96 214
spec 1026 0 1027
refl 1022
law 1029
subst 1025 97 943 1028 1030
+ 183 169
+ 54 1008
= 1032 1033
+ 180 11
+ 8 732
= 1035 1036
all 1037
spec 37 96 214
spec 1038 54 1039
spec 1034 0 1040
subst 1021 1022 1014 1031 1041
= 1016 1008
refl 1015
law 1044
subst 1043 128 169 932 1045
subst 1018 1019 1014 1042 1046
subst 1017 1015 1014 1047 1045
+ 384 0
+ 54 183
+ 1050 8
= 1051 0
+ 1050 0
= 1053 1033
+ 264 0
+ 54 11
= 1055 1056
all 1057
spec 26 54 214
spec 1058 96 1059
spec 1054 0 1060
subst 1052 1022 1014 1031 1061
= 996 16
= 238 0
+ 96 54
spec 1026 54 1027
+ 183 54
= 0 1067
= 1067 0
+ 96 1
s 1070
+ 183 1
s 1072
= 1073 128
add0 96
law 1075
refl 1071
law 1077
subst 1074 1070 96 1076 1078
addS 96 1
law 1080
subst 1069 1071 217 1079 1081
refl 1065
law 1083
subst 1068 1065 217 1082 1084
subst 1064 1065 384 1066 1085
refl 218
law 1087
subst 1063 217 384 1086 1088
subst 997 1049 1014 1062 1089
subst 997 1014 1015 1048 1090
subst 1009 128 8 1013 1091
subst 997 998 20 1007 1092
mp 985 995 1093
intro 1094
mp 994 214 1095
intro 1096
gen 1097
mp 131 990 1098
intro 1099
dne 1100
mp 988 214 1101
intro 1102
= 96 97
subst 206 0 1 214 974
= 0 1070
+ 20 1
add0 20
law 1108
refl 1107
law 1110
subst 1106 1107 20 1109 1111
subst 1104 1 0 1105 1112
subst 422 28 8 214 1113
mp 40 214 1114
intro 1115
dne 1116
mp 988 214 1117
intro 1118
mp 127 1103 1119
intro 1120
dne 1121
mp 988 214 1122
intro 1123
gen 1124
mp 91 214 1125
intro 1126
dne 1127
intro 1128
intro 1129
gen 1130
gen 1131
mp 151 984 1132
intro 1133
imp 147 83
= 11 111
imp 1136 83
all 1137
imp 1138 83
imp 1135 1139
all 1140
imp 141 1141
all 1142
imp 86 83
= 11 1
imp 1145 83
all 1146
imp 1147 83
imp 1144 1148
all 1149
ind 141
spec 86 0 214
mp 86 214 1152
intro 1153
dne 1154
intro 1155
gen 1156
mp 1150 1151 1157
= 28 217
imp 1159 83
all 1160
imp 1161 83
= 11 238
imp 1163 83
all 1164
imp 1165 83
spec 118 0 214
spec 117 20 1167
= 1008 8
imp 1169 83
all 1170
imp 1171 83
imp 1172 83
= 11 183
imp 1174 83
all 1175
imp 1176 83
imp 1173 1177
spec 1178 0 214
= 239 9
imp 1180 83
all 1181
imp 1182 83
imp 1172 1183
spec 118 20 214
spec 1184 0 1185
mp 105 1186 214
subst 247 128 8 1013 1187
mp 988 214 1188
intro 1189
mp 960 1179 1190
mp 964 1168 1191
subst 1166 128 8 1013 1192
mp 1162 214 1193
intro 1194
gen 1195
mp 131 990 1196
intro 1197
dne 1198
mp 1139 214 1199
intro 1200
= 11 217
imp 1202 83
all 1203
imp 1204 83
spec 86 9 214
subst 1205 1 0 1105 1206
mp 1139 214 1207
intro 1208
mp 127 1201 1209
intro 1210
dne 1211
intro 1212
gen 1213
intro 1214
gen 1215
mp 1143 1158 1216
mp 142 1134 1217
intro 1218
= 128 1
imp 1220 83
= 9 128
imp 1222 83
all 1223
imp 1224 83
imp 1221 1225
imp 133 1226
all 1227
imp 634 83
= 1 128
imp 1230 83
all 1231
imp 1232 83
imp 1229 1233
ind 133
mp 634 214 640
intro 1236
dne 1237
intro 1238
mp 1234 1235 1239
= 128 128
spec 1223 0 214
refl 128
law 1243
mp 1241 1242 1244
intro 1245
intro 1246
intro 1247
gen 1248
mp 1228 1240 1249
mp 134 1219 1250
intro 1251
nz 0
law 1253
+ 8 128
= 1255 468
+ 0 9
= 1257 2
= 9 1
imp 1258 1259
+ 0 111
= 1261 16
= 111 8
imp 1262 1263
all 1264
spec 49 128 214
spec 1265 1 1266
spec 1260 8 1267
+ 20 9
= 1269 0
+ 111 8
= 1271 0
= 0 1107
refl 468
law 1274
subst 1273 468 8 470 1275
subst 1272 8 468 1276 214
+ 54 16
= 0 1271
+ 265 8
= 1280 0
+ 54 21
= 1282 169
= 28 45
spec 18 8 214
spec 1284 0 1285
refl 1056
law 1287
subst 1283 11 16 1286 1288
+ 265 0
+ 54 28
= 1290 1291
spec 1058 8 1059
spec 1292 0 1293
subst 1281 1056 1278 1289 1294
= 1271 16
spec 1284 54 1285
+ 20 54
= 0 1298
= 1298 0
s 1107
= 1301 128
refl 919
law 1303
subst 1302 468 8 470 1304
addS 8 1
law 1306
subst 1300 919 9 1305 1307
refl 915
law 1309
subst 1299 915 9 1308 1310
subst 263 915 264 1297 1311
refl 10
law 1313
subst 1296 9 264 1312 1314
subst 1272 1055 1278 1295 1315
subst 1279 10 1278 1316 1314
+ 8 169
+ 20 264
= 1319 0
+ 20 169
= 1321 1291
+ 96 11
+ 8 97
= 1323 1324
all 1325
spec 37 8 214
spec 1326 54 1327
spec 1322 0 1328
subst 1320 1056 1278 1289 1329
= 1269 28
refl 1255
law 1332
subst 1331 128 169 932 1333
subst 1270 1318 1278 1330 1334
subst 1270 1278 10 1317 1335
subst 1270 10 468 1277 1336
mp 1256 1268 1337
mp 1220 1254 1338
mp 83 214 1339
intro 1340
gen 1341
mp 122 214 1342
intro 1343
dne 1344
intro 1345
gen 1346
mp 125 1252 1347
intro 1348
= 218 111
imp 1350 83
all 1351
imp 1352 83
spec 1351 0 214
+ 217 8
= 1355 128
= 0 998
refl 28
law 1358
subst 1357 28 8 214 1359
subst 1010 8 28 1360 1012
= 1355 0
+ 54 45
s 28
s 998
= 0 1365
= 1365 0
+ 45 54
+ 8 96
+ 1369 54
= 1370 0
+ 0 265
= 1318 1056
spec 37 0 214
spec 36 54 1374
spec 1373 20 1375
+ 0 1298
+ 8 1065
= 1378 11
= 97 943
spec 18 20 214
spec 1380 54 1381
refl 1377
law 1383
subst 1379 1298 265 1382 1384
+ 1369 0
= 1386 1324
spec 26 0 214
spec 25 20 1388
spec 1387 54 1389
subst 1371 1377 1372 1385 1390
subst 1371 1372 1363 1376 1391
s 45
= 0 1370
+ 45 1
s 1395
+ 1369 1
s 1397
= 1398 128
add0 45
law 1400
refl 1396
law 1402
subst 1399 1395 45 1401 1403
addS 45 1
law 1405
subst 1371 1396 1393 1404 1406
refl 1368
law 1408
subst 1394 1368 1393 1407 1409
= 1365 128
spec 1380 0 1381
refl 1364
law 1413
subst 1411 28 45 1412 1414
subst 1367 1393 1368 1410 1415
subst 1367 1368 1363 1392 1416
subst 1366 1364 1363 1417 1414
+ 384 8
= 1419 0
+ 54 998
= 1421 169
refl 1291
law 1423
subst 1422 28 45 1412 1424
= 1049 1022
spec 1058 20 1059
spec 1426 0 1427
subst 1420 1291 1363 1425 1428
= 1355 16
= 217 0
= 0 1065
= 1065 0
= 1071 128
refl 1301
law 1435
subst 1434 1107 20 1109 1436
addS 20 1
law 1438
subst 1433 1301 111 1437 1439
refl 1298
law 1441
subst 1432 1298 111 1440 1442
subst 1431 1298 265 1382 1443
refl 112
law 1445
subst 1430 111 265 1444 1446
subst 1362 1290 1363 1429 1447
subst 1362 1363 1364 1418 1448
subst 1356 28 8 1361 1449
mp 113 1354 1450
intro 1451
mp 1353 214 1452
intro 1453
gen 1454
mp 91 214 1455
intro 1456
dne 1457
intro 1458
gen 1459
gen 1460
mp 119 1349 1461
intro 1462
= 1008 20
imp 1464 83
all 1465
imp 1466 83
= 732 96
imp 1468 83
all 1469
imp 1470 83
+ 183 11
= 1472 20
spec 1469 11 214
+ 180 21
= 1475 0
= 0 1023
refl 97
law 1478
subst 1477 97 20 214 1479
subst 999 20 97 1480 1006
= 1475 16
= 0 183
+ 180 20
= 0 1484
refl 1023
law 1486
subst 1485 1023 96 214 1487
refl 96
law 1489
subst 1483 96 1023 1488 1490
+ 8 183
+ 0 1492
+ 1023 0
+ 1484 8
= 0 1495
= 1495 0
+ 1492 0
+ 20 180
+ 1499 8
= 1500 0
+ 8 861
spec 1326 0 1327
spec 35 183 1503
+ 8 1008
+ 180 8
+ 20 1506
= 1507 28
spec 734 0 735
refl 1505
law 1510
subst 1508 1008 861 1509 1511
+ 1499 0
+ 20 732
= 1513 1514
+ 998 0
= 1516 1323
all 1517
spec 26 8 214
spec 1518 183 1519
spec 1515 0 1520
subst 1501 1505 1502 1512 1521
subst 1501 1502 1493 1504 1522
= 1495 16
spec 734 8 735
refl 1494
law 1526
subst 1524 1023 1492 1525 1527
subst 1497 1498 1493 1523 1528
subst 1496 1494 1493 1529 1527
+ 183 16
+ 180 937
= 1532 0
+ 0 1023
+ 8 1484
= 1535 11
refl 1534
law 1537
subst 1536 1023 1492 1525 1538
spec 838 0 839
spec 1037 8 1540
subst 1533 1534 1493 1539 1541
= 1475 732
refl 1472
law 1544
subst 1543 11 16 1286 1545
subst 1476 1531 1493 1542 1546
subst 1476 1493 1494 1530 1547
subst 1482 1023 96 1491 1548
subst 1476 97 20 1481 1549
mp 1473 1474 1550
intro 1551
mp 1471 214 1552
intro 1553
gen 1554
mp 100 214 1555
intro 1556
dne 1557
mp 1467 214 1558
intro 1559
gen 1560
mp 100 214 1561
intro 1562
dne 1563
intro 1564
intro 1565
gen 1566
gen 1567
gen 1568
mp 110 1463 1569
intro 1570
= 468 0
spec 90 1 214
= 1107 0
subst 1574 8 0 214 470
mp 1572 1573 1575
intro 1576
intro 1577
gen 1578
gen 1579
mp 95 1571 1580
intro 1581
spec 84 0 214
mp 6 1583 896
intro 1584
gen 1585
mp 87 1582 1586
intro 1587
* 161 8
= 1589 0
* 0 21
* 8 161
= 1592 0
* 0 20
+ 1594 64
* 8 96
* 8 20
+ 1596 1597
= 1598 0
+ 70 64
+ 692 1597
= 1601 694
spec 66 0 214
spec 65 8 1603
refl 1600
law 1605
subst 1602 64 59 1604 1606
+ 0 1597
= 1598 1608
spec 65 20 1603
refl 1595
law 1611
subst 1609 1594 70 1610 1612
subst 1599 1600 77 1607 1613
* 8 97
+ 1596 59
= 1615 1616
spec 74 0 214
spec 73 20 1618
spec 1617 8 1619
subst 1593 1595 77 1614 1620
* 161 0
* 0 161
= 1622 1623
spec 66 21 214
spec 1624 0 1625
subst 1590 1591 77 1621 1626
gen 1627
gen 1628
gen 1629
mp 81 1588 1630
intro 1631
* 20 1255
* 20 128
+ 69 1634
= 1633 1635
imp 72 1636
all 1637
* 8 2
* 8 1
+ 59 1640
= 1639 1641
ind 72
* 20 468
= 1644 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1648 1649
* 20 1
= 0 1651
mul0 8
law 1653
refl 1640
law 1655
subst 1652 1640 1 1654 1656
refl 1647
law 1658
subst 1650 1 1640 1657 1659
= 0 1648
add0 59
law 1662
subst 1661 1647 59 1663 1659
subst 1646 1647 1641 1660 1664
= 1644 70
refl 1639
law 1667
subst 1666 2 0 922 1668
subst 1645 59 1641 1665 1669
mp 1642 1643 1670
* 96 1269
= 1672 0
* 20 12
s 21
* 96 1675
= 1676 0
+ 68 20
* 96 21
+ 1679 96
= 1680 0
+ 71 20
* 96 20
+ 1683 692
+ 1684 96
= 1685 0
+ 70 20
+ 69 1687
+ 692 96
+ 1683 1689
+ 1683 0
= 1690 1691
* 96 9
= 0 1693
mulS 20 0
law 1695
refl 1634
law 1697
subst 1694 1634 1687 1696 1698
refl 1688
law 1700
subst 1692 1687 1634 1699 1701
+ 1684 0
+ 1683 694
= 1703 1704
* 183 96
+ 1706 8
+ 1707 0
+ 1706 11
= 1708 1709
all 1710
spec 26 69 214
spec 1711 70 1712
spec 1705 20 1713
subst 1686 1688 1635 1702 1714
= 1680 943
refl 1678
law 1717
subst 1716 68 71 214 1718
subst 1681 1682 1635 1715 1719
mulS 20 11
law 1721
subst 1677 1678 1635 1720 1722
* 96 0
= 1672 1724
addS 8 0
law 1726
refl 1633
law 1728
subst 1725 1255 12 1727 1729
subst 1673 1674 1635 1723 1730
intro 1731
gen 1732
mp 1638 1671 1733
gen 1734
gen 1735
mp 75 1632 1736
intro 1737
* 8 128
* 128 8
= 1739 1740
imp 65 1741
all 1742
* 0 1
= 1744 51
ind 65
= 1640 0
= 0 267
refl 51
law 1749
subst 1748 51 1 482 1750
mul0 0
law 1752
subst 1747 1 51 1751 1753
mp 1745 1746 1754
* 20 9
= 1756 0
+ 59 8
+ 69 20
= 1759 0
+ 64 8
* 9 20
= 0 1762
spec 62 0 214
spec 61 8 1764
refl 1740
law 1766
subst 1763 1740 1761 1765 1767
= 1759 45
refl 1758
law 1770
subst 1769 59 64 214 1771
subst 1760 1761 1740 1768 1772
mulS 8 0
law 1774
subst 1757 1758 1740 1773 1775
intro 1776
gen 1777
mp 1743 1755 1778
gen 1779
mp 67 1738 1780
intro 1781
* 9 128
+ 1739 128
= 1783 1784
imp 61 1785
all 1786
* 128 1
+ 1744 1
= 1788 1789
ind 61
* 9 1
= 1792 0
+ 1640 1
= 0 1794
add0 1744
law 1796
refl 1789
law 1798
subst 1795 1789 1744 1797 1799
= 0 1640
refl 1744
law 1802
subst 1801 1744 1 1753 1803
subst 606 1744 1789 1800 1804
mul0 128
law 1806
subst 1793 1 1789 1805 1807
mp 1790 1791 1808
* 111 9
= 1810 0
+ 58 9
* 111 8
+ 1813 111
= 1814 0
+ 60 9
+ 69 8
+ 1817 111
= 1818 0
+ 60 8
s 1820
+ 1817 20
s 1822
= 1823 0
+ 1758 0
s 1825
+ 1759 8
s 1827
= 1828 0
+ 1758 128
+ 1759 9
= 1831 1257
= 0 1756
refl 1739
law 1834
subst 1833 1739 1758 1775 1835
refl 1830
law 1837
subst 1832 1758 1739 1836 1838
= 0 1831
addS 1758 0
law 1841
subst 1840 1830 1826 1842 1838
subst 1829 1830 1784 1839 1843
= 1823 128
+ 1817 0
+ 1649 8
= 1846 1847
+ 1683 8
+ 1849 0
+ 1691 8
= 1850 1851
all 1852
spec 32 59 214
spec 1853 0 1854
spec 1848 8 1855
refl 1821
law 1857
subst 1845 1820 1825 1856 1858
subst 1824 1826 1784 1844 1859
addS 60 8
law 1861
subst 1819 1821 1784 1860 1862
= 1814 1261
refl 1812
law 1865
subst 1864 58 60 214 1866
subst 1815 1816 1784 1863 1867
mulS 9 0
law 1869
subst 1811 1812 1784 1868 1870
intro 1871
gen 1872
mp 1787 1809 1873
gen 1874
mp 63 1782 1875
intro 1876
* 54 128
= 1878 128
imp 56 1879
all 1880
* 54 1
= 1882 1
ind 56
mul0 54
law 1885
mp 1883 1884 1886
* 54 9
= 1888 0
= 260 0
s 366
s 270
= 1892 0
s 55
s 259
= 1895 128
refl 1894
law 1897
subst 1896 55 0 214 1898
= 1892 128
add0 55
law 1901
refl 1891
law 1903
subst 1900 366 55 1902 1904
subst 1893 1894 128 1899 1905
addS 55 1
law 1907
subst 1890 1891 128 1906 1908
mulS 54 0
law 1910
subst 1889 368 128 1909 1911
intro 1912
gen 1913
mp 1881 1887 1914
mp 57 1877 1915
intro 1916
* 1 128
= 1918 1
imp 52 1919
all 1920
* 1 1
= 1922 1
ind 52
mul0 1
law 1925
mp 1923 1924 1926
* 1 9
= 1928 0
= 496 0
add0 51
law 1931
subst 1930 51 1 214 1932
mulS 1 0
law 1934
subst 1929 550 1 1933 1935
intro 1936
gen 1937
mp 1921 1927 1938
mp 53 1917 1939
intro 1940
= 97 28
= 96 20
imp 1942 1943
= 1008 11
= 183 8
imp 1945 1946
all 1947
spec 43 20 214
spec 1948 8 1949
spec 1944 0 1950
= 998 0
= 1369 0
spec 17 8 913
subst 1953 16 11 1954 214
subst 1952 45 11 1955 1412
mp 39 1951 1956
intro 1957
gen 1958
gen 1959
gen 1960
mp 50 1941 1961
intro 1962
+ 20 128
= 1964 1255
imp 1965 40
imp 41 1966
all 1967
= 468 2
imp 1969 88
ind 41
subst 1574 2 0 922 214
subst 160 468 0 1972 1276
intro 1973
mp 1970 1971 1974
= 1364 12
inj 28 11
law 1977
+ 96 9
= 1979 0
subst 1980 1255 12 1727 214
= 0 1979
addS 20 0
law 1983
refl 1964
law 1985
subst 1982 1964 1364 1984 1986
subst 1367 1964 12 1981 1987
mp 1976 1978 1988
mp 39 214 1989
intro 1990
intro 1991
gen 1992
mp 1968 1975 1993
gen 1994
gen 1995
mp 44 1963 1996
intro 1997
+ 96 21
= 1999 0
+ 161 8
= 2001 0
+ 937 0
+ 938 0
+ 20 97
= 2004 2005
spec 1518 20 1519
spec 2006 0 2007
= 2001 16
spec 1380 8 1381
refl 22
law 2011
subst 2009 21 937 2010 2012
subst 2002 2003 34 2008 2013
= 0 2001
+ 161 0
+ 96 28
= 2016 2017
= 1494 1472
all 2019
spec 26 20 214
spec 2020 8 2021
spec 2018 0 2022
subst 2015 22 23 2023 2012
subst 2000 22 34 2014 2024
gen 2025
gen 2026
gen 2027
mp 38 1998 2028
intro 2029
+ 20 16
+ 998 20
= 0 2032
spec 2020 0 2021
spec 1517 8 2034
refl 29
law 2036
subst 2033 29 2031 2035 2037
= 1999 97
refl 23
law 2040
subst 2039 11 16 1286 2041
subst 2000 2031 29 2038 2042
subst 2002 23 29 2043 2023
gen 2044
gen 2045
gen 2046
mp 33 2030 2047
intro 2048
+ 21 128
+ 20 1255
= 2050 2051
imp 24 2052
all 2053
+ 11 1
+ 8 2
= 2055 2056
ind 24
+ 21 1
= 2059 0
= 21 28
= 0 468
refl 2
law 2063
subst 2062 2 0 922 2064
refl 11
law 2066
subst 2061 0 2 2065 2067
add0 11
law 2069
subst 2060 11 2056 2068 2070
mp 2057 2058 2071
+ 161 9
= 2073 0
s 22
s 2001
= 2076 0
s 23
s 1999
= 2079 0
+ 20 12
+ 96 1675
= 2082 97
= 0 1269
subst 2084 1255 12 1727 1333
refl 2081
law 2086
subst 2083 12 1255 2085 2087
= 0 2082
addS 20 11
law 2090
subst 2089 2081 2078 2091 2087
subst 2080 2081 2051 2088 2092
= 2076 128
refl 2075
law 2095
subst 2094 22 23 214 2096
subst 2077 2078 2051 2093 2097
addS 21 0
law 2099
subst 2074 2075 2051 2098 2100
intro 2101
gen 2102
mp 2054 2072 2103
gen 2104
gen 2105
mp 27 2049 2106
intro 2107
+ 128 8
= 1255 2109
imp 17 2110
all 2111
= 2 5
ind 17
= 0 462
refl 5
law 2116
subst 2115 5 0 896 2117
subst 1572 0 5 2118 922
mp 2113 2114 2119
= 1675 0
s 16
+ 9 20
= 0 2123
spec 14 0 214
spec 13 8 2125
refl 2109
law 2127
subst 2124 2109 2122 2126 2128
= 1675 128
refl 12
law 2131
subst 2130 11 16 214 2132
subst 2121 2122 2109 2129 2133
subst 1270 12 2109 2134 1727
intro 2135
gen 2136
mp 2112 2120 2137
gen 2138
mp 19 2108 2139
intro 2140
+ 9 128
s 1255
= 2142 2143
imp 13 2144
all 2145
+ 128 1
= 2147 918
ind 13
= 254 0
subst 1222 0 2 2065 1244
add0 128
law 2152
subst 2150 128 918 2151 2153
mp 2148 2149 2154
+ 111 9
= 2156 0
s 10
s 1271
= 2159 0
s 12
s 1675
= 2162 128
refl 2161
law 2164
subst 2163 12 1255 2085 2165
= 2159 128
refl 2158
law 2168
subst 2167 10 12 214 2169
subst 2160 2161 2143 2166 2170
addS 9 0
law 2172
subst 2157 2158 2143 2171 2173
intro 2174
gen 2175
mp 2146 2155 2176
gen 2177
mp 15 2141 2178
intro 2179
+ 1 128
= 2181 128
imp 6 2182
all 2183
ind 6
add0 1
law 2186
mp 276 2185 2187
+ 1 9
= 2189 0
s 5
s 462
= 2192 128
refl 2191
law 2194
subst 2193 5 0 214 2195
addS 1 0
law 2197
subst 2190 2191 128 2196 2198
intro 2199
gen 2200
mp 2184 2188 2201
mp 7 2180 2202
intro 2203
gen 922
mp 4 2204 2205"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n0)) → False)) → False) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = (Nat.succ n0))) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n0))) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = (Nat.succ n0)))) → (n1 = n0)))) :=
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
