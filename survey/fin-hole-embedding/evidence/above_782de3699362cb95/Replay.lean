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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n3
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
s 11
= 10 19
imp 18 20
imp 21 6
imp 13 22
imp 23 6
+ 19 2
= 25 4
imp 26 6
all 27
imp 28 6
v n2
= 2 30
imp 29 31
= 14 11
imp 33 6
all 34
imp 35 6
s 30
= 2 37
imp 36 38
imp 39 6
imp 32 40
imp 41 6
= 3 11
imp 43 6
all 44
imp 45 6
+ 37 2
= 47 10
imp 48 6
all 49
imp 50 6
imp 46 51
imp 42 52
imp 24 53
all 54
all 55
all 56
all 57
all 58"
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
s 111
+ 224 0
= 225 203
imp 226 83
all 227
imp 228 83
= 8 96
imp 229 230
+ 203 0
= 232 111
imp 233 83
all 234
imp 235 83
s 96
= 8 237
imp 236 238
+ 237 0
= 240 203
imp 241 83
all 242
imp 243 83
= 0 20
imp 244 245
= 232 96
imp 247 83
all 248
imp 249 83
= 0 130
imp 250 251
imp 229 83
hyp
imp 158 83
spec 176 0 254
spec 175 8 256
+ 96 224
+ 258 8
+ 259 20
s 260
+ 261 0
= 262 260
imp 263 83
all 264
imp 265 83
+ 20 237
+ 267 0
+ 268 8
spec 143 269 254
+ 224 20
+ 271 237
+ 272 8
+ 273 0
= 274 260
imp 275 83
all 276
imp 277 83
= 262 273
imp 279 83
all 280
imp 281 83
s 203
+ 111 283
+ 284 20
+ 285 96
s 286
+ 287 0
+ 283 96
+ 289 224
+ 290 20
= 288 291
imp 292 83
all 293
imp 294 83
+ 291 0
= 296 8
imp 297 83
all 298
imp 299 83
= 288 8
imp 301 83
all 302
imp 303 83
imp 300 304
imp 295 305
s 202
+ 203 307
+ 308 96
+ 309 111
s 310
+ 311 0
= 312 20
imp 313 83
all 314
imp 315 83
= 312 8
imp 317 83
all 318
imp 319 83
imp 92 320
imp 316 321
all 322
+ 237 8
+ 324 130
+ 325 0
s 269
spec 109 327 254
spec 323 326 328
spec 306 269 329
+ 327 1
= 331 326
spec 280 1 254
+ 261 1
= 334 0
* 54 8
* 54 20
* 54 96
* 1 111
s 54
+ 339 340
+ 338 341
+ 337 342
+ 336 343
+ 55 344
= 0 273
= 273 0
+ 51 344
* 1 8
* 1 96
+ 339 1
+ 350 351
+ 195 352
+ 349 353
+ 55 354
+ 348 355
+ 344 354
= 357 344
+ 1 54
= 359 54
* 54 111
* 1 203
+ 362 340
+ 361 363
+ 338 364
+ 337 365
+ 362 1
+ 339 367
+ 350 368
+ 195 369
+ 366 370
= 371 366
+ 51 366
+ 55 370
+ 373 374
+ 55 366
= 375 376
imp 372 377
imp 360 378
* 54 203
* 1 202
+ 381 340
+ 380 382
+ 361 383
+ 338 384
+ 381 1
+ 362 386
+ 339 387
+ 350 388
+ 385 389
= 390 8
+ 51 385
+ 55 389
+ 392 393
+ 55 8
= 394 395
imp 391 396
imp 360 397
all 398
= 359 20
* 54 202
v n7
* 1 402
+ 403 340
+ 401 404
+ 380 405
+ 361 406
+ 403 1
+ 381 408
+ 362 409
+ 339 410
+ 407 411
= 412 8
+ 51 407
+ 55 411
+ 414 415
= 416 213
imp 413 417
imp 400 418
all 419
all 420
* 54 402
v n8
* 1 423
+ 424 340
+ 422 425
+ 401 426
+ 380 427
+ 428 96
= 429 8
+ 51 428
+ 55 96
+ 431 432
= 433 213
imp 430 434
imp 400 435
all 436
all 437
all 438
+ 51 111
+ 440 432
= 441 213
imp 207 442
imp 400 443
all 444
all 445
all 446
all 447
+ 1 203
= 449 20
+ 440 211
= 451 213
imp 207 452
imp 450 453
all 454
all 455
all 456
all 457
all 458
spec 222 1 254
spec 459 54 460
spec 448 344 461
spec 439 354 462
spec 421 54 463
spec 399 344 464
spec 379 0 465
spec 6 54 254
mp 360 466 467
+ 343 353
= 469 343
+ 54 1
= 471 54
+ 365 369
= 473 365
+ 55 365
+ 51 369
+ 475 476
= 477 475
imp 474 478
imp 472 479
+ 384 388
= 481 8
+ 55 384
+ 51 388
+ 483 484
= 485 395
imp 482 486
imp 472 487
all 488
= 471 20
+ 406 410
= 491 8
+ 55 406
+ 51 410
+ 493 494
= 495 213
imp 492 496
imp 490 497
all 498
all 499
+ 427 96
= 501 8
+ 55 427
+ 51 96
+ 503 504
= 505 213
imp 502 506
imp 490 507
all 508
all 509
all 510
+ 55 111
+ 512 504
= 513 213
imp 207 514
imp 490 515
all 516
all 517
all 518
all 519
+ 54 203
= 521 20
+ 512 211
= 523 213
imp 207 524
imp 522 525
all 526
all 527
all 528
all 529
all 530
spec 222 54 254
spec 531 1 532
spec 520 343 533
spec 511 353 534
spec 500 54 535
spec 489 343 536
spec 480 8 537
spec 3 54 254
mp 472 538 539
+ 342 352
= 541 342
+ 364 368
= 543 364
+ 55 364
+ 51 368
+ 545 546
= 547 545
imp 544 548
imp 472 549
+ 383 387
= 551 8
+ 55 383
+ 51 387
+ 553 554
= 555 395
imp 552 556
imp 472 557
all 558
+ 405 409
= 560 8
+ 55 405
+ 51 409
+ 562 563
= 564 213
imp 561 565
imp 490 566
all 567
all 568
+ 426 96
= 570 8
+ 55 426
+ 572 504
= 573 213
imp 571 574
imp 490 575
all 576
all 577
all 578
spec 520 342 533
spec 579 352 580
spec 569 54 581
spec 559 342 582
spec 550 20 583
mp 472 584 539
+ 341 351
= 586 341
+ 363 367
= 588 363
+ 55 363
+ 51 367
+ 590 591
= 592 590
imp 589 593
imp 472 594
+ 382 386
= 596 8
+ 55 382
+ 51 386
+ 598 599
= 600 395
imp 597 601
imp 472 602
all 603
+ 404 408
= 605 8
+ 55 404
+ 51 408
+ 607 608
= 609 213
imp 606 610
imp 490 611
all 612
all 613
+ 425 96
= 615 8
+ 55 425
+ 617 504
= 618 213
imp 616 619
imp 490 620
all 621
all 622
all 623
spec 520 341 533
spec 624 351 625
spec 614 54 626
spec 604 341 627
spec 595 96 628
mp 472 629 539
+ 340 1
= 631 340
+ 1 1
= 633 1
+ 51 340
+ 51 1
+ 635 636
= 637 635
imp 632 638
imp 634 639
= 631 8
+ 51 8
= 637 642
imp 641 643
imp 634 644
all 645
= 633 20
= 637 213
imp 641 648
imp 647 649
all 650
all 651
+ 340 96
= 653 8
+ 635 504
= 655 213
imp 654 656
imp 647 657
all 658
all 659
all 660
+ 440 504
= 662 213
imp 207 663
imp 647 664
all 665
all 666
all 667
all 668
spec 459 1 460
spec 669 340 670
spec 661 1 671
spec 652 1 672
spec 646 340 673
spec 640 111 674
spec 3 1 254
mp 634 675 676
spec 3 340 254
mp 632 677 678
mp 587 630 679
mp 542 585 680
mp 470 540 681
mp 358 468 682
= 0 355
= 325 348
+ 349 366
= 272 686
+ 686 0
= 273 688
imp 88 689
imp 687 690
= 290 8
= 291 11
imp 183 693
imp 692 694
all 695
+ 307 111
+ 697 283
= 698 8
+ 698 20
= 700 11
imp 183 701
imp 699 702
all 703
all 704
spec 190 325 254
spec 705 0 706
spec 696 348 707
spec 691 355 708
= 272 0
+ 339 54
+ 338 711
+ 195 712
+ 336 713
+ 51 714
+ 350 711
+ 337 716
+ 349 717
+ 51 718
+ 715 719
+ 714 718
= 721 344
+ 362 54
+ 361 723
+ 350 724
+ 337 725
+ 339 723
+ 338 727
+ 195 728
+ 726 729
= 730 366
+ 51 726
+ 51 729
+ 732 733
= 734 373
imp 731 735
imp 634 736
+ 381 54
+ 380 738
+ 339 739
+ 338 740
+ 362 738
+ 361 742
+ 350 743
+ 741 744
= 745 8
+ 51 741
+ 51 744
+ 747 748
= 749 642
imp 746 750
imp 634 751
all 752
+ 403 54
+ 401 754
+ 362 755
+ 361 756
+ 381 754
+ 380 758
+ 339 759
+ 757 760
= 761 8
+ 51 757
+ 51 760
+ 763 764
= 765 213
imp 762 766
imp 647 767
all 768
all 769
+ 424 54
+ 422 771
+ 381 772
+ 380 773
+ 774 96
= 775 8
+ 51 774
+ 777 504
= 778 213
imp 776 779
imp 647 780
all 781
all 782
all 783
spec 669 714 670
spec 784 718 785
spec 770 1 786
spec 753 344 787
spec 737 0 788
mp 634 789 676
+ 713 717
= 791 343
+ 725 728
= 793 365
+ 55 725
+ 51 728
+ 795 796
= 797 475
imp 794 798
imp 472 799
+ 740 743
= 801 8
+ 55 740
+ 51 743
+ 803 804
= 805 395
imp 802 806
imp 472 807
all 808
+ 756 759
= 810 8
+ 55 756
+ 51 759
+ 812 813
= 814 213
imp 811 815
imp 490 816
all 817
all 818
+ 773 96
= 820 8
+ 55 773
+ 822 504
= 823 213
imp 821 824
imp 490 825
all 826
all 827
all 828
spec 520 713 533
spec 829 717 830
spec 819 54 831
spec 809 343 832
spec 800 8 833
mp 472 834 539
+ 712 716
= 836 342
+ 724 727
= 838 364
+ 51 724
+ 55 727
+ 840 841
= 842 545
imp 839 843
imp 360 844
+ 739 742
= 846 8
+ 51 739
+ 55 742
+ 848 849
= 850 395
imp 847 851
imp 360 852
all 853
+ 755 758
= 855 8
+ 51 755
+ 55 758
+ 857 858
= 859 213
imp 856 860
imp 400 861
all 862
all 863
+ 772 96
= 865 8
+ 51 772
+ 867 432
= 868 213
imp 866 869
imp 400 870
all 871
all 872
all 873
spec 448 712 461
spec 874 716 875
spec 864 54 876
spec 854 342 877
spec 845 20 878
mp 360 879 467
+ 711 711
= 881 341
+ 723 723
= 883 363
+ 55 723
+ 51 723
+ 885 886
= 887 590
imp 884 888
imp 472 889
+ 738 738
= 891 8
+ 55 738
+ 51 738
+ 893 894
= 895 395
imp 892 896
imp 472 897
all 898
+ 754 754
= 900 8
+ 55 754
+ 51 754
+ 902 903
= 904 213
imp 901 905
imp 490 906
all 907
all 908
+ 771 96
= 910 8
+ 55 771
+ 912 504
= 913 213
imp 911 914
imp 490 915
all 916
all 917
all 918
spec 520 711 533
spec 919 711 920
spec 909 54 921
spec 899 341 922
spec 890 96 923
mp 472 924 539
+ 54 54
= 926 340
+ 51 54
+ 928 928
= 929 635
imp 927 930
imp 634 931
= 926 8
= 929 642
imp 933 934
imp 634 935
all 936
= 929 213
imp 933 938
imp 647 939
all 940
all 941
+ 54 96
= 943 8
+ 928 504
= 945 213
imp 944 946
imp 647 947
all 948
all 949
all 950
spec 669 54 670
spec 951 54 952
spec 942 1 953
spec 937 340 954
spec 932 111 955
mp 634 956 676
= 926 0
s 471
= 959 147
refl 959
law 961
subst 960 471 54 539 962
addS 54 1
law 964
subst 958 959 340 963 965
mp 927 957 966
mp 882 925 967
mp 837 880 968
mp 792 835 969
mp 722 790 970
= 130 719
= 324 715
+ 349 726
= 271 974
= 237 0
+ 974 0
= 272 977
imp 976 978
imp 975 979
= 289 8
= 224 0
= 290 11
imp 982 983
imp 981 984
all 985
= 697 8
+ 697 20
= 988 11
imp 183 989
imp 987 990
all 991
all 992
spec 190 324 254
spec 993 130 994
spec 986 715 995
spec 980 719 996
= 271 0
+ 349 713
+ 51 999
+ 336 353
+ 51 1001
+ 1000 1002
+ 999 1001
= 1004 714
+ 195 725
+ 337 369
+ 1006 1007
= 1008 726
+ 51 1006
+ 51 1007
+ 1010 1011
= 1012 732
imp 1009 1013
imp 634 1014
+ 350 740
+ 338 388
+ 1016 1017
= 1018 8
+ 51 1016
+ 51 1017
+ 1020 1021
= 1022 642
imp 1019 1023
imp 634 1024
all 1025
+ 339 756
+ 361 410
+ 1027 1028
= 1029 8
+ 51 1027
+ 51 1028
+ 1031 1032
= 1033 213
imp 1030 1034
imp 647 1035
all 1036
all 1037
+ 362 773
+ 1039 96
= 1040 8
+ 51 1039
+ 1042 504
= 1043 213
imp 1041 1044
imp 647 1045
all 1046
all 1047
all 1048
spec 669 999 670
spec 1049 1001 1050
spec 1038 1 1051
spec 1026 714 1052
spec 1015 0 1053
mp 634 1054 676
+ 713 353
= 1056 713
+ 725 369
= 1058 725
+ 51 725
+ 55 369
+ 1060 1061
= 1062 795
imp 1059 1063
imp 360 1064
+ 740 388
= 1066 8
+ 51 740
+ 55 388
+ 1068 1069
= 1070 395
imp 1067 1071
imp 360 1072
all 1073
+ 756 410
= 1075 8
+ 51 756
+ 55 410
+ 1077 1078
= 1079 213
imp 1076 1080
imp 400 1081
all 1082
all 1083
+ 51 773
+ 1085 432
= 1086 213
imp 821 1087
imp 400 1088
all 1089
all 1090
all 1091
spec 448 713 461
spec 1092 353 1093
spec 1084 54 1094
spec 1074 713 1095
spec 1065 8 1096
mp 360 1097 467
+ 712 352
= 1099 712
+ 724 368
= 1101 724
+ 840 546
= 1103 840
imp 1102 1104
imp 634 1105
+ 739 387
= 1107 8
+ 848 554
= 1109 642
imp 1108 1110
imp 634 1111
all 1112
+ 755 409
= 1114 8
+ 857 563
= 1116 213
imp 1115 1117
imp 647 1118
all 1119
all 1120
+ 867 504
= 1122 213
imp 866 1123
imp 647 1124
all 1125
all 1126
all 1127
spec 669 712 670
spec 1128 352 1129
spec 1121 1 1130
spec 1113 712 1131
spec 1106 20 1132
mp 634 1133 676
+ 711 351
= 1135 711
+ 723 367
= 1137 723
+ 885 591
= 1139 885
imp 1138 1140
imp 472 1141
+ 738 386
= 1143 8
+ 893 599
= 1145 395
imp 1144 1146
imp 472 1147
all 1148
+ 754 408
= 1150 8
+ 902 608
= 1152 213
imp 1151 1153
imp 490 1154
all 1155
all 1156
spec 919 351 920
spec 1157 54 1158
spec 1149 711 1159
spec 1142 96 1160
mp 472 1161 539
+ 928 636
= 1163 928
imp 472 1164
imp 634 1165
= 471 8
= 1163 642
imp 1167 1168
imp 634 1169
all 1170
= 1163 213
imp 1167 1172
imp 647 1173
all 1174
all 1175
spec 951 1 952
spec 1176 1 1177
spec 1171 54 1178
spec 1166 111 1179
mp 634 1180 676
mp 472 1181 539
mp 1136 1162 1182
mp 1100 1134 1183
mp 1057 1098 1184
mp 1005 1055 1185
= 8 1002
= 237 1000
+ 349 1006
= 224 1189
+ 1189 0
= 271 1191
imp 183 1192
imp 1190 1193
= 283 8
= 96 0
= 289 11
imp 1196 1197
imp 1195 1198
all 1199
= 307 8
+ 307 20
= 1202 11
imp 183 1203
imp 1201 1204
all 1205
all 1206
spec 190 237 254
spec 1207 8 1208
spec 1200 1000 1209
spec 1194 1002 1210
+ 54 111
= 1212 0
+ 195 716
+ 349 1214
+ 51 1215
+ 338 351
+ 195 1217
+ 349 1218
+ 51 1219
+ 1216 1220
+ 1215 1219
= 1222 999
+ 350 727
+ 195 1224
+ 361 367
+ 350 1226
+ 195 1227
+ 1225 1228
= 1229 1006
+ 51 1225
+ 51 1228
+ 1231 1232
= 1233 1010
imp 1230 1234
imp 634 1235
+ 339 742
+ 350 1237
+ 380 386
+ 339 1239
+ 350 1240
+ 1238 1241
= 1242 8
+ 51 1238
+ 51 1241
+ 1244 1245
= 1246 642
imp 1243 1247
imp 634 1248
all 1249
+ 362 758
+ 339 1251
+ 401 408
+ 362 1253
+ 339 1254
+ 1252 1255
= 1256 8
+ 51 1252
+ 51 1255
+ 1258 1259
= 1260 213
imp 1257 1261
imp 647 1262
all 1263
all 1264
+ 403 771
+ 381 1266
+ 362 1267
+ 1268 96
= 1269 8
+ 51 1268
+ 1271 504
= 1272 213
imp 1270 1273
imp 647 1274
all 1275
all 1276
all 1277
spec 669 1215 670
spec 1278 1219 1279
spec 1265 1 1280
spec 1250 999 1281
spec 1236 0 1282
mp 634 1283 676
+ 1214 1218
= 1285 713
+ 1224 1227
= 1287 725
+ 51 1224
+ 51 1227
+ 1289 1290
= 1291 1060
imp 1288 1292
imp 634 1293
+ 1237 1240
= 1295 8
+ 51 1237
+ 51 1240
+ 1297 1298
= 1299 642
imp 1296 1300
imp 634 1301
all 1302
+ 1251 1254
= 1304 8
+ 51 1251
+ 51 1254
+ 1306 1307
= 1308 213
imp 1305 1309
imp 647 1310
all 1311
all 1312
+ 1267 96
= 1314 8
+ 51 1267
+ 1316 504
= 1317 213
imp 1315 1318
imp 647 1319
all 1320
all 1321
all 1322
spec 669 1214 670
spec 1323 1218 1324
spec 1313 1 1325
spec 1303 713 1326
spec 1294 8 1327
mp 634 1328 676
+ 716 1217
= 1330 712
+ 727 1226
= 1332 724
+ 51 727
+ 51 1226
+ 1334 1335
= 1336 840
imp 1333 1337
imp 634 1338
+ 742 1239
= 1340 8
+ 51 742
+ 51 1239
+ 1342 1343
= 1344 642
imp 1341 1345
imp 634 1346
all 1347
+ 758 1253
= 1349 8
+ 51 758
+ 51 1253
+ 1351 1352
= 1353 213
imp 1350 1354
imp 647 1355
all 1356
all 1357
+ 1266 96
= 1359 8
+ 51 1266
+ 1361 504
= 1362 213
imp 1360 1363
imp 647 1364
all 1365
all 1366
all 1367
spec 669 716 670
spec 1368 1217 1369
spec 1358 1 1370
spec 1348 712 1371
spec 1339 20 1372
mp 634 1373 676
+ 55 367
+ 886 1375
= 1376 885
imp 1138 1377
imp 360 1378
+ 55 386
+ 894 1380
= 1381 395
imp 1144 1382
imp 360 1383
all 1384
+ 55 408
+ 903 1386
= 1387 213
imp 1151 1388
imp 400 1389
all 1390
all 1391
+ 51 771
+ 1393 432
= 1394 213
imp 911 1395
imp 400 1396
all 1397
all 1398
all 1399
spec 448 711 461
spec 1400 351 1401
spec 1392 54 1402
spec 1385 711 1403
spec 1379 96 1404
mp 360 1405 467
mp 1136 1406 1182
mp 1331 1374 1407
mp 1286 1329 1408
mp 1223 1284 1409
= 96 1220
= 54 1216
+ 349 1225
= 54 1413
= 111 0
+ 1413 0
= 1212 1416
imp 1415 1417
imp 1414 1418
= 54 8
= 203 0
= 521 11
imp 1421 1422
imp 1420 1423
all 1424
+ 54 20
= 1426 11
imp 183 1427
imp 1420 1428
all 1429
all 1430
spec 190 54 254
spec 1431 96 1432
spec 1425 1216 1433
spec 1419 1220 1434
= 54 1215
= 54 0
+ 349 0
= 54 1438
imp 1437 1439
spec 200 0 254
spec 199 54 1441
spec 1440 1215 1442
= 54 1214
= 54 196
imp 1437 1445
+ 350 0
= 8 1447
imp 88 1448
all 1449
spec 200 8 254
spec 1450 54 1451
spec 1446 1214 1452
= 54 716
= 54 1447
imp 1437 1455
+ 339 0
= 8 1457
imp 88 1458
all 1459
spec 200 20 254
spec 1460 54 1461
spec 1456 716 1462
= 54 711
= 54 1457
imp 1437 1465
+ 362 0
= 8 1467
imp 88 1468
all 1469
spec 200 96 254
spec 1470 54 1471
spec 1466 711 1472
= 54 54
= 54 1467
imp 1437 1475
+ 381 0
= 8 1477
imp 88 1478
all 1479
spec 200 111 254
spec 1480 54 1481
spec 1476 54 1482
refl 54
law 1484
mp 1474 1483 1485
mp 1464 1473 1486
mp 1454 1463 1487
mp 1444 1453 1488
mp 1436 1443 1489
mp 1412 1435 1490
+ 349 1228
= 0 1492
= 1492 0
+ 1 96
spec 6 96 254
+ 1 1219
+ 1 1228
= 1498 5
= 1228 0
+ 1 1218
+ 1 1227
= 1502 5
= 1227 0
+ 1 1217
+ 1 1226
= 1506 5
= 1226 0
+ 96 1
add0 96
law 1510
+ 96 351
+ 111 367
= 1513 112
= 367 0
add0 1
law 1516
= 367 2
spec 52 111 254
refl 351
law 1520
subst 1518 339 1 1519 1521
subst 1515 633 1 1517 1522
refl 1512
law 1524
subst 1514 351 1 1523 1525
+ 0 367
= 1226 1527
spec 56 96 254
refl 1217
law 1530
subst 1528 338 96 1529 1531
subst 1508 1512 1509 1526 1532
subst 1508 1509 96 1511 1533
refl 1505
law 1535
subst 1507 1217 96 1534 1536
+ 0 1226
= 1227 1538
spec 52 20 254
refl 1218
law 1541
subst 1539 195 1 1540 1542
subst 1504 1505 1495 1537 1543
subst 1504 1495 96 1496 1544
refl 1501
law 1546
subst 1503 1218 96 1545 1547
+ 0 1227
= 1228 1549
spec 52 8 254
refl 1219
law 1552
subst 1550 349 1 1551 1553
subst 1500 1501 1495 1548 1554
subst 1500 1495 96 1496 1555
refl 1497
law 1557
subst 1499 1219 96 1556 1558
+ 0 1228
= 1492 1560
spec 52 0 254
refl 1220
law 1563
subst 1561 51 1 1562 1564
subst 1494 1497 1495 1559 1565
subst 1494 1495 96 1496 1566
subst 1493 1220 96 1567 1564
mp 1411 1491 1568
subst 1213 1221 1000 1410 1569
spec 193 96 254
subst 982 943 1000 1570 1571
mp 1188 1211 1572
+ 349 1007
= 0 1574
= 1574 0
+ 1 8
spec 6 8 254
+ 1 1001
+ 1 1007
= 1580 5
= 1007 0
+ 8 1
add0 8
law 1584
+ 8 353
+ 20 369
= 1587 28
= 369 0
+ 1 352
+ 1 368
= 1591 5
= 368 0
+ 1 351
+ 1 367
= 1595 5
refl 1594
law 1597
subst 1596 351 1 1523 1598
= 368 1527
spec 52 96 254
refl 352
law 1602
subst 1600 350 1 1601 1603
subst 1593 1594 633 1599 1604
subst 1593 633 1 1517 1605
refl 1590
law 1607
subst 1592 352 1 1606 1608
+ 0 368
= 369 1610
refl 353
law 1612
subst 1611 195 1 1540 1613
subst 1589 1590 633 1609 1614
subst 1589 633 1 1517 1615
refl 1586
law 1617
subst 1588 353 1 1616 1618
+ 0 369
= 1007 1620
spec 56 8 254
refl 1001
law 1623
subst 1621 336 8 1622 1624
subst 1582 1586 1583 1619 1625
subst 1582 1583 8 1585 1626
refl 1579
law 1628
subst 1581 1001 8 1627 1629
+ 0 1007
= 1574 1631
refl 1002
law 1633
subst 1632 51 1 1562 1634
subst 1576 1579 1577 1630 1635
subst 1576 1577 8 1578 1636
subst 1575 1002 8 1637 1634
mp 1187 1573 1638
subst 998 1003 715 1186 1639
mp 973 997 1640
= 943 0
+ 337 352
+ 349 1643
+ 51 1644
+ 1216 1645
+ 1215 1644
= 1647 718
+ 338 368
+ 195 1649
+ 1225 1650
= 1651 729
+ 51 1650
+ 1231 1653
= 1654 733
imp 1652 1655
imp 634 1656
+ 361 387
+ 350 1658
+ 1238 1659
= 1660 8
+ 51 1659
+ 1244 1662
= 1663 642
imp 1661 1664
imp 634 1665
all 1666
+ 380 409
+ 339 1668
+ 1252 1669
= 1670 8
+ 51 1669
+ 1258 1672
= 1673 213
imp 1671 1674
imp 647 1675
all 1676
all 1677
spec 1278 1644 1279
spec 1678 1 1679
spec 1667 718 1680
spec 1657 0 1681
mp 634 1682 676
+ 1214 1643
= 1684 717
+ 1224 1649
= 1686 728
+ 51 1649
+ 1289 1688
= 1689 796
imp 1687 1690
imp 634 1691
+ 1237 1658
= 1693 8
+ 51 1658
+ 1297 1695
= 1696 642
imp 1694 1697
imp 634 1698
all 1699
+ 1251 1668
= 1701 8
+ 51 1668
+ 1306 1703
= 1704 213
imp 1702 1705
imp 647 1706
all 1707
all 1708
spec 1323 1643 1324
spec 1709 1 1710
spec 1700 717 1711
spec 1692 8 1712
mp 634 1713 676
+ 716 352
= 1715 716
+ 727 368
= 1717 727
+ 55 368
+ 1334 1719
= 1720 841
imp 1718 1721
imp 360 1722
+ 742 387
= 1724 8
+ 55 387
+ 1342 1726
= 1727 395
imp 1725 1728
imp 360 1729
all 1730
+ 758 409
= 1732 8
+ 55 409
+ 1351 1734
= 1735 213
imp 1733 1736
imp 400 1737
all 1738
all 1739
+ 1361 432
= 1741 213
imp 1360 1742
imp 400 1743
all 1744
all 1745
all 1746
spec 448 716 461
spec 1747 352 1748
spec 1740 54 1749
spec 1731 716 1750
spec 1723 20 1751
mp 360 1752 467
+ 886 591
= 1754 886
imp 1138 1755
imp 634 1756
+ 894 599
= 1758 642
imp 1144 1759
imp 634 1760
all 1761
+ 903 608
= 1763 213
imp 1151 1764
imp 647 1765
all 1766
all 1767
+ 1393 504
= 1769 213
imp 911 1770
imp 647 1771
all 1772
all 1773
all 1774
spec 669 711 670
spec 1775 351 1776
spec 1768 1 1777
spec 1762 711 1778
spec 1757 96 1779
mp 634 1780 676
mp 1136 1781 1182
mp 1716 1753 1782
mp 1685 1714 1783
mp 1648 1683 1784
= 20 1645
= 943 1416
imp 1196 1787
imp 1414 1788
= 1212 11
imp 1415 1790
imp 1420 1791
all 1792
spec 1431 20 1432
spec 1793 1216 1794
spec 1789 1645 1795
mp 1412 1796 1490
+ 349 1650
= 0 1798
= 1798 0
+ 1 20
spec 6 20 254
+ 1 1644
+ 1 1650
= 1804 5
= 1650 0
+ 1 1643
+ 1 1649
= 1808 5
= 1649 0
+ 20 1
add0 20
law 1812
+ 20 352
+ 96 368
= 1815 97
refl 1814
law 1817
subst 1816 352 1 1606 1818
= 1649 1610
spec 56 20 254
refl 1643
law 1822
subst 1820 337 20 1821 1823
subst 1810 1814 1811 1819 1824
subst 1810 1811 20 1813 1825
refl 1807
law 1827
subst 1809 1643 20 1826 1828
+ 0 1649
= 1650 1830
refl 1644
law 1832
subst 1831 349 1 1551 1833
subst 1806 1807 1801 1829 1834
subst 1806 1801 20 1802 1835
refl 1803
law 1837
subst 1805 1644 20 1836 1838
+ 0 1650
= 1798 1840
refl 1645
law 1842
subst 1841 51 1 1562 1843
subst 1800 1803 1801 1839 1844
subst 1800 1801 20 1802 1845
subst 1799 1645 20 1846 1843
mp 1786 1797 1847
subst 1642 1646 719 1785 1848
spec 193 20 254
subst 976 1426 719 1849 1850
mp 972 1641 1851
subst 710 720 348 971 1852
mp 685 709 1853
+ 336 370
= 0 1855
= 1855 0
add0 0
law 1858
+ 0 354
+ 8 370
= 1861 11
= 370 0
+ 1 353
+ 1 369
= 1865 5
refl 1864
law 1867
subst 1866 353 1 1616 1868
= 370 1620
refl 354
law 1871
subst 1870 349 1 1551 1872
subst 1863 1864 633 1869 1873
subst 1863 633 1 1517 1874
refl 1860
law 1876
subst 1862 354 1 1875 1877
+ 0 370
= 1855 1879
spec 56 0 254
refl 355
law 1882
subst 1880 55 0 1881 1883
subst 1857 1860 2 1878 1884
subst 1857 2 0 1859 1885
subst 1856 355 0 1886 1883
mp 684 1854 1887
subst 347 356 345 683 1888
refl 326
law 1890
subst 346 326 345 1889 1891
+ 51 354
+ 345 1893
+ 51 370
+ 376 1895
= 1896 376
imp 372 1897
imp 472 1898
+ 55 385
+ 51 389
+ 1900 1901
= 1902 395
imp 391 1903
imp 472 1904
all 1905
+ 55 407
+ 51 411
+ 1907 1908
= 1909 213
imp 413 1910
imp 490 1911
all 1912
all 1913
+ 55 428
+ 1915 504
= 1916 213
imp 430 1917
imp 490 1918
all 1919
all 1920
all 1921
spec 520 344 533
spec 1922 354 1923
spec 1914 54 1924
spec 1906 344 1925
spec 1899 0 1926
mp 472 1927 539
mp 358 1928 682
= 1 1893
= 327 345
+ 336 366
= 261 1932
= 1 0
+ 1932 0
= 334 1935
imp 1934 1936
imp 1933 1937
= 287 8
+ 287 1
= 1940 11
imp 1934 1941
imp 1939 1942
all 1943
= 311 8
+ 311 20
= 1946 11
imp 183 1947
imp 1945 1948
all 1949
all 1950
spec 190 327 254
spec 1951 1 1952
spec 1944 345 1953
spec 1938 1893 1954
= 261 0
+ 54 269
+ 54 260
= 1958 0
+ 337 712
+ 336 1960
+ 55 1961
+ 1216 1962
+ 1215 1961
= 1964 344
+ 338 724
+ 337 1966
+ 1225 1967
= 1968 366
+ 55 1967
+ 1231 1970
= 1971 376
imp 1969 1972
imp 360 1973
+ 361 739
+ 338 1975
+ 1238 1976
= 1977 8
+ 55 1976
+ 1244 1979
= 1980 395
imp 1978 1981
imp 360 1982
all 1983
+ 380 755
+ 361 1985
+ 1252 1986
= 1987 8
+ 55 1986
+ 1258 1989
= 1990 213
imp 1988 1991
imp 400 1992
all 1993
all 1994
+ 1271 432
= 1996 213
imp 1270 1997
imp 400 1998
all 1999
all 2000
all 2001
spec 448 1215 461
spec 2002 1961 2003
spec 1995 54 2004
spec 1984 344 2005
spec 1974 0 2006
mp 360 2007 467
+ 1214 1960
= 2009 343
+ 1224 1966
= 2011 365
+ 55 1966
+ 1289 2013
= 2014 475
imp 2012 2015
imp 360 2016
+ 1237 1975
= 2018 8
+ 55 1975
+ 1297 2020
= 2021 395
imp 2019 2022
imp 360 2023
all 2024
+ 1251 1985
= 2026 8
+ 55 1985
+ 1306 2028
= 2029 213
imp 2027 2030
imp 400 2031
all 2032
all 2033
+ 1316 432
= 2035 213
imp 1315 2036
imp 400 2037
all 2038
all 2039
all 2040
spec 448 1214 461
spec 2041 1960 2042
spec 2034 54 2043
spec 2025 343 2044
spec 2017 8 2045
mp 360 2046 467
+ 716 712
= 2048 342
+ 727 724
= 2050 364
+ 55 724
+ 1334 2052
= 2053 545
imp 2051 2054
imp 360 2055
+ 742 739
= 2057 8
+ 55 739
+ 1342 2059
= 2060 395
imp 2058 2061
imp 360 2062
all 2063
+ 758 755
= 2065 8
+ 55 755
+ 1351 2067
= 2068 213
imp 2066 2069
imp 400 2070
all 2071
all 2072
spec 1747 712 1748
spec 2073 54 2074
spec 2064 342 2075
spec 2056 20 2076
mp 360 2077 467
+ 886 885
= 2079 590
imp 884 2080
imp 360 2081
+ 894 893
= 2083 395
imp 892 2084
imp 360 2085
all 2086
+ 903 902
= 2088 213
imp 901 2089
imp 400 2090
all 2091
all 2092
spec 1400 711 1401
spec 2093 54 2094
spec 2087 341 2095
spec 2082 96 2096
mp 360 2097 467
mp 882 2098 967
mp 2049 2078 2099
mp 2010 2047 2100
mp 1965 2008 2101
= 269 1962
= 260 0
= 1958 1416
imp 2104 2105
imp 1414 2106
= 286 0
+ 54 286
= 2109 11
imp 2108 2110
imp 1420 2111
all 2112
spec 1431 269 1432
spec 2113 1216 2114
spec 2107 1962 2115
mp 1412 2116 1490
+ 349 1960
+ 55 2118
+ 2119 1002
+ 2118 1001
= 2121 1961
+ 195 1966
+ 2123 1007
= 2124 1967
+ 55 2123
+ 2126 1011
= 2127 1970
imp 2125 2128
imp 472 2129
+ 350 1975
+ 2131 1017
= 2132 8
+ 55 2131
+ 2134 1021
= 2135 395
imp 2133 2136
imp 472 2137
all 2138
+ 339 1985
+ 2140 1028
= 2141 8
+ 55 2140
+ 2143 1032
= 2144 213
imp 2142 2145
imp 490 2146
all 2147
all 2148
+ 401 772
+ 362 2150
+ 2151 96
= 2152 8
+ 55 2151
+ 2154 504
= 2155 213
imp 2153 2156
imp 490 2157
all 2158
all 2159
all 2160
spec 520 2118 533
spec 2161 1001 2162
spec 2149 54 2163
spec 2139 1961 2164
spec 2130 0 2165
mp 472 2166 539
+ 1960 353
= 2168 1960
+ 1966 369
= 2170 1966
+ 51 1966
+ 2172 1061
= 2173 2013
imp 2171 2174
imp 360 2175
+ 1975 388
= 2177 8
+ 51 1975
+ 2179 1069
= 2180 395
imp 2178 2181
imp 360 2182
all 2183
+ 1985 410
= 2185 8
+ 51 1985
+ 2187 1078
= 2188 213
imp 2186 2189
imp 400 2190
all 2191
all 2192
+ 2150 96
= 2194 8
+ 51 2150
+ 2196 432
= 2197 213
imp 2195 2198
imp 400 2199
all 2200
all 2201
all 2202
spec 448 1960 461
spec 2203 353 2204
spec 2193 54 2205
spec 2184 1960 2206
spec 2176 8 2207
mp 360 2208 467
+ 2052 546
= 2210 2052
imp 1102 2211
imp 472 2212
+ 2059 554
= 2214 395
imp 1108 2215
imp 472 2216
all 2217
+ 2067 563
= 2219 213
imp 1115 2220
imp 490 2221
all 2222
all 2223
+ 55 772
+ 2225 504
= 2226 213
imp 866 2227
imp 490 2228
all 2229
all 2230
all 2231
spec 520 712 533
spec 2232 352 2233
spec 2224 54 2234
spec 2218 712 2235
spec 2213 20 2236
mp 472 2237 539
mp 1100 2238 1183
mp 2169 2209 2239
mp 2122 2167 2240
= 268 2119
+ 336 2123
= 259 2243
+ 2243 0
= 260 2245
imp 183 2246
imp 2244 2247
= 285 8
= 286 11
imp 1196 2250
imp 2249 2251
all 2252
= 309 8
+ 309 20
= 2255 11
imp 183 2256
imp 2254 2257
all 2258
all 2259
spec 190 268 254
spec 2260 8 2261
spec 2253 2119 2262
spec 2248 1002 2263
= 259 0
+ 51 2118
+ 2266 355
+ 2118 354
= 2268 2118
+ 2123 370
= 2270 2123
+ 51 2123
+ 2272 374
= 2273 2126
imp 2271 2274
imp 360 2275
+ 2131 389
= 2277 8
+ 51 2131
+ 2279 393
= 2280 395
imp 2278 2281
imp 360 2282
all 2283
+ 2140 411
= 2285 8
+ 51 2140
+ 2287 415
= 2288 213
imp 2286 2289
imp 400 2290
all 2291
all 2292
+ 51 2151
+ 2294 432
= 2295 213
imp 2153 2296
imp 400 2297
all 2298
all 2299
all 2300
spec 448 2118 461
spec 2301 354 2302
spec 2293 54 2303
spec 2284 2118 2304
spec 2276 0 2305
mp 360 2306 467
+ 2172 476
= 2308 2172
imp 2171 2309
imp 634 2310
+ 2179 484
= 2312 642
imp 2178 2313
imp 634 2314
all 2315
+ 2187 494
= 2317 213
imp 2186 2318
imp 647 2319
all 2320
all 2321
+ 2196 504
= 2323 213
imp 2195 2324
imp 647 2325
all 2326
all 2327
all 2328
spec 669 1960 670
spec 2329 353 2330
spec 2322 1 2331
spec 2316 1960 2332
spec 2311 8 2333
mp 634 2334 676
mp 2169 2335 2239
mp 2269 2307 2336
= 267 2266
+ 349 2123
= 258 2339
+ 2339 0
= 259 2341
imp 88 2342
imp 2340 2343
= 284 8
= 285 11
imp 183 2346
imp 2345 2347
all 2348
= 308 8
+ 308 20
= 2351 11
imp 183 2352
imp 2350 2353
all 2354
all 2355
spec 190 267 254
spec 2356 0 2357
spec 2349 2266 2358
spec 2344 355 2359
= 258 0
+ 1645 1000
+ 1644 999
= 2363 2118
+ 1650 1006
= 2365 2123
+ 1653 1010
= 2367 2272
imp 2366 2368
imp 634 2369
+ 1659 1016
= 2371 8
+ 1662 1020
= 2373 642
imp 2372 2374
imp 634 2375
all 2376
+ 1669 1027
= 2378 8
+ 1672 1031
= 2380 213
imp 2379 2381
imp 647 2382
all 2383
all 2384
+ 424 1
+ 403 2386
+ 401 2387
+ 362 2388
+ 2389 96
= 2390 8
+ 51 2389
+ 2392 504
= 2393 213
imp 2391 2394
imp 647 2395
all 2396
all 2397
all 2398
spec 669 1644 670
spec 2399 999 2400
spec 2385 1 2401
spec 2377 2118 2402
spec 2370 0 2403
mp 634 2404 676
+ 1643 713
= 2406 1960
+ 1649 725
= 2408 1966
+ 1688 1060
= 2410 2172
imp 2409 2411
imp 634 2412
+ 1658 740
= 2414 8
+ 1695 1068
= 2416 642
imp 2415 2417
imp 634 2418
all 2419
+ 1668 756
= 2421 8
+ 1703 1077
= 2423 213
imp 2422 2424
imp 647 2425
all 2426
all 2427
+ 2388 96
= 2429 8
+ 51 2388
+ 2431 504
= 2432 213
imp 2430 2433
imp 647 2434
all 2435
all 2436
all 2437
spec 669 1643 670
spec 2438 713 2439
spec 2428 1 2440
spec 2420 1960 2441
spec 2413 8 2442
mp 634 2443 676
+ 352 712
= 2445 712
+ 368 724
= 2447 724
+ 1719 840
= 2449 2052
imp 2448 2450
imp 472 2451
+ 387 739
= 2453 8
+ 1726 848
= 2455 395
imp 2454 2456
imp 472 2457
all 2458
+ 409 755
= 2460 8
+ 1734 857
= 2462 213
imp 2461 2463
imp 490 2464
all 2465
all 2466
+ 2387 96
= 2468 8
+ 55 2387
+ 2470 504
= 2471 213
imp 2469 2472
imp 490 2473
all 2474
all 2475
all 2476
spec 520 352 533
spec 2477 712 2478
spec 2467 54 2479
spec 2459 712 2480
spec 2452 20 2481
mp 472 2482 539
+ 351 711
= 2484 711
+ 367 723
= 2486 723
+ 591 885
= 2488 885
imp 2487 2489
imp 360 2490
+ 386 738
= 2492 8
+ 599 893
= 2494 395
imp 2493 2495
imp 360 2496
all 2497
+ 408 754
= 2499 8
+ 608 902
= 2501 213
imp 2500 2502
imp 400 2503
all 2504
all 2505
+ 2386 96
= 2507 8
+ 51 2386
+ 2509 432
= 2510 213
imp 2508 2511
imp 400 2512
all 2513
all 2514
all 2515
spec 448 351 461
spec 2516 711 2517
spec 2506 54 2518
spec 2498 711 2519
spec 2491 96 2520
mp 360 2521 467
+ 636 928
= 2523 928
imp 360 2524
imp 634 2525
= 359 8
= 2523 642
imp 2527 2528
imp 634 2529
all 2530
= 2523 213
imp 2527 2532
imp 647 2533
all 2534
all 2535
= 1495 8
+ 636 504
= 2538 213
imp 2537 2539
imp 647 2540
all 2541
all 2542
all 2543
spec 669 1 670
spec 2544 54 2545
spec 2536 1 2546
spec 2531 54 2547
spec 2526 111 2548
mp 634 2549 676
mp 360 2550 467
mp 2485 2522 2551
mp 2446 2483 2552
mp 2407 2444 2553
mp 2364 2405 2554
= 96 1798
+ 1798 0
= 258 2557
imp 982 2558
imp 2556 2559
= 111 8
= 283 0
= 284 11
imp 2562 2563
imp 2561 2564
all 2565
= 203 8
+ 203 20
= 2568 11
imp 183 2569
imp 2567 2570
all 2571
all 2572
spec 190 20 254
spec 2573 237 2574
spec 2566 1645 2575
spec 2560 1000 2576
mp 1786 2577 1847
mp 1188 2578 1572
subst 2361 2362 2266 2555 2579
mp 2338 2360 2580
mp 684 2581 1887
subst 2265 2267 2119 2337 2582
mp 2242 2264 2583
mp 1187 2584 1638
subst 2104 2120 1962 2241 2585
mp 2103 2117 2586
subst 1959 1963 345 2102 2587
spec 193 269 254
subst 1956 1957 345 2588 2589
mp 1931 1955 2590
= 1 354
= 1 1438
imp 1934 2593
spec 199 1 1441
spec 2594 354 2595
= 1 353
= 1 196
imp 1934 2598
spec 1450 1 1451
spec 2599 353 2600
= 1 352
= 1 1447
imp 1934 2603
spec 1460 1 1461
spec 2604 352 2605
= 1 351
= 1 1457
imp 1934 2608
spec 1470 1 1471
spec 2609 351 2610
= 1 1
= 1 1467
imp 1934 2613
spec 1480 1 1481
spec 2614 1 2615
refl 1
law 2617
mp 2612 2616 2618
mp 2607 2611 2619
mp 2602 2606 2620
mp 2597 2601 2621
mp 2592 2596 2622
mp 1930 2591 2623
subst 335 1894 345 1929 2624
subst 335 345 326 1892 2625
mp 332 333 2626
intro 2627
mp 282 330 2628
+ 272 0
= 2630 259
imp 2631 83
all 2632
imp 2633 83
+ 290 0
= 2635 285
imp 2636 83
all 2637
imp 2638 83
+ 285 8
= 296 2640
imp 2641 83
all 2642
imp 2643 83
imp 92 2644
imp 2639 2645
+ 698 0
= 2647 309
imp 2648 83
all 2649
imp 2650 83
+ 700 0
+ 309 8
= 2652 2653
imp 2654 83
all 2655
imp 2656 83
imp 92 2657
imp 2651 2658
all 2659
s 402
+ 2661 203
+ 2662 307
+ 2663 0
= 2664 96
imp 2665 83
all 2666
imp 2667 83
+ 2663 20
+ 2669 0
= 2670 119
imp 2671 83
all 2672
imp 2673 83
imp 92 2674
imp 2668 2675
all 2676
all 2677
spec 128 325 254
spec 2678 268 2679
spec 2660 0 2680
spec 2646 8 2681
= 240 8
imp 2683 83
all 2684
imp 2685 83
+ 271 0
= 2687 258
imp 2688 83
all 2689
imp 2690 83
+ 289 0
= 2692 284
imp 2693 83
all 2694
imp 2695 83
= 225 8
imp 2697 83
all 2698
imp 2699 83
+ 284 8
= 2635 2701
imp 2702 83
all 2703
imp 2704 83
imp 2700 2705
imp 2696 2706
+ 697 0
= 2708 308
imp 2709 83
all 2710
imp 2711 83
+ 988 0
+ 308 8
= 2713 2714
imp 2715 83
all 2716
imp 2717 83
imp 92 2718
imp 2712 2719
all 2720
+ 2662 0
= 2722 96
imp 2723 83
all 2724
imp 2725 83
+ 2662 20
+ 2727 0
= 2728 119
imp 2729 83
all 2730
imp 2731 83
imp 92 2732
imp 2726 2733
all 2734
all 2735
spec 128 324 254
spec 2736 267 2737
spec 2721 130 2738
spec 2707 0 2739
= 28 224
imp 2741 83
all 2742
imp 2743 83
= 225 96
imp 2745 83
all 2746
imp 2747 83
+ 283 0
= 2749 111
imp 2750 83
all 2751
imp 2752 83
+ 111 8
= 2692 2754
imp 2755 83
all 2756
imp 2757 83
imp 105 2758
imp 2753 2759
+ 307 0
= 2761 203
imp 2762 83
all 2763
imp 2764 83
+ 1202 0
+ 203 8
= 2766 2767
imp 2768 83
all 2769
imp 2770 83
imp 92 2771
imp 2765 2772
all 2773
+ 2661 0
= 2775 96
imp 2776 83
all 2777
imp 2778 83
+ 2661 20
+ 2780 0
= 2781 119
imp 2782 83
all 2783
imp 2784 83
imp 92 2785
imp 2779 2786
all 2787
all 2788
spec 128 237 254
spec 2789 20 2790
spec 2774 8 2791
spec 2760 237 2792
mp 2748 2793 254
imp 183 105
spec 94 8 254
spec 2795 237 2796
mp 238 2797 254
mp 2744 2794 2798
mp 2691 2740 2799
= 130 0
imp 976 2700
spec 94 130 254
spec 2802 0 2803
= 0 8
refl 0
law 2806
subst 2805 0 130 254 2807
mp 2801 2804 2808
mp 2686 2800 2809
mp 2634 2682 2810
mp 158 2811 254
mp 278 2629 2812
mp 266 270 2813
intro 2814
mp 255 257 2815
intro 2816
imp 244 83
imp 2700 83
= 11 111
imp 2820 83
all 2821
imp 2822 83
imp 2819 2823
spec 180 20 254
spec 2824 111 2825
+ 96 111
+ 2827 203
s 2828
+ 2829 0
= 2830 2828
imp 2831 83
all 2832
imp 2833 83
+ 20 96
+ 2835 111
spec 143 2836 254
+ 224 203
+ 2838 237
+ 2839 0
= 2840 2828
imp 2841 83
all 2842
imp 2843 83
= 2830 2839
imp 2845 83
all 2846
imp 2847 83
+ 111 203
+ 2849 202
s 2850
+ 2851 0
+ 283 202
+ 2853 224
= 2852 2854
imp 2855 83
all 2856
imp 2857 83
+ 2854 0
= 2859 8
imp 2860 83
all 2861
imp 2862 83
= 2852 8
imp 2864 83
all 2865
imp 2866 83
imp 2863 2867
imp 2858 2868
+ 203 202
+ 2870 402
s 2871
+ 2872 0
= 2873 20
imp 2874 83
all 2875
imp 2876 83
= 2873 8
imp 2878 83
all 2879
imp 2880 83
imp 92 2881
imp 2877 2882
all 2883
+ 237 111
+ 2885 130
s 2836
spec 109 2887 254
spec 2884 2886 2888
spec 2869 2836 2889
+ 2887 54
= 2891 2886
spec 2846 54 254
+ 2829 54
= 2894 0
+ 361 340
+ 338 2896
+ 337 2897
+ 349 2898
+ 51 2899
= 0 2839
= 2839 0
+ 361 54
+ 338 2903
+ 195 2904
+ 349 2905
+ 51 2906
+ 2907 719
+ 2906 718
= 2909 2899
+ 380 54
+ 361 2911
+ 350 2912
+ 195 2913
+ 2914 729
+ 380 340
+ 361 2916
+ 338 2917
+ 195 2918
= 2915 2919
+ 51 2914
+ 2921 733
+ 51 2919
= 2922 2923
imp 2920 2924
imp 634 2925
+ 401 54
+ 380 2927
+ 339 2928
+ 350 2929
+ 2930 744
= 2931 8
+ 51 2930
+ 2933 748
= 2934 642
imp 2932 2935
imp 634 2936
all 2937
+ 422 54
+ 401 2939
+ 362 2940
+ 339 2941
+ 2942 760
= 2943 8
+ 51 2942
+ 2945 764
= 2946 213
imp 2944 2947
imp 647 2948
all 2949
all 2950
* 54 423
+ 2952 54
+ 422 2953
+ 381 2954
+ 362 2955
+ 2956 96
= 2957 8
+ 51 2956
+ 2959 504
= 2960 213
imp 2958 2961
imp 647 2962
all 2963
all 2964
all 2965
spec 669 2906 670
spec 2966 718 2967
spec 2951 1 2968
spec 2938 2899 2969
spec 2926 0 2970
mp 634 2971 676
+ 2905 717
= 2973 2898
+ 2913 728
= 2975 2918
+ 51 2913
+ 2977 796
+ 51 2918
= 2978 2979
imp 2976 2980
imp 634 2981
+ 2929 743
= 2983 8
+ 51 2929
+ 2985 804
= 2986 642
imp 2984 2987
imp 634 2988
all 2989
+ 2941 759
= 2991 8
+ 51 2941
+ 2993 813
= 2994 213
imp 2992 2995
imp 647 2996
all 2997
all 2998
+ 2955 96
= 3000 8
+ 51 2955
+ 3002 504
= 3003 213
imp 3001 3004
imp 647 3005
all 3006
all 3007
all 3008
spec 669 2905 670
spec 3009 717 3010
spec 2999 1 3011
spec 2990 2898 3012
spec 2982 8 3013
mp 634 3014 676
+ 2904 716
= 3016 2897
+ 2912 727
= 3018 2917
+ 51 2912
+ 3020 841
+ 55 2917
= 3021 3022
imp 3019 3023
imp 360 3024
+ 2928 742
= 3026 8
+ 51 2928
+ 3028 849
= 3029 395
imp 3027 3030
imp 360 3031
all 3032
+ 2940 758
= 3034 8
+ 51 2940
+ 3036 858
= 3037 213
imp 3035 3038
imp 400 3039
all 3040
all 3041
+ 2954 96
= 3043 8
+ 51 2954
+ 3045 432
= 3046 213
imp 3044 3047
imp 400 3048
all 3049
all 3050
all 3051
spec 448 2904 461
spec 3052 716 3053
spec 3042 54 3054
spec 3033 2897 3055
spec 3025 20 3056
mp 360 3057 467
+ 2903 711
= 3059 2896
+ 2911 723
= 3061 2916
+ 55 2911
+ 3063 886
+ 55 2916
= 3064 3065
imp 3062 3066
imp 472 3067
+ 2927 738
= 3069 8
+ 55 2927
+ 3071 894
= 3072 395
imp 3070 3073
imp 472 3074
all 3075
+ 2939 754
= 3077 8
+ 55 2939
+ 3079 903
= 3080 213
imp 3078 3081
imp 490 3082
all 3083
all 3084
+ 2953 96
= 3086 8
+ 55 2953
+ 3088 504
= 3089 213
imp 3087 3090
imp 490 3091
all 3092
all 3093
all 3094
spec 520 2903 533
spec 3095 711 3096
spec 3085 54 3097
spec 3076 2896 3098
spec 3068 96 3099
mp 472 3100 539
+ 55 54
+ 3102 928
+ 55 340
= 3103 3104
imp 927 3105
imp 472 3106
= 3103 395
imp 933 3108
imp 472 3109
all 3110
= 3103 213
imp 933 3112
imp 490 3113
all 3114
all 3115
+ 3102 504
= 3117 213
imp 944 3118
imp 490 3119
all 3120
all 3121
all 3122
spec 520 54 533
spec 3123 54 3124
spec 3116 54 3125
spec 3111 340 3126
spec 3107 111 3127
mp 472 3128 539
mp 927 3129 966
mp 3060 3101 3130
mp 3017 3058 3131
mp 2974 3015 3132
mp 2910 2972 3133
= 2885 2907
+ 349 2914
= 2838 3136
+ 3136 0
= 2839 3138
imp 976 3139
imp 3137 3140
= 2853 8
= 2854 11
imp 982 3143
imp 3142 3144
all 3145
+ 307 402
= 3147 8
+ 3147 20
= 3149 11
imp 183 3150
imp 3148 3151
all 3152
all 3153
spec 190 2885 254
spec 3154 130 3155
spec 3146 2907 3156
spec 3141 719 3157
= 2838 0
+ 361 1
+ 350 3160
+ 195 3161
+ 349 3162
+ 51 3163
+ 1000 3164
+ 999 3163
= 3166 2906
+ 380 1
+ 339 3168
+ 350 3169
+ 195 3170
+ 1006 3171
= 3172 2914
+ 51 3171
+ 1010 3174
= 3175 2921
imp 3173 3176
imp 634 3177
+ 401 1
+ 362 3179
+ 339 3180
+ 350 3181
+ 1016 3182
= 3183 8
+ 51 3182
+ 1020 3185
= 3186 642
imp 3184 3187
imp 634 3188
all 3189
+ 422 1
+ 381 3191
+ 362 3192
+ 339 3193
+ 1027 3194
= 3195 8
+ 51 3194
+ 1031 3197
= 3198 213
imp 3196 3199
imp 647 3200
all 3201
all 3202
spec 1049 3163 1050
spec 3203 1 3204
spec 3190 2906 3205
spec 3178 0 3206
mp 634 3207 676
+ 713 3162
= 3209 2905
+ 725 3170
= 3211 2913
+ 51 3170
+ 1060 3213
= 3214 2977
imp 3212 3215
imp 634 3216
+ 740 3181
= 3218 8
+ 51 3181
+ 1068 3220
= 3221 642
imp 3219 3222
imp 634 3223
all 3224
+ 756 3193
= 3226 8
+ 51 3193
+ 1077 3228
= 3229 213
imp 3227 3230
imp 647 3231
all 3232
all 3233
+ 1085 504
= 3235 213
imp 821 3236
imp 647 3237
all 3238
all 3239
all 3240
spec 669 713 670
spec 3241 3162 3242
spec 3234 1 3243
spec 3225 2905 3244
spec 3217 8 3245
mp 634 3246 676
+ 712 3161
= 3248 2904
+ 724 3169
= 3250 2912
+ 51 3169
+ 840 3252
= 3253 3020
imp 3251 3254
imp 634 3255
+ 739 3180
= 3257 8
+ 51 3180
+ 848 3259
= 3260 642
imp 3258 3261
imp 634 3262
all 3263
+ 755 3192
= 3265 8
+ 51 3192
+ 857 3267
= 3268 213
imp 3266 3269
imp 647 3270
all 3271
all 3272
spec 1128 3161 1129
spec 3273 1 3274
spec 3264 2904 3275
spec 3256 20 3276
mp 634 3277 676
+ 711 3160
= 3279 2903
+ 723 3168
= 3281 2911
+ 51 3168
+ 885 3283
= 3284 3063
imp 3282 3285
imp 472 3286
+ 738 3179
= 3288 8
+ 51 3179
+ 893 3290
= 3291 395
imp 3289 3292
imp 472 3293
all 3294
+ 754 3191
= 3296 8
+ 51 3191
+ 902 3298
= 3299 213
imp 3297 3300
imp 490 3301
all 3302
all 3303
spec 919 3160 920
spec 3304 54 3305
spec 3295 2903 3306
spec 3287 96 3307
mp 472 3308 539
+ 55 1
+ 928 3310
= 3311 3102
imp 472 3312
imp 360 3313
= 3311 395
imp 1167 3315
imp 360 3316
all 3317
= 3311 213
imp 1167 3319
imp 400 3320
all 3321
all 3322
+ 928 432
= 3324 213
imp 944 3325
imp 400 3326
all 3327
all 3328
all 3329
spec 448 54 461
spec 3330 1 3331
spec 3323 54 3332
spec 3318 54 3333
spec 3314 111 3334
mp 360 3335 467
mp 472 3336 539
mp 3280 3309 3337
mp 3249 3278 3338
mp 3210 3247 3339
mp 3167 3208 3340
= 111 3164
= 2838 1191
imp 1421 3343
imp 1190 3344
= 202 0
= 2853 11
imp 3346 3347
imp 1195 3348
all 3349
spec 1207 111 1208
spec 3350 1000 3351
spec 3345 3164 3352
mp 1188 3353 1572
+ 349 3171
= 0 3355
= 3355 0
+ 1 111
spec 6 111 254
+ 1 3163
+ 1 3171
= 3361 5
= 3171 0
+ 1 3162
+ 1 3170
= 3365 5
= 3170 0
+ 1 3161
+ 1 3169
= 3369 5
= 3169 0
+ 1 3160
+ 1 3168
= 3373 5
= 3168 0
+ 111 1
add0 111
law 3377
= 3168 2
spec 56 111 254
refl 3160
law 3381
subst 3379 361 111 3380 3382
subst 3375 3376 111 3378 3383
refl 3372
law 3385
subst 3374 3160 111 3384 3386
+ 0 3168
= 3169 3388
refl 3161
law 3390
subst 3389 350 1 1601 3391
subst 3371 3372 3358 3387 3392
subst 3371 3358 111 3359 3393
refl 3368
law 3395
subst 3370 3161 111 3394 3396
+ 0 3169
= 3170 3398
refl 3162
law 3400
subst 3399 195 1 1540 3401
subst 3367 3368 3358 3397 3402
subst 3367 3358 111 3359 3403
refl 3364
law 3405
subst 3366 3162 111 3404 3406
+ 0 3170
= 3171 3408
refl 3163
law 3410
subst 3409 349 1 1551 3411
subst 3363 3364 3358 3407 3412
subst 3363 3358 111 3359 3413
refl 3360
law 3415
subst 3362 3163 111 3414 3416
+ 0 3171
= 3355 3418
refl 3164
law 3420
subst 3419 51 1 1562 3421
subst 3357 3360 3358 3417 3422
subst 3357 3358 111 3359 3423
subst 3356 3164 111 3424 3421
mp 3342 3354 3425
subst 3159 3165 2907 3341 3426
mp 3135 3158 3427
mp 972 3428 1851
subst 2902 2908 2900 3134 3429
refl 2886
law 3431
subst 2901 2886 2900 3430 3432
+ 337 2904
+ 349 3434
+ 51 3435
+ 3436 1216
+ 3435 1215
= 3438 2899
+ 338 2912
+ 195 3440
+ 3441 1225
= 3442 2919
+ 51 3441
+ 3444 1231
= 3445 2923
imp 3443 3446
imp 634 3447
+ 361 2928
+ 350 3449
+ 3450 1238
= 3451 8
+ 51 3450
+ 3453 1244
= 3454 642
imp 3452 3455
imp 634 3456
all 3457
+ 380 2940
+ 339 3459
+ 3460 1252
= 3461 8
+ 51 3460
+ 3463 1258
= 3464 213
imp 3462 3465
imp 647 3466
all 3467
all 3468
+ 401 2954
+ 362 3470
+ 3471 96
= 3472 8
+ 51 3471
+ 3474 504
= 3475 213
imp 3473 3476
imp 647 3477
all 3478
all 3479
all 3480
spec 669 3435 670
spec 3481 1215 3482
spec 3469 1 3483
spec 3458 2899 3484
spec 3448 0 3485
mp 634 3486 676
+ 3434 1214
= 3488 2898
+ 3440 1224
= 3490 2918
+ 51 3440
+ 3492 1289
= 3493 2979
imp 3491 3494
imp 634 3495
+ 3449 1237
= 3497 8
+ 51 3449
+ 3499 1297
= 3500 642
imp 3498 3501
imp 634 3502
all 3503
+ 3459 1251
= 3505 8
+ 51 3459
+ 3507 1306
= 3508 213
imp 3506 3509
imp 647 3510
all 3511
all 3512
+ 3470 96
= 3514 8
+ 51 3470
+ 3516 504
= 3517 213
imp 3515 3518
imp 647 3519
all 3520
all 3521
all 3522
spec 669 3434 670
spec 3523 1214 3524
spec 3513 1 3525
spec 3504 2898 3526
spec 3496 8 3527
mp 634 3528 676
+ 55 2912
+ 3530 1334
= 3531 3022
imp 3019 3532
imp 472 3533
+ 55 2928
+ 3535 1342
= 3536 395
imp 3027 3537
imp 472 3538
all 3539
+ 55 2940
+ 3541 1351
= 3542 213
imp 3035 3543
imp 490 3544
all 3545
all 3546
+ 55 2954
+ 3548 504
= 3549 213
imp 3044 3550
imp 490 3551
all 3552
all 3553
all 3554
spec 520 2904 533
spec 3555 716 3556
spec 3547 54 3557
spec 3540 2897 3558
spec 3534 20 3559
mp 472 3560 539
mp 3017 3561 3131
mp 3489 3529 3562
mp 3439 3487 3563
= 2887 3436
+ 349 3441
= 2829 3566
+ 3566 0
= 2894 3568
imp 1437 3569
imp 3567 3570
= 2851 8
+ 2851 54
= 3573 11
imp 1437 3574
imp 3572 3575
all 3576
= 2872 8
+ 2872 20
= 3579 11
imp 183 3580
imp 3578 3581
all 3582
all 3583
spec 190 2887 254
spec 3584 54 3585
spec 3577 3436 3586
spec 3571 1216 3587
= 2829 0
+ 54 2836
+ 54 2828
= 3591 0
+ 338 3160
+ 337 3593
+ 349 3594
+ 51 3595
+ 1216 3596
+ 1215 3595
= 3598 3435
+ 361 3168
+ 338 3600
+ 195 3601
+ 1225 3602
= 3603 3441
+ 51 3602
+ 1231 3605
= 3606 3444
imp 3604 3607
imp 634 3608
+ 380 3179
+ 361 3610
+ 350 3611
+ 1238 3612
= 3613 8
+ 51 3612
+ 1244 3615
= 3616 642
imp 3614 3617
imp 634 3618
all 3619
+ 401 3191
+ 380 3621
+ 339 3622
+ 1252 3623
= 3624 8
+ 51 3623
+ 1258 3626
= 3627 213
imp 3625 3628
imp 647 3629
all 3630
all 3631
spec 1278 3595 1279
spec 3632 1 3633
spec 3620 3435 3634
spec 3609 0 3635
mp 634 3636 676
+ 1214 3594
= 3638 3434
+ 1224 3601
= 3640 3440
+ 51 3601
+ 1289 3642
= 3643 3492
imp 3641 3644
imp 634 3645
+ 1237 3611
= 3647 8
+ 51 3611
+ 1297 3649
= 3650 642
imp 3648 3651
imp 634 3652
all 3653
+ 1251 3622
= 3655 8
+ 51 3622
+ 1306 3657
= 3658 213
imp 3656 3659
imp 647 3660
all 3661
all 3662
spec 1323 3594 1324
spec 3663 1 3664
spec 3654 3434 3665
spec 3646 8 3666
mp 634 3667 676
+ 716 3593
= 3669 2904
+ 727 3600
= 3671 2912
+ 55 3600
+ 1334 3673
= 3674 3530
imp 3672 3675
imp 360 3676
+ 742 3610
= 3678 8
+ 55 3610
+ 1342 3680
= 3681 395
imp 3679 3682
imp 360 3683
all 3684
+ 758 3621
= 3686 8
+ 55 3621
+ 1351 3688
= 3689 213
imp 3687 3690
imp 400 3691
all 3692
all 3693
spec 1747 3593 1748
spec 3694 54 3695
spec 3685 2904 3696
spec 3677 20 3697
mp 360 3698 467
+ 55 3168
+ 886 3700
= 3701 3063
imp 3282 3702
imp 360 3703
+ 55 3179
+ 894 3705
= 3706 395
imp 3289 3707
imp 360 3708
all 3709
+ 55 3191
+ 903 3711
= 3712 213
imp 3297 3713
imp 400 3714
all 3715
all 3716
spec 1400 3160 1401
spec 3717 54 3718
spec 3710 2903 3719
spec 3704 96 3720
mp 360 3721 467
mp 3280 3722 3337
mp 3670 3699 3723
mp 3639 3668 3724
mp 3599 3637 3725
= 2836 3596
= 2828 0
= 3591 1416
imp 3728 3729
imp 1414 3730
= 2850 0
+ 54 2850
= 3733 11
imp 3732 3734
imp 1420 3735
all 3736
spec 1431 2836 1432
spec 3737 1216 3738
spec 3731 3596 3739
mp 1412 3740 1490
+ 337 1217
+ 349 3742
+ 51 3743
+ 3744 3164
+ 3743 3163
= 3746 3595
+ 338 1226
+ 195 3748
+ 3749 3171
= 3750 3602
+ 51 3749
+ 3752 3174
= 3753 3605
imp 3751 3754
imp 634 3755
+ 361 1239
+ 350 3757
+ 3758 3182
= 3759 8
+ 51 3758
+ 3761 3185
= 3762 642
imp 3760 3763
imp 634 3764
all 3765
+ 380 1253
+ 339 3767
+ 3768 3194
= 3769 8
+ 51 3768
+ 3771 3197
= 3772 213
imp 3770 3773
imp 647 3774
all 3775
all 3776
+ 422 2386
+ 401 3778
+ 362 3779
+ 3780 96
= 3781 8
+ 51 3780
+ 3783 504
= 3784 213
imp 3782 3785
imp 647 3786
all 3787
all 3788
all 3789
spec 669 3743 670
spec 3790 3163 3791
spec 3777 1 3792
spec 3766 3595 3793
spec 3756 0 3794
mp 634 3795 676
+ 3742 3162
= 3797 3594
+ 3748 3170
= 3799 3601
+ 51 3748
+ 3801 3213
= 3802 3642
imp 3800 3803
imp 634 3804
+ 3757 3181
= 3806 8
+ 51 3757
+ 3808 3220
= 3809 642
imp 3807 3810
imp 634 3811
all 3812
+ 3767 3193
= 3814 8
+ 51 3767
+ 3816 3228
= 3817 213
imp 3815 3818
imp 647 3819
all 3820
all 3821
+ 3779 96
= 3823 8
+ 51 3779
+ 3825 504
= 3826 213
imp 3824 3827
imp 647 3828
all 3829
all 3830
all 3831
spec 669 3742 670
spec 3832 3162 3833
spec 3822 1 3834
spec 3813 3594 3835
spec 3805 8 3836
mp 634 3837 676
+ 1217 3161
= 3839 3593
+ 1226 3169
= 3841 3600
+ 55 1226
+ 3843 3252
= 3844 3673
imp 3842 3845
imp 472 3846
+ 1239 3180
= 3848 8
+ 55 1239
+ 3850 3259
= 3851 395
imp 3849 3852
imp 472 3853
all 3854
+ 1253 3192
= 3856 8
+ 55 1253
+ 3858 3267
= 3859 213
imp 3857 3860
imp 490 3861
all 3862
all 3863
+ 3778 96
= 3865 8
+ 55 3778
+ 3867 504
= 3868 213
imp 3866 3869
imp 490 3870
all 3871
all 3872
all 3873
spec 520 1217 533
spec 3874 3161 3875
spec 3864 54 3876
spec 3855 3593 3877
spec 3847 20 3878
mp 472 3879 539
+ 351 3160
= 3881 3160
+ 367 3168
= 3883 3168
+ 1375 3283
= 3885 3700
imp 3884 3886
imp 472 3887
+ 386 3179
= 3889 8
+ 1380 3290
= 3891 395
imp 3890 3892
imp 472 3893
all 3894
+ 408 3191
= 3896 8
+ 1386 3298
= 3898 213
imp 3897 3899
imp 490 3900
all 3901
all 3902
+ 55 2386
+ 3904 504
= 3905 213
imp 2508 3906
imp 490 3907
all 3908
all 3909
all 3910
spec 520 351 533
spec 3911 3160 3912
spec 3903 54 3913
spec 3895 3160 3914
spec 3888 96 3915
mp 472 3916 539
+ 636 3310
= 3918 3310
imp 634 3919
imp 360 3920
= 633 8
= 3918 395
imp 3922 3923
imp 360 3924
all 3925
= 3918 213
imp 3922 3927
imp 400 3928
all 3929
all 3930
+ 636 432
= 3932 213
imp 2537 3933
imp 400 3934
all 3935
all 3936
all 3937
spec 448 1 461
spec 3938 1 3939
spec 3931 54 3940
spec 3926 1 3941
spec 3921 111 3942
mp 360 3943 467
mp 634 3944 676
mp 3882 3917 3945
mp 3840 3880 3946
mp 3798 3838 3947
mp 3747 3796 3948
= 2835 3744
+ 349 3749
= 2827 3951
+ 3951 0
= 2828 3953
imp 1421 3954
imp 3952 3955
= 2849 8
= 2850 11
imp 3346 3958
imp 3957 3959
all 3960
= 2870 8
+ 2870 20
= 3963 11
imp 183 3964
imp 3962 3965
all 3966
all 3967
spec 190 2835 254
spec 3968 111 3969
spec 3961 3744 3970
spec 3956 3164 3971
= 2827 0
+ 1645 1220
+ 1644 1219
= 3975 3743
+ 1650 1228
= 3977 3749
+ 1653 1232
= 3979 3752
imp 3978 3980
imp 634 3981
+ 1659 1241
= 3983 8
+ 1662 1245
= 3985 642
imp 3984 3986
imp 634 3987
all 3988
+ 1669 1255
= 3990 8
+ 1672 1259
= 3992 213
imp 3991 3993
imp 647 3994
all 3995
all 3996
spec 2399 1219 2400
spec 3997 1 3998
spec 3989 3743 3999
spec 3982 0 4000
mp 634 4001 676
+ 1643 1218
= 4003 3742
+ 1649 1227
= 4005 3748
+ 1688 1290
= 4007 3801
imp 4006 4008
imp 634 4009
+ 1658 1240
= 4011 8
+ 1695 1298
= 4013 642
imp 4012 4014
imp 634 4015
all 4016
+ 1668 1254
= 4018 8
+ 1703 1307
= 4020 213
imp 4019 4021
imp 647 4022
all 4023
all 4024
spec 2438 1218 2439
spec 4025 1 4026
spec 4017 3742 4027
spec 4010 8 4028
mp 634 4029 676
+ 352 1217
= 4031 1217
+ 368 1226
= 4033 1226
+ 1719 1335
= 4035 3843
imp 4034 4036
imp 472 4037
+ 387 1239
= 4039 8
+ 1726 1343
= 4041 395
imp 4040 4042
imp 472 4043
all 4044
+ 409 1253
= 4046 8
+ 1734 1352
= 4048 213
imp 4047 4049
imp 490 4050
all 4051
all 4052
spec 2477 1217 2478
spec 4053 54 4054
spec 4045 1217 4055
spec 4038 20 4056
mp 472 4057 539
+ 351 351
= 4059 351
+ 367 367
= 4061 367
+ 591 1375
= 4063 1375
imp 4062 4064
imp 360 4065
+ 386 386
= 4067 8
+ 599 1380
= 4069 395
imp 4068 4070
imp 360 4071
all 4072
+ 408 408
= 4074 8
+ 608 1386
= 4076 213
imp 4075 4077
imp 400 4078
all 4079
all 4080
spec 2516 351 2517
spec 4081 54 4082
spec 4073 351 4083
spec 4066 96 4084
mp 360 4085 467
+ 636 636
= 4087 636
imp 634 4088
imp 634 4089
= 4087 642
imp 3922 4091
imp 634 4092
all 4093
= 4087 213
imp 3922 4095
imp 647 4096
all 4097
all 4098
spec 2544 1 2545
spec 4099 1 4100
spec 4094 1 4101
spec 4090 111 4102
mp 634 4103 676
mp 634 4104 676
mp 4060 4086 4105
mp 4032 4058 4106
mp 4004 4030 4107
mp 3976 4002 4108
= 2827 2557
imp 1415 4110
imp 2556 4111
= 2849 11
imp 1421 4113
imp 2561 4114
all 4115
spec 2573 96 2574
spec 4116 1645 4117
spec 4112 1220 4118
mp 1786 4119 1847
mp 1411 4120 1568
subst 3973 3974 3744 4109 4121
mp 3950 3972 4122
mp 3342 4123 3425
subst 3728 3745 3596 3949 4124
mp 3727 3741 4125
subst 3592 3597 3436 3726 4126
spec 193 2836 254
subst 3589 3590 3436 4127 4128
mp 3565 3588 4129
mp 1412 4130 1490
subst 2895 3437 2900 3564 4131
subst 2895 2900 2886 3433 4132
mp 2892 2893 4133
intro 4134
mp 2848 2890 4135
+ 2838 0
= 4137 2827
imp 4138 83
all 4139
imp 4140 83
+ 2853 0
= 4142 2849
imp 4143 83
all 4144
imp 4145 83
+ 2849 8
= 2859 4147
imp 4148 83
all 4149
imp 4150 83
imp 2700 4151
imp 4146 4152
+ 3147 0
= 4154 2870
imp 4155 83
all 4156
imp 4157 83
+ 3149 0
+ 2870 8
= 4159 4160
imp 4161 83
all 4162
imp 4163 83
imp 92 4164
imp 4158 4165
all 4166
+ 2661 423
+ 4168 0
= 4169 96
imp 4170 83
all 4171
imp 4172 83
+ 4168 20
+ 4174 0
= 4175 119
imp 4176 83
all 4177
imp 4178 83
imp 92 4179
imp 4173 4180
all 4181
all 4182
spec 128 2885 254
spec 4183 2835 4184
spec 4167 130 4185
spec 4153 111 4186
+ 202 0
= 4188 8
imp 4189 83
all 4190
imp 4191 83
= 4142 2754
imp 4193 83
all 4194
imp 4195 83
imp 4192 4196
imp 2753 4197
spec 2774 111 2791
spec 4198 96 4199
mp 2748 4200 254
mp 236 4201 254
mp 4141 4187 4202
mp 244 4203 254
mp 2844 4136 4204
mp 2834 2837 4205
intro 4206
mp 2818 2826 4207
mp 250 254 4208
mp 251 2817 4209
intro 4210
= 2749 8
imp 4212 83
all 4213
imp 4214 83
imp 4215 83
= 11 203
imp 4217 83
all 4218
imp 4219 83
imp 4216 4220
spec 180 96 254
spec 4221 111 4222
s 2849
+ 4224 0
= 4225 2849
imp 4226 83
all 4227
imp 4228 83
spec 143 2827 254
+ 203 224
+ 4231 0
= 4232 2849
imp 4233 83
all 4234
imp 4235 83
= 4225 4231
imp 4237 83
all 4238
imp 4239 83
s 2870
+ 4241 0
+ 202 283
= 4242 4243
imp 4244 83
all 4245
imp 4246 83
+ 4243 0
= 4248 8
imp 4249 83
all 4250
imp 4251 83
= 4242 8
imp 4253 83
all 4254
imp 4255 83
imp 4252 4256
imp 4247 4257
+ 202 402
s 4259
+ 4260 0
= 4261 20
imp 4262 83
all 4263
imp 4264 83
= 4261 8
imp 4266 83
all 4267
imp 4268 83
imp 92 4269
imp 4265 4270
all 4271
+ 111 237
s 2827
spec 109 4274 254
spec 4272 4273 4275
spec 4258 2827 4276
+ 4274 1
= 4278 4273
spec 4238 1 254
+ 4224 1
= 4281 0
= 0 4231
= 4231 0
+ 3164 1000
+ 3163 999
= 4286 2906
+ 3171 1006
= 4288 2914
+ 3174 1010
= 4290 2921
imp 4289 4291
imp 634 4292
+ 3182 1016
= 4294 8
+ 3185 1020
= 4296 642
imp 4295 4297
imp 634 4298
all 4299
+ 3194 1027
= 4301 8
+ 3197 1031
= 4303 213
imp 4302 4304
imp 647 4305
all 4306
all 4307
+ 2952 1
+ 403 4309
+ 381 4310
+ 362 4311
+ 4312 96
= 4313 8
+ 51 4312
+ 4315 504
= 4316 213
imp 4314 4317
imp 647 4318
all 4319
all 4320
all 4321
spec 669 3163 670
spec 4322 999 4323
spec 4308 1 4324
spec 4300 2906 4325
spec 4293 0 4326
mp 634 4327 676
+ 3162 713
= 4329 2905
+ 3170 725
= 4331 2913
+ 3213 1060
= 4333 2977
imp 4332 4334
imp 634 4335
+ 3181 740
= 4337 8
+ 3220 1068
= 4339 642
imp 4338 4340
imp 634 4341
all 4342
+ 3193 756
= 4344 8
+ 3228 1077
= 4346 213
imp 4345 4347
imp 647 4348
all 4349
all 4350
+ 4311 96
= 4352 8
+ 51 4311
+ 4354 504
= 4355 213
imp 4353 4356
imp 647 4357
all 4358
all 4359
all 4360
spec 669 3162 670
spec 4361 713 4362
spec 4351 1 4363
spec 4343 2905 4364
spec 4336 8 4365
mp 634 4366 676
+ 3161 712
= 4368 2904
+ 3169 724
= 4370 2912
+ 3252 840
= 4372 3020
imp 4371 4373
imp 634 4374
+ 3180 739
= 4376 8
+ 3259 848
= 4378 642
imp 4377 4379
imp 634 4380
all 4381
+ 3192 755
= 4383 8
+ 3267 857
= 4385 213
imp 4384 4386
imp 647 4387
all 4388
all 4389
+ 4310 96
= 4391 8
+ 51 4310
+ 4393 504
= 4394 213
imp 4392 4395
imp 647 4396
all 4397
all 4398
all 4399
spec 669 3161 670
spec 4400 712 4401
spec 4390 1 4402
spec 4382 2904 4403
spec 4375 20 4404
mp 634 4405 676
+ 3160 711
= 4407 2903
+ 3168 723
= 4409 2911
+ 3283 885
= 4411 3063
imp 4410 4412
imp 360 4413
+ 3179 738
= 4415 8
+ 3290 893
= 4417 395
imp 4416 4418
imp 360 4419
all 4420
+ 3191 754
= 4422 8
+ 3298 902
= 4424 213
imp 4423 4425
imp 400 4426
all 4427
all 4428
+ 4309 96
= 4430 8
+ 51 4309
+ 4432 432
= 4433 213
imp 4431 4434
imp 400 4435
all 4436
all 4437
all 4438
spec 448 3160 461
spec 4439 711 4440
spec 4429 54 4441
spec 4421 2903 4442
spec 4414 96 4443
mp 360 4444 467
+ 3310 928
= 4446 3102
imp 360 4447
imp 472 4448
= 4446 395
imp 2527 4450
imp 472 4451
all 4452
= 4446 213
imp 2527 4454
imp 490 4455
all 4456
all 4457
+ 3310 504
= 4459 213
imp 2537 4460
imp 490 4461
all 4462
all 4463
all 4464
spec 520 1 533
spec 4465 54 4466
spec 4458 54 4467
spec 4453 54 4468
spec 4449 111 4469
mp 472 4470 539
mp 360 4471 467
mp 4408 4445 4472
mp 4369 4406 4473
mp 4330 4367 4474
mp 4287 4328 4475
= 203 3355
+ 3355 0
= 4231 4478
imp 982 4479
imp 4477 4480
= 202 8
= 4243 11
imp 2562 4483
imp 4482 4484
all 4485
= 402 8
+ 402 20
= 4488 11
imp 183 4489
imp 4487 4490
all 4491
all 4492
spec 190 111 254
spec 4493 237 4494
spec 4486 3164 4495
spec 4481 1000 4496
mp 3342 4497 3425
mp 1188 4498 1572
subst 4284 4285 2907 4476 4499
refl 4273
law 4501
subst 4283 4273 2907 4500 4502
+ 2907 1893
+ 2906 354
= 4505 2906
+ 2914 370
= 4507 2914
+ 2921 1895
= 4509 2921
imp 4508 4510
imp 634 4511
+ 2930 389
= 4513 8
+ 2933 1901
= 4515 642
imp 4514 4516
imp 634 4517
all 4518
+ 2942 411
= 4520 8
+ 2945 1908
= 4522 213
imp 4521 4523
imp 647 4524
all 4525
all 4526
spec 2966 354 2967
spec 4527 1 4528
spec 4519 2906 4529
spec 4512 0 4530
mp 634 4531 676
+ 2905 353
= 4533 2905
+ 2913 369
= 4535 2913
+ 2977 476
= 4537 2977
imp 4536 4538
imp 634 4539
+ 2929 388
= 4541 8
+ 2985 484
= 4543 642
imp 4542 4544
imp 634 4545
all 4546
+ 2941 410
= 4548 8
+ 2993 494
= 4550 213
imp 4549 4551
imp 647 4552
all 4553
all 4554
spec 3009 353 3010
spec 4555 1 4556
spec 4547 2905 4557
spec 4540 8 4558
mp 634 4559 676
+ 2904 352
= 4561 2904
+ 2912 368
= 4563 2912
+ 3020 546
= 4565 3020
imp 4564 4566
imp 634 4567
+ 2928 387
= 4569 8
+ 3028 554
= 4571 642
imp 4570 4572
imp 634 4573
all 4574
+ 2940 409
= 4576 8
+ 3036 563
= 4578 213
imp 4577 4579
imp 647 4580
all 4581
all 4582
+ 3045 504
= 4584 213
imp 3044 4585
imp 647 4586
all 4587
all 4588
all 4589
spec 669 2904 670
spec 4590 352 4591
spec 4583 1 4592
spec 4575 2904 4593
spec 4568 20 4594
mp 634 4595 676
+ 2903 351
= 4597 2903
+ 2911 367
= 4599 2911
+ 3063 591
= 4601 3063
imp 4600 4602
imp 472 4603
+ 2927 386
= 4605 8
+ 3071 599
= 4607 395
imp 4606 4608
imp 472 4609
all 4610
+ 2939 408
= 4612 8
+ 3079 608
= 4614 213
imp 4613 4615
imp 490 4616
all 4617
all 4618
spec 3095 351 3096
spec 4619 54 4620
spec 4611 2903 4621
spec 4604 96 4622
mp 472 4623 539
+ 3102 636
= 4625 3102
imp 472 4626
imp 472 4627
= 4625 395
imp 1167 4629
imp 472 4630
all 4631
= 4625 213
imp 1167 4633
imp 490 4634
all 4635
all 4636
spec 3123 1 3124
spec 4637 54 4638
spec 4632 54 4639
spec 4628 111 4640
mp 472 4641 539
mp 472 4642 539
mp 4598 4624 4643
mp 4562 4596 4644
mp 4534 4560 4645
mp 4506 4532 4646
= 4274 2907
= 4224 3136
= 4281 3138
imp 1934 4650
imp 4649 4651
= 4241 8
+ 4241 1
= 4654 11
imp 1934 4655
imp 4653 4656
all 4657
= 4260 8
+ 4260 20
= 4660 11
imp 183 4661
imp 4659 4662
all 4663
all 4664
spec 190 4274 254
spec 4665 1 4666
spec 4658 2907 4667
spec 4652 1893 4668
= 4224 0
+ 54 2827
+ 54 2849
= 4672 0
+ 195 3593
+ 349 4674
+ 51 4675
+ 1216 4676
+ 1215 4675
= 4678 2906
+ 350 3600
+ 195 4680
+ 1225 4681
= 4682 2914
+ 51 4681
+ 1231 4684
= 4685 2921
imp 4683 4686
imp 634 4687
+ 339 3610
+ 350 4689
+ 1238 4690
= 4691 8
+ 51 4690
+ 1244 4693
= 4694 642
imp 4692 4695
imp 634 4696
all 4697
+ 362 3621
+ 339 4699
+ 1252 4700
= 4701 8
+ 51 4700
+ 1258 4703
= 4704 213
imp 4702 4705
imp 647 4706
all 4707
all 4708
spec 1278 4675 1279
spec 4709 1 4710
spec 4698 2906 4711
spec 4688 0 4712
mp 634 4713 676
+ 1214 4674
= 4715 2905
+ 1224 4680
= 4717 2913
+ 51 4680
+ 1289 4719
= 4720 2977
imp 4718 4721
imp 634 4722
+ 1237 4689
= 4724 8
+ 51 4689
+ 1297 4726
= 4727 642
imp 4725 4728
imp 634 4729
all 4730
+ 1251 4699
= 4732 8
+ 51 4699
+ 1306 4734
= 4735 213
imp 4733 4736
imp 647 4737
all 4738
all 4739
spec 1323 4674 1324
spec 4740 1 4741
spec 4731 2905 4742
spec 4723 8 4743
mp 634 4744 676
+ 51 3600
+ 1334 4746
= 4747 3020
imp 3672 4748
imp 634 4749
+ 51 3610
+ 1342 4751
= 4752 642
imp 3679 4753
imp 634 4754
all 4755
+ 51 3621
+ 1351 4757
= 4758 213
imp 3687 4759
imp 647 4760
all 4761
all 4762
spec 1368 3593 1369
spec 4763 1 4764
spec 4756 2904 4765
spec 4750 20 4766
mp 634 4767 676
mp 3670 4768 3723
mp 4716 4745 4769
mp 4679 4714 4770
= 2827 4676
= 2849 0
= 4672 1416
imp 4773 4774
imp 1414 4775
= 2870 0
+ 54 2870
= 4778 11
imp 4777 4779
imp 1420 4780
all 4781
spec 1431 2827 1432
spec 4782 1216 4783
spec 4776 4676 4784
mp 1412 4785 1490
+ 1220 3164
+ 1219 3163
= 4788 4675
+ 1228 3171
= 4790 4681
+ 1232 3174
= 4792 4684
imp 4791 4793
imp 634 4794
+ 1241 3182
= 4796 8
+ 1245 3185
= 4798 642
imp 4797 4799
imp 634 4800
all 4801
+ 1255 3194
= 4803 8
+ 1259 3197
= 4805 213
imp 4804 4806
imp 647 4807
all 4808
all 4809
+ 381 3778
+ 362 4811
+ 4812 96
= 4813 8
+ 51 4812
+ 4815 504
= 4816 213
imp 4814 4817
imp 647 4818
all 4819
all 4820
all 4821
spec 669 1219 670
spec 4822 3163 4823
spec 4810 1 4824
spec 4802 4675 4825
spec 4795 0 4826
mp 634 4827 676
+ 1218 3162
= 4829 4674
+ 1227 3170
= 4831 4680
+ 1290 3213
= 4833 4719
imp 4832 4834
imp 634 4835
+ 1240 3181
= 4837 8
+ 1298 3220
= 4839 642
imp 4838 4840
imp 634 4841
all 4842
+ 1254 3193
= 4844 8
+ 1307 3228
= 4846 213
imp 4845 4847
imp 647 4848
all 4849
all 4850
+ 4811 96
= 4852 8
+ 51 4811
+ 4854 504
= 4855 213
imp 4853 4856
imp 647 4857
all 4858
all 4859
all 4860
spec 669 1218 670
spec 4861 3162 4862
spec 4851 1 4863
spec 4843 4674 4864
spec 4836 8 4865
mp 634 4866 676
+ 1335 3252
= 4868 4746
imp 3842 4869
imp 634 4870
+ 1343 3259
= 4872 642
imp 3849 4873
imp 634 4874
all 4875
+ 1352 3267
= 4877 213
imp 3857 4878
imp 647 4879
all 4880
all 4881
+ 51 3778
+ 4883 504
= 4884 213
imp 3866 4885
imp 647 4886
all 4887
all 4888
all 4889
spec 669 1217 670
spec 4890 3161 4891
spec 4882 1 4892
spec 4876 3593 4893
spec 4871 20 4894
mp 634 4895 676
mp 3840 4896 3946
mp 4830 4867 4897
mp 4789 4828 4898
= 111 1492
+ 1492 0
= 2849 4901
imp 1421 4902
imp 4900 4903
= 2870 11
imp 3346 4905
imp 2567 4906
all 4907
+ 202 20
= 4909 11
imp 183 4910
imp 4482 4911
all 4912
all 4913
spec 190 96 254
spec 4914 111 4915
spec 4908 1220 4916
spec 4904 3164 4917
mp 1411 4918 1568
mp 3342 4919 3425
subst 4773 4787 4676 4899 4920
mp 4772 4786 4921
subst 4673 4677 2907 4771 4922
spec 193 2827 254
subst 4670 4671 2907 4923 4924
mp 4648 4669 4925
mp 1930 4926 2623
subst 4282 4504 2907 4647 4927
subst 4282 2907 4273 4503 4928
mp 4279 4280 4929
intro 4930
mp 4240 4277 4931
= 4188 203
imp 4933 83
all 4934
imp 4935 83
= 4248 2767
imp 4937 83
all 4938
imp 4939 83
imp 4215 4940
imp 4936 4941
+ 402 0
= 4943 202
imp 4944 83
all 4945
imp 4946 83
+ 4488 0
+ 202 8
= 4948 4949
imp 4950 83
all 4951
imp 4952 83
imp 92 4953
imp 4947 4954
all 4955
+ 423 0
= 4957 96
imp 4958 83
all 4959
imp 4960 83
+ 423 20
+ 4962 0
= 4963 119
imp 4964 83
all 4965
imp 4966 83
imp 92 4967
imp 4961 4968
all 4969
all 4970
spec 128 111 254
spec 4971 96 4972
spec 4956 237 4973
spec 4942 111 4974
mp 236 4975 254
mp 229 4976 254
mp 4236 4932 4977
mp 4229 4230 4978
intro 4979
mp 253 4223 4980
mp 236 254 4981
mp 238 4211 4982
intro 4983
mp 253 4223 254
mp 236 4984 4985
mp 166 254 4986
intro 4987
+ 2827 8
+ 4989 20
s 4990
+ 4991 0
= 4992 4990
imp 4993 83
all 4994
imp 4995 83
+ 2835 0
+ 4997 8
spec 143 4998 254
= 274 4990
imp 5000 83
all 5001
imp 5002 83
= 4992 273
imp 5004 83
all 5005
imp 5006 83
+ 2849 20
+ 5008 96
s 5009
+ 5010 0
= 5011 291
imp 5012 83
all 5013
imp 5014 83
= 5011 8
imp 5016 83
all 5017
imp 5018 83
imp 300 5019
imp 5015 5020
+ 2870 96
+ 5022 111
s 5023
+ 5024 0
= 5025 20
imp 5026 83
all 5027
imp 5028 83
= 5025 8
imp 5030 83
all 5031
imp 5032 83
imp 92 5033
imp 5029 5034
all 5035
s 4998
spec 109 5037 254
spec 5036 326 5038
spec 5021 4998 5039
+ 5037 54
= 5041 326
spec 5005 54 254
+ 4991 54
= 5044 0
+ 1962 1216
+ 1961 1215
= 5047 344
+ 1967 1225
= 5049 366
+ 1970 1231
= 5051 376
imp 5050 5052
imp 472 5053
+ 1976 1238
= 5055 8
+ 1979 1244
= 5057 395
imp 5056 5058
imp 472 5059
all 5060
+ 1986 1252
= 5062 8
+ 1989 1258
= 5064 213
imp 5063 5065
imp 490 5066
all 5067
all 5068
+ 380 2150
+ 5070 96
= 5071 8
+ 55 5070
+ 5073 504
= 5074 213
imp 5072 5075
imp 490 5076
all 5077
all 5078
all 5079
spec 520 1961 533
spec 5080 1215 5081
spec 5069 54 5082
spec 5061 344 5083
spec 5054 0 5084
mp 472 5085 539
+ 1960 1214
= 5087 343
+ 1966 1224
= 5089 365
+ 2013 1289
= 5091 475
imp 5090 5092
imp 472 5093
+ 1975 1237
= 5095 8
+ 2020 1297
= 5097 395
imp 5096 5098
imp 472 5099
all 5100
+ 1985 1251
= 5102 8
+ 2028 1306
= 5104 213
imp 5103 5105
imp 490 5106
all 5107
all 5108
+ 55 2150
+ 5110 504
= 5111 213
imp 2195 5112
imp 490 5113
all 5114
all 5115
all 5116
spec 520 1960 533
spec 5117 1214 5118
spec 5109 54 5119
spec 5101 343 5120
spec 5094 8 5121
mp 472 5122 539
+ 2052 1334
= 5124 545
imp 839 5125
imp 472 5126
+ 2059 1342
= 5128 395
imp 847 5129
imp 472 5130
all 5131
+ 2067 1351
= 5133 213
imp 856 5134
imp 490 5135
all 5136
all 5137
spec 2232 716 2233
spec 5138 54 5139
spec 5132 342 5140
spec 5127 20 5141
mp 472 5142 539
mp 837 5143 968
mp 5088 5123 5144
mp 5048 5086 5145
= 5037 1962
+ 336 1967
= 4991 5148
+ 5148 0
= 5044 5150
imp 1437 5151
imp 5149 5152
= 5010 8
+ 5010 54
= 5155 11
imp 1437 5156
imp 5154 5157
all 5158
= 5024 8
+ 5024 20
= 5161 11
imp 183 5162
imp 5160 5163
all 5164
all 5165
spec 190 5037 254
spec 5166 54 5167
spec 5159 1962 5168
spec 5153 1216 5169
= 4991 0
+ 54 4998
+ 54 4990
= 5173 0
+ 336 3742
+ 55 5175
+ 1216 5176
+ 1215 5175
= 5178 1961
+ 337 3748
+ 1225 5180
= 5181 1967
+ 55 5180
+ 1231 5183
= 5184 1970
imp 5182 5185
imp 360 5186
+ 338 3757
+ 1238 5188
= 5189 8
+ 55 5188
+ 1244 5191
= 5192 395
imp 5190 5193
imp 360 5194
all 5195
+ 361 3767
+ 1252 5197
= 5198 8
+ 55 5197
+ 1258 5200
= 5201 213
imp 5199 5202
imp 400 5203
all 5204
all 5205
spec 2002 5175 2003
spec 5206 54 5207
spec 5196 1961 5208
spec 5187 0 5209
mp 360 5210 467
+ 1214 3742
= 5212 1960
+ 1224 3748
= 5214 1966
+ 55 3748
+ 1289 5216
= 5217 2013
imp 5215 5218
imp 360 5219
+ 1237 3757
= 5221 8
+ 55 3757
+ 1297 5223
= 5224 395
imp 5222 5225
imp 360 5226
all 5227
+ 1251 3767
= 5229 8
+ 55 3767
+ 1306 5231
= 5232 213
imp 5230 5233
imp 400 5234
all 5235
all 5236
spec 2041 3742 2042
spec 5237 54 5238
spec 5228 1960 5239
spec 5220 8 5240
mp 360 5241 467
+ 1334 3843
= 5243 2052
imp 1333 5244
imp 360 5245
+ 1342 3850
= 5247 395
imp 1341 5248
imp 360 5249
all 5250
+ 1351 3858
= 5252 213
imp 1350 5253
imp 400 5254
all 5255
all 5256
spec 1747 1217 1748
spec 5257 54 5258
spec 5251 712 5259
spec 5246 20 5260
mp 360 5261 467
mp 1331 5262 1407
mp 5213 5242 5263
mp 5179 5211 5264
= 4998 5176
= 4990 0
= 5173 1416
imp 5267 5268
imp 1414 5269
= 5009 0
+ 54 5009
= 5272 11
imp 5271 5273
imp 1420 5274
all 5275
spec 1431 4998 1432
spec 5276 1216 5277
spec 5270 5176 5278
mp 1412 5279 1490
+ 55 3743
+ 5281 1002
+ 3743 1001
= 5283 5175
+ 3749 1007
= 5285 5180
+ 55 3749
+ 5287 1011
= 5288 5183
imp 5286 5289
imp 472 5290
+ 3758 1017
= 5292 8
+ 55 3758
+ 5294 1021
= 5295 395
imp 5293 5296
imp 472 5297
all 5298
+ 3768 1028
= 5300 8
+ 55 3768
+ 5302 1032
= 5303 213
imp 5301 5304
imp 490 5305
all 5306
all 5307
+ 55 3780
+ 5309 504
= 5310 213
imp 3782 5311
imp 490 5312
all 5313
all 5314
all 5315
spec 520 3743 533
spec 5316 1001 5317
spec 5308 54 5318
spec 5299 5175 5319
spec 5291 0 5320
mp 472 5321 539
+ 3742 353
= 5323 3742
+ 3748 369
= 5325 3748
+ 3801 1061
= 5327 5216
imp 5326 5328
imp 360 5329
+ 3757 388
= 5331 8
+ 3808 1069
= 5333 395
imp 5332 5334
imp 360 5335
all 5336
+ 3767 410
= 5338 8
+ 3816 1078
= 5340 213
imp 5339 5341
imp 400 5342
all 5343
all 5344
+ 3825 432
= 5346 213
imp 3824 5347
imp 400 5348
all 5349
all 5350
all 5351
spec 448 3742 461
spec 5352 353 5353
spec 5345 54 5354
spec 5337 3742 5355
spec 5330 8 5356
mp 360 5357 467
+ 1217 352
= 5359 1217
+ 1226 368
= 5361 1226
+ 3843 546
= 5363 3843
imp 5362 5364
imp 472 5365
+ 1239 387
= 5367 8
+ 3850 554
= 5369 395
imp 5368 5370
imp 472 5371
all 5372
+ 1253 409
= 5374 8
+ 3858 563
= 5376 213
imp 5375 5377
imp 490 5378
all 5379
all 5380
spec 3874 352 3875
spec 5381 54 5382
spec 5373 1217 5383
spec 5366 20 5384
mp 472 5385 539
+ 1375 591
= 5387 1375
imp 4062 5388
imp 472 5389
+ 1380 599
= 5391 395
imp 4068 5392
imp 472 5393
all 5394
+ 1386 608
= 5396 213
imp 4075 5397
imp 490 5398
all 5399
all 5400
spec 3911 351 3912
spec 5401 54 5402
spec 5395 351 5403
spec 5390 96 5404
mp 472 5405 539
mp 4060 5406 4105
mp 5360 5386 5407
mp 5324 5358 5408
mp 5284 5322 5409
= 4997 5281
+ 336 3749
= 4989 5412
+ 5412 0
= 4990 5414
imp 183 5415
imp 5413 5416
= 5008 8
= 5009 11
imp 1196 5419
imp 5418 5420
all 5421
= 5022 8
+ 5022 20
= 5424 11
imp 183 5425
imp 5423 5426
all 5427
all 5428
spec 190 4997 254
spec 5429 8 5430
spec 5422 5281 5431
spec 5417 1002 5432
= 4989 0
+ 3744 355
+ 3743 354
= 5436 3743
+ 3749 370
= 5438 3749
+ 3752 374
= 5440 5287
imp 5439 5441
imp 360 5442
+ 3758 389
= 5444 8
+ 3761 393
= 5446 395
imp 5445 5447
imp 360 5448
all 5449
+ 3768 411
= 5451 8
+ 3771 415
= 5453 213
imp 5452 5454
imp 400 5455
all 5456
all 5457
+ 3783 432
= 5459 213
imp 3782 5460
imp 400 5461
all 5462
all 5463
all 5464
spec 448 3743 461
spec 5465 354 5466
spec 5458 54 5467
spec 5450 3743 5468
spec 5443 0 5469
mp 360 5470 467
+ 3801 476
= 5472 3801
imp 5326 5473
imp 634 5474
+ 3808 484
= 5476 642
imp 5332 5477
imp 634 5478
all 5479
+ 3816 494
= 5481 213
imp 5339 5482
imp 647 5483
all 5484
all 5485
spec 3832 353 3833
spec 5486 1 5487
spec 5480 3742 5488
spec 5475 8 5489
mp 634 5490 676
mp 5324 5491 5408
mp 5437 5471 5492
= 4989 3953
imp 88 5494
imp 3952 5495
= 5008 11
imp 183 5497
imp 3957 5498
all 5499
spec 3968 0 3969
spec 5500 3744 5501
spec 5496 355 5502
mp 3950 5503 4122
mp 684 5504 1887
subst 5434 5435 5281 5493 5505
mp 5411 5433 5506
mp 1187 5507 1638
subst 5267 5282 5176 5410 5508
mp 5266 5280 5509
subst 5174 5177 1962 5265 5510
spec 193 4998 254
subst 5171 5172 1962 5511 5512
mp 5147 5170 5513
mp 1412 5514 1490
subst 5045 5046 345 5146 5515
subst 5045 345 326 1892 5516
mp 5042 5043 5517
intro 5518
mp 5007 5040 5519
= 2630 4989
imp 5521 83
all 5522
imp 5523 83
= 2635 5008
imp 5525 83
all 5526
imp 5527 83
+ 5008 8
= 296 5529
imp 5530 83
all 5531
imp 5532 83
imp 92 5533
imp 5528 5534
= 2647 5022
imp 5536 83
all 5537
imp 5538 83
+ 5022 8
= 2652 5540
imp 5541 83
all 5542
imp 5543 83
imp 92 5544
imp 5539 5545
all 5546
spec 2678 4997 2679
spec 5547 0 5548
spec 5535 8 5549
= 2687 2827
imp 5551 83
all 5552
imp 5553 83
= 2692 2849
imp 5555 83
all 5556
imp 5557 83
= 2635 4147
imp 5559 83
all 5560
imp 5561 83
imp 2700 5562
imp 5558 5563
= 2708 2870
imp 5565 83
all 5566
imp 5567 83
= 2713 4160
imp 5569 83
all 5570
imp 5571 83
imp 92 5572
imp 5568 5573
all 5574
spec 2736 2835 2737
spec 5575 130 5576
spec 5564 0 5577
= 28 111
imp 5579 83
all 5580
imp 5581 83
spec 2760 96 2792
mp 2748 5583 254
spec 2795 96 2796
mp 230 5585 254
mp 5582 5584 5586
mp 5554 5578 5587
mp 2686 5588 2809
mp 5524 5550 5589
mp 158 5590 254
mp 5003 5520 5591
mp 4996 4999 5592
intro 5593
mp 255 257 5594
intro 5595
+ 96 203
s 5597
+ 5598 0
= 5599 5597
imp 5600 83
all 5601
imp 5602 83
+ 20 111
spec 143 5604 254
+ 203 237
+ 5606 0
= 5607 5597
imp 5608 83
all 5609
imp 5610 83
= 5599 5606
imp 5612 83
all 5613
imp 5614 83
+ 111 202
s 5616
+ 5617 0
+ 202 224
= 5618 5619
imp 5620 83
all 5621
imp 5622 83
+ 5619 0
= 5624 8
imp 5625 83
all 5626
imp 5627 83
= 5618 8
imp 5629 83
all 5630
imp 5631 83
imp 5628 5632
imp 5623 5633
+ 203 402
s 5635
+ 5636 0
= 5637 20
imp 5638 83
all 5639
imp 5640 83
= 5637 8
imp 5642 83
all 5643
imp 5644 83
imp 92 5645
imp 5641 5646
all 5647
+ 111 130
s 5604
spec 109 5650 254
spec 5648 5649 5651
spec 5634 5604 5652
+ 5650 1
= 5654 5649
spec 5613 1 254
+ 5598 1
= 5657 0
+ 350 2903
+ 337 5659
+ 349 5660
+ 51 5661
= 0 5606
= 5606 0
+ 3164 719
+ 3163 718
= 5666 5661
+ 3171 729
+ 339 2911
+ 338 5669
+ 195 5670
= 5668 5671
+ 3174 733
+ 51 5671
= 5673 5674
imp 5672 5675
imp 634 5676
+ 3182 744
= 5678 8
+ 3185 748
= 5680 642
imp 5679 5681
imp 634 5682
all 5683
+ 3194 760
= 5685 8
+ 3197 764
= 5687 213
imp 5686 5688
imp 647 5689
all 5690
all 5691
spec 4322 718 4323
spec 5692 1 5693
spec 5684 5661 5694
spec 5677 0 5695
mp 634 5696 676
+ 3162 717
= 5698 5660
+ 3170 728
= 5700 5670
+ 3213 796
+ 51 5670
= 5702 5703
imp 5701 5704
imp 634 5705
+ 3181 743
= 5707 8
+ 3220 804
= 5709 642
imp 5708 5710
imp 634 5711
all 5712
+ 3193 759
= 5714 8
+ 3228 813
= 5716 213
imp 5715 5717
imp 647 5718
all 5719
all 5720
spec 4361 717 4362
spec 5721 1 5722
spec 5713 5660 5723
spec 5706 8 5724
mp 634 5725 676
+ 3161 716
= 5727 5659
+ 3169 727
= 5729 5669
+ 3252 841
+ 55 5669
= 5731 5732
imp 5730 5733
imp 360 5734
+ 3180 742
= 5736 8
+ 3259 849
= 5738 395
imp 5737 5739
imp 360 5740
all 5741
+ 3192 758
= 5743 8
+ 3267 858
= 5745 213
imp 5744 5746
imp 400 5747
all 5748
all 5749
+ 4393 432
= 5751 213
imp 4392 5752
imp 400 5753
all 5754
all 5755
all 5756
spec 448 3161 461
spec 5757 716 5758
spec 5750 54 5759
spec 5742 5659 5760
spec 5735 20 5761
mp 360 5762 467
+ 3283 886
+ 51 2911
= 5764 5765
imp 4410 5766
imp 634 5767
+ 3290 894
= 5769 642
imp 4416 5770
imp 634 5771
all 5772
+ 3298 903
= 5774 213
imp 4423 5775
imp 647 5776
all 5777
all 5778
+ 4432 504
= 5780 213
imp 4431 5781
imp 647 5782
all 5783
all 5784
all 5785
spec 669 3160 670
spec 5786 711 5787
spec 5779 1 5788
spec 5773 2903 5789
spec 5768 96 5790
mp 634 5791 676
mp 4408 5792 4472
mp 5728 5763 5793
mp 5699 5726 5794
mp 5667 5697 5795
= 5606 4478
imp 976 5797
imp 4477 5798
= 5619 11
imp 982 5800
imp 4482 5801
all 5802
spec 4493 130 4494
spec 5803 3164 5804
spec 5799 719 5805
mp 3342 5806 3425
mp 972 5807 1851
subst 5664 5665 5662 5796 5808
refl 5649
law 5810
subst 5663 5649 5662 5809 5811
+ 5662 1893
+ 5661 354
= 5814 5661
+ 5671 370
= 5816 5671
+ 5674 1895
= 5818 5674
imp 5817 5819
imp 634 5820
+ 362 2927
+ 361 5822
+ 350 5823
+ 5824 389
= 5825 8
+ 51 5824
+ 5827 1901
= 5828 642
imp 5826 5829
imp 634 5830
all 5831
+ 381 2939
+ 380 5833
+ 339 5834
+ 5835 411
= 5836 8
+ 51 5835
+ 5838 1908
= 5839 213
imp 5837 5840
imp 647 5841
all 5842
all 5843
+ 403 2953
+ 401 5845
+ 362 5846
+ 5847 96
= 5848 8
+ 51 5847
+ 5850 504
= 5851 213
imp 5849 5852
imp 647 5853
all 5854
all 5855
all 5856
spec 669 5661 670
spec 5857 354 5858
spec 5844 1 5859
spec 5832 5661 5860
spec 5821 0 5861
mp 634 5862 676
+ 5660 353
= 5864 5660
+ 5670 369
= 5866 5670
+ 5703 476
= 5868 5703
imp 5867 5869
imp 634 5870
+ 5823 388
= 5872 8
+ 51 5823
+ 5874 484
= 5875 642
imp 5873 5876
imp 634 5877
all 5878
+ 5834 410
= 5880 8
+ 51 5834
+ 5882 494
= 5883 213
imp 5881 5884
imp 647 5885
all 5886
all 5887
+ 5846 96
= 5889 8
+ 51 5846
+ 5891 504
= 5892 213
imp 5890 5893
imp 647 5894
all 5895
all 5896
all 5897
spec 669 5660 670
spec 5898 353 5899
spec 5888 1 5900
spec 5879 5660 5901
spec 5871 8 5902
mp 634 5903 676
+ 5659 352
= 5905 5659
+ 5669 368
= 5907 5669
+ 5732 546
= 5909 5732
imp 5908 5910
imp 472 5911
+ 5822 387
= 5913 8
+ 55 5822
+ 5915 554
= 5916 395
imp 5914 5917
imp 472 5918
all 5919
+ 5833 409
= 5921 8
+ 55 5833
+ 5923 563
= 5924 213
imp 5922 5925
imp 490 5926
all 5927
all 5928
+ 5845 96
= 5930 8
+ 55 5845
+ 5932 504
= 5933 213
imp 5931 5934
imp 490 5935
all 5936
all 5937
all 5938
spec 520 5659 533
spec 5939 352 5940
spec 5929 54 5941
spec 5920 5659 5942
spec 5912 20 5943
mp 472 5944 539
+ 5765 591
= 5946 5765
imp 4600 5947
imp 634 5948
+ 51 2927
+ 5950 599
= 5951 642
imp 4606 5952
imp 634 5953
all 5954
+ 51 2939
+ 5956 608
= 5957 213
imp 4613 5958
imp 647 5959
all 5960
all 5961
+ 51 2953
+ 5963 504
= 5964 213
imp 3087 5965
imp 647 5966
all 5967
all 5968
all 5969
spec 669 2903 670
spec 5970 351 5971
spec 5962 1 5972
spec 5955 2903 5973
spec 5949 96 5974
mp 634 5975 676
mp 4598 5976 4643
mp 5906 5945 5977
mp 5865 5904 5978
mp 5815 5863 5979
= 5650 5662
+ 349 5671
= 5598 5982
+ 5982 0
= 5657 5984
imp 1934 5985
imp 5983 5986
= 5617 8
+ 5617 1
= 5989 11
imp 1934 5990
imp 5988 5991
all 5992
= 5636 8
+ 5636 20
= 5995 11
imp 183 5996
imp 5994 5997
all 5998
all 5999
spec 190 5650 254
spec 6000 1 6001
spec 5993 5662 6002
spec 5987 1893 6003
= 5598 0
+ 54 5604
+ 54 5597
= 6007 0
+ 337 3161
+ 349 6009
+ 51 6010
+ 1216 6011
+ 1215 6010
= 6013 5661
+ 338 3169
+ 195 6015
+ 1225 6016
= 6017 5671
+ 51 6016
+ 1231 6019
= 6020 5674
imp 6018 6021
imp 634 6022
+ 361 3180
+ 350 6024
+ 1238 6025
= 6026 8
+ 51 6025
+ 1244 6028
= 6029 642
imp 6027 6030
imp 634 6031
all 6032
+ 380 3192
+ 339 6034
+ 1252 6035
= 6036 8
+ 51 6035
+ 1258 6038
= 6039 213
imp 6037 6040
imp 647 6041
all 6042
all 6043
spec 1278 6010 1279
spec 6044 1 6045
spec 6033 5661 6046
spec 6023 0 6047
mp 634 6048 676
+ 1214 6009
= 6050 5660
+ 1224 6015
= 6052 5670
+ 51 6015
+ 1289 6054
= 6055 5703
imp 6053 6056
imp 634 6057
+ 1237 6024
= 6059 8
+ 51 6024
+ 1297 6061
= 6062 642
imp 6060 6063
imp 634 6064
all 6065
+ 1251 6034
= 6067 8
+ 51 6034
+ 1306 6069
= 6070 213
imp 6068 6071
imp 647 6072
all 6073
all 6074
spec 1323 6009 1324
spec 6075 1 6076
spec 6066 5660 6077
spec 6058 8 6078
mp 634 6079 676
+ 716 3161
= 6081 5659
+ 727 3169
= 6083 5669
+ 55 3169
+ 1334 6085
= 6086 5732
imp 6084 6087
imp 360 6088
+ 742 3180
= 6090 8
+ 55 3180
+ 1342 6092
= 6093 395
imp 6091 6094
imp 360 6095
all 6096
+ 758 3192
= 6098 8
+ 55 3192
+ 1351 6100
= 6101 213
imp 6099 6102
imp 400 6103
all 6104
all 6105
spec 1747 3161 1748
spec 6106 54 6107
spec 6097 5659 6108
spec 6089 20 6109
mp 360 6110 467
+ 886 3283
= 6112 5765
imp 3282 6113
imp 634 6114
+ 894 3290
= 6116 642
imp 3289 6117
imp 634 6118
all 6119
+ 903 3298
= 6121 213
imp 3297 6122
imp 647 6123
all 6124
all 6125
spec 1775 3160 1776
spec 6126 1 6127
spec 6120 2903 6128
spec 6115 96 6129
mp 634 6130 676
mp 3280 6131 3337
mp 6082 6111 6132
mp 6051 6080 6133
mp 6014 6049 6134
= 5604 6011
= 5597 0
= 6007 1416
imp 6137 6138
imp 1414 6139
= 5616 0
+ 54 5616
= 6142 11
imp 6141 6143
imp 1420 6144
all 6145
spec 1431 5604 1432
spec 6146 1216 6147
spec 6140 6011 6148
mp 1412 6149 1490
+ 1645 3164
+ 1644 3163
= 6152 6010
+ 1650 3171
= 6154 6016
+ 1653 3174
= 6156 6019
imp 6155 6157
imp 634 6158
+ 1659 3182
= 6160 8
+ 1662 3185
= 6162 642
imp 6161 6163
imp 634 6164
all 6165
+ 1669 3194
= 6167 8
+ 1672 3197
= 6169 213
imp 6168 6170
imp 647 6171
all 6172
all 6173
spec 2399 3163 2400
spec 6174 1 6175
spec 6166 6010 6176
spec 6159 0 6177
mp 634 6178 676
+ 1643 3162
= 6180 6009
+ 1649 3170
= 6182 6015
+ 1688 3213
= 6184 6054
imp 6183 6185
imp 634 6186
+ 1658 3181
= 6188 8
+ 1695 3220
= 6190 642
imp 6189 6191
imp 634 6192
all 6193
+ 1668 3193
= 6195 8
+ 1703 3228
= 6197 213
imp 6196 6198
imp 647 6199
all 6200
all 6201
spec 2438 3162 2439
spec 6202 1 6203
spec 6194 6009 6204
spec 6187 8 6205
mp 634 6206 676
+ 352 3161
= 6208 3161
+ 368 3169
= 6210 3169
+ 1719 3252
= 6212 6085
imp 6211 6213
imp 472 6214
+ 387 3180
= 6216 8
+ 1726 3259
= 6218 395
imp 6217 6219
imp 472 6220
all 6221
+ 409 3192
= 6223 8
+ 1734 3267
= 6225 213
imp 6224 6226
imp 490 6227
all 6228
all 6229
spec 2477 3161 2478
spec 6230 54 6231
spec 6222 3161 6232
spec 6215 20 6233
mp 472 6234 539
+ 591 3283
= 6236 3283
imp 3884 6237
imp 634 6238
+ 599 3290
= 6240 642
imp 3890 6241
imp 634 6242
all 6243
+ 608 3298
= 6245 213
imp 3897 6246
imp 647 6247
all 6248
all 6249
+ 2509 504
= 6251 213
imp 2508 6252
imp 647 6253
all 6254
all 6255
all 6256
spec 669 351 670
spec 6257 3160 6258
spec 6250 1 6259
spec 6244 3160 6260
spec 6239 96 6261
mp 634 6262 676
mp 3882 6263 3945
mp 6209 6235 6264
mp 6181 6207 6265
mp 6153 6179 6266
= 5597 2557
imp 1421 6268
imp 2556 6269
= 5616 11
imp 3346 6271
imp 2561 6272
all 6273
spec 2573 111 2574
spec 6274 1645 6275
spec 6270 3164 6276
mp 1786 6277 1847
mp 3342 6278 3425
subst 6137 6151 6011 6267 6279
mp 6136 6150 6280
subst 6008 6012 5662 6135 6281
spec 193 5604 254
subst 6005 6006 5662 6282 6283
mp 5981 6004 6284
mp 1930 6285 2623
subst 5658 5813 5662 5980 6286
subst 5658 5662 5649 5812 6287
mp 5655 5656 6288
intro 6289
mp 5615 5653 6290
= 4188 111
imp 6292 83
all 6293
imp 6294 83
= 5624 2754
imp 6296 83
all 6297
imp 6298 83
imp 2700 6299
imp 6295 6300
= 4943 203
imp 6302 83
all 6303
imp 6304 83
= 4948 2767
imp 6306 83
all 6307
imp 6308 83
imp 92 6309
imp 6305 6310
all 6311
spec 4971 20 4972
spec 6312 130 6313
spec 6301 111 6314
mp 250 6315 254
mp 244 6316 254
mp 5611 6291 6317
mp 5603 5605 6318
intro 6319
mp 2818 2826 6320
mp 250 254 6321
mp 251 5596 6322
intro 6323
mp 2818 2826 254
mp 250 6324 6325
mp 166 254 6326
intro 6327
+ 271 96
+ 6329 8
+ 6330 0
= 6331 4990
imp 6332 83
all 6333
imp 6334 83
= 4992 6330
imp 6336 83
all 6337
imp 6338 83
+ 289 111
+ 6340 20
= 5011 6341
imp 6342 83
all 6343
imp 6344 83
+ 6341 0
= 6346 8
imp 6347 83
all 6348
imp 6349 83
imp 6350 5019
imp 6345 6351
+ 324 20
+ 6353 0
spec 5036 6354 5038
spec 6352 4998 6355
+ 5037 1
= 6357 6354
spec 6337 1 254
+ 4991 1
= 6360 0
= 0 6330
= 6330 0
+ 51 1961
+ 6364 355
+ 1961 354
= 6366 1961
+ 1967 370
= 6368 1967
+ 51 1967
+ 6370 374
= 6371 1970
imp 6369 6372
imp 360 6373
+ 1976 389
= 6375 8
+ 51 1976
+ 6377 393
= 6378 395
imp 6376 6379
imp 360 6380
all 6381
+ 1986 411
= 6383 8
+ 51 1986
+ 6385 415
= 6386 213
imp 6384 6387
imp 400 6388
all 6389
all 6390
+ 51 5070
+ 6392 432
= 6393 213
imp 5072 6394
imp 400 6395
all 6396
all 6397
all 6398
spec 448 1961 461
spec 6399 354 6400
spec 6391 54 6401
spec 6382 1961 6402
spec 6374 0 6403
mp 360 6404 467
+ 2013 476
= 6406 2013
imp 2171 6407
imp 472 6408
+ 2020 484
= 6410 395
imp 2178 6411
imp 472 6412
all 6413
+ 2028 494
= 6415 213
imp 2186 6416
imp 490 6417
all 6418
all 6419
spec 5117 353 5118
spec 6420 54 6421
spec 6414 1960 6422
spec 6409 8 6423
mp 472 6424 539
mp 2169 6425 2239
mp 6367 6405 6426
= 6353 6364
+ 349 1967
= 6329 6429
+ 6429 0
= 6330 6431
imp 88 6432
imp 6430 6433
= 6340 8
= 6341 11
imp 183 6436
imp 6435 6437
all 6438
+ 697 203
= 6440 8
+ 6440 20
= 6442 11
imp 183 6443
imp 6441 6444
all 6445
all 6446
spec 190 6353 254
spec 6447 0 6448
spec 6439 6364 6449
spec 6434 355 6450
= 6329 0
+ 715 1645
+ 714 1644
= 6454 1961
+ 726 1650
= 6456 1967
+ 732 1653
= 6458 6370
imp 6457 6459
imp 634 6460
+ 741 1659
= 6462 8
+ 747 1662
= 6464 642
imp 6463 6465
imp 634 6466
all 6467
+ 757 1669
= 6469 8
+ 763 1672
= 6471 213
imp 6470 6472
imp 647 6473
all 6474
all 6475
spec 784 1644 785
spec 6476 1 6477
spec 6468 1961 6478
spec 6461 0 6479
mp 634 6480 676
+ 713 1643
= 6482 1960
+ 725 1649
= 6484 1966
+ 795 1688
= 6486 2013
imp 6485 6487
imp 472 6488
+ 740 1658
= 6490 8
+ 803 1695
= 6492 395
imp 6491 6493
imp 472 6494
all 6495
+ 756 1668
= 6497 8
+ 812 1703
= 6499 213
imp 6498 6500
imp 490 6501
all 6502
all 6503
spec 829 1643 830
spec 6504 54 6505
spec 6496 1960 6506
spec 6489 8 6507
mp 472 6508 539
+ 840 1719
= 6510 2052
imp 1102 6511
imp 360 6512
+ 848 1726
= 6514 395
imp 1108 6515
imp 360 6516
all 6517
+ 857 1734
= 6519 213
imp 1115 6520
imp 400 6521
all 6522
all 6523
spec 874 352 875
spec 6524 54 6525
spec 6518 712 6526
spec 6513 20 6527
mp 360 6528 467
mp 1100 6529 1183
mp 6483 6509 6530
mp 6455 6481 6531
= 6329 977
imp 1196 6533
imp 975 6534
= 6340 11
imp 1415 6536
imp 981 6537
all 6538
spec 993 20 994
spec 6539 715 6540
spec 6535 1645 6541
mp 973 6542 1640
mp 1786 6543 1847
subst 6452 6453 6364 6532 6544
mp 6428 6451 6545
mp 684 6546 1887
subst 6363 6365 1962 6427 6547
refl 6354
law 6549
subst 6362 6354 1962 6548 6550
+ 1962 1893
+ 1970 1895
= 6553 1970
imp 6369 6554
imp 472 6555
+ 1979 1901
= 6557 395
imp 6376 6558
imp 472 6559
all 6560
+ 1989 1908
= 6562 213
imp 6384 6563
imp 490 6564
all 6565
all 6566
spec 5080 354 5081
spec 6567 54 6568
spec 6561 1961 6569
spec 6556 0 6570
mp 472 6571 539
mp 6367 6572 6426
= 6360 5150
imp 1934 6574
imp 5149 6575
+ 5010 1
= 6577 11
imp 1934 6578
imp 5154 6579
all 6580
spec 5166 1 5167
spec 6581 1962 6582
spec 6576 1893 6583
mp 5147 6584 5513
mp 1930 6585 2623
subst 6361 6552 1962 6573 6586
subst 6361 1962 6354 6551 6587
mp 6358 6359 6588
intro 6589
mp 6339 6356 6590
+ 6329 0
= 6592 4989
imp 6593 83
all 6594
imp 6595 83
+ 6340 0
= 6597 5008
imp 6598 83
all 6599
imp 6600 83
= 6346 5529
imp 6602 83
all 6603
imp 6604 83
imp 92 6605
imp 6601 6606
+ 6440 0
= 6608 5022
imp 6609 83
all 6610
imp 6611 83
+ 6442 0
= 6613 5540
imp 6614 83
all 6615
imp 6616 83
imp 92 6617
imp 6612 6618
all 6619
+ 2662 202
+ 6621 0
= 6622 96
imp 6623 83
all 6624
imp 6625 83
+ 6621 20
+ 6627 0
= 6628 119
imp 6629 83
all 6630
imp 6631 83
imp 92 6632
imp 6626 6633
all 6634
all 6635
spec 128 6353 254
spec 6636 4997 6637
spec 6620 0 6638
spec 6607 8 6639
= 112 8
imp 6641 83
all 6642
imp 6643 83
= 6597 4147
imp 6645 83
all 6646
imp 6647 83
imp 6644 6648
imp 5558 6649
spec 5575 20 5576
spec 6650 0 6651
mp 5554 6652 5587
imp 1196 6644
spec 94 20 254
spec 6654 0 6655
subst 2805 0 20 254 2807
mp 183 6656 6657
mp 105 6653 6658
mp 6596 6640 6659
mp 158 6660 254
mp 6335 6591 6661
mp 4996 4999 6662
intro 6663
mp 255 257 6664
intro 6665
imp 250 83
imp 4192 83
= 10 202
imp 6669 83
all 6670
imp 6671 83
imp 6668 6672
spec 176 111 254
spec 6673 20 6674
+ 203 96
s 6676
+ 6677 0
= 6678 6676
imp 6679 83
all 6680
imp 6681 83
spec 143 117 254
+ 237 203
+ 6684 0
= 6685 6676
imp 6686 83
all 6687
imp 6688 83
= 6678 6684
imp 6690 83
all 6691
imp 6692 83
+ 202 111
s 6694
+ 6695 0
+ 224 202
= 6696 6697
imp 6698 83
all 6699
imp 6700 83
+ 6697 0
= 6702 8
imp 6703 83
all 6704
imp 6705 83
= 6696 8
imp 6707 83
all 6708
imp 6709 83
imp 6706 6710
imp 6701 6711
+ 402 203
s 6713
+ 6714 0
= 6715 20
imp 6716 83
all 6717
imp 6718 83
= 6715 8
imp 6720 83
all 6721
imp 6722 83
imp 92 6723
imp 6719 6724
all 6725
+ 130 111
s 117
spec 109 6728 254
spec 6726 6727 6729
spec 6712 117 6730
+ 6728 1
= 6732 6727
spec 6691 1 254
+ 6677 1
= 6735 0
= 0 6684
= 6684 0
+ 719 3164
+ 718 3163
= 6740 5661
+ 729 3171
= 6742 5671
+ 733 3174
= 6744 5674
imp 6743 6745
imp 634 6746
+ 744 3182
= 6748 8
+ 748 3185
= 6750 642
imp 6749 6751
imp 634 6752
all 6753
+ 760 3194
= 6755 8
+ 764 3197
= 6757 213
imp 6756 6758
imp 647 6759
all 6760
all 6761
+ 401 1266
+ 362 6763
+ 6764 96
= 6765 8
+ 51 6764
+ 6767 504
= 6768 213
imp 6766 6769
imp 647 6770
all 6771
all 6772
all 6773
spec 669 718 670
spec 6774 3163 6775
spec 6762 1 6776
spec 6754 5661 6777
spec 6747 0 6778
mp 634 6779 676
+ 717 3162
= 6781 5660
+ 728 3170
= 6783 5670
+ 796 3213
= 6785 5703
imp 6784 6786
imp 634 6787
+ 743 3181
= 6789 8
+ 804 3220
= 6791 642
imp 6790 6792
imp 634 6793
all 6794
+ 759 3193
= 6796 8
+ 813 3228
= 6798 213
imp 6797 6799
imp 647 6800
all 6801
all 6802
+ 6763 96
= 6804 8
+ 51 6763
+ 6806 504
= 6807 213
imp 6805 6808
imp 647 6809
all 6810
all 6811
all 6812
spec 669 717 670
spec 6813 3162 6814
spec 6803 1 6815
spec 6795 5660 6816
spec 6788 8 6817
mp 634 6818 676
+ 841 3252
= 6820 5732
imp 6084 6821
imp 472 6822
+ 849 3259
= 6824 395
imp 6091 6825
imp 472 6826
all 6827
+ 858 3267
= 6829 213
imp 6099 6830
imp 490 6831
all 6832
all 6833
+ 55 1266
+ 6835 504
= 6836 213
imp 1360 6837
imp 490 6838
all 6839
all 6840
all 6841
spec 520 716 533
spec 6842 3161 6843
spec 6834 54 6844
spec 6828 5659 6845
spec 6823 20 6846
mp 472 6847 539
mp 6082 6848 6132
mp 6782 6819 6849
mp 6741 6780 6850
+ 349 729
= 237 6852
+ 6852 0
= 6684 6854
imp 1421 6855
imp 6853 6856
= 224 8
= 6697 11
imp 3346 6859
imp 6858 6860
all 6861
+ 283 20
= 6863 11
imp 183 6864
imp 1195 6865
all 6866
all 6867
spec 190 130 254
spec 6868 111 6869
spec 6862 719 6870
spec 6857 3164 6871
mp 972 6872 1851
mp 3342 6873 3425
subst 6738 6739 5662 6851 6874
refl 6727
law 6876
subst 6737 6727 5662 6875 6877
= 6728 5662
= 6677 5982
= 6735 5984
imp 1934 6881
imp 6880 6882
= 6695 8
+ 6695 1
= 6885 11
imp 1934 6886
imp 6884 6887
all 6888
= 6714 8
+ 6714 20
= 6891 11
imp 183 6892
imp 6890 6893
all 6894
all 6895
spec 190 6728 254
spec 6896 1 6897
spec 6889 5662 6898
spec 6883 1893 6899
= 6677 0
+ 54 117
+ 54 6676
= 6903 0
= 117 6011
= 6676 0
= 6903 1416
imp 6906 6907
imp 1414 6908
= 6694 0
+ 54 6694
= 6911 11
imp 6910 6912
imp 1420 6913
all 6914
spec 1431 117 1432
spec 6915 1216 6916
spec 6909 6011 6917
mp 1412 6918 1490
+ 3164 1645
+ 3163 1644
= 6921 6010
+ 3171 1650
= 6923 6016
+ 3174 1653
= 6925 6019
imp 6924 6926
imp 634 6927
+ 3182 1659
= 6929 8
+ 3185 1662
= 6931 642
imp 6930 6932
imp 634 6933
all 6934
+ 3194 1669
= 6936 8
+ 3197 1672
= 6938 213
imp 6937 6939
imp 647 6940
all 6941
all 6942
spec 4322 1644 4323
spec 6943 1 6944
spec 6935 6010 6945
spec 6928 0 6946
mp 634 6947 676
+ 3162 1643
= 6949 6009
+ 3170 1649
= 6951 6015
+ 3213 1688
= 6953 6054
imp 6952 6954
imp 634 6955
+ 3181 1658
= 6957 8
+ 3220 1695
= 6959 642
imp 6958 6960
imp 634 6961
all 6962
+ 3193 1668
= 6964 8
+ 3228 1703
= 6966 213
imp 6965 6967
imp 647 6968
all 6969
all 6970
spec 4361 1643 4362
spec 6971 1 6972
spec 6963 6009 6973
spec 6956 8 6974
mp 634 6975 676
+ 3161 352
= 6977 3161
+ 3169 368
= 6979 3169
+ 3252 1719
= 6981 6085
imp 6980 6982
imp 360 6983
+ 3180 387
= 6985 8
+ 3259 1726
= 6987 395
imp 6986 6988
imp 360 6989
all 6990
+ 3192 409
= 6992 8
+ 3267 1734
= 6994 213
imp 6993 6995
imp 400 6996
all 6997
all 6998
spec 5757 352 5758
spec 6999 54 7000
spec 6991 3161 7001
spec 6984 20 7002
mp 360 7003 467
+ 3160 351
= 7005 3160
+ 3168 367
= 7007 3168
+ 3283 591
= 7009 3283
imp 7008 7010
imp 634 7011
+ 3179 386
= 7013 8
+ 3290 599
= 7015 642
imp 7014 7016
imp 634 7017
all 7018
+ 3191 408
= 7020 8
+ 3298 608
= 7022 213
imp 7021 7023
imp 647 7024
all 7025
all 7026
spec 5786 351 5787
spec 7027 1 7028
spec 7019 3160 7029
spec 7012 96 7030
mp 634 7031 676
+ 3310 636
= 7033 3310
imp 634 7034
imp 472 7035
= 7033 395
imp 3922 7037
imp 472 7038
all 7039
= 7033 213
imp 3922 7041
imp 490 7042
all 7043
all 7044
spec 4465 1 4466
spec 7045 54 7046
spec 7040 1 7047
spec 7036 111 7048
mp 472 7049 539
mp 634 7050 676
mp 7006 7032 7051
mp 6978 7004 7052
mp 6950 6976 7053
mp 6922 6948 7054
= 6676 4478
imp 1196 7056
imp 4477 7057
= 6694 11
imp 1415 7059
imp 4482 7060
all 7061
spec 4493 20 4494
spec 7062 3164 7063
spec 7058 1645 7064
mp 3342 7065 3425
mp 1786 7066 1847
subst 6906 6920 6011 7055 7067
mp 6905 6919 7068
subst 6904 6012 5662 6135 7069
spec 193 117 254
subst 6901 6902 5662 7070 7071
mp 6879 6900 7072
mp 1930 7073 2623
subst 6736 5813 5662 5980 7074
subst 6736 5662 6727 6878 7075
mp 6733 6734 7076
intro 7077
mp 6693 6731 7078
= 225 202
imp 7080 83
all 7081
imp 7082 83
= 6702 4949
imp 7084 83
all 7085
imp 7086 83
imp 4192 7087
imp 7083 7088
= 2749 402
imp 7090 83
all 7091
imp 7092 83
+ 6863 0
+ 402 8
= 7094 7095
imp 7096 83
all 7097
imp 7098 83
imp 92 7099
imp 7093 7100
all 7101
= 2761 96
imp 7103 83
all 7104
imp 7105 83
= 2766 119
imp 7107 83
all 7108
imp 7109 83
imp 92 7110
imp 7106 7111
all 7112
all 7113
spec 128 130 254
spec 7114 111 7115
spec 7102 111 7116
spec 7089 20 7117
mp 244 7118 254
mp 250 7119 254
mp 6689 7079 7120
mp 6682 6683 7121
intro 7122
mp 6667 6675 7123
mp 244 254 7124
mp 245 6666 7125
mp 166 254 7126
intro 7127
mp 2818 6328 7128
intro 7129
dne 7130
intro 7131
imp 236 83
spec 6673 96 6674
+ 203 111
s 7135
+ 7136 0
= 7137 7135
imp 7138 83
all 7139
imp 7140 83
spec 143 206 254
= 4137 7135
imp 7143 83
all 7144
imp 7145 83
= 7137 2838
imp 7147 83
all 7148
imp 7149 83
s 204
+ 7151 0
= 7152 2853
imp 7153 83
all 7154
imp 7155 83
= 4142 8
imp 7157 83
all 7158
imp 7159 83
= 7152 8
imp 7161 83
all 7162
imp 7163 83
imp 7160 7164
imp 7156 7165
+ 402 202
s 7167
+ 7168 0
= 7169 20
imp 7170 83
all 7171
imp 7172 83
= 7169 8
imp 7174 83
all 7175
imp 7176 83
imp 92 7177
imp 7173 7178
all 7179
s 206
spec 109 7181 254
spec 7180 2885 7182
spec 7166 206 7183
+ 7181 1
= 7185 2885
spec 7148 1 254
+ 7136 1
= 7188 0
= 0 2838
refl 2885
law 7191
subst 7190 2885 2907 3427 7192
= 7181 2907
= 7136 3136
= 7188 3138
imp 1934 7196
imp 7195 7197
= 7151 8
+ 7151 1
= 7200 11
imp 1934 7201
imp 7199 7202
all 7203
= 7168 8
+ 7168 20
= 7206 11
imp 183 7207
imp 7205 7208
all 7209
all 7210
spec 190 7181 254
spec 7211 1 7212
spec 7204 2907 7213
spec 7198 1893 7214
= 7136 0
+ 54 206
+ 54 7135
= 7218 0
= 206 4676
= 7135 0
= 7218 1416
imp 7221 7222
imp 1414 7223
= 204 0
+ 54 204
= 7226 11
imp 7225 7227
imp 1420 7228
all 7229
spec 1431 206 1432
spec 7230 1216 7231
spec 7224 4676 7232
mp 1412 7233 1490
+ 3164 1220
+ 3163 1219
= 7236 4675
+ 3171 1228
= 7238 4681
+ 3174 1232
= 7240 4684
imp 7239 7241
imp 634 7242
+ 3182 1241
= 7244 8
+ 3185 1245
= 7246 642
imp 7245 7247
imp 634 7248
all 7249
+ 3194 1255
= 7251 8
+ 3197 1259
= 7253 213
imp 7252 7254
imp 647 7255
all 7256
all 7257
spec 4322 1219 4323
spec 7258 1 7259
spec 7250 4675 7260
spec 7243 0 7261
mp 634 7262 676
+ 3162 1218
= 7264 4674
+ 3170 1227
= 7266 4680
+ 3213 1290
= 7268 4719
imp 7267 7269
imp 634 7270
+ 3181 1240
= 7272 8
+ 3220 1298
= 7274 642
imp 7273 7275
imp 634 7276
all 7277
+ 3193 1254
= 7279 8
+ 3228 1307
= 7281 213
imp 7280 7282
imp 647 7283
all 7284
all 7285
spec 4361 1218 4362
spec 7286 1 7287
spec 7278 4674 7288
spec 7271 8 7289
mp 634 7290 676
+ 3161 1217
= 7292 3593
+ 3169 1226
= 7294 3600
+ 3252 1335
= 7296 4746
imp 7295 7297
imp 634 7298
+ 3180 1239
= 7300 8
+ 3259 1343
= 7302 642
imp 7301 7303
imp 634 7304
all 7305
+ 3192 1253
= 7307 8
+ 3267 1352
= 7309 213
imp 7308 7310
imp 647 7311
all 7312
all 7313
spec 4400 1217 4401
spec 7314 1 7315
spec 7306 3593 7316
spec 7299 20 7317
mp 634 7318 676
+ 3283 1375
= 7320 3700
imp 7008 7321
imp 360 7322
+ 3290 1380
= 7324 395
imp 7014 7325
imp 360 7326
all 7327
+ 3298 1386
= 7329 213
imp 7021 7330
imp 400 7331
all 7332
all 7333
spec 4439 351 4440
spec 7334 54 7335
spec 7328 3160 7336
spec 7323 96 7337
mp 360 7338 467
mp 7006 7339 7051
mp 7293 7319 7340
mp 7265 7291 7341
mp 7237 7263 7342
= 7135 4478
imp 1415 7344
imp 4477 7345
= 204 11
imp 1421 7347
imp 4482 7348
all 7349
spec 4493 96 4494
spec 7350 3164 7351
spec 7346 1220 7352
mp 3342 7353 3425
mp 1411 7354 1568
subst 7221 7235 4676 7343 7355
mp 7220 7234 7356
subst 7219 4677 2907 4771 7357
spec 193 206 254
subst 7216 7217 2907 7358 7359
mp 7194 7215 7360
mp 1930 7361 2623
subst 7189 4504 2907 4647 7362
subst 7189 2907 2885 7193 7363
mp 7186 7187 7364
intro 7365
mp 7150 7184 7366
= 2749 202
imp 7368 83
all 7369
imp 7370 83
= 4142 4949
imp 7372 83
all 7373
imp 7374 83
imp 4192 7375
imp 7371 7376
= 2761 402
imp 7378 83
all 7379
imp 7380 83
= 2766 7095
imp 7382 83
all 7383
imp 7384 83
imp 92 7385
imp 7381 7386
all 7387
spec 2789 111 2790
spec 7388 111 7389
spec 7377 96 7390
mp 229 7391 254
mp 236 7392 254
mp 7146 7367 7393
mp 7141 7142 7394
intro 7395
mp 7133 7134 7396
mp 229 254 7397
mp 230 7132 7398
mp 166 254 7399
intro 7400
mp 253 4988 7401
intro 7402
dne 7403
intro 7404
imp 252 83
imp 246 7406
mp 252 254 254
intro 7408
intro 7409
mp 7407 254 7410
intro 7411
dne 7412
mp 252 7405 7413
intro 7414
mp 246 254 254
intro 7416
intro 7417
mp 7407 254 7418
intro 7419
dne 7420
mp 246 7415 7421
intro 7422
imp 239 83
imp 231 7424
mp 239 254 254
intro 7426
intro 7427
mp 7425 254 7428
intro 7429
dne 7430
mp 239 7423 7431
intro 7432
mp 231 254 254
intro 7434
intro 7435
mp 7425 254 7436
intro 7437
dne 7438
mp 231 7433 7439
intro 7440
intro 7441
intro 7442
gen 7443
gen 7444
gen 7445
gen 7446
gen 7447
intro 7448
* 402 8
+ 7450 203
* 202 8
+ 7452 111
+ 7451 7453
= 7454 0
* 204 0
+ 7456 206
* 7167 8
+ 7458 7135
= 7459 0
+ 70 206
* 96 8
+ 7462 7135
+ 7462 0
= 7463 7464
refl 7461
law 7466
subst 7465 206 8 254 7467
+ 64 7135
= 7459 7469
refl 7457
law 7471
subst 7470 204 20 254 7472
subst 7460 7461 213 7468 7473
* 0 203
* 0 202
+ 7476 2827
+ 7475 7477
= 0 7459
+ 7475 7476
+ 7480 2827
* 8 202
* 8 402
+ 7482 7483
+ 7484 0
+ 7483 0
+ 7482 7486
= 7485 7487
* 20 402
+ 7489 8
+ 7490 0
+ 7489 11
= 7491 7492
all 7493
spec 26 7475 254
spec 7494 7476 7495
spec 7488 2827 7496
+ 7480 206
+ 7484 7135
= 7499 7485
+ 0 203
= 232 7501
spec 18 111 254
spec 7502 96 7503
refl 7498
law 7505
subst 7500 206 2827 7504 7506
+ 0 7135
= 7459 7508
= 7458 0
* 2870 0
* 4259 8
= 7512 0
+ 210 208
+ 7452 7450
= 7515 0
+ 7475 208
+ 7482 7450
+ 7482 0
= 7518 7519
* 402 0
* 0 402
= 7521 7522
spec 66 202 254
spec 7523 0 7524
refl 7517
law 7526
subst 7520 208 7476 7525 7527
+ 0 7450
= 7515 7529
= 208 7476
spec 66 203 254
spec 7531 0 7532
refl 7514
law 7534
subst 7530 210 7475 7533 7535
subst 7516 7517 7480 7528 7536
* 4259 0
+ 208 7521
= 7538 7539
* 7095 0
+ 7521 59
= 7541 7542
all 7543
spec 80 203 254
spec 7544 202 7545
spec 7540 0 7546
subst 7513 7514 7480 7537 7547
= 7458 64
+ 0 402
= 4943 7550
spec 18 202 254
spec 7551 203 7552
refl 7456
law 7554
subst 7549 204 2870 7553 7555
subst 7510 7511 7480 7548 7556
subst 7509 7456 7480 7557 7472
subst 7460 7498 7481 7507 7558
subst 7460 7481 7478 7497 7559
subst 7479 7457 7478 7560 7472
+ 7476 111
+ 7475 96
+ 7562 7563
+ 7483 203
+ 7482 111
+ 7565 7566
= 7567 0
+ 7475 2827
+ 7476 7569
+ 7483 7519
= 7571 7487
* 20 423
+ 7573 11
+ 7573 0
+ 8 7575
= 7574 7576
all 7577
spec 37 7476 254
spec 7578 7475 7579
spec 7572 2827 7580
+ 111 7563
+ 7476 7582
+ 203 7566
+ 7483 7584
= 7585 7486
= 7584 0
+ 7475 206
+ 7482 7135
= 7589 7519
refl 7588
law 7591
subst 7590 206 2827 7504 7592
+ 203 7519
+ 7482 232
= 7594 7595
+ 202 11
+ 8 4188
= 7597 7598
all 7599
spec 37 111 254
spec 7600 7475 7601
spec 7596 96 7602
subst 7587 7588 7569 7593 7603
refl 7583
law 7605
subst 7586 7582 7569 7604 7606
+ 7565 0
+ 7483 232
= 7608 7609
+ 7573 8
+ 7611 0
= 7612 7574
all 7613
spec 26 7476 254
spec 7614 111 7615
spec 7610 7563 7616
subst 7568 7583 7570 7607 7617
subst 7568 7570 7478 7581 7618
+ 7562 211
+ 7565 7453
= 7621 7608
+ 0 111
= 7453 7623
refl 211
law 7625
subst 7624 210 7475 7533 7626
refl 7620
law 7628
subst 7622 211 7563 7627 7629
+ 0 7453
= 7454 7631
= 7451 7501
refl 209
law 7634
subst 7633 208 7476 7525 7635
refl 212
law 7637
subst 7632 209 7562 7636 7638
subst 7455 7620 7564 7630 7639
subst 7455 7564 7478 7619 7640
subst 7455 7478 7457 7561 7641
subst 7455 7457 213 7474 7642
intro 7643
intro 7644
gen 7645
gen 7646
gen 7647
gen 7648
gen 7649
gen 7650
gen 7651
mp 223 7449 7652
intro 7653
+ 350 8
= 0 7655
= 7655 0
spec 6 0 254
= 7655 16
refl 196
law 7660
subst 7659 195 1 1540 7661
subst 7657 5 0 7658 7662
subst 7656 196 0 7663 7661
subst 183 0 196 7664 254
intro 7665
gen 7666
gen 7667
gen 7668
mp 201 7654 7669
intro 7670
= 9 0
+ 0 54
spec 18 0 254
spec 17 54 7674
+ 8 54
= 0 7676
= 7676 0
s 2
s 1583
= 7680 147
refl 7679
law 7682
subst 7681 2 0 1859 7683
addS 0 1
law 7685
subst 7678 7679 147 7684 7686
refl 7673
law 7688
subst 7677 7673 147 7687 7689
subst 7672 7673 192 7675 7690
gen 7691
mp 194 7671 7692
intro 7693
= 206 0
+ 8 20
= 2835 28
refl 7696
law 7698
subst 7697 20 0 254 7699
+ 0 96
= 206 7701
refl 184
law 7703
subst 7702 96 8 254 7704
subst 7695 7696 11 7700 7705
intro 7706
intro 7707
gen 7708
gen 7709
gen 7710
gen 7711
mp 191 7694 7712
intro 7713
mp 255 257 254
mp 166 254 7715
intro 7716
dne 7717
intro 7718
gen 7719
gen 7720
mp 181 7714 7721
intro 7722
imp 2805 83
spec 169 0 254
spec 168 8 7725
imp 105 83
= 11 96
imp 7728 83
all 7729
imp 7730 83
imp 7727 7731
spec 160 8 254
spec 7732 0 7733
mp 154 7734 254
mp 158 7726 7735
spec 2795 0 2796
subst 2805 0 8 254 2807
mp 88 7737 7738
mp 92 254 7739
intro 7740
mp 7724 7736 7741
intro 7742
gen 7743
gen 7744
mp 177 7723 7745
intro 7746
= 240 20
imp 7748 83
all 7749
imp 7750 83
spec 152 0 254
mp 146 7752 254
spec 2746 0 254
+ 224 8
= 7755 0
= 0 96
= 0 117
refl 119
law 7759
subst 7758 119 20 254 7760
refl 20
law 7762
subst 7757 20 119 7761 7763
= 7755 112
refl 8
law 7766
subst 245 8 147 254 7767
+ 54 7701
+ 96 147
+ 111 9
= 0 7771
= 7771 0
+ 96 192
+ 54 8
+ 111 7775
= 7776 0
+ 54 97
+ 54 2754
= 7779 192
= 112 7623
spec 18 96 254
spec 7781 0 7782
refl 7778
law 7784
subst 7780 97 7701 7783 7785
+ 111 192
+ 54 112
= 7787 7788
+ 203 11
+ 8 232
= 7790 7791
all 7792
spec 37 96 254
spec 7793 54 7794
spec 7789 0 7795
subst 7777 7778 7769 7786 7796
= 7771 112
refl 7770
law 7799
subst 7798 147 192 7691 7800
subst 7773 7774 7769 7797 7801
subst 7772 7770 7769 7802 7800
+ 943 0
+ 1212 8
= 7805 0
+ 1212 0
= 7807 7788
+ 7775 0
+ 54 11
= 7809 7810
all 7811
spec 26 54 254
spec 7812 96 7813
spec 7808 0 7814
subst 7806 7778 7769 7786 7815
= 7755 16
+ 96 54
spec 7781 54 7782
+ 111 54
= 0 7820
= 7820 0
s 1509
s 3376
= 7824 147
refl 7823
law 7826
subst 7825 1509 96 1511 7827
addS 96 1
law 7829
subst 7822 7823 237 7828 7830
refl 7818
law 7832
subst 7821 7818 237 7831 7833
subst 982 7818 943 7819 7834
refl 240
law 7836
subst 7817 237 943 7835 7837
subst 7756 7804 7769 7816 7838
subst 7756 7769 7770 7803 7839
subst 7765 147 8 7768 7840
subst 7756 119 20 7764 7841
mp 7748 7754 7842
intro 7843
mp 2748 254 7844
intro 7845
gen 7846
mp 150 7753 7847
intro 7848
dne 7849
mp 7751 254 7850
intro 7851
= 96 97
subst 2805 0 1 254 2807
= 0 1509
refl 1811
law 7856
subst 7855 1811 20 1813 7857
subst 7853 1 0 7854 7858
subst 1196 28 8 254 7859
mp 40 254 7860
intro 7861
dne 7862
mp 7751 254 7863
intro 7864
mp 146 7852 7865
intro 7866
dne 7867
mp 7751 254 7868
intro 7869
gen 7870
mp 91 254 7871
intro 7872
dne 7873
intro 7874
intro 7875
gen 7876
gen 7877
mp 170 7747 7878
intro 7879
= 11 130
imp 7881 83
all 7882
imp 7883 83
imp 178 7884
all 7885
imp 160 7886
all 7887
imp 86 83
= 11 1
imp 7890 83
all 7891
imp 7892 83
imp 7889 7893
all 7894
ind 160
spec 86 0 254
mp 86 254 7897
intro 7898
dne 7899
intro 7900
gen 7901
mp 7895 7896 7902
= 28 237
imp 7904 83
all 7905
imp 7906 83
= 11 224
imp 7908 83
all 7909
imp 7910 83
spec 137 0 254
spec 136 20 7912
imp 6644 83
imp 7914 2823
spec 7915 0 254
= 225 9
imp 7917 83
all 7918
imp 7919 83
imp 6644 7920
spec 137 20 254
spec 7921 0 7922
mp 105 7923 254
subst 2700 147 8 7768 7924
mp 7751 254 7925
intro 7926
mp 7727 7916 7927
mp 7731 7913 7928
subst 7911 147 8 7768 7929
mp 7907 254 7930
intro 7931
gen 7932
mp 150 7753 7933
intro 7934
dne 7935
mp 7884 254 7936
intro 7937
= 11 237
imp 7939 83
all 7940
imp 7941 83
spec 86 9 254
subst 7942 1 0 7854 7943
mp 7884 254 7944
intro 7945
mp 146 7938 7946
intro 7947
dne 7948
intro 7949
gen 7950
intro 7951
gen 7952
mp 7888 7903 7953
mp 161 7880 7954
intro 7955
= 147 1
imp 7957 83
= 9 147
imp 7959 83
all 7960
imp 7961 83
imp 7958 7962
imp 152 7963
all 7964
imp 2612 83
= 1 147
imp 7967 83
all 7968
imp 7969 83
imp 7966 7970
ind 152
mp 2612 254 2618
intro 7973
dne 7974
intro 7975
mp 7971 7972 7976
= 147 147
spec 7960 0 254
refl 147
law 7980
mp 7978 7979 7981
intro 7982
intro 7983
intro 7984
gen 7985
mp 7965 7977 7986
mp 153 7956 7987
intro 7988
nz 0
law 7990
+ 8 147
= 7992 1583
+ 0 9
= 7994 2
= 9 1
imp 7995 7996
+ 0 130
= 7998 16
= 130 8
imp 7999 8000
all 8001
spec 49 147 254
spec 8002 1 8003
spec 7997 8 8004
+ 20 9
= 8006 0
+ 130 8
= 8008 0
= 0 1811
refl 1583
law 8011
subst 8010 1583 8 1585 8012
subst 8009 8 1583 8013 254
+ 54 16
= 0 8008
+ 1426 8
= 8017 0
+ 54 21
= 8019 192
= 28 45
spec 18 8 254
spec 8021 0 8022
refl 7810
law 8024
subst 8020 11 16 8023 8025
+ 1426 0
+ 54 28
= 8027 8028
spec 7812 8 7813
spec 8029 0 8030
subst 8018 7810 8015 8026 8031
= 8008 16
spec 8021 54 8022
+ 20 54
= 0 8035
= 8035 0
s 1811
= 8038 147
refl 7680
law 8040
subst 8039 1583 8 1585 8041
addS 8 1
law 8043
subst 8037 7680 9 8042 8044
refl 7676
law 8046
subst 8036 7676 9 8045 8047
subst 2801 7676 7775 8034 8048
refl 10
law 8050
subst 8033 9 7775 8049 8051
subst 8009 7809 8015 8032 8052
subst 8016 10 8015 8053 8051
+ 8 192
+ 20 7775
= 8056 0
+ 20 192
= 8058 8028
+ 96 11
+ 8 97
= 8060 8061
all 8062
spec 37 8 254
spec 8063 54 8064
spec 8059 0 8065
subst 8057 7810 8015 8026 8066
= 8006 28
refl 7992
law 8069
subst 8068 147 192 7691 8070
subst 8007 8055 8015 8067 8071
subst 8007 8015 10 8054 8072
subst 8007 10 1583 8014 8073
mp 7993 8005 8074
mp 7957 7991 8075
mp 83 254 8076
intro 8077
gen 8078
mp 141 254 8079
intro 8080
dne 8081
intro 8082
gen 8083
mp 144 7989 8084
intro 8085
= 240 130
imp 8087 83
all 8088
imp 8089 83
spec 8088 0 254
= 324 147
= 0 119
refl 28
law 8094
subst 8093 28 8 254 8095
subst 245 8 28 8096 7767
= 324 0
+ 54 45
s 28
s 119
= 0 8101
= 8101 0
+ 45 54
+ 8 96
+ 8105 54
= 8106 0
+ 0 1426
= 8055 7810
spec 37 0 254
spec 36 54 8110
spec 8109 20 8111
+ 0 8035
+ 8 7818
= 8114 11
= 97 7701
spec 18 20 254
spec 8116 54 8117
refl 8113
law 8119
subst 8115 8035 1426 8118 8120
+ 8105 0
= 8122 8061
spec 26 0 254
spec 25 20 8124
spec 8123 54 8125
subst 8107 8113 8108 8121 8126
subst 8107 8108 8099 8112 8127
s 45
= 0 8106
+ 45 1
s 8131
+ 8105 1
s 8133
= 8134 147
add0 45
law 8136
refl 8132
law 8138
subst 8135 8131 45 8137 8139
addS 45 1
law 8141
subst 8107 8132 8129 8140 8142
refl 8104
law 8144
subst 8130 8104 8129 8143 8145
= 8101 147
spec 8116 0 8117
refl 8100
law 8149
subst 8147 28 45 8148 8150
subst 8103 8129 8104 8146 8151
subst 8103 8104 8099 8128 8152
subst 8102 8100 8099 8153 8150
+ 943 8
= 8155 0
+ 54 119
= 8157 192
refl 8028
law 8159
subst 8158 28 45 8148 8160
= 7804 7778
spec 7812 20 7813
spec 8162 0 8163
subst 8156 8028 8099 8161 8164
= 324 16
= 0 7818
= 7818 0
= 7823 147
refl 8038
law 8170
subst 8169 1811 20 1813 8171
addS 20 1
law 8173
subst 8168 8038 130 8172 8174
refl 8035
law 8176
subst 8167 8035 130 8175 8177
subst 976 8035 1426 8118 8178
refl 131
law 8180
subst 8166 130 1426 8179 8181
subst 8098 8027 8099 8165 8182
subst 8098 8099 8100 8154 8183
subst 8092 28 8 8097 8184
mp 132 8091 8185
intro 8186
mp 8090 254 8187
intro 8188
gen 8189
mp 91 254 8190
intro 8191
dne 8192
intro 8193
gen 8194
gen 8195
mp 138 8086 8196
intro 8197
+ 6676 0
= 8199 117
imp 8200 83
all 8201
imp 8202 83
+ 6694 0
= 8204 6676
imp 8205 83
all 8206
imp 8207 83
+ 6676 11
= 8209 117
spec 8206 11 254
+ 6694 21
= 8212 7701
= 0 203
= 0 4909
refl 2767
law 8216
subst 8215 2767 111 254 8217
refl 111
law 8219
subst 8214 111 2767 8218 8220
+ 4909 0
= 8212 8222
= 0 2754
refl 97
law 8225
subst 8224 97 20 254 8226
subst 7757 20 97 8227 7763
= 8212 0
+ 8 5597
+ 0 8230
+ 2767 97
+ 4909 2754
= 0 8233
= 8233 0
+ 8 203
+ 8236 7701
+ 20 202
+ 8 111
+ 8238 8239
= 8240 0
+ 0 5597
+ 8 8242
spec 8063 0 8064
spec 35 5597 8244
+ 203 7701
+ 8 8246
+ 202 8239
+ 20 8248
= 8249 28
= 8248 0
+ 0 6676
+ 8 6694
= 8253 11
+ 0 202
= 4188 8255
spec 18 203 254
spec 8256 96 8257
refl 8252
law 8259
subst 8254 6676 5597 8258 8260
+ 402 11
+ 8 4943
= 8262 8263
all 8264
spec 37 203 254
spec 8265 0 8266
spec 7599 96 8267
subst 8251 8252 8242 8261 8268
refl 8247
law 8270
subst 8250 8246 8242 8269 8271
+ 8238 0
+ 20 4188
= 8273 8274
+ 119 0
= 8276 8060
all 8277
spec 26 8 254
spec 8278 203 8279
spec 8275 7701 8280
subst 8241 8247 8243 8272 8281
subst 8241 8243 8231 8245 8282
+ 8236 97
+ 8238 2754
= 8285 8273
refl 8284
law 8287
subst 8286 97 7701 7783 8288
+ 0 2754
= 8233 8290
spec 8256 8 8257
refl 8232
law 8293
subst 8291 2767 8236 8292 8294
subst 8235 8284 8237 8289 8295
subst 8235 8237 8231 8283 8296
subst 8234 8232 8231 8297 8294
+ 5597 16
+ 5616 7696
= 8300 0
+ 0 8236
+ 96 8302
+ 8 8238
+ 111 8304
= 8305 0
+ 96 8236
+ 0 8307
+ 111 8238
+ 8 8309
= 8310 11
+ 111 28
+ 20 112
= 8312 8313
spec 7793 8 7794
spec 8314 203 8315
refl 8308
law 8317
subst 8311 8307 8230 8316 8318
+ 111 11
+ 8 112
= 8320 8321
spec 7793 0 7794
spec 8322 8236 8323
subst 8306 8308 8231 8319 8324
+ 203 16
+ 96 8326
+ 202 7696
+ 111 8328
= 8329 112
= 8328 0
+ 0 2767
+ 8 4909
= 8333 11
refl 8332
law 8335
subst 8334 2767 8236 8292 8336
spec 7599 8 8267
subst 8331 8332 8302 8337 8338
refl 8327
law 8340
subst 8330 8326 8302 8339 8341
+ 5616 0
+ 111 4188
= 8343 8344
+ 2767 0
= 8346 7790
all 8347
spec 26 96 254
spec 8348 203 8349
spec 8345 16 8350
subst 8301 8327 8303 8342 8351
subst 8301 8303 8231 8325 8352
+ 5597 11
+ 5616 21
= 8355 8343
refl 8354
law 8357
subst 8356 11 16 8023 8358
+ 0 21
= 8212 8360
refl 8209
law 8362
subst 8361 6676 5597 8258 8363
subst 8229 8354 8299 8359 8364
subst 8229 8299 8231 8353 8365
subst 8229 8231 8232 8298 8366
subst 8223 97 20 8228 8367
subst 8213 2767 111 8221 8368
mp 8210 8211 8369
intro 8370
mp 8208 254 8371
intro 8372
gen 8373
mp 100 254 8374
intro 8375
dne 8376
mp 8203 254 8377
intro 8378
gen 8379
mp 115 254 8380
intro 8381
dne 8382
intro 8383
intro 8384
gen 8385
gen 8386
gen 8387
gen 8388
mp 129 8198 8389
intro 8390
= 112 20
imp 8392 83
all 8393
imp 8394 83
= 8320 20
spec 248 11 254
+ 203 21
= 8398 0
= 8398 16
= 0 111
= 0 2568
refl 2754
law 8403
subst 8402 2754 96 254 8404
refl 96
law 8406
subst 8401 96 2754 8405 8407
+ 0 8239
+ 2754 0
+ 2568 8
= 0 8411
= 8411 0
+ 8239 0
+ 20 203
+ 8415 8
= 8416 0
+ 8 7623
spec 35 111 8244
+ 20 2767
= 8420 28
spec 7502 0 7503
refl 8321
law 8423
subst 8421 112 7623 8422 8424
+ 8415 0
+ 20 232
= 8426 8427
spec 8278 111 8279
spec 8428 0 8429
subst 8417 8321 8418 8425 8430
subst 8417 8418 8409 8419 8431
= 8411 16
spec 7502 8 7503
refl 8410
law 8435
subst 8433 2754 8239 8434 8436
subst 8413 8414 8409 8432 8437
subst 8412 8410 8409 8438 8436
+ 111 16
+ 203 7696
= 8441 0
+ 8 2568
= 8443 11
refl 8290
law 8445
subst 8444 2754 8239 8434 8446
spec 7600 0 7601
spec 7792 8 8448
subst 8442 8290 8409 8447 8449
= 8398 232
refl 8320
law 8452
subst 8451 11 16 8023 8453
subst 8399 8440 8409 8450 8454
subst 8399 8409 8410 8439 8455
subst 8400 2754 96 8408 8456
subst 8399 97 20 8228 8457
mp 8396 8397 8458
intro 8459
mp 250 254 8460
intro 8461
gen 8462
mp 100 254 8463
intro 8464
dne 8465
mp 8395 254 8466
intro 8467
gen 8468
mp 100 254 8469
intro 8470
dne 8471
intro 8472
intro 8473
gen 8474
gen 8475
gen 8476
mp 110 8391 8477
intro 8478
= 1583 0
spec 90 1 254
= 1811 0
subst 8482 8 0 254 1585
mp 8480 8481 8483
intro 8484
intro 8485
gen 8486
gen 8487
mp 95 8479 8488
intro 8489
spec 84 0 254
mp 6 8491 7658
intro 8492
gen 8493
mp 87 8490 8494
intro 8495
* 184 8
= 8497 0
* 0 21
* 8 184
= 8500 0
* 0 20
+ 8502 64
* 8 96
* 8 20
+ 8504 8505
= 8506 0
+ 70 64
+ 7462 8505
= 8509 7464
spec 66 0 254
spec 65 8 8511
refl 8508
law 8513
subst 8510 64 59 8512 8514
+ 0 8505
= 8506 8516
spec 65 20 8511
refl 8503
law 8519
subst 8517 8502 70 8518 8520
subst 8507 8508 77 8515 8521
* 8 97
+ 8504 59
= 8523 8524
spec 74 0 254
spec 73 20 8526
spec 8525 8 8527
subst 8501 8503 77 8522 8528
* 184 0
* 0 184
= 8530 8531
spec 66 21 254
spec 8532 0 8533
subst 8498 8499 77 8529 8534
gen 8535
gen 8536
gen 8537
mp 81 8496 8538
intro 8539
* 20 7992
* 20 147
+ 69 8542
= 8541 8543
imp 72 8544
all 8545
* 8 2
* 8 1
+ 59 8548
= 8547 8549
ind 72
* 20 1583
= 8552 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 8556 8557
* 20 1
= 0 8559
mul0 8
law 8561
refl 8548
law 8563
subst 8560 8548 1 8562 8564
refl 8555
law 8566
subst 8558 1 8548 8565 8567
= 0 8556
add0 59
law 8570
subst 8569 8555 59 8571 8567
subst 8554 8555 8549 8568 8572
= 8552 70
refl 8547
law 8575
subst 8574 2 0 1859 8576
subst 8553 59 8549 8573 8577
mp 8550 8551 8578
* 96 8006
= 8580 0
* 20 12
s 21
* 96 8583
= 8584 0
+ 68 20
* 96 21
+ 8587 96
= 8588 0
+ 71 20
* 96 20
+ 8591 7462
+ 8592 96
= 8593 0
+ 70 20
+ 69 8595
+ 7462 96
+ 8591 8597
+ 8591 0
= 8598 8599
* 96 9
= 0 8601
mulS 20 0
law 8603
refl 8542
law 8605
subst 8602 8542 8595 8604 8606
refl 8596
law 8608
subst 8600 8595 8542 8607 8609
+ 8592 0
+ 8591 7464
= 8611 8612
* 111 96
+ 8614 8
+ 8615 0
+ 8614 11
= 8616 8617
all 8618
spec 26 69 254
spec 8619 70 8620
spec 8613 20 8621
subst 8594 8596 8543 8610 8622
= 8588 7701
refl 8586
law 8625
subst 8624 68 71 254 8626
subst 8589 8590 8543 8623 8627
mulS 20 11
law 8629
subst 8585 8586 8543 8628 8630
* 96 0
= 8580 8632
addS 8 0
law 8634
refl 8541
law 8636
subst 8633 7992 12 8635 8637
subst 8581 8582 8543 8631 8638
intro 8639
gen 8640
mp 8546 8579 8641
gen 8642
gen 8643
mp 75 8540 8644
intro 8645
* 8 147
* 147 8
= 8647 8648
imp 65 8649
all 8650
* 0 1
= 8652 51
ind 65
= 8548 0
= 0 349
refl 51
law 8657
subst 8656 51 1 1562 8658
mul0 0
law 8660
subst 8655 1 51 8659 8661
mp 8653 8654 8662
* 20 9
= 8664 0
+ 59 8
+ 69 20
= 8667 0
+ 64 8
* 9 20
= 0 8670
spec 62 0 254
spec 61 8 8672
refl 8648
law 8674
subst 8671 8648 8669 8673 8675
= 8667 45
refl 8666
law 8678
subst 8677 59 64 254 8679
subst 8668 8669 8648 8676 8680
mulS 8 0
law 8682
subst 8665 8666 8648 8681 8683
intro 8684
gen 8685
mp 8651 8663 8686
gen 8687
mp 67 8646 8688
intro 8689
* 9 147
+ 8647 147
= 8691 8692
imp 61 8693
all 8694
* 147 1
+ 8652 1
= 8696 8697
ind 61
* 9 1
= 8700 0
+ 8548 1
= 0 8702
add0 8652
law 8704
refl 8697
law 8706
subst 8703 8697 8652 8705 8707
= 0 8548
refl 8652
law 8710
subst 8709 8652 1 8661 8711
subst 1934 8652 8697 8708 8712
mul0 147
law 8714
subst 8701 1 8697 8713 8715
mp 8698 8699 8716
* 130 9
= 8718 0
+ 58 9
* 130 8
+ 8721 130
= 8722 0
+ 60 9
+ 69 8
+ 8725 130
= 8726 0
+ 60 8
s 8728
+ 8725 20
s 8730
= 8731 0
+ 8666 0
s 8733
+ 8667 8
s 8735
= 8736 0
+ 8666 147
+ 8667 9
= 8739 7994
= 0 8664
refl 8647
law 8742
subst 8741 8647 8666 8683 8743
refl 8738
law 8745
subst 8740 8666 8647 8744 8746
= 0 8739
addS 8666 0
law 8749
subst 8748 8738 8734 8750 8746
subst 8737 8738 8692 8747 8751
= 8731 147
+ 8725 0
+ 8557 8
= 8754 8755
+ 8591 8
+ 8757 0
+ 8599 8
= 8758 8759
all 8760
spec 32 59 254
spec 8761 0 8762
spec 8756 8 8763
refl 8729
law 8765
subst 8753 8728 8733 8764 8766
subst 8732 8734 8692 8752 8767
addS 60 8
law 8769
subst 8727 8729 8692 8768 8770
= 8722 7998
refl 8720
law 8773
subst 8772 58 60 254 8774
subst 8723 8724 8692 8771 8775
mulS 9 0
law 8777
subst 8719 8720 8692 8776 8778
intro 8779
gen 8780
mp 8695 8717 8781
gen 8782
mp 63 8690 8783
intro 8784
* 54 147
= 8786 147
imp 56 8787
all 8788
* 54 1
= 8790 1
ind 56
mul0 54
law 8793
mp 8791 8792 8794
* 54 9
= 8796 0
+ 336 54
= 8798 0
s 3310
+ 336 1
s 8801
= 8802 0
s 55
s 336
= 8805 147
refl 8804
law 8807
subst 8806 55 0 254 8808
= 8802 147
add0 55
law 8811
refl 8800
law 8813
subst 8810 3310 55 8812 8814
subst 8803 8804 147 8809 8815
addS 55 1
law 8817
subst 8799 8800 147 8816 8818
mulS 54 0
law 8820
subst 8797 3102 147 8819 8821
intro 8822
gen 8823
mp 8789 8795 8824
mp 57 8785 8825
intro 8826
* 1 147
= 8828 1
imp 52 8829
all 8830
* 1 1
= 8832 1
ind 52
mul0 1
law 8835
mp 8833 8834 8836
* 1 9
= 8838 0
+ 349 1
= 8840 0
add0 51
law 8842
subst 8841 51 1 254 8843
mulS 1 0
law 8845
subst 8839 636 1 8844 8846
intro 8847
gen 8848
mp 8831 8837 8849
mp 53 8827 8850
intro 8851
= 97 28
= 96 20
imp 8853 8854
= 112 11
imp 8856 2561
all 8857
spec 43 20 254
spec 8858 8 8859
spec 8855 0 8860
= 119 0
= 8105 0
spec 17 8 7674
subst 8863 16 11 8864 254
subst 8862 45 11 8865 8148
mp 39 8861 8866
intro 8867
gen 8868
gen 8869
gen 8870
mp 50 8852 8871
intro 8872
+ 20 147
= 8874 7992
imp 8875 40
imp 41 8876
all 8877
= 1583 2
imp 8879 88
ind 41
subst 8482 2 0 1859 254
subst 183 1583 0 8882 8013
intro 8883
mp 8880 8881 8884
= 8100 12
inj 28 11
law 8887
+ 96 9
= 8889 0
subst 8890 7992 12 8635 254
= 0 8889
addS 20 0
law 8893
refl 8874
law 8895
subst 8892 8874 8100 8894 8896
subst 8103 8874 12 8891 8897
mp 8886 8888 8898
mp 39 254 8899
intro 8900
intro 8901
gen 8902
mp 8878 8885 8903
gen 8904
gen 8905
mp 44 8873 8906
intro 8907
+ 96 21
= 8909 0
+ 184 8
= 8911 0
+ 7696 0
+ 20 97
= 4997 8914
spec 8278 20 8279
spec 8915 0 8916
= 8911 16
spec 8116 8 8117
refl 22
law 8920
subst 8918 21 7696 8919 8921
subst 8912 8913 34 8917 8922
= 0 8911
+ 184 0
+ 96 28
= 8925 8926
= 8410 8320
all 8928
spec 26 20 254
spec 8929 8 8930
spec 8927 0 8931
subst 8924 22 23 8932 8921
subst 8910 22 34 8923 8933
gen 8934
gen 8935
gen 8936
mp 38 8908 8937
intro 8938
+ 20 16
+ 119 20
= 0 8941
spec 8929 0 8930
spec 8277 8 8943
refl 29
law 8945
subst 8942 29 8940 8944 8946
= 8909 97
refl 23
law 8949
subst 8948 11 16 8023 8950
subst 8910 8940 29 8947 8951
subst 8912 23 29 8952 8932
gen 8953
gen 8954
gen 8955
mp 33 8939 8956
intro 8957
+ 21 147
+ 20 7992
= 8959 8960
imp 24 8961
all 8962
+ 11 1
+ 8 2
= 8964 8965
ind 24
+ 21 1
= 8968 0
= 21 28
= 0 1583
refl 2
law 8972
subst 8971 2 0 1859 8973
refl 11
law 8975
subst 8970 0 2 8974 8976
add0 11
law 8978
subst 8969 11 8965 8977 8979
mp 8966 8967 8980
+ 184 9
= 8982 0
s 22
s 8911
= 8985 0
s 23
s 8909
= 8988 0
+ 20 12
+ 96 8583
= 8991 97
= 0 8006
subst 8993 7992 12 8635 8070
refl 8990
law 8995
subst 8992 12 7992 8994 8996
= 0 8991
addS 20 11
law 8999
subst 8998 8990 8987 9000 8996
subst 8989 8990 8960 8997 9001
= 8985 147
refl 8984
law 9004
subst 9003 22 23 254 9005
subst 8986 8987 8960 9002 9006
addS 21 0
law 9008
subst 8983 8984 8960 9007 9009
intro 9010
gen 9011
mp 8963 8981 9012
gen 9013
gen 9014
mp 27 8958 9015
intro 9016
+ 147 8
= 7992 9018
imp 17 9019
all 9020
= 2 5
ind 17
= 0 1577
refl 5
law 9025
subst 9024 5 0 7658 9026
subst 8480 0 5 9027 1859
mp 9022 9023 9028
= 8583 0
s 16
+ 9 20
= 0 9032
spec 14 0 254
spec 13 8 9034
refl 9018
law 9036
subst 9033 9018 9031 9035 9037
= 8583 147
refl 12
law 9040
subst 9039 11 16 254 9041
subst 9030 9031 9018 9038 9042
subst 8007 12 9018 9043 8635
intro 9044
gen 9045
mp 9021 9029 9046
gen 9047
mp 19 9017 9048
intro 9049
+ 9 147
s 7992
= 9051 9052
imp 13 9053
all 9054
+ 147 1
= 9056 7679
ind 13
+ 9 1
= 9059 0
subst 7959 0 2 8974 7981
add0 147
law 9062
subst 9060 147 7679 9061 9063
mp 9057 9058 9064
+ 130 9
= 9066 0
s 10
s 8008
= 9069 0
s 12
s 8583
= 9072 147
refl 9071
law 9074
subst 9073 12 7992 8994 9075
= 9069 147
refl 9068
law 9078
subst 9077 10 12 254 9079
subst 9070 9071 9052 9076 9080
addS 9 0
law 9082
subst 9067 9068 9052 9081 9083
intro 9084
gen 9085
mp 9055 9065 9086
gen 9087
mp 15 9050 9088
intro 9089
+ 1 147
= 9091 147
imp 6 9092
all 9093
ind 6
mp 634 9095 1517
+ 1 9
= 9097 0
s 5
s 1577
= 9100 147
refl 9099
law 9102
subst 9101 5 0 254 9103
addS 1 0
law 9105
subst 9098 9099 147 9104 9106
intro 9107
gen 9108
mp 9094 9096 9109
mp 7 9090 9110
intro 9111
gen 1859
mp 4 9112 9113"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (n4 = n2)) → ((((∀ n5 : Nat, (((n0 + n5) = n2) → False)) → False) → (n4 = (Nat.succ n2))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n3 = n1)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = (Nat.succ n1)))) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (n4 = n2)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n2)) → (n4 = (Nat.succ n2)))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))) :=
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
