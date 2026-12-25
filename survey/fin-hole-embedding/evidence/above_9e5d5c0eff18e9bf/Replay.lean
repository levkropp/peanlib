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
= 2 0
imp 24 6
imp 23 25
all 26
all 27
all 28"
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
imp 227 83
hyp
+ 184 8
s 234
+ 235 0
= 236 234
imp 237 83
all 238
imp 239 83
spec 143 22 233
+ 8 96
+ 242 130
+ 243 0
= 244 234
imp 245 83
all 246
imp 247 83
= 236 243
imp 249 83
all 250
imp 251 83
+ 206 20
s 253
+ 254 0
+ 20 111
s 96
+ 256 257
= 255 258
imp 259 83
all 260
imp 261 83
+ 258 0
= 263 8
imp 264 83
all 265
imp 266 83
= 255 8
imp 268 83
all 269
imp 270 83
imp 267 271
imp 262 272
+ 203 111
+ 274 96
s 275
+ 276 0
= 277 20
imp 278 83
all 279
imp 280 83
= 277 8
imp 282 83
all 283
imp 284 83
imp 92 285
imp 281 286
all 287
+ 45 9
s 22
spec 109 290 233
spec 288 289 291
spec 273 22 292
+ 290 1
= 294 289
spec 250 1 233
+ 235 1
= 297 0
* 54 8
* 54 20
+ 300 54
+ 299 301
+ 55 302
= 0 243
= 243 0
* 1 8
+ 300 1
+ 306 307
+ 55 308
+ 195 54
+ 299 310
+ 51 311
+ 309 312
+ 308 311
= 314 302
+ 54 1
= 316 54
* 54 96
+ 318 1
+ 195 319
* 1 96
+ 321 54
+ 300 322
+ 320 323
+ 318 54
+ 300 325
= 324 326
+ 55 320
+ 51 323
+ 328 329
+ 55 326
= 330 331
imp 327 332
imp 317 333
* 54 111
+ 335 1
+ 321 336
* 1 111
+ 338 54
+ 318 339
+ 337 340
= 341 8
+ 55 337
+ 51 340
+ 343 344
+ 55 8
= 345 346
imp 342 347
imp 317 348
all 349
= 316 20
* 54 203
+ 352 1
+ 338 353
* 1 203
+ 355 54
+ 335 356
+ 354 357
= 358 8
+ 55 354
+ 51 357
+ 360 361
= 362 213
imp 359 363
imp 351 364
all 365
all 366
* 54 202
+ 368 1
+ 355 369
+ 370 96
= 371 8
+ 55 370
+ 51 96
+ 373 374
= 375 213
imp 372 376
imp 351 377
all 378
all 379
all 380
+ 55 111
+ 382 374
= 383 213
imp 207 384
imp 351 385
all 386
all 387
all 388
all 389
+ 54 203
= 391 20
+ 382 211
= 393 213
imp 207 394
imp 392 395
all 396
all 397
all 398
all 399
all 400
spec 222 54 233
spec 401 1 402
spec 390 308 403
spec 381 311 404
spec 367 54 405
spec 350 302 406
spec 334 0 407
spec 3 54 233
mp 317 408 409
+ 307 310
= 411 301
+ 1 54
= 413 54
+ 319 322
= 415 325
+ 51 319
+ 55 322
+ 417 418
+ 55 325
= 419 420
imp 416 421
imp 414 422
+ 336 339
= 424 8
+ 51 336
+ 55 339
+ 426 427
= 428 346
imp 425 429
imp 414 430
all 431
= 413 20
+ 353 356
= 434 8
+ 51 353
+ 55 356
+ 436 437
= 438 213
imp 435 439
imp 433 440
all 441
all 442
+ 369 96
= 444 8
+ 51 369
+ 55 96
+ 446 447
= 448 213
imp 445 449
imp 433 450
all 451
all 452
all 453
+ 51 111
+ 455 447
= 456 213
imp 207 457
imp 433 458
all 459
all 460
all 461
all 462
+ 1 203
= 464 20
+ 455 211
= 466 213
imp 207 467
imp 465 468
all 469
all 470
all 471
all 472
all 473
spec 222 1 233
spec 474 54 475
spec 463 307 476
spec 454 310 477
spec 443 54 478
spec 432 301 479
spec 423 8 480
spec 6 54 233
mp 414 481 482
+ 55 1
+ 51 54
+ 484 485
+ 55 54
= 486 487
imp 414 488
imp 317 489
= 413 8
= 486 346
imp 491 492
imp 317 493
all 494
= 486 213
imp 491 496
imp 351 497
all 498
all 499
+ 1 96
= 501 8
+ 484 374
= 503 213
imp 502 504
imp 351 505
all 506
all 507
all 508
spec 390 1 403
spec 509 54 510
spec 500 54 511
spec 495 54 512
spec 490 20 513
mp 317 514 409
mp 414 515 482
mp 412 483 516
mp 315 410 517
= 9 312
= 45 309
+ 299 320
= 242 521
= 130 0
+ 521 0
= 243 524
imp 523 525
imp 522 526
= 256 8
= 257 0
= 258 11
imp 529 530
imp 528 531
all 532
+ 96 203
= 534 8
+ 534 20
= 536 11
imp 183 537
imp 535 538
all 539
all 540
spec 190 45 233
spec 541 9 542
spec 533 309 543
spec 527 312 544
= 242 0
+ 195 1
+ 306 547
+ 55 548
+ 51 308
+ 549 550
+ 548 308
= 552 308
+ 321 1
+ 195 554
+ 555 320
= 556 320
+ 55 555
+ 51 320
+ 558 559
= 560 328
imp 557 561
imp 317 562
+ 338 1
+ 321 564
+ 565 337
= 566 8
+ 55 565
+ 51 337
+ 568 569
= 570 346
imp 567 571
imp 317 572
all 573
+ 355 1
+ 338 575
+ 576 354
= 577 8
+ 55 576
+ 51 354
+ 579 580
= 581 213
imp 578 582
imp 351 583
all 584
all 585
* 1 202
+ 587 1
+ 355 588
+ 589 96
= 590 8
+ 55 589
+ 592 374
= 593 213
imp 591 594
imp 351 595
all 596
all 597
all 598
spec 390 548 403
spec 599 308 600
spec 586 54 601
spec 574 308 602
spec 563 0 603
mp 317 604 409
+ 547 307
= 606 307
+ 1 1
= 608 1
+ 554 319
= 610 319
+ 51 554
+ 612 417
= 613 417
imp 611 614
imp 609 615
+ 564 336
= 617 8
+ 51 564
+ 619 426
+ 51 8
= 620 621
imp 618 622
imp 609 623
all 624
= 608 20
+ 575 353
= 627 8
+ 51 575
+ 629 436
= 630 213
imp 628 631
imp 626 632
all 633
all 634
+ 588 96
= 636 8
+ 51 588
+ 638 374
= 639 213
imp 637 640
imp 626 641
all 642
all 643
all 644
+ 455 374
= 646 213
imp 207 647
imp 626 648
all 649
all 650
all 651
all 652
spec 474 1 475
spec 653 547 654
spec 645 307 655
spec 635 1 656
spec 625 307 657
spec 616 8 658
spec 3 1 233
mp 609 659 660
+ 51 1
+ 662 484
= 663 484
imp 609 664
imp 414 665
= 608 8
= 663 346
imp 667 668
imp 414 669
all 670
= 663 213
imp 667 672
imp 433 673
all 674
all 675
+ 662 447
= 677 213
imp 502 678
imp 433 679
all 680
all 681
all 682
spec 463 1 476
spec 683 1 684
spec 676 54 685
spec 671 1 686
spec 666 20 687
mp 414 688 482
mp 609 689 660
mp 607 661 690
mp 553 605 691
= 20 550
= 0 549
+ 299 555
= 8 695
= 96 0
+ 695 0
= 242 698
imp 697 699
imp 696 700
= 111 0
= 256 11
imp 702 703
imp 40 704
all 705
spec 190 0 233
spec 189 20 707
spec 706 549 708
spec 701 550 709
= 0 695
= 695 0
add0 0
law 713
+ 0 548
+ 8 555
= 716 11
= 555 0
add0 1
law 719
+ 1 547
+ 1 554
= 722 5
= 554 0
= 554 2
spec 52 20 233
refl 547
law 727
subst 725 195 1 726 728
subst 724 608 1 720 729
refl 721
law 731
subst 723 547 1 730 732
+ 0 554
= 555 734
spec 52 8 233
refl 548
law 737
subst 735 306 1 736 738
subst 718 721 608 733 739
subst 718 608 1 720 740
refl 715
law 742
subst 717 548 1 741 743
+ 0 555
= 695 745
spec 56 0 233
refl 549
law 748
subst 746 55 0 747 749
subst 712 715 2 744 750
subst 712 2 0 714 751
subst 711 549 0 752 749
mp 694 710 753
+ 306 320
= 0 755
= 755 0
+ 1 20
spec 6 20 233
+ 1 308
+ 1 320
= 761 5
= 320 0
+ 1 307
+ 1 319
= 765 5
= 319 0
+ 20 1
add0 20
law 769
= 319 2
spec 56 20 233
refl 307
law 773
subst 771 300 20 772 774
subst 767 768 20 770 775
refl 764
law 777
subst 766 307 20 776 778
+ 0 319
= 320 780
refl 308
law 782
subst 781 306 1 736 783
subst 763 764 758 779 784
subst 763 758 20 759 785
refl 760
law 787
subst 762 308 20 786 788
+ 0 320
= 755 790
spec 52 0 233
refl 550
law 793
subst 791 51 1 792 794
subst 757 760 758 789 795
subst 757 758 20 759 796
subst 756 550 20 797 794
mp 693 754 798
subst 546 551 309 692 799
mp 520 545 800
+ 54 8
+ 54 20
= 803 0
+ 306 310
+ 51 805
+ 299 547
+ 51 807
+ 806 808
+ 805 807
= 810 311
+ 195 322
+ 300 554
+ 812 813
= 814 323
+ 51 812
+ 51 813
+ 816 817
= 818 329
imp 815 819
imp 609 820
+ 321 339
+ 318 564
+ 822 823
= 824 8
+ 51 822
+ 51 823
+ 826 827
= 828 621
imp 825 829
imp 609 830
all 831
+ 338 356
+ 335 575
+ 833 834
= 835 8
+ 51 833
+ 51 834
+ 837 838
= 839 213
imp 836 840
imp 626 841
all 842
all 843
+ 587 54
+ 355 845
+ 846 96
= 847 8
+ 51 846
+ 849 374
= 850 213
imp 848 851
imp 626 852
all 853
all 854
all 855
spec 653 805 654
spec 856 807 857
spec 844 1 858
spec 832 311 859
spec 821 0 860
mp 609 861 660
+ 310 547
= 863 310
+ 322 554
= 865 322
+ 51 322
+ 55 554
+ 867 868
= 869 418
imp 866 870
imp 414 871
+ 339 564
= 873 8
+ 51 339
+ 55 564
+ 875 876
= 877 346
imp 874 878
imp 414 879
all 880
+ 356 575
= 882 8
+ 51 356
+ 55 575
+ 884 885
= 886 213
imp 883 887
imp 433 888
all 889
all 890
+ 845 96
= 892 8
+ 51 845
+ 894 447
= 895 213
imp 893 896
imp 433 897
all 898
all 899
all 900
spec 463 310 476
spec 901 547 902
spec 891 54 903
spec 881 310 904
spec 872 8 905
mp 414 906 482
+ 485 662
= 908 485
imp 317 909
imp 609 910
= 316 8
= 908 621
imp 912 913
imp 609 914
all 915
= 908 213
imp 912 917
imp 626 918
all 919
all 920
+ 54 96
= 922 8
+ 485 374
= 924 213
imp 923 925
imp 626 926
all 927
all 928
all 929
spec 653 54 654
spec 930 1 931
spec 921 1 932
spec 916 54 933
spec 911 20 934
mp 609 935 660
mp 317 936 409
mp 864 907 937
mp 811 862 938
= 8 808
= 54 806
+ 306 812
= 54 942
+ 942 0
= 803 944
imp 183 945
imp 943 946
= 54 8
= 922 11
imp 697 949
imp 948 950
all 951
= 803 11
imp 183 953
imp 948 954
all 955
all 956
spec 190 54 233
spec 957 8 958
spec 952 806 959
spec 947 808 960
= 54 805
= 54 0
+ 306 0
= 54 964
imp 963 965
spec 200 0 233
spec 199 54 967
spec 966 805 968
= 54 310
= 54 196
imp 963 971
+ 321 0
= 8 973
imp 88 974
all 975
spec 200 8 233
spec 976 54 977
spec 972 310 978
= 54 54
= 54 973
imp 963 981
+ 338 0
= 8 983
imp 88 984
all 985
spec 200 20 233
spec 986 54 987
spec 982 54 988
refl 54
law 990
mp 980 989 991
mp 970 979 992
mp 962 969 993
mp 941 961 994
+ 306 813
= 0 996
= 996 0
+ 1 8
spec 6 8 233
+ 1 807
+ 1 813
= 1002 5
= 813 0
+ 8 1
add0 8
law 1006
+ 8 547
+ 20 554
= 1009 28
refl 1008
law 1011
subst 1010 547 1 730 1012
= 813 734
spec 56 8 233
refl 807
law 1016
subst 1014 299 8 1015 1017
subst 1004 1008 1005 1013 1018
subst 1004 1005 8 1007 1019
refl 1001
law 1021
subst 1003 807 8 1020 1022
+ 0 813
= 996 1024
refl 808
law 1026
subst 1025 51 1 792 1027
subst 998 1001 999 1023 1028
subst 998 999 8 1000 1029
subst 997 808 8 1030 1027
mp 940 995 1031
subst 804 809 312 939 1032
spec 193 8 233
subst 523 802 312 1033 1034
mp 519 801 1035
subst 305 313 303 518 1036
refl 289
law 1038
subst 304 289 303 1037 1039
+ 51 548
+ 303 1041
+ 302 548
= 1043 302
+ 326 555
= 1045 326
+ 51 555
+ 331 1047
= 1048 331
imp 1046 1049
imp 317 1050
+ 335 54
+ 318 1052
+ 1053 565
= 1054 8
+ 55 1053
+ 51 565
+ 1056 1057
= 1058 346
imp 1055 1059
imp 317 1060
all 1061
+ 352 54
+ 335 1063
+ 1064 576
= 1065 8
+ 55 1064
+ 51 576
+ 1067 1068
= 1069 213
imp 1066 1070
imp 351 1071
all 1072
all 1073
+ 368 54
+ 352 1075
+ 1076 96
= 1077 8
+ 55 1076
+ 1079 374
= 1080 213
imp 1078 1081
imp 351 1082
all 1083
all 1084
all 1085
spec 390 302 403
spec 1086 548 1087
spec 1074 54 1088
spec 1062 302 1089
spec 1051 0 1090
mp 317 1091 409
+ 301 547
= 1093 301
+ 325 554
= 1095 325
+ 420 612
= 1097 420
imp 1096 1098
imp 317 1099
+ 1052 564
= 1101 8
+ 55 1052
+ 1103 619
= 1104 346
imp 1102 1105
imp 317 1106
all 1107
+ 1063 575
= 1109 8
+ 55 1063
+ 1111 629
= 1112 213
imp 1110 1113
imp 351 1114
all 1115
all 1116
+ 1075 96
= 1118 8
+ 55 1075
+ 1120 374
= 1121 213
imp 1119 1122
imp 351 1123
all 1124
all 1125
all 1126
spec 390 301 403
spec 1127 547 1128
spec 1117 54 1129
spec 1108 301 1130
spec 1100 8 1131
mp 317 1132 409
+ 487 662
= 1134 487
imp 317 1135
imp 317 1136
= 1134 346
imp 912 1138
imp 317 1139
all 1140
= 1134 213
imp 912 1142
imp 351 1143
all 1144
all 1145
+ 487 374
= 1147 213
imp 923 1148
imp 351 1149
all 1150
all 1151
all 1152
spec 390 54 403
spec 1153 1 1154
spec 1146 54 1155
spec 1141 54 1156
spec 1137 20 1157
mp 317 1158 409
mp 317 1159 409
mp 1094 1133 1160
mp 1044 1092 1161
= 1 1041
= 290 303
+ 299 326
= 235 1165
= 1 0
+ 1165 0
= 297 1168
imp 1167 1169
imp 1166 1170
= 254 8
+ 254 1
= 1173 11
imp 1167 1174
imp 1172 1175
all 1176
= 276 8
+ 276 20
= 1179 11
imp 183 1180
imp 1178 1181
all 1182
all 1183
spec 190 290 233
spec 1184 1 1185
spec 1177 303 1186
spec 1171 1041 1187
= 235 0
+ 54 22
+ 54 234
= 1191 0
+ 299 307
+ 55 1193
+ 806 1194
+ 805 1193
= 1196 302
+ 300 319
+ 812 1198
= 1199 326
+ 55 1198
+ 816 1201
= 1202 331
imp 1200 1203
imp 414 1204
+ 318 336
+ 822 1206
= 1207 8
+ 55 1206
+ 826 1209
= 1210 346
imp 1208 1211
imp 414 1212
all 1213
+ 335 353
+ 833 1215
= 1216 8
+ 55 1215
+ 837 1218
= 1219 213
imp 1217 1220
imp 433 1221
all 1222
all 1223
+ 849 447
= 1225 213
imp 848 1226
imp 433 1227
all 1228
all 1229
all 1230
spec 463 805 476
spec 1231 1193 1232
spec 1224 54 1233
spec 1214 302 1234
spec 1205 0 1235
mp 414 1236 482
+ 310 307
= 1238 301
+ 322 319
= 1240 325
+ 55 319
+ 867 1242
= 1243 420
imp 1241 1244
imp 414 1245
+ 339 336
= 1247 8
+ 55 336
+ 875 1249
= 1250 346
imp 1248 1251
imp 414 1252
all 1253
+ 356 353
= 1255 8
+ 55 353
+ 884 1257
= 1258 213
imp 1256 1259
imp 433 1260
all 1261
all 1262
spec 901 307 902
spec 1263 54 1264
spec 1254 301 1265
spec 1246 8 1266
mp 414 1267 482
+ 485 484
= 1269 487
imp 317 1270
imp 414 1271
= 1269 346
imp 912 1273
imp 414 1274
all 1275
= 1269 213
imp 912 1277
imp 433 1278
all 1279
all 1280
+ 485 447
= 1282 213
imp 923 1283
imp 433 1284
all 1285
all 1286
all 1287
spec 463 54 476
spec 1288 1 1289
spec 1281 54 1290
spec 1276 54 1291
spec 1272 20 1292
mp 414 1293 482
mp 317 1294 409
mp 1239 1268 1295
mp 1197 1237 1296
= 22 1194
= 234 0
= 1191 944
imp 1299 1300
imp 943 1301
= 253 0
+ 54 253
= 1304 11
imp 1303 1305
imp 948 1306
all 1307
spec 957 22 958
spec 1308 806 1309
spec 1302 1194 1310
mp 941 1311 994
+ 51 1193
+ 1313 549
+ 1193 548
= 1315 1193
+ 1198 555
= 1317 1198
+ 51 1198
+ 1319 558
= 1320 1201
imp 1318 1321
imp 414 1322
+ 1206 565
= 1324 8
+ 51 1206
+ 1326 568
= 1327 346
imp 1325 1328
imp 414 1329
all 1330
+ 1215 576
= 1332 8
+ 51 1215
+ 1334 579
= 1335 213
imp 1333 1336
imp 433 1337
all 1338
all 1339
+ 352 369
+ 1341 96
= 1342 8
+ 51 1341
+ 1344 447
= 1345 213
imp 1343 1346
imp 433 1347
all 1348
all 1349
all 1350
spec 463 1193 476
spec 1351 548 1352
spec 1340 54 1353
spec 1331 1193 1354
spec 1323 0 1355
mp 414 1356 482
+ 307 547
= 1358 307
+ 319 554
= 1360 319
+ 1242 612
= 1362 1242
imp 1361 1363
imp 317 1364
+ 336 564
= 1366 8
+ 1249 619
= 1368 346
imp 1367 1369
imp 317 1370
all 1371
+ 353 575
= 1373 8
+ 1257 629
= 1375 213
imp 1374 1376
imp 351 1377
all 1378
all 1379
+ 55 369
+ 1381 374
= 1382 213
imp 445 1383
imp 351 1384
all 1385
all 1386
all 1387
spec 390 307 403
spec 1388 547 1389
spec 1380 54 1390
spec 1372 307 1391
spec 1365 8 1392
mp 317 1393 409
+ 484 662
= 1395 484
imp 609 1396
imp 317 1397
= 1395 346
imp 667 1399
imp 317 1400
all 1401
= 1395 213
imp 667 1403
imp 351 1404
all 1405
all 1406
spec 509 1 510
spec 1407 54 1408
spec 1402 1 1409
spec 1398 20 1410
mp 317 1411 409
mp 609 1412 660
mp 1359 1394 1413
mp 1316 1357 1414
= 21 1313
+ 306 1198
= 184 1417
+ 1417 0
= 234 1419
imp 88 1420
imp 1418 1421
= 253 11
imp 183 1423
imp 207 1424
all 1425
= 274 8
+ 274 20
= 1428 11
imp 183 1429
imp 1427 1430
all 1431
all 1432
spec 190 21 233
spec 1433 0 1434
spec 1426 1313 1435
spec 1422 549 1436
= 184 0
+ 550 808
+ 308 807
= 1440 1193
+ 320 813
= 1442 1198
+ 559 817
= 1444 1319
imp 1443 1445
imp 609 1446
+ 337 823
= 1448 8
+ 569 827
= 1450 621
imp 1449 1451
imp 609 1452
all 1453
+ 354 834
= 1455 8
+ 580 838
= 1457 213
imp 1456 1458
imp 626 1459
all 1460
all 1461
+ 51 370
+ 1463 374
= 1464 213
imp 372 1465
imp 626 1466
all 1467
all 1468
all 1469
spec 653 308 654
spec 1470 807 1471
spec 1462 1 1472
spec 1454 1193 1473
spec 1447 0 1474
mp 609 1475 660
+ 417 868
= 1477 1242
imp 1361 1478
imp 414 1479
+ 426 876
= 1481 346
imp 1367 1482
imp 414 1483
all 1484
+ 436 885
= 1486 213
imp 1374 1487
imp 433 1488
all 1489
all 1490
spec 454 547 477
spec 1491 54 1492
spec 1485 307 1493
spec 1480 8 1494
mp 414 1495 482
mp 1359 1496 1413
mp 1441 1476 1497
= 96 755
+ 755 0
= 184 1500
imp 183 1501
imp 1499 1502
= 111 8
= 206 11
imp 697 1505
imp 1504 1506
all 1507
= 203 8
+ 203 20
= 1510 11
imp 183 1511
imp 1509 1512
all 1513
all 1514
spec 190 20 233
spec 1515 8 1516
spec 1508 550 1517
spec 1503 808 1518
mp 693 1519 798
mp 940 1520 1031
subst 1438 1439 1313 1498 1521
mp 1416 1437 1522
mp 694 1523 753
subst 1299 1314 1194 1415 1524
mp 1298 1312 1525
subst 1192 1195 303 1297 1526
spec 193 22 233
subst 1189 1190 303 1527 1528
mp 1164 1188 1529
= 1 548
= 1 964
imp 1167 1532
spec 199 1 967
spec 1533 548 1534
= 1 547
= 1 196
imp 1167 1537
spec 976 1 977
spec 1538 547 1539
= 1 1
= 1 973
imp 1167 1542
spec 986 1 987
spec 1543 1 1544
refl 1
law 1546
mp 1541 1545 1547
mp 1536 1540 1548
mp 1531 1535 1549
mp 1163 1530 1550
subst 298 1042 303 1162 1551
subst 298 303 289 1040 1552
mp 295 296 1553
intro 1554
mp 252 293 1555
+ 242 0
= 1557 184
imp 1558 83
all 1559
imp 1560 83
+ 256 0
= 1562 206
imp 1563 83
all 1564
imp 1565 83
+ 257 0
= 1567 8
imp 1568 83
all 1569
imp 1570 83
+ 206 8
= 263 1572
imp 1573 83
all 1574
imp 1575 83
imp 1571 1576
imp 1566 1577
+ 534 0
= 1579 274
imp 1580 83
all 1581
imp 1582 83
+ 536 0
+ 274 8
= 1584 1585
imp 1586 83
all 1587
imp 1588 83
imp 92 1589
imp 1583 1590
all 1591
+ 111 202
+ 1593 0
= 1594 96
imp 1595 83
all 1596
imp 1597 83
+ 1593 20
+ 1599 0
= 1600 119
imp 1601 83
all 1602
imp 1603 83
imp 92 1604
imp 1598 1605
all 1606
all 1607
spec 128 45 233
spec 1608 21 1609
spec 1592 9 1610
spec 1578 0 1611
= 11 96
imp 1613 83
all 1614
imp 1615 83
= 28 111
imp 1617 83
all 1618
imp 1619 83
= 112 8
imp 1621 83
all 1622
imp 1623 83
+ 111 8
= 1562 1625
imp 1626 83
all 1627
imp 1628 83
imp 1624 1629
imp 1620 1630
= 97 203
imp 1632 83
all 1633
imp 1634 83
+ 184 0
+ 203 8
= 1636 1637
imp 1638 83
all 1639
imp 1640 83
imp 92 1641
imp 1635 1642
all 1643
spec 128 0 233
spec 127 20 1645
spec 1644 20 1646
spec 1631 8 1647
= 0 20
spec 94 0 233
spec 93 20 1650
mp 1649 1651 233
mp 1616 1648 1652
mp 101 1653 233
mp 1561 1612 1654
= 9 0
imp 523 1571
spec 94 9 233
spec 1657 0 1658
refl 0
law 1660
subst 228 0 9 233 1661
mp 1656 1659 1662
mp 166 1655 1663
mp 248 1556 1664
mp 240 241 1665
intro 1666
imp 1571 83
imp 1668 1616
spec 180 8 233
spec 1669 20 1670
+ 20 96
s 1672
+ 1673 0
= 1674 1672
imp 1675 83
all 1676
imp 1677 83
+ 8 20
spec 143 1679 233
+ 96 130
+ 1681 0
= 1682 1672
imp 1683 83
all 1684
imp 1685 83
= 1674 1681
imp 1687 83
all 1688
imp 1689 83
+ 96 111
s 1691
+ 1692 0
+ 111 257
= 1693 1694
imp 1695 83
all 1696
imp 1697 83
+ 1694 0
= 1699 8
imp 1700 83
all 1701
imp 1702 83
= 1693 8
imp 1704 83
all 1705
imp 1706 83
imp 1703 1707
imp 1698 1708
+ 111 203
s 1710
+ 1711 0
= 1712 20
imp 1713 83
all 1714
imp 1715 83
= 1712 8
imp 1717 83
all 1718
imp 1719 83
imp 92 1720
imp 1716 1721
all 1722
+ 20 9
s 1679
spec 109 1725 233
spec 1723 1724 1726
spec 1709 1679 1727
+ 1725 1
= 1729 1724
spec 1688 1 233
+ 1673 1
= 1732 0
+ 51 302
= 0 1681
= 1681 0
+ 550 312
+ 559 329
+ 51 326
= 1738 1739
imp 327 1740
imp 609 1741
+ 569 344
= 1743 621
imp 342 1744
imp 609 1745
all 1746
+ 580 361
= 1748 213
imp 359 1749
imp 626 1750
all 1751
all 1752
spec 1470 311 1471
spec 1753 1 1754
spec 1747 302 1755
spec 1742 0 1756
mp 609 1757 660
mp 315 1758 517
= 1681 1500
imp 523 1760
imp 1499 1761
= 1694 11
imp 529 1763
imp 1504 1764
all 1765
spec 1515 9 1516
spec 1766 550 1767
spec 1762 312 1768
mp 693 1769 798
mp 519 1770 1035
subst 1736 1737 1734 1759 1771
refl 1724
law 1773
subst 1735 1724 1734 1772 1774
+ 1734 1041
+ 1739 1047
= 1777 1739
imp 1046 1778
imp 609 1779
+ 51 1053
+ 1781 1057
= 1782 621
imp 1055 1783
imp 609 1784
all 1785
+ 51 1064
+ 1787 1068
= 1788 213
imp 1066 1789
imp 626 1790
all 1791
all 1792
+ 51 1076
+ 1794 374
= 1795 213
imp 1078 1796
imp 626 1797
all 1798
all 1799
all 1800
spec 653 302 654
spec 1801 548 1802
spec 1793 1 1803
spec 1786 302 1804
spec 1780 0 1805
mp 609 1806 660
mp 1044 1807 1161
= 1725 1734
+ 306 326
= 1673 1810
+ 1810 0
= 1732 1812
imp 1167 1813
imp 1811 1814
= 1692 8
+ 1692 1
= 1817 11
imp 1167 1818
imp 1816 1819
all 1820
= 1711 8
+ 1711 20
= 1823 11
imp 183 1824
imp 1822 1825
all 1826
all 1827
spec 190 1725 233
spec 1828 1 1829
spec 1821 1734 1830
spec 1815 1041 1831
= 1673 0
+ 54 1679
+ 54 1672
= 1835 0
+ 806 1313
+ 816 1319
= 1838 1739
imp 1200 1839
imp 609 1840
+ 826 1326
= 1842 621
imp 1208 1843
imp 609 1844
all 1845
+ 837 1334
= 1847 213
imp 1217 1848
imp 626 1849
all 1850
all 1851
spec 856 1193 857
spec 1852 1 1853
spec 1846 302 1854
spec 1841 0 1855
mp 609 1856 660
mp 1197 1857 1296
= 1679 1313
= 1672 0
= 1835 944
imp 1860 1861
imp 943 1862
= 1691 0
+ 54 1691
= 1865 11
imp 1864 1866
imp 948 1867
all 1868
spec 957 1679 958
spec 1869 806 1870
spec 1863 1313 1871
mp 941 1872 994
+ 808 550
+ 807 308
= 1875 1193
+ 813 320
= 1877 1198
+ 817 559
= 1879 1319
imp 1878 1880
imp 609 1881
+ 823 337
= 1883 8
+ 827 569
= 1885 621
imp 1884 1886
imp 609 1887
all 1888
+ 834 354
= 1890 8
+ 838 580
= 1892 213
imp 1891 1893
imp 626 1894
all 1895
all 1896
+ 352 588
+ 1898 96
= 1899 8
+ 51 1898
+ 1901 374
= 1902 213
imp 1900 1903
imp 626 1904
all 1905
all 1906
all 1907
spec 653 807 654
spec 1908 308 1909
spec 1897 1 1910
spec 1889 1193 1911
spec 1882 0 1912
mp 609 1913 660
+ 868 417
= 1915 1242
imp 611 1916
imp 317 1917
+ 876 426
= 1919 346
imp 618 1920
imp 317 1921
all 1922
+ 885 436
= 1924 213
imp 628 1925
imp 351 1926
all 1927
all 1928
+ 55 588
+ 1930 374
= 1931 213
imp 637 1932
imp 351 1933
all 1934
all 1935
all 1936
spec 390 547 403
spec 1937 307 1938
spec 1929 54 1939
spec 1923 307 1940
spec 1918 8 1941
mp 317 1942 409
mp 607 1943 690
mp 1876 1914 1944
= 20 996
+ 996 0
= 1672 1947
imp 697 1948
imp 1946 1949
= 1691 11
imp 702 1951
imp 182 1952
all 1953
= 117 11
imp 183 1955
imp 1504 1956
all 1957
all 1958
spec 190 8 233
spec 1959 20 1960
spec 1954 808 1961
spec 1950 550 1962
mp 940 1963 1031
mp 693 1964 798
subst 1860 1874 1313 1945 1965
mp 1859 1873 1966
subst 1836 1837 1734 1858 1967
spec 193 1679 233
subst 1833 1834 1734 1968 1969
mp 1809 1832 1970
mp 1163 1971 1550
subst 1733 1776 1734 1808 1972
subst 1733 1734 1724 1775 1973
mp 1730 1731 1974
intro 1975
mp 1690 1728 1976
= 1699 119
imp 1978 83
all 1979
imp 1980 83
imp 1571 1981
imp 116 1982
+ 203 0
= 1984 111
imp 1985 83
all 1986
imp 1987 83
+ 1510 0
= 1989 1625
imp 1990 83
all 1991
imp 1992 83
imp 92 1993
imp 1988 1994
all 1995
+ 202 0
= 1997 96
imp 1998 83
all 1999
imp 2000 83
+ 202 20
+ 2002 0
= 2003 119
imp 2004 83
all 2005
imp 2006 83
imp 92 2007
imp 2001 2008
all 2009
all 2010
spec 128 20 233
spec 2011 8 2012
spec 1996 9 2013
spec 1983 20 2014
mp 101 2015 233
mp 227 2016 233
mp 1686 1977 2017
mp 1678 1680 2018
intro 2019
mp 232 1671 2020
mp 101 233 2021
mp 230 1667 2022
intro 2023
mp 232 1671 233
mp 101 2024 2025
mp 83 233 2026
intro 2027
+ 242 20
s 2029
+ 2030 0
= 2031 2029
imp 2032 83
all 2033
imp 2034 83
+ 45 8
spec 143 2036 233
+ 1681 8
+ 2038 0
= 2039 2029
imp 2040 83
all 2041
imp 2042 83
= 2031 2038
imp 2044 83
all 2045
imp 2046 83
+ 256 96
s 2048
+ 2049 0
+ 1694 20
= 2050 2051
imp 2052 83
all 2053
imp 2054 83
+ 2051 0
= 2056 8
imp 2057 83
all 2058
imp 2059 83
= 2050 8
imp 2061 83
all 2062
imp 2063 83
imp 2060 2064
imp 2055 2065
+ 534 111
s 2067
+ 2068 0
= 2069 20
imp 2070 83
all 2071
imp 2072 83
= 2069 8
imp 2074 83
all 2075
imp 2076 83
imp 92 2077
imp 2073 2078
all 2079
+ 1724 0
s 2036
spec 109 2082 233
spec 2080 2081 2083
spec 2066 2036 2084
+ 2082 1
= 2086 2081
spec 2045 1 233
+ 2030 1
= 2089 0
= 0 2038
= 2038 0
+ 1734 549
+ 1739 558
= 2094 331
imp 1046 2095
imp 414 2096
+ 1781 568
= 2098 346
imp 1055 2099
imp 414 2100
all 2101
+ 1787 579
= 2103 213
imp 1066 2104
imp 433 2105
all 2106
all 2107
+ 1794 447
= 2109 213
imp 1078 2110
imp 433 2111
all 2112
all 2113
all 2114
spec 463 302 476
spec 2115 548 2116
spec 2108 54 2117
spec 2102 302 2118
spec 2097 0 2119
mp 414 2120 482
mp 1044 2121 1161
= 1724 1734
= 1681 1810
= 2038 1812
imp 88 2125
imp 2124 2126
= 1694 8
= 2051 11
imp 183 2129
imp 2128 2130
all 2131
s 111
+ 203 2133
= 2134 8
+ 2134 20
= 2136 11
imp 183 2137
imp 2135 2138
all 2139
all 2140
spec 190 1724 233
spec 2141 0 2142
spec 2132 1734 2143
spec 2127 549 2144
mp 2123 2145 1772
mp 694 2146 753
subst 2092 2093 303 2122 2147
refl 2081
law 2149
subst 2091 2081 303 2148 2150
= 2082 303
= 2030 1165
= 2089 1168
imp 1167 2154
imp 2153 2155
= 2049 8
+ 2049 1
= 2158 11
imp 1167 2159
imp 2157 2160
all 2161
= 2068 8
+ 2068 20
= 2164 11
imp 183 2165
imp 2163 2166
all 2167
all 2168
spec 190 2082 233
spec 2169 1 2170
spec 2162 303 2171
spec 2156 1041 2172
= 2030 0
+ 54 2036
+ 54 2029
= 2176 0
= 2036 1194
= 2029 0
= 2176 944
imp 2179 2180
imp 943 2181
= 2048 0
+ 54 2048
= 2184 11
imp 2183 2185
imp 948 2186
all 2187
spec 957 2036 958
spec 2188 806 2189
spec 2182 1194 2190
mp 941 2191 994
+ 309 808
+ 328 817
= 2194 1201
imp 1443 2195
imp 317 2196
+ 343 827
= 2198 346
imp 1449 2199
imp 317 2200
all 2201
+ 360 838
= 2203 213
imp 1456 2204
imp 351 2205
all 2206
all 2207
spec 381 807 404
spec 2208 54 2209
spec 2202 1193 2210
spec 2197 0 2211
mp 317 2212 409
mp 1441 2213 1497
= 2029 524
imp 183 2215
imp 522 2216
= 2048 11
imp 697 2218
imp 528 2219
all 2220
spec 541 8 542
spec 2221 309 2222
spec 2217 808 2223
mp 520 2224 800
mp 940 2225 1031
subst 2179 2193 1194 2214 2226
mp 2178 2192 2227
subst 2177 1195 303 1297 2228
spec 193 2036 233
subst 2174 2175 303 2229 2230
mp 2152 2173 2231
mp 1163 2232 1550
subst 2090 1042 303 1162 2233
subst 2090 303 2081 2151 2234
mp 2087 2088 2235
intro 2236
mp 2047 2085 2237
= 1682 242
imp 2239 83
all 2240
imp 2241 83
= 1699 256
imp 2243 83
all 2244
imp 2245 83
+ 256 8
= 2056 2247
imp 2248 83
all 2249
imp 2250 83
imp 92 2251
imp 2246 2252
+ 2134 0
= 2254 534
imp 2255 83
all 2256
imp 2257 83
+ 2136 0
+ 534 8
= 2259 2260
imp 2261 83
all 2262
imp 2263 83
imp 92 2264
imp 2258 2265
all 2266
s 203
+ 202 2268
+ 2269 0
= 2270 96
imp 2271 83
all 2272
imp 2273 83
+ 2269 20
+ 2275 0
= 2276 119
imp 2277 83
all 2278
imp 2279 83
imp 92 2280
imp 2274 2281
all 2282
all 2283
spec 128 1724 233
spec 2284 45 2285
spec 2267 0 2286
spec 2253 8 2287
= 112 20
imp 2289 83
all 2290
imp 2291 83
= 1699 21
imp 2293 83
all 2294
imp 2295 83
imp 1571 2296
imp 2292 2297
= 1984 96
imp 2299 83
all 2300
imp 2301 83
= 1989 119
imp 2303 83
all 2304
imp 2305 83
imp 92 2306
imp 2302 2307
all 2308
spec 2011 0 2012
spec 2309 9 2310
spec 2298 20 2311
imp 697 1624
spec 94 20 233
spec 2313 0 2314
subst 228 0 20 233 1661
mp 183 2315 2316
mp 105 2312 2317
mp 227 2318 233
mp 2242 2288 2319
spec 93 8 1650
mp 228 2321 233
mp 158 2320 2322
mp 2043 2238 2323
mp 2035 2037 2324
intro 2325
imp 101 83
imp 1624 83
= 10 111
imp 2329 83
all 2330
imp 2331 83
imp 2328 2332
spec 176 20 233
spec 2333 8 2334
s 184
+ 2336 0
= 2337 184
imp 2338 83
all 2339
imp 2340 83
spec 143 21 233
+ 130 96
+ 2343 0
= 2344 184
imp 2345 83
all 2346
imp 2347 83
= 2337 2343
imp 2349 83
all 2350
imp 2351 83
s 206
+ 2353 0
+ 257 111
= 2354 2355
imp 2356 83
all 2357
imp 2358 83
+ 2355 0
= 2360 8
imp 2361 83
all 2362
imp 2363 83
= 2354 8
imp 2365 83
all 2366
imp 2367 83
imp 2364 2368
imp 2359 2369
s 274
+ 2371 0
= 2372 20
imp 2373 83
all 2374
imp 2375 83
= 2372 8
imp 2377 83
all 2378
imp 2379 83
imp 92 2380
imp 2376 2381
all 2382
+ 9 20
s 21
spec 109 2385 233
spec 2383 2384 2386
spec 2370 21 2387
+ 2385 1
= 2389 2384
spec 2350 1 233
+ 2336 1
= 2392 0
= 0 2343
= 2343 0
+ 312 550
+ 311 308
= 2397 302
+ 323 320
= 2399 326
+ 329 559
= 2401 1739
imp 2400 2402
imp 609 2403
+ 340 337
= 2405 8
+ 344 569
= 2407 621
imp 2406 2408
imp 609 2409
all 2410
+ 357 354
= 2412 8
+ 361 580
= 2414 213
imp 2413 2415
imp 626 2416
all 2417
all 2418
+ 352 845
+ 2420 96
= 2421 8
+ 51 2420
+ 2423 374
= 2424 213
imp 2422 2425
imp 626 2426
all 2427
all 2428
all 2429
spec 653 311 654
spec 2430 308 2431
spec 2419 1 2432
spec 2411 302 2433
spec 2404 0 2434
mp 609 2435 660
+ 418 417
= 2437 420
imp 1241 2438
imp 317 2439
+ 427 426
= 2441 346
imp 1248 2442
imp 317 2443
all 2444
+ 437 436
= 2446 213
imp 1256 2447
imp 351 2448
all 2449
all 2450
+ 55 845
+ 2452 374
= 2453 213
imp 893 2454
imp 351 2455
all 2456
all 2457
all 2458
spec 390 310 403
spec 2459 307 2460
spec 2451 54 2461
spec 2445 301 2462
spec 2440 8 2463
mp 317 2464 409
mp 1239 2465 1295
mp 2398 2436 2466
+ 306 323
= 130 2468
+ 2468 0
= 2343 2470
imp 697 2471
imp 2469 2472
= 257 8
= 2355 11
imp 702 2475
imp 2474 2476
all 2477
= 2133 8
+ 2133 20
= 2480 11
imp 183 2481
imp 2479 2482
all 2483
all 2484
spec 190 9 233
spec 2485 20 2486
spec 2478 312 2487
spec 2473 550 2488
mp 519 2489 1035
mp 693 2490 798
subst 2395 2396 1734 2467 2491
refl 2384
law 2493
subst 2394 2384 1734 2492 2494
= 2385 1734
= 2336 1810
= 2392 1812
imp 1167 2498
imp 2497 2499
= 2353 8
+ 2353 1
= 2502 11
imp 1167 2503
imp 2501 2504
all 2505
= 2371 8
+ 2371 20
= 2508 11
imp 183 2509
imp 2507 2510
all 2511
all 2512
spec 190 2385 233
spec 2513 1 2514
spec 2506 1734 2515
spec 2500 1041 2516
= 2336 0
+ 54 21
+ 54 184
= 2520 0
= 2520 944
imp 1438 2522
imp 943 2523
= 206 0
+ 54 206
= 2526 11
imp 2525 2527
imp 948 2528
all 2529
spec 957 21 958
spec 2530 806 2531
spec 2524 1313 2532
mp 941 2533 994
mp 1416 2534 1522
subst 2521 1837 1734 1858 2535
spec 193 21 233
subst 2518 2519 1734 2536 2537
mp 2496 2517 2538
mp 1163 2539 1550
subst 2393 1776 1734 1808 2540
subst 2393 1734 2384 2495 2541
mp 2390 2391 2542
intro 2543
mp 2352 2388 2544
= 1567 111
imp 2546 83
all 2547
imp 2548 83
= 2360 1625
imp 2550 83
all 2551
imp 2552 83
imp 1624 2553
imp 2549 2554
+ 2133 0
= 2556 203
imp 2557 83
all 2558
imp 2559 83
+ 2480 0
= 2561 1637
imp 2562 83
all 2563
imp 2564 83
imp 92 2565
imp 2560 2566
all 2567
+ 2268 0
= 2569 96
imp 2570 83
all 2571
imp 2572 83
+ 2268 20
+ 2574 0
= 2575 119
imp 2576 83
all 2577
imp 2578 83
imp 92 2579
imp 2573 2580
all 2581
all 2582
spec 128 9 233
spec 2583 20 2584
spec 2568 20 2585
spec 2555 8 2586
mp 227 2587 233
mp 101 2588 233
mp 2348 2545 2589
mp 2341 2342 2590
intro 2591
mp 2327 2335 2592
mp 227 233 2593
mp 228 2326 2594
mp 83 233 2595
intro 2596
mp 232 2028 2597
intro 2598
dne 2599
intro 2600
imp 231 83
imp 229 2602
mp 231 233 233
intro 2604
intro 2605
mp 2603 233 2606
intro 2607
dne 2608
mp 231 2601 2609
intro 2610
mp 229 233 233
intro 2612
intro 2613
mp 2603 233 2614
intro 2615
dne 2616
mp 229 2611 2617
intro 2618
intro 2619
gen 2620
gen 2621
gen 2622
intro 2623
v n7
* 2625 8
+ 2626 203
* 202 8
+ 2628 111
+ 2627 2629
= 2630 0
* 204 0
+ 2632 206
+ 2625 202
* 2634 8
+ 2635 274
= 2636 0
+ 70 206
* 96 8
+ 2639 274
+ 2639 0
= 2640 2641
refl 2638
law 2643
subst 2642 206 8 233 2644
+ 64 274
= 2636 2646
refl 2633
law 2648
subst 2647 204 20 233 2649
subst 2637 2638 213 2645 2650
* 0 203
* 0 202
+ 2653 1691
+ 2652 2654
= 0 2636
+ 2652 2653
+ 2657 1691
* 8 202
* 8 2625
+ 2659 2660
+ 2661 0
+ 2660 0
+ 2659 2663
= 2662 2664
* 20 2625
+ 2666 8
+ 2667 0
+ 2666 11
= 2668 2669
all 2670
spec 26 2652 233
spec 2671 2653 2672
spec 2665 1691 2673
+ 2657 206
+ 2661 274
= 2676 2662
+ 0 203
= 1984 2678
spec 18 111 233
spec 2679 96 2680
refl 2675
law 2682
subst 2677 206 1691 2681 2683
+ 0 274
= 2636 2685
= 2635 0
+ 203 202
* 2688 0
+ 202 2625
* 2690 8
= 2691 0
+ 210 208
+ 2628 2626
= 2694 0
+ 2652 208
+ 2659 2626
+ 2659 0
= 2697 2698
* 2625 0
* 0 2625
= 2700 2701
spec 66 202 233
spec 2702 0 2703
refl 2696
law 2705
subst 2699 208 2653 2704 2706
+ 0 2626
= 2694 2708
= 208 2653
spec 66 203 233
spec 2710 0 2711
refl 2693
law 2713
subst 2709 210 2652 2712 2714
subst 2695 2696 2657 2707 2715
* 2690 0
+ 208 2700
= 2717 2718
+ 2625 8
* 2720 0
+ 2700 59
= 2721 2722
all 2723
spec 80 203 233
spec 2724 202 2725
spec 2719 0 2726
subst 2692 2693 2657 2716 2727
= 2635 64
+ 2625 0
+ 0 2625
= 2730 2731
spec 18 202 233
spec 2732 203 2733
refl 2632
law 2735
subst 2729 204 2688 2734 2736
subst 2687 2689 2657 2728 2737
subst 2686 2632 2657 2738 2649
subst 2637 2675 2658 2684 2739
subst 2637 2658 2655 2674 2740
subst 2656 2633 2655 2741 2649
+ 2653 111
+ 2652 96
+ 2743 2744
+ 2660 203
+ 2659 111
+ 2746 2747
= 2748 0
+ 2652 1691
+ 2653 2750
+ 2660 2698
= 2752 2664
v n8
* 20 2754
+ 2755 11
+ 2755 0
+ 8 2757
= 2756 2758
all 2759
spec 37 2653 233
spec 2760 2652 2761
spec 2753 1691 2762
+ 111 2744
+ 2653 2764
+ 203 2747
+ 2660 2766
= 2767 2663
= 2766 0
+ 2652 206
+ 2659 274
= 2771 2698
refl 2770
law 2773
subst 2772 206 1691 2681 2774
+ 203 2698
+ 2659 1984
= 2776 2777
+ 202 11
+ 8 1997
= 2779 2780
all 2781
spec 37 111 233
spec 2782 2652 2783
spec 2778 96 2784
subst 2769 2770 2750 2775 2785
refl 2765
law 2787
subst 2768 2764 2750 2786 2788
+ 2746 0
+ 2660 1984
= 2790 2791
+ 2755 8
+ 2793 0
= 2794 2756
all 2795
spec 26 2653 233
spec 2796 111 2797
spec 2792 2744 2798
subst 2749 2765 2751 2789 2799
subst 2749 2751 2655 2763 2800
+ 2743 211
+ 2746 2629
= 2803 2790
+ 0 111
= 2629 2805
refl 211
law 2807
subst 2806 210 2652 2712 2808
refl 2802
law 2810
subst 2804 211 2744 2809 2811
+ 0 2629
= 2630 2813
= 2627 2678
refl 209
law 2816
subst 2815 208 2653 2704 2817
refl 212
law 2819
subst 2814 209 2743 2818 2820
subst 2631 2802 2745 2812 2821
subst 2631 2745 2655 2801 2822
subst 2631 2655 2633 2742 2823
subst 2631 2633 213 2651 2824
intro 2825
intro 2826
gen 2827
gen 2828
gen 2829
gen 2830
gen 2831
gen 2832
gen 2833
mp 223 2624 2834
intro 2835
+ 321 8
= 0 2837
= 2837 0
spec 6 0 233
= 2837 16
refl 196
law 2842
subst 2841 195 1 726 2843
subst 2839 5 0 2840 2844
subst 2838 196 0 2845 2843
subst 183 0 196 2846 233
intro 2847
gen 2848
gen 2849
gen 2850
mp 201 2836 2851
intro 2852
+ 0 54
spec 18 0 233
spec 17 54 2855
+ 8 54
= 0 2857
= 2857 0
s 2
s 1005
= 2861 147
refl 2860
law 2863
subst 2862 2 0 714 2864
addS 0 1
law 2866
subst 2859 2860 147 2865 2867
refl 2854
law 2869
subst 2858 2854 147 2868 2870
subst 1656 2854 192 2856 2871
gen 2872
mp 194 2853 2873
intro 2874
= 1672 28
refl 1679
law 2877
subst 2876 20 0 233 2878
+ 0 96
= 206 2880
refl 184
law 2882
subst 2881 96 8 233 2883
subst 2525 1679 11 2879 2884
intro 2885
intro 2886
gen 2887
gen 2888
gen 2889
gen 2890
mp 191 2875 2891
intro 2892
imp 158 83
spec 176 0 233
spec 175 8 2895
mp 2894 2896 233
mp 166 233 2897
intro 2898
dne 2899
intro 2900
gen 2901
gen 2902
mp 181 2893 2903
intro 2904
imp 228 83
spec 169 0 233
spec 168 8 2907
imp 105 83
imp 2909 1616
spec 160 8 233
spec 2910 0 2911
mp 154 2912 233
mp 158 2908 2913
imp 183 105
spec 94 8 233
spec 2915 0 2916
subst 228 0 8 233 1661
mp 88 2917 2918
mp 92 233 2919
intro 2920
mp 2906 2914 2921
intro 2922
gen 2923
gen 2924
mp 177 2905 2925
intro 2926
= 1567 20
imp 2928 83
all 2929
imp 2930 83
spec 152 0 233
mp 146 2932 233
= 2556 96
imp 2934 83
all 2935
imp 2936 83
spec 2935 0 233
+ 2133 8
= 2939 0
= 0 96
= 0 117
refl 119
law 2943
subst 2942 119 20 233 2944
refl 20
law 2946
subst 2941 20 119 2945 2947
= 2939 112
refl 8
law 2950
subst 1649 8 147 233 2951
+ 54 2880
+ 96 147
+ 111 9
= 0 2955
= 2955 0
+ 96 192
+ 111 802
= 2959 0
+ 54 97
+ 54 1625
= 2962 192
= 112 2805
spec 18 96 233
spec 2964 0 2965
refl 2961
law 2967
subst 2963 97 2880 2966 2968
+ 111 192
+ 54 112
= 2970 2971
+ 203 11
+ 8 1984
= 2973 2974
all 2975
spec 37 96 233
spec 2976 54 2977
spec 2972 0 2978
subst 2960 2961 2953 2969 2979
= 2955 112
refl 2954
law 2982
subst 2981 147 192 2872 2983
subst 2957 2958 2953 2980 2984
subst 2956 2954 2953 2985 2983
+ 922 0
+ 54 111
+ 2988 8
= 2989 0
+ 2988 0
= 2991 2971
+ 802 0
+ 54 11
= 2993 2994
all 2995
spec 26 54 233
spec 2996 96 2997
spec 2992 0 2998
subst 2990 2961 2953 2969 2999
= 2939 16
= 2133 0
+ 96 54
spec 2964 54 2965
+ 111 54
= 0 3005
= 3005 0
+ 96 1
s 3008
+ 111 1
s 3010
= 3011 147
add0 96
law 3013
refl 3009
law 3015
subst 3012 3008 96 3014 3016
addS 96 1
law 3018
subst 3007 3009 257 3017 3019
refl 3003
law 3021
subst 3006 3003 257 3020 3022
subst 3002 3003 922 3004 3023
refl 1567
law 3025
subst 3001 257 922 3024 3026
subst 2940 2987 2953 3000 3027
subst 2940 2953 2954 2986 3028
subst 2949 147 8 2952 3029
subst 2940 119 20 2948 3030
mp 2928 2938 3031
intro 3032
mp 2937 233 3033
intro 3034
gen 3035
mp 150 2933 3036
intro 3037
dne 3038
mp 2931 233 3039
intro 3040
= 96 97
subst 228 0 1 233 1661
= 0 3008
refl 768
law 3045
subst 3044 768 20 770 3046
subst 3042 1 0 3043 3047
subst 697 28 8 233 3048
mp 40 233 3049
intro 3050
dne 3051
mp 2931 233 3052
intro 3053
mp 146 3041 3054
intro 3055
dne 3056
mp 2931 233 3057
intro 3058
gen 3059
mp 91 233 3060
intro 3061
dne 3062
intro 3063
intro 3064
gen 3065
gen 3066
mp 170 2927 3067
intro 3068
= 11 130
imp 3070 83
all 3071
imp 3072 83
imp 178 3073
all 3074
imp 160 3075
all 3076
imp 86 83
= 11 1
imp 3079 83
all 3080
imp 3081 83
imp 3078 3082
all 3083
ind 160
spec 86 0 233
mp 86 233 3086
intro 3087
dne 3088
intro 3089
gen 3090
mp 3084 3085 3091
= 28 257
imp 3093 83
all 3094
imp 3095 83
= 11 2133
imp 3097 83
all 3098
imp 3099 83
spec 137 0 233
spec 136 20 3101
= 11 111
imp 3103 83
all 3104
imp 3105 83
imp 2328 3106
spec 3107 0 233
= 2556 8
imp 3109 83
all 3110
imp 3111 83
= 2556 9
imp 3113 83
all 3114
imp 3115 83
imp 1624 3116
spec 137 20 233
spec 3117 0 3118
mp 105 3119 233
subst 3112 147 8 2952 3120
mp 2931 233 3121
intro 3122
mp 2909 3108 3123
mp 1616 3102 3124
subst 3100 147 8 2952 3125
mp 3096 233 3126
intro 3127
gen 3128
mp 150 2933 3129
intro 3130
dne 3131
mp 3073 233 3132
intro 3133
= 11 257
imp 3135 83
all 3136
imp 3137 83
spec 86 9 233
subst 3138 1 0 3043 3139
mp 3073 233 3140
intro 3141
mp 146 3134 3142
intro 3143
dne 3144
intro 3145
gen 3146
intro 3147
gen 3148
mp 3077 3092 3149
mp 161 3069 3150
intro 3151
= 147 1
imp 3153 83
= 9 147
imp 3155 83
all 3156
imp 3157 83
imp 3154 3158
imp 152 3159
all 3160
imp 1541 83
= 1 147
imp 3163 83
all 3164
imp 3165 83
imp 3162 3166
ind 152
mp 1541 233 1547
intro 3169
dne 3170
intro 3171
mp 3167 3168 3172
= 147 147
spec 3156 0 233
refl 147
law 3176
mp 3174 3175 3177
intro 3178
intro 3179
intro 3180
gen 3181
mp 3161 3173 3182
mp 153 3152 3183
intro 3184
nz 0
law 3186
+ 8 147
= 3188 1005
+ 0 9
= 3190 2
= 9 1
imp 3191 3192
+ 0 130
= 3194 16
= 130 8
imp 3195 3196
all 3197
spec 49 147 233
spec 3198 1 3199
spec 3193 8 3200
= 1724 0
+ 130 8
= 3203 0
= 0 768
refl 1005
law 3206
subst 3205 1005 8 1007 3207
subst 3204 8 1005 3208 233
+ 54 16
= 0 3203
+ 803 8
= 3212 0
= 2519 192
= 28 45
spec 18 8 233
spec 3215 0 3216
refl 2994
law 3218
subst 3214 11 16 3217 3219
+ 803 0
+ 54 28
= 3221 3222
spec 2996 8 2997
spec 3223 0 3224
subst 3213 2994 3210 3220 3225
= 3203 16
spec 3215 54 3216
+ 20 54
= 0 3229
= 3229 0
s 768
= 3232 147
refl 2861
law 3234
subst 3233 1005 8 1007 3235
addS 8 1
law 3237
subst 3231 2861 9 3236 3238
refl 2857
law 3240
subst 3230 2857 9 3239 3241
subst 523 2857 802 3228 3242
refl 10
law 3244
subst 3227 9 802 3243 3245
subst 3204 2993 3210 3226 3246
subst 3211 10 3210 3247 3245
+ 8 192
+ 20 802
= 3250 0
+ 20 192
= 3252 3222
+ 96 11
+ 8 97
= 3254 3255
all 3256
spec 37 8 233
spec 3257 54 3258
spec 3253 0 3259
subst 3251 2994 3210 3220 3260
= 1724 28
refl 3188
law 3263
subst 3262 147 192 2872 3264
subst 3202 3249 3210 3261 3265
subst 3202 3210 10 3248 3266
subst 3202 10 1005 3209 3267
mp 3189 3201 3268
mp 3153 3187 3269
mp 83 233 3270
intro 3271
gen 3272
mp 141 233 3273
intro 3274
dne 3275
intro 3276
gen 3277
mp 144 3185 3278
intro 3279
= 1567 130
imp 3281 83
all 3282
imp 3283 83
spec 3282 0 233
+ 257 8
= 3286 147
= 0 119
refl 28
law 3289
subst 3288 28 8 233 3290
subst 1649 8 28 3291 2951
= 3286 0
+ 54 45
s 28
s 119
= 0 3296
= 3296 0
+ 45 54
+ 242 54
= 3300 0
+ 0 803
= 3249 2994
spec 37 0 233
spec 36 54 3304
spec 3303 20 3305
+ 0 3229
+ 8 3003
= 3308 11
= 97 2880
spec 18 20 233
spec 3310 54 3311
refl 3307
law 3313
subst 3309 3229 803 3312 3314
= 1557 3255
spec 26 0 233
spec 25 20 3317
spec 3316 54 3318
subst 3301 3307 3302 3315 3319
subst 3301 3302 3294 3306 3320
s 45
= 0 3300
+ 45 1
s 3324
+ 242 1
s 3326
= 3327 147
add0 45
law 3329
refl 3325
law 3331
subst 3328 3324 45 3330 3332
addS 45 1
law 3334
subst 3301 3325 3322 3333 3335
refl 3299
law 3337
subst 3323 3299 3322 3336 3338
= 3296 147
spec 3310 0 3311
refl 3295
law 3342
subst 3340 28 45 3341 3343
subst 3298 3322 3299 3339 3344
subst 3298 3299 3294 3321 3345
subst 3297 3295 3294 3346 3343
+ 922 8
= 3348 0
+ 54 119
= 3350 192
refl 3222
law 3352
subst 3351 28 45 3341 3353
= 2987 2961
spec 2996 20 2997
spec 3355 0 3356
subst 3349 3222 3294 3354 3357
= 3286 16
= 0 3003
= 3003 0
= 3009 147
refl 3232
law 3363
subst 3362 768 20 770 3364
addS 20 1
law 3366
subst 3361 3232 130 3365 3367
refl 3229
law 3369
subst 3360 3229 130 3368 3370
subst 529 3229 803 3312 3371
refl 131
law 3373
subst 3359 130 803 3372 3374
subst 3293 3221 3294 3358 3375
subst 3293 3294 3295 3347 3376
subst 3287 28 8 3292 3377
mp 132 3285 3378
intro 3379
mp 3284 233 3380
intro 3381
gen 3382
mp 91 233 3383
intro 3384
dne 3385
intro 3386
gen 3387
gen 3388
mp 138 3280 3389
intro 3390
+ 203 96
+ 3392 0
= 3393 117
imp 3394 83
all 3395
imp 3396 83
+ 202 111
+ 3398 0
= 3399 3392
imp 3400 83
all 3401
imp 3402 83
+ 3392 11
= 3404 117
spec 3401 11 233
+ 3398 21
= 3407 2880
= 0 203
= 0 2002
refl 1637
law 3411
subst 3410 1637 111 233 3412
refl 111
law 3414
subst 3409 111 1637 3413 3415
= 3407 2003
= 0 1625
refl 97
law 3419
subst 3418 97 20 233 3420
subst 2941 20 97 3421 2947
= 3407 0
+ 8 534
+ 0 3424
+ 1637 97
+ 2002 1625
= 0 3427
= 3427 0
+ 8 203
+ 3430 2880
+ 20 202
+ 8 111
+ 3432 3433
= 3434 0
+ 0 534
+ 8 3436
spec 3257 0 3258
spec 35 534 3438
+ 203 2880
+ 8 3440
+ 202 3433
+ 20 3442
= 3443 28
= 3442 0
+ 0 3392
+ 8 3398
= 3447 11
+ 0 202
= 1997 3449
spec 18 203 233
spec 3450 96 3451
refl 3446
law 3453
subst 3448 3392 534 3452 3454
+ 2625 11
+ 8 2730
= 3456 3457
all 3458
spec 37 203 233
spec 3459 0 3460
spec 2781 96 3461
subst 3445 3446 3436 3455 3462
refl 3441
law 3464
subst 3444 3440 3436 3463 3465
+ 3432 0
+ 20 1997
= 3467 3468
+ 119 0
= 3470 3254
all 3471
spec 26 8 233
spec 3472 203 3473
spec 3469 2880 3474
subst 3435 3441 3437 3466 3475
subst 3435 3437 3425 3439 3476
+ 3430 97
+ 3432 1625
= 3479 3467
refl 3478
law 3481
subst 3480 97 2880 2966 3482
+ 0 1625
= 3427 3484
spec 3450 8 3451
refl 3426
law 3487
subst 3485 1637 3430 3486 3488
subst 3429 3478 3431 3483 3489
subst 3429 3431 3425 3477 3490
subst 3428 3426 3425 3491 3488
+ 534 16
+ 1593 1679
= 3494 0
+ 0 3430
+ 96 3496
+ 8 3432
+ 111 3498
= 3499 0
+ 96 3430
+ 0 3501
+ 111 3432
+ 8 3503
= 3504 11
+ 111 28
+ 20 112
= 3506 3507
spec 2976 8 2977
spec 3508 203 3509
refl 3502
law 3511
subst 3505 3501 3424 3510 3512
+ 111 11
+ 8 112
= 3514 3515
spec 2976 0 2977
spec 3516 3430 3517
subst 3500 3502 3425 3513 3518
+ 203 16
+ 96 3520
+ 202 1679
+ 111 3522
= 3523 112
= 3522 0
+ 0 1637
+ 8 2002
= 3527 11
refl 3526
law 3529
subst 3528 1637 3430 3486 3530
spec 2781 8 3461
subst 3525 3526 3496 3531 3532
refl 3521
law 3534
subst 3524 3520 3496 3533 3535
+ 111 1997
= 1594 3537
+ 1637 0
= 3539 2973
all 3540
spec 26 96 233
spec 3541 203 3542
spec 3538 16 3543
subst 3495 3521 3497 3536 3544
subst 3495 3497 3425 3519 3545
+ 534 11
+ 1593 21
= 3548 1594
refl 3547
law 3550
subst 3549 11 16 3217 3551
+ 0 21
= 3407 3553
refl 3404
law 3555
subst 3554 3392 534 3452 3556
subst 3423 3547 3493 3552 3557
subst 3423 3493 3425 3546 3558
subst 3423 3425 3426 3492 3559
subst 3417 97 20 3422 3560
subst 3408 1637 111 3416 3561
mp 3405 3406 3562
intro 3563
mp 3403 233 3564
intro 3565
gen 3566
mp 100 233 3567
intro 3568
dne 3569
mp 3397 233 3570
intro 3571
gen 3572
mp 115 233 3573
intro 3574
dne 3575
intro 3576
intro 3577
gen 3578
gen 3579
gen 3580
gen 3581
mp 129 3391 3582
intro 3583
= 3514 20
spec 2300 11 233
+ 203 21
= 3587 0
= 3587 16
= 0 111
= 0 1510
refl 1625
law 3592
subst 3591 1625 96 233 3593
refl 96
law 3595
subst 3590 96 1625 3594 3596
+ 0 3433
+ 1625 0
+ 1510 8
= 0 3600
= 3600 0
+ 3433 0
+ 20 203
+ 3604 8
= 3605 0
+ 8 2805
spec 35 111 3438
+ 20 1637
= 3609 28
spec 2679 0 2680
refl 3515
law 3612
subst 3610 112 2805 3611 3613
+ 3604 0
+ 20 1984
= 3615 3616
spec 3472 111 3473
spec 3617 0 3618
subst 3606 3515 3607 3614 3619
subst 3606 3607 3598 3608 3620
= 3600 16
spec 2679 8 2680
refl 3599
law 3624
subst 3622 1625 3433 3623 3625
subst 3602 3603 3598 3621 3626
subst 3601 3599 3598 3627 3625
+ 111 16
+ 203 1679
= 3630 0
+ 8 1510
= 3632 11
refl 3484
law 3634
subst 3633 1625 3433 3623 3635
spec 2782 0 2783
spec 2975 8 3637
subst 3631 3484 3598 3636 3638
= 3587 1984
refl 3514
law 3641
subst 3640 11 16 3217 3642
subst 3588 3629 3598 3639 3643
subst 3588 3598 3599 3628 3644
subst 3589 1625 96 3597 3645
subst 3588 97 20 3422 3646
mp 3585 3586 3647
intro 3648
mp 2302 233 3649
intro 3650
gen 3651
mp 100 233 3652
intro 3653
dne 3654
mp 2292 233 3655
intro 3656
gen 3657
mp 100 233 3658
intro 3659
dne 3660
intro 3661
intro 3662
gen 3663
gen 3664
gen 3665
mp 110 3584 3666
intro 3667
= 1005 0
spec 90 1 233
= 768 0
subst 3671 8 0 233 1007
mp 3669 3670 3672
intro 3673
intro 3674
gen 3675
gen 3676
mp 95 3668 3677
intro 3678
spec 84 0 233
mp 6 3680 2840
intro 3681
gen 3682
mp 87 3679 3683
intro 3684
* 184 8
= 3686 0
* 0 21
* 8 184
= 3689 0
* 0 20
+ 3691 64
* 8 96
* 8 20
+ 3693 3694
= 3695 0
+ 70 64
+ 2639 3694
= 3698 2641
spec 66 0 233
spec 65 8 3700
refl 3697
law 3702
subst 3699 64 59 3701 3703
+ 0 3694
= 3695 3705
spec 65 20 3700
refl 3692
law 3708
subst 3706 3691 70 3707 3709
subst 3696 3697 77 3704 3710
* 8 97
+ 3693 59
= 3712 3713
spec 74 0 233
spec 73 20 3715
spec 3714 8 3716
subst 3690 3692 77 3711 3717
* 184 0
* 0 184
= 3719 3720
spec 66 21 233
spec 3721 0 3722
subst 3687 3688 77 3718 3723
gen 3724
gen 3725
gen 3726
mp 81 3685 3727
intro 3728
* 20 3188
* 20 147
+ 69 3731
= 3730 3732
imp 72 3733
all 3734
* 8 2
* 8 1
+ 59 3737
= 3736 3738
ind 72
* 20 1005
= 3741 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3745 3746
* 20 1
= 0 3748
mul0 8
law 3750
refl 3737
law 3752
subst 3749 3737 1 3751 3753
refl 3744
law 3755
subst 3747 1 3737 3754 3756
= 0 3745
add0 59
law 3759
subst 3758 3744 59 3760 3756
subst 3743 3744 3738 3757 3761
= 3741 70
refl 3736
law 3764
subst 3763 2 0 714 3765
subst 3742 59 3738 3762 3766
mp 3739 3740 3767
* 96 1724
= 3769 0
* 20 12
* 96 2385
= 3772 0
+ 68 20
* 96 21
+ 3775 96
= 3776 0
+ 71 20
* 96 20
+ 3779 2639
+ 3780 96
= 3781 0
+ 70 20
+ 69 3783
+ 2639 96
+ 3779 3785
+ 3779 0
= 3786 3787
* 96 9
= 0 3789
mulS 20 0
law 3791
refl 3731
law 3793
subst 3790 3731 3783 3792 3794
refl 3784
law 3796
subst 3788 3783 3731 3795 3797
+ 3780 0
+ 3779 2641
= 3799 3800
* 111 96
+ 3802 8
+ 3803 0
+ 3802 11
= 3804 3805
all 3806
spec 26 69 233
spec 3807 70 3808
spec 3801 20 3809
subst 3782 3784 3732 3798 3810
= 3776 2880
refl 3774
law 3813
subst 3812 68 71 233 3814
subst 3777 3778 3732 3811 3815
mulS 20 11
law 3817
subst 3773 3774 3732 3816 3818
* 96 0
= 3769 3820
addS 8 0
law 3822
refl 3730
law 3824
subst 3821 3188 12 3823 3825
subst 3770 3771 3732 3819 3826
intro 3827
gen 3828
mp 3735 3768 3829
gen 3830
gen 3831
mp 75 3729 3832
intro 3833
* 8 147
* 147 8
= 3835 3836
imp 65 3837
all 3838
* 0 1
= 3840 51
ind 65
= 3737 0
= 0 306
refl 51
law 3845
subst 3844 51 1 792 3846
mul0 0
law 3848
subst 3843 1 51 3847 3849
mp 3841 3842 3850
* 20 9
= 3852 0
+ 59 8
+ 69 20
= 3855 0
+ 64 8
* 9 20
= 0 3858
spec 62 0 233
spec 61 8 3860
refl 3836
law 3862
subst 3859 3836 3857 3861 3863
= 3855 45
refl 3854
law 3866
subst 3865 59 64 233 3867
subst 3856 3857 3836 3864 3868
mulS 8 0
law 3870
subst 3853 3854 3836 3869 3871
intro 3872
gen 3873
mp 3839 3851 3874
gen 3875
mp 67 3834 3876
intro 3877
* 9 147
+ 3835 147
= 3879 3880
imp 61 3881
all 3882
* 147 1
+ 3840 1
= 3884 3885
ind 61
* 9 1
= 3888 0
+ 3737 1
= 0 3890
add0 3840
law 3892
refl 3885
law 3894
subst 3891 3885 3840 3893 3895
= 0 3737
refl 3840
law 3898
subst 3897 3840 1 3849 3899
subst 1167 3840 3885 3896 3900
mul0 147
law 3902
subst 3889 1 3885 3901 3903
mp 3886 3887 3904
* 130 9
= 3906 0
+ 58 9
* 130 8
+ 3909 130
= 3910 0
+ 60 9
+ 69 8
+ 3913 130
= 3914 0
+ 60 8
s 3916
+ 3913 20
s 3918
= 3919 0
+ 3854 0
s 3921
+ 3855 8
s 3923
= 3924 0
+ 3854 147
+ 3855 9
= 3927 3190
= 0 3852
refl 3835
law 3930
subst 3929 3835 3854 3871 3931
refl 3926
law 3933
subst 3928 3854 3835 3932 3934
= 0 3927
addS 3854 0
law 3937
subst 3936 3926 3922 3938 3934
subst 3925 3926 3880 3935 3939
= 3919 147
+ 3913 0
+ 3746 8
= 3942 3943
+ 3779 8
+ 3945 0
+ 3787 8
= 3946 3947
all 3948
spec 32 59 233
spec 3949 0 3950
spec 3944 8 3951
refl 3917
law 3953
subst 3941 3916 3921 3952 3954
subst 3920 3922 3880 3940 3955
addS 60 8
law 3957
subst 3915 3917 3880 3956 3958
= 3910 3194
refl 3908
law 3961
subst 3960 58 60 233 3962
subst 3911 3912 3880 3959 3963
mulS 9 0
law 3965
subst 3907 3908 3880 3964 3966
intro 3967
gen 3968
mp 3883 3905 3969
gen 3970
mp 63 3878 3971
intro 3972
* 54 147
= 3974 147
imp 56 3975
all 3976
* 54 1
= 3978 1
ind 56
mul0 54
law 3981
mp 3979 3980 3982
* 54 9
= 3984 0
+ 299 54
= 3986 0
s 484
+ 299 1
s 3989
= 3990 0
s 55
s 299
= 3993 147
refl 3992
law 3995
subst 3994 55 0 233 3996
= 3990 147
add0 55
law 3999
refl 3988
law 4001
subst 3998 484 55 4000 4002
subst 3991 3992 147 3997 4003
addS 55 1
law 4005
subst 3987 3988 147 4004 4006
mulS 54 0
law 4008
subst 3985 487 147 4007 4009
intro 4010
gen 4011
mp 3977 3983 4012
mp 57 3973 4013
intro 4014
* 1 147
= 4016 1
imp 52 4017
all 4018
* 1 1
= 4020 1
ind 52
mul0 1
law 4023
mp 4021 4022 4024
* 1 9
= 4026 0
+ 306 1
= 4028 0
add0 51
law 4030
subst 4029 51 1 233 4031
mulS 1 0
law 4033
subst 4027 662 1 4032 4034
intro 4035
gen 4036
mp 4019 4025 4037
mp 53 4015 4038
intro 4039
= 97 28
= 96 20
imp 4041 4042
= 112 11
imp 4044 1504
all 4045
spec 43 20 233
spec 4046 8 4047
spec 4043 0 4048
= 119 0
spec 17 8 2855
subst 546 16 11 4051 233
subst 4050 45 11 4052 3341
mp 39 4049 4053
intro 4054
gen 4055
gen 4056
gen 4057
mp 50 4040 4058
intro 4059
+ 20 147
= 4061 3188
imp 4062 40
imp 41 4063
all 4064
= 1005 2
imp 4066 88
ind 41
subst 3671 2 0 714 233
subst 183 1005 0 4069 3208
intro 4070
mp 4067 4068 4071
= 3295 12
inj 28 11
law 4074
+ 96 9
= 4076 0
subst 4077 3188 12 3823 233
= 0 4076
addS 20 0
law 4080
refl 4061
law 4082
subst 4079 4061 3295 4081 4083
subst 3298 4061 12 4078 4084
mp 4073 4075 4085
mp 39 233 4086
intro 4087
intro 4088
gen 4089
mp 4065 4072 4090
gen 4091
gen 4092
mp 44 4060 4093
intro 4094
+ 96 21
= 4096 0
+ 1679 0
+ 1672 0
+ 20 97
= 4099 4100
spec 3472 20 3473
spec 4101 0 4102
= 234 16
spec 3310 8 3311
refl 22
law 4106
subst 4104 21 1679 4105 4107
subst 1299 4098 34 4103 4108
= 0 234
+ 96 28
= 1636 4111
= 3599 3514
all 4113
spec 26 20 233
spec 4114 8 4115
spec 4112 0 4116
subst 4110 22 23 4117 4107
subst 4097 22 34 4109 4118
gen 4119
gen 4120
gen 4121
mp 38 4095 4122
intro 4123
+ 20 16
+ 119 20
= 0 4126
spec 4114 0 4115
spec 3471 8 4128
refl 29
law 4130
subst 4127 29 4125 4129 4131
= 4096 97
refl 23
law 4134
subst 4133 11 16 3217 4135
subst 4097 4125 29 4132 4136
subst 1299 23 29 4137 4117
gen 4138
gen 4139
gen 4140
mp 33 4124 4141
intro 4142
+ 21 147
+ 20 3188
= 4144 4145
imp 24 4146
all 4147
+ 11 1
+ 8 2
= 4149 4150
ind 24
+ 21 1
= 4153 0
= 21 28
= 0 1005
refl 2
law 4157
subst 4156 2 0 714 4158
refl 11
law 4160
subst 4155 0 2 4159 4161
add0 11
law 4163
subst 4154 11 4150 4162 4164
mp 4151 4152 4165
+ 184 9
= 4167 0
s 23
s 4096
= 4170 0
+ 20 12
+ 96 2385
= 4173 97
= 0 1724
subst 4175 3188 12 3823 3264
refl 4172
law 4177
subst 4174 12 3188 4176 4178
= 0 4173
addS 20 11
law 4181
subst 4180 4172 4169 4182 4178
subst 4171 4172 4145 4179 4183
= 235 147
refl 290
law 4186
subst 4185 22 23 233 4187
subst 1189 4169 4145 4184 4188
addS 21 0
law 4190
subst 4168 290 4145 4189 4191
intro 4192
gen 4193
mp 4148 4166 4194
gen 4195
gen 4196
mp 27 4143 4197
intro 4198
+ 147 8
= 3188 4200
imp 17 4201
all 4202
= 2 5
ind 17
= 0 999
refl 5
law 4207
subst 4206 5 0 2840 4208
subst 3669 0 5 4209 714
mp 4204 4205 4210
= 2385 0
s 16
= 0 2384
spec 14 0 233
spec 13 8 4215
refl 4200
law 4217
subst 4214 4200 4213 4216 4218
= 2385 147
refl 12
law 4221
subst 4220 11 16 233 4222
subst 4212 4213 4200 4219 4223
subst 3202 12 4200 4224 3823
intro 4225
gen 4226
mp 4203 4211 4227
gen 4228
mp 19 4199 4229
intro 4230
+ 9 147
s 3188
= 4232 4233
imp 13 4234
all 4235
+ 147 1
= 4237 2860
ind 13
+ 9 1
= 4240 0
subst 3155 0 2 4159 3177
add0 147
law 4243
subst 4241 147 2860 4242 4244
mp 4238 4239 4245
+ 130 9
= 4247 0
s 10
s 3203
= 4250 0
s 12
s 2385
= 4253 147
refl 4252
law 4255
subst 4254 12 3188 4176 4256
= 4250 147
refl 4249
law 4259
subst 4258 10 12 233 4260
subst 4251 4252 4233 4257 4261
addS 9 0
law 4263
subst 4248 4249 4233 4262 4264
intro 4265
gen 4266
mp 4236 4246 4267
gen 4268
mp 15 4231 4269
intro 4270
+ 1 147
= 4272 147
imp 6 4273
all 4274
ind 6
mp 609 4276 720
+ 1 9
= 4278 0
s 5
s 999
= 4281 147
refl 4280
law 4283
subst 4282 5 0 233 4284
addS 1 0
law 4286
subst 4279 4280 147 4285 4287
intro 4288
gen 4289
mp 4275 4277 4290
mp 7 4271 4291
intro 4292
gen 714
mp 4 4293 4294"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((n2 = n0) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → ((n2 = n0) → False))))) :=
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
