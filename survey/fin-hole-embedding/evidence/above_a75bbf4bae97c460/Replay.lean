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
= 10 2
= 11 30
imp 43 44
imp 42 45
imp 24 46
all 47
all 48
all 49
all 50
all 51"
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
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
imp 166 83
imp 182 158
all 183
all 184
= 96 8
= 20 0
+ 96 20
= 188 11
imp 187 189
imp 186 190
all 191
all 192
all 193
all 194
+ 54 0
= 147 196
all 197
* 1 20
+ 199 0
= 8 200
imp 88 201
all 202
all 203
all 204
v n6
v n5
+ 206 207
= 208 20
+ 111 96
= 210 8
* 206 0
+ 212 111
* 207 0
+ 214 96
+ 213 215
+ 70 8
= 216 217
imp 211 218
imp 209 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
s 111
+ 228 0
= 229 207
imp 230 83
all 231
imp 232 83
= 8 96
imp 233 234
+ 207 0
= 236 111
imp 237 83
all 238
imp 239 83
s 96
= 8 241
imp 240 242
+ 241 0
= 244 207
imp 245 83
all 246
imp 247 83
= 0 20
imp 248 249
= 236 96
imp 251 83
all 252
imp 253 83
= 0 130
imp 254 255
imp 233 83
= 96 20
hyp
imp 248 83
= 97 111
imp 261 83
all 262
imp 263 83
= 236 8
imp 265 83
all 266
imp 267 83
= 11 207
imp 269 83
all 270
imp 271 83
= 111 0
imp 272 273
imp 268 274
spec 173 96 259
spec 275 20 276
= 244 111
imp 278 83
all 279
imp 280 83
imp 281 83
= 229 8
imp 283 83
all 284
imp 285 83
imp 286 83
= 11 111
imp 288 83
all 289
imp 290 83
imp 287 291
spec 184 20 259
spec 292 96 293
+ 8 20
+ 295 241
+ 296 111
s 297
+ 298 0
= 299 297
imp 300 83
all 301
imp 302 83
+ 16 130
+ 304 96
spec 143 305 259
+ 20 228
+ 307 8
+ 308 241
+ 309 0
= 310 297
imp 311 83
all 312
imp 313 83
= 299 309
imp 315 83
all 316
imp 317 83
+ 20 96
+ 319 228
+ 320 207
s 321
+ 322 0
s 207
+ 96 324
+ 325 20
+ 326 228
= 323 327
imp 328 83
all 329
imp 330 83
+ 327 0
= 332 8
imp 333 83
all 334
imp 335 83
= 323 8
imp 337 83
all 338
imp 339 83
imp 336 340
imp 331 341
+ 96 111
+ 343 324
+ 344 206
s 345
+ 346 0
= 347 20
imp 348 83
all 349
imp 350 83
= 347 8
imp 352 83
all 353
imp 354 83
imp 92 355
imp 351 356
all 357
+ 8 241
+ 359 0
+ 360 130
s 305
spec 109 362 259
spec 358 361 363
spec 342 305 364
+ 362 1
= 366 361
spec 316 1 259
+ 298 1
= 369 0
* 54 8
* 54 20
* 54 96
* 1 111
s 54
+ 374 375
+ 373 376
+ 372 377
+ 371 378
+ 55 379
= 0 309
= 309 0
+ 374 54
+ 373 383
+ 199 384
+ 371 385
+ 55 386
* 1 8
* 1 96
+ 389 383
+ 372 390
+ 388 391
+ 51 392
+ 387 393
+ 386 392
= 395 379
+ 54 1
= 397 54
* 54 111
* 1 207
+ 400 54
+ 399 401
+ 389 402
+ 372 403
+ 374 401
+ 373 405
+ 199 406
+ 404 407
+ 400 375
+ 399 409
+ 373 410
+ 372 411
= 408 412
+ 55 404
+ 51 407
+ 414 415
+ 55 412
= 416 417
imp 413 418
imp 398 419
* 54 207
* 1 206
+ 422 54
+ 421 423
+ 374 424
+ 373 425
+ 400 423
+ 399 427
+ 389 428
+ 426 429
= 430 8
+ 55 426
+ 51 429
+ 432 433
+ 55 8
= 434 435
imp 431 436
imp 398 437
all 438
= 397 20
* 54 206
v n7
* 1 442
+ 443 54
+ 441 444
+ 400 445
+ 399 446
+ 422 444
+ 421 448
+ 374 449
+ 447 450
= 451 8
+ 55 447
+ 51 450
+ 453 454
= 455 217
imp 452 456
imp 440 457
all 458
all 459
* 54 442
v n8
* 1 462
+ 463 54
+ 461 464
+ 422 465
+ 421 466
+ 467 96
= 468 8
+ 55 467
+ 51 96
+ 470 471
= 472 217
imp 469 473
imp 440 474
all 475
all 476
all 477
+ 55 111
+ 479 471
= 480 217
imp 211 481
imp 440 482
all 483
all 484
all 485
all 486
+ 54 207
= 488 20
+ 479 215
= 490 217
imp 211 491
imp 489 492
all 493
all 494
all 495
all 496
all 497
spec 226 54 259
spec 498 1 499
spec 487 386 500
spec 478 392 501
spec 460 54 502
spec 439 379 503
spec 420 0 504
spec 3 54 259
mp 398 505 506
+ 385 391
= 508 378
+ 403 406
= 510 411
+ 55 403
+ 51 406
+ 512 513
+ 55 411
= 514 515
imp 511 516
imp 398 517
+ 425 428
= 519 8
+ 55 425
+ 51 428
+ 521 522
= 523 435
imp 520 524
imp 398 525
all 526
+ 446 449
= 528 8
+ 55 446
+ 51 449
+ 530 531
= 532 217
imp 529 533
imp 440 534
all 535
all 536
+ 466 96
= 538 8
+ 55 466
+ 540 471
= 541 217
imp 539 542
imp 440 543
all 544
all 545
all 546
spec 487 385 500
spec 547 391 548
spec 537 54 549
spec 527 378 550
spec 518 8 551
mp 398 552 506
+ 384 390
= 554 377
+ 1 54
= 556 54
+ 402 405
= 558 410
+ 51 402
+ 55 405
+ 560 561
+ 55 410
= 562 563
imp 559 564
imp 557 565
+ 424 427
= 567 8
+ 51 424
+ 55 427
+ 569 570
= 571 435
imp 568 572
imp 557 573
all 574
= 556 20
+ 445 448
= 577 8
+ 51 445
+ 55 448
+ 579 580
= 581 217
imp 578 582
imp 576 583
all 584
all 585
+ 465 96
= 587 8
+ 51 465
+ 55 96
+ 589 590
= 591 217
imp 588 592
imp 576 593
all 594
all 595
all 596
+ 51 111
+ 598 590
= 599 217
imp 211 600
imp 576 601
all 602
all 603
all 604
all 605
+ 1 207
= 607 20
+ 598 215
= 609 217
imp 211 610
imp 608 611
all 612
all 613
all 614
all 615
all 616
spec 226 1 259
spec 617 54 618
spec 606 384 619
spec 597 390 620
spec 586 54 621
spec 575 377 622
spec 566 20 623
spec 6 54 259
mp 557 624 625
+ 383 383
= 627 376
+ 401 401
= 629 409
+ 55 401
+ 51 401
+ 631 632
+ 55 409
= 633 634
imp 630 635
imp 398 636
+ 423 423
= 638 8
+ 55 423
+ 51 423
+ 640 641
= 642 435
imp 639 643
imp 398 644
all 645
+ 444 444
= 647 8
+ 55 444
+ 51 444
+ 649 650
= 651 217
imp 648 652
imp 440 653
all 654
all 655
+ 464 96
= 657 8
+ 55 464
+ 659 471
= 660 217
imp 658 661
imp 440 662
all 663
all 664
all 665
spec 487 383 500
spec 666 383 667
spec 656 54 668
spec 646 376 669
spec 637 96 670
mp 398 671 506
+ 54 54
= 673 375
+ 1 1
= 675 1
+ 51 54
+ 677 677
+ 51 375
= 678 679
imp 674 680
imp 676 681
= 673 8
+ 51 8
= 678 684
imp 683 685
imp 676 686
all 687
= 675 20
= 678 217
imp 683 690
imp 689 691
all 692
all 693
+ 54 96
= 695 8
+ 677 471
= 697 217
imp 696 698
imp 689 699
all 700
all 701
all 702
+ 598 471
= 704 217
imp 211 705
imp 689 706
all 707
all 708
all 709
all 710
spec 617 1 618
spec 711 54 712
spec 703 54 713
spec 694 1 714
spec 688 375 715
spec 682 111 716
spec 3 1 259
mp 676 717 718
= 673 0
s 397
= 721 147
refl 721
law 723
subst 722 397 54 506 724
addS 54 1
law 726
subst 720 721 375 725 727
mp 674 719 728
mp 628 672 729
mp 555 626 730
mp 509 553 731
mp 396 507 732
= 130 393
= 360 387
+ 371 404
= 308 736
= 241 0
+ 736 0
= 309 739
imp 738 740
imp 737 741
= 326 8
= 228 0
= 327 11
imp 744 745
imp 743 746
all 747
s 206
+ 111 749
+ 750 96
= 751 8
+ 751 20
= 753 11
imp 187 754
imp 752 755
all 756
all 757
spec 194 360 259
spec 758 130 759
spec 748 387 760
spec 742 393 761
= 308 0
+ 51 386
+ 374 1
+ 389 765
+ 199 766
+ 388 767
+ 55 768
+ 764 769
+ 386 768
= 771 386
+ 400 1
+ 374 773
+ 389 774
+ 199 775
+ 404 776
= 777 404
+ 51 404
+ 55 776
+ 779 780
= 781 414
imp 778 782
imp 557 783
+ 422 1
+ 400 785
+ 374 786
+ 389 787
+ 426 788
= 789 8
+ 51 426
+ 55 788
+ 791 792
= 793 435
imp 790 794
imp 557 795
all 796
+ 443 1
+ 422 798
+ 400 799
+ 374 800
+ 447 801
= 802 8
+ 51 447
+ 55 801
+ 804 805
= 806 217
imp 803 807
imp 576 808
all 809
all 810
+ 51 467
+ 812 590
= 813 217
imp 469 814
imp 576 815
all 816
all 817
all 818
spec 606 386 619
spec 819 768 820
spec 811 54 821
spec 797 386 822
spec 784 0 823
mp 557 824 625
+ 385 767
= 826 385
+ 403 775
= 828 403
+ 51 775
+ 512 830
= 831 512
imp 829 832
imp 398 833
+ 425 787
= 835 8
+ 51 787
+ 521 837
= 838 435
imp 836 839
imp 398 840
all 841
+ 446 800
= 843 8
+ 51 800
+ 530 845
= 846 217
imp 844 847
imp 440 848
all 849
all 850
spec 547 767 548
spec 851 54 852
spec 842 385 853
spec 834 8 854
mp 398 855 506
+ 384 766
= 857 384
+ 402 774
= 859 402
+ 51 774
+ 560 861
= 862 560
imp 860 863
imp 676 864
+ 424 786
= 866 8
+ 51 786
+ 569 868
= 869 684
imp 867 870
imp 676 871
all 872
+ 445 799
= 874 8
+ 51 799
+ 579 876
= 877 217
imp 875 878
imp 689 879
all 880
all 881
+ 589 471
= 883 217
imp 588 884
imp 689 885
all 886
all 887
all 888
spec 711 384 712
spec 889 766 890
spec 882 1 891
spec 873 384 892
spec 865 20 893
mp 676 894 718
+ 383 765
= 896 383
+ 401 773
= 898 401
+ 51 773
+ 631 900
= 901 631
imp 899 902
imp 398 903
+ 423 785
= 905 8
+ 51 785
+ 640 907
= 908 435
imp 906 909
imp 398 910
all 911
+ 444 798
= 913 8
+ 51 798
+ 649 915
= 916 217
imp 914 917
imp 440 918
all 919
all 920
spec 666 765 667
spec 921 54 922
spec 912 383 923
spec 904 96 924
mp 398 925 506
+ 51 1
+ 677 927
= 928 677
imp 398 929
imp 676 930
= 397 8
= 928 684
imp 932 933
imp 676 934
all 935
= 928 217
imp 932 937
imp 689 938
all 939
all 940
spec 703 1 713
spec 941 1 942
spec 936 54 943
spec 931 111 944
mp 676 945 718
mp 398 946 506
mp 897 926 947
mp 858 895 948
mp 827 856 949
mp 772 825 950
= 0 769
= 359 764
+ 388 404
= 307 954
+ 954 0
= 308 956
imp 88 957
imp 955 958
= 325 8
= 326 11
imp 187 961
imp 960 962
all 963
= 750 8
+ 750 20
= 966 11
imp 187 967
imp 965 968
all 969
all 970
spec 194 359 259
spec 971 0 972
spec 964 764 973
spec 959 769 974
= 307 0
+ 371 767
+ 51 977
+ 388 385
+ 51 979
+ 978 980
+ 977 979
= 982 386
+ 372 775
+ 199 403
+ 984 985
= 986 404
+ 51 984
+ 51 985
+ 988 989
= 990 779
imp 987 991
imp 676 992
+ 373 787
+ 389 425
+ 994 995
= 996 8
+ 51 994
+ 51 995
+ 998 999
= 1000 684
imp 997 1001
imp 676 1002
all 1003
+ 399 800
+ 374 446
+ 1005 1006
= 1007 8
+ 51 1005
+ 51 1006
+ 1009 1010
= 1011 217
imp 1008 1012
imp 689 1013
all 1014
all 1015
+ 463 1
+ 443 1017
+ 422 1018
+ 421 1019
+ 1020 96
= 1021 8
+ 51 1020
+ 1023 471
= 1024 217
imp 1022 1025
imp 689 1026
all 1027
all 1028
all 1029
spec 711 977 712
spec 1030 979 1031
spec 1016 1 1032
spec 1004 386 1033
spec 993 0 1034
mp 676 1035 718
+ 767 385
= 1037 385
+ 775 403
= 1039 403
+ 55 775
+ 51 403
+ 1041 1042
= 1043 512
imp 1040 1044
imp 398 1045
+ 787 425
= 1047 8
+ 55 787
+ 51 425
+ 1049 1050
= 1051 435
imp 1048 1052
imp 398 1053
all 1054
+ 800 446
= 1056 8
+ 55 800
+ 51 446
+ 1058 1059
= 1060 217
imp 1057 1061
imp 440 1062
all 1063
all 1064
+ 1019 96
= 1066 8
+ 55 1019
+ 1068 471
= 1069 217
imp 1067 1070
imp 440 1071
all 1072
all 1073
all 1074
spec 487 767 500
spec 1075 385 1076
spec 1065 54 1077
spec 1055 385 1078
spec 1046 8 1079
mp 398 1080 506
+ 766 384
= 1082 384
+ 774 402
= 1084 402
+ 861 560
= 1086 560
imp 1085 1087
imp 676 1088
+ 786 424
= 1090 8
+ 868 569
= 1092 684
imp 1091 1093
imp 676 1094
all 1095
+ 799 445
= 1097 8
+ 876 579
= 1099 217
imp 1098 1100
imp 689 1101
all 1102
all 1103
+ 1018 96
= 1105 8
+ 51 1018
+ 1107 471
= 1108 217
imp 1106 1109
imp 689 1110
all 1111
all 1112
all 1113
spec 711 766 712
spec 1114 384 1115
spec 1104 1 1116
spec 1096 384 1117
spec 1089 20 1118
mp 676 1119 718
+ 765 383
= 1121 383
+ 773 401
= 1123 401
+ 900 631
= 1125 631
imp 1124 1126
imp 557 1127
+ 785 423
= 1129 8
+ 907 640
= 1131 435
imp 1130 1132
imp 557 1133
all 1134
+ 798 444
= 1136 8
+ 915 649
= 1138 217
imp 1137 1139
imp 576 1140
all 1141
all 1142
+ 1017 96
= 1144 8
+ 51 1017
+ 1146 590
= 1147 217
imp 1145 1148
imp 576 1149
all 1150
all 1151
all 1152
spec 606 765 619
spec 1153 383 1154
spec 1143 54 1155
spec 1135 383 1156
spec 1128 96 1157
mp 557 1158 625
+ 927 677
= 1160 677
imp 557 1161
imp 676 1162
= 556 8
= 1160 684
imp 1164 1165
imp 676 1166
all 1167
= 1160 217
imp 1164 1169
imp 689 1170
all 1171
all 1172
+ 1 96
= 1174 8
+ 927 471
= 1176 217
imp 1175 1177
imp 689 1178
all 1179
all 1180
all 1181
spec 711 1 712
spec 1182 54 1183
spec 1173 1 1184
spec 1168 54 1185
spec 1163 111 1186
mp 676 1187 718
mp 557 1188 625
mp 1122 1159 1189
mp 1083 1120 1190
mp 1038 1081 1191
mp 983 1036 1192
= 241 980
= 8 978
+ 388 984
= 20 1196
+ 1196 0
= 307 1198
imp 744 1199
imp 1197 1200
= 324 0
= 325 11
imp 1202 1203
imp 186 1204
all 1205
= 111 8
= 117 11
imp 187 1208
imp 1207 1209
all 1210
all 1211
spec 194 8 259
spec 1212 241 1213
spec 1206 978 1214
spec 1201 980 1215
= 0 1196
= 1196 0
+ 1 8
spec 6 8 259
+ 1 977
+ 1 984
= 1222 5
= 984 0
+ 8 1
add0 8
law 1226
+ 8 767
+ 20 775
= 1229 28
= 775 0
add0 1
law 1232
+ 1 766
+ 1 774
= 1235 5
= 774 0
+ 1 765
+ 1 773
= 1239 5
= 773 0
= 773 2
spec 52 111 259
refl 765
law 1244
subst 1242 374 1 1243 1245
subst 1241 675 1 1233 1246
refl 1238
law 1248
subst 1240 765 1 1247 1249
+ 0 773
= 774 1251
spec 52 96 259
refl 766
law 1254
subst 1252 389 1 1253 1255
subst 1237 1238 675 1250 1256
subst 1237 675 1 1233 1257
refl 1234
law 1259
subst 1236 766 1 1258 1260
+ 0 774
= 775 1262
spec 52 20 259
refl 767
law 1265
subst 1263 199 1 1264 1266
subst 1231 1234 675 1261 1267
subst 1231 675 1 1233 1268
refl 1228
law 1270
subst 1230 767 1 1269 1271
+ 0 775
= 984 1273
spec 56 8 259
refl 977
law 1276
subst 1274 371 8 1275 1277
subst 1224 1228 1225 1272 1278
subst 1224 1225 8 1227 1279
refl 1221
law 1281
subst 1223 977 8 1280 1282
+ 0 984
= 1196 1284
spec 52 0 259
refl 978
law 1287
subst 1285 51 1 1286 1288
subst 1218 1221 1219 1283 1289
subst 1218 1219 8 1220 1290
subst 1217 978 8 1291 1288
mp 1195 1216 1292
+ 54 111
= 1294 0
+ 199 390
+ 388 1296
+ 51 1297
+ 373 765
+ 199 1299
+ 388 1300
+ 51 1301
+ 1298 1302
+ 1297 1301
= 1304 979
+ 389 405
+ 199 1306
+ 399 773
+ 389 1308
+ 199 1309
+ 1307 1310
= 1311 985
+ 51 1307
+ 51 1310
+ 1313 1314
= 1315 989
imp 1312 1316
imp 676 1317
+ 374 427
+ 389 1319
+ 421 785
+ 374 1321
+ 389 1322
+ 1320 1323
= 1324 8
+ 51 1320
+ 51 1323
+ 1326 1327
= 1328 684
imp 1325 1329
imp 676 1330
all 1331
+ 400 448
+ 374 1333
+ 441 798
+ 400 1335
+ 374 1336
+ 1334 1337
= 1338 8
+ 51 1334
+ 51 1337
+ 1340 1341
= 1342 217
imp 1339 1343
imp 689 1344
all 1345
all 1346
+ 443 464
+ 422 1348
+ 400 1349
+ 1350 96
= 1351 8
+ 51 1350
+ 1353 471
= 1354 217
imp 1352 1355
imp 689 1356
all 1357
all 1358
all 1359
spec 711 1297 712
spec 1360 1301 1361
spec 1347 1 1362
spec 1332 979 1363
spec 1318 0 1364
mp 676 1365 718
+ 1296 1300
= 1367 385
+ 1306 1309
= 1369 403
+ 51 1306
+ 51 1309
+ 1371 1372
= 1373 1042
imp 1370 1374
imp 676 1375
+ 1319 1322
= 1377 8
+ 51 1319
+ 51 1322
+ 1379 1380
= 1381 684
imp 1378 1382
imp 676 1383
all 1384
+ 1333 1336
= 1386 8
+ 51 1333
+ 51 1336
+ 1388 1389
= 1390 217
imp 1387 1391
imp 689 1392
all 1393
all 1394
+ 1349 96
= 1396 8
+ 51 1349
+ 1398 471
= 1399 217
imp 1397 1400
imp 689 1401
all 1402
all 1403
all 1404
spec 711 1296 712
spec 1405 1300 1406
spec 1395 1 1407
spec 1385 385 1408
spec 1376 8 1409
mp 676 1410 718
+ 390 1299
= 1412 384
+ 405 1308
= 1414 402
+ 51 405
+ 51 1308
+ 1416 1417
= 1418 560
imp 1415 1419
imp 676 1420
+ 427 1321
= 1422 8
+ 51 427
+ 51 1321
+ 1424 1425
= 1426 684
imp 1423 1427
imp 676 1428
all 1429
+ 448 1335
= 1431 8
+ 51 448
+ 51 1335
+ 1433 1434
= 1435 217
imp 1432 1436
imp 689 1437
all 1438
all 1439
+ 1348 96
= 1441 8
+ 51 1348
+ 1443 471
= 1444 217
imp 1442 1445
imp 689 1446
all 1447
all 1448
all 1449
spec 711 390 712
spec 1450 1299 1451
spec 1440 1 1452
spec 1430 384 1453
spec 1421 20 1454
mp 676 1455 718
+ 55 773
+ 632 1457
= 1458 631
imp 899 1459
imp 557 1460
+ 55 785
+ 641 1462
= 1463 435
imp 906 1464
imp 557 1465
all 1466
+ 55 798
+ 650 1468
= 1469 217
imp 914 1470
imp 576 1471
all 1472
all 1473
+ 51 464
+ 1475 590
= 1476 217
imp 658 1477
imp 576 1478
all 1479
all 1480
all 1481
spec 606 383 619
spec 1482 765 1483
spec 1474 54 1484
spec 1467 383 1485
spec 1461 96 1486
mp 557 1487 625
mp 897 1488 947
mp 1413 1456 1489
mp 1368 1411 1490
mp 1305 1366 1491
= 96 1302
= 54 1298
+ 388 1307
= 54 1495
+ 1495 0
= 1294 1497
imp 273 1498
imp 1496 1499
= 54 8
= 207 0
= 488 11
imp 1502 1503
imp 1501 1504
all 1505
+ 54 20
= 1507 11
imp 187 1508
imp 1501 1509
all 1510
all 1511
spec 194 54 259
spec 1512 96 1513
spec 1506 1298 1514
spec 1500 1302 1515
= 54 1297
= 54 0
+ 388 0
= 54 1519
imp 1518 1520
spec 204 0 259
spec 203 54 1522
spec 1521 1297 1523
= 54 1296
= 54 200
imp 1518 1526
+ 389 0
= 8 1528
imp 88 1529
all 1530
spec 204 8 259
spec 1531 54 1532
spec 1527 1296 1533
= 54 390
= 54 1528
imp 1518 1536
+ 374 0
= 8 1538
imp 88 1539
all 1540
spec 204 20 259
spec 1541 54 1542
spec 1537 390 1543
= 54 383
= 54 1538
imp 1518 1546
+ 400 0
= 8 1548
imp 88 1549
all 1550
spec 204 96 259
spec 1551 54 1552
spec 1547 383 1553
= 54 54
= 54 1548
imp 1518 1556
+ 422 0
= 8 1558
imp 88 1559
all 1560
spec 204 111 259
spec 1561 54 1562
spec 1557 54 1563
refl 54
law 1565
mp 1555 1564 1566
mp 1545 1554 1567
mp 1535 1544 1568
mp 1525 1534 1569
mp 1517 1524 1570
mp 1494 1516 1571
+ 388 1310
= 0 1573
= 1573 0
spec 6 96 259
+ 1 1301
+ 1 1310
= 1578 5
= 1310 0
+ 1 1300
+ 1 1309
= 1582 5
= 1309 0
+ 1 1299
+ 1 1308
= 1586 5
= 1308 0
+ 96 1
add0 96
law 1590
+ 96 765
+ 111 773
= 1593 112
refl 1592
law 1595
subst 1594 765 1 1247 1596
= 1308 1251
spec 56 96 259
refl 1299
law 1600
subst 1598 373 96 1599 1601
subst 1588 1592 1589 1597 1602
subst 1588 1589 96 1591 1603
refl 1585
law 1605
subst 1587 1299 96 1604 1606
+ 0 1308
= 1309 1608
refl 1300
law 1610
subst 1609 199 1 1264 1611
subst 1584 1585 1174 1607 1612
subst 1584 1174 96 1576 1613
refl 1581
law 1615
subst 1583 1300 96 1614 1616
+ 0 1309
= 1310 1618
spec 52 8 259
refl 1301
law 1621
subst 1619 388 1 1620 1622
subst 1580 1581 1174 1617 1623
subst 1580 1174 96 1576 1624
refl 1577
law 1626
subst 1579 1301 96 1625 1627
+ 0 1310
= 1573 1629
refl 1302
law 1631
subst 1630 51 1 1286 1632
subst 1575 1577 1174 1628 1633
subst 1575 1174 96 1576 1634
subst 1574 1302 96 1635 1632
mp 1493 1572 1636
subst 1295 1303 980 1492 1637
spec 197 96 259
subst 744 695 980 1638 1639
mp 1194 1293 1640
subst 976 981 764 1193 1641
mp 953 975 1642
+ 371 776
= 0 1644
= 1644 0
add0 0
law 1647
+ 0 768
+ 8 776
= 1650 11
= 776 0
+ 1 767
+ 1 775
= 1654 5
refl 1653
law 1656
subst 1655 767 1 1269 1657
= 776 1273
refl 768
law 1660
subst 1659 388 1 1620 1661
subst 1652 1653 675 1658 1662
subst 1652 675 1 1233 1663
refl 1649
law 1665
subst 1651 768 1 1664 1666
+ 0 776
= 1644 1668
spec 56 0 259
refl 769
law 1671
subst 1669 55 0 1670 1672
subst 1646 1649 2 1667 1673
subst 1646 2 0 1648 1674
subst 1645 769 0 1675 1672
mp 952 1643 1676
subst 763 770 387 951 1677
mp 735 762 1678
= 695 0
+ 372 766
+ 388 1681
+ 51 1682
+ 1298 1683
+ 1297 1682
= 1685 392
+ 373 774
+ 199 1687
+ 1307 1688
= 1689 407
+ 51 1688
+ 1313 1691
= 1692 415
imp 1690 1693
imp 676 1694
+ 399 786
+ 389 1696
+ 1320 1697
= 1698 8
+ 51 1697
+ 1326 1700
= 1701 684
imp 1699 1702
imp 676 1703
all 1704
+ 421 799
+ 374 1706
+ 1334 1707
= 1708 8
+ 51 1707
+ 1340 1710
= 1711 217
imp 1709 1712
imp 689 1713
all 1714
all 1715
spec 1360 1682 1361
spec 1716 1 1717
spec 1705 392 1718
spec 1695 0 1719
mp 676 1720 718
+ 1296 1681
= 1722 391
+ 1306 1687
= 1724 406
+ 51 1687
+ 1371 1726
= 1727 513
imp 1725 1728
imp 676 1729
+ 1319 1696
= 1731 8
+ 51 1696
+ 1379 1733
= 1734 684
imp 1732 1735
imp 676 1736
all 1737
+ 1333 1706
= 1739 8
+ 51 1706
+ 1388 1741
= 1742 217
imp 1740 1743
imp 689 1744
all 1745
all 1746
spec 1405 1681 1406
spec 1747 1 1748
spec 1738 391 1749
spec 1730 8 1750
mp 676 1751 718
+ 390 766
= 1753 390
+ 405 774
= 1755 405
+ 55 774
+ 1416 1757
= 1758 561
imp 1756 1759
imp 557 1760
+ 427 786
= 1762 8
+ 55 786
+ 1424 1764
= 1765 435
imp 1763 1766
imp 557 1767
all 1768
+ 448 799
= 1770 8
+ 55 799
+ 1433 1772
= 1773 217
imp 1771 1774
imp 576 1775
all 1776
all 1777
+ 1443 590
= 1779 217
imp 1442 1780
imp 576 1781
all 1782
all 1783
all 1784
spec 606 390 619
spec 1785 766 1786
spec 1778 54 1787
spec 1769 390 1788
spec 1761 20 1789
mp 557 1790 625
+ 632 900
= 1792 632
imp 899 1793
imp 676 1794
+ 641 907
= 1796 684
imp 906 1797
imp 676 1798
all 1799
+ 650 915
= 1801 217
imp 914 1802
imp 689 1803
all 1804
all 1805
+ 1475 471
= 1807 217
imp 658 1808
imp 689 1809
all 1810
all 1811
all 1812
spec 711 383 712
spec 1813 765 1814
spec 1806 1 1815
spec 1800 383 1816
spec 1795 96 1817
mp 676 1818 718
mp 897 1819 947
mp 1754 1791 1820
mp 1723 1752 1821
mp 1686 1721 1822
= 20 1683
= 96 0
= 695 1497
imp 1825 1826
imp 1496 1827
= 1294 11
imp 273 1829
imp 1501 1830
all 1831
spec 1512 20 1513
spec 1832 1298 1833
spec 1828 1683 1834
mp 1494 1835 1571
+ 388 1688
= 0 1837
= 1837 0
+ 1 20
spec 6 20 259
+ 1 1682
+ 1 1688
= 1843 5
= 1688 0
+ 1 1681
+ 1 1687
= 1847 5
= 1687 0
+ 20 1
add0 20
law 1851
+ 20 766
+ 96 774
= 1854 97
refl 1853
law 1856
subst 1855 766 1 1258 1857
= 1687 1262
spec 56 20 259
refl 1681
law 1861
subst 1859 372 20 1860 1862
subst 1849 1853 1850 1858 1863
subst 1849 1850 20 1852 1864
refl 1846
law 1866
subst 1848 1681 20 1865 1867
+ 0 1687
= 1688 1869
refl 1682
law 1871
subst 1870 388 1 1620 1872
subst 1845 1846 1840 1868 1873
subst 1845 1840 20 1841 1874
refl 1842
law 1876
subst 1844 1682 20 1875 1877
+ 0 1688
= 1837 1879
refl 1683
law 1881
subst 1880 51 1 1286 1882
subst 1839 1842 1840 1878 1883
subst 1839 1840 20 1841 1884
subst 1838 1683 20 1885 1882
mp 1824 1836 1886
subst 1680 1684 393 1823 1887
spec 197 20 259
subst 738 1507 393 1888 1889
mp 734 1679 1890
subst 382 394 380 733 1891
refl 361
law 1893
subst 381 361 380 1892 1894
+ 51 768
+ 380 1896
+ 379 768
= 1898 379
+ 412 776
= 1900 412
+ 51 776
+ 417 1902
= 1903 417
imp 1901 1904
imp 398 1905
+ 422 375
+ 421 1907
+ 399 1908
+ 373 1909
+ 1910 788
= 1911 8
+ 55 1910
+ 51 788
+ 1913 1914
= 1915 435
imp 1912 1916
imp 398 1917
all 1918
+ 443 375
+ 441 1920
+ 421 1921
+ 399 1922
+ 1923 801
= 1924 8
+ 55 1923
+ 51 801
+ 1926 1927
= 1928 217
imp 1925 1929
imp 440 1930
all 1931
all 1932
+ 463 375
+ 461 1934
+ 441 1935
+ 421 1936
+ 1937 96
= 1938 8
+ 55 1937
+ 1940 471
= 1941 217
imp 1939 1942
imp 440 1943
all 1944
all 1945
all 1946
spec 487 379 500
spec 1947 768 1948
spec 1933 54 1949
spec 1919 379 1950
spec 1906 0 1951
mp 398 1952 506
+ 378 767
= 1954 378
+ 411 775
= 1956 411
+ 515 830
= 1958 515
imp 1957 1959
imp 398 1960
+ 1909 787
= 1962 8
+ 55 1909
+ 1964 837
= 1965 435
imp 1963 1966
imp 398 1967
all 1968
+ 1922 800
= 1970 8
+ 55 1922
+ 1972 845
= 1973 217
imp 1971 1974
imp 440 1975
all 1976
all 1977
+ 1936 96
= 1979 8
+ 55 1936
+ 1981 471
= 1982 217
imp 1980 1983
imp 440 1984
all 1985
all 1986
all 1987
spec 487 378 500
spec 1988 767 1989
spec 1978 54 1990
spec 1969 378 1991
spec 1961 8 1992
mp 398 1993 506
+ 377 766
= 1995 377
+ 410 774
= 1997 410
+ 563 861
= 1999 563
imp 1998 2000
imp 398 2001
+ 1908 786
= 2003 8
+ 55 1908
+ 2005 868
= 2006 435
imp 2004 2007
imp 398 2008
all 2009
+ 1921 799
= 2011 8
+ 55 1921
+ 2013 876
= 2014 217
imp 2012 2015
imp 440 2016
all 2017
all 2018
+ 1935 96
= 2020 8
+ 55 1935
+ 2022 471
= 2023 217
imp 2021 2024
imp 440 2025
all 2026
all 2027
all 2028
spec 487 377 500
spec 2029 766 2030
spec 2019 54 2031
spec 2010 377 2032
spec 2002 20 2033
mp 398 2034 506
+ 376 765
= 2036 376
+ 409 773
= 2038 409
+ 634 900
= 2040 634
imp 2039 2041
imp 398 2042
+ 1907 785
= 2044 8
+ 55 1907
+ 2046 907
= 2047 435
imp 2045 2048
imp 398 2049
all 2050
+ 1920 798
= 2052 8
+ 55 1920
+ 2054 915
= 2055 217
imp 2053 2056
imp 440 2057
all 2058
all 2059
+ 1934 96
= 2061 8
+ 55 1934
+ 2063 471
= 2064 217
imp 2062 2065
imp 440 2066
all 2067
all 2068
all 2069
spec 487 376 500
spec 2070 765 2071
spec 2060 54 2072
spec 2051 376 2073
spec 2043 96 2074
mp 398 2075 506
+ 375 1
= 2077 375
+ 679 927
= 2079 679
imp 2078 2080
imp 676 2081
= 2077 8
= 2079 684
imp 2083 2084
imp 676 2085
all 2086
= 2079 217
imp 2083 2088
imp 689 2089
all 2090
all 2091
+ 375 96
= 2093 8
+ 679 471
= 2095 217
imp 2094 2096
imp 689 2097
all 2098
all 2099
all 2100
spec 711 375 712
spec 2101 1 2102
spec 2092 1 2103
spec 2087 375 2104
spec 2082 111 2105
mp 676 2106 718
spec 3 375 259
mp 2078 2107 2108
mp 2037 2076 2109
mp 1996 2035 2110
mp 1955 1994 2111
mp 1899 1953 2112
= 1 1896
= 362 380
+ 371 412
= 298 2116
= 1 0
+ 2116 0
= 369 2119
imp 2118 2120
imp 2117 2121
= 322 8
+ 322 1
= 2124 11
imp 2118 2125
imp 2123 2126
all 2127
= 346 8
+ 346 20
= 2130 11
imp 187 2131
imp 2129 2132
all 2133
all 2134
spec 194 362 259
spec 2135 1 2136
spec 2128 380 2137
spec 2122 1896 2138
= 298 0
+ 54 305
+ 54 297
= 2142 0
+ 372 384
+ 371 2144
+ 55 2145
+ 1298 2146
+ 1297 2145
= 2148 379
+ 373 402
+ 372 2150
+ 1307 2151
= 2152 412
+ 55 2151
+ 1313 2154
= 2155 417
imp 2153 2156
imp 557 2157
+ 399 424
+ 373 2159
+ 1320 2160
= 2161 8
+ 55 2160
+ 1326 2163
= 2164 435
imp 2162 2165
imp 557 2166
all 2167
+ 421 445
+ 399 2169
+ 1334 2170
= 2171 8
+ 55 2170
+ 1340 2173
= 2174 217
imp 2172 2175
imp 576 2176
all 2177
all 2178
+ 1353 590
= 2180 217
imp 1352 2181
imp 576 2182
all 2183
all 2184
all 2185
spec 606 1297 619
spec 2186 2145 2187
spec 2179 54 2188
spec 2168 379 2189
spec 2158 0 2190
mp 557 2191 625
+ 1296 2144
= 2193 378
+ 1306 2150
= 2195 411
+ 55 2150
+ 1371 2197
= 2198 515
imp 2196 2199
imp 557 2200
+ 1319 2159
= 2202 8
+ 55 2159
+ 1379 2204
= 2205 435
imp 2203 2206
imp 557 2207
all 2208
+ 1333 2169
= 2210 8
+ 55 2169
+ 1388 2212
= 2213 217
imp 2211 2214
imp 576 2215
all 2216
all 2217
+ 1398 590
= 2219 217
imp 1397 2220
imp 576 2221
all 2222
all 2223
all 2224
spec 606 1296 619
spec 2225 2144 2226
spec 2218 54 2227
spec 2209 378 2228
spec 2201 8 2229
mp 557 2230 625
+ 390 384
= 2232 377
+ 405 402
= 2234 410
+ 55 402
+ 1416 2236
= 2237 563
imp 2235 2238
imp 557 2239
+ 427 424
= 2241 8
+ 55 424
+ 1424 2243
= 2244 435
imp 2242 2245
imp 557 2246
all 2247
+ 448 445
= 2249 8
+ 55 445
+ 1433 2251
= 2252 217
imp 2250 2253
imp 576 2254
all 2255
all 2256
spec 1785 384 1786
spec 2257 54 2258
spec 2248 377 2259
spec 2240 20 2260
mp 557 2261 625
+ 632 631
= 2263 634
imp 630 2264
imp 557 2265
+ 641 640
= 2267 435
imp 639 2268
imp 557 2269
all 2270
+ 650 649
= 2272 217
imp 648 2273
imp 576 2274
all 2275
all 2276
spec 1482 383 1483
spec 2277 54 2278
spec 2271 376 2279
spec 2266 96 2280
mp 557 2281 625
mp 628 2282 729
mp 2233 2262 2283
mp 2194 2231 2284
mp 2149 2192 2285
= 305 2146
= 297 0
= 2142 1497
imp 2288 2289
imp 1496 2290
= 321 0
+ 54 321
= 2293 11
imp 2292 2294
imp 1501 2295
all 2296
spec 1512 305 1513
spec 2297 1298 2298
spec 2291 2146 2299
mp 1494 2300 1571
+ 371 391
+ 55 2302
+ 2303 1302
+ 2302 1301
= 2305 2145
+ 372 406
+ 2307 1310
= 2308 2151
+ 55 2307
+ 2310 1314
= 2311 2154
imp 2309 2312
imp 398 2313
+ 373 428
+ 2315 1323
= 2316 8
+ 55 2315
+ 2318 1327
= 2319 435
imp 2317 2320
imp 398 2321
all 2322
+ 399 449
+ 2324 1337
= 2325 8
+ 55 2324
+ 2327 1341
= 2328 217
imp 2326 2329
imp 440 2330
all 2331
all 2332
+ 441 1348
+ 421 2334
+ 2335 96
= 2336 8
+ 55 2335
+ 2338 471
= 2339 217
imp 2337 2340
imp 440 2341
all 2342
all 2343
all 2344
spec 487 2302 500
spec 2345 1301 2346
spec 2333 54 2347
spec 2323 2145 2348
spec 2314 0 2349
mp 398 2350 506
+ 391 1300
= 2352 2144
+ 406 1309
= 2354 2150
+ 55 406
+ 2356 1372
= 2357 2197
imp 2355 2358
imp 398 2359
+ 428 1322
= 2361 8
+ 55 428
+ 2363 1380
= 2364 435
imp 2362 2365
imp 398 2366
all 2367
+ 449 1336
= 2369 8
+ 55 449
+ 2371 1389
= 2372 217
imp 2370 2373
imp 440 2374
all 2375
all 2376
+ 2334 96
= 2378 8
+ 55 2334
+ 2380 471
= 2381 217
imp 2379 2382
imp 440 2383
all 2384
all 2385
all 2386
spec 487 391 500
spec 2387 1300 2388
spec 2377 54 2389
spec 2368 2144 2390
spec 2360 8 2391
mp 398 2392 506
+ 561 1417
= 2394 2236
imp 1415 2395
imp 398 2396
+ 570 1425
= 2398 435
imp 1423 2399
imp 398 2400
all 2401
+ 580 1434
= 2403 217
imp 1432 2404
imp 440 2405
all 2406
all 2407
+ 55 1348
+ 2409 471
= 2410 217
imp 1442 2411
imp 440 2412
all 2413
all 2414
all 2415
spec 487 390 500
spec 2416 1299 2417
spec 2408 54 2418
spec 2402 384 2419
spec 2397 20 2420
mp 398 2421 506
mp 1413 2422 1489
mp 2353 2393 2423
mp 2306 2351 2424
= 304 2303
+ 371 2307
= 296 2427
+ 2427 0
= 297 2429
imp 273 2430
imp 2428 2431
= 320 8
= 321 11
imp 1502 2434
imp 2433 2435
all 2436
= 344 8
+ 344 20
= 2439 11
imp 187 2440
imp 2438 2441
all 2442
all 2443
spec 194 304 259
spec 2444 96 2445
spec 2437 2303 2446
spec 2432 1302 2447
= 296 0
+ 55 977
+ 2450 393
+ 977 392
= 2452 2302
+ 984 407
= 2454 2307
+ 55 984
+ 2456 415
= 2457 2310
imp 2455 2458
imp 398 2459
+ 994 429
= 2461 8
+ 55 994
+ 2463 433
= 2464 435
imp 2462 2465
imp 398 2466
all 2467
+ 1005 450
= 2469 8
+ 55 1005
+ 2471 454
= 2472 217
imp 2470 2473
imp 440 2474
all 2475
all 2476
+ 55 1020
+ 2478 471
= 2479 217
imp 1022 2480
imp 440 2481
all 2482
all 2483
all 2484
spec 487 977 500
spec 2485 392 2486
spec 2477 54 2487
spec 2468 2302 2488
spec 2460 0 2489
mp 398 2490 506
+ 767 391
= 2492 391
+ 775 406
= 2494 406
+ 1041 513
= 2496 2356
imp 2495 2497
imp 398 2498
+ 787 428
= 2500 8
+ 1049 522
= 2502 435
imp 2501 2503
imp 398 2504
all 2505
+ 800 449
= 2507 8
+ 1058 531
= 2509 217
imp 2508 2510
imp 440 2511
all 2512
all 2513
spec 1075 391 1076
spec 2514 54 2515
spec 2506 391 2516
spec 2499 8 2517
mp 398 2518 506
+ 766 390
= 2520 390
+ 774 405
= 2522 405
+ 861 561
= 2524 561
imp 2523 2525
imp 557 2526
+ 786 427
= 2528 8
+ 868 570
= 2530 435
imp 2529 2531
imp 557 2532
all 2533
+ 799 448
= 2535 8
+ 876 580
= 2537 217
imp 2536 2538
imp 576 2539
all 2540
all 2541
+ 1107 590
= 2543 217
imp 1106 2544
imp 576 2545
all 2546
all 2547
all 2548
spec 606 766 619
spec 2549 390 2550
spec 2542 54 2551
spec 2534 390 2552
spec 2527 20 2553
mp 557 2554 625
+ 900 632
= 2556 632
imp 1124 2557
imp 676 2558
+ 907 641
= 2560 684
imp 1130 2561
imp 676 2562
all 2563
+ 915 650
= 2565 217
imp 1137 2566
imp 689 2567
all 2568
all 2569
+ 1146 471
= 2571 217
imp 1145 2572
imp 689 2573
all 2574
all 2575
all 2576
spec 711 765 712
spec 2577 383 2578
spec 2570 1 2579
spec 2564 383 2580
spec 2559 96 2581
mp 676 2582 718
mp 1122 2583 1189
mp 2521 2555 2584
mp 2493 2519 2585
mp 2453 2491 2586
= 16 2450
+ 371 984
= 295 2589
+ 2589 0
= 296 2591
imp 738 2592
imp 2590 2593
= 319 8
= 320 11
imp 744 2596
imp 2595 2597
all 2598
= 343 8
+ 343 20
= 2601 11
imp 187 2602
imp 2600 2603
all 2604
all 2605
spec 194 16 259
spec 2606 130 2607
spec 2599 2450 2608
spec 2594 393 2609
= 295 0
+ 769 978
+ 768 977
= 2613 977
+ 776 984
= 2615 984
+ 780 988
= 2617 2456
imp 2616 2618
imp 398 2619
+ 788 994
= 2621 8
+ 792 998
= 2623 435
imp 2622 2624
imp 398 2625
all 2626
+ 801 1005
= 2628 8
+ 805 1009
= 2630 217
imp 2629 2631
imp 440 2632
all 2633
all 2634
+ 400 1019
+ 2636 96
= 2637 8
+ 55 2636
+ 2639 471
= 2640 217
imp 2638 2641
imp 440 2642
all 2643
all 2644
all 2645
spec 487 768 500
spec 2646 977 2647
spec 2635 54 2648
spec 2627 977 2649
spec 2620 0 2650
mp 398 2651 506
+ 767 767
= 2653 767
+ 775 775
= 2655 775
+ 830 1041
= 2657 1041
imp 2656 2658
imp 557 2659
+ 787 787
= 2661 8
+ 837 1049
= 2663 435
imp 2662 2664
imp 557 2665
all 2666
+ 800 800
= 2668 8
+ 845 1058
= 2670 217
imp 2669 2671
imp 576 2672
all 2673
all 2674
+ 51 1019
+ 2676 590
= 2677 217
imp 1067 2678
imp 576 2679
all 2680
all 2681
all 2682
spec 606 767 619
spec 2683 767 2684
spec 2675 54 2685
spec 2667 767 2686
spec 2660 8 2687
mp 557 2688 625
+ 766 766
= 2690 766
+ 774 774
= 2692 774
+ 861 861
= 2694 861
imp 2693 2695
imp 676 2696
+ 786 786
= 2698 8
+ 868 868
= 2700 684
imp 2699 2701
imp 676 2702
all 2703
+ 799 799
= 2705 8
+ 876 876
= 2707 217
imp 2706 2708
imp 689 2709
all 2710
all 2711
spec 1114 766 1115
spec 2712 1 2713
spec 2704 766 2714
spec 2697 20 2715
mp 676 2716 718
+ 765 765
= 2718 765
+ 773 773
= 2720 773
+ 900 900
= 2722 900
imp 2721 2723
imp 676 2724
+ 785 785
= 2726 8
+ 907 907
= 2728 684
imp 2727 2729
imp 676 2730
all 2731
+ 798 798
= 2733 8
+ 915 915
= 2735 217
imp 2734 2736
imp 689 2737
all 2738
all 2739
spec 2577 765 2578
spec 2740 1 2741
spec 2732 765 2742
spec 2725 96 2743
mp 676 2744 718
+ 927 927
= 2746 927
imp 676 2747
imp 676 2748
= 675 8
= 2746 684
imp 2750 2751
imp 676 2752
all 2753
= 2746 217
imp 2750 2755
imp 689 2756
all 2757
all 2758
spec 1182 1 1183
spec 2759 1 2760
spec 2754 1 2761
spec 2749 111 2762
mp 676 2763 718
mp 676 2764 718
mp 2719 2745 2765
mp 2691 2717 2766
mp 2654 2689 2767
mp 2614 2652 2768
= 8 1644
+ 1644 0
= 295 2771
imp 187 2772
imp 2770 2773
= 319 11
imp 1825 2775
imp 40 2776
all 2777
spec 194 0 259
spec 193 8 2779
spec 2778 769 2780
spec 2774 978 2781
mp 952 2782 1676
mp 1195 2783 1292
subst 2611 2612 2450 2769 2784
mp 2588 2610 2785
mp 734 2786 1890
subst 2449 2451 2303 2587 2787
mp 2426 2448 2788
mp 1493 2789 1636
subst 2288 2304 2146 2425 2790
mp 2287 2301 2791
subst 2143 2147 380 2286 2792
spec 197 305 259
subst 2140 2141 380 2793 2794
mp 2115 2139 2795
= 1 768
= 1 1519
imp 2118 2798
spec 203 1 1522
spec 2799 768 2800
= 1 767
= 1 200
imp 2118 2803
spec 1531 1 1532
spec 2804 767 2805
= 1 766
= 1 1528
imp 2118 2808
spec 1541 1 1542
spec 2809 766 2810
= 1 765
= 1 1538
imp 2118 2813
spec 1551 1 1552
spec 2814 765 2815
= 1 1
= 1 1548
imp 2118 2818
spec 1561 1 1562
spec 2819 1 2820
refl 1
law 2822
mp 2817 2821 2823
mp 2812 2816 2824
mp 2807 2811 2825
mp 2802 2806 2826
mp 2797 2801 2827
mp 2114 2796 2828
subst 370 1897 380 2113 2829
subst 370 380 361 1895 2830
mp 367 368 2831
intro 2832
mp 318 365 2833
+ 308 0
= 2835 296
imp 2836 83
all 2837
imp 2838 83
+ 326 0
= 2840 320
imp 2841 83
all 2842
imp 2843 83
+ 320 8
= 332 2845
imp 2846 83
all 2847
imp 2848 83
imp 286 2849
imp 2844 2850
+ 751 0
= 2852 344
imp 2853 83
all 2854
imp 2855 83
+ 753 0
+ 344 8
= 2857 2858
imp 2859 83
all 2860
imp 2861 83
imp 92 2862
imp 2856 2863
all 2864
s 442
+ 207 2866
+ 2867 111
+ 2868 0
= 2869 96
imp 2870 83
all 2871
imp 2872 83
+ 2868 20
+ 2874 0
= 2875 119
imp 2876 83
all 2877
imp 2878 83
imp 92 2879
imp 2873 2880
all 2881
all 2882
spec 128 360 259
spec 2883 304 2884
spec 2865 130 2885
spec 2851 96 2886
= 11 241
imp 2888 83
all 2889
imp 2890 83
+ 307 0
= 2892 295
imp 2893 83
all 2894
imp 2895 83
+ 325 0
= 2897 319
imp 2898 83
all 2899
imp 2900 83
+ 319 8
= 2840 2902
imp 2903 83
all 2904
imp 2905 83
imp 92 2906
imp 2901 2907
+ 750 0
= 2909 343
imp 2910 83
all 2911
imp 2912 83
+ 966 0
+ 343 8
= 2914 2915
imp 2916 83
all 2917
imp 2918 83
imp 92 2919
imp 2913 2920
all 2921
+ 2867 0
= 2923 96
imp 2924 83
all 2925
imp 2926 83
+ 2867 20
+ 2928 0
= 2929 119
imp 2930 83
all 2931
imp 2932 83
imp 92 2933
imp 2927 2934
all 2935
all 2936
spec 128 359 259
spec 2937 16 2938
spec 2922 0 2939
spec 2908 130 2940
= 229 20
imp 2942 83
all 2943
imp 2944 83
+ 324 0
= 2946 8
imp 2947 83
all 2948
imp 2949 83
= 2897 21
imp 2951 83
all 2952
imp 2953 83
imp 2950 2954
imp 101 2955
+ 207 20
+ 2957 0
= 2958 119
imp 2959 83
all 2960
imp 2961 83
imp 92 2962
imp 254 2963
all 2964
all 2965
spec 128 8 259
spec 2966 0 2967
spec 126 241 2968
spec 2956 8 2969
imp 187 105
spec 94 8 259
spec 2971 0 2972
mp 88 2973 259
mp 92 2970 2974
= 241 8
imp 744 2950
spec 94 241 259
spec 2977 8 2978
refl 8
law 2980
subst 249 8 241 259 2981
mp 2976 2979 2982
mp 2945 2975 2983
mp 2896 2941 2984
spec 94 0 259
spec 93 130 2986
mp 255 2987 259
mp 2891 2985 2988
mp 2839 2887 2989
mp 281 2990 259
mp 314 2834 2991
mp 303 306 2992
intro 2993
mp 282 294 2994
mp 116 277 2995
= 229 96
imp 2997 83
all 2998
imp 2999 83
imp 3000 83
imp 2950 83
imp 3002 272
spec 184 96 259
spec 3003 20 3004
+ 308 96
s 3006
+ 3007 0
= 3008 3006
imp 3009 83
all 3010
imp 3011 83
+ 360 20
spec 143 3013 259
+ 296 228
+ 3015 0
= 3016 3006
imp 3017 83
all 3018
imp 3019 83
= 3008 3015
imp 3021 83
all 3022
imp 3023 83
+ 326 111
s 3025
+ 3026 0
+ 320 324
= 3027 3028
imp 3029 83
all 3030
imp 3031 83
+ 3028 0
= 3033 8
imp 3034 83
all 3035
imp 3036 83
= 3027 8
imp 3038 83
all 3039
imp 3040 83
imp 3037 3041
imp 3032 3042
+ 751 207
s 3044
+ 3045 0
= 3046 20
imp 3047 83
all 3048
imp 3049 83
= 3046 8
imp 3051 83
all 3052
imp 3053 83
imp 92 3054
imp 3050 3055
all 3056
+ 304 241
s 3013
spec 109 3059 259
spec 3057 3058 3060
spec 3043 3013 3061
+ 3059 1
= 3063 3058
spec 3022 1 259
+ 3007 1
= 3066 0
= 0 3015
= 3015 0
+ 2303 980
+ 2302 979
= 3071 379
+ 2307 985
= 3073 412
+ 2310 989
= 3075 417
imp 3074 3076
imp 398 3077
+ 2315 995
= 3079 8
+ 2318 999
= 3081 435
imp 3080 3082
imp 398 3083
all 3084
+ 2324 1006
= 3086 8
+ 2327 1010
= 3088 217
imp 3087 3089
imp 440 3090
all 3091
all 3092
spec 2345 979 2346
spec 3093 54 3094
spec 3085 379 3095
spec 3078 0 3096
mp 398 3097 506
+ 391 385
= 3099 378
+ 406 403
= 3101 411
+ 2356 1042
= 3103 515
imp 3102 3104
imp 398 3105
+ 428 425
= 3107 8
+ 2363 1050
= 3109 435
imp 3108 3110
imp 398 3111
all 3112
+ 449 446
= 3114 8
+ 2371 1059
= 3116 217
imp 3115 3117
imp 440 3118
all 3119
all 3120
spec 2387 385 2388
spec 3121 54 3122
spec 3113 378 3123
spec 3106 8 3124
mp 398 3125 506
+ 561 560
= 3127 563
imp 2235 3128
imp 398 3129
+ 570 569
= 3131 435
imp 2242 3132
imp 398 3133
all 3134
+ 580 579
= 3136 217
imp 2250 3137
imp 440 3138
all 3139
all 3140
spec 2416 384 2417
spec 3141 54 3142
spec 3135 377 3143
spec 3130 20 3144
mp 398 3145 506
mp 2233 3146 2283
mp 3100 3126 3147
mp 3072 3098 3148
= 3015 2429
imp 744 3150
imp 2428 3151
= 3028 11
imp 1202 3153
imp 2433 3154
all 3155
spec 2444 241 2445
spec 3156 2303 3157
spec 3152 980 3158
mp 2426 3159 2788
mp 1194 3160 1640
subst 3069 3070 380 3149 3161
refl 3058
law 3163
subst 3068 3058 380 3162 3164
= 3059 380
= 3007 2116
= 3066 2119
imp 2118 3168
imp 3167 3169
= 3026 8
+ 3026 1
= 3172 11
imp 2118 3173
imp 3171 3174
all 3175
= 3045 8
+ 3045 20
= 3178 11
imp 187 3179
imp 3177 3180
all 3181
all 3182
spec 194 3059 259
spec 3183 1 3184
spec 3176 380 3185
spec 3170 1896 3186
= 3007 0
+ 54 3013
+ 54 3006
= 3190 0
= 3013 2146
= 3006 0
= 3190 1497
imp 3193 3194
imp 1496 3195
= 3025 0
+ 54 3025
= 3198 11
imp 3197 3199
imp 1501 3200
all 3201
spec 1512 3013 1513
spec 3202 1298 3203
spec 3196 2146 3204
mp 1494 3205 1571
+ 387 1683
+ 386 1682
= 3208 2145
+ 404 1688
= 3210 2151
+ 414 1691
= 3212 2154
imp 3211 3213
imp 398 3214
+ 426 1697
= 3216 8
+ 432 1700
= 3218 435
imp 3217 3219
imp 398 3220
all 3221
+ 447 1707
= 3223 8
+ 453 1710
= 3225 217
imp 3224 3226
imp 440 3227
all 3228
all 3229
spec 478 1682 501
spec 3230 54 3231
spec 3222 2145 3232
spec 3215 0 3233
mp 398 3234 506
+ 385 1681
= 3236 2144
+ 403 1687
= 3238 2150
+ 512 1726
= 3240 2197
imp 3239 3241
imp 398 3242
+ 425 1696
= 3244 8
+ 521 1733
= 3246 435
imp 3245 3247
imp 398 3248
all 3249
+ 446 1706
= 3251 8
+ 530 1741
= 3253 217
imp 3252 3254
imp 440 3255
all 3256
all 3257
spec 547 1681 548
spec 3258 54 3259
spec 3250 2144 3260
spec 3243 8 3261
mp 398 3262 506
+ 560 1757
= 3264 2236
imp 860 3265
imp 557 3266
+ 569 1764
= 3268 435
imp 867 3269
imp 557 3270
all 3271
+ 579 1772
= 3273 217
imp 875 3274
imp 576 3275
all 3276
all 3277
spec 597 766 620
spec 3278 54 3279
spec 3272 384 3280
spec 3267 20 3281
mp 557 3282 625
mp 858 3283 948
mp 3237 3263 3284
mp 3209 3235 3285
= 3006 739
imp 1825 3287
imp 737 3288
= 3025 11
imp 273 3290
imp 743 3291
all 3292
spec 758 20 759
spec 3293 387 3294
spec 3289 1683 3295
mp 735 3296 1678
mp 1824 3297 1886
subst 3193 3207 2146 3286 3298
mp 3192 3206 3299
subst 3191 2147 380 2286 3300
spec 197 3013 259
subst 3188 3189 380 3301 3302
mp 3166 3187 3303
mp 2114 3304 2828
subst 3067 1897 380 2113 3305
subst 3067 380 3058 3165 3306
mp 3064 3065 3307
intro 3308
mp 3024 3062 3309
+ 296 0
= 3311 308
imp 3312 83
all 3313
imp 3314 83
+ 320 0
= 3316 326
imp 3317 83
all 3318
imp 3319 83
+ 326 8
= 3033 3321
imp 3322 83
all 3323
imp 3324 83
imp 2950 3325
imp 3320 3326
+ 344 0
= 3328 751
imp 3329 83
all 3330
imp 3331 83
+ 2439 0
+ 751 8
= 3333 3334
imp 3335 83
all 3336
imp 3337 83
imp 92 3338
imp 3332 3339
all 3340
+ 111 207
+ 3342 749
+ 3343 0
= 3344 96
imp 3345 83
all 3346
imp 3347 83
+ 3343 20
+ 3349 0
= 3350 119
imp 3351 83
all 3352
imp 3353 83
imp 92 3354
imp 3348 3355
all 3356
all 3357
spec 128 304 259
spec 3358 360 3359
spec 3341 241 3360
spec 3327 20 3361
= 244 8
imp 3363 83
all 3364
imp 3365 83
+ 295 0
= 3367 307
imp 3368 83
all 3369
imp 3370 83
+ 319 0
= 3372 325
imp 3373 83
all 3374
imp 3375 83
+ 325 8
= 3316 3377
imp 3378 83
all 3379
imp 3380 83
imp 286 3381
imp 3376 3382
+ 343 0
= 3384 750
imp 3385 83
all 3386
imp 3387 83
+ 2601 0
+ 750 8
= 3389 3390
imp 3391 83
all 3392
imp 3393 83
imp 92 3394
imp 3388 3395
all 3396
+ 3342 0
= 3398 96
imp 3399 83
all 3400
imp 3401 83
+ 3342 20
+ 3403 0
= 3404 119
imp 3405 83
all 3406
imp 3407 83
imp 92 3408
imp 3402 3409
all 3410
all 3411
spec 128 16 259
spec 3412 359 3413
spec 3397 130 3414
spec 3383 0 3415
= 28 228
imp 3417 83
all 3418
imp 3419 83
= 28 96
imp 3421 83
all 3422
imp 3423 83
= 3372 119
imp 3425 83
all 3426
imp 3427 83
imp 105 3428
imp 3424 3429
+ 188 0
+ 111 8
= 3431 3432
imp 3433 83
all 3434
imp 3435 83
imp 92 3436
imp 264 3437
all 3438
spec 128 0 259
spec 127 8 3440
spec 3439 8 3441
spec 3430 241 3442
= 0 8
spec 93 8 2986
subst 249 8 0 259 2981
mp 3444 3445 3446
mp 158 3443 3447
spec 2971 241 2972
mp 242 3449 259
mp 3420 3448 3450
mp 3371 3416 3451
= 130 0
imp 738 286
spec 94 130 259
spec 3454 0 3455
refl 0
law 3457
subst 3444 0 130 259 3458
mp 3453 3456 3459
mp 3366 3452 3460
mp 3315 3362 3461
mp 3000 3462 259
mp 3020 3310 3463
mp 3012 3014 3464
intro 3465
mp 3001 3005 3466
mp 264 2996 3467
intro 3468
spec 292 111 293
+ 96 207
s 3471
+ 3472 0
= 3473 3471
imp 3474 83
all 3475
imp 3476 83
+ 20 111
spec 143 3478 259
+ 207 241
+ 3480 0
= 3481 3471
imp 3482 83
all 3483
imp 3484 83
= 3473 3480
imp 3486 83
all 3487
imp 3488 83
+ 111 206
s 3490
+ 3491 0
+ 206 228
= 3492 3493
imp 3494 83
all 3495
imp 3496 83
+ 3493 0
= 3498 8
imp 3499 83
all 3500
imp 3501 83
= 3492 8
imp 3503 83
all 3504
imp 3505 83
imp 3502 3506
imp 3497 3507
+ 207 442
s 3509
+ 3510 0
= 3511 20
imp 3512 83
all 3513
imp 3514 83
= 3511 8
imp 3516 83
all 3517
imp 3518 83
imp 92 3519
imp 3515 3520
all 3521
+ 111 130
s 3478
spec 109 3524 259
spec 3522 3523 3525
spec 3508 3478 3526
+ 3524 1
= 3528 3523
spec 3487 1 259
+ 3472 1
= 3531 0
+ 399 54
+ 389 3533
+ 372 3534
+ 388 3535
+ 51 3536
= 0 3480
= 3480 0
+ 399 1
+ 389 3540
+ 199 3541
+ 388 3542
+ 51 3543
+ 3544 393
+ 3543 392
= 3546 3536
+ 421 1
+ 374 3548
+ 389 3549
+ 199 3550
+ 3551 407
+ 421 54
+ 374 3553
+ 373 3554
+ 199 3555
= 3552 3556
+ 51 3551
+ 3558 415
+ 51 3556
= 3559 3560
imp 3557 3561
imp 676 3562
+ 441 1
+ 400 3564
+ 374 3565
+ 389 3566
+ 3567 429
= 3568 8
+ 51 3567
+ 3570 433
= 3571 684
imp 3569 3572
imp 676 3573
all 3574
+ 461 1
+ 422 3576
+ 400 3577
+ 374 3578
+ 3579 450
= 3580 8
+ 51 3579
+ 3582 454
= 3583 217
imp 3581 3584
imp 689 3585
all 3586
all 3587
* 54 462
+ 3589 1
+ 443 3590
+ 422 3591
+ 400 3592
+ 3593 96
= 3594 8
+ 51 3593
+ 3596 471
= 3597 217
imp 3595 3598
imp 689 3599
all 3600
all 3601
all 3602
spec 711 3543 712
spec 3603 392 3604
spec 3588 1 3605
spec 3575 3536 3606
spec 3563 0 3607
mp 676 3608 718
+ 3542 391
= 3610 3535
+ 3550 406
= 3612 3555
+ 51 3550
+ 3614 513
+ 51 3555
= 3615 3616
imp 3613 3617
imp 676 3618
+ 3566 428
= 3620 8
+ 51 3566
+ 3622 522
= 3623 684
imp 3621 3624
imp 676 3625
all 3626
+ 3578 449
= 3628 8
+ 51 3578
+ 3630 531
= 3631 217
imp 3629 3632
imp 689 3633
all 3634
all 3635
+ 3592 96
= 3637 8
+ 51 3592
+ 3639 471
= 3640 217
imp 3638 3641
imp 689 3642
all 3643
all 3644
all 3645
spec 711 3542 712
spec 3646 391 3647
spec 3636 1 3648
spec 3627 3535 3649
spec 3619 8 3650
mp 676 3651 718
+ 3541 390
= 3653 3534
+ 3549 405
= 3655 3554
+ 51 3549
+ 3657 561
+ 55 3554
= 3658 3659
imp 3656 3660
imp 557 3661
+ 3565 427
= 3663 8
+ 51 3565
+ 3665 570
= 3666 435
imp 3664 3667
imp 557 3668
all 3669
+ 3577 448
= 3671 8
+ 51 3577
+ 3673 580
= 3674 217
imp 3672 3675
imp 576 3676
all 3677
all 3678
+ 3591 96
= 3680 8
+ 51 3591
+ 3682 590
= 3683 217
imp 3681 3684
imp 576 3685
all 3686
all 3687
all 3688
spec 606 3541 619
spec 3689 390 3690
spec 3679 54 3691
spec 3670 3534 3692
spec 3662 20 3693
mp 557 3694 625
+ 3540 383
= 3696 3533
+ 3548 401
= 3698 3553
+ 51 3548
+ 3700 632
+ 51 3553
= 3701 3702
imp 3699 3703
imp 676 3704
+ 3564 423
= 3706 8
+ 51 3564
+ 3708 641
= 3709 684
imp 3707 3710
imp 676 3711
all 3712
+ 3576 444
= 3714 8
+ 51 3576
+ 3716 650
= 3717 217
imp 3715 3718
imp 689 3719
all 3720
all 3721
+ 3590 96
= 3723 8
+ 51 3590
+ 3725 471
= 3726 217
imp 3724 3727
imp 689 3728
all 3729
all 3730
all 3731
spec 711 3540 712
spec 3732 383 3733
spec 3722 1 3734
spec 3713 3533 3735
spec 3705 96 3736
mp 676 3737 718
+ 55 1
+ 3739 677
+ 55 54
= 3740 3741
imp 557 3742
imp 398 3743
= 3740 435
imp 1164 3745
imp 398 3746
all 3747
= 3740 217
imp 1164 3749
imp 440 3750
all 3751
all 3752
+ 3739 471
= 3754 217
imp 1175 3755
imp 440 3756
all 3757
all 3758
all 3759
spec 487 1 500
spec 3760 54 3761
spec 3753 54 3762
spec 3748 54 3763
spec 3744 111 3764
mp 398 3765 506
mp 557 3766 625
mp 3697 3738 3767
mp 3654 3695 3768
mp 3611 3652 3769
mp 3547 3609 3770
= 111 3544
+ 388 3551
= 207 3773
+ 3773 0
= 3480 3775
imp 738 3776
imp 3774 3777
= 206 8
= 3493 11
imp 744 3780
imp 3779 3781
all 3782
= 442 8
+ 442 20
= 3785 11
imp 187 3786
imp 3784 3787
all 3788
all 3789
spec 194 111 259
spec 3790 130 3791
spec 3783 3544 3792
spec 3778 393 3793
= 0 3773
= 3773 0
+ 1 111
spec 6 111 259
+ 1 3543
+ 1 3551
= 3800 5
= 3551 0
+ 1 3542
+ 1 3550
= 3804 5
= 3550 0
+ 1 3541
+ 1 3549
= 3808 5
= 3549 0
+ 1 3540
+ 1 3548
= 3812 5
= 3548 0
+ 111 1
add0 111
law 3816
= 3548 2
spec 56 111 259
refl 3540
law 3820
subst 3818 399 111 3819 3821
subst 3814 3815 111 3817 3822
refl 3811
law 3824
subst 3813 3540 111 3823 3825
+ 0 3548
= 3549 3827
refl 3541
law 3829
subst 3828 389 1 1253 3830
subst 3810 3811 3797 3826 3831
subst 3810 3797 111 3798 3832
refl 3807
law 3834
subst 3809 3541 111 3833 3835
+ 0 3549
= 3550 3837
refl 3542
law 3839
subst 3838 199 1 1264 3840
subst 3806 3807 3797 3836 3841
subst 3806 3797 111 3798 3842
refl 3803
law 3844
subst 3805 3542 111 3843 3845
+ 0 3550
= 3551 3847
refl 3543
law 3849
subst 3848 388 1 1620 3850
subst 3802 3803 3797 3846 3851
subst 3802 3797 111 3798 3852
refl 3799
law 3854
subst 3801 3543 111 3853 3855
+ 0 3551
= 3773 3857
refl 3544
law 3859
subst 3858 51 1 1286 3860
subst 3796 3799 3797 3856 3861
subst 3796 3797 111 3798 3862
subst 3795 3544 111 3863 3860
mp 3772 3794 3864
mp 734 3865 1890
subst 3539 3545 3537 3771 3866
refl 3523
law 3868
subst 3538 3523 3537 3867 3869
+ 3537 1896
+ 3536 768
= 3872 3536
+ 3556 776
= 3874 3556
+ 3560 1902
= 3876 3560
imp 3875 3877
imp 676 3878
+ 441 54
+ 400 3880
+ 399 3881
+ 389 3882
+ 3883 788
= 3884 8
+ 51 3883
+ 3886 1914
= 3887 684
imp 3885 3888
imp 676 3889
all 3890
+ 461 54
+ 422 3892
+ 421 3893
+ 374 3894
+ 3895 801
= 3896 8
+ 51 3895
+ 3898 1927
= 3899 217
imp 3897 3900
imp 689 3901
all 3902
all 3903
+ 3589 54
+ 443 3905
+ 441 3906
+ 400 3907
+ 3908 96
= 3909 8
+ 51 3908
+ 3911 471
= 3912 217
imp 3910 3913
imp 689 3914
all 3915
all 3916
all 3917
spec 711 3536 712
spec 3918 768 3919
spec 3904 1 3920
spec 3891 3536 3921
spec 3879 0 3922
mp 676 3923 718
+ 3535 767
= 3925 3535
+ 3555 775
= 3927 3555
+ 3616 830
= 3929 3616
imp 3928 3930
imp 676 3931
+ 3882 787
= 3933 8
+ 51 3882
+ 3935 837
= 3936 684
imp 3934 3937
imp 676 3938
all 3939
+ 3894 800
= 3941 8
+ 51 3894
+ 3943 845
= 3944 217
imp 3942 3945
imp 689 3946
all 3947
all 3948
+ 3907 96
= 3950 8
+ 51 3907
+ 3952 471
= 3953 217
imp 3951 3954
imp 689 3955
all 3956
all 3957
all 3958
spec 711 3535 712
spec 3959 767 3960
spec 3949 1 3961
spec 3940 3535 3962
spec 3932 8 3963
mp 676 3964 718
+ 3534 766
= 3966 3534
+ 3554 774
= 3968 3554
+ 3659 861
= 3970 3659
imp 3969 3971
imp 398 3972
+ 3881 786
= 3974 8
+ 55 3881
+ 3976 868
= 3977 435
imp 3975 3978
imp 398 3979
all 3980
+ 3893 799
= 3982 8
+ 55 3893
+ 3984 876
= 3985 217
imp 3983 3986
imp 440 3987
all 3988
all 3989
+ 3906 96
= 3991 8
+ 55 3906
+ 3993 471
= 3994 217
imp 3992 3995
imp 440 3996
all 3997
all 3998
all 3999
spec 487 3534 500
spec 4000 766 4001
spec 3990 54 4002
spec 3981 3534 4003
spec 3973 20 4004
mp 398 4005 506
+ 3533 765
= 4007 3533
+ 3553 773
= 4009 3553
+ 3702 900
= 4011 3702
imp 4010 4012
imp 676 4013
+ 3880 785
= 4015 8
+ 51 3880
+ 4017 907
= 4018 684
imp 4016 4019
imp 676 4020
all 4021
+ 3892 798
= 4023 8
+ 51 3892
+ 4025 915
= 4026 217
imp 4024 4027
imp 689 4028
all 4029
all 4030
+ 3905 96
= 4032 8
+ 51 3905
+ 4034 471
= 4035 217
imp 4033 4036
imp 689 4037
all 4038
all 4039
all 4040
spec 711 3533 712
spec 4041 765 4042
spec 4031 1 4043
spec 4022 3533 4044
spec 4014 96 4045
mp 676 4046 718
+ 3741 927
= 4048 3741
imp 398 4049
imp 398 4050
= 4048 435
imp 932 4052
imp 398 4053
all 4054
= 4048 217
imp 932 4056
imp 440 4057
all 4058
all 4059
+ 3741 471
= 4061 217
imp 696 4062
imp 440 4063
all 4064
all 4065
all 4066
spec 487 54 500
spec 4067 1 4068
spec 4060 54 4069
spec 4055 54 4070
spec 4051 111 4071
mp 398 4072 506
mp 398 4073 506
mp 4008 4047 4074
mp 3967 4006 4075
mp 3926 3965 4076
mp 3873 3924 4077
= 3524 3537
+ 388 3556
= 3472 4080
+ 4080 0
= 3531 4082
imp 2118 4083
imp 4081 4084
= 3491 8
+ 3491 1
= 4087 11
imp 2118 4088
imp 4086 4089
all 4090
= 3510 8
+ 3510 20
= 4093 11
imp 187 4094
imp 4092 4095
all 4096
all 4097
spec 194 3524 259
spec 4098 1 4099
spec 4091 3537 4100
spec 4085 1896 4101
= 3472 0
+ 54 3478
+ 54 3471
= 4105 0
+ 372 3541
+ 388 4107
+ 51 4108
+ 1298 4109
+ 1297 4108
= 4111 3536
+ 373 3549
+ 199 4113
+ 1307 4114
= 4115 3556
+ 51 4114
+ 1313 4117
= 4118 3560
imp 4116 4119
imp 676 4120
+ 399 3565
+ 389 4122
+ 1320 4123
= 4124 8
+ 51 4123
+ 1326 4126
= 4127 684
imp 4125 4128
imp 676 4129
all 4130
+ 421 3577
+ 374 4132
+ 1334 4133
= 4134 8
+ 51 4133
+ 1340 4136
= 4137 217
imp 4135 4138
imp 689 4139
all 4140
all 4141
spec 1360 4108 1361
spec 4142 1 4143
spec 4131 3536 4144
spec 4121 0 4145
mp 676 4146 718
+ 1296 4107
= 4148 3535
+ 1306 4113
= 4150 3555
+ 51 4113
+ 1371 4152
= 4153 3616
imp 4151 4154
imp 676 4155
+ 1319 4122
= 4157 8
+ 51 4122
+ 1379 4159
= 4160 684
imp 4158 4161
imp 676 4162
all 4163
+ 1333 4132
= 4165 8
+ 51 4132
+ 1388 4167
= 4168 217
imp 4166 4169
imp 689 4170
all 4171
all 4172
spec 1405 4107 1406
spec 4173 1 4174
spec 4164 3535 4175
spec 4156 8 4176
mp 676 4177 718
+ 390 3541
= 4179 3534
+ 405 3549
= 4181 3554
+ 55 3549
+ 1416 4183
= 4184 3659
imp 4182 4185
imp 557 4186
+ 427 3565
= 4188 8
+ 55 3565
+ 1424 4190
= 4191 435
imp 4189 4192
imp 557 4193
all 4194
+ 448 3577
= 4196 8
+ 55 3577
+ 1433 4198
= 4199 217
imp 4197 4200
imp 576 4201
all 4202
all 4203
spec 1785 3541 1786
spec 4204 54 4205
spec 4195 3534 4206
spec 4187 20 4207
mp 557 4208 625
+ 383 3540
= 4210 3533
+ 401 3548
= 4212 3553
+ 632 3700
= 4214 3702
imp 4213 4215
imp 676 4216
+ 423 3564
= 4218 8
+ 641 3708
= 4220 684
imp 4219 4221
imp 676 4222
all 4223
+ 444 3576
= 4225 8
+ 650 3716
= 4227 217
imp 4226 4228
imp 689 4229
all 4230
all 4231
spec 1813 3540 1814
spec 4232 1 4233
spec 4224 3533 4234
spec 4217 96 4235
mp 676 4236 718
+ 677 3739
= 4238 3741
imp 398 4239
imp 557 4240
= 4238 435
imp 932 4242
imp 557 4243
all 4244
= 4238 217
imp 932 4246
imp 576 4247
all 4248
all 4249
+ 677 590
= 4251 217
imp 696 4252
imp 576 4253
all 4254
all 4255
all 4256
spec 606 54 619
spec 4257 1 4258
spec 4250 54 4259
spec 4245 54 4260
spec 4241 111 4261
mp 557 4262 625
mp 398 4263 506
mp 4211 4237 4264
mp 4180 4209 4265
mp 4149 4178 4266
mp 4112 4147 4267
= 3478 4109
= 3471 0
= 4105 1497
imp 4270 4271
imp 1496 4272
= 3490 0
+ 54 3490
= 4275 11
imp 4274 4276
imp 1501 4277
all 4278
spec 1512 3478 1513
spec 4279 1298 4280
spec 4273 4109 4281
mp 1494 4282 1571
+ 1683 3544
+ 1682 3543
= 4285 4108
+ 1688 3551
= 4287 4114
+ 1691 3558
= 4289 4117
imp 4288 4290
imp 676 4291
+ 1697 3567
= 4293 8
+ 1700 3570
= 4295 684
imp 4294 4296
imp 676 4297
all 4298
+ 1707 3579
= 4300 8
+ 1710 3582
= 4302 217
imp 4301 4303
imp 689 4304
all 4305
all 4306
+ 441 1018
+ 400 4308
+ 4309 96
= 4310 8
+ 51 4309
+ 4312 471
= 4313 217
imp 4311 4314
imp 689 4315
all 4316
all 4317
all 4318
spec 711 1682 712
spec 4319 3543 4320
spec 4307 1 4321
spec 4299 4108 4322
spec 4292 0 4323
mp 676 4324 718
+ 1681 3542
= 4326 4107
+ 1687 3550
= 4328 4113
+ 1726 3614
= 4330 4152
imp 4329 4331
imp 676 4332
+ 1696 3566
= 4334 8
+ 1733 3622
= 4336 684
imp 4335 4337
imp 676 4338
all 4339
+ 1706 3578
= 4341 8
+ 1741 3630
= 4343 217
imp 4342 4344
imp 689 4345
all 4346
all 4347
+ 4308 96
= 4349 8
+ 51 4308
+ 4351 471
= 4352 217
imp 4350 4353
imp 689 4354
all 4355
all 4356
all 4357
spec 711 1681 712
spec 4358 3542 4359
spec 4348 1 4360
spec 4340 4107 4361
spec 4333 8 4362
mp 676 4363 718
+ 766 3541
= 4365 3541
+ 774 3549
= 4367 3549
+ 1757 3657
= 4369 4183
imp 4368 4370
imp 398 4371
+ 786 3565
= 4373 8
+ 1764 3665
= 4375 435
imp 4374 4376
imp 398 4377
all 4378
+ 799 3577
= 4380 8
+ 1772 3673
= 4382 217
imp 4381 4383
imp 440 4384
all 4385
all 4386
+ 55 1018
+ 4388 471
= 4389 217
imp 1106 4390
imp 440 4391
all 4392
all 4393
all 4394
spec 487 766 500
spec 4395 3541 4396
spec 4387 54 4397
spec 4379 3541 4398
spec 4372 20 4399
mp 398 4400 506
+ 765 3540
= 4402 3540
+ 773 3548
= 4404 3548
+ 900 3700
= 4406 3700
imp 4405 4407
imp 676 4408
+ 785 3564
= 4410 8
+ 907 3708
= 4412 684
imp 4411 4413
imp 676 4414
all 4415
+ 798 3576
= 4417 8
+ 915 3716
= 4419 217
imp 4418 4420
imp 689 4421
all 4422
all 4423
spec 2577 3540 2578
spec 4424 1 4425
spec 4416 3540 4426
spec 4409 96 4427
mp 676 4428 718
+ 927 3739
= 4430 3739
imp 676 4431
imp 557 4432
= 4430 435
imp 2750 4434
imp 557 4435
all 4436
= 4430 217
imp 2750 4438
imp 576 4439
all 4440
all 4441
+ 927 590
= 4443 217
imp 1175 4444
imp 576 4445
all 4446
all 4447
all 4448
spec 606 1 619
spec 4449 1 4450
spec 4442 54 4451
spec 4437 1 4452
spec 4433 111 4453
mp 557 4454 625
mp 676 4455 718
mp 4403 4429 4456
mp 4366 4401 4457
mp 4327 4364 4458
mp 4286 4325 4459
= 96 1837
+ 1837 0
= 3471 4462
imp 1502 4463
imp 4461 4464
= 206 0
= 3490 11
imp 4466 4467
imp 1207 4468
all 4469
= 207 8
= 2957 11
imp 187 4472
imp 4471 4473
all 4474
all 4475
spec 194 20 259
spec 4476 111 4477
spec 4470 1683 4478
spec 4465 3544 4479
mp 1824 4480 1886
mp 3772 4481 3864
subst 4270 4284 4109 4460 4482
mp 4269 4283 4483
subst 4106 4110 3537 4268 4484
spec 197 3478 259
subst 4103 4104 3537 4485 4486
mp 4079 4102 4487
mp 2114 4488 2828
subst 3532 3871 3537 4078 4489
subst 3532 3537 3523 3870 4490
mp 3529 3530 4491
intro 4492
mp 3489 3527 4493
+ 206 0
= 4495 111
imp 4496 83
all 4497
imp 4498 83
= 3498 3432
imp 4500 83
all 4501
imp 4502 83
imp 286 4503
imp 4499 4504
+ 442 0
= 4506 207
imp 4507 83
all 4508
imp 4509 83
+ 3785 0
+ 207 8
= 4511 4512
imp 4513 83
all 4514
imp 4515 83
imp 92 4516
imp 4510 4517
all 4518
+ 462 0
= 4520 96
imp 4521 83
all 4522
imp 4523 83
+ 462 20
+ 4525 0
= 4526 119
imp 4527 83
all 4528
imp 4529 83
imp 92 4530
imp 4524 4531
all 4532
all 4533
spec 128 111 259
spec 4534 20 4535
spec 4519 130 4536
spec 4505 111 4537
mp 254 4538 259
mp 248 4539 259
mp 3485 4494 4540
mp 3477 3479 4541
intro 4542
mp 260 3470 4543
mp 254 259 4544
mp 255 3469 4545
intro 4546
mp 260 3470 259
mp 254 4547 4548
mp 258 259 4549
intro 4550
+ 295 96
+ 4552 111
s 4553
+ 4554 0
= 4555 4553
imp 4556 83
all 4557
imp 4558 83
+ 16 20
+ 4560 96
spec 143 4561 259
= 310 4553
imp 4563 83
all 4564
imp 4565 83
= 4555 309
imp 4567 83
all 4568
imp 4569 83
+ 319 111
+ 4571 207
s 4572
+ 4573 0
= 4574 327
imp 4575 83
all 4576
imp 4577 83
= 4574 8
imp 4579 83
all 4580
imp 4581 83
imp 336 4582
imp 4578 4583
+ 343 207
+ 4585 206
s 4586
+ 4587 0
= 4588 20
imp 4589 83
all 4590
imp 4591 83
= 4588 8
imp 4593 83
all 4594
imp 4595 83
imp 92 4596
imp 4592 4597
all 4598
s 4561
spec 109 4600 259
spec 4599 361 4601
spec 4584 4561 4602
+ 4600 54
= 4604 361
spec 4568 54 259
+ 4554 54
= 4607 0
+ 2146 1298
+ 2145 1297
= 4610 379
+ 2151 1307
= 4612 412
+ 2154 1313
= 4614 417
imp 4613 4615
imp 398 4616
+ 2160 1320
= 4618 8
+ 2163 1326
= 4620 435
imp 4619 4621
imp 398 4622
all 4623
+ 2170 1334
= 4625 8
+ 2173 1340
= 4627 217
imp 4626 4628
imp 440 4629
all 4630
all 4631
+ 441 465
+ 421 4633
+ 4634 96
= 4635 8
+ 55 4634
+ 4637 471
= 4638 217
imp 4636 4639
imp 440 4640
all 4641
all 4642
all 4643
spec 487 2145 500
spec 4644 1297 4645
spec 4632 54 4646
spec 4624 379 4647
spec 4617 0 4648
mp 398 4649 506
+ 2144 1296
= 4651 378
+ 2150 1306
= 4653 411
+ 2197 1371
= 4655 515
imp 4654 4656
imp 398 4657
+ 2159 1319
= 4659 8
+ 2204 1379
= 4661 435
imp 4660 4662
imp 398 4663
all 4664
+ 2169 1333
= 4666 8
+ 2212 1388
= 4668 217
imp 4667 4669
imp 440 4670
all 4671
all 4672
+ 4633 96
= 4674 8
+ 55 4633
+ 4676 471
= 4677 217
imp 4675 4678
imp 440 4679
all 4680
all 4681
all 4682
spec 487 2144 500
spec 4683 1296 4684
spec 4673 54 4685
spec 4665 378 4686
spec 4658 8 4687
mp 398 4688 506
+ 2236 1416
= 4690 563
imp 559 4691
imp 398 4692
+ 2243 1424
= 4694 435
imp 568 4695
imp 398 4696
all 4697
+ 2251 1433
= 4699 217
imp 578 4700
imp 440 4701
all 4702
all 4703
+ 55 465
+ 4705 471
= 4706 217
imp 588 4707
imp 440 4708
all 4709
all 4710
all 4711
spec 487 384 500
spec 4712 390 4713
spec 4704 54 4714
spec 4698 377 4715
spec 4693 20 4716
mp 398 4717 506
mp 555 4718 730
mp 4652 4689 4719
mp 4611 4650 4720
= 4600 2146
+ 371 2151
= 4554 4723
+ 4723 0
= 4607 4725
imp 1518 4726
imp 4724 4727
= 4573 8
+ 4573 54
= 4730 11
imp 1518 4731
imp 4729 4732
all 4733
= 4587 8
+ 4587 20
= 4736 11
imp 187 4737
imp 4735 4738
all 4739
all 4740
spec 194 4600 259
spec 4741 54 4742
spec 4734 2146 4743
spec 4728 1298 4744
= 4554 0
+ 54 4561
+ 54 4553
= 4748 0
+ 372 1299
+ 371 4750
+ 55 4751
+ 1298 4752
+ 1297 4751
= 4754 2145
+ 373 1308
+ 372 4756
+ 1307 4757
= 4758 2151
+ 55 4757
+ 1313 4760
= 4761 2154
imp 4759 4762
imp 557 4763
+ 399 1321
+ 373 4765
+ 1320 4766
= 4767 8
+ 55 4766
+ 1326 4769
= 4770 435
imp 4768 4771
imp 557 4772
all 4773
+ 421 1335
+ 399 4775
+ 1334 4776
= 4777 8
+ 55 4776
+ 1340 4779
= 4780 217
imp 4778 4781
imp 576 4782
all 4783
all 4784
spec 2186 4751 2187
spec 4785 54 4786
spec 4774 2145 4787
spec 4764 0 4788
mp 557 4789 625
+ 1296 4750
= 4791 2144
+ 1306 4756
= 4793 2150
+ 55 4756
+ 1371 4795
= 4796 2197
imp 4794 4797
imp 557 4798
+ 1319 4765
= 4800 8
+ 55 4765
+ 1379 4802
= 4803 435
imp 4801 4804
imp 557 4805
all 4806
+ 1333 4775
= 4808 8
+ 55 4775
+ 1388 4810
= 4811 217
imp 4809 4812
imp 576 4813
all 4814
all 4815
spec 2225 4750 2226
spec 4816 54 4817
spec 4807 2144 4818
spec 4799 8 4819
mp 557 4820 625
+ 55 1308
+ 1416 4822
= 4823 2236
imp 1415 4824
imp 557 4825
+ 55 1321
+ 1424 4827
= 4828 435
imp 1423 4829
imp 557 4830
all 4831
+ 55 1335
+ 1433 4833
= 4834 217
imp 1432 4835
imp 576 4836
all 4837
all 4838
spec 1785 1299 1786
spec 4839 54 4840
spec 4832 384 4841
spec 4826 20 4842
mp 557 4843 625
mp 1413 4844 1489
mp 4792 4821 4845
mp 4755 4790 4846
= 4561 4752
= 4553 0
= 4748 1497
imp 4849 4850
imp 1496 4851
= 4572 0
+ 54 4572
= 4854 11
imp 4853 4855
imp 1501 4856
all 4857
spec 1512 4561 1513
spec 4858 1298 4859
spec 4852 4752 4860
mp 1494 4861 1571
+ 371 1681
+ 55 4863
+ 4864 1302
+ 4863 1301
= 4866 4751
+ 372 1687
+ 4868 1310
= 4869 4757
+ 55 4868
+ 4871 1314
= 4872 4760
imp 4870 4873
imp 398 4874
+ 373 1696
+ 4876 1323
= 4877 8
+ 55 4876
+ 4879 1327
= 4880 435
imp 4878 4881
imp 398 4882
all 4883
+ 399 1706
+ 4885 1337
= 4886 8
+ 55 4885
+ 4888 1341
= 4889 217
imp 4887 4890
imp 440 4891
all 4892
all 4893
+ 421 4308
+ 4895 96
= 4896 8
+ 55 4895
+ 4898 471
= 4899 217
imp 4897 4900
imp 440 4901
all 4902
all 4903
all 4904
spec 487 4863 500
spec 4905 1301 4906
spec 4894 54 4907
spec 4884 4751 4908
spec 4875 0 4909
mp 398 4910 506
+ 1681 1300
= 4912 4750
+ 1687 1309
= 4914 4756
+ 55 1687
+ 4916 1372
= 4917 4795
imp 4915 4918
imp 398 4919
+ 1696 1322
= 4921 8
+ 55 1696
+ 4923 1380
= 4924 435
imp 4922 4925
imp 398 4926
all 4927
+ 1706 1336
= 4929 8
+ 55 1706
+ 4931 1389
= 4932 217
imp 4930 4933
imp 440 4934
all 4935
all 4936
+ 55 4308
+ 4938 471
= 4939 217
imp 4350 4940
imp 440 4941
all 4942
all 4943
all 4944
spec 487 1681 500
spec 4945 1300 4946
spec 4937 54 4947
spec 4928 4750 4948
spec 4920 8 4949
mp 398 4950 506
+ 766 1299
= 4952 1299
+ 774 1308
= 4954 1308
+ 1757 1417
= 4956 4822
imp 4955 4957
imp 398 4958
+ 786 1321
= 4960 8
+ 1764 1425
= 4962 435
imp 4961 4963
imp 398 4964
all 4965
+ 799 1335
= 4967 8
+ 1772 1434
= 4969 217
imp 4968 4970
imp 440 4971
all 4972
all 4973
spec 4395 1299 4396
spec 4974 54 4975
spec 4966 1299 4976
spec 4959 20 4977
mp 398 4978 506
+ 900 1457
= 4980 1457
imp 2721 4981
imp 557 4982
+ 907 1462
= 4984 435
imp 2727 4985
imp 557 4986
all 4987
+ 915 1468
= 4989 217
imp 2734 4990
imp 576 4991
all 4992
all 4993
spec 1153 765 1154
spec 4994 54 4995
spec 4988 765 4996
spec 4983 96 4997
mp 557 4998 625
mp 2719 4999 2765
mp 4953 4979 5000
mp 4913 4951 5001
mp 4867 4911 5002
= 4560 4864
+ 371 4868
= 4552 5005
+ 5005 0
= 4553 5007
imp 273 5008
imp 5006 5009
= 4571 8
= 4572 11
imp 1502 5012
imp 5011 5013
all 5014
= 4585 8
+ 4585 20
= 5017 11
imp 187 5018
imp 5016 5019
all 5020
all 5021
spec 194 4560 259
spec 5022 96 5023
spec 5015 4864 5024
spec 5010 1302 5025
= 4552 0
+ 2450 1683
+ 977 1682
= 5029 4863
+ 984 1688
= 5031 4868
+ 2456 1691
= 5033 4871
imp 5032 5034
imp 398 5035
+ 994 1697
= 5037 8
+ 2463 1700
= 5039 435
imp 5038 5040
imp 398 5041
all 5042
+ 1005 1707
= 5044 8
+ 2471 1710
= 5046 217
imp 5045 5047
imp 440 5048
all 5049
all 5050
spec 2485 1682 2486
spec 5051 54 5052
spec 5043 4863 5053
spec 5036 0 5054
mp 398 5055 506
+ 767 1681
= 5057 1681
+ 775 1687
= 5059 1687
+ 1041 1726
= 5061 4916
imp 5060 5062
imp 398 5063
+ 787 1696
= 5065 8
+ 1049 1733
= 5067 435
imp 5066 5068
imp 398 5069
all 5070
+ 800 1706
= 5072 8
+ 1058 1741
= 5074 217
imp 5073 5075
imp 440 5076
all 5077
all 5078
spec 1075 1681 1076
spec 5079 54 5080
spec 5071 1681 5081
spec 5064 8 5082
mp 398 5083 506
+ 861 1757
= 5085 1757
imp 2693 5086
imp 557 5087
+ 868 1764
= 5089 435
imp 2699 5090
imp 557 5091
all 5092
+ 876 1772
= 5094 217
imp 2706 5095
imp 576 5096
all 5097
all 5098
spec 2549 766 2550
spec 5099 54 5100
spec 5093 766 5101
spec 5088 20 5102
mp 557 5103 625
mp 2691 5104 2766
mp 5058 5084 5105
mp 5030 5056 5106
= 4552 2591
imp 1825 5108
imp 2590 5109
= 4571 11
imp 273 5111
imp 2595 5112
all 5113
spec 2606 20 2607
spec 5114 2450 5115
spec 5110 1683 5116
mp 2588 5117 2785
mp 1824 5118 1886
subst 5027 5028 4864 5107 5119
mp 5004 5026 5120
mp 1493 5121 1636
subst 4849 4865 4752 5003 5122
mp 4848 4862 5123
subst 4749 4753 2146 4847 5124
spec 197 4561 259
subst 4746 4747 2146 5125 5126
mp 4722 4745 5127
mp 1494 5128 1571
subst 4608 4609 380 4721 5129
subst 4608 380 361 1895 5130
mp 4605 4606 5131
intro 5132
mp 4570 4603 5133
= 2835 4552
imp 5135 83
all 5136
imp 5137 83
= 2840 4571
imp 5139 83
all 5140
imp 5141 83
+ 4571 8
= 332 5143
imp 5144 83
all 5145
imp 5146 83
imp 286 5147
imp 5142 5148
= 2852 4585
imp 5150 83
all 5151
imp 5152 83
+ 4585 8
= 2857 5154
imp 5155 83
all 5156
imp 5157 83
imp 92 5158
imp 5153 5159
all 5160
spec 2883 4560 2884
spec 5161 130 5162
spec 5149 96 5163
= 11 96
imp 5165 83
all 5166
imp 5167 83
spec 2908 20 2940
mp 2896 5169 2984
spec 93 20 2986
mp 249 5171 259
mp 5168 5170 5172
mp 5138 5164 5173
mp 281 5174 259
mp 4566 5134 5175
mp 4559 4562 5176
intro 5177
mp 282 294 5178
mp 116 277 5179
+ 3342 96
s 5181
+ 5182 0
= 5183 5181
imp 5184 83
all 5185
imp 5186 83
spec 143 2601 259
+ 3480 228
+ 5189 0
= 5190 5181
imp 5191 83
all 5192
imp 5193 83
= 5183 5189
imp 5195 83
all 5196
imp 5197 83
+ 207 206
+ 5199 111
s 5200
+ 5201 0
+ 3493 324
= 5202 5203
imp 5204 83
all 5205
imp 5206 83
+ 5203 0
= 5208 8
imp 5209 83
all 5210
imp 5211 83
= 5202 8
imp 5213 83
all 5214
imp 5215 83
imp 5212 5216
imp 5207 5217
+ 206 442
+ 5219 207
s 5220
+ 5221 0
= 5222 20
imp 5223 83
all 5224
imp 5225 83
= 5222 8
imp 5227 83
all 5228
imp 5229 83
imp 92 5230
imp 5226 5231
all 5232
+ 3523 241
s 2601
spec 109 5235 259
spec 5233 5234 5236
spec 5218 2601 5237
+ 5235 54
= 5239 5234
spec 5196 54 259
+ 5182 54
= 5242 0
+ 399 375
+ 373 5244
+ 372 5245
+ 388 5246
+ 51 5247
= 0 5189
= 5189 0
+ 3537 980
+ 3536 979
= 5252 5247
+ 3556 985
+ 421 375
+ 399 5255
+ 373 5256
+ 199 5257
= 5254 5258
+ 3560 989
+ 51 5258
= 5260 5261
imp 5259 5262
imp 676 5263
+ 3883 995
= 5265 8
+ 3886 999
= 5267 684
imp 5266 5268
imp 676 5269
all 5270
+ 3895 1006
= 5272 8
+ 3898 1010
= 5274 217
imp 5273 5275
imp 689 5276
all 5277
all 5278
spec 3918 979 3919
spec 5279 1 5280
spec 5271 5247 5281
spec 5264 0 5282
mp 676 5283 718
+ 3535 385
= 5285 5246
+ 3555 403
= 5287 5257
+ 3616 1042
+ 51 5257
= 5289 5290
imp 5288 5291
imp 676 5292
+ 3882 425
= 5294 8
+ 3935 1050
= 5296 684
imp 5295 5297
imp 676 5298
all 5299
+ 3894 446
= 5301 8
+ 3943 1059
= 5303 217
imp 5302 5304
imp 689 5305
all 5306
all 5307
spec 3959 385 3960
spec 5308 1 5309
spec 5300 5246 5310
spec 5293 8 5311
mp 676 5312 718
+ 3534 384
= 5314 5245
+ 3554 402
= 5316 5256
+ 3659 560
+ 55 5256
= 5318 5319
imp 5317 5320
imp 398 5321
+ 3881 424
= 5323 8
+ 3976 569
= 5325 435
imp 5324 5326
imp 398 5327
all 5328
+ 3893 445
= 5330 8
+ 3984 579
= 5332 217
imp 5331 5333
imp 440 5334
all 5335
all 5336
spec 4000 384 4001
spec 5337 54 5338
spec 5329 5245 5339
spec 5322 20 5340
mp 398 5341 506
+ 3533 383
= 5343 5244
+ 3553 401
= 5345 5255
+ 3702 631
+ 55 5255
= 5347 5348
imp 5346 5349
imp 557 5350
+ 3880 423
= 5352 8
+ 4017 640
= 5354 435
imp 5353 5355
imp 557 5356
all 5357
+ 3892 444
= 5359 8
+ 4025 649
= 5361 217
imp 5360 5362
imp 576 5363
all 5364
all 5365
+ 4034 590
= 5367 217
imp 4033 5368
imp 576 5369
all 5370
all 5371
all 5372
spec 606 3533 619
spec 5373 383 5374
spec 5366 54 5375
spec 5358 5244 5376
spec 5351 96 5377
mp 557 5378 625
+ 3741 677
+ 55 375
= 5380 5381
imp 674 5382
imp 398 5383
= 5380 435
imp 683 5385
imp 398 5386
all 5387
= 5380 217
imp 683 5389
imp 440 5390
all 5391
all 5392
spec 4067 54 4068
spec 5393 54 5394
spec 5388 375 5395
spec 5384 111 5396
mp 398 5397 506
mp 674 5398 728
mp 5344 5379 5399
mp 5315 5342 5400
mp 5286 5313 5401
mp 5253 5284 5402
= 3523 3537
= 3480 4080
= 5189 4082
imp 744 5406
imp 5405 5407
= 3493 8
= 5203 11
imp 1202 5410
imp 5409 5411
all 5412
+ 442 324
= 5414 8
+ 5414 20
= 5416 11
imp 187 5417
imp 5415 5418
all 5419
all 5420
spec 194 3523 259
spec 5421 241 5422
spec 5413 3537 5423
spec 5408 980 5424
mp 5404 5425 3867
mp 1194 5426 1640
subst 5250 5251 5248 5403 5427
refl 5234
law 5429
subst 5249 5234 5248 5428 5430
+ 373 3533
+ 372 5432
+ 388 5433
+ 51 5434
+ 5435 1298
+ 5434 1297
= 5437 5247
+ 399 3553
+ 373 5439
+ 199 5440
+ 5441 1307
= 5442 5258
+ 51 5441
+ 5444 1313
= 5445 5261
imp 5443 5446
imp 676 5447
+ 421 3880
+ 399 5449
+ 389 5450
+ 5451 1320
= 5452 8
+ 51 5451
+ 5454 1326
= 5455 684
imp 5453 5456
imp 676 5457
all 5458
+ 441 3892
+ 421 5460
+ 374 5461
+ 5462 1334
= 5463 8
+ 51 5462
+ 5465 1340
= 5466 217
imp 5464 5467
imp 689 5468
all 5469
all 5470
+ 461 3905
+ 441 5472
+ 400 5473
+ 5474 96
= 5475 8
+ 51 5474
+ 5477 471
= 5478 217
imp 5476 5479
imp 689 5480
all 5481
all 5482
all 5483
spec 711 5434 712
spec 5484 1297 5485
spec 5471 1 5486
spec 5459 5247 5487
spec 5448 0 5488
mp 676 5489 718
+ 5433 1296
= 5491 5246
+ 5440 1306
= 5493 5257
+ 51 5440
+ 5495 1371
= 5496 5290
imp 5494 5497
imp 676 5498
+ 5450 1319
= 5500 8
+ 51 5450
+ 5502 1379
= 5503 684
imp 5501 5504
imp 676 5505
all 5506
+ 5461 1333
= 5508 8
+ 51 5461
+ 5510 1388
= 5511 217
imp 5509 5512
imp 689 5513
all 5514
all 5515
+ 5473 96
= 5517 8
+ 51 5473
+ 5519 471
= 5520 217
imp 5518 5521
imp 689 5522
all 5523
all 5524
all 5525
spec 711 5433 712
spec 5526 1296 5527
spec 5516 1 5528
spec 5507 5246 5529
spec 5499 8 5530
mp 676 5531 718
+ 5432 390
= 5533 5245
+ 5439 405
= 5535 5256
+ 55 5439
+ 5537 1416
= 5538 5319
imp 5536 5539
imp 398 5540
+ 5449 427
= 5542 8
+ 55 5449
+ 5544 1424
= 5545 435
imp 5543 5546
imp 398 5547
all 5548
+ 5460 448
= 5550 8
+ 55 5460
+ 5552 1433
= 5553 217
imp 5551 5554
imp 440 5555
all 5556
all 5557
+ 5472 96
= 5559 8
+ 55 5472
+ 5561 471
= 5562 217
imp 5560 5563
imp 440 5564
all 5565
all 5566
all 5567
spec 487 5432 500
spec 5568 390 5569
spec 5558 54 5570
spec 5549 5245 5571
spec 5541 20 5572
mp 398 5573 506
+ 55 3553
+ 5575 632
= 5576 5348
imp 5346 5577
imp 398 5578
+ 55 3880
+ 5580 641
= 5581 435
imp 5353 5582
imp 398 5583
all 5584
+ 55 3892
+ 5586 650
= 5587 217
imp 5360 5588
imp 440 5589
all 5590
all 5591
+ 55 3905
+ 5593 471
= 5594 217
imp 4033 5595
imp 440 5596
all 5597
all 5598
all 5599
spec 487 3533 500
spec 5600 383 5601
spec 5592 54 5602
spec 5585 5244 5603
spec 5579 96 5604
mp 398 5605 506
mp 5344 5606 5399
mp 5534 5574 5607
mp 5492 5532 5608
mp 5438 5490 5609
= 5235 5435
+ 388 5441
= 5182 5612
+ 5612 0
= 5242 5614
imp 1518 5615
imp 5613 5616
= 5201 8
+ 5201 54
= 5619 11
imp 1518 5620
imp 5618 5621
all 5622
= 5221 8
+ 5221 20
= 5625 11
imp 187 5626
imp 5624 5627
all 5628
all 5629
spec 194 5235 259
spec 5630 54 5631
spec 5623 5435 5632
spec 5617 1298 5633
= 5182 0
+ 54 2601
+ 54 5181
= 5637 0
+ 373 3540
+ 372 5639
+ 388 5640
+ 51 5641
+ 1298 5642
+ 1297 5641
= 5644 5434
+ 399 3548
+ 373 5646
+ 199 5647
+ 1307 5648
= 5649 5441
+ 51 5648
+ 1313 5651
= 5652 5444
imp 5650 5653
imp 676 5654
+ 421 3564
+ 399 5656
+ 389 5657
+ 1320 5658
= 5659 8
+ 51 5658
+ 1326 5661
= 5662 684
imp 5660 5663
imp 676 5664
all 5665
+ 441 3576
+ 421 5667
+ 374 5668
+ 1334 5669
= 5670 8
+ 51 5669
+ 1340 5672
= 5673 217
imp 5671 5674
imp 689 5675
all 5676
all 5677
spec 1360 5641 1361
spec 5678 1 5679
spec 5666 5434 5680
spec 5655 0 5681
mp 676 5682 718
+ 1296 5640
= 5684 5433
+ 1306 5647
= 5686 5440
+ 51 5647
+ 1371 5688
= 5689 5495
imp 5687 5690
imp 676 5691
+ 1319 5657
= 5693 8
+ 51 5657
+ 1379 5695
= 5696 684
imp 5694 5697
imp 676 5698
all 5699
+ 1333 5668
= 5701 8
+ 51 5668
+ 1388 5703
= 5704 217
imp 5702 5705
imp 689 5706
all 5707
all 5708
spec 1405 5640 1406
spec 5709 1 5710
spec 5700 5433 5711
spec 5692 8 5712
mp 676 5713 718
+ 390 5639
= 5715 5432
+ 405 5646
= 5717 5439
+ 55 5646
+ 1416 5719
= 5720 5537
imp 5718 5721
imp 557 5722
+ 427 5656
= 5724 8
+ 55 5656
+ 1424 5726
= 5727 435
imp 5725 5728
imp 557 5729
all 5730
+ 448 5667
= 5732 8
+ 55 5667
+ 1433 5734
= 5735 217
imp 5733 5736
imp 576 5737
all 5738
all 5739
spec 1785 5639 1786
spec 5740 54 5741
spec 5731 5432 5742
spec 5723 20 5743
mp 557 5744 625
+ 55 3548
+ 632 5746
= 5747 5575
imp 4213 5748
imp 557 5749
+ 55 3564
+ 641 5751
= 5752 435
imp 4219 5753
imp 557 5754
all 5755
+ 55 3576
+ 650 5757
= 5758 217
imp 4226 5759
imp 576 5760
all 5761
all 5762
spec 1482 3540 1483
spec 5763 54 5764
spec 5756 3533 5765
spec 5750 96 5766
mp 557 5767 625
mp 4211 5768 4264
mp 5716 5745 5769
mp 5685 5714 5770
mp 5645 5683 5771
= 2601 5642
= 5181 0
= 5637 1497
imp 5774 5775
imp 1496 5776
= 5200 0
+ 54 5200
= 5779 11
imp 5778 5780
imp 1501 5781
all 5782
spec 1512 2601 1513
spec 5783 1298 5784
spec 5777 5642 5785
mp 1494 5786 1571
+ 199 5639
+ 388 5788
+ 51 5789
+ 5790 1683
+ 5789 1682
= 5792 5641
+ 389 5646
+ 199 5794
+ 5795 1688
= 5796 5648
+ 51 5795
+ 5798 1691
= 5799 5651
imp 5797 5800
imp 676 5801
+ 374 5656
+ 389 5803
+ 5804 1697
= 5805 8
+ 51 5804
+ 5807 1700
= 5808 684
imp 5806 5809
imp 676 5810
all 5811
+ 400 5667
+ 374 5813
+ 5814 1707
= 5815 8
+ 51 5814
+ 5817 1710
= 5818 217
imp 5816 5819
imp 689 5820
all 5821
all 5822
+ 461 3590
+ 422 5824
+ 400 5825
+ 5826 96
= 5827 8
+ 51 5826
+ 5829 471
= 5830 217
imp 5828 5831
imp 689 5832
all 5833
all 5834
all 5835
spec 711 5789 712
spec 5836 1682 5837
spec 5823 1 5838
spec 5812 5641 5839
spec 5802 0 5840
mp 676 5841 718
+ 5788 1681
= 5843 5640
+ 5794 1687
= 5845 5647
+ 51 5794
+ 5847 1726
= 5848 5688
imp 5846 5849
imp 676 5850
+ 5803 1696
= 5852 8
+ 51 5803
+ 5854 1733
= 5855 684
imp 5853 5856
imp 676 5857
all 5858
+ 5813 1706
= 5860 8
+ 51 5813
+ 5862 1741
= 5863 217
imp 5861 5864
imp 689 5865
all 5866
all 5867
+ 5825 96
= 5869 8
+ 51 5825
+ 5871 471
= 5872 217
imp 5870 5873
imp 689 5874
all 5875
all 5876
all 5877
spec 711 5788 712
spec 5878 1681 5879
spec 5868 1 5880
spec 5859 5640 5881
spec 5851 8 5882
mp 676 5883 718
+ 5639 766
= 5885 5639
+ 5646 774
= 5887 5646
+ 51 5646
+ 5889 1757
= 5890 5719
imp 5888 5891
imp 557 5892
+ 5656 786
= 5894 8
+ 51 5656
+ 5896 1764
= 5897 435
imp 5895 5898
imp 557 5899
all 5900
+ 5667 799
= 5902 8
+ 51 5667
+ 5904 1772
= 5905 217
imp 5903 5906
imp 576 5907
all 5908
all 5909
+ 5824 96
= 5911 8
+ 51 5824
+ 5913 590
= 5914 217
imp 5912 5915
imp 576 5916
all 5917
all 5918
all 5919
spec 606 5639 619
spec 5920 766 5921
spec 5910 54 5922
spec 5901 5639 5923
spec 5893 20 5924
mp 557 5925 625
+ 3540 765
= 5927 3540
+ 3548 773
= 5929 3548
+ 5746 900
= 5931 5746
imp 5930 5932
imp 398 5933
+ 3564 785
= 5935 8
+ 5751 907
= 5937 435
imp 5936 5938
imp 398 5939
all 5940
+ 3576 798
= 5942 8
+ 5757 915
= 5944 217
imp 5943 5945
imp 440 5946
all 5947
all 5948
+ 55 3590
+ 5950 471
= 5951 217
imp 3724 5952
imp 440 5953
all 5954
all 5955
all 5956
spec 487 3540 500
spec 5957 765 5958
spec 5949 54 5959
spec 5941 3540 5960
spec 5934 96 5961
mp 398 5962 506
+ 3739 927
= 5964 3739
imp 676 5965
imp 398 5966
= 5964 435
imp 2750 5968
imp 398 5969
all 5970
= 5964 217
imp 2750 5972
imp 440 5973
all 5974
all 5975
spec 3760 1 3761
spec 5976 54 5977
spec 5971 1 5978
spec 5967 111 5979
mp 398 5980 506
mp 676 5981 718
mp 5928 5963 5982
mp 5886 5926 5983
mp 5844 5884 5984
mp 5793 5842 5985
= 343 5790
+ 388 5795
= 3342 5988
+ 5988 0
= 5181 5990
imp 1825 5991
imp 5989 5992
= 5199 8
= 5200 11
imp 273 5995
imp 5994 5996
all 5997
= 5219 8
+ 5219 20
= 6000 11
imp 187 6001
imp 5999 6002
all 6003
all 6004
spec 194 343 259
spec 6005 20 6006
spec 5998 5790 6007
spec 5993 1683 6008
= 3342 0
+ 1302 3544
+ 1301 3543
= 6012 5789
+ 1310 3551
= 6014 5795
+ 1314 3558
= 6016 5798
imp 6015 6017
imp 676 6018
+ 1323 3567
= 6020 8
+ 1327 3570
= 6022 684
imp 6021 6023
imp 676 6024
all 6025
+ 1337 3579
= 6027 8
+ 1341 3582
= 6029 217
imp 6028 6030
imp 689 6031
all 6032
all 6033
+ 461 1017
+ 422 6035
+ 400 6036
+ 6037 96
= 6038 8
+ 51 6037
+ 6040 471
= 6041 217
imp 6039 6042
imp 689 6043
all 6044
all 6045
all 6046
spec 711 1301 712
spec 6047 3543 6048
spec 6034 1 6049
spec 6026 5789 6050
spec 6019 0 6051
mp 676 6052 718
+ 1300 3542
= 6054 5788
+ 1309 3550
= 6056 5794
+ 1372 3614
= 6058 5847
imp 6057 6059
imp 676 6060
+ 1322 3566
= 6062 8
+ 1380 3622
= 6064 684
imp 6063 6065
imp 676 6066
all 6067
+ 1336 3578
= 6069 8
+ 1389 3630
= 6071 217
imp 6070 6072
imp 689 6073
all 6074
all 6075
+ 6036 96
= 6077 8
+ 51 6036
+ 6079 471
= 6080 217
imp 6078 6081
imp 689 6082
all 6083
all 6084
all 6085
spec 711 1300 712
spec 6086 3542 6087
spec 6076 1 6088
spec 6068 5788 6089
spec 6061 8 6090
mp 676 6091 718
+ 1299 3541
= 6093 5639
+ 1308 3549
= 6095 5646
+ 1417 3657
= 6097 5889
imp 6096 6098
imp 676 6099
+ 1321 3565
= 6101 8
+ 1425 3665
= 6103 684
imp 6102 6104
imp 676 6105
all 6106
+ 1335 3577
= 6108 8
+ 1434 3673
= 6110 217
imp 6109 6111
imp 689 6112
all 6113
all 6114
+ 6035 96
= 6116 8
+ 51 6035
+ 6118 471
= 6119 217
imp 6117 6120
imp 689 6121
all 6122
all 6123
all 6124
spec 711 1299 712
spec 6125 3541 6126
spec 6115 1 6127
spec 6107 5639 6128
spec 6100 20 6129
mp 676 6130 718
+ 1457 3700
= 6132 5746
imp 4405 6133
imp 398 6134
+ 1462 3708
= 6136 435
imp 4411 6137
imp 398 6138
all 6139
+ 1468 3716
= 6141 217
imp 4418 6142
imp 440 6143
all 6144
all 6145
+ 55 1017
+ 6147 471
= 6148 217
imp 1145 6149
imp 440 6150
all 6151
all 6152
all 6153
spec 487 765 500
spec 6154 3540 6155
spec 6146 54 6156
spec 6140 3540 6157
spec 6135 96 6158
mp 398 6159 506
mp 4403 6160 4456
mp 6094 6131 6161
mp 6055 6092 6162
mp 6013 6053 6163
= 111 1573
+ 1573 0
= 3342 6166
imp 1502 6167
imp 6165 6168
= 5199 11
imp 4466 6170
imp 4471 6171
all 6172
+ 206 20
= 6174 11
imp 187 6175
imp 3779 6176
all 6177
all 6178
spec 194 96 259
spec 6179 111 6180
spec 6173 1302 6181
spec 6169 3544 6182
mp 1493 6183 1636
mp 3772 6184 3864
subst 6010 6011 5790 6164 6185
mp 5987 6009 6186
mp 1824 6187 1886
subst 5774 5791 5642 5986 6188
mp 5773 5787 6189
subst 5638 5643 5435 5772 6190
spec 197 2601 259
subst 5635 5636 5435 6191 6192
mp 5611 5634 6193
mp 1494 6194 1571
subst 5243 5436 5248 5610 6195
subst 5243 5248 5234 5431 6196
mp 5240 5241 6197
intro 6198
mp 5198 5238 6199
= 3481 3342
imp 6201 83
all 6202
imp 6203 83
= 3498 5199
imp 6205 83
all 6206
imp 6207 83
+ 5199 8
= 5208 6209
imp 6210 83
all 6211
imp 6212 83
imp 2950 6213
imp 6208 6214
+ 5414 0
= 6216 5219
imp 6217 83
all 6218
imp 6219 83
+ 5416 0
+ 5219 8
= 6221 6222
imp 6223 83
all 6224
imp 6225 83
imp 92 6226
imp 6220 6227
all 6228
+ 462 749
+ 6230 0
= 6231 96
imp 6232 83
all 6233
imp 6234 83
+ 6230 20
+ 6236 0
= 6237 119
imp 6238 83
all 6239
imp 6240 83
imp 92 6241
imp 6235 6242
all 6243
all 6244
spec 128 3523 259
spec 6245 343 6246
spec 6229 241 6247
spec 6215 20 6248
= 4495 207
imp 6250 83
all 6251
imp 6252 83
= 3498 4512
imp 6254 83
all 6255
imp 6256 83
imp 286 6257
imp 6253 6258
= 4506 206
imp 6260 83
all 6261
imp 6262 83
+ 206 8
= 4511 6264
imp 6265 83
all 6266
imp 6267 83
imp 92 6268
imp 6263 6269
all 6270
spec 4534 96 4535
spec 6271 130 6272
spec 6259 111 6273
mp 240 6274 259
mp 248 6275 259
mp 6204 6249 6276
mp 3000 6277 259
mp 5194 6200 6278
mp 5187 5188 6279
intro 6280
mp 3001 3005 6281
mp 264 5180 6282
intro 6283
imp 254 83
= 4495 8
imp 6286 83
all 6287
imp 6288 83
imp 6289 83
= 10 206
imp 6291 83
all 6292
imp 6293 83
imp 6290 6294
spec 180 111 259
spec 6295 20 6296
+ 207 96
s 6298
+ 6299 0
= 6300 6298
imp 6301 83
all 6302
imp 6303 83
spec 143 117 259
+ 241 207
+ 6306 0
= 6307 6298
imp 6308 83
all 6309
imp 6310 83
= 6300 6306
imp 6312 83
all 6313
imp 6314 83
+ 206 111
s 6316
+ 6317 0
+ 228 206
= 6318 6319
imp 6320 83
all 6321
imp 6322 83
+ 6319 0
= 6324 8
imp 6325 83
all 6326
imp 6327 83
= 6318 8
imp 6329 83
all 6330
imp 6331 83
imp 6328 6332
imp 6323 6333
+ 442 207
s 6335
+ 6336 0
= 6337 20
imp 6338 83
all 6339
imp 6340 83
= 6337 8
imp 6342 83
all 6343
imp 6344 83
imp 92 6345
imp 6341 6346
all 6347
+ 130 111
s 117
spec 109 6350 259
spec 6348 6349 6351
spec 6334 117 6352
+ 6350 1
= 6354 6349
spec 6313 1 259
+ 6299 1
= 6357 0
= 0 6306
= 6306 0
+ 393 3544
+ 392 3543
= 6362 3536
+ 407 3551
= 6364 3556
+ 415 3558
= 6366 3560
imp 6365 6367
imp 676 6368
+ 429 3567
= 6370 8
+ 433 3570
= 6372 684
imp 6371 6373
imp 676 6374
all 6375
+ 450 3579
= 6377 8
+ 454 3582
= 6379 217
imp 6378 6380
imp 689 6381
all 6382
all 6383
+ 400 2334
+ 6385 96
= 6386 8
+ 51 6385
+ 6388 471
= 6389 217
imp 6387 6390
imp 689 6391
all 6392
all 6393
all 6394
spec 711 392 712
spec 6395 3543 6396
spec 6384 1 6397
spec 6376 3536 6398
spec 6369 0 6399
mp 676 6400 718
+ 391 3542
= 6402 3535
+ 406 3550
= 6404 3555
+ 513 3614
= 6406 3616
imp 6405 6407
imp 676 6408
+ 428 3566
= 6410 8
+ 522 3622
= 6412 684
imp 6411 6413
imp 676 6414
all 6415
+ 449 3578
= 6417 8
+ 531 3630
= 6419 217
imp 6418 6420
imp 689 6421
all 6422
all 6423
+ 51 2334
+ 6425 471
= 6426 217
imp 2379 6427
imp 689 6428
all 6429
all 6430
all 6431
spec 711 391 712
spec 6432 3542 6433
spec 6424 1 6434
spec 6416 3535 6435
spec 6409 8 6436
mp 676 6437 718
+ 561 3657
= 6439 3659
imp 4182 6440
imp 398 6441
+ 570 3665
= 6443 435
imp 4189 6444
imp 398 6445
all 6446
+ 580 3673
= 6448 217
imp 4197 6449
imp 440 6450
all 6451
all 6452
spec 2416 3541 2417
spec 6453 54 6454
spec 6447 3534 6455
spec 6442 20 6456
mp 398 6457 506
mp 4180 6458 4265
mp 6403 6438 6459
mp 6363 6401 6460
+ 388 407
= 241 6462
+ 6462 0
= 6306 6464
imp 1502 6465
imp 6463 6466
= 228 8
= 6319 11
imp 4466 6469
imp 6468 6470
all 6471
= 324 8
+ 324 20
= 6474 11
imp 187 6475
imp 6473 6476
all 6477
all 6478
spec 194 130 259
spec 6479 111 6480
spec 6472 393 6481
spec 6467 3544 6482
mp 734 6483 1890
mp 3772 6484 3864
subst 6360 6361 3537 6461 6485
refl 6349
law 6487
subst 6359 6349 3537 6486 6488
= 6350 3537
= 6299 4080
= 6357 4082
imp 2118 6492
imp 6491 6493
= 6317 8
+ 6317 1
= 6496 11
imp 2118 6497
imp 6495 6498
all 6499
= 6336 8
+ 6336 20
= 6502 11
imp 187 6503
imp 6501 6504
all 6505
all 6506
spec 194 6350 259
spec 6507 1 6508
spec 6500 3537 6509
spec 6494 1896 6510
= 6299 0
+ 54 117
+ 54 6298
= 6514 0
= 117 4109
= 6298 0
= 6514 1497
imp 6517 6518
imp 1496 6519
= 6316 0
+ 54 6316
= 6522 11
imp 6521 6523
imp 1501 6524
all 6525
spec 1512 117 1513
spec 6526 1298 6527
spec 6520 4109 6528
mp 1494 6529 1571
+ 3544 1683
+ 3543 1682
= 6532 4108
+ 3551 1688
= 6534 4114
+ 3558 1691
= 6536 4117
imp 6535 6537
imp 676 6538
+ 3567 1697
= 6540 8
+ 3570 1700
= 6542 684
imp 6541 6543
imp 676 6544
all 6545
+ 3579 1707
= 6547 8
+ 3582 1710
= 6549 217
imp 6548 6550
imp 689 6551
all 6552
all 6553
spec 3603 1682 3604
spec 6554 1 6555
spec 6546 4108 6556
spec 6539 0 6557
mp 676 6558 718
+ 3542 1681
= 6560 4107
+ 3550 1687
= 6562 4113
+ 3614 1726
= 6564 4152
imp 6563 6565
imp 676 6566
+ 3566 1696
= 6568 8
+ 3622 1733
= 6570 684
imp 6569 6571
imp 676 6572
all 6573
+ 3578 1706
= 6575 8
+ 3630 1741
= 6577 217
imp 6576 6578
imp 689 6579
all 6580
all 6581
spec 3646 1681 3647
spec 6582 1 6583
spec 6574 4107 6584
spec 6567 8 6585
mp 676 6586 718
+ 3541 766
= 6588 3541
+ 3549 774
= 6590 3549
+ 3657 1757
= 6592 4183
imp 6591 6593
imp 557 6594
+ 3565 786
= 6596 8
+ 3665 1764
= 6598 435
imp 6597 6599
imp 557 6600
all 6601
+ 3577 799
= 6603 8
+ 3673 1772
= 6605 217
imp 6604 6606
imp 576 6607
all 6608
all 6609
spec 3689 766 3690
spec 6610 54 6611
spec 6602 3541 6612
spec 6595 20 6613
mp 557 6614 625
+ 3700 900
= 6616 3700
imp 5930 6617
imp 676 6618
+ 3708 907
= 6620 684
imp 5936 6621
imp 676 6622
all 6623
+ 3716 915
= 6625 217
imp 5943 6626
imp 689 6627
all 6628
all 6629
spec 3732 765 3733
spec 6630 1 6631
spec 6624 3540 6632
spec 6619 96 6633
mp 676 6634 718
mp 5928 6635 5982
mp 6589 6615 6636
mp 6561 6587 6637
mp 6533 6559 6638
= 6298 3775
imp 1825 6640
imp 3774 6641
= 6316 11
imp 273 6643
imp 3779 6644
all 6645
spec 3790 20 3791
spec 6646 3544 6647
spec 6642 1683 6648
mp 3772 6649 3864
mp 1824 6650 1886
subst 6517 6531 4109 6639 6651
mp 6516 6530 6652
subst 6515 4110 3537 4268 6653
spec 197 117 259
subst 6512 6513 3537 6654 6655
mp 6490 6511 6656
mp 2114 6657 2828
subst 6358 3871 3537 4078 6658
subst 6358 3537 6349 6489 6659
mp 6355 6356 6660
intro 6661
mp 6315 6353 6662
= 229 206
imp 6664 83
all 6665
imp 6666 83
= 6324 6264
imp 6668 83
all 6669
imp 6670 83
imp 6289 6671
imp 6667 6672
= 2946 442
imp 6674 83
all 6675
imp 6676 83
+ 6474 0
+ 442 8
= 6678 6679
imp 6680 83
all 6681
imp 6682 83
imp 92 6683
imp 6677 6684
all 6685
+ 749 0
= 6687 96
imp 6688 83
all 6689
imp 6690 83
+ 749 20
+ 6692 0
= 6693 119
imp 6694 83
all 6695
imp 6696 83
imp 92 6697
imp 6691 6698
all 6699
all 6700
spec 128 130 259
spec 6701 111 6702
spec 6686 111 6703
spec 6673 20 6704
mp 248 6705 259
mp 254 6706 259
mp 6311 6663 6707
mp 6304 6305 6708
intro 6709
mp 6285 6297 6710
mp 248 259 6711
mp 249 6284 6712
mp 258 259 6713
intro 6714
mp 260 4551 6715
intro 6716
dne 6717
intro 6718
spec 3003 111 3004
s 3342
+ 6721 0
= 6722 3342
imp 6723 83
all 6724
imp 6725 83
spec 143 343 259
+ 207 228
+ 6728 0
= 6729 3342
imp 6730 83
all 6731
imp 6732 83
= 6722 6728
imp 6734 83
all 6735
imp 6736 83
s 5199
+ 6738 0
+ 206 324
= 6739 6740
imp 6741 83
all 6742
imp 6743 83
+ 6740 0
= 6745 8
imp 6746 83
all 6747
imp 6748 83
= 6739 8
imp 6750 83
all 6751
imp 6752 83
imp 6749 6753
imp 6744 6754
s 5219
+ 6756 0
= 6757 20
imp 6758 83
all 6759
imp 6760 83
= 6757 8
imp 6762 83
all 6763
imp 6764 83
imp 92 6765
imp 6761 6766
all 6767
+ 111 241
s 343
spec 109 6770 259
spec 6768 6769 6771
spec 6755 343 6772
+ 6770 1
= 6774 6769
spec 6735 1 259
+ 6721 1
= 6777 0
+ 199 5432
+ 388 6779
+ 51 6780
= 0 6728
= 6728 0
+ 3544 980
+ 3543 979
= 6785 6780
+ 3551 985
+ 389 5439
+ 199 6788
= 6787 6789
+ 3558 989
+ 51 6789
= 6791 6792
imp 6790 6793
imp 676 6794
+ 3567 995
= 6796 8
+ 3570 999
= 6798 684
imp 6797 6799
imp 676 6800
all 6801
+ 3579 1006
= 6803 8
+ 3582 1010
= 6805 217
imp 6804 6806
imp 689 6807
all 6808
all 6809
spec 3603 979 3604
spec 6810 1 6811
spec 6802 6780 6812
spec 6795 0 6813
mp 676 6814 718
+ 3542 385
= 6816 6779
+ 3550 403
= 6818 6788
+ 3614 1042
+ 51 6788
= 6820 6821
imp 6819 6822
imp 676 6823
+ 3566 425
= 6825 8
+ 3622 1050
= 6827 684
imp 6826 6828
imp 676 6829
all 6830
+ 3578 446
= 6832 8
+ 3630 1059
= 6834 217
imp 6833 6835
imp 689 6836
all 6837
all 6838
spec 3646 385 3647
spec 6839 1 6840
spec 6831 6779 6841
spec 6824 8 6842
mp 676 6843 718
+ 3541 384
= 6845 5432
+ 3549 402
= 6847 5439
+ 3657 560
+ 51 5439
= 6849 6850
imp 6848 6851
imp 676 6852
+ 3565 424
= 6854 8
+ 3665 569
= 6856 684
imp 6855 6857
imp 676 6858
all 6859
+ 3577 445
= 6861 8
+ 3673 579
= 6863 217
imp 6862 6864
imp 689 6865
all 6866
all 6867
+ 3682 471
= 6869 217
imp 3681 6870
imp 689 6871
all 6872
all 6873
all 6874
spec 711 3541 712
spec 6875 384 6876
spec 6868 1 6877
spec 6860 5432 6878
spec 6853 20 6879
mp 676 6880 718
+ 3700 631
= 6882 5575
imp 3699 6883
imp 557 6884
+ 3708 640
= 6886 435
imp 3707 6887
imp 557 6888
all 6889
+ 3716 649
= 6891 217
imp 3715 6892
imp 576 6893
all 6894
all 6895
+ 3725 590
= 6897 217
imp 3724 6898
imp 576 6899
all 6900
all 6901
all 6902
spec 606 3540 619
spec 6903 383 6904
spec 6896 54 6905
spec 6890 3533 6906
spec 6885 96 6907
mp 557 6908 625
mp 3697 6909 3767
mp 6846 6881 6910
mp 6817 6844 6911
mp 6786 6815 6912
= 6728 3775
imp 744 6914
imp 3774 6915
= 6740 11
imp 1202 6917
imp 3779 6918
all 6919
spec 3790 241 3791
spec 6920 3544 6921
spec 6916 980 6922
mp 3772 6923 3864
mp 1194 6924 1640
subst 6783 6784 6781 6913 6925
refl 6769
law 6927
subst 6782 6769 6781 6926 6928
+ 6781 1896
+ 6780 768
= 6931 6780
+ 6789 776
= 6933 6789
+ 6792 1902
= 6935 6792
imp 6934 6936
imp 676 6937
+ 374 5449
+ 389 6939
+ 6940 788
= 6941 8
+ 51 6940
+ 6943 1914
= 6944 684
imp 6942 6945
imp 676 6946
all 6947
+ 400 5460
+ 374 6949
+ 6950 801
= 6951 8
+ 51 6950
+ 6953 1927
= 6954 217
imp 6952 6955
imp 689 6956
all 6957
all 6958
+ 422 5472
+ 400 6960
+ 6961 96
= 6962 8
+ 51 6961
+ 6964 471
= 6965 217
imp 6963 6966
imp 689 6967
all 6968
all 6969
all 6970
spec 711 6780 712
spec 6971 768 6972
spec 6959 1 6973
spec 6948 6780 6974
spec 6938 0 6975
mp 676 6976 718
+ 6779 767
= 6978 6779
+ 6788 775
= 6980 6788
+ 6821 830
= 6982 6821
imp 6981 6983
imp 676 6984
+ 6939 787
= 6986 8
+ 51 6939
+ 6988 837
= 6989 684
imp 6987 6990
imp 676 6991
all 6992
+ 6949 800
= 6994 8
+ 51 6949
+ 6996 845
= 6997 217
imp 6995 6998
imp 689 6999
all 7000
all 7001
+ 6960 96
= 7003 8
+ 51 6960
+ 7005 471
= 7006 217
imp 7004 7007
imp 689 7008
all 7009
all 7010
all 7011
spec 711 6779 712
spec 7012 767 7013
spec 7002 1 7014
spec 6993 6779 7015
spec 6985 8 7016
mp 676 7017 718
+ 5432 766
= 7019 5432
+ 5439 774
= 7021 5439
+ 6850 861
= 7023 6850
imp 7022 7024
imp 676 7025
+ 5449 786
= 7027 8
+ 51 5449
+ 7029 868
= 7030 684
imp 7028 7031
imp 676 7032
all 7033
+ 5460 799
= 7035 8
+ 51 5460
+ 7037 876
= 7038 217
imp 7036 7039
imp 689 7040
all 7041
all 7042
+ 51 5472
+ 7044 471
= 7045 217
imp 5560 7046
imp 689 7047
all 7048
all 7049
all 7050
spec 711 5432 712
spec 7051 766 7052
spec 7043 1 7053
spec 7034 5432 7054
spec 7026 20 7055
mp 676 7056 718
+ 5575 900
= 7058 5575
imp 4010 7059
imp 398 7060
+ 5580 907
= 7062 435
imp 4016 7063
imp 398 7064
all 7065
+ 5586 915
= 7067 217
imp 4024 7068
imp 440 7069
all 7070
all 7071
spec 5600 765 5601
spec 7072 54 7073
spec 7066 3533 7074
spec 7061 96 7075
mp 398 7076 506
mp 4008 7077 4074
mp 7020 7057 7078
mp 6979 7018 7079
mp 6932 6977 7080
= 6770 6781
+ 388 6789
= 6721 7083
+ 7083 0
= 6777 7085
imp 2118 7086
imp 7084 7087
= 6738 8
+ 6738 1
= 7090 11
imp 2118 7091
imp 7089 7092
all 7093
= 6756 8
+ 6756 20
= 7096 11
imp 187 7097
imp 7095 7098
all 7099
all 7100
spec 194 6770 259
spec 7101 1 7102
spec 7094 6781 7103
spec 7088 1896 7104
= 6721 0
+ 54 343
+ 54 3342
= 7108 0
+ 1298 5790
+ 1297 5789
= 7111 6780
+ 1307 5795
= 7113 6789
+ 1313 5798
= 7115 6792
imp 7114 7116
imp 676 7117
+ 1320 5804
= 7119 8
+ 1326 5807
= 7121 684
imp 7120 7122
imp 676 7123
all 7124
+ 1334 5814
= 7126 8
+ 1340 5817
= 7128 217
imp 7127 7129
imp 689 7130
all 7131
all 7132
spec 1360 5789 1361
spec 7133 1 7134
spec 7125 6780 7135
spec 7118 0 7136
mp 676 7137 718
+ 1296 5788
= 7139 6779
+ 1306 5794
= 7141 6788
+ 1371 5847
= 7143 6821
imp 7142 7144
imp 676 7145
+ 1319 5803
= 7147 8
+ 1379 5854
= 7149 684
imp 7148 7150
imp 676 7151
all 7152
+ 1333 5813
= 7154 8
+ 1388 5862
= 7156 217
imp 7155 7157
imp 689 7158
all 7159
all 7160
spec 1405 5788 1406
spec 7161 1 7162
spec 7153 6779 7163
spec 7146 8 7164
mp 676 7165 718
+ 1416 5889
= 7167 6850
imp 5718 7168
imp 676 7169
+ 1424 5896
= 7171 684
imp 5725 7172
imp 676 7173
all 7174
+ 1433 5904
= 7176 217
imp 5733 7177
imp 689 7178
all 7179
all 7180
spec 1450 5639 1451
spec 7181 1 7182
spec 7175 5432 7183
spec 7170 20 7184
mp 676 7185 718
mp 5716 7186 5769
mp 7140 7166 7187
mp 7112 7138 7188
= 7108 1497
imp 6010 7190
imp 1496 7191
= 5199 0
+ 54 5199
= 7194 11
imp 7193 7195
imp 1501 7196
all 7197
spec 1512 343 1513
spec 7198 1298 7199
spec 7192 5790 7200
mp 1494 7201 1571
mp 5987 7202 6186
subst 7109 7110 6781 7189 7203
spec 197 343 259
subst 7106 7107 6781 7204 7205
mp 7082 7105 7206
mp 2114 7207 2828
subst 6778 6930 6781 7081 7208
subst 6778 6781 6769 6929 7209
mp 6775 6776 7210
intro 7211
mp 6737 6773 7212
= 6745 4512
imp 7214 83
all 7215
imp 7216 83
imp 2950 7217
imp 6253 7218
spec 6271 241 6272
spec 7219 111 7220
mp 240 7221 259
mp 233 7222 259
mp 6733 7213 7223
mp 6726 6727 7224
intro 7225
mp 257 6720 7226
mp 240 259 7227
mp 242 6719 7228
intro 7229
mp 257 6720 259
mp 240 7230 7231
mp 258 259 7232
intro 7233
+ 6298 111
s 7235
+ 7236 0
= 7237 7235
imp 7238 83
all 7239
imp 7240 83
+ 117 96
spec 143 7242 259
+ 228 207
+ 7244 241
+ 7245 0
= 7246 7235
imp 7247 83
all 7248
imp 7249 83
= 7237 7245
imp 7251 83
all 7252
imp 7253 83
+ 6316 207
s 7255
+ 7256 0
+ 324 206
+ 7258 228
= 7257 7259
imp 7260 83
all 7261
imp 7262 83
+ 7259 0
= 7264 8
imp 7265 83
all 7266
imp 7267 83
= 7257 8
imp 7269 83
all 7270
imp 7271 83
imp 7268 7272
imp 7263 7273
+ 6335 206
s 7275
+ 7276 0
= 7277 20
imp 7278 83
all 7279
imp 7280 83
= 7277 8
imp 7282 83
all 7283
imp 7284 83
imp 92 7285
imp 7281 7286
all 7287
+ 241 111
+ 7289 130
s 7242
spec 109 7291 259
spec 7288 7290 7292
spec 7274 7242 7293
+ 7291 54
= 7295 7290
spec 7252 54 259
+ 7236 54
= 7298 0
= 0 7245
= 7245 0
+ 6781 393
+ 6780 392
= 7303 5247
+ 6789 407
= 7305 5258
+ 6792 415
= 7307 5261
imp 7306 7308
imp 676 7309
+ 6940 429
= 7311 8
+ 6943 433
= 7313 684
imp 7312 7314
imp 676 7315
all 7316
+ 6950 450
= 7318 8
+ 6953 454
= 7320 217
imp 7319 7321
imp 689 7322
all 7323
all 7324
spec 6971 392 6972
spec 7325 1 7326
spec 7317 5247 7327
spec 7310 0 7328
mp 676 7329 718
+ 6779 391
= 7331 5246
+ 6788 406
= 7333 5257
+ 6821 513
= 7335 5290
imp 7334 7336
imp 676 7337
+ 6939 428
= 7339 8
+ 6988 522
= 7341 684
imp 7340 7342
imp 676 7343
all 7344
+ 6949 449
= 7346 8
+ 6996 531
= 7348 217
imp 7347 7349
imp 689 7350
all 7351
all 7352
spec 7012 391 7013
spec 7353 1 7354
spec 7345 5246 7355
spec 7338 8 7356
mp 676 7357 718
+ 6850 561
= 7359 5319
imp 5536 7360
imp 557 7361
+ 7029 570
= 7363 435
imp 5543 7364
imp 557 7365
all 7366
+ 7037 580
= 7368 217
imp 5551 7369
imp 576 7370
all 7371
all 7372
+ 7044 590
= 7374 217
imp 5560 7375
imp 576 7376
all 7377
all 7378
all 7379
spec 606 5432 619
spec 7380 390 7381
spec 7373 54 7382
spec 7367 5245 7383
spec 7362 20 7384
mp 557 7385 625
mp 5534 7386 5607
mp 7332 7358 7387
mp 7304 7330 7388
= 7289 6781
= 7244 7083
= 7245 7085
imp 738 7392
imp 7391 7393
= 7258 8
= 7259 11
imp 744 7396
imp 7395 7397
all 7398
+ 749 442
= 7400 8
+ 7400 20
= 7402 11
imp 187 7403
imp 7401 7404
all 7405
all 7406
spec 194 7289 259
spec 7407 130 7408
spec 7399 6781 7409
spec 7394 393 7410
= 7244 0
+ 980 3544
+ 979 3543
= 7414 6780
+ 985 3551
= 7416 6789
+ 989 3558
= 7418 6792
imp 7417 7419
imp 676 7420
+ 995 3567
= 7422 8
+ 999 3570
= 7424 684
imp 7423 7425
imp 676 7426
all 7427
+ 1006 3579
= 7429 8
+ 1010 3582
= 7431 217
imp 7430 7432
imp 689 7433
all 7434
all 7435
+ 400 466
+ 7437 96
= 7438 8
+ 51 7437
+ 7440 471
= 7441 217
imp 7439 7442
imp 689 7443
all 7444
all 7445
all 7446
spec 711 979 712
spec 7447 3543 7448
spec 7436 1 7449
spec 7428 6780 7450
spec 7421 0 7451
mp 676 7452 718
+ 385 3542
= 7454 6779
+ 403 3550
= 7456 6788
+ 1042 3614
= 7458 6821
imp 7457 7459
imp 676 7460
+ 425 3566
= 7462 8
+ 1050 3622
= 7464 684
imp 7463 7465
imp 676 7466
all 7467
+ 446 3578
= 7469 8
+ 1059 3630
= 7471 217
imp 7470 7472
imp 689 7473
all 7474
all 7475
+ 51 466
+ 7477 471
= 7478 217
imp 539 7479
imp 689 7480
all 7481
all 7482
all 7483
spec 711 385 712
spec 7484 3542 7485
spec 7476 1 7486
spec 7468 6779 7487
spec 7461 8 7488
mp 676 7489 718
+ 384 3541
= 7491 5432
+ 402 3549
= 7493 5439
+ 560 3657
= 7495 6850
imp 7494 7496
imp 676 7497
+ 424 3565
= 7499 8
+ 569 3665
= 7501 684
imp 7500 7502
imp 676 7503
all 7504
+ 445 3577
= 7506 8
+ 579 3673
= 7508 217
imp 7507 7509
imp 689 7510
all 7511
all 7512
spec 889 3541 890
spec 7513 1 7514
spec 7505 5432 7515
spec 7498 20 7516
mp 676 7517 718
+ 631 3700
= 7519 5575
imp 4213 7520
imp 398 7521
+ 640 3708
= 7523 435
imp 4219 7524
imp 398 7525
all 7526
+ 649 3716
= 7528 217
imp 4226 7529
imp 440 7530
all 7531
all 7532
spec 666 3540 667
spec 7533 54 7534
spec 7527 3533 7535
spec 7522 96 7536
mp 398 7537 506
mp 4211 7538 4264
mp 7492 7518 7539
mp 7455 7490 7540
mp 7415 7453 7541
+ 388 985
= 228 7543
+ 7543 0
= 7244 7545
imp 1502 7546
imp 7544 7547
= 7258 11
imp 4466 7549
imp 6473 7550
all 7551
= 749 8
= 6692 11
imp 187 7554
imp 7553 7555
all 7556
all 7557
spec 194 241 259
spec 7558 111 7559
spec 7552 980 7560
spec 7548 3544 7561
mp 1194 7562 1640
mp 3772 7563 3864
subst 7412 7413 6781 7542 7564
mp 7390 7411 7565
mp 734 7566 1890
subst 7301 7302 5248 7389 7567
refl 7290
law 7569
subst 7300 7290 5248 7568 7570
= 7291 5435
= 7236 5612
= 7298 5614
imp 1518 7574
imp 7573 7575
= 7256 8
+ 7256 54
= 7578 11
imp 1518 7579
imp 7577 7580
all 7581
= 7276 8
+ 7276 20
= 7584 11
imp 187 7585
imp 7583 7586
all 7587
all 7588
spec 194 7291 259
spec 7589 54 7590
spec 7582 5435 7591
spec 7576 1298 7592
= 7236 0
+ 54 7242
+ 54 7235
= 7596 0
= 7242 5642
= 7235 0
= 7596 1497
imp 7599 7600
imp 1496 7601
= 7255 0
+ 54 7255
= 7604 11
imp 7603 7605
imp 1501 7606
all 7607
spec 1512 7242 1513
spec 7608 1298 7609
spec 7602 5642 7610
mp 1494 7611 1571
+ 4109 1302
+ 4108 1301
= 7614 5641
+ 4114 1310
= 7616 5648
+ 4117 1314
= 7618 5651
imp 7617 7619
imp 676 7620
+ 4123 1323
= 7622 8
+ 4126 1327
= 7624 684
imp 7623 7625
imp 676 7626
all 7627
+ 4133 1337
= 7629 8
+ 4136 1341
= 7631 217
imp 7630 7632
imp 689 7633
all 7634
all 7635
+ 441 3591
+ 400 7637
+ 7638 96
= 7639 8
+ 51 7638
+ 7641 471
= 7642 217
imp 7640 7643
imp 689 7644
all 7645
all 7646
all 7647
spec 711 4108 712
spec 7648 1301 7649
spec 7636 1 7650
spec 7628 5641 7651
spec 7621 0 7652
mp 676 7653 718
+ 4107 1300
= 7655 5640
+ 4113 1309
= 7657 5647
+ 4152 1372
= 7659 5688
imp 7658 7660
imp 676 7661
+ 4122 1322
= 7663 8
+ 4159 1380
= 7665 684
imp 7664 7666
imp 676 7667
all 7668
+ 4132 1336
= 7670 8
+ 4167 1389
= 7672 217
imp 7671 7673
imp 689 7674
all 7675
all 7676
+ 7637 96
= 7678 8
+ 51 7637
+ 7680 471
= 7681 217
imp 7679 7682
imp 689 7683
all 7684
all 7685
all 7686
spec 711 4107 712
spec 7687 1300 7688
spec 7677 1 7689
spec 7669 5640 7690
spec 7662 8 7691
mp 676 7692 718
+ 3541 1299
= 7694 5639
+ 3549 1308
= 7696 5646
+ 4183 1417
= 7698 5719
imp 7697 7699
imp 398 7700
+ 3565 1321
= 7702 8
+ 4190 1425
= 7704 435
imp 7703 7705
imp 398 7706
all 7707
+ 3577 1335
= 7709 8
+ 4198 1434
= 7711 217
imp 7710 7712
imp 440 7713
all 7714
all 7715
+ 55 3591
+ 7717 471
= 7718 217
imp 3681 7719
imp 440 7720
all 7721
all 7722
all 7723
spec 487 3541 500
spec 7724 1299 7725
spec 7716 54 7726
spec 7708 5639 7727
spec 7701 20 7728
mp 398 7729 506
+ 3700 1457
= 7731 5746
imp 5930 7732
imp 557 7733
+ 3708 1462
= 7735 435
imp 5936 7736
imp 557 7737
all 7738
+ 3716 1468
= 7740 217
imp 5943 7741
imp 576 7742
all 7743
all 7744
spec 6903 765 6904
spec 7745 54 7746
spec 7739 3540 7747
spec 7734 96 7748
mp 557 7749 625
mp 5928 7750 5982
mp 7695 7730 7751
mp 7656 7693 7752
mp 7615 7654 7753
+ 388 4114
= 6298 7755
+ 7755 0
= 7235 7757
imp 273 7758
imp 7756 7759
= 6316 8
= 7255 11
imp 1502 7762
imp 7761 7763
all 7764
= 6335 8
+ 6335 20
= 7767 11
imp 187 7768
imp 7766 7769
all 7770
all 7771
spec 194 117 259
spec 7772 96 7773
spec 7765 4109 7774
spec 7760 1302 7775
mp 6516 7776 6652
mp 1493 7777 1636
subst 7599 7613 5642 7754 7778
mp 7598 7612 7779
subst 7597 5643 5435 5772 7780
spec 197 7242 259
subst 7594 7595 5435 7781 7782
mp 7572 7593 7783
mp 1494 7784 1571
subst 7299 5436 5248 5610 7785
subst 7299 5248 7290 7571 7786
mp 7296 7297 7787
intro 7788
mp 7254 7294 7789
+ 7244 0
= 7791 6298
imp 7792 83
all 7793
imp 7794 83
+ 7258 0
= 7796 6316
imp 7797 83
all 7798
imp 7799 83
+ 6316 8
= 7264 7801
imp 7802 83
all 7803
imp 7804 83
imp 286 7805
imp 7800 7806
+ 7400 0
= 7808 6335
imp 7809 83
all 7810
imp 7811 83
+ 7402 0
+ 6335 8
= 7813 7814
imp 7815 83
all 7816
imp 7817 83
imp 92 7818
imp 7812 7819
all 7820
+ 2866 462
+ 7822 0
= 7823 96
imp 7824 83
all 7825
imp 7826 83
+ 7822 20
+ 7828 0
= 7829 119
imp 7830 83
all 7831
imp 7832 83
imp 92 7833
imp 7827 7834
all 7835
all 7836
spec 128 7289 259
spec 7837 117 7838
spec 7821 130 7839
spec 7807 96 7840
= 2946 206
imp 7842 83
all 7843
imp 7844 83
= 7796 6264
imp 7846 83
all 7847
imp 7848 83
imp 6289 7849
imp 7845 7850
= 6687 442
imp 7852 83
all 7853
imp 7854 83
= 6693 6679
imp 7856 83
all 7857
imp 7858 83
imp 92 7859
imp 7855 7860
all 7861
+ 2866 0
= 7863 96
imp 7864 83
all 7865
imp 7866 83
+ 2866 20
+ 7868 0
= 7869 119
imp 7870 83
all 7871
imp 7872 83
imp 92 7873
imp 7867 7874
all 7875
all 7876
spec 128 241 259
spec 7877 111 7878
spec 7862 111 7879
spec 7851 20 7880
mp 233 7881 259
mp 254 7882 259
mp 7795 7841 7883
mp 281 7884 259
mp 7250 7790 7885
mp 7241 7243 7886
intro 7887
mp 282 294 7888
mp 116 277 7889
+ 3478 8
+ 7891 96
s 7892
+ 7893 0
= 7894 7892
imp 7895 83
all 7896
imp 7897 83
+ 8 96
+ 7899 0
+ 7900 20
spec 143 7901 259
= 3016 7892
imp 7903 83
all 7904
imp 7905 83
= 7894 3015
imp 7907 83
all 7908
imp 7909 83
+ 3471 20
+ 7911 111
s 7912
+ 7913 0
= 7914 3028
imp 7915 83
all 7916
imp 7917 83
= 7914 8
imp 7919 83
all 7920
imp 7921 83
imp 3037 7922
imp 7918 7923
+ 3490 96
+ 7925 207
s 7926
+ 7927 0
= 7928 20
imp 7929 83
all 7930
imp 7931 83
= 7928 8
imp 7933 83
all 7934
imp 7935 83
imp 92 7936
imp 7932 7937
all 7938
s 7901
spec 109 7940 259
spec 7939 3058 7941
spec 7924 7901 7942
+ 7940 54
= 7944 3058
spec 7908 54 259
+ 7893 54
= 7947 0
= 7940 2146
= 7893 4723
= 7947 4725
imp 1518 7951
imp 7950 7952
= 7913 8
+ 7913 54
= 7955 11
imp 1518 7956
imp 7954 7957
all 7958
= 7927 8
+ 7927 20
= 7961 11
imp 187 7962
imp 7960 7963
all 7964
all 7965
spec 194 7940 259
spec 7966 54 7967
spec 7959 2146 7968
spec 7953 1298 7969
= 7893 0
+ 54 7901
+ 54 7892
= 7973 0
= 7901 4752
= 7892 0
= 7973 1497
imp 7976 7977
imp 1496 7978
= 7912 0
+ 54 7912
= 7981 11
imp 7980 7982
imp 1501 7983
all 7984
spec 1512 7901 1513
spec 7985 1298 7986
spec 7979 4752 7987
mp 1494 7988 1571
+ 371 1300
+ 55 7990
+ 7991 1683
+ 7990 1682
= 7993 4751
+ 372 1309
+ 7995 1688
= 7996 4757
+ 55 7995
+ 7998 1691
= 7999 4760
imp 7997 8000
imp 398 8001
+ 373 1322
+ 8003 1697
= 8004 8
+ 55 8003
+ 8006 1700
= 8007 435
imp 8005 8008
imp 398 8009
all 8010
+ 399 1336
+ 8012 1707
= 8013 8
+ 55 8012
+ 8015 1710
= 8016 217
imp 8014 8017
imp 440 8018
all 8019
all 8020
+ 421 6036
+ 8022 96
= 8023 8
+ 55 8022
+ 8025 471
= 8026 217
imp 8024 8027
imp 440 8028
all 8029
all 8030
all 8031
spec 487 7990 500
spec 8032 1682 8033
spec 8021 54 8034
spec 8011 4751 8035
spec 8002 0 8036
mp 398 8037 506
+ 1300 1681
= 8039 4750
+ 1309 1687
= 8041 4756
+ 55 1309
+ 8043 1726
= 8044 4795
imp 8042 8045
imp 398 8046
+ 1322 1696
= 8048 8
+ 55 1322
+ 8050 1733
= 8051 435
imp 8049 8052
imp 398 8053
all 8054
+ 1336 1706
= 8056 8
+ 55 1336
+ 8058 1741
= 8059 217
imp 8057 8060
imp 440 8061
all 8062
all 8063
+ 55 6036
+ 8065 471
= 8066 217
imp 6078 8067
imp 440 8068
all 8069
all 8070
all 8071
spec 487 1300 500
spec 8072 1681 8073
spec 8064 54 8074
spec 8055 4750 8075
spec 8047 8 8076
mp 398 8077 506
+ 1299 766
= 8079 1299
+ 1308 774
= 8081 1308
+ 1417 1757
= 8083 4822
imp 8082 8084
imp 557 8085
+ 1321 786
= 8087 8
+ 1425 1764
= 8089 435
imp 8088 8090
imp 557 8091
all 8092
+ 1335 799
= 8094 8
+ 1434 1772
= 8096 217
imp 8095 8097
imp 576 8098
all 8099
all 8100
+ 6118 590
= 8102 217
imp 6117 8103
imp 576 8104
all 8105
all 8106
all 8107
spec 606 1299 619
spec 8108 766 8109
spec 8101 54 8110
spec 8093 1299 8111
spec 8086 20 8112
mp 557 8113 625
+ 1457 900
= 8115 1457
imp 2721 8116
imp 398 8117
+ 1462 907
= 8119 435
imp 2727 8120
imp 398 8121
all 8122
+ 1468 915
= 8124 217
imp 2734 8125
imp 440 8126
all 8127
all 8128
spec 6154 765 6155
spec 8129 54 8130
spec 8123 765 8131
spec 8118 96 8132
mp 398 8133 506
mp 2719 8134 2765
mp 8080 8114 8135
mp 8040 8078 8136
mp 7994 8038 8137
= 7900 7991
+ 371 7995
= 7891 8140
+ 8140 0
= 7892 8142
imp 1825 8143
imp 8141 8144
= 7911 8
= 7912 11
imp 273 8147
imp 8146 8148
all 8149
= 7925 8
+ 7925 20
= 8152 11
imp 187 8153
imp 8151 8154
all 8155
all 8156
spec 194 7900 259
spec 8157 20 8158
spec 8150 7991 8159
spec 8145 1683 8160
= 7891 0
+ 51 7990
+ 8163 769
+ 7990 768
= 8165 7990
+ 7995 776
= 8167 7995
+ 51 7995
+ 8169 780
= 8170 7998
imp 8168 8171
imp 557 8172
+ 8003 788
= 8174 8
+ 51 8003
+ 8176 792
= 8177 435
imp 8175 8178
imp 557 8179
all 8180
+ 8012 801
= 8182 8
+ 51 8012
+ 8184 805
= 8185 217
imp 8183 8186
imp 576 8187
all 8188
all 8189
+ 51 8022
+ 8191 590
= 8192 217
imp 8024 8193
imp 576 8194
all 8195
all 8196
all 8197
spec 606 7990 619
spec 8198 768 8199
spec 8190 54 8200
spec 8181 7990 8201
spec 8173 0 8202
mp 557 8203 625
+ 1300 767
= 8205 1300
+ 1309 775
= 8207 1309
+ 8043 830
= 8209 8043
imp 8208 8210
imp 398 8211
+ 1322 787
= 8213 8
+ 8050 837
= 8215 435
imp 8214 8216
imp 398 8217
all 8218
+ 1336 800
= 8220 8
+ 8058 845
= 8222 217
imp 8221 8223
imp 440 8224
all 8225
all 8226
spec 8072 767 8073
spec 8227 54 8228
spec 8219 1300 8229
spec 8212 8 8230
mp 398 8231 506
+ 1417 861
= 8233 1417
imp 8082 8234
imp 676 8235
+ 1425 868
= 8237 684
imp 8088 8238
imp 676 8239
all 8240
+ 1434 876
= 8242 217
imp 8095 8243
imp 689 8244
all 8245
all 8246
spec 6125 766 6126
spec 8247 1 8248
spec 8241 1299 8249
spec 8236 20 8250
mp 676 8251 718
mp 8080 8252 8135
mp 8206 8232 8253
mp 8166 8204 8254
= 7899 8163
+ 388 7995
= 3478 8257
+ 8257 0
= 7891 8259
imp 88 8260
imp 8258 8261
= 3471 8
= 7911 11
imp 187 8264
imp 8263 8265
all 8266
= 3490 8
+ 3490 20
= 8269 11
imp 187 8270
imp 8268 8271
all 8272
all 8273
spec 194 7899 259
spec 8274 0 8275
spec 8267 8163 8276
spec 8262 769 8277
= 3478 0
+ 978 1302
+ 977 1301
= 8281 7990
+ 984 1310
= 8283 7995
+ 988 1314
= 8285 8169
imp 8284 8286
imp 676 8287
+ 994 1323
= 8289 8
+ 998 1327
= 8291 684
imp 8290 8292
imp 676 8293
all 8294
+ 1005 1337
= 8296 8
+ 1009 1341
= 8298 217
imp 8297 8299
imp 689 8300
all 8301
all 8302
spec 1030 1301 1031
spec 8303 1 8304
spec 8295 7990 8305
spec 8288 0 8306
mp 676 8307 718
+ 767 1300
= 8309 1300
+ 775 1309
= 8311 1309
+ 1041 1372
= 8313 8043
imp 8312 8314
imp 398 8315
+ 787 1322
= 8317 8
+ 1049 1380
= 8319 435
imp 8318 8320
imp 398 8321
all 8322
+ 800 1336
= 8324 8
+ 1058 1389
= 8326 217
imp 8325 8327
imp 440 8328
all 8329
all 8330
spec 1075 1300 1076
spec 8331 54 8332
spec 8323 1300 8333
spec 8316 8 8334
mp 398 8335 506
+ 861 1417
= 8337 1417
imp 4955 8338
imp 676 8339
+ 868 1425
= 8341 684
imp 4961 8342
imp 676 8343
all 8344
+ 876 1434
= 8346 217
imp 4968 8347
imp 689 8348
all 8349
all 8350
spec 1114 1299 1115
spec 8351 1 8352
spec 8345 1299 8353
spec 8340 20 8354
mp 676 8355 718
mp 4953 8356 5000
mp 8310 8336 8357
mp 8282 8308 8358
= 3478 1198
imp 273 8360
imp 1197 8361
= 3471 11
imp 1502 8363
imp 186 8364
all 8365
spec 1212 96 1213
spec 8366 978 8367
spec 8362 1302 8368
mp 1195 8369 1292
mp 1493 8370 1636
subst 8279 8280 8163 8359 8371
mp 8256 8278 8372
mp 952 8373 1676
subst 8162 8164 7991 8255 8374
mp 8139 8161 8375
mp 1824 8376 1886
subst 7976 7992 4752 8138 8377
mp 7975 7989 8378
subst 7974 4753 2146 4847 8379
spec 197 7901 259
subst 7971 7972 2146 8380 8381
mp 7949 7970 8382
mp 1494 8383 1571
subst 7948 4609 380 4721 8384
subst 7948 380 3058 3165 8385
mp 7945 7946 8386
intro 8387
mp 7910 7943 8388
= 3311 7891
imp 8390 83
all 8391
imp 8392 83
= 3316 7911
imp 8394 83
all 8395
imp 8396 83
+ 7911 8
= 3033 8398
imp 8399 83
all 8400
imp 8401 83
imp 2950 8402
imp 8397 8403
= 3328 7925
imp 8405 83
all 8406
imp 8407 83
+ 7925 8
= 3333 8409
imp 8410 83
all 8411
imp 8412 83
imp 92 8413
imp 8408 8414
all 8415
spec 3358 7900 3359
spec 8416 241 8417
spec 8404 20 8418
= 3367 3478
imp 8420 83
all 8421
imp 8422 83
= 3372 3471
imp 8424 83
all 8425
imp 8426 83
+ 3471 8
= 3316 8428
imp 8429 83
all 8430
imp 8431 83
imp 286 8432
imp 8427 8433
= 3384 3490
imp 8435 83
all 8436
imp 8437 83
+ 3490 8
= 3389 8439
imp 8440 83
all 8441
imp 8442 83
imp 92 8443
imp 8438 8444
all 8445
spec 3412 7899 3413
spec 8446 130 8447
spec 8434 0 8448
= 28 111
imp 8450 83
all 8451
imp 8452 83
spec 3430 96 3442
mp 158 8454 3447
spec 2971 96 2972
mp 234 8456 259
mp 8453 8455 8457
mp 8423 8449 8458
mp 3366 8459 3460
mp 8393 8419 8460
mp 3000 8461 259
mp 7906 8389 8462
mp 7898 7902 8463
intro 8464
mp 3001 3005 8465
mp 264 7890 8466
intro 8467
mp 255 8468 4545
intro 8469
mp 254 8470 4548
mp 258 259 8471
intro 8472
+ 7891 241
+ 8474 0
= 8475 4553
imp 8476 83
all 8477
imp 8478 83
= 4555 8474
imp 8480 83
all 8481
imp 8482 83
+ 7911 228
= 4574 8484
imp 8485 83
all 8486
imp 8487 83
+ 8484 0
= 8489 8
imp 8490 83
all 8491
imp 8492 83
imp 8493 4582
imp 8488 8494
+ 7900 130
spec 4599 8496 4601
spec 8495 4561 8497
+ 4600 1
= 8499 8496
spec 8481 1 259
+ 4554 1
= 8502 0
= 0 8474
= 8474 0
+ 7991 393
+ 7990 392
= 8507 2145
+ 7995 407
= 8509 2151
+ 7998 415
= 8511 2154
imp 8510 8512
imp 398 8513
+ 8003 429
= 8515 8
+ 8006 433
= 8517 435
imp 8516 8518
imp 398 8519
all 8520
+ 8012 450
= 8522 8
+ 8015 454
= 8524 217
imp 8523 8525
imp 440 8526
all 8527
all 8528
spec 8032 392 8033
spec 8529 54 8530
spec 8521 2145 8531
spec 8514 0 8532
mp 398 8533 506
+ 1300 391
= 8535 2144
+ 1309 406
= 8537 2150
+ 8043 513
= 8539 2197
imp 8538 8540
imp 398 8541
+ 1322 428
= 8543 8
+ 8050 522
= 8545 435
imp 8544 8546
imp 398 8547
all 8548
+ 1336 449
= 8550 8
+ 8058 531
= 8552 217
imp 8551 8553
imp 440 8554
all 8555
all 8556
spec 8072 391 8073
spec 8557 54 8558
spec 8549 2144 8559
spec 8542 8 8560
mp 398 8561 506
+ 1299 390
= 8563 384
+ 1308 405
= 8565 402
+ 1417 561
= 8567 2236
imp 8566 8568
imp 557 8569
+ 1321 427
= 8571 8
+ 1425 570
= 8573 435
imp 8572 8574
imp 557 8575
all 8576
+ 1335 448
= 8578 8
+ 1434 580
= 8580 217
imp 8579 8581
imp 576 8582
all 8583
all 8584
spec 8108 390 8109
spec 8585 54 8586
spec 8577 384 8587
spec 8570 20 8588
mp 557 8589 625
+ 1457 632
= 8591 631
imp 1124 8592
imp 398 8593
+ 1462 641
= 8595 435
imp 1130 8596
imp 398 8597
all 8598
+ 1468 650
= 8600 217
imp 1137 8601
imp 440 8602
all 8603
all 8604
spec 6154 383 6155
spec 8605 54 8606
spec 8599 383 8607
spec 8594 96 8608
mp 398 8609 506
mp 1122 8610 1189
mp 8564 8590 8611
mp 8536 8562 8612
mp 8508 8534 8613
= 8474 8142
imp 738 8615
imp 8141 8616
= 8484 11
imp 744 8618
imp 8146 8619
all 8620
spec 8157 130 8158
spec 8621 7991 8622
spec 8617 393 8623
mp 8139 8624 8375
mp 734 8625 1890
subst 8505 8506 2146 8614 8626
refl 8496
law 8628
subst 8504 8496 2146 8627 8629
+ 2146 1896
+ 2145 768
= 8632 2145
+ 2151 776
= 8634 2151
+ 2154 1902
= 8636 2154
imp 8635 8637
imp 398 8638
+ 2160 788
= 8640 8
+ 2163 1914
= 8642 435
imp 8641 8643
imp 398 8644
all 8645
+ 2170 801
= 8647 8
+ 2173 1927
= 8649 217
imp 8648 8650
imp 440 8651
all 8652
all 8653
spec 4644 768 4645
spec 8654 54 8655
spec 8646 2145 8656
spec 8639 0 8657
mp 398 8658 506
+ 2144 767
= 8660 2144
+ 2150 775
= 8662 2150
+ 2197 830
= 8664 2197
imp 8663 8665
imp 398 8666
+ 2159 787
= 8668 8
+ 2204 837
= 8670 435
imp 8669 8671
imp 398 8672
all 8673
+ 2169 800
= 8675 8
+ 2212 845
= 8677 217
imp 8676 8678
imp 440 8679
all 8680
all 8681
spec 4683 767 4684
spec 8682 54 8683
spec 8674 2144 8684
spec 8667 8 8685
mp 398 8686 506
+ 2236 861
= 8688 2236
imp 860 8689
imp 398 8690
+ 2243 868
= 8692 435
imp 867 8693
imp 398 8694
all 8695
+ 2251 876
= 8697 217
imp 875 8698
imp 440 8699
all 8700
all 8701
spec 4712 766 4713
spec 8702 54 8703
spec 8696 384 8704
spec 8691 20 8705
mp 398 8706 506
mp 858 8707 948
mp 8661 8687 8708
mp 8633 8659 8709
= 8502 4725
imp 2118 8711
imp 4724 8712
+ 4573 1
= 8714 11
imp 2118 8715
imp 4729 8716
all 8717
spec 4741 1 4742
spec 8718 2146 8719
spec 8713 1896 8720
mp 4722 8721 5127
mp 2114 8722 2828
subst 8503 8631 2146 8710 8723
subst 8503 2146 8496 8630 8724
mp 8500 8501 8725
intro 8726
mp 8483 8498 8727
+ 7891 0
= 8729 4552
imp 8730 83
all 8731
imp 8732 83
+ 7911 0
= 8734 4571
imp 8735 83
all 8736
imp 8737 83
= 8489 5143
imp 8739 83
all 8740
imp 8741 83
imp 286 8742
imp 8738 8743
+ 7925 0
= 8745 4585
imp 8746 83
all 8747
imp 8748 83
+ 8152 0
= 8750 5154
imp 8751 83
all 8752
imp 8753 83
imp 92 8754
imp 8749 8755
all 8756
+ 3509 111
+ 8758 0
= 8759 96
imp 8760 83
all 8761
imp 8762 83
+ 8758 20
+ 8764 0
= 8765 119
imp 8766 83
all 8767
imp 8768 83
imp 92 8769
imp 8763 8770
all 8771
all 8772
spec 128 7900 259
spec 8773 4560 8774
spec 8757 130 8775
spec 8744 96 8776
+ 3478 0
= 8778 295
imp 8779 83
all 8780
imp 8781 83
+ 3471 0
= 8783 319
imp 8784 83
all 8785
imp 8786 83
= 8734 2902
imp 8788 83
all 8789
imp 8790 83
imp 92 8791
imp 8787 8792
+ 3490 0
= 8794 343
imp 8795 83
all 8796
imp 8797 83
+ 8269 0
= 8799 2915
imp 8800 83
all 8801
imp 8802 83
imp 92 8803
imp 8798 8804
all 8805
+ 3509 0
= 8807 96
imp 8808 83
all 8809
imp 8810 83
+ 3509 20
+ 8812 0
= 8813 119
imp 8814 83
all 8815
imp 8816 83
imp 92 8817
imp 8811 8818
all 8819
all 8820
spec 128 7899 259
spec 8821 16 8822
spec 8806 0 8823
spec 8793 20 8824
= 112 20
imp 8826 83
all 8827
imp 8828 83
= 8783 21
imp 8830 83
all 8831
imp 8832 83
imp 268 8833
imp 101 8834
spec 126 96 2968
spec 8835 8 8836
mp 92 8837 2974
imp 273 268
spec 94 96 259
spec 8839 8 8840
subst 249 8 96 259 2981
mp 186 8841 8842
mp 8829 8838 8843
mp 8782 8825 8844
mp 5168 8845 5172
mp 8733 8777 8846
mp 281 8847 259
mp 8479 8728 8848
mp 4559 4562 8849
intro 8850
mp 282 294 8851
mp 116 277 8852
+ 4552 228
+ 8854 0
= 8855 7892
imp 8856 83
all 8857
imp 8858 83
= 7894 8854
imp 8860 83
all 8861
imp 8862 83
+ 4571 324
= 7914 8864
imp 8865 83
all 8866
imp 8867 83
+ 8864 0
= 8869 8
imp 8870 83
all 8871
imp 8872 83
imp 8873 7922
imp 8868 8874
+ 4560 241
spec 7939 8876 7941
spec 8875 7901 8877
+ 7940 1
= 8879 8876
spec 8861 1 259
+ 7893 1
= 8882 0
= 0 8854
= 8854 0
+ 4864 980
+ 4863 979
= 8887 2145
+ 4868 985
= 8889 2151
+ 4871 989
= 8891 2154
imp 8890 8892
imp 398 8893
+ 4876 995
= 8895 8
+ 4879 999
= 8897 435
imp 8896 8898
imp 398 8899
all 8900
+ 4885 1006
= 8902 8
+ 4888 1010
= 8904 217
imp 8903 8905
imp 440 8906
all 8907
all 8908
spec 4905 979 4906
spec 8909 54 8910
spec 8901 2145 8911
spec 8894 0 8912
mp 398 8913 506
+ 1681 385
= 8915 2144
+ 1687 403
= 8917 2150
+ 4916 1042
= 8919 2197
imp 8918 8920
imp 398 8921
+ 1696 425
= 8923 8
+ 4923 1050
= 8925 435
imp 8924 8926
imp 398 8927
all 8928
+ 1706 446
= 8930 8
+ 4931 1059
= 8932 217
imp 8931 8933
imp 440 8934
all 8935
all 8936
spec 4945 385 4946
spec 8937 54 8938
spec 8929 2144 8939
spec 8922 8 8940
mp 398 8941 506
+ 1757 560
= 8943 2236
imp 1085 8944
imp 398 8945
+ 1764 569
= 8947 435
imp 1091 8948
imp 398 8949
all 8950
+ 1772 579
= 8952 217
imp 1098 8953
imp 440 8954
all 8955
all 8956
spec 4395 384 4396
spec 8957 54 8958
spec 8951 384 8959
spec 8946 20 8960
mp 398 8961 506
mp 1083 8962 1190
mp 8916 8942 8963
mp 8888 8914 8964
= 8854 5007
imp 744 8966
imp 5006 8967
= 8864 11
imp 1202 8969
imp 5011 8970
all 8971
spec 5022 241 5023
spec 8972 4864 8973
spec 8968 980 8974
mp 5004 8975 5120
mp 1194 8976 1640
subst 8885 8886 2146 8965 8977
refl 8876
law 8979
subst 8884 8876 2146 8978 8980
= 8882 4725
imp 2118 8982
imp 7950 8983
+ 7913 1
= 8985 11
imp 2118 8986
imp 7954 8987
all 8988
spec 7966 1 7967
spec 8989 2146 8990
spec 8984 1896 8991
mp 7949 8992 8382
mp 2114 8993 2828
subst 8883 8631 2146 8710 8994
subst 8883 2146 8876 8981 8995
mp 8880 8881 8996
intro 8997
mp 8863 8878 8998
+ 4552 0
= 9000 7891
imp 9001 83
all 9002
imp 9003 83
+ 4571 0
= 9005 7911
imp 9006 83
all 9007
imp 9008 83
= 8869 8398
imp 9010 83
all 9011
imp 9012 83
imp 2950 9013
imp 9009 9014
+ 4585 0
= 9016 7925
imp 9017 83
all 9018
imp 9019 83
+ 5017 0
= 9021 8409
imp 9022 83
all 9023
imp 9024 83
imp 92 9025
imp 9020 9026
all 9027
+ 3342 206
+ 9029 0
= 9030 96
imp 9031 83
all 9032
imp 9033 83
+ 9029 20
+ 9035 0
= 9036 119
imp 9037 83
all 9038
imp 9039 83
imp 92 9040
imp 9034 9041
all 9042
all 9043
spec 128 4560 259
spec 9044 7900 9045
spec 9028 241 9046
spec 9015 20 9047
= 112 8
imp 9049 83
all 9050
imp 9051 83
= 9005 8428
imp 9053 83
all 9054
imp 9055 83
imp 9052 9056
imp 8427 9057
spec 8446 20 8447
spec 9058 0 9059
mp 8423 9060 8458
imp 1825 9052
spec 94 20 259
spec 9062 0 9063
subst 3444 0 20 259 3458
mp 187 9064 9065
mp 105 9061 9066
mp 9004 9048 9067
mp 3000 9068 259
mp 8859 8999 9069
mp 7898 7902 9070
intro 9071
mp 3001 3005 9072
mp 264 8853 9073
intro 9074
mp 249 9075 6712
mp 258 259 9076
intro 9077
mp 260 8473 9078
intro 9079
dne 9080
intro 9081
imp 240 83
spec 6295 96 6296
+ 207 111
s 9085
+ 9086 0
= 9087 9085
imp 9088 83
all 9089
imp 9090 83
spec 143 210 259
= 7791 9085
imp 9093 83
all 9094
imp 9095 83
= 9087 7244
imp 9097 83
all 9098
imp 9099 83
s 208
+ 9101 0
= 9102 7258
imp 9103 83
all 9104
imp 9105 83
= 7796 8
imp 9107 83
all 9108
imp 9109 83
= 9102 8
imp 9111 83
all 9112
imp 9113 83
imp 9110 9114
imp 9106 9115
+ 442 206
s 9117
+ 9118 0
= 9119 20
imp 9120 83
all 9121
imp 9122 83
= 9119 8
imp 9124 83
all 9125
imp 9126 83
imp 92 9127
imp 9123 9128
all 9129
s 210
spec 109 9131 259
spec 9130 7289 9132
spec 9116 210 9133
+ 9131 1
= 9135 7289
spec 9098 1 259
+ 9086 1
= 9138 0
= 0 7244
refl 7289
law 9141
subst 9140 7289 6781 7565 9142
= 9131 6781
= 9086 7083
= 9138 7085
imp 2118 9146
imp 9145 9147
= 9101 8
+ 9101 1
= 9150 11
imp 2118 9151
imp 9149 9152
all 9153
= 9118 8
+ 9118 20
= 9156 11
imp 187 9157
imp 9155 9158
all 9159
all 9160
spec 194 9131 259
spec 9161 1 9162
spec 9154 6781 9163
spec 9148 1896 9164
= 9086 0
+ 54 210
+ 54 9085
= 9168 0
= 210 5790
= 9085 0
= 9168 1497
imp 9171 9172
imp 1496 9173
= 208 0
+ 54 208
= 9176 11
imp 9175 9177
imp 1501 9178
all 9179
spec 1512 210 1513
spec 9180 1298 9181
spec 9174 5790 9182
mp 1494 9183 1571
+ 3544 1302
+ 3543 1301
= 9186 5789
+ 3551 1310
= 9188 5795
+ 3558 1314
= 9190 5798
imp 9189 9191
imp 676 9192
+ 3567 1323
= 9194 8
+ 3570 1327
= 9196 684
imp 9195 9197
imp 676 9198
all 9199
+ 3579 1337
= 9201 8
+ 3582 1341
= 9203 217
imp 9202 9204
imp 689 9205
all 9206
all 9207
spec 3603 1301 3604
spec 9208 1 9209
spec 9200 5789 9210
spec 9193 0 9211
mp 676 9212 718
+ 3542 1300
= 9214 5788
+ 3550 1309
= 9216 5794
+ 3614 1372
= 9218 5847
imp 9217 9219
imp 676 9220
+ 3566 1322
= 9222 8
+ 3622 1380
= 9224 684
imp 9223 9225
imp 676 9226
all 9227
+ 3578 1336
= 9229 8
+ 3630 1389
= 9231 217
imp 9230 9232
imp 689 9233
all 9234
all 9235
spec 3646 1300 3647
spec 9236 1 9237
spec 9228 5788 9238
spec 9221 8 9239
mp 676 9240 718
+ 3657 1417
= 9242 5889
imp 7697 9243
imp 676 9244
+ 3665 1425
= 9246 684
imp 7703 9247
imp 676 9248
all 9249
+ 3673 1434
= 9251 217
imp 7710 9252
imp 689 9253
all 9254
all 9255
spec 6875 1299 6876
spec 9256 1 9257
spec 9250 5639 9258
spec 9245 20 9259
mp 676 9260 718
mp 7695 9261 7751
mp 9215 9241 9262
mp 9187 9213 9263
= 9085 3775
imp 273 9265
imp 3774 9266
= 208 11
imp 1502 9268
imp 3779 9269
all 9270
spec 3790 96 3791
spec 9271 3544 9272
spec 9267 1302 9273
mp 3772 9274 3864
mp 1493 9275 1636
subst 9171 9185 5790 9264 9276
mp 9170 9184 9277
subst 9169 7110 6781 7189 9278
spec 197 210 259
subst 9166 9167 6781 9279 9280
mp 9144 9165 9281
mp 2114 9282 2828
subst 9139 6930 6781 7081 9283
subst 9139 6781 7289 9143 9284
mp 9136 9137 9285
intro 9286
mp 9100 9134 9287
spec 7851 96 7880
mp 233 9289 259
mp 240 9290 259
mp 9096 9288 9291
mp 9091 9092 9292
intro 9293
mp 9083 9084 9294
mp 233 259 9295
mp 234 9082 9296
mp 258 259 9297
intro 9298
mp 257 7234 9299
intro 9300
dne 9301
intro 9302
imp 256 83
imp 250 9304
mp 256 259 259
intro 9306
intro 9307
mp 9305 259 9308
intro 9309
dne 9310
mp 256 9303 9311
intro 9312
mp 250 259 259
intro 9314
intro 9315
mp 9305 259 9316
intro 9317
dne 9318
mp 250 9313 9319
intro 9320
imp 243 83
imp 235 9322
mp 243 259 259
intro 9324
intro 9325
mp 9323 259 9326
intro 9327
dne 9328
mp 243 9321 9329
intro 9330
mp 235 259 259
intro 9332
intro 9333
mp 9323 259 9334
intro 9335
dne 9336
mp 235 9331 9337
intro 9338
intro 9339
intro 9340
gen 9341
gen 9342
gen 9343
gen 9344
gen 9345
intro 9346
* 442 8
+ 9348 207
* 206 8
+ 9350 111
+ 9349 9351
= 9352 0
* 208 0
+ 9354 210
* 9117 8
+ 9356 9085
= 9357 0
+ 70 210
* 96 8
+ 9360 9085
+ 9360 0
= 9361 9362
refl 9359
law 9364
subst 9363 210 8 259 9365
+ 64 9085
= 9357 9367
refl 9355
law 9369
subst 9368 208 20 259 9370
subst 9358 9359 217 9366 9371
* 0 207
* 0 206
+ 9374 343
+ 9373 9375
= 0 9357
+ 9373 9374
+ 9378 343
* 8 206
* 8 442
+ 9380 9381
+ 9382 0
+ 9381 0
+ 9380 9384
= 9383 9385
* 20 442
+ 9387 8
+ 9388 0
+ 9387 11
= 9389 9390
all 9391
spec 26 9373 259
spec 9392 9374 9393
spec 9386 343 9394
+ 9378 210
+ 9382 9085
= 9397 9383
+ 0 207
= 236 9399
spec 18 111 259
spec 9400 96 9401
refl 9396
law 9403
subst 9398 210 343 9402 9404
+ 0 9085
= 9357 9406
= 9356 0
* 5199 0
* 5219 8
= 9410 0
+ 214 212
+ 9350 9348
= 9413 0
+ 9373 212
+ 9380 9348
+ 9380 0
= 9416 9417
* 442 0
* 0 442
= 9419 9420
spec 66 206 259
spec 9421 0 9422
refl 9415
law 9424
subst 9418 212 9374 9423 9425
+ 0 9348
= 9413 9427
= 212 9374
spec 66 207 259
spec 9429 0 9430
refl 9412
law 9432
subst 9428 214 9373 9431 9433
subst 9414 9415 9378 9426 9434
* 5219 0
+ 212 9419
= 9436 9437
* 6679 0
+ 9419 59
= 9439 9440
all 9441
spec 80 207 259
spec 9442 206 9443
spec 9438 0 9444
subst 9411 9412 9378 9435 9445
= 9356 64
+ 0 442
= 4506 9448
spec 18 206 259
spec 9449 207 9450
refl 9354
law 9452
subst 9447 208 5199 9451 9453
subst 9408 9409 9378 9446 9454
subst 9407 9354 9378 9455 9370
subst 9358 9396 9379 9405 9456
subst 9358 9379 9376 9395 9457
subst 9377 9355 9376 9458 9370
+ 9374 111
+ 9373 96
+ 9460 9461
+ 9381 207
+ 9380 111
+ 9463 9464
= 9465 0
+ 9373 343
+ 9374 9467
+ 9381 9417
= 9469 9385
* 20 462
+ 9471 11
+ 9471 0
+ 8 9473
= 9472 9474
all 9475
spec 37 9374 259
spec 9476 9373 9477
spec 9470 343 9478
+ 111 9461
+ 9374 9480
+ 207 9464
+ 9381 9482
= 9483 9384
= 9482 0
+ 9373 210
+ 9380 9085
= 9487 9417
refl 9486
law 9489
subst 9488 210 343 9402 9490
+ 207 9417
+ 9380 236
= 9492 9493
+ 206 11
+ 8 4495
= 9495 9496
all 9497
spec 37 111 259
spec 9498 9373 9499
spec 9494 96 9500
subst 9485 9486 9467 9491 9501
refl 9481
law 9503
subst 9484 9480 9467 9502 9504
+ 9463 0
+ 9381 236
= 9506 9507
+ 9471 8
+ 9509 0
= 9510 9472
all 9511
spec 26 9374 259
spec 9512 111 9513
spec 9508 9461 9514
subst 9466 9481 9468 9505 9515
subst 9466 9468 9376 9479 9516
+ 9460 215
+ 9463 9351
= 9519 9506
+ 0 111
= 9351 9521
refl 215
law 9523
subst 9522 214 9373 9431 9524
refl 9518
law 9526
subst 9520 215 9461 9525 9527
+ 0 9351
= 9352 9529
= 9349 9399
refl 213
law 9532
subst 9531 212 9374 9423 9533
refl 216
law 9535
subst 9530 213 9460 9534 9536
subst 9353 9518 9462 9528 9537
subst 9353 9462 9376 9517 9538
subst 9353 9376 9355 9459 9539
subst 9353 9355 217 9372 9540
intro 9541
intro 9542
gen 9543
gen 9544
gen 9545
gen 9546
gen 9547
gen 9548
gen 9549
mp 227 9347 9550
intro 9551
+ 389 8
= 0 9553
= 9553 0
spec 6 0 259
= 9553 16
refl 200
law 9558
subst 9557 199 1 1264 9559
subst 9555 5 0 9556 9560
subst 9554 200 0 9561 9559
subst 187 0 200 9562 259
intro 9563
gen 9564
gen 9565
gen 9566
mp 205 9552 9567
intro 9568
= 9 0
+ 0 54
spec 18 0 259
spec 17 54 9572
+ 8 54
= 0 9574
= 9574 0
s 2
s 1225
= 9578 147
refl 9577
law 9580
subst 9579 2 0 1648 9581
addS 0 1
law 9583
subst 9576 9577 147 9582 9584
refl 9571
law 9586
subst 9575 9571 147 9585 9587
subst 9570 9571 196 9573 9588
gen 9589
mp 198 9569 9590
intro 9591
= 210 0
= 319 28
refl 295
law 9595
subst 9594 20 0 259 9596
+ 0 96
= 210 9598
refl 188
law 9600
subst 9599 96 8 259 9601
subst 9593 295 11 9597 9602
intro 9603
intro 9604
gen 9605
gen 9606
gen 9607
gen 9608
mp 195 9592 9609
intro 9610
imp 158 83
spec 180 0 259
spec 179 8 9613
mp 9612 9614 259
mp 166 259 9615
intro 9616
dne 9617
intro 9618
gen 9619
gen 9620
mp 185 9611 9621
intro 9622
imp 3444 83
spec 169 0 259
spec 168 8 9625
imp 105 83
imp 9627 5168
spec 160 8 259
spec 9628 0 9629
mp 154 9630 259
mp 158 9626 9631
subst 3444 0 8 259 3458
mp 88 2973 9633
mp 92 259 9634
intro 9635
mp 9624 9632 9636
intro 9637
gen 9638
gen 9639
mp 181 9623 9640
intro 9641
= 131 20
imp 9643 83
all 9644
imp 9645 83
spec 143 8 259
= 244 20
imp 9648 83
all 9649
imp 9650 83
imp 92 3366
imp 9651 9652
imp 92 286
imp 2945 9654
all 9655
spec 109 9 259
spec 9656 0 9657
spec 9653 8 9658
imp 187 83
imp 9660 3366
imp 105 9661
spec 169 8 259
spec 9662 0 9663
mp 92 9664 259
mp 162 9665 259
mp 166 9659 9666
mp 158 9667 259
mp 9646 9647 9668
intro 9669
dne 9670
intro 9671
intro 9672
gen 9673
gen 9674
mp 174 9642 9675
intro 9676
spec 152 0 259
mp 146 9678 259
spec 2998 0 259
+ 228 8
= 9681 0
= 0 96
= 0 117
refl 119
law 9685
subst 9684 119 20 259 9686
refl 20
law 9688
subst 9683 20 119 9687 9689
= 9681 112
subst 249 8 147 259 2981
+ 54 9598
+ 96 147
+ 111 9
= 0 9695
= 9695 0
+ 96 196
+ 54 8
+ 111 9699
= 9700 0
+ 54 97
+ 54 3432
= 9703 196
= 112 9521
spec 18 96 259
spec 9705 0 9706
refl 9702
law 9708
subst 9704 97 9598 9707 9709
+ 111 196
+ 54 112
= 9711 9712
+ 207 11
+ 8 236
= 9714 9715
all 9716
spec 37 96 259
spec 9717 54 9718
spec 9713 0 9719
subst 9701 9702 9693 9710 9720
= 9695 112
refl 9694
law 9723
subst 9722 147 196 9589 9724
subst 9697 9698 9693 9721 9725
subst 9696 9694 9693 9726 9724
+ 695 0
+ 1294 8
= 9729 0
+ 1294 0
= 9731 9712
+ 9699 0
+ 54 11
= 9733 9734
all 9735
spec 26 54 259
spec 9736 96 9737
spec 9732 0 9738
subst 9730 9702 9693 9710 9739
= 9681 16
+ 96 54
spec 9705 54 9706
+ 111 54
= 0 9744
= 9744 0
s 1589
s 3815
= 9748 147
refl 9747
law 9750
subst 9749 1589 96 1591 9751
addS 96 1
law 9753
subst 9746 9747 241 9752 9754
refl 9742
law 9756
subst 9745 9742 241 9755 9757
subst 744 9742 695 9743 9758
refl 244
law 9760
subst 9741 241 695 9759 9761
subst 9682 9728 9693 9740 9762
subst 9682 9693 9694 9727 9763
subst 9691 147 8 9692 9764
subst 9682 119 20 9690 9765
mp 9648 9680 9766
intro 9767
mp 3000 259 9768
intro 9769
gen 9770
mp 150 9679 9771
intro 9772
dne 9773
mp 9651 259 9774
intro 9775
= 96 97
subst 3444 0 1 259 3458
= 0 1589
refl 1850
law 9780
subst 9779 1850 20 1852 9781
subst 9777 1 0 9778 9782
subst 1825 28 8 259 9783
mp 40 259 9784
intro 9785
dne 9786
mp 9651 259 9787
intro 9788
mp 146 9776 9789
intro 9790
dne 9791
mp 9651 259 9792
intro 9793
gen 9794
mp 91 259 9795
intro 9796
dne 9797
intro 9798
intro 9799
gen 9800
gen 9801
mp 170 9677 9802
intro 9803
= 11 130
imp 9805 83
all 9806
imp 9807 83
imp 182 9808
all 9809
imp 160 9810
all 9811
imp 86 83
= 11 1
imp 9814 83
all 9815
imp 9816 83
imp 9813 9817
all 9818
ind 160
spec 86 0 259
mp 86 259 9821
intro 9822
dne 9823
intro 9824
gen 9825
mp 9819 9820 9826
= 28 241
imp 9828 83
all 9829
imp 9830 83
= 11 228
imp 9832 83
all 9833
imp 9834 83
spec 137 0 259
spec 136 20 9836
imp 9052 83
imp 9838 291
spec 9839 0 259
= 229 9
imp 9841 83
all 9842
imp 9843 83
imp 9052 9844
spec 137 20 259
spec 9845 0 9846
mp 105 9847 259
subst 286 147 8 9692 9848
mp 9651 259 9849
intro 9850
mp 9627 9840 9851
mp 5168 9837 9852
subst 9835 147 8 9692 9853
mp 9831 259 9854
intro 9855
gen 9856
mp 150 9679 9857
intro 9858
dne 9859
mp 9808 259 9860
intro 9861
spec 86 9 259
subst 2891 1 0 9778 9863
mp 9808 259 9864
intro 9865
mp 146 9862 9866
intro 9867
dne 9868
intro 9869
gen 9870
intro 9871
gen 9872
mp 9812 9827 9873
mp 161 9804 9874
intro 9875
= 147 1
imp 9877 83
= 9 147
imp 9879 83
all 9880
imp 9881 83
imp 9878 9882
imp 152 9883
all 9884
imp 2817 83
= 1 147
imp 9887 83
all 9888
imp 9889 83
imp 9886 9890
ind 152
mp 2817 259 2823
intro 9893
dne 9894
intro 9895
mp 9891 9892 9896
= 147 147
spec 9880 0 259
refl 147
law 9900
mp 9898 9899 9901
intro 9902
intro 9903
intro 9904
gen 9905
mp 9885 9897 9906
mp 153 9876 9907
intro 9908
nz 0
law 9910
+ 8 147
= 9912 1225
+ 0 9
= 9914 2
= 9 1
imp 9915 9916
+ 0 130
= 9918 16
= 130 8
imp 9919 9920
all 9921
spec 49 147 259
spec 9922 1 9923
spec 9917 8 9924
+ 20 9
= 9926 0
+ 130 8
= 9928 0
= 0 1850
refl 1225
law 9931
subst 9930 1225 8 1227 9932
subst 9929 8 1225 9933 259
+ 54 16
= 0 9928
+ 1507 8
= 9937 0
+ 54 21
= 9939 196
= 28 45
spec 18 8 259
spec 9941 0 9942
refl 9734
law 9944
subst 9940 11 16 9943 9945
+ 1507 0
+ 54 28
= 9947 9948
spec 9736 8 9737
spec 9949 0 9950
subst 9938 9734 9935 9946 9951
= 9928 16
spec 9941 54 9942
+ 20 54
= 0 9955
= 9955 0
s 1850
= 9958 147
refl 9578
law 9960
subst 9959 1225 8 1227 9961
addS 8 1
law 9963
subst 9957 9578 9 9962 9964
refl 9574
law 9966
subst 9956 9574 9 9965 9967
subst 3453 9574 9699 9954 9968
refl 10
law 9970
subst 9953 9 9699 9969 9971
subst 9929 9733 9935 9952 9972
subst 9936 10 9935 9973 9971
+ 8 196
+ 20 9699
= 9976 0
+ 20 196
= 9978 9948
+ 96 11
+ 8 97
= 9980 9981
all 9982
spec 37 8 259
spec 9983 54 9984
spec 9979 0 9985
subst 9977 9734 9935 9946 9986
= 9926 28
refl 9912
law 9989
subst 9988 147 196 9589 9990
subst 9927 9975 9935 9987 9991
subst 9927 9935 10 9974 9992
subst 9927 10 1225 9934 9993
mp 9913 9925 9994
mp 9877 9911 9995
mp 83 259 9996
intro 9997
gen 9998
mp 141 259 9999
intro 10000
dne 10001
intro 10002
gen 10003
mp 144 9909 10004
intro 10005
= 244 130
imp 10007 83
all 10008
imp 10009 83
spec 10008 0 259
+ 241 8
= 10012 147
= 0 119
refl 28
law 10015
subst 10014 28 8 259 10016
subst 249 8 28 10017 2981
= 10012 0
+ 54 45
s 28
s 119
= 0 10022
= 10022 0
+ 45 54
+ 7899 54
= 10026 0
+ 0 1507
= 9975 9734
spec 37 0 259
spec 36 54 10030
spec 10029 20 10031
+ 0 9955
+ 8 9742
= 10034 11
= 97 9598
spec 18 20 259
spec 10036 54 10037
refl 10033
law 10039
subst 10035 9955 1507 10038 10040
= 7900 9981
spec 26 0 259
spec 25 20 10043
spec 10042 54 10044
subst 10027 10033 10028 10041 10045
subst 10027 10028 10020 10032 10046
s 45
= 0 10026
+ 45 1
s 10050
+ 7899 1
s 10052
= 10053 147
add0 45
law 10055
refl 10051
law 10057
subst 10054 10050 45 10056 10058
addS 45 1
law 10060
subst 10027 10051 10048 10059 10061
refl 10025
law 10063
subst 10049 10025 10048 10062 10064
= 10022 147
spec 10036 0 10037
refl 10021
law 10068
subst 10066 28 45 10067 10069
subst 10024 10048 10025 10065 10070
subst 10024 10025 10020 10047 10071
subst 10023 10021 10020 10072 10069
+ 695 8
= 10074 0
+ 54 119
= 10076 196
refl 9948
law 10078
subst 10077 28 45 10067 10079
= 9728 9702
spec 9736 20 9737
spec 10081 0 10082
subst 10075 9948 10020 10080 10083
= 10012 16
= 0 9742
= 9742 0
= 9747 147
refl 9958
law 10089
subst 10088 1850 20 1852 10090
addS 20 1
law 10092
subst 10087 9958 130 10091 10093
refl 9955
law 10095
subst 10086 9955 130 10094 10096
subst 738 9955 1507 10038 10097
refl 131
law 10099
subst 10085 130 1507 10098 10100
subst 10019 9947 10020 10084 10101
subst 10019 10020 10021 10073 10102
subst 10013 28 8 10018 10103
mp 132 10011 10104
intro 10105
mp 10010 259 10106
intro 10107
gen 10108
mp 91 259 10109
intro 10110
dne 10111
intro 10112
gen 10113
gen 10114
mp 138 10006 10115
intro 10116
+ 6298 0
= 10118 117
imp 10119 83
all 10120
imp 10121 83
+ 6316 0
= 10123 6298
imp 10124 83
all 10125
imp 10126 83
+ 6298 11
= 10128 117
spec 10125 11 259
+ 6316 21
= 10131 9598
= 0 207
= 0 6174
refl 4512
law 10135
subst 10134 4512 111 259 10136
refl 111
law 10138
subst 10133 111 4512 10137 10139
+ 6174 0
= 10131 10141
= 0 3432
refl 97
law 10144
subst 10143 97 20 259 10145
subst 9683 20 97 10146 9689
= 10131 0
+ 8 3471
+ 0 10149
+ 4512 97
+ 6174 3432
= 0 10152
= 10152 0
+ 8 207
+ 10155 9598
+ 20 206
+ 8 111
+ 10157 10158
= 10159 0
+ 0 3471
+ 8 10161
spec 9983 0 9984
spec 35 3471 10163
+ 207 9598
+ 8 10165
+ 206 10158
+ 20 10167
= 10168 28
= 10167 0
+ 0 6298
+ 8 6316
= 10172 11
+ 0 206
= 4495 10174
spec 18 207 259
spec 10175 96 10176
refl 10171
law 10178
subst 10173 6298 3471 10177 10179
+ 442 11
+ 8 4506
= 10181 10182
all 10183
spec 37 207 259
spec 10184 0 10185
spec 9497 96 10186
subst 10170 10171 10161 10180 10187
refl 10166
law 10189
subst 10169 10165 10161 10188 10190
+ 10157 0
+ 20 4495
= 10192 10193
+ 119 0
= 10195 9980
all 10196
spec 26 8 259
spec 10197 207 10198
spec 10194 9598 10199
subst 10160 10166 10162 10191 10200
subst 10160 10162 10150 10164 10201
+ 10155 97
+ 10157 3432
= 10204 10192
refl 10203
law 10206
subst 10205 97 9598 9707 10207
+ 0 3432
= 10152 10209
spec 10175 8 10176
refl 10151
law 10212
subst 10210 4512 10155 10211 10213
subst 10154 10203 10156 10208 10214
subst 10154 10156 10150 10202 10215
subst 10153 10151 10150 10216 10213
+ 3471 16
+ 3490 295
= 10219 0
+ 0 10155
+ 96 10221
+ 8 10157
+ 111 10223
= 10224 0
+ 96 10155
+ 0 10226
+ 111 10157
+ 8 10228
= 10229 11
+ 111 28
+ 20 112
= 10231 10232
spec 9717 8 9718
spec 10233 207 10234
refl 10227
law 10236
subst 10230 10226 10149 10235 10237
+ 111 11
+ 8 112
= 10239 10240
spec 9717 0 9718
spec 10241 10155 10242
subst 10225 10227 10150 10238 10243
+ 207 16
+ 96 10245
+ 206 295
+ 111 10247
= 10248 112
= 10247 0
+ 0 4512
+ 8 6174
= 10252 11
refl 10251
law 10254
subst 10253 4512 10155 10211 10255
spec 9497 8 10186
subst 10250 10251 10221 10256 10257
refl 10246
law 10259
subst 10249 10245 10221 10258 10260
+ 111 4495
= 8794 10262
+ 4512 0
= 10264 9714
all 10265
spec 26 96 259
spec 10266 207 10267
spec 10263 16 10268
subst 10220 10246 10222 10261 10269
subst 10220 10222 10150 10244 10270
+ 3471 11
+ 3490 21
= 10273 8794
refl 10272
law 10275
subst 10274 11 16 9943 10276
+ 0 21
= 10131 10278
refl 10128
law 10280
subst 10279 6298 3471 10177 10281
subst 10148 10272 10218 10277 10282
subst 10148 10218 10150 10271 10283
subst 10148 10150 10151 10217 10284
subst 10142 97 20 10147 10285
subst 10132 4512 111 10140 10286
mp 10129 10130 10287
intro 10288
mp 10127 259 10289
intro 10290
gen 10291
mp 100 259 10292
intro 10293
dne 10294
mp 10122 259 10295
intro 10296
gen 10297
mp 115 259 10298
intro 10299
dne 10300
intro 10301
intro 10302
gen 10303
gen 10304
gen 10305
gen 10306
mp 129 10117 10307
intro 10308
= 10239 20
spec 252 11 259
+ 207 21
= 10312 0
= 10312 16
= 0 111
= 0 2957
refl 3432
law 10317
subst 10316 3432 96 259 10318
refl 96
law 10320
subst 10315 96 3432 10319 10321
+ 0 10158
+ 3432 0
+ 2957 8
= 0 10325
= 10325 0
+ 10158 0
+ 20 207
+ 10329 8
= 10330 0
+ 8 9521
spec 35 111 10163
+ 20 4512
= 10334 28
spec 9400 0 9401
refl 10240
law 10337
subst 10335 112 9521 10336 10338
+ 10329 0
+ 20 236
= 10340 10341
spec 10197 111 10198
spec 10342 0 10343
subst 10331 10240 10332 10339 10344
subst 10331 10332 10323 10333 10345
= 10325 16
spec 9400 8 9401
refl 10324
law 10349
subst 10347 3432 10158 10348 10350
subst 10327 10328 10323 10346 10351
subst 10326 10324 10323 10352 10350
+ 111 16
+ 207 295
= 10355 0
+ 8 2957
= 10357 11
refl 10209
law 10359
subst 10358 3432 10158 10348 10360
spec 9498 0 9499
spec 9716 8 10362
subst 10356 10209 10323 10361 10363
= 10312 236
refl 10239
law 10366
subst 10365 11 16 9943 10367
subst 10313 10354 10323 10364 10368
subst 10313 10323 10324 10353 10369
subst 10314 3432 96 10322 10370
subst 10313 97 20 10147 10371
mp 10310 10311 10372
intro 10373
mp 254 259 10374
intro 10375
gen 10376
mp 100 259 10377
intro 10378
dne 10379
mp 8829 259 10380
intro 10381
gen 10382
mp 100 259 10383
intro 10384
dne 10385
intro 10386
intro 10387
gen 10388
gen 10389
gen 10390
mp 110 10309 10391
intro 10392
= 1225 0
spec 90 1 259
= 1850 0
subst 10396 8 0 259 1227
mp 10394 10395 10397
intro 10398
intro 10399
gen 10400
gen 10401
mp 95 10393 10402
intro 10403
spec 84 0 259
mp 6 10405 9556
intro 10406
gen 10407
mp 87 10404 10408
intro 10409
* 188 8
= 10411 0
* 0 21
* 8 188
= 10414 0
* 0 20
+ 10416 64
* 8 96
* 8 20
+ 10418 10419
= 10420 0
+ 70 64
+ 9360 10419
= 10423 9362
spec 66 0 259
spec 65 8 10425
refl 10422
law 10427
subst 10424 64 59 10426 10428
+ 0 10419
= 10420 10430
spec 65 20 10425
refl 10417
law 10433
subst 10431 10416 70 10432 10434
subst 10421 10422 77 10429 10435
* 8 97
+ 10418 59
= 10437 10438
spec 74 0 259
spec 73 20 10440
spec 10439 8 10441
subst 10415 10417 77 10436 10442
* 188 0
* 0 188
= 10444 10445
spec 66 21 259
spec 10446 0 10447
subst 10412 10413 77 10443 10448
gen 10449
gen 10450
gen 10451
mp 81 10410 10452
intro 10453
* 20 9912
* 20 147
+ 69 10456
= 10455 10457
imp 72 10458
all 10459
* 8 2
* 8 1
+ 59 10462
= 10461 10463
ind 72
* 20 1225
= 10466 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 10470 10471
* 20 1
= 0 10473
mul0 8
law 10475
refl 10462
law 10477
subst 10474 10462 1 10476 10478
refl 10469
law 10480
subst 10472 1 10462 10479 10481
= 0 10470
add0 59
law 10484
subst 10483 10469 59 10485 10481
subst 10468 10469 10463 10482 10486
= 10466 70
refl 10461
law 10489
subst 10488 2 0 1648 10490
subst 10467 59 10463 10487 10491
mp 10464 10465 10492
* 96 9926
= 10494 0
* 20 12
s 21
* 96 10497
= 10498 0
+ 68 20
* 96 21
+ 10501 96
= 10502 0
+ 71 20
* 96 20
+ 10505 9360
+ 10506 96
= 10507 0
+ 70 20
+ 69 10509
+ 9360 96
+ 10505 10511
+ 10505 0
= 10512 10513
* 96 9
= 0 10515
mulS 20 0
law 10517
refl 10456
law 10519
subst 10516 10456 10509 10518 10520
refl 10510
law 10522
subst 10514 10509 10456 10521 10523
+ 10506 0
+ 10505 9362
= 10525 10526
* 111 96
+ 10528 8
+ 10529 0
+ 10528 11
= 10530 10531
all 10532
spec 26 69 259
spec 10533 70 10534
spec 10527 20 10535
subst 10508 10510 10457 10524 10536
= 10502 9598
refl 10500
law 10539
subst 10538 68 71 259 10540
subst 10503 10504 10457 10537 10541
mulS 20 11
law 10543
subst 10499 10500 10457 10542 10544
* 96 0
= 10494 10546
addS 8 0
law 10548
refl 10455
law 10550
subst 10547 9912 12 10549 10551
subst 10495 10496 10457 10545 10552
intro 10553
gen 10554
mp 10460 10493 10555
gen 10556
gen 10557
mp 75 10454 10558
intro 10559
* 8 147
* 147 8
= 10561 10562
imp 65 10563
all 10564
* 0 1
= 10566 51
ind 65
= 10462 0
= 0 388
refl 51
law 10571
subst 10570 51 1 1286 10572
mul0 0
law 10574
subst 10569 1 51 10573 10575
mp 10567 10568 10576
* 20 9
= 10578 0
+ 59 8
+ 69 20
= 10581 0
+ 64 8
* 9 20
= 0 10584
spec 62 0 259
spec 61 8 10586
refl 10562
law 10588
subst 10585 10562 10583 10587 10589
= 10581 45
refl 10580
law 10592
subst 10591 59 64 259 10593
subst 10582 10583 10562 10590 10594
mulS 8 0
law 10596
subst 10579 10580 10562 10595 10597
intro 10598
gen 10599
mp 10565 10577 10600
gen 10601
mp 67 10560 10602
intro 10603
* 9 147
+ 10561 147
= 10605 10606
imp 61 10607
all 10608
* 147 1
+ 10566 1
= 10610 10611
ind 61
* 9 1
= 10614 0
+ 10462 1
= 0 10616
add0 10566
law 10618
refl 10611
law 10620
subst 10617 10611 10566 10619 10621
= 0 10462
refl 10566
law 10624
subst 10623 10566 1 10575 10625
subst 2118 10566 10611 10622 10626
mul0 147
law 10628
subst 10615 1 10611 10627 10629
mp 10612 10613 10630
* 130 9
= 10632 0
+ 58 9
* 130 8
+ 10635 130
= 10636 0
+ 60 9
+ 69 8
+ 10639 130
= 10640 0
+ 60 8
s 10642
+ 10639 20
s 10644
= 10645 0
+ 10580 0
s 10647
+ 10581 8
s 10649
= 10650 0
+ 10580 147
+ 10581 9
= 10653 9914
= 0 10578
refl 10561
law 10656
subst 10655 10561 10580 10597 10657
refl 10652
law 10659
subst 10654 10580 10561 10658 10660
= 0 10653
addS 10580 0
law 10663
subst 10662 10652 10648 10664 10660
subst 10651 10652 10606 10661 10665
= 10645 147
+ 10639 0
+ 10471 8
= 10668 10669
+ 10505 8
+ 10671 0
+ 10513 8
= 10672 10673
all 10674
spec 32 59 259
spec 10675 0 10676
spec 10670 8 10677
refl 10643
law 10679
subst 10667 10642 10647 10678 10680
subst 10646 10648 10606 10666 10681
addS 60 8
law 10683
subst 10641 10643 10606 10682 10684
= 10636 9918
refl 10634
law 10687
subst 10686 58 60 259 10688
subst 10637 10638 10606 10685 10689
mulS 9 0
law 10691
subst 10633 10634 10606 10690 10692
intro 10693
gen 10694
mp 10609 10631 10695
gen 10696
mp 63 10604 10697
intro 10698
* 54 147
= 10700 147
imp 56 10701
all 10702
* 54 1
= 10704 1
ind 56
mul0 54
law 10707
mp 10705 10706 10708
* 54 9
= 10710 0
+ 371 54
= 10712 0
s 3739
+ 371 1
s 10715
= 10716 0
s 55
s 371
= 10719 147
refl 10718
law 10721
subst 10720 55 0 259 10722
= 10716 147
add0 55
law 10725
refl 10714
law 10727
subst 10724 3739 55 10726 10728
subst 10717 10718 147 10723 10729
addS 55 1
law 10731
subst 10713 10714 147 10730 10732
mulS 54 0
law 10734
subst 10711 3741 147 10733 10735
intro 10736
gen 10737
mp 10703 10709 10738
mp 57 10699 10739
intro 10740
* 1 147
= 10742 1
imp 52 10743
all 10744
* 1 1
= 10746 1
ind 52
mul0 1
law 10749
mp 10747 10748 10750
* 1 9
= 10752 0
+ 388 1
= 10754 0
add0 51
law 10756
subst 10755 51 1 259 10757
mulS 1 0
law 10759
subst 10753 927 1 10758 10760
intro 10761
gen 10762
mp 10745 10751 10763
mp 53 10741 10764
intro 10765
= 97 28
imp 10767 258
= 112 11
imp 10769 1207
all 10770
spec 43 20 259
spec 10771 8 10772
spec 10768 0 10773
= 119 0
= 7899 0
spec 17 8 9572
subst 10776 16 11 10777 259
subst 10775 45 11 10778 10067
mp 39 10774 10779
intro 10780
gen 10781
gen 10782
gen 10783
mp 50 10766 10784
intro 10785
+ 20 147
= 10787 9912
imp 10788 40
imp 41 10789
all 10790
= 1225 2
imp 10792 88
ind 41
subst 10396 2 0 1648 259
subst 187 1225 0 10795 9933
intro 10796
mp 10793 10794 10797
= 10021 12
inj 28 11
law 10800
+ 96 9
= 10802 0
subst 10803 9912 12 10549 259
= 0 10802
addS 20 0
law 10806
refl 10787
law 10808
subst 10805 10787 10021 10807 10809
subst 10024 10787 12 10804 10810
mp 10799 10801 10811
mp 39 259 10812
intro 10813
intro 10814
gen 10815
mp 10791 10798 10816
gen 10817
gen 10818
mp 44 10786 10819
intro 10820
+ 96 21
= 10822 0
+ 188 8
= 10824 0
+ 20 97
= 3372 10826
spec 10197 20 10198
spec 10827 0 10828
= 10824 16
spec 10036 8 10037
refl 22
law 10832
subst 10830 21 295 10831 10833
subst 10825 3367 34 10829 10834
= 0 10824
+ 96 28
= 3431 10837
= 10324 10239
all 10839
spec 26 20 259
spec 10840 8 10841
spec 10838 0 10842
subst 10836 22 23 10843 10833
subst 10823 22 34 10835 10844
gen 10845
gen 10846
gen 10847
mp 38 10821 10848
intro 10849
+ 20 16
+ 119 20
= 0 10852
spec 10840 0 10841
spec 10196 8 10854
refl 29
law 10856
subst 10853 29 10851 10855 10857
= 10822 97
refl 23
law 10860
subst 10859 11 16 9943 10861
subst 10823 10851 29 10858 10862
subst 10825 23 29 10863 10843
gen 10864
gen 10865
gen 10866
mp 33 10850 10867
intro 10868
+ 21 147
+ 20 9912
= 10870 10871
imp 24 10872
all 10873
+ 11 1
+ 8 2
= 10875 10876
ind 24
+ 21 1
= 10879 0
= 21 28
= 0 1225
refl 2
law 10883
subst 10882 2 0 1648 10884
refl 11
law 10886
subst 10881 0 2 10885 10887
add0 11
law 10889
subst 10880 11 10876 10888 10890
mp 10877 10878 10891
+ 188 9
= 10893 0
s 22
s 10824
= 10896 0
s 23
s 10822
= 10899 0
+ 20 12
+ 96 10497
= 10902 97
= 0 9926
subst 10904 9912 12 10549 9990
refl 10901
law 10906
subst 10903 12 9912 10905 10907
= 0 10902
addS 20 11
law 10910
subst 10909 10901 10898 10911 10907
subst 10900 10901 10871 10908 10912
= 10896 147
refl 10895
law 10915
subst 10914 22 23 259 10916
subst 10897 10898 10871 10913 10917
addS 21 0
law 10919
subst 10894 10895 10871 10918 10920
intro 10921
gen 10922
mp 10874 10892 10923
gen 10924
gen 10925
mp 27 10869 10926
intro 10927
+ 147 8
= 9912 10929
imp 17 10930
all 10931
= 2 5
ind 17
= 0 1219
refl 5
law 10936
subst 10935 5 0 9556 10937
subst 10394 0 5 10938 1648
mp 10933 10934 10939
= 10497 0
s 16
+ 9 20
= 0 10943
spec 14 0 259
spec 13 8 10945
refl 10929
law 10947
subst 10944 10929 10942 10946 10948
= 10497 147
refl 12
law 10951
subst 10950 11 16 259 10952
subst 10941 10942 10929 10949 10953
subst 9927 12 10929 10954 10549
intro 10955
gen 10956
mp 10932 10940 10957
gen 10958
mp 19 10928 10959
intro 10960
+ 9 147
s 9912
= 10962 10963
imp 13 10964
all 10965
+ 147 1
= 10967 9577
ind 13
+ 9 1
= 10970 0
subst 9879 0 2 10885 9901
add0 147
law 10973
subst 10971 147 9577 10972 10974
mp 10968 10969 10975
+ 130 9
= 10977 0
s 10
s 9928
= 10980 0
s 12
s 10497
= 10983 147
refl 10982
law 10985
subst 10984 12 9912 10905 10986
= 10980 147
refl 10979
law 10989
subst 10988 10 12 259 10990
subst 10981 10982 10963 10987 10991
addS 9 0
law 10993
subst 10978 10979 10963 10992 10994
intro 10995
gen 10996
mp 10966 10976 10997
gen 10998
mp 15 10961 10999
intro 11000
+ 1 147
= 11002 147
imp 6 11003
all 11004
ind 6
mp 676 11006 1233
+ 1 9
= 11008 0
s 5
s 1219
= 11011 147
refl 11010
law 11013
subst 11012 5 0 259 11014
addS 1 0
law 11016
subst 11009 11010 147 11015 11017
intro 11018
gen 11019
mp 11005 11007 11020
mp 7 11001 11021
intro 11022
gen 1648
mp 4 11023 11024"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (n4 = n2)) → ((((∀ n5 : Nat, (((n0 + n5) = n2) → False)) → False) → (n4 = (Nat.succ n2))) → False)) → False) → ((n3 = n4) → (n1 = n2))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n3 = n1)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = (Nat.succ n1)))) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (n4 = n2)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n2)) → (n4 = (Nat.succ n2)))) → ((n3 = n4) → (n1 = n2))))))))) :=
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
