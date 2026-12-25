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
= 25 10
imp 26 6
all 27
imp 28 6
imp 29 17
imp 17 29
imp 31 6
imp 30 32
imp 33 6
imp 23 34
all 35
all 36
all 37"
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
s 96
+ 224 0
= 225 8
imp 226 83
all 227
imp 228 83
imp 101 229
imp 229 101
hyp
= 131 96
imp 233 83
all 234
imp 235 83
= 0 8
imp 236 237
= 0 9
imp 101 239
imp 236 83
intro 232
imp 229 83
= 11 96
imp 244 83
all 245
imp 246 83
imp 243 247
spec 180 8 232
spec 248 20 249
mp 241 250 232
mp 101 242 251
mp 101 232 252
intro 253
+ 8 96
+ 255 20
s 256
+ 257 0
= 258 256
imp 259 83
all 260
imp 261 83
+ 45 8
spec 143 263 232
+ 224 130
+ 265 8
+ 266 0
= 267 256
imp 268 83
all 269
imp 270 83
= 258 266
imp 272 83
all 273
imp 274 83
+ 20 111
+ 276 96
s 277
+ 278 0
s 111
+ 280 224
+ 281 20
= 279 282
imp 283 83
all 284
imp 285 83
+ 282 0
= 287 8
imp 288 83
all 289
imp 290 83
= 279 8
imp 292 83
all 293
imp 294 83
imp 291 295
imp 286 296
+ 96 203
+ 298 111
s 299
+ 300 0
= 301 20
imp 302 83
all 303
imp 304 83
= 301 8
imp 306 83
all 307
imp 308 83
imp 92 309
imp 305 310
all 311
+ 130 9
+ 313 0
s 263
spec 109 315 232
spec 312 314 316
spec 297 263 317
+ 315 54
= 319 314
spec 273 54 232
+ 257 54
= 322 0
* 54 8
* 54 20
s 54
+ 325 326
+ 324 327
+ 55 328
= 0 266
= 266 0
+ 51 328
* 1 8
+ 195 1
+ 333 334
+ 55 335
+ 332 336
+ 328 335
= 338 328
+ 1 54
= 340 54
* 54 96
+ 342 326
+ 325 343
* 1 96
+ 345 1
+ 195 346
+ 344 347
= 348 344
+ 51 344
+ 55 347
+ 350 351
+ 55 344
= 352 353
imp 349 354
imp 341 355
* 54 111
+ 357 326
+ 342 358
* 1 111
+ 360 1
+ 345 361
+ 359 362
= 363 8
+ 51 359
+ 55 362
+ 365 366
+ 55 8
= 367 368
imp 364 369
imp 341 370
all 371
= 340 20
* 54 203
+ 374 326
+ 357 375
* 1 203
+ 377 1
+ 360 378
+ 376 379
= 380 8
+ 51 376
+ 55 379
+ 382 383
= 384 213
imp 381 385
imp 373 386
all 387
all 388
* 54 202
+ 390 326
+ 374 391
+ 392 96
= 393 8
+ 51 392
+ 55 96
+ 395 396
= 397 213
imp 394 398
imp 373 399
all 400
all 401
all 402
+ 51 111
+ 404 396
= 405 213
imp 207 406
imp 373 407
all 408
all 409
all 410
all 411
+ 1 203
= 413 20
+ 404 211
= 415 213
imp 207 416
imp 414 417
all 418
all 419
all 420
all 421
all 422
spec 222 1 232
spec 423 54 424
spec 412 328 425
spec 403 335 426
spec 389 54 427
spec 372 328 428
spec 356 0 429
spec 6 54 232
mp 341 430 431
+ 327 334
= 433 327
+ 54 1
= 435 54
+ 343 346
= 437 343
+ 55 343
+ 51 346
+ 439 440
= 441 439
imp 438 442
imp 436 443
+ 358 361
= 445 8
+ 55 358
+ 51 361
+ 447 448
= 449 368
imp 446 450
imp 436 451
all 452
= 435 20
+ 375 378
= 455 8
+ 55 375
+ 51 378
+ 457 458
= 459 213
imp 456 460
imp 454 461
all 462
all 463
+ 391 96
= 465 8
+ 55 391
+ 51 96
+ 467 468
= 469 213
imp 466 470
imp 454 471
all 472
all 473
all 474
+ 55 111
+ 476 468
= 477 213
imp 207 478
imp 454 479
all 480
all 481
all 482
all 483
+ 54 203
= 485 20
+ 476 211
= 487 213
imp 207 488
imp 486 489
all 490
all 491
all 492
all 493
all 494
spec 222 54 232
spec 495 1 496
spec 484 327 497
spec 475 334 498
spec 464 54 499
spec 453 327 500
spec 444 8 501
spec 3 54 232
mp 436 502 503
+ 326 1
= 505 326
+ 55 326
+ 51 1
+ 507 508
= 509 507
imp 506 510
imp 436 511
= 505 8
= 509 368
imp 513 514
imp 436 515
all 516
= 509 213
imp 513 518
imp 454 519
all 520
all 521
+ 326 96
= 523 8
+ 507 468
= 525 213
imp 524 526
imp 454 527
all 528
all 529
all 530
spec 484 326 497
spec 531 1 532
spec 522 54 533
spec 517 326 534
spec 512 20 535
mp 436 536 503
spec 3 326 232
mp 506 537 538
mp 434 504 539
mp 339 432 540
= 0 336
= 313 332
+ 333 344
= 265 544
+ 544 0
= 266 546
imp 88 547
imp 545 548
= 281 8
= 282 11
imp 183 551
imp 550 552
all 553
s 203
+ 555 280
= 556 8
+ 556 20
= 558 11
imp 183 559
imp 557 560
all 561
all 562
spec 190 313 232
spec 563 0 564
spec 554 332 565
spec 549 336 566
= 265 0
+ 325 54
+ 333 569
+ 51 570
+ 195 54
+ 324 572
+ 51 573
+ 571 574
+ 570 573
= 576 328
+ 1 1
= 578 1
+ 342 54
+ 195 580
+ 345 54
+ 325 582
+ 581 583
= 584 344
+ 51 581
+ 51 583
+ 586 587
= 588 350
imp 585 589
imp 579 590
+ 357 54
+ 345 592
+ 360 54
+ 342 594
+ 593 595
= 596 8
+ 51 593
+ 51 595
+ 598 599
+ 51 8
= 600 601
imp 597 602
imp 579 603
all 604
= 578 20
+ 374 54
+ 360 607
+ 377 54
+ 357 609
+ 608 610
= 611 8
+ 51 608
+ 51 610
+ 613 614
= 615 213
imp 612 616
imp 606 617
all 618
all 619
+ 390 54
+ 377 621
+ 622 96
= 623 8
+ 51 622
+ 625 468
= 626 213
imp 624 627
imp 606 628
all 629
all 630
all 631
+ 404 468
= 633 213
imp 207 634
imp 606 635
all 636
all 637
all 638
all 639
spec 423 1 424
spec 640 570 641
spec 632 573 642
spec 620 1 643
spec 605 328 644
spec 591 0 645
spec 3 1 232
mp 579 646 647
+ 569 572
= 649 327
+ 580 582
= 651 343
+ 51 580
+ 55 582
+ 653 654
= 655 439
imp 652 656
imp 341 657
+ 592 594
= 659 8
+ 51 592
+ 55 594
+ 661 662
= 663 368
imp 660 664
imp 341 665
all 666
+ 607 609
= 668 8
+ 51 607
+ 55 609
+ 670 671
= 672 213
imp 669 673
imp 373 674
all 675
all 676
+ 621 96
= 678 8
+ 51 621
+ 680 396
= 681 213
imp 679 682
imp 373 683
all 684
all 685
all 686
spec 412 569 425
spec 687 572 688
spec 677 54 689
spec 667 327 690
spec 658 8 691
mp 341 692 431
+ 54 54
= 694 326
+ 55 54
+ 51 54
+ 696 697
= 698 507
imp 695 699
imp 436 700
= 694 8
= 698 368
imp 702 703
imp 436 704
all 705
= 698 213
imp 702 707
imp 454 708
all 709
all 710
+ 54 96
= 712 8
+ 696 468
= 714 213
imp 713 715
imp 454 716
all 717
all 718
all 719
spec 484 54 497
spec 720 54 721
spec 711 54 722
spec 706 326 723
spec 701 20 724
mp 436 725 503
= 694 0
s 435
= 728 147
refl 728
law 730
subst 729 435 54 503 731
addS 54 1
law 733
subst 727 728 326 732 734
mp 695 726 735
mp 650 693 736
mp 577 648 737
= 9 574
= 130 571
+ 333 581
= 224 741
= 130 0
+ 741 0
= 265 744
imp 743 745
imp 742 746
= 280 8
= 224 0
= 281 11
imp 749 750
imp 748 751
all 752
= 555 8
+ 555 20
= 755 11
imp 183 756
imp 754 757
all 758
all 759
spec 190 130 232
spec 760 9 761
spec 753 571 762
spec 747 574 763
+ 54 20
= 712 0
+ 333 572
+ 51 767
+ 325 1
+ 333 769
+ 51 770
+ 768 771
+ 767 770
= 773 570
+ 195 582
+ 342 1
+ 195 776
+ 775 777
= 778 581
+ 51 775
+ 51 777
+ 780 781
= 782 586
imp 779 783
imp 579 784
+ 345 594
+ 357 1
+ 345 787
+ 786 788
= 789 8
+ 51 786
+ 51 788
+ 791 792
= 793 601
imp 790 794
imp 579 795
all 796
+ 360 609
+ 374 1
+ 360 799
+ 798 800
= 801 8
+ 51 798
+ 51 800
+ 803 804
= 805 213
imp 802 806
imp 606 807
all 808
all 809
* 1 202
+ 811 54
+ 377 812
+ 813 96
= 814 8
+ 51 813
+ 816 468
= 817 213
imp 815 818
imp 606 819
all 820
all 821
all 822
spec 640 767 641
spec 823 770 824
spec 810 1 825
spec 797 570 826
spec 785 0 827
mp 579 828 647
+ 572 769
= 830 569
+ 582 776
= 832 580
+ 51 582
+ 51 776
+ 834 835
= 836 653
imp 833 837
imp 579 838
+ 594 787
= 840 8
+ 51 594
+ 51 787
+ 842 843
= 844 601
imp 841 845
imp 579 846
all 847
+ 609 799
= 849 8
+ 51 609
+ 51 799
+ 851 852
= 853 213
imp 850 854
imp 606 855
all 856
all 857
+ 812 96
= 859 8
+ 51 812
+ 861 468
= 862 213
imp 860 863
imp 606 864
all 865
all 866
all 867
spec 640 572 641
spec 868 769 869
spec 858 1 870
spec 848 569 871
spec 839 8 872
mp 579 873 647
+ 55 1
+ 697 875
= 876 696
imp 436 877
imp 341 878
= 435 8
= 876 368
imp 880 881
imp 341 882
all 883
= 876 213
imp 880 885
imp 373 886
all 887
all 888
+ 697 396
= 890 213
imp 713 891
imp 373 892
all 893
all 894
all 895
spec 412 54 425
spec 896 1 897
spec 889 54 898
spec 884 54 899
spec 879 20 900
mp 341 901 431
mp 436 902 503
mp 831 874 903
mp 774 829 904
= 20 771
= 54 768
+ 333 775
= 54 908
= 96 0
+ 908 0
= 712 911
imp 910 912
imp 909 913
= 54 8
= 111 0
+ 54 111
= 917 11
imp 916 918
imp 915 919
all 920
= 765 11
imp 183 922
imp 915 923
all 924
all 925
spec 190 54 232
spec 926 20 927
spec 921 768 928
spec 914 771 929
= 54 767
= 54 0
+ 333 0
= 54 933
imp 932 934
spec 200 0 232
spec 199 54 936
spec 935 767 937
= 54 572
= 54 196
imp 932 940
+ 345 0
= 8 942
imp 88 943
all 944
spec 200 8 232
spec 945 54 946
spec 941 572 947
= 54 54
= 54 942
imp 932 950
+ 360 0
= 8 952
imp 88 953
all 954
spec 200 20 232
spec 955 54 956
spec 951 54 957
refl 54
law 959
mp 949 958 960
mp 939 948 961
mp 931 938 962
mp 907 930 963
+ 333 777
= 0 965
= 965 0
+ 1 20
spec 6 20 232
+ 1 770
+ 1 777
= 971 5
= 777 0
+ 1 769
+ 1 776
= 975 5
= 776 0
+ 20 1
add0 20
law 979
= 776 2
spec 56 20 232
refl 769
law 983
subst 981 325 20 982 984
subst 977 978 20 980 985
refl 974
law 987
subst 976 769 20 986 988
+ 0 776
= 777 990
spec 52 8 232
refl 770
law 993
subst 991 333 1 992 994
subst 973 974 968 989 995
subst 973 968 20 969 996
refl 970
law 998
subst 972 770 20 997 999
+ 0 777
= 965 1001
spec 52 0 232
refl 771
law 1004
subst 1002 51 1 1003 1005
subst 967 970 968 1000 1006
subst 967 968 20 969 1007
subst 966 771 20 1008 1005
mp 906 964 1009
subst 766 772 571 905 1010
spec 193 20 232
subst 749 765 571 1011 1012
mp 740 764 1013
+ 54 8
= 765 0
+ 324 334
+ 51 1017
+ 768 1018
+ 767 1017
= 1020 573
+ 325 346
+ 775 1022
= 1023 583
+ 51 1022
+ 780 1025
= 1026 587
imp 1024 1027
imp 579 1028
+ 342 361
+ 786 1030
= 1031 8
+ 51 1030
+ 791 1033
= 1034 601
imp 1032 1035
imp 579 1036
all 1037
+ 357 378
+ 798 1039
= 1040 8
+ 51 1039
+ 803 1042
= 1043 213
imp 1041 1044
imp 606 1045
all 1046
all 1047
spec 823 1017 824
spec 1048 1 1049
spec 1038 573 1050
spec 1029 0 1051
mp 579 1052 647
+ 572 334
= 1054 572
+ 582 346
= 1056 582
+ 55 346
+ 834 1058
= 1059 654
imp 1057 1060
imp 341 1061
+ 594 361
= 1063 8
+ 55 361
+ 842 1065
= 1066 368
imp 1064 1067
imp 341 1068
all 1069
+ 609 378
= 1071 8
+ 55 378
+ 851 1073
= 1074 213
imp 1072 1075
imp 373 1076
all 1077
all 1078
+ 861 396
= 1080 213
imp 860 1081
imp 373 1082
all 1083
all 1084
all 1085
spec 412 572 425
spec 1086 334 1087
spec 1079 54 1088
spec 1070 572 1089
spec 1062 8 1090
mp 341 1091 431
+ 697 508
= 1093 697
imp 436 1094
imp 579 1095
= 1093 601
imp 880 1097
imp 579 1098
all 1099
= 1093 213
imp 880 1101
imp 606 1102
all 1103
all 1104
+ 697 468
= 1106 213
imp 713 1107
imp 606 1108
all 1109
all 1110
all 1111
spec 640 54 641
spec 1112 1 1113
spec 1105 1 1114
spec 1100 54 1115
spec 1096 20 1116
mp 579 1117 647
mp 436 1118 503
mp 1055 1092 1119
mp 1021 1053 1120
= 8 1018
= 765 911
imp 183 1123
imp 909 1124
= 712 11
imp 910 1126
imp 915 1127
all 1128
spec 926 8 927
spec 1129 768 1130
spec 1125 1018 1131
mp 907 1132 963
+ 333 1022
= 0 1134
= 1134 0
+ 1 8
spec 6 8 232
+ 1 1017
+ 1 1022
= 1140 5
= 1022 0
+ 8 1
add0 8
law 1144
+ 8 334
+ 20 346
= 1147 28
= 346 0
add0 1
law 1150
= 346 2
spec 52 20 232
refl 334
law 1154
subst 1152 195 1 1153 1155
subst 1149 578 1 1151 1156
refl 1146
law 1158
subst 1148 334 1 1157 1159
+ 0 346
= 1022 1161
spec 56 8 232
refl 1017
law 1164
subst 1162 324 8 1163 1165
subst 1142 1146 1143 1160 1166
subst 1142 1143 8 1145 1167
refl 1139
law 1169
subst 1141 1017 8 1168 1170
+ 0 1022
= 1134 1172
refl 1018
law 1174
subst 1173 51 1 1003 1175
subst 1136 1139 1137 1171 1176
subst 1136 1137 8 1138 1177
subst 1135 1018 8 1178 1175
mp 1122 1133 1179
subst 1016 1019 574 1121 1180
spec 193 8 232
subst 743 1015 574 1181 1182
mp 739 1014 1183
subst 568 575 332 738 1184
mp 543 567 1185
+ 324 347
= 0 1187
= 1187 0
add0 0
law 1190
+ 0 335
+ 8 347
= 1193 11
= 347 0
+ 1 334
+ 1 346
= 1197 5
refl 1196
law 1199
subst 1198 334 1 1157 1200
= 347 1161
refl 335
law 1203
subst 1202 333 1 992 1204
subst 1195 1196 578 1201 1205
subst 1195 578 1 1151 1206
refl 1192
law 1208
subst 1194 335 1 1207 1209
+ 0 347
= 1187 1211
spec 56 0 232
refl 336
law 1214
subst 1212 55 0 1213 1215
subst 1189 1192 2 1210 1216
subst 1189 2 0 1191 1217
subst 1188 336 0 1218 1215
mp 542 1186 1219
subst 331 337 329 541 1220
refl 314
law 1222
subst 330 314 329 1221 1223
+ 324 569
+ 55 1225
+ 1226 768
+ 1225 767
= 1228 328
+ 325 580
+ 1230 775
= 1231 344
+ 55 1230
+ 1233 780
= 1234 353
imp 1232 1235
imp 436 1236
+ 342 592
+ 1238 786
= 1239 8
+ 55 1238
+ 1241 791
= 1242 368
imp 1240 1243
imp 436 1244
all 1245
+ 357 607
+ 1247 798
= 1248 8
+ 55 1247
+ 1250 803
= 1251 213
imp 1249 1252
imp 454 1253
all 1254
all 1255
+ 374 621
+ 1257 96
= 1258 8
+ 55 1257
+ 1260 468
= 1261 213
imp 1259 1262
imp 454 1263
all 1264
all 1265
all 1266
spec 484 1225 497
spec 1267 767 1268
spec 1256 54 1269
spec 1246 328 1270
spec 1237 0 1271
mp 436 1272 503
+ 55 580
+ 1274 834
= 1275 439
imp 652 1276
imp 436 1277
+ 55 592
+ 1279 842
= 1280 368
imp 660 1281
imp 436 1282
all 1283
+ 55 607
+ 1285 851
= 1286 213
imp 669 1287
imp 454 1288
all 1289
all 1290
+ 55 621
+ 1292 468
= 1293 213
imp 679 1294
imp 454 1295
all 1296
all 1297
all 1298
spec 484 569 497
spec 1299 572 1300
spec 1291 54 1301
spec 1284 327 1302
spec 1278 8 1303
mp 436 1304 503
mp 650 1305 736
mp 1229 1273 1306
= 315 1226
+ 324 1230
= 257 1309
+ 1309 0
= 322 1311
imp 932 1312
imp 1310 1313
= 278 8
+ 278 54
= 1316 11
imp 932 1317
imp 1315 1318
all 1319
= 300 8
+ 300 20
= 1322 11
imp 183 1323
imp 1321 1324
all 1325
all 1326
spec 190 315 232
spec 1327 54 1328
spec 1320 1226 1329
spec 1314 768 1330
= 257 0
+ 54 263
+ 54 256
= 1334 0
+ 324 769
+ 55 1336
+ 768 1337
+ 767 1336
= 1339 1225
+ 325 776
+ 775 1341
= 1342 1230
+ 55 1341
+ 780 1344
= 1345 1233
imp 1343 1346
imp 341 1347
+ 342 787
+ 786 1349
= 1350 8
+ 55 1349
+ 791 1352
= 1353 368
imp 1351 1354
imp 341 1355
all 1356
+ 357 799
+ 798 1358
= 1359 8
+ 55 1358
+ 803 1361
= 1362 213
imp 1360 1363
imp 373 1364
all 1365
all 1366
+ 816 396
= 1368 213
imp 815 1369
imp 373 1370
all 1371
all 1372
all 1373
spec 412 767 425
spec 1374 1336 1375
spec 1367 54 1376
spec 1357 1225 1377
spec 1348 0 1378
mp 341 1379 431
+ 55 776
+ 834 1381
= 1382 1274
imp 833 1383
imp 341 1384
+ 55 787
+ 842 1386
= 1387 368
imp 841 1388
imp 341 1389
all 1390
+ 55 799
+ 851 1392
= 1393 213
imp 850 1394
imp 373 1395
all 1396
all 1397
spec 1086 769 1087
spec 1398 54 1399
spec 1391 569 1400
spec 1385 8 1401
mp 341 1402 431
mp 831 1403 903
mp 1340 1380 1404
= 263 1337
= 256 0
= 1334 911
imp 1407 1408
imp 909 1409
= 277 0
+ 54 277
= 1412 11
imp 1411 1413
imp 915 1414
all 1415
spec 926 263 927
spec 1416 768 1417
spec 1410 1337 1418
mp 907 1419 963
+ 55 770
+ 1421 1018
+ 770 1017
= 1423 1336
+ 777 1022
= 1425 1341
+ 55 777
+ 1427 1025
= 1428 1344
imp 1426 1429
imp 436 1430
+ 788 1030
= 1432 8
+ 55 788
+ 1434 1033
= 1435 368
imp 1433 1436
imp 436 1437
all 1438
+ 800 1039
= 1440 8
+ 55 800
+ 1442 1042
= 1443 213
imp 1441 1444
imp 454 1445
all 1446
all 1447
+ 390 1
+ 377 1449
+ 1450 96
= 1451 8
+ 55 1450
+ 1453 468
= 1454 213
imp 1452 1455
imp 454 1456
all 1457
all 1458
all 1459
spec 484 770 497
spec 1460 1017 1461
spec 1448 54 1462
spec 1439 1336 1463
spec 1431 0 1464
mp 436 1465 503
+ 769 334
= 1467 769
+ 776 346
= 1469 776
+ 835 1058
= 1471 1381
imp 1470 1472
imp 341 1473
+ 787 361
= 1475 8
+ 843 1065
= 1477 368
imp 1476 1478
imp 341 1479
all 1480
+ 799 378
= 1482 8
+ 852 1073
= 1484 213
imp 1483 1485
imp 373 1486
all 1487
all 1488
+ 1449 96
= 1490 8
+ 51 1449
+ 1492 396
= 1493 213
imp 1491 1494
imp 373 1495
all 1496
all 1497
all 1498
spec 412 769 425
spec 1499 334 1500
spec 1489 54 1501
spec 1481 769 1502
spec 1474 8 1503
mp 341 1504 431
+ 875 508
= 1506 875
imp 579 1507
imp 436 1508
= 578 8
= 1506 368
imp 1510 1511
imp 436 1512
all 1513
= 1506 213
imp 1510 1515
imp 454 1516
all 1517
all 1518
+ 1 96
= 1520 8
+ 875 468
= 1522 213
imp 1521 1523
imp 454 1524
all 1525
all 1526
all 1527
spec 484 1 497
spec 1528 1 1529
spec 1519 54 1530
spec 1514 1 1531
spec 1509 20 1532
mp 436 1533 503
mp 579 1534 647
mp 1468 1505 1535
mp 1424 1466 1536
= 45 1421
+ 324 777
= 255 1539
+ 1539 0
= 256 1541
imp 183 1542
imp 1540 1543
= 276 8
= 277 11
imp 910 1546
imp 1545 1547
all 1548
= 298 8
+ 298 20
= 1551 11
imp 183 1552
imp 1550 1553
all 1554
all 1555
spec 190 45 232
spec 1556 8 1557
spec 1549 1421 1558
spec 1544 1018 1559
= 255 0
+ 336 771
+ 335 770
= 1563 770
+ 347 777
= 1565 777
+ 351 781
= 1567 1427
imp 1566 1568
imp 436 1569
+ 362 788
= 1571 8
+ 366 792
= 1573 368
imp 1572 1574
imp 436 1575
all 1576
+ 379 800
= 1578 8
+ 383 804
= 1580 213
imp 1579 1581
imp 454 1582
all 1583
all 1584
+ 811 1
+ 377 1586
+ 1587 96
= 1588 8
+ 55 1587
+ 1590 468
= 1591 213
imp 1589 1592
imp 454 1593
all 1594
all 1595
all 1596
spec 484 335 497
spec 1597 770 1598
spec 1585 54 1599
spec 1577 770 1600
spec 1570 0 1601
mp 436 1602 503
+ 334 769
= 1604 769
+ 346 776
= 1606 776
+ 440 835
= 1608 835
imp 1607 1609
imp 579 1610
+ 361 787
= 1612 8
+ 448 843
= 1614 601
imp 1613 1615
imp 579 1616
all 1617
+ 378 799
= 1619 8
+ 458 852
= 1621 213
imp 1620 1622
imp 606 1623
all 1624
all 1625
+ 1586 96
= 1627 8
+ 51 1586
+ 1629 468
= 1630 213
imp 1628 1631
imp 606 1632
all 1633
all 1634
all 1635
spec 640 334 641
spec 1636 769 1637
spec 1626 1 1638
spec 1618 769 1639
spec 1611 8 1640
mp 579 1641 647
+ 508 875
= 1643 875
imp 579 1644
imp 341 1645
= 1643 368
imp 1510 1647
imp 341 1648
all 1649
= 1643 213
imp 1510 1651
imp 373 1652
all 1653
all 1654
+ 508 396
= 1656 213
imp 1521 1657
imp 373 1658
all 1659
all 1660
all 1661
spec 412 1 425
spec 1662 1 1663
spec 1655 54 1664
spec 1650 1 1665
spec 1646 20 1666
mp 341 1667 431
mp 579 1668 647
mp 1605 1642 1669
mp 1564 1603 1670
= 8 1187
+ 1187 0
= 255 1673
imp 910 1674
imp 1672 1675
= 276 11
imp 916 1677
imp 40 1678
all 1679
spec 190 0 232
spec 189 20 1681
spec 1680 336 1682
spec 1676 771 1683
mp 542 1684 1219
mp 906 1685 1009
subst 1561 1562 1421 1671 1686
mp 1538 1560 1687
mp 1122 1688 1179
subst 1407 1422 1337 1537 1689
mp 1406 1420 1690
subst 1335 1338 1226 1405 1691
spec 193 263 232
subst 1332 1333 1226 1692 1693
mp 1308 1331 1694
mp 907 1695 963
subst 323 1227 329 1307 1696
subst 323 329 314 1224 1697
mp 320 321 1698
intro 1699
mp 275 318 1700
+ 265 0
= 1702 255
imp 1703 83
all 1704
imp 1705 83
+ 281 0
= 1707 276
imp 1708 83
all 1709
imp 1710 83
+ 276 8
= 287 1712
imp 1713 83
all 1714
imp 1715 83
imp 92 1716
imp 1711 1717
+ 556 0
= 1719 298
imp 1720 83
all 1721
imp 1722 83
+ 558 0
+ 298 8
= 1724 1725
imp 1726 83
all 1727
imp 1728 83
imp 92 1729
imp 1723 1730
all 1731
s 202
+ 1733 555
+ 1734 0
= 1735 96
imp 1736 83
all 1737
imp 1738 83
+ 1734 20
+ 1740 0
= 1741 119
imp 1742 83
all 1743
imp 1744 83
imp 92 1745
imp 1739 1746
all 1747
all 1748
spec 128 313 232
spec 1749 45 1750
spec 1732 0 1751
spec 1718 8 1752
+ 280 0
= 1754 20
imp 1755 83
all 1756
imp 1757 83
= 1707 21
imp 1759 83
all 1760
imp 1761 83
imp 229 1762
imp 1758 1763
+ 555 0
= 1765 96
imp 1766 83
all 1767
imp 1768 83
+ 755 0
= 1770 119
imp 1771 83
all 1772
imp 1773 83
imp 92 1774
imp 1769 1775
all 1776
+ 1733 0
= 1778 96
imp 1779 83
all 1780
imp 1781 83
+ 1733 20
+ 1783 0
= 1784 119
imp 1785 83
all 1786
imp 1787 83
imp 92 1788
imp 1782 1789
all 1790
all 1791
spec 128 130 232
spec 1792 0 1793
spec 1777 9 1794
spec 1764 20 1795
mp 229 1796 232
mp 236 1797 232
mp 1706 1753 1798
spec 94 0 232
spec 93 8 1800
mp 237 1801 232
mp 158 1799 1802
mp 271 1701 1803
mp 262 264 1804
intro 1805
mp 241 250 1806
intro 1807
imp 101 83
= 112 8
imp 1810 83
all 1811
imp 1812 83
imp 1813 83
= 10 111
imp 1815 83
all 1816
imp 1817 83
imp 1814 1818
spec 176 20 232
spec 1819 8 1820
s 184
+ 1822 0
= 1823 184
imp 1824 83
all 1825
imp 1826 83
spec 143 21 232
+ 130 96
+ 1829 0
= 1830 184
imp 1831 83
all 1832
imp 1833 83
= 1823 1829
imp 1835 83
all 1836
imp 1837 83
s 206
+ 1839 0
+ 224 111
= 1840 1841
imp 1842 83
all 1843
imp 1844 83
+ 1841 0
= 1846 8
imp 1847 83
all 1848
imp 1849 83
= 1840 8
imp 1851 83
all 1852
imp 1853 83
imp 1850 1854
imp 1845 1855
+ 203 111
s 1857
+ 1858 0
= 1859 20
imp 1860 83
all 1861
imp 1862 83
= 1859 8
imp 1864 83
all 1865
imp 1866 83
imp 92 1867
imp 1863 1868
all 1869
+ 9 20
s 21
spec 109 1872 232
spec 1870 1871 1873
spec 1856 21 1874
+ 1872 1
= 1876 1871
spec 1836 1 232
+ 1822 1
= 1879 0
+ 51 1225
= 0 1829
= 1829 0
+ 574 771
+ 573 770
= 1885 1225
+ 583 777
= 1887 1230
+ 587 781
+ 51 1230
= 1889 1890
imp 1888 1891
imp 579 1892
+ 595 788
= 1894 8
+ 599 792
= 1896 601
imp 1895 1897
imp 579 1898
all 1899
+ 610 800
= 1901 8
+ 614 804
= 1903 213
imp 1902 1904
imp 606 1905
all 1906
all 1907
+ 374 812
+ 1909 96
= 1910 8
+ 51 1909
+ 1912 468
= 1913 213
imp 1911 1914
imp 606 1915
all 1916
all 1917
all 1918
spec 640 573 641
spec 1919 770 1920
spec 1908 1 1921
spec 1900 1225 1922
spec 1893 0 1923
mp 579 1924 647
+ 654 835
= 1926 1274
imp 833 1927
imp 436 1928
+ 662 843
= 1930 368
imp 841 1931
imp 436 1932
all 1933
+ 671 852
= 1935 213
imp 850 1936
imp 454 1937
all 1938
all 1939
+ 55 812
+ 1941 468
= 1942 213
imp 860 1943
imp 454 1944
all 1945
all 1946
all 1947
spec 484 572 497
spec 1948 769 1949
spec 1940 54 1950
spec 1934 569 1951
spec 1929 8 1952
mp 436 1953 503
mp 831 1954 903
mp 1886 1925 1955
+ 333 583
= 130 1957
+ 1957 0
= 1829 1959
imp 910 1960
imp 1958 1961
= 224 8
= 1841 11
imp 916 1964
imp 1963 1965
all 1966
+ 280 20
= 1968 11
imp 183 1969
imp 748 1970
all 1971
all 1972
spec 190 9 232
spec 1973 20 1974
spec 1967 574 1975
spec 1962 771 1976
mp 739 1977 1183
mp 906 1978 1009
subst 1883 1884 1881 1956 1979
refl 1871
law 1981
subst 1882 1871 1881 1980 1982
+ 51 335
+ 1881 1984
+ 1225 335
= 1986 1225
+ 1230 347
= 1988 1230
+ 51 347
+ 1890 1990
= 1991 1890
imp 1989 1992
imp 579 1993
+ 1238 362
= 1995 8
+ 51 1238
+ 51 362
+ 1997 1998
= 1999 601
imp 1996 2000
imp 579 2001
all 2002
+ 1247 379
= 2004 8
+ 51 1247
+ 51 379
+ 2006 2007
= 2008 213
imp 2005 2009
imp 606 2010
all 2011
all 2012
+ 51 1257
+ 2014 468
= 2015 213
imp 1259 2016
imp 606 2017
all 2018
all 2019
all 2020
spec 640 1225 641
spec 2021 335 2022
spec 2013 1 2023
spec 2003 1225 2024
spec 1994 0 2025
mp 579 2026 647
+ 569 334
= 2028 569
+ 580 346
= 2030 580
+ 1274 440
= 2032 1274
imp 2031 2033
imp 436 2034
+ 592 361
= 2036 8
+ 1279 448
= 2038 368
imp 2037 2039
imp 436 2040
all 2041
+ 607 378
= 2043 8
+ 1285 458
= 2045 213
imp 2044 2046
imp 454 2047
all 2048
all 2049
spec 1299 334 1300
spec 2050 54 2051
spec 2042 569 2052
spec 2035 8 2053
mp 436 2054 503
+ 696 508
= 2056 696
imp 436 2057
imp 436 2058
= 2056 368
imp 880 2060
imp 436 2061
all 2062
= 2056 213
imp 880 2064
imp 454 2065
all 2066
all 2067
spec 720 1 721
spec 2068 54 2069
spec 2063 54 2070
spec 2059 20 2071
mp 436 2072 503
mp 436 2073 503
mp 2029 2055 2074
mp 1987 2027 2075
= 1 1984
= 1872 1881
+ 333 1230
= 1822 2079
= 1 0
+ 2079 0
= 1879 2082
imp 2081 2083
imp 2080 2084
= 1839 8
+ 1839 1
= 2087 11
imp 2081 2088
imp 2086 2089
all 2090
= 1858 8
+ 1858 20
= 2093 11
imp 183 2094
imp 2092 2095
all 2096
all 2097
spec 190 1872 232
spec 2098 1 2099
spec 2091 1881 2100
spec 2085 1984 2101
= 1822 0
+ 54 21
+ 54 184
= 2105 0
+ 51 1336
+ 768 2107
+ 51 1341
+ 780 2109
= 2110 1890
imp 1343 2111
imp 579 2112
+ 51 1349
+ 791 2114
= 2115 601
imp 1351 2116
imp 579 2117
all 2118
+ 51 1358
+ 803 2120
= 2121 213
imp 1360 2122
imp 606 2123
all 2124
all 2125
spec 823 1336 824
spec 2126 1 2127
spec 2119 1225 2128
spec 2113 0 2129
mp 579 2130 647
mp 1340 2131 1404
= 21 2107
= 184 0
= 2105 911
imp 2134 2135
imp 909 2136
= 206 0
+ 54 206
= 2139 11
imp 2138 2140
imp 915 2141
all 2142
spec 926 21 927
spec 2143 768 2144
spec 2137 2107 2145
mp 907 2146 963
+ 771 1018
+ 781 1025
= 2149 2109
imp 1426 2150
imp 579 2151
+ 792 1033
= 2153 601
imp 1433 2154
imp 579 2155
all 2156
+ 804 1042
= 2158 213
imp 1441 2159
imp 606 2160
all 2161
all 2162
+ 51 1450
+ 2164 468
= 2165 213
imp 1452 2166
imp 606 2167
all 2168
all 2169
all 2170
spec 640 770 641
spec 2171 1017 2172
spec 2163 1 2173
spec 2157 1336 2174
spec 2152 0 2175
mp 579 2176 647
mp 1424 2177 1536
= 96 965
+ 965 0
= 184 2180
imp 183 2181
imp 2179 2182
= 111 8
= 206 11
imp 910 2185
imp 2184 2186
all 2187
= 203 8
+ 203 20
= 2190 11
imp 183 2191
imp 2189 2192
all 2193
all 2194
spec 190 20 232
spec 2195 8 2196
spec 2188 771 2197
spec 2183 1018 2198
mp 906 2199 1009
mp 1122 2200 1179
subst 2134 2148 2107 2178 2201
mp 2133 2147 2202
subst 2106 2108 1881 2132 2203
spec 193 21 232
subst 2103 2104 1881 2204 2205
mp 2078 2102 2206
= 1 335
= 1 933
imp 2081 2209
spec 199 1 936
spec 2210 335 2211
= 1 334
= 1 196
imp 2081 2214
spec 945 1 946
spec 2215 334 2216
= 1 1
= 1 942
imp 2081 2219
spec 955 1 956
spec 2220 1 2221
refl 1
law 2223
mp 2218 2222 2224
mp 2213 2217 2225
mp 2208 2212 2226
mp 2077 2207 2227
subst 1880 1985 1881 2076 2228
subst 1880 1881 1871 1983 2229
mp 1877 1878 2230
intro 2231
mp 1838 1875 2232
= 225 111
imp 2234 83
all 2235
imp 2236 83
+ 111 8
= 1846 2238
imp 2239 83
all 2240
imp 2241 83
imp 1813 2242
imp 2237 2243
= 1754 203
imp 2245 83
all 2246
imp 2247 83
+ 1968 0
+ 203 8
= 2249 2250
imp 2251 83
all 2252
imp 2253 83
imp 92 2254
imp 2248 2255
all 2256
all 1777
spec 128 9 232
spec 2258 20 2259
spec 2257 20 2260
spec 2244 8 2261
mp 236 2262 232
mp 101 2263 232
mp 1834 2233 2264
mp 1827 1828 2265
intro 2266
mp 1809 1821 2267
mp 236 232 2268
mp 237 1808 2269
mp 101 232 2270
intro 2271
mp 241 254 2272
intro 2273
dne 2274
intro 2275
imp 240 83
imp 238 2277
mp 240 232 232
intro 2279
intro 2280
mp 2278 232 2281
intro 2282
dne 2283
mp 240 2276 2284
intro 2285
mp 238 232 232
intro 2287
intro 2288
mp 2278 232 2289
intro 2290
dne 2291
mp 238 2286 2292
intro 2293
mp 231 232 2294
imp 247 83
spec 176 0 232
spec 175 20 2297
+ 21 96
s 2299
+ 2300 0
= 2301 2299
imp 2302 83
all 2303
imp 2304 83
+ 11 20
spec 143 2306 232
+ 96 130
+ 2308 8
+ 2309 0
= 2310 2299
imp 2311 83
all 2312
imp 2313 83
= 2301 2309
imp 2315 83
all 2316
imp 2317 83
+ 184 111
s 2319
+ 2320 0
+ 111 224
+ 2322 20
= 2321 2323
imp 2324 83
all 2325
imp 2326 83
+ 2323 0
= 2328 8
imp 2329 83
all 2330
imp 2331 83
= 2321 8
imp 2333 83
all 2334
imp 2335 83
imp 2332 2336
imp 2327 2337
+ 206 203
s 2339
+ 2340 0
= 2341 20
imp 2342 83
all 2343
imp 2344 83
= 2341 8
imp 2346 83
all 2347
imp 2348 83
imp 92 2349
imp 2345 2350
all 2351
+ 20 9
+ 2353 0
s 2306
spec 109 2355 232
spec 2352 2354 2356
spec 2338 2306 2357
+ 2355 1
= 2359 2354
spec 2316 1 232
+ 2300 1
= 2362 0
= 0 2309
= 2309 0
+ 1881 336
+ 1890 351
= 2367 1233
imp 1989 2368
imp 341 2369
+ 1997 366
= 2371 368
imp 1996 2372
imp 341 2373
all 2374
+ 2006 383
= 2376 213
imp 2005 2377
imp 373 2378
all 2379
all 2380
+ 2014 396
= 2382 213
imp 1259 2383
imp 373 2384
all 2385
all 2386
all 2387
spec 412 1225 425
spec 2388 335 2389
spec 2381 54 2390
spec 2375 1225 2391
spec 2370 0 2392
mp 341 2393 431
mp 1987 2394 2075
= 2353 1881
= 2308 2079
= 2309 2082
imp 88 2398
imp 2397 2399
= 2322 8
= 2323 11
imp 183 2402
imp 2401 2403
all 2404
+ 203 280
= 2406 8
+ 2406 20
= 2408 11
imp 183 2409
imp 2407 2410
all 2411
all 2412
spec 190 2353 232
spec 2413 0 2414
spec 2405 1881 2415
spec 2400 336 2416
= 2308 0
+ 771 574
+ 770 573
= 2420 1225
+ 777 583
= 2422 1230
+ 781 587
= 2424 1890
imp 2423 2425
imp 579 2426
+ 788 595
= 2428 8
+ 792 599
= 2430 601
imp 2429 2431
imp 579 2432
all 2433
+ 800 610
= 2435 8
+ 804 614
= 2437 213
imp 2436 2438
imp 606 2439
all 2440
all 2441
spec 2171 573 2172
spec 2442 1 2443
spec 2434 1225 2444
spec 2427 0 2445
mp 579 2446 647
+ 769 572
= 2448 569
+ 776 582
= 2450 580
+ 835 654
= 2452 1274
imp 2451 2453
imp 341 2454
+ 787 594
= 2456 8
+ 843 662
= 2458 368
imp 2457 2459
imp 341 2460
all 2461
+ 799 609
= 2463 8
+ 852 671
= 2465 213
imp 2464 2466
imp 373 2467
all 2468
all 2469
spec 1499 572 1500
spec 2470 54 2471
spec 2462 569 2472
spec 2455 8 2473
mp 341 2474 431
+ 875 697
= 2476 696
imp 341 2477
imp 436 2478
= 340 8
= 2476 368
imp 2480 2481
imp 436 2482
all 2483
= 2476 213
imp 2480 2485
imp 454 2486
all 2487
all 2488
spec 1528 54 1529
spec 2489 54 2490
spec 2484 54 2491
spec 2479 20 2492
mp 436 2493 503
mp 341 2494 431
mp 2449 2475 2495
mp 2421 2447 2496
= 2308 2180
imp 743 2498
imp 2179 2499
= 2322 11
imp 749 2501
imp 2184 2502
all 2503
spec 2195 9 2196
spec 2504 771 2505
spec 2500 574 2506
mp 906 2507 1009
mp 739 2508 1183
subst 2418 2419 1881 2497 2509
mp 2396 2417 2510
mp 542 2511 1219
subst 2365 2366 1226 2395 2512
refl 2354
law 2514
subst 2364 2354 1226 2513 2515
+ 1226 1984
+ 1233 1990
= 2518 1233
imp 1989 2519
imp 436 2520
+ 1241 1998
= 2522 368
imp 1996 2523
imp 436 2524
all 2525
+ 1250 2007
= 2527 213
imp 2005 2528
imp 454 2529
all 2530
all 2531
spec 1267 335 1268
spec 2532 54 2533
spec 2526 1225 2534
spec 2521 0 2535
mp 436 2536 503
mp 1987 2537 2075
= 2355 1226
= 2300 1309
= 2362 1311
imp 2081 2541
imp 2540 2542
= 2320 8
+ 2320 1
= 2545 11
imp 2081 2546
imp 2544 2547
all 2548
= 2340 8
+ 2340 20
= 2551 11
imp 183 2552
imp 2550 2553
all 2554
all 2555
spec 190 2355 232
spec 2556 1 2557
spec 2549 1226 2558
spec 2543 1984 2559
= 2300 0
+ 54 2306
+ 54 2299
= 2563 0
= 2306 1337
= 2299 0
= 2563 911
imp 2566 2567
imp 909 2568
= 2319 0
+ 54 2319
= 2571 11
imp 2570 2572
imp 915 2573
all 2574
spec 926 2306 927
spec 2575 768 2576
spec 2569 1337 2577
mp 907 2578 963
+ 55 1017
+ 2580 771
+ 1017 770
= 2582 1336
+ 1022 777
= 2584 1341
+ 55 1022
+ 2586 781
= 2587 1344
imp 2585 2588
imp 436 2589
+ 1030 788
= 2591 8
+ 55 1030
+ 2593 792
= 2594 368
imp 2592 2595
imp 436 2596
all 2597
+ 1039 800
= 2599 8
+ 55 1039
+ 2601 804
= 2602 213
imp 2600 2603
imp 454 2604
all 2605
all 2606
+ 374 1586
+ 2608 96
= 2609 8
+ 55 2608
+ 2611 468
= 2612 213
imp 2610 2613
imp 454 2614
all 2615
all 2616
all 2617
spec 484 1017 497
spec 2618 770 2619
spec 2607 54 2620
spec 2598 1336 2621
spec 2590 0 2622
mp 436 2623 503
+ 1058 835
= 2625 1381
imp 1607 2626
imp 436 2627
+ 1065 843
= 2629 368
imp 1613 2630
imp 436 2631
all 2632
+ 1073 852
= 2634 213
imp 1620 2635
imp 454 2636
all 2637
all 2638
+ 55 1586
+ 2640 468
= 2641 213
imp 1628 2642
imp 454 2643
all 2644
all 2645
all 2646
spec 484 334 497
spec 2647 769 2648
spec 2639 54 2649
spec 2633 769 2650
spec 2628 8 2651
mp 436 2652 503
mp 1605 2653 1669
mp 2583 2624 2654
= 11 2580
+ 324 1022
= 21 2657
+ 2657 0
= 2299 2659
imp 910 2660
imp 2658 2661
= 184 8
= 2319 11
imp 916 2664
imp 2663 2665
all 2666
+ 206 20
= 2668 11
imp 183 2669
imp 207 2670
all 2671
all 2672
spec 190 11 232
spec 2673 20 2674
spec 2667 2580 2675
spec 2662 771 2676
= 21 0
+ 1018 336
+ 1017 335
= 2680 1017
+ 1022 347
= 2682 1022
+ 1025 351
= 2684 2586
imp 2683 2685
imp 341 2686
+ 1030 362
= 2688 8
+ 1033 366
= 2690 368
imp 2689 2691
imp 341 2692
all 2693
+ 1039 379
= 2695 8
+ 1042 383
= 2697 213
imp 2696 2698
imp 373 2699
all 2700
all 2701
+ 51 2608
+ 2703 396
= 2704 213
imp 2610 2705
imp 373 2706
all 2707
all 2708
all 2709
spec 412 1017 425
spec 2710 335 2711
spec 2702 54 2712
spec 2694 1017 2713
spec 2687 0 2714
mp 341 2715 431
+ 334 334
= 2717 334
+ 346 346
= 2719 346
+ 1058 440
= 2721 1058
imp 2720 2722
imp 436 2723
+ 361 361
= 2725 8
+ 1065 448
= 2727 368
imp 2726 2728
imp 436 2729
all 2730
+ 378 378
= 2732 8
+ 1073 458
= 2734 213
imp 2733 2735
imp 454 2736
all 2737
all 2738
spec 2647 334 2648
spec 2739 54 2740
spec 2731 334 2741
spec 2724 8 2742
mp 436 2743 503
+ 508 508
= 2745 508
imp 579 2746
imp 579 2747
= 2745 601
imp 1510 2749
imp 579 2750
all 2751
= 2745 213
imp 1510 2753
imp 606 2754
all 2755
all 2756
+ 508 468
= 2758 213
imp 1521 2759
imp 606 2760
all 2761
all 2762
all 2763
spec 640 1 641
spec 2764 1 2765
spec 2757 1 2766
spec 2752 1 2767
spec 2748 20 2768
mp 579 2769 647
mp 579 2770 647
mp 2718 2744 2771
mp 2681 2716 2772
= 20 1134
+ 1134 0
= 21 2775
imp 88 2776
imp 2774 2777
= 117 11
imp 183 2779
imp 2184 2780
all 2781
all 2782
spec 190 8 232
spec 2783 0 2784
spec 188 1018 2785
spec 2778 336 2786
mp 1122 2787 1179
mp 542 2788 1219
subst 2678 2679 2580 2773 2789
mp 2656 2677 2790
mp 906 2791 1009
subst 2566 2581 1337 2655 2792
mp 2565 2579 2793
subst 2564 1338 1226 1405 2794
spec 193 2306 232
subst 2561 2562 1226 2795 2796
mp 2539 2560 2797
mp 2077 2798 2227
subst 2363 2517 1226 2538 2799
subst 2363 1226 2354 2516 2800
mp 2360 2361 2801
intro 2802
mp 2318 2358 2803
+ 2308 0
= 2805 21
imp 2806 83
all 2807
imp 2808 83
+ 2322 0
= 2810 184
imp 2811 83
all 2812
imp 2813 83
+ 184 8
= 2328 2815
imp 2816 83
all 2817
imp 2818 83
imp 92 2819
imp 2814 2820
+ 2406 0
= 2822 206
imp 2823 83
all 2824
imp 2825 83
+ 2408 0
+ 206 8
= 2827 2828
imp 2829 83
all 2830
imp 2831 83
imp 92 2832
imp 2826 2833
all 2834
+ 202 555
+ 2836 0
= 2837 96
imp 2838 83
all 2839
imp 2840 83
+ 2836 20
+ 2842 0
= 2843 119
imp 2844 83
all 2845
imp 2846 83
imp 92 2847
imp 2841 2848
all 2849
all 2850
spec 128 2353 232
spec 2851 11 2852
spec 2835 0 2853
spec 2821 20 2854
= 2810 119
imp 2856 83
all 2857
imp 2858 83
imp 229 2859
imp 116 2860
+ 203 0
= 2862 111
imp 2863 83
all 2864
imp 2865 83
+ 2190 0
= 2867 2238
imp 2868 83
all 2869
imp 2870 83
imp 92 2871
imp 2866 2872
all 2873
+ 202 0
= 2875 96
imp 2876 83
all 2877
imp 2878 83
+ 202 20
+ 2880 0
= 2881 119
imp 2882 83
all 2883
imp 2884 83
imp 92 2885
imp 2879 2886
all 2887
all 2888
spec 128 20 232
spec 2889 8 2890
spec 2874 9 2891
spec 2861 0 2892
mp 101 2893 232
= 9 0
imp 743 229
spec 94 9 232
spec 2896 0 2897
refl 0
law 2899
subst 237 0 9 232 2900
mp 2895 2898 2901
mp 166 2894 2902
mp 2809 2855 2903
mp 247 2904 232
mp 2314 2804 2905
mp 2305 2307 2906
intro 2907
mp 2296 2298 2908
intro 2909
+ 20 96
s 2911
+ 2912 0
= 2913 2911
imp 2914 83
all 2915
imp 2916 83
+ 8 20
spec 143 2918 232
= 2805 2911
imp 2920 83
all 2921
imp 2922 83
= 2913 2308
imp 2924 83
all 2925
imp 2926 83
+ 96 111
s 2928
+ 2929 0
= 2930 2322
imp 2931 83
all 2932
imp 2933 83
= 2810 8
imp 2935 83
all 2936
imp 2937 83
= 2930 8
imp 2939 83
all 2940
imp 2941 83
imp 2938 2942
imp 2934 2943
+ 111 203
s 2945
+ 2946 0
= 2947 20
imp 2948 83
all 2949
imp 2950 83
= 2947 8
imp 2952 83
all 2953
imp 2954 83
imp 92 2955
imp 2951 2956
all 2957
s 2918
spec 109 2959 232
spec 2958 2353 2960
spec 2944 2918 2961
+ 2959 1
= 2963 2353
spec 2925 1 232
+ 2912 1
= 2966 0
= 0 2308
refl 2353
law 2969
subst 2968 2353 1881 2510 2970
= 2959 1881
= 2912 2079
= 2966 2082
imp 2081 2974
imp 2973 2975
= 2929 8
+ 2929 1
= 2978 11
imp 2081 2979
imp 2977 2980
all 2981
= 2946 8
+ 2946 20
= 2984 11
imp 183 2985
imp 2983 2986
all 2987
all 2988
spec 190 2959 232
spec 2989 1 2990
spec 2982 1881 2991
spec 2976 1984 2992
= 2912 0
+ 54 2918
+ 54 2911
= 2996 0
= 2918 2107
= 2911 0
= 2996 911
imp 2999 3000
imp 909 3001
= 2928 0
+ 54 2928
= 3004 11
imp 3003 3005
imp 915 3006
all 3007
spec 926 2918 927
spec 3008 768 3009
spec 3002 2107 3010
mp 907 3011 963
+ 1018 771
+ 1025 781
= 3014 2109
imp 2585 3015
imp 579 3016
+ 1033 792
= 3018 601
imp 2592 3019
imp 579 3020
all 3021
+ 1042 804
= 3023 213
imp 2600 3024
imp 606 3025
all 3026
all 3027
+ 2703 468
= 3029 213
imp 2610 3030
imp 606 3031
all 3032
all 3033
all 3034
spec 640 1017 641
spec 3035 770 3036
spec 3028 1 3037
spec 3022 1336 3038
spec 3017 0 3039
mp 579 3040 647
mp 2583 3041 2654
= 2911 2775
imp 910 3043
imp 2774 3044
= 2928 11
imp 916 3046
imp 182 3047
all 3048
spec 2783 20 2784
spec 3049 1018 3050
spec 3045 771 3051
mp 1122 3052 1179
mp 906 3053 1009
subst 2999 3013 2107 3042 3054
mp 2998 3012 3055
subst 2997 2108 1881 2132 3056
spec 193 2918 232
subst 2994 2995 1881 3057 3058
mp 2972 2993 3059
mp 2077 3060 2227
subst 2967 1985 1881 2076 3061
subst 2967 1881 2353 2971 3062
mp 2964 2965 3063
intro 3064
mp 2927 2962 3065
spec 2861 20 2892
mp 101 3067 232
mp 236 3068 232
mp 2923 3066 3069
mp 2917 2919 3070
intro 3071
mp 241 250 3072
mp 101 232 3073
mp 239 2910 3074
intro 3075
mp 240 3076 2284
intro 3077
mp 238 3078 2292
intro 3079
mp 230 2295 3080
intro 3081
intro 3082
gen 3083
gen 3084
gen 3085
intro 3086
v n7
* 3088 8
+ 3089 203
* 202 8
+ 3091 111
+ 3090 3092
= 3093 0
* 204 0
+ 3095 206
+ 3088 202
* 3097 8
+ 3098 1857
= 3099 0
+ 70 206
* 96 8
+ 3102 1857
+ 3102 0
= 3103 3104
refl 3101
law 3106
subst 3105 206 8 232 3107
+ 64 1857
= 3099 3109
refl 3096
law 3111
subst 3110 204 20 232 3112
subst 3100 3101 213 3108 3113
* 0 203
* 0 202
+ 3116 2928
+ 3115 3117
= 0 3099
+ 3115 3116
+ 3120 2928
* 8 202
* 8 3088
+ 3122 3123
+ 3124 0
+ 3123 0
+ 3122 3126
= 3125 3127
* 20 3088
+ 3129 8
+ 3130 0
+ 3129 11
= 3131 3132
all 3133
spec 26 3115 232
spec 3134 3116 3135
spec 3128 2928 3136
+ 3120 206
+ 3124 1857
= 3139 3125
+ 0 203
= 2862 3141
spec 18 111 232
spec 3142 96 3143
refl 3138
law 3145
subst 3140 206 2928 3144 3146
+ 0 1857
= 3099 3148
= 3098 0
+ 203 202
* 3151 0
+ 202 3088
* 3153 8
= 3154 0
+ 210 208
+ 3091 3089
= 3157 0
+ 3115 208
+ 3122 3089
+ 3122 0
= 3160 3161
* 3088 0
* 0 3088
= 3163 3164
spec 66 202 232
spec 3165 0 3166
refl 3159
law 3168
subst 3162 208 3116 3167 3169
+ 0 3089
= 3157 3171
= 208 3116
spec 66 203 232
spec 3173 0 3174
refl 3156
law 3176
subst 3172 210 3115 3175 3177
subst 3158 3159 3120 3170 3178
* 3153 0
+ 208 3163
= 3180 3181
+ 3088 8
* 3183 0
+ 3163 59
= 3184 3185
all 3186
spec 80 203 232
spec 3187 202 3188
spec 3182 0 3189
subst 3155 3156 3120 3179 3190
= 3098 64
+ 3088 0
+ 0 3088
= 3193 3194
spec 18 202 232
spec 3195 203 3196
refl 3095
law 3198
subst 3192 204 3151 3197 3199
subst 3150 3152 3120 3191 3200
subst 3149 3095 3120 3201 3112
subst 3100 3138 3121 3147 3202
subst 3100 3121 3118 3137 3203
subst 3119 3096 3118 3204 3112
+ 3116 111
+ 3115 96
+ 3206 3207
+ 3123 203
+ 3122 111
+ 3209 3210
= 3211 0
+ 3115 2928
+ 3116 3213
+ 3123 3161
= 3215 3127
v n8
* 20 3217
+ 3218 11
+ 3218 0
+ 8 3220
= 3219 3221
all 3222
spec 37 3116 232
spec 3223 3115 3224
spec 3216 2928 3225
+ 111 3207
+ 3116 3227
+ 203 3210
+ 3123 3229
= 3230 3126
= 3229 0
+ 3115 206
+ 3122 1857
= 3234 3161
refl 3233
law 3236
subst 3235 206 2928 3144 3237
+ 203 3161
+ 3122 2862
= 3239 3240
+ 202 11
+ 8 2875
= 3242 3243
all 3244
spec 37 111 232
spec 3245 3115 3246
spec 3241 96 3247
subst 3232 3233 3213 3238 3248
refl 3228
law 3250
subst 3231 3227 3213 3249 3251
+ 3209 0
+ 3123 2862
= 3253 3254
+ 3218 8
+ 3256 0
= 3257 3219
all 3258
spec 26 3116 232
spec 3259 111 3260
spec 3255 3207 3261
subst 3212 3228 3214 3252 3262
subst 3212 3214 3118 3226 3263
+ 3206 211
+ 3209 3092
= 3266 3253
+ 0 111
= 3092 3268
refl 211
law 3270
subst 3269 210 3115 3175 3271
refl 3265
law 3273
subst 3267 211 3207 3272 3274
+ 0 3092
= 3093 3276
= 3090 3141
refl 209
law 3279
subst 3278 208 3116 3167 3280
refl 212
law 3282
subst 3277 209 3206 3281 3283
subst 3094 3265 3208 3275 3284
subst 3094 3208 3118 3264 3285
subst 3094 3118 3096 3205 3286
subst 3094 3096 213 3114 3287
intro 3288
intro 3289
gen 3290
gen 3291
gen 3292
gen 3293
gen 3294
gen 3295
gen 3296
mp 223 3087 3297
intro 3298
+ 345 8
= 0 3300
= 3300 0
spec 6 0 232
= 3300 16
refl 196
law 3305
subst 3304 195 1 1153 3306
subst 3302 5 0 3303 3307
subst 3301 196 0 3308 3306
subst 183 0 196 3309 232
intro 3310
gen 3311
gen 3312
gen 3313
mp 201 3299 3314
intro 3315
+ 0 54
spec 18 0 232
spec 17 54 3318
+ 8 54
= 0 3320
= 3320 0
s 2
s 1143
= 3324 147
refl 3323
law 3326
subst 3325 2 0 1191 3327
addS 0 1
law 3329
subst 3322 3323 147 3328 3330
refl 3317
law 3332
subst 3321 3317 147 3331 3333
subst 2895 3317 192 3319 3334
gen 3335
mp 194 3316 3336
intro 3337
= 2911 28
refl 2918
law 3340
subst 3339 20 0 232 3341
+ 0 96
= 206 3343
refl 184
law 3345
subst 3344 96 8 232 3346
subst 2138 2918 11 3342 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 191 3338 3354
intro 3355
imp 158 83
spec 175 8 2297
mp 3357 3358 232
mp 166 232 3359
intro 3360
dne 3361
intro 3362
gen 3363
gen 3364
mp 181 3356 3365
intro 3366
imp 237 83
spec 169 0 232
spec 168 8 3369
imp 105 83
imp 3371 247
spec 160 8 232
spec 3372 0 3373
mp 154 3374 232
mp 158 3370 3375
imp 183 105
spec 94 8 232
spec 3377 0 3378
subst 237 0 8 232 2900
mp 88 3379 3380
mp 92 232 3381
intro 3382
mp 3368 3376 3383
intro 3384
gen 3385
gen 3386
mp 177 3367 3387
intro 3388
= 225 20
imp 3390 83
all 3391
imp 3392 83
spec 152 0 232
mp 146 3394 232
= 1754 96
imp 3396 83
all 3397
imp 3398 83
spec 3397 0 232
+ 280 8
= 3401 0
= 0 96
= 0 117
refl 119
law 3405
subst 3404 119 20 232 3406
refl 20
law 3408
subst 3403 20 119 3407 3409
= 3401 112
= 0 20
refl 8
law 3413
subst 3412 8 147 232 3414
+ 54 3343
+ 96 147
+ 111 9
= 0 3418
= 3418 0
+ 96 192
+ 111 1015
= 3422 0
+ 54 97
+ 54 2238
= 3425 192
= 112 3268
spec 18 96 232
spec 3427 0 3428
refl 3424
law 3430
subst 3426 97 3343 3429 3431
+ 111 192
+ 54 112
= 3433 3434
+ 203 11
+ 8 2862
= 3436 3437
all 3438
spec 37 96 232
spec 3439 54 3440
spec 3435 0 3441
subst 3423 3424 3416 3432 3442
= 3418 112
refl 3417
law 3445
subst 3444 147 192 3335 3446
subst 3420 3421 3416 3443 3447
subst 3419 3417 3416 3448 3446
+ 712 0
+ 917 8
= 3451 0
+ 917 0
= 3453 3434
+ 1015 0
+ 54 11
= 3455 3456
all 3457
spec 26 54 232
spec 3458 96 3459
spec 3454 0 3460
subst 3452 3424 3416 3432 3461
= 3401 16
= 280 0
+ 96 54
spec 3427 54 3428
+ 111 54
= 0 3467
= 3467 0
+ 96 1
s 3470
+ 111 1
s 3472
= 3473 147
add0 96
law 3475
refl 3471
law 3477
subst 3474 3470 96 3476 3478
addS 96 1
law 3480
subst 3469 3471 224 3479 3481
refl 3465
law 3483
subst 3468 3465 224 3482 3484
subst 3464 3465 712 3466 3485
refl 225
law 3487
subst 3463 224 712 3486 3488
subst 3402 3450 3416 3462 3489
subst 3402 3416 3417 3449 3490
subst 3411 147 8 3415 3491
subst 3402 119 20 3410 3492
mp 3390 3400 3493
intro 3494
mp 3399 232 3495
intro 3496
gen 3497
mp 150 3395 3498
intro 3499
dne 3500
mp 3393 232 3501
intro 3502
= 96 97
subst 237 0 1 232 2900
= 0 3470
refl 978
law 3507
subst 3506 978 20 980 3508
subst 3504 1 0 3505 3509
subst 910 28 8 232 3510
mp 40 232 3511
intro 3512
dne 3513
mp 3393 232 3514
intro 3515
mp 146 3503 3516
intro 3517
dne 3518
mp 3393 232 3519
intro 3520
gen 3521
mp 91 232 3522
intro 3523
dne 3524
intro 3525
intro 3526
gen 3527
gen 3528
mp 170 3389 3529
intro 3530
= 11 130
imp 3532 83
all 3533
imp 3534 83
imp 178 3535
all 3536
imp 160 3537
all 3538
imp 86 83
= 11 1
imp 3541 83
all 3542
imp 3543 83
imp 3540 3544
all 3545
ind 160
spec 86 0 232
mp 86 232 3548
intro 3549
dne 3550
intro 3551
gen 3552
mp 3546 3547 3553
= 28 224
imp 3555 83
all 3556
imp 3557 83
= 11 280
imp 3559 83
all 3560
imp 3561 83
spec 137 0 232
spec 136 20 3563
= 11 111
imp 3565 83
all 3566
imp 3567 83
imp 1814 3568
spec 3569 0 232
= 1754 8
imp 3571 83
all 3572
imp 3573 83
= 1754 9
imp 3575 83
all 3576
imp 3577 83
imp 1813 3578
spec 137 20 232
spec 3579 0 3580
mp 105 3581 232
subst 3574 147 8 3415 3582
mp 3393 232 3583
intro 3584
mp 3371 3570 3585
mp 247 3564 3586
subst 3562 147 8 3415 3587
mp 3558 232 3588
intro 3589
gen 3590
mp 150 3395 3591
intro 3592
dne 3593
mp 3535 232 3594
intro 3595
= 11 224
imp 3597 83
all 3598
imp 3599 83
spec 86 9 232
subst 3600 1 0 3505 3601
mp 3535 232 3602
intro 3603
mp 146 3596 3604
intro 3605
dne 3606
intro 3607
gen 3608
intro 3609
gen 3610
mp 3539 3554 3611
mp 161 3531 3612
intro 3613
= 147 1
imp 3615 83
= 9 147
imp 3617 83
all 3618
imp 3619 83
imp 3616 3620
imp 152 3621
all 3622
imp 2218 83
= 1 147
imp 3625 83
all 3626
imp 3627 83
imp 3624 3628
ind 152
mp 2218 232 2224
intro 3631
dne 3632
intro 3633
mp 3629 3630 3634
= 147 147
spec 3618 0 232
refl 147
law 3638
mp 3636 3637 3639
intro 3640
intro 3641
intro 3642
gen 3643
mp 3623 3635 3644
mp 153 3614 3645
intro 3646
nz 0
law 3648
+ 8 147
= 3650 1143
+ 0 9
= 3652 2
= 9 1
imp 3653 3654
+ 0 130
= 3656 16
= 130 8
imp 3657 3658
all 3659
spec 49 147 232
spec 3660 1 3661
spec 3655 8 3662
= 2353 0
+ 130 8
= 3665 0
= 0 978
refl 1143
law 3668
subst 3667 1143 8 1145 3669
subst 3666 8 1143 3670 232
+ 54 16
= 0 3665
+ 765 8
= 3674 0
= 2104 192
= 28 45
spec 18 8 232
spec 3677 0 3678
refl 3456
law 3680
subst 3676 11 16 3679 3681
+ 765 0
+ 54 28
= 3683 3684
spec 3458 8 3459
spec 3685 0 3686
subst 3675 3456 3672 3682 3687
= 3665 16
spec 3677 54 3678
+ 20 54
= 0 3691
= 3691 0
s 978
= 3694 147
refl 3324
law 3696
subst 3695 1143 8 1145 3697
addS 8 1
law 3699
subst 3693 3324 9 3698 3700
refl 3320
law 3702
subst 3692 3320 9 3701 3703
subst 743 3320 1015 3690 3704
refl 10
law 3706
subst 3689 9 1015 3705 3707
subst 3666 3455 3672 3688 3708
subst 3673 10 3672 3709 3707
+ 8 192
+ 20 1015
= 3712 0
+ 20 192
= 3714 3684
+ 96 11
+ 8 97
= 3716 3717
all 3718
spec 37 8 232
spec 3719 54 3720
spec 3715 0 3721
subst 3713 3456 3672 3682 3722
= 2353 28
refl 3650
law 3725
subst 3724 147 192 3335 3726
subst 3664 3711 3672 3723 3727
subst 3664 3672 10 3710 3728
subst 3664 10 1143 3671 3729
mp 3651 3663 3730
mp 3615 3649 3731
mp 83 232 3732
intro 3733
gen 3734
mp 141 232 3735
intro 3736
dne 3737
intro 3738
gen 3739
mp 144 3647 3740
intro 3741
= 225 130
imp 3743 83
all 3744
imp 3745 83
spec 3744 0 232
+ 224 8
= 3748 147
= 0 119
refl 28
law 3751
subst 3750 28 8 232 3752
subst 3412 8 28 3753 3414
= 3748 0
+ 54 45
s 28
s 119
= 0 3758
= 3758 0
+ 45 54
+ 255 54
= 3762 0
+ 0 765
= 3711 3456
spec 37 0 232
spec 36 54 3766
spec 3765 20 3767
+ 0 3691
+ 8 3465
= 3770 11
= 97 3343
spec 18 20 232
spec 3772 54 3773
refl 3769
law 3775
subst 3771 3691 765 3774 3776
+ 255 0
= 3778 3717
spec 26 0 232
spec 25 20 3780
spec 3779 54 3781
subst 3763 3769 3764 3777 3782
subst 3763 3764 3756 3768 3783
s 45
= 0 3762
+ 45 1
s 3787
+ 255 1
s 3789
= 3790 147
add0 45
law 3792
refl 3788
law 3794
subst 3791 3787 45 3793 3795
addS 45 1
law 3797
subst 3763 3788 3785 3796 3798
refl 3761
law 3800
subst 3786 3761 3785 3799 3801
= 3758 147
spec 3772 0 3773
refl 3757
law 3805
subst 3803 28 45 3804 3806
subst 3760 3785 3761 3802 3807
subst 3760 3761 3756 3784 3808
subst 3759 3757 3756 3809 3806
+ 712 8
= 3811 0
+ 54 119
= 3813 192
refl 3684
law 3815
subst 3814 28 45 3804 3816
= 3450 3424
spec 3458 20 3459
spec 3818 0 3819
subst 3812 3684 3756 3817 3820
= 3748 16
= 0 3465
= 3465 0
= 3471 147
refl 3694
law 3826
subst 3825 978 20 980 3827
addS 20 1
law 3829
subst 3824 3694 130 3828 3830
refl 3691
law 3832
subst 3823 3691 130 3831 3833
subst 749 3691 765 3774 3834
refl 131
law 3836
subst 3822 130 765 3835 3837
subst 3755 3683 3756 3821 3838
subst 3755 3756 3757 3810 3839
subst 3749 28 8 3754 3840
mp 132 3747 3841
intro 3842
mp 3746 232 3843
intro 3844
gen 3845
mp 91 232 3846
intro 3847
dne 3848
intro 3849
gen 3850
gen 3851
mp 138 3742 3852
intro 3853
+ 203 96
+ 3855 0
= 3856 117
imp 3857 83
all 3858
imp 3859 83
+ 202 111
+ 3861 0
= 3862 3855
imp 3863 83
all 3864
imp 3865 83
+ 3855 11
= 3867 117
spec 3864 11 232
+ 3861 21
= 3870 3343
= 0 203
= 0 2880
refl 2250
law 3874
subst 3873 2250 111 232 3875
refl 111
law 3877
subst 3872 111 2250 3876 3878
= 3870 2881
= 0 2238
refl 97
law 3882
subst 3881 97 20 232 3883
subst 3403 20 97 3884 3409
= 3870 0
+ 8 298
+ 0 3887
+ 2250 97
+ 2880 2238
= 0 3890
= 3890 0
+ 8 203
+ 3893 3343
+ 20 202
+ 8 111
+ 3895 3896
= 3897 0
+ 0 298
+ 8 3899
spec 3719 0 3720
spec 35 298 3901
+ 203 3343
+ 8 3903
+ 202 3896
+ 20 3905
= 3906 28
= 3905 0
+ 0 3855
+ 8 3861
= 3910 11
+ 0 202
= 2875 3912
spec 18 203 232
spec 3913 96 3914
refl 3909
law 3916
subst 3911 3855 298 3915 3917
+ 3088 11
+ 8 3193
= 3919 3920
all 3921
spec 37 203 232
spec 3922 0 3923
spec 3244 96 3924
subst 3908 3909 3899 3918 3925
refl 3904
law 3927
subst 3907 3903 3899 3926 3928
+ 3895 0
+ 20 2875
= 3930 3931
+ 119 0
= 3933 3716
all 3934
spec 26 8 232
spec 3935 203 3936
spec 3932 3343 3937
subst 3898 3904 3900 3929 3938
subst 3898 3900 3888 3902 3939
+ 3893 97
+ 3895 2238
= 3942 3930
refl 3941
law 3944
subst 3943 97 3343 3429 3945
+ 0 2238
= 3890 3947
spec 3913 8 3914
refl 3889
law 3950
subst 3948 2250 3893 3949 3951
subst 3892 3941 3894 3946 3952
subst 3892 3894 3888 3940 3953
subst 3891 3889 3888 3954 3951
+ 298 16
+ 111 202
+ 3957 2918
= 3958 0
+ 0 3893
+ 96 3960
+ 8 3895
+ 111 3962
= 3963 0
+ 96 3893
+ 0 3965
+ 111 3895
+ 8 3967
= 3968 11
+ 111 28
+ 20 112
= 3970 3971
spec 3439 8 3440
spec 3972 203 3973
refl 3966
law 3975
subst 3969 3965 3887 3974 3976
+ 111 11
+ 8 112
= 3978 3979
spec 3439 0 3440
spec 3980 3893 3981
subst 3964 3966 3888 3977 3982
+ 203 16
+ 96 3984
+ 202 2918
+ 111 3986
= 3987 112
= 3986 0
+ 0 2250
+ 8 2880
= 3991 11
refl 3990
law 3993
subst 3992 2250 3893 3949 3994
spec 3244 8 3924
subst 3989 3990 3960 3995 3996
refl 3985
law 3998
subst 3988 3984 3960 3997 3999
+ 3957 0
+ 111 2875
= 4001 4002
+ 2250 0
= 4004 3436
all 4005
spec 26 96 232
spec 4006 203 4007
spec 4003 16 4008
subst 3959 3985 3961 4000 4009
subst 3959 3961 3888 3983 4010
+ 298 11
+ 3957 21
= 4013 4001
refl 4012
law 4015
subst 4014 11 16 3679 4016
+ 0 21
= 3870 4018
refl 3867
law 4020
subst 4019 3855 298 3915 4021
subst 3886 4012 3956 4017 4022
subst 3886 3956 3888 4011 4023
subst 3886 3888 3889 3955 4024
subst 3880 97 20 3885 4025
subst 3871 2250 111 3879 4026
mp 3868 3869 4027
intro 4028
mp 3866 232 4029
intro 4030
gen 4031
mp 100 232 4032
intro 4033
dne 4034
mp 3860 232 4035
intro 4036
gen 4037
mp 115 232 4038
intro 4039
dne 4040
intro 4041
intro 4042
gen 4043
gen 4044
gen 4045
gen 4046
mp 129 3854 4047
intro 4048
= 112 20
imp 4050 83
all 4051
imp 4052 83
= 2862 96
imp 4054 83
all 4055
imp 4056 83
= 3978 20
spec 4055 11 232
+ 203 21
= 4060 0
= 4060 16
= 0 111
= 0 2190
refl 2238
law 4065
subst 4064 2238 96 232 4066
refl 96
law 4068
subst 4063 96 2238 4067 4069
+ 0 3896
+ 2238 0
+ 2190 8
= 0 4073
= 4073 0
+ 3896 0
+ 20 203
+ 4077 8
= 4078 0
+ 8 3268
spec 35 111 3901
+ 20 2250
= 4082 28
spec 3142 0 3143
refl 3979
law 4085
subst 4083 112 3268 4084 4086
+ 4077 0
+ 20 2862
= 4088 4089
spec 3935 111 3936
spec 4090 0 4091
subst 4079 3979 4080 4087 4092
subst 4079 4080 4071 4081 4093
= 4073 16
spec 3142 8 3143
refl 4072
law 4097
subst 4095 2238 3896 4096 4098
subst 4075 4076 4071 4094 4099
subst 4074 4072 4071 4100 4098
+ 111 16
+ 203 2918
= 4103 0
+ 8 2190
= 4105 11
refl 3947
law 4107
subst 4106 2238 3896 4096 4108
spec 3245 0 3246
spec 3438 8 4110
subst 4104 3947 4071 4109 4111
= 4060 2862
refl 3978
law 4114
subst 4113 11 16 3679 4115
subst 4061 4102 4071 4112 4116
subst 4061 4071 4072 4101 4117
subst 4062 2238 96 4070 4118
subst 4061 97 20 3885 4119
mp 4058 4059 4120
intro 4121
mp 4057 232 4122
intro 4123
gen 4124
mp 100 232 4125
intro 4126
dne 4127
mp 4053 232 4128
intro 4129
gen 4130
mp 100 232 4131
intro 4132
dne 4133
intro 4134
intro 4135
gen 4136
gen 4137
gen 4138
mp 110 4049 4139
intro 4140
= 1143 0
spec 90 1 232
= 978 0
subst 4144 8 0 232 1145
mp 4142 4143 4145
intro 4146
intro 4147
gen 4148
gen 4149
mp 95 4141 4150
intro 4151
spec 84 0 232
mp 6 4153 3303
intro 4154
gen 4155
mp 87 4152 4156
intro 4157
* 184 8
= 4159 0
* 0 21
* 8 184
= 4162 0
* 0 20
+ 4164 64
* 8 96
* 8 20
+ 4166 4167
= 4168 0
+ 70 64
+ 3102 4167
= 4171 3104
spec 66 0 232
spec 65 8 4173
refl 4170
law 4175
subst 4172 64 59 4174 4176
+ 0 4167
= 4168 4178
spec 65 20 4173
refl 4165
law 4181
subst 4179 4164 70 4180 4182
subst 4169 4170 77 4177 4183
* 8 97
+ 4166 59
= 4185 4186
spec 74 0 232
spec 73 20 4188
spec 4187 8 4189
subst 4163 4165 77 4184 4190
* 184 0
* 0 184
= 4192 4193
spec 66 21 232
spec 4194 0 4195
subst 4160 4161 77 4191 4196
gen 4197
gen 4198
gen 4199
mp 81 4158 4200
intro 4201
* 20 3650
* 20 147
+ 69 4204
= 4203 4205
imp 72 4206
all 4207
* 8 2
* 8 1
+ 59 4210
= 4209 4211
ind 72
* 20 1143
= 4214 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4218 4219
* 20 1
= 0 4221
mul0 8
law 4223
refl 4210
law 4225
subst 4222 4210 1 4224 4226
refl 4217
law 4228
subst 4220 1 4210 4227 4229
= 0 4218
add0 59
law 4232
subst 4231 4217 59 4233 4229
subst 4216 4217 4211 4230 4234
= 4214 70
refl 4209
law 4237
subst 4236 2 0 1191 4238
subst 4215 59 4211 4235 4239
mp 4212 4213 4240
* 96 2353
= 4242 0
* 20 12
* 96 1872
= 4245 0
+ 68 20
* 96 21
+ 4248 96
= 4249 0
+ 71 20
* 96 20
+ 4252 3102
+ 4253 96
= 4254 0
+ 70 20
+ 69 4256
+ 3102 96
+ 4252 4258
+ 4252 0
= 4259 4260
* 96 9
= 0 4262
mulS 20 0
law 4264
refl 4204
law 4266
subst 4263 4204 4256 4265 4267
refl 4257
law 4269
subst 4261 4256 4204 4268 4270
+ 4253 0
+ 4252 3104
= 4272 4273
* 111 96
+ 4275 8
+ 4276 0
+ 4275 11
= 4277 4278
all 4279
spec 26 69 232
spec 4280 70 4281
spec 4274 20 4282
subst 4255 4257 4205 4271 4283
= 4249 3343
refl 4247
law 4286
subst 4285 68 71 232 4287
subst 4250 4251 4205 4284 4288
mulS 20 11
law 4290
subst 4246 4247 4205 4289 4291
* 96 0
= 4242 4293
addS 8 0
law 4295
refl 4203
law 4297
subst 4294 3650 12 4296 4298
subst 4243 4244 4205 4292 4299
intro 4300
gen 4301
mp 4208 4241 4302
gen 4303
gen 4304
mp 75 4202 4305
intro 4306
* 8 147
* 147 8
= 4308 4309
imp 65 4310
all 4311
* 0 1
= 4313 51
ind 65
= 4210 0
= 0 333
refl 51
law 4318
subst 4317 51 1 1003 4319
mul0 0
law 4321
subst 4316 1 51 4320 4322
mp 4314 4315 4323
* 20 9
= 4325 0
+ 59 8
+ 69 20
= 4328 0
+ 64 8
* 9 20
= 0 4331
spec 62 0 232
spec 61 8 4333
refl 4309
law 4335
subst 4332 4309 4330 4334 4336
= 4328 45
refl 4327
law 4339
subst 4338 59 64 232 4340
subst 4329 4330 4309 4337 4341
mulS 8 0
law 4343
subst 4326 4327 4309 4342 4344
intro 4345
gen 4346
mp 4312 4324 4347
gen 4348
mp 67 4307 4349
intro 4350
* 9 147
+ 4308 147
= 4352 4353
imp 61 4354
all 4355
* 147 1
+ 4313 1
= 4357 4358
ind 61
* 9 1
= 4361 0
+ 4210 1
= 0 4363
add0 4313
law 4365
refl 4358
law 4367
subst 4364 4358 4313 4366 4368
= 0 4210
refl 4313
law 4371
subst 4370 4313 1 4322 4372
subst 2081 4313 4358 4369 4373
mul0 147
law 4375
subst 4362 1 4358 4374 4376
mp 4359 4360 4377
* 130 9
= 4379 0
+ 58 9
* 130 8
+ 4382 130
= 4383 0
+ 60 9
+ 69 8
+ 4386 130
= 4387 0
+ 60 8
s 4389
+ 4386 20
s 4391
= 4392 0
+ 4327 0
s 4394
+ 4328 8
s 4396
= 4397 0
+ 4327 147
+ 4328 9
= 4400 3652
= 0 4325
refl 4308
law 4403
subst 4402 4308 4327 4344 4404
refl 4399
law 4406
subst 4401 4327 4308 4405 4407
= 0 4400
addS 4327 0
law 4410
subst 4409 4399 4395 4411 4407
subst 4398 4399 4353 4408 4412
= 4392 147
+ 4386 0
+ 4219 8
= 4415 4416
+ 4252 8
+ 4418 0
+ 4260 8
= 4419 4420
all 4421
spec 32 59 232
spec 4422 0 4423
spec 4417 8 4424
refl 4390
law 4426
subst 4414 4389 4394 4425 4427
subst 4393 4395 4353 4413 4428
addS 60 8
law 4430
subst 4388 4390 4353 4429 4431
= 4383 3656
refl 4381
law 4434
subst 4433 58 60 232 4435
subst 4384 4385 4353 4432 4436
mulS 9 0
law 4438
subst 4380 4381 4353 4437 4439
intro 4440
gen 4441
mp 4356 4378 4442
gen 4443
mp 63 4351 4444
intro 4445
* 54 147
= 4447 147
imp 56 4448
all 4449
* 54 1
= 4451 1
ind 56
mul0 54
law 4454
mp 4452 4453 4455
* 54 9
= 4457 0
+ 324 54
= 4459 0
s 875
+ 324 1
s 4462
= 4463 0
s 55
s 324
= 4466 147
refl 4465
law 4468
subst 4467 55 0 232 4469
= 4463 147
add0 55
law 4472
refl 4461
law 4474
subst 4471 875 55 4473 4475
subst 4464 4465 147 4470 4476
addS 55 1
law 4478
subst 4460 4461 147 4477 4479
mulS 54 0
law 4481
subst 4458 696 147 4480 4482
intro 4483
gen 4484
mp 4450 4456 4485
mp 57 4446 4486
intro 4487
* 1 147
= 4489 1
imp 52 4490
all 4491
* 1 1
= 4493 1
ind 52
mul0 1
law 4496
mp 4494 4495 4497
* 1 9
= 4499 0
+ 333 1
= 4501 0
add0 51
law 4503
subst 4502 51 1 232 4504
mulS 1 0
law 4506
subst 4500 508 1 4505 4507
intro 4508
gen 4509
mp 4492 4498 4510
mp 53 4488 4511
intro 4512
= 97 28
= 96 20
imp 4514 4515
= 112 11
imp 4517 2184
all 4518
spec 43 20 232
spec 4519 8 4520
spec 4516 0 4521
= 119 0
spec 17 8 3318
subst 1561 16 11 4524 232
subst 4523 45 11 4525 3804
mp 39 4522 4526
intro 4527
gen 4528
gen 4529
gen 4530
mp 50 4513 4531
intro 4532
+ 20 147
= 4534 3650
imp 4535 40
imp 41 4536
all 4537
= 1143 2
imp 4539 88
ind 41
subst 4144 2 0 1191 232
subst 183 1143 0 4542 3670
intro 4543
mp 4540 4541 4544
= 3757 12
inj 28 11
law 4547
+ 96 9
= 4549 0
subst 4550 3650 12 4296 232
= 0 4549
addS 20 0
law 4553
refl 4534
law 4555
subst 4552 4534 3757 4554 4556
subst 3760 4534 12 4551 4557
mp 4546 4548 4558
mp 39 232 4559
intro 4560
intro 4561
gen 4562
mp 4538 4545 4563
gen 4564
gen 4565
mp 44 4533 4566
intro 4567
+ 96 21
= 4569 0
= 2815 0
+ 2918 0
+ 2911 0
+ 20 97
= 4573 4574
spec 3935 20 3936
spec 4575 0 4576
= 2815 16
spec 3772 8 3773
refl 22
law 4580
subst 4578 21 2918 4579 4581
subst 4571 4572 34 4577 4582
= 0 2815
+ 184 0
+ 96 28
= 4585 4586
= 4072 3978
all 4588
spec 26 20 232
spec 4589 8 4590
spec 4587 0 4591
subst 4584 22 23 4592 4581
subst 4570 22 34 4583 4593
gen 4594
gen 4595
gen 4596
mp 38 4568 4597
intro 4598
+ 20 16
+ 119 20
= 0 4601
spec 4589 0 4590
spec 3934 8 4603
refl 29
law 4605
subst 4602 29 4600 4604 4606
= 4569 97
refl 23
law 4609
subst 4608 11 16 3679 4610
subst 4570 4600 29 4607 4611
subst 4571 23 29 4612 4592
gen 4613
gen 4614
gen 4615
mp 33 4599 4616
intro 4617
+ 21 147
+ 20 3650
= 4619 4620
imp 24 4621
all 4622
+ 11 1
+ 8 2
= 4624 4625
ind 24
+ 21 1
= 4628 0
= 21 28
= 0 1143
refl 2
law 4632
subst 4631 2 0 1191 4633
refl 11
law 4635
subst 4630 0 2 4634 4636
add0 11
law 4638
subst 4629 11 4625 4637 4639
mp 4626 4627 4640
+ 184 9
= 4642 0
s 22
s 2815
= 4645 0
s 23
s 4569
= 4648 0
+ 20 12
+ 96 1872
= 4651 97
= 0 2353
subst 4653 3650 12 4296 3726
refl 4650
law 4655
subst 4652 12 3650 4654 4656
= 0 4651
addS 20 11
law 4659
subst 4658 4650 4647 4660 4656
subst 4649 4650 4620 4657 4661
= 4645 147
refl 4644
law 4664
subst 4663 22 23 232 4665
subst 4646 4647 4620 4662 4666
addS 21 0
law 4668
subst 4643 4644 4620 4667 4669
intro 4670
gen 4671
mp 4623 4641 4672
gen 4673
gen 4674
mp 27 4618 4675
intro 4676
+ 147 8
= 3650 4678
imp 17 4679
all 4680
= 2 5
ind 17
= 0 1137
refl 5
law 4685
subst 4684 5 0 3303 4686
subst 4142 0 5 4687 1191
mp 4682 4683 4688
= 1872 0
s 16
= 0 1871
spec 14 0 232
spec 13 8 4693
refl 4678
law 4695
subst 4692 4678 4691 4694 4696
= 1872 147
refl 12
law 4699
subst 4698 11 16 232 4700
subst 4690 4691 4678 4697 4701
subst 3664 12 4678 4702 4296
intro 4703
gen 4704
mp 4681 4689 4705
gen 4706
mp 19 4677 4707
intro 4708
+ 9 147
s 3650
= 4710 4711
imp 13 4712
all 4713
+ 147 1
= 4715 3323
ind 13
+ 9 1
= 4718 0
subst 3617 0 2 4634 3639
add0 147
law 4721
subst 4719 147 3323 4720 4722
mp 4716 4717 4723
= 313 0
s 10
s 3665
= 4727 0
s 12
s 1872
= 4730 147
refl 4729
law 4732
subst 4731 12 3650 4654 4733
= 4727 147
refl 4726
law 4736
subst 4735 10 12 232 4737
subst 4728 4729 4711 4734 4738
addS 9 0
law 4740
subst 4725 4726 4711 4739 4741
intro 4742
gen 4743
mp 4714 4724 4744
gen 4745
mp 15 4709 4746
intro 4747
+ 1 147
= 4749 147
imp 6 4750
all 4751
ind 6
mp 579 4753 1151
+ 1 9
= 4755 0
s 5
s 1137
= 4758 147
refl 4757
law 4760
subst 4759 5 0 232 4761
addS 1 0
law 4763
subst 4756 4757 147 4762 4764
intro 4765
gen 4766
mp 4752 4754 4767
mp 7 4748 4768
intro 4769
gen 1191
mp 4 4770 4771"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (n2 = n1)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = (Nat.succ n1)))) → (((∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)) → (∃ n3 : Nat, ((n0 + n3) = n1))) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)))))))) :=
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
