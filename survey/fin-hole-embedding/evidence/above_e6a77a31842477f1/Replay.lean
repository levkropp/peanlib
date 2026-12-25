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
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n2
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
= 2 11
imp 9 25
= 2 19
imp 18 27
imp 28 6
imp 26 29
imp 30 6
= 2 10
imp 31 32
imp 24 33
all 34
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
s 96
+ 228 0
= 229 111
imp 230 83
all 231
imp 232 83
= 8 20
imp 233 234
= 8 130
imp 116 236
= 0 20
imp 233 238
= 0 130
imp 116 240
imp 233 83
= 0 8
hyp
spec 173 0 244
spec 172 8 245
= 229 8
imp 247 83
all 248
imp 249 83
imp 250 83
= 11 96
imp 252 83
all 253
imp 254 83
imp 251 255
spec 184 8 244
spec 256 0 257
+ 20 228
+ 259 8
s 260
+ 261 0
= 262 260
imp 263 83
all 264
imp 265 83
+ 8 130
+ 267 0
spec 143 268 244
+ 228 8
+ 270 130
+ 271 0
= 272 260
imp 273 83
all 274
imp 275 83
= 262 271
imp 277 83
all 278
imp 279 83
s 111
+ 96 281
+ 282 20
s 283
+ 284 0
+ 281 20
+ 286 228
= 285 287
imp 288 83
all 289
imp 290 83
+ 287 0
= 292 8
imp 293 83
all 294
imp 295 83
= 285 8
imp 297 83
all 298
imp 299 83
imp 296 300
imp 291 301
s 207
+ 111 303
+ 304 96
s 305
+ 306 0
= 307 20
imp 308 83
all 309
imp 310 83
= 307 8
imp 312 83
all 313
imp 314 83
imp 92 315
imp 311 316
all 317
+ 131 9
s 268
spec 109 320 244
spec 318 319 321
spec 302 268 322
+ 320 1
= 324 319
spec 278 1 244
+ 261 1
= 327 0
* 54 8
* 54 20
* 1 96
s 54
+ 331 332
+ 330 333
+ 329 334
+ 55 335
= 0 271
= 271 0
* 1 8
+ 331 54
+ 330 340
+ 339 341
+ 55 342
+ 199 340
+ 329 344
+ 51 345
+ 343 346
+ 342 345
= 348 335
+ 54 1
= 350 54
* 54 96
* 1 111
+ 353 54
+ 352 354
+ 199 355
+ 331 354
+ 330 357
+ 356 358
+ 353 332
+ 352 360
+ 330 361
= 359 362
+ 55 356
+ 51 358
+ 364 365
+ 55 362
= 366 367
imp 363 368
imp 351 369
* 54 111
* 1 207
+ 372 54
+ 371 373
+ 331 374
+ 353 373
+ 352 376
+ 375 377
= 378 8
+ 55 375
+ 51 377
+ 380 381
+ 55 8
= 382 383
imp 379 384
imp 351 385
all 386
= 350 20
* 54 207
* 1 206
+ 390 54
+ 389 391
+ 353 392
+ 372 391
+ 371 394
+ 393 395
= 396 8
+ 55 393
+ 51 395
+ 398 399
= 400 217
imp 397 401
imp 388 402
all 403
all 404
* 54 206
v n7
* 1 407
+ 408 54
+ 406 409
+ 372 410
+ 411 96
= 412 8
+ 55 411
+ 51 96
+ 414 415
= 416 217
imp 413 417
imp 388 418
all 419
all 420
all 421
+ 55 111
+ 423 415
= 424 217
imp 211 425
imp 388 426
all 427
all 428
all 429
all 430
+ 54 207
= 432 20
+ 423 215
= 434 217
imp 211 435
imp 433 436
all 437
all 438
all 439
all 440
all 441
spec 226 54 244
spec 442 1 443
spec 431 342 444
spec 422 345 445
spec 405 54 446
spec 387 335 447
spec 370 0 448
spec 3 54 244
mp 351 449 450
+ 341 344
= 452 334
+ 1 54
= 454 54
+ 355 357
= 456 361
+ 51 355
+ 55 357
+ 458 459
+ 55 361
= 460 461
imp 457 462
imp 455 463
+ 374 376
= 465 8
+ 51 374
+ 55 376
+ 467 468
= 469 383
imp 466 470
imp 455 471
all 472
= 454 20
+ 392 394
= 475 8
+ 51 392
+ 55 394
+ 477 478
= 479 217
imp 476 480
imp 474 481
all 482
all 483
+ 410 96
= 485 8
+ 51 410
+ 55 96
+ 487 488
= 489 217
imp 486 490
imp 474 491
all 492
all 493
all 494
+ 51 111
+ 496 488
= 497 217
imp 211 498
imp 474 499
all 500
all 501
all 502
all 503
+ 1 207
= 505 20
+ 496 215
= 507 217
imp 211 508
imp 506 509
all 510
all 511
all 512
all 513
all 514
spec 226 1 244
spec 515 54 516
spec 504 341 517
spec 495 344 518
spec 484 54 519
spec 473 334 520
spec 464 8 521
spec 6 54 244
mp 455 522 523
+ 340 340
= 525 333
+ 354 354
= 527 360
+ 55 354
+ 51 354
+ 529 530
+ 55 360
= 531 532
imp 528 533
imp 351 534
+ 373 373
= 536 8
+ 55 373
+ 51 373
+ 538 539
= 540 383
imp 537 541
imp 351 542
all 543
+ 391 391
= 545 8
+ 55 391
+ 51 391
+ 547 548
= 549 217
imp 546 550
imp 388 551
all 552
all 553
+ 409 96
= 555 8
+ 55 409
+ 557 415
= 558 217
imp 556 559
imp 388 560
all 561
all 562
all 563
spec 431 340 444
spec 564 340 565
spec 554 54 566
spec 544 333 567
spec 535 20 568
mp 351 569 450
+ 54 54
= 571 332
+ 1 1
= 573 1
+ 51 54
+ 575 575
+ 51 332
= 576 577
imp 572 578
imp 574 579
= 571 8
+ 51 8
= 576 582
imp 581 583
imp 574 584
all 585
= 573 20
= 576 217
imp 581 588
imp 587 589
all 590
all 591
+ 54 96
= 593 8
+ 575 415
= 595 217
imp 594 596
imp 587 597
all 598
all 599
all 600
+ 496 415
= 602 217
imp 211 603
imp 587 604
all 605
all 606
all 607
all 608
spec 515 1 516
spec 609 54 610
spec 601 54 611
spec 592 1 612
spec 586 332 613
spec 580 96 614
spec 3 1 244
mp 574 615 616
= 571 0
s 350
= 619 147
refl 619
law 621
subst 620 350 54 450 622
addS 54 1
law 624
subst 618 619 332 623 625
mp 572 617 626
mp 526 570 627
mp 453 524 628
mp 349 451 629
= 9 346
= 131 343
+ 329 356
= 270 633
= 130 0
+ 633 0
= 271 636
imp 635 637
imp 634 638
= 286 8
= 228 0
= 287 11
imp 641 642
imp 640 643
all 644
+ 303 96
= 646 8
+ 646 20
= 648 11
imp 187 649
imp 647 650
all 651
all 652
spec 194 131 244
spec 653 9 654
spec 645 343 655
spec 639 346 656
= 270 0
+ 51 342
+ 331 1
+ 199 660
+ 339 661
+ 55 662
+ 659 663
+ 342 662
= 665 342
+ 353 1
+ 331 667
+ 199 668
+ 356 669
= 670 356
+ 51 356
+ 55 669
+ 672 673
= 674 364
imp 671 675
imp 455 676
+ 372 1
+ 353 678
+ 331 679
+ 375 680
= 681 8
+ 51 375
+ 55 680
+ 683 684
= 685 383
imp 682 686
imp 455 687
all 688
+ 390 1
+ 372 690
+ 353 691
+ 393 692
= 693 8
+ 51 393
+ 55 692
+ 695 696
= 697 217
imp 694 698
imp 474 699
all 700
all 701
+ 51 411
+ 703 488
= 704 217
imp 413 705
imp 474 706
all 707
all 708
all 709
spec 504 342 517
spec 710 662 711
spec 702 54 712
spec 689 342 713
spec 677 0 714
mp 455 715 523
+ 341 661
= 717 341
+ 355 668
= 719 355
+ 51 668
+ 458 721
= 722 458
imp 720 723
imp 574 724
+ 374 679
= 726 8
+ 51 679
+ 467 728
= 729 582
imp 727 730
imp 574 731
all 732
+ 392 691
= 734 8
+ 51 691
+ 477 736
= 737 217
imp 735 738
imp 587 739
all 740
all 741
+ 487 415
= 743 217
imp 486 744
imp 587 745
all 746
all 747
all 748
spec 609 341 610
spec 749 661 750
spec 742 1 751
spec 733 341 752
spec 725 8 753
mp 574 754 616
+ 340 660
= 756 340
+ 354 667
= 758 354
+ 51 667
+ 529 760
= 761 529
imp 759 762
imp 351 763
+ 373 678
= 765 8
+ 51 678
+ 538 767
= 768 383
imp 766 769
imp 351 770
all 771
+ 391 690
= 773 8
+ 51 690
+ 547 775
= 776 217
imp 774 777
imp 388 778
all 779
all 780
spec 564 660 565
spec 781 54 782
spec 772 340 783
spec 764 20 784
mp 351 785 450
+ 51 1
+ 575 787
= 788 575
imp 351 789
imp 574 790
= 350 8
= 788 582
imp 792 793
imp 574 794
all 795
= 788 217
imp 792 797
imp 587 798
all 799
all 800
spec 601 1 611
spec 801 1 802
spec 796 54 803
spec 791 96 804
mp 574 805 616
mp 351 806 450
mp 757 786 807
mp 718 755 808
mp 666 716 809
= 0 663
= 130 659
+ 339 356
= 228 813
+ 813 0
= 270 815
imp 88 816
imp 814 817
= 281 8
= 286 11
imp 187 820
imp 819 821
all 822
= 303 8
+ 303 20
= 825 11
imp 187 826
imp 824 827
all 828
all 829
spec 194 130 244
spec 830 0 831
spec 823 659 832
spec 818 663 833
+ 54 20
= 593 0
+ 339 344
+ 51 837
+ 330 660
+ 339 839
+ 51 840
+ 838 841
+ 837 840
= 843 342
+ 199 357
+ 352 667
+ 199 846
+ 845 847
= 848 356
+ 51 845
+ 51 847
+ 850 851
= 852 672
imp 849 853
imp 574 854
+ 331 376
+ 371 678
+ 331 857
+ 856 858
= 859 8
+ 51 856
+ 51 858
+ 861 862
= 863 582
imp 860 864
imp 574 865
all 866
+ 353 394
+ 389 690
+ 353 869
+ 868 870
= 871 8
+ 51 868
+ 51 870
+ 873 874
= 875 217
imp 872 876
imp 587 877
all 878
all 879
+ 390 409
+ 372 881
+ 882 96
= 883 8
+ 51 882
+ 885 415
= 886 217
imp 884 887
imp 587 888
all 889
all 890
all 891
spec 609 837 610
spec 892 840 893
spec 880 1 894
spec 867 342 895
spec 855 0 896
mp 574 897 616
+ 344 839
= 899 341
+ 357 846
= 901 355
+ 51 357
+ 51 846
+ 903 904
= 905 458
imp 902 906
imp 574 907
+ 376 857
= 909 8
+ 51 376
+ 51 857
+ 911 912
= 913 582
imp 910 914
imp 574 915
all 916
+ 394 869
= 918 8
+ 51 394
+ 51 869
+ 920 921
= 922 217
imp 919 923
imp 587 924
all 925
all 926
+ 881 96
= 928 8
+ 51 881
+ 930 415
= 931 217
imp 929 932
imp 587 933
all 934
all 935
all 936
spec 609 344 610
spec 937 839 938
spec 927 1 939
spec 917 341 940
spec 908 8 941
mp 574 942 616
+ 55 667
+ 530 944
= 945 529
imp 759 946
imp 455 947
+ 55 678
+ 539 949
= 950 383
imp 766 951
imp 455 952
all 953
+ 55 690
+ 548 955
= 956 217
imp 774 957
imp 474 958
all 959
all 960
+ 51 409
+ 962 488
= 963 217
imp 556 964
imp 474 965
all 966
all 967
all 968
spec 504 340 517
spec 969 660 970
spec 961 54 971
spec 954 340 972
spec 948 20 973
mp 455 974 523
mp 757 975 807
mp 900 943 976
mp 844 898 977
= 20 841
= 54 838
+ 339 845
= 54 981
= 96 0
+ 981 0
= 593 984
imp 983 985
imp 982 986
= 54 8
= 111 0
+ 54 111
= 990 11
imp 989 991
imp 988 992
all 993
= 835 11
imp 187 995
imp 988 996
all 997
all 998
spec 194 54 244
spec 999 20 1000
spec 994 838 1001
spec 987 841 1002
= 54 837
= 54 0
+ 339 0
= 54 1006
imp 1005 1007
spec 204 0 244
spec 203 54 1009
spec 1008 837 1010
= 54 344
= 54 200
imp 1005 1013
+ 331 0
= 8 1015
imp 88 1016
all 1017
spec 204 8 244
spec 1018 54 1019
spec 1014 344 1020
= 54 340
= 54 1015
imp 1005 1023
+ 353 0
= 8 1025
imp 88 1026
all 1027
spec 204 20 244
spec 1028 54 1029
spec 1024 340 1030
= 54 54
= 54 1025
imp 1005 1033
+ 372 0
= 8 1035
imp 88 1036
all 1037
spec 204 96 244
spec 1038 54 1039
spec 1034 54 1040
refl 54
law 1042
mp 1032 1041 1043
mp 1022 1031 1044
mp 1012 1021 1045
mp 1004 1011 1046
mp 980 1003 1047
+ 339 847
= 0 1049
= 1049 0
+ 1 20
spec 6 20 244
+ 1 840
+ 1 847
= 1055 5
= 847 0
+ 1 839
+ 1 846
= 1059 5
= 846 0
+ 20 1
add0 20
law 1063
+ 20 660
+ 96 667
= 1066 97
= 667 0
add0 1
law 1069
= 667 2
spec 52 96 244
refl 660
law 1073
subst 1071 331 1 1072 1074
subst 1068 573 1 1070 1075
refl 1065
law 1077
subst 1067 660 1 1076 1078
+ 0 667
= 846 1080
spec 56 20 244
refl 839
law 1083
subst 1081 330 20 1082 1084
subst 1061 1065 1062 1079 1085
subst 1061 1062 20 1064 1086
refl 1058
law 1088
subst 1060 839 20 1087 1089
+ 0 846
= 847 1091
spec 52 8 244
refl 840
law 1094
subst 1092 339 1 1093 1095
subst 1057 1058 1052 1090 1096
subst 1057 1052 20 1053 1097
refl 1054
law 1099
subst 1056 840 20 1098 1100
+ 0 847
= 1049 1102
spec 52 0 244
refl 841
law 1105
subst 1103 51 1 1104 1106
subst 1051 1054 1052 1101 1107
subst 1051 1052 20 1053 1108
subst 1050 841 20 1109 1106
mp 979 1048 1110
subst 836 842 659 978 1111
spec 197 20 244
subst 641 835 659 1112 1113
mp 812 834 1114
+ 329 669
= 0 1116
= 1116 0
add0 0
law 1119
+ 0 662
+ 8 669
= 1122 11
= 669 0
+ 1 661
+ 1 668
= 1126 5
= 668 0
+ 1 660
+ 1 667
= 1130 5
refl 1129
law 1132
subst 1131 660 1 1076 1133
= 668 1080
spec 52 20 244
refl 661
law 1137
subst 1135 199 1 1136 1138
subst 1128 1129 573 1134 1139
subst 1128 573 1 1070 1140
refl 1125
law 1142
subst 1127 661 1 1141 1143
+ 0 668
= 669 1145
refl 662
law 1147
subst 1146 339 1 1093 1148
subst 1124 1125 573 1144 1149
subst 1124 573 1 1070 1150
refl 1121
law 1152
subst 1123 662 1 1151 1153
+ 0 669
= 1116 1155
spec 56 0 244
refl 663
law 1158
subst 1156 55 0 1157 1159
subst 1118 1121 2 1154 1160
subst 1118 2 0 1120 1161
subst 1117 663 0 1162 1159
mp 811 1115 1163
subst 658 664 343 810 1164
mp 632 657 1165
+ 54 8
= 835 0
+ 329 661
+ 51 1169
+ 838 1170
+ 837 1169
= 1172 345
+ 330 668
+ 845 1174
= 1175 358
+ 51 1174
+ 850 1177
= 1178 365
imp 1176 1179
imp 574 1180
+ 352 679
+ 856 1182
= 1183 8
+ 51 1182
+ 861 1185
= 1186 582
imp 1184 1187
imp 574 1188
all 1189
+ 371 691
+ 868 1191
= 1192 8
+ 51 1191
+ 873 1194
= 1195 217
imp 1193 1196
imp 587 1197
all 1198
all 1199
spec 892 1169 893
spec 1200 1 1201
spec 1190 345 1202
spec 1181 0 1203
mp 574 1204 616
+ 344 661
= 1206 344
+ 357 668
= 1208 357
+ 55 668
+ 903 1210
= 1211 459
imp 1209 1212
imp 455 1213
+ 376 679
= 1215 8
+ 55 679
+ 911 1217
= 1218 383
imp 1216 1219
imp 455 1220
all 1221
+ 394 691
= 1223 8
+ 55 691
+ 920 1225
= 1226 217
imp 1224 1227
imp 474 1228
all 1229
all 1230
+ 930 488
= 1232 217
imp 929 1233
imp 474 1234
all 1235
all 1236
all 1237
spec 504 344 517
spec 1238 661 1239
spec 1231 54 1240
spec 1222 344 1241
spec 1214 8 1242
mp 455 1243 523
+ 530 760
= 1245 530
imp 759 1246
imp 574 1247
+ 539 767
= 1249 582
imp 766 1250
imp 574 1251
all 1252
+ 548 775
= 1254 217
imp 774 1255
imp 587 1256
all 1257
all 1258
+ 962 415
= 1260 217
imp 556 1261
imp 587 1262
all 1263
all 1264
all 1265
spec 609 340 610
spec 1266 660 1267
spec 1259 1 1268
spec 1253 340 1269
spec 1248 20 1270
mp 574 1271 616
mp 757 1272 807
mp 1207 1244 1273
mp 1173 1205 1274
= 8 1170
= 835 984
imp 187 1277
imp 982 1278
= 593 11
imp 983 1280
imp 988 1281
all 1282
spec 999 8 1000
spec 1283 838 1284
spec 1279 1170 1285
mp 980 1286 1047
+ 339 1174
= 0 1288
= 1288 0
+ 1 8
spec 6 8 244
+ 1 1169
+ 1 1174
= 1294 5
= 1174 0
+ 8 1
add0 8
law 1298
+ 8 661
+ 20 668
= 1301 28
refl 1300
law 1303
subst 1302 661 1 1141 1304
= 1174 1145
spec 56 8 244
refl 1169
law 1308
subst 1306 329 8 1307 1309
subst 1296 1300 1297 1305 1310
subst 1296 1297 8 1299 1311
refl 1293
law 1313
subst 1295 1169 8 1312 1314
+ 0 1174
= 1288 1316
refl 1170
law 1318
subst 1317 51 1 1104 1319
subst 1290 1293 1291 1315 1320
subst 1290 1291 8 1292 1321
subst 1289 1170 8 1322 1319
mp 1276 1287 1323
subst 1168 1171 346 1275 1324
spec 197 8 244
subst 635 1167 346 1325 1326
mp 631 1166 1327
subst 338 347 336 630 1328
refl 319
law 1330
subst 337 319 336 1329 1331
+ 51 662
+ 336 1333
+ 335 662
= 1335 335
+ 362 669
= 1337 362
+ 51 669
+ 367 1339
= 1340 367
imp 1338 1341
imp 351 1342
+ 372 332
+ 371 1344
+ 352 1345
+ 1346 680
= 1347 8
+ 55 1346
+ 51 680
+ 1349 1350
= 1351 383
imp 1348 1352
imp 351 1353
all 1354
+ 390 332
+ 389 1356
+ 371 1357
+ 1358 692
= 1359 8
+ 55 1358
+ 51 692
+ 1361 1362
= 1363 217
imp 1360 1364
imp 388 1365
all 1366
all 1367
+ 408 332
+ 406 1369
+ 389 1370
+ 1371 96
= 1372 8
+ 55 1371
+ 1374 415
= 1375 217
imp 1373 1376
imp 388 1377
all 1378
all 1379
all 1380
spec 431 335 444
spec 1381 662 1382
spec 1368 54 1383
spec 1355 335 1384
spec 1343 0 1385
mp 351 1386 450
+ 334 661
= 1388 334
+ 361 668
= 1390 361
+ 461 721
= 1392 461
imp 1391 1393
imp 351 1394
+ 1345 679
= 1396 8
+ 55 1345
+ 1398 728
= 1399 383
imp 1397 1400
imp 351 1401
all 1402
+ 1357 691
= 1404 8
+ 55 1357
+ 1406 736
= 1407 217
imp 1405 1408
imp 388 1409
all 1410
all 1411
+ 1370 96
= 1413 8
+ 55 1370
+ 1415 415
= 1416 217
imp 1414 1417
imp 388 1418
all 1419
all 1420
all 1421
spec 431 334 444
spec 1422 661 1423
spec 1412 54 1424
spec 1403 334 1425
spec 1395 8 1426
mp 351 1427 450
+ 333 660
= 1429 333
+ 360 667
= 1431 360
+ 532 760
= 1433 532
imp 1432 1434
imp 351 1435
+ 1344 678
= 1437 8
+ 55 1344
+ 1439 767
= 1440 383
imp 1438 1441
imp 351 1442
all 1443
+ 1356 690
= 1445 8
+ 55 1356
+ 1447 775
= 1448 217
imp 1446 1449
imp 388 1450
all 1451
all 1452
+ 1369 96
= 1454 8
+ 55 1369
+ 1456 415
= 1457 217
imp 1455 1458
imp 388 1459
all 1460
all 1461
all 1462
spec 431 333 444
spec 1463 660 1464
spec 1453 54 1465
spec 1444 333 1466
spec 1436 20 1467
mp 351 1468 450
+ 332 1
= 1470 332
+ 577 787
= 1472 577
imp 1471 1473
imp 574 1474
= 1470 8
= 1472 582
imp 1476 1477
imp 574 1478
all 1479
= 1472 217
imp 1476 1481
imp 587 1482
all 1483
all 1484
+ 332 96
= 1486 8
+ 577 415
= 1488 217
imp 1487 1489
imp 587 1490
all 1491
all 1492
all 1493
spec 609 332 610
spec 1494 1 1495
spec 1485 1 1496
spec 1480 332 1497
spec 1475 96 1498
mp 574 1499 616
spec 3 332 244
mp 1471 1500 1501
mp 1430 1469 1502
mp 1389 1428 1503
mp 1336 1387 1504
= 1 1333
= 320 336
+ 329 362
= 261 1508
= 1 0
+ 1508 0
= 327 1511
imp 1510 1512
imp 1509 1513
= 284 8
+ 284 1
= 1516 11
imp 1510 1517
imp 1515 1518
all 1519
= 306 8
+ 306 20
= 1522 11
imp 187 1523
imp 1521 1524
all 1525
all 1526
spec 194 320 244
spec 1527 1 1528
spec 1520 336 1529
spec 1514 1333 1530
= 261 0
+ 54 268
+ 54 260
= 1534 0
+ 329 341
+ 55 1536
+ 838 1537
+ 837 1536
= 1539 335
+ 330 355
+ 845 1541
= 1542 362
+ 55 1541
+ 850 1544
= 1545 367
imp 1543 1546
imp 455 1547
+ 352 374
+ 856 1549
= 1550 8
+ 55 1549
+ 861 1552
= 1553 383
imp 1551 1554
imp 455 1555
all 1556
+ 371 392
+ 868 1558
= 1559 8
+ 55 1558
+ 873 1561
= 1562 217
imp 1560 1563
imp 474 1564
all 1565
all 1566
+ 885 488
= 1568 217
imp 884 1569
imp 474 1570
all 1571
all 1572
all 1573
spec 504 837 517
spec 1574 1536 1575
spec 1567 54 1576
spec 1557 335 1577
spec 1548 0 1578
mp 455 1579 523
+ 344 341
= 1581 334
+ 357 355
= 1583 361
+ 55 355
+ 903 1585
= 1586 461
imp 1584 1587
imp 455 1588
+ 376 374
= 1590 8
+ 55 374
+ 911 1592
= 1593 383
imp 1591 1594
imp 455 1595
all 1596
+ 394 392
= 1598 8
+ 55 392
+ 920 1600
= 1601 217
imp 1599 1602
imp 474 1603
all 1604
all 1605
spec 1238 341 1239
spec 1606 54 1607
spec 1597 334 1608
spec 1589 8 1609
mp 455 1610 523
+ 530 529
= 1612 532
imp 528 1613
imp 455 1614
+ 539 538
= 1616 383
imp 537 1617
imp 455 1618
all 1619
+ 548 547
= 1621 217
imp 546 1622
imp 474 1623
all 1624
all 1625
spec 969 340 970
spec 1626 54 1627
spec 1620 333 1628
spec 1615 20 1629
mp 455 1630 523
mp 526 1631 627
mp 1582 1611 1632
mp 1540 1580 1633
= 268 1537
= 260 0
= 1534 984
imp 1636 1637
imp 982 1638
= 283 0
+ 54 283
= 1641 11
imp 1640 1642
imp 988 1643
all 1644
spec 999 268 1000
spec 1645 838 1646
spec 1639 1537 1647
mp 980 1648 1047
+ 51 1536
+ 1650 663
+ 1536 662
= 1652 1536
+ 1541 669
= 1654 1541
+ 51 1541
+ 1656 673
= 1657 1544
imp 1655 1658
imp 455 1659
+ 1549 680
= 1661 8
+ 51 1549
+ 1663 684
= 1664 383
imp 1662 1665
imp 455 1666
all 1667
+ 1558 692
= 1669 8
+ 51 1558
+ 1671 696
= 1672 217
imp 1670 1673
imp 474 1674
all 1675
all 1676
+ 389 410
+ 1678 96
= 1679 8
+ 51 1678
+ 1681 488
= 1682 217
imp 1680 1683
imp 474 1684
all 1685
all 1686
all 1687
spec 504 1536 517
spec 1688 662 1689
spec 1677 54 1690
spec 1668 1536 1691
spec 1660 0 1692
mp 455 1693 523
+ 1585 721
= 1695 1585
imp 720 1696
imp 351 1697
+ 1592 728
= 1699 383
imp 727 1700
imp 351 1701
all 1702
+ 1600 736
= 1704 217
imp 735 1705
imp 388 1706
all 1707
all 1708
+ 55 410
+ 1710 415
= 1711 217
imp 486 1712
imp 388 1713
all 1714
all 1715
all 1716
spec 431 341 444
spec 1717 661 1718
spec 1709 54 1719
spec 1703 341 1720
spec 1698 8 1721
mp 351 1722 450
mp 718 1723 808
mp 1653 1694 1724
= 267 1650
+ 339 1541
= 259 1727
+ 1727 0
= 260 1729
imp 88 1730
imp 1728 1731
= 282 8
= 283 11
imp 187 1734
imp 1733 1735
all 1736
= 304 8
+ 304 20
= 1739 11
imp 187 1740
imp 1738 1741
all 1742
all 1743
spec 194 267 244
spec 1744 0 1745
spec 1737 1650 1746
spec 1732 663 1747
= 259 0
+ 1170 659
+ 1169 342
= 1751 1536
+ 1174 356
= 1753 1541
+ 1177 672
= 1755 1656
imp 1754 1756
imp 574 1757
+ 1182 375
= 1759 8
+ 1185 683
= 1761 582
imp 1760 1762
imp 574 1763
all 1764
+ 1191 393
= 1766 8
+ 1194 695
= 1768 217
imp 1767 1769
imp 587 1770
all 1771
all 1772
+ 408 1
+ 390 1774
+ 389 1775
+ 1776 96
= 1777 8
+ 51 1776
+ 1779 415
= 1780 217
imp 1778 1781
imp 587 1782
all 1783
all 1784
all 1785
spec 609 1169 610
spec 1786 342 1787
spec 1773 1 1788
spec 1765 1536 1789
spec 1758 0 1790
mp 574 1791 616
+ 661 341
= 1793 341
+ 668 355
= 1795 355
+ 1210 458
= 1797 1585
imp 1796 1798
imp 351 1799
+ 679 374
= 1801 8
+ 1217 467
= 1803 383
imp 1802 1804
imp 351 1805
all 1806
+ 691 392
= 1808 8
+ 1225 477
= 1810 217
imp 1809 1811
imp 388 1812
all 1813
all 1814
+ 1775 96
= 1816 8
+ 55 1775
+ 1818 415
= 1819 217
imp 1817 1820
imp 388 1821
all 1822
all 1823
all 1824
spec 431 661 444
spec 1825 341 1826
spec 1815 54 1827
spec 1807 341 1828
spec 1800 8 1829
mp 351 1830 450
+ 660 340
= 1832 340
+ 667 354
= 1834 354
+ 760 529
= 1836 529
imp 1835 1837
imp 455 1838
+ 678 373
= 1840 8
+ 767 538
= 1842 383
imp 1841 1843
imp 455 1844
all 1845
+ 690 391
= 1847 8
+ 775 547
= 1849 217
imp 1848 1850
imp 474 1851
all 1852
all 1853
+ 1774 96
= 1855 8
+ 51 1774
+ 1857 488
= 1858 217
imp 1856 1859
imp 474 1860
all 1861
all 1862
all 1863
spec 504 660 517
spec 1864 340 1865
spec 1854 54 1866
spec 1846 340 1867
spec 1839 20 1868
mp 455 1869 523
+ 787 575
= 1871 575
imp 455 1872
imp 574 1873
= 454 8
= 1871 582
imp 1875 1876
imp 574 1877
all 1878
= 1871 217
imp 1875 1880
imp 587 1881
all 1882
all 1883
+ 1 96
= 1885 8
+ 787 415
= 1887 217
imp 1886 1888
imp 587 1889
all 1890
all 1891
all 1892
spec 609 1 610
spec 1893 54 1894
spec 1884 1 1895
spec 1879 54 1896
spec 1874 96 1897
mp 574 1898 616
mp 455 1899 523
mp 1833 1870 1900
mp 1794 1831 1901
mp 1752 1792 1902
= 20 1288
+ 1288 0
= 259 1905
imp 641 1906
imp 1904 1907
= 281 0
= 282 11
imp 1909 1910
imp 186 1911
all 1912
= 111 8
= 117 11
imp 187 1915
imp 1914 1916
all 1917
all 1918
spec 194 8 244
spec 1919 130 1920
spec 1913 1170 1921
spec 1908 659 1922
mp 1276 1923 1323
mp 812 1924 1114
subst 1749 1750 1650 1903 1925
mp 1726 1748 1926
mp 811 1927 1163
subst 1636 1651 1537 1725 1928
mp 1635 1649 1929
subst 1535 1538 336 1634 1930
spec 197 268 244
subst 1532 1533 336 1931 1932
mp 1507 1531 1933
= 1 662
= 1 1006
imp 1510 1936
spec 203 1 1009
spec 1937 662 1938
= 1 661
= 1 200
imp 1510 1941
spec 1018 1 1019
spec 1942 661 1943
= 1 660
= 1 1015
imp 1510 1946
spec 1028 1 1029
spec 1947 660 1948
= 1 1
= 1 1025
imp 1510 1951
spec 1038 1 1039
spec 1952 1 1953
refl 1
law 1955
mp 1950 1954 1956
mp 1945 1949 1957
mp 1940 1944 1958
mp 1935 1939 1959
mp 1506 1934 1960
subst 328 1334 336 1505 1961
subst 328 336 319 1332 1962
mp 325 326 1963
intro 1964
mp 280 323 1965
+ 270 0
= 1967 259
imp 1968 83
all 1969
imp 1970 83
+ 286 0
= 1972 282
imp 1973 83
all 1974
imp 1975 83
+ 282 8
= 292 1977
imp 1978 83
all 1979
imp 1980 83
imp 250 1981
imp 1976 1982
+ 646 0
= 1984 304
imp 1985 83
all 1986
imp 1987 83
+ 648 0
+ 304 8
= 1989 1990
imp 1991 83
all 1992
imp 1993 83
imp 92 1994
imp 1988 1995
all 1996
s 206
+ 1998 111
+ 1999 0
= 2000 96
imp 2001 83
all 2002
imp 2003 83
+ 1999 20
+ 2005 0
= 2006 119
imp 2007 83
all 2008
imp 2009 83
imp 92 2010
imp 2004 2011
all 2012
all 2013
spec 128 131 244
spec 2014 267 2015
spec 1997 9 2016
spec 1983 0 2017
= 11 228
imp 2019 83
all 2020
imp 2021 83
= 229 20
imp 2023 83
all 2024
imp 2025 83
+ 281 0
= 2027 96
imp 2028 83
all 2029
imp 2030 83
= 1972 119
imp 2032 83
all 2033
imp 2034 83
imp 92 2035
imp 2031 2036
+ 303 0
= 2038 111
imp 2039 83
all 2040
imp 2041 83
+ 825 0
+ 111 8
= 2043 2044
imp 2045 83
all 2046
imp 2047 83
imp 92 2048
imp 2042 2049
all 2050
+ 1998 0
= 2052 96
imp 2053 83
all 2054
imp 2055 83
+ 1998 20
+ 2057 0
= 2058 119
imp 2059 83
all 2060
imp 2061 83
imp 92 2062
imp 2056 2063
all 2064
all 2065
spec 128 130 244
spec 2066 8 2067
spec 2051 0 2068
spec 2037 130 2069
= 130 8
= 2027 8
imp 2072 83
all 2073
imp 2074 83
imp 641 2075
spec 94 130 244
spec 2076 8 2077
refl 8
law 2079
subst 238 8 130 244 2080
mp 2071 2078 2081
mp 2026 2070 2082
spec 94 0 244
spec 93 130 2084
mp 240 2085 244
mp 2022 2083 2086
mp 1971 2018 2087
mp 166 2088 244
mp 276 1966 2089
mp 266 269 2090
intro 2091
mp 182 258 2092
mp 158 246 2093
imp 178 83
spec 184 0 244
spec 183 8 2096
+ 270 20
s 2098
+ 2099 0
= 2100 2098
imp 2101 83
all 2102
imp 2103 83
+ 131 8
spec 143 2105 244
+ 259 9
+ 2107 0
= 2108 2098
imp 2109 83
all 2110
imp 2111 83
= 2100 2107
imp 2113 83
all 2114
imp 2115 83
+ 286 96
s 2117
+ 2118 0
+ 282 130
= 2119 2120
imp 2121 83
all 2122
imp 2123 83
+ 2120 0
= 2125 8
imp 2126 83
all 2127
imp 2128 83
= 2119 8
imp 2130 83
all 2131
imp 2132 83
imp 2129 2133
imp 2124 2134
+ 646 111
s 2136
+ 2137 0
= 2138 20
imp 2139 83
all 2140
imp 2141 83
= 2138 8
imp 2143 83
all 2144
imp 2145 83
imp 92 2146
imp 2142 2147
all 2148
+ 267 147
s 2105
spec 109 2151 244
spec 2149 2150 2152
spec 2135 2105 2153
+ 2151 1
= 2155 2150
spec 2114 1 244
+ 2099 1
= 2158 0
= 0 2107
= 2107 0
+ 55 837
+ 1650 2162
+ 1536 837
= 2164 335
+ 1541 845
= 2166 362
+ 55 845
+ 1656 2168
= 2169 367
imp 2167 2170
imp 455 2171
+ 1549 856
= 2173 8
+ 55 856
+ 1663 2175
= 2176 383
imp 2174 2177
imp 455 2178
all 2179
+ 1558 868
= 2181 8
+ 55 868
+ 1671 2183
= 2184 217
imp 2182 2185
imp 474 2186
all 2187
all 2188
spec 1688 837 1689
spec 2189 54 2190
spec 2180 335 2191
spec 2172 0 2192
mp 455 2193 523
+ 1585 903
= 2195 461
imp 457 2196
imp 351 2197
+ 1592 911
= 2199 383
imp 466 2200
imp 351 2201
all 2202
+ 1600 920
= 2204 217
imp 476 2205
imp 388 2206
all 2207
all 2208
spec 1717 344 1718
spec 2209 54 2210
spec 2203 334 2211
spec 2198 8 2212
mp 351 2213 450
mp 453 2214 628
mp 2165 2194 2215
= 147 2162
= 9 0
= 2107 1729
imp 2218 2219
imp 1728 2220
= 2120 11
imp 635 2222
imp 1733 2223
all 2224
spec 1744 147 1745
spec 2225 1650 2226
spec 2221 2162 2227
mp 1726 2228 1926
= 1167 0
+ 838 663
+ 837 662
= 2232 837
+ 845 669
= 2234 845
+ 850 673
= 2236 2168
imp 2235 2237
imp 455 2238
+ 856 680
= 2240 8
+ 861 684
= 2242 383
imp 2241 2243
imp 455 2244
all 2245
+ 868 692
= 2247 8
+ 873 696
= 2249 217
imp 2248 2250
imp 474 2251
all 2252
all 2253
spec 1574 662 1575
spec 2254 54 2255
spec 2246 837 2256
spec 2239 0 2257
mp 455 2258 523
+ 903 721
= 2260 903
imp 1209 2261
imp 574 2262
+ 911 728
= 2264 582
imp 1216 2265
imp 574 2266
all 2267
+ 920 736
= 2269 217
imp 1224 2270
imp 587 2271
all 2272
all 2273
spec 937 661 938
spec 2274 1 2275
spec 2268 344 2276
spec 2263 8 2277
mp 574 2278 616
mp 1207 2279 1273
mp 2233 2259 2280
= 1167 984
imp 88 2282
imp 982 2283
spec 999 0 1000
spec 998 838 2285
spec 2284 663 2286
mp 980 2287 1047
mp 811 2288 1163
subst 2230 2231 2162 2281 2289
spec 197 0 244
subst 2218 196 2162 2290 2291
mp 2217 2229 2292
subst 2161 2163 336 2216 2293
refl 2150
law 2295
subst 2160 2150 336 2294 2296
= 2151 336
= 2099 1508
= 2158 1511
imp 1510 2300
imp 2299 2301
= 2118 8
+ 2118 1
= 2304 11
imp 1510 2305
imp 2303 2306
all 2307
= 2137 8
+ 2137 20
= 2310 11
imp 187 2311
imp 2309 2312
all 2313
all 2314
spec 194 2151 244
spec 2315 1 2316
spec 2308 336 2317
spec 2302 1333 2318
= 2099 0
+ 54 2105
+ 54 2098
= 2322 0
= 2105 1537
= 2098 0
= 2322 984
imp 2325 2326
imp 982 2327
= 2117 0
+ 54 2117
= 2330 11
imp 2329 2331
imp 988 2332
all 2333
spec 999 2105 1000
spec 2334 838 2335
spec 2328 1537 2336
mp 980 2337 1047
+ 343 1170
+ 342 1169
= 2340 1536
+ 356 1174
= 2342 1541
+ 364 1177
= 2344 1544
imp 2343 2345
imp 351 2346
+ 375 1182
= 2348 8
+ 380 1185
= 2350 383
imp 2349 2351
imp 351 2352
all 2353
+ 393 1191
= 2355 8
+ 398 1194
= 2357 217
imp 2356 2358
imp 388 2359
all 2360
all 2361
spec 422 1169 445
spec 2362 54 2363
spec 2354 1536 2364
spec 2347 0 2365
mp 351 2366 450
+ 458 1210
= 2368 1585
imp 720 2369
imp 455 2370
+ 467 1217
= 2372 383
imp 727 2373
imp 455 2374
all 2375
+ 477 1225
= 2377 217
imp 735 2378
imp 474 2379
all 2380
all 2381
spec 495 661 518
spec 2382 54 2383
spec 2376 341 2384
spec 2371 8 2385
mp 455 2386 523
mp 718 2387 808
mp 2341 2367 2388
= 2098 636
imp 187 2390
imp 634 2391
= 2117 11
imp 983 2393
imp 640 2394
all 2395
spec 653 8 654
spec 2396 343 2397
spec 2392 1170 2398
mp 632 2399 1165
mp 1276 2400 1323
subst 2325 2339 1537 2389 2401
mp 2324 2338 2402
subst 2323 1538 336 1634 2403
spec 197 2105 244
subst 2320 2321 336 2404 2405
mp 2298 2319 2406
mp 1506 2407 1960
subst 2159 1334 336 1505 2408
subst 2159 336 2150 2297 2409
mp 2156 2157 2410
intro 2411
mp 2116 2154 2412
+ 259 0
= 2414 270
imp 2415 83
all 2416
imp 2417 83
+ 282 0
= 2419 286
imp 2420 83
all 2421
imp 2422 83
+ 286 8
= 2125 2424
imp 2425 83
all 2426
imp 2427 83
imp 166 2428
imp 2423 2429
+ 304 0
= 2431 646
imp 2432 83
all 2433
imp 2434 83
+ 1739 0
+ 646 8
= 2436 2437
imp 2438 83
all 2439
imp 2440 83
imp 92 2441
imp 2435 2442
all 2443
+ 207 1998
+ 2445 0
= 2446 96
imp 2447 83
all 2448
imp 2449 83
+ 2445 20
+ 2451 0
= 2452 119
imp 2453 83
all 2454
imp 2455 83
imp 92 2456
imp 2450 2457
all 2458
all 2459
spec 128 267 244
spec 2460 131 2461
spec 2444 147 2462
spec 2430 8 2463
= 28 228
imp 2465 83
all 2466
imp 2467 83
= 97 281
imp 2469 83
all 2470
imp 2471 83
+ 281 8
= 2419 2473
imp 2474 83
all 2475
imp 2476 83
imp 2075 2477
imp 2472 2478
= 112 303
imp 2480 83
all 2481
imp 2482 83
+ 303 8
= 118 2484
imp 2485 83
all 2486
imp 2487 83
imp 92 2488
imp 2483 2489
all 2490
+ 207 0
= 2492 96
imp 2493 83
all 2494
imp 2495 83
+ 207 20
+ 2497 0
= 2498 119
imp 2499 83
all 2500
imp 2501 83
imp 92 2502
imp 2496 2503
all 2504
all 2505
spec 128 8 244
spec 2506 130 2507
spec 2491 130 2508
spec 2479 0 2509
imp 187 105
spec 94 8 244
spec 2511 130 2512
mp 236 2513 244
mp 2468 2510 2514
spec 2076 0 2077
refl 0
law 2517
subst 243 0 130 244 2518
mp 635 2516 2519
mp 250 2515 2520
mp 2418 2464 2521
mp 178 2522 244
mp 2112 2413 2523
mp 2104 2106 2524
intro 2525
mp 2095 2097 2526
mp 92 2094 2527
intro 2528
imp 2075 83
= 11 111
imp 2531 83
all 2532
imp 2533 83
imp 2530 2534
spec 184 20 244
spec 2535 96 2536
+ 96 111
s 2538
+ 2539 0
= 2540 2538
imp 2541 83
all 2542
imp 2543 83
+ 20 96
spec 143 2545 244
+ 111 228
+ 2547 0
= 2548 2538
imp 2549 83
all 2550
imp 2551 83
= 2540 2547
imp 2553 83
all 2554
imp 2555 83
+ 111 207
s 2557
+ 2558 0
+ 207 281
= 2559 2560
imp 2561 83
all 2562
imp 2563 83
+ 2560 0
= 2565 8
imp 2566 83
all 2567
imp 2568 83
= 2559 8
imp 2570 83
all 2571
imp 2572 83
imp 2569 2573
imp 2564 2574
+ 207 206
s 2576
+ 2577 0
= 2578 20
imp 2579 83
all 2580
imp 2581 83
= 2578 8
imp 2583 83
all 2584
imp 2585 83
imp 92 2586
imp 2582 2587
all 2588
+ 96 130
s 2545
spec 109 2591 244
spec 2589 2590 2592
spec 2575 2545 2593
+ 2591 1
= 2595 2590
spec 2554 1 244
+ 2539 1
= 2598 0
+ 352 54
+ 330 2600
+ 339 2601
+ 51 2602
= 0 2547
= 2547 0
+ 352 1
+ 199 2606
+ 339 2607
+ 51 2608
+ 2609 659
+ 2608 342
= 2611 2602
+ 371 1
+ 331 2613
+ 199 2614
+ 2615 356
+ 371 54
+ 352 2617
+ 199 2618
= 2616 2619
+ 51 2615
+ 2621 672
+ 51 2619
= 2622 2623
imp 2620 2624
imp 574 2625
+ 389 1
+ 353 2627
+ 331 2628
+ 2629 375
= 2630 8
+ 51 2629
+ 2632 683
= 2633 582
imp 2631 2634
imp 574 2635
all 2636
+ 406 1
+ 372 2638
+ 353 2639
+ 2640 393
= 2641 8
+ 51 2640
+ 2643 695
= 2644 217
imp 2642 2645
imp 587 2646
all 2647
all 2648
* 54 407
+ 2650 1
+ 390 2651
+ 372 2652
+ 2653 96
= 2654 8
+ 51 2653
+ 2656 415
= 2657 217
imp 2655 2658
imp 587 2659
all 2660
all 2661
all 2662
spec 609 2608 610
spec 2663 342 2664
spec 2649 1 2665
spec 2637 2602 2666
spec 2626 0 2667
mp 574 2668 616
+ 2607 341
= 2670 2601
+ 2614 355
= 2672 2618
+ 51 2614
+ 2674 458
+ 51 2618
= 2675 2676
imp 2673 2677
imp 574 2678
+ 2628 374
= 2680 8
+ 51 2628
+ 2682 467
= 2683 582
imp 2681 2684
imp 574 2685
all 2686
+ 2639 392
= 2688 8
+ 51 2639
+ 2690 477
= 2691 217
imp 2689 2692
imp 587 2693
all 2694
all 2695
+ 2652 96
= 2697 8
+ 51 2652
+ 2699 415
= 2700 217
imp 2698 2701
imp 587 2702
all 2703
all 2704
all 2705
spec 609 2607 610
spec 2706 341 2707
spec 2696 1 2708
spec 2687 2601 2709
spec 2679 8 2710
mp 574 2711 616
+ 2606 340
= 2713 2600
+ 2613 354
= 2715 2617
+ 51 2613
+ 2717 529
+ 55 2617
= 2718 2719
imp 2716 2720
imp 455 2721
+ 2627 373
= 2723 8
+ 51 2627
+ 2725 538
= 2726 383
imp 2724 2727
imp 455 2728
all 2729
+ 2638 391
= 2731 8
+ 51 2638
+ 2733 547
= 2734 217
imp 2732 2735
imp 474 2736
all 2737
all 2738
+ 2651 96
= 2740 8
+ 51 2651
+ 2742 488
= 2743 217
imp 2741 2744
imp 474 2745
all 2746
all 2747
all 2748
spec 504 2606 517
spec 2749 340 2750
spec 2739 54 2751
spec 2730 2600 2752
spec 2722 20 2753
mp 455 2754 523
+ 55 1
+ 2756 575
+ 55 54
= 2757 2758
imp 455 2759
imp 351 2760
= 2757 383
imp 1875 2762
imp 351 2763
all 2764
= 2757 217
imp 1875 2766
imp 388 2767
all 2768
all 2769
+ 2756 415
= 2771 217
imp 1886 2772
imp 388 2773
all 2774
all 2775
all 2776
spec 431 1 444
spec 2777 54 2778
spec 2770 54 2779
spec 2765 54 2780
spec 2761 96 2781
mp 351 2782 450
mp 455 2783 523
mp 2714 2755 2784
mp 2671 2712 2785
mp 2612 2669 2786
= 96 2609
+ 339 2615
= 111 2789
+ 2789 0
= 2547 2791
imp 641 2792
imp 2790 2793
= 207 8
= 2560 11
imp 1909 2796
imp 2795 2797
all 2798
= 206 8
+ 206 20
= 2801 11
imp 187 2802
imp 2800 2803
all 2804
all 2805
spec 194 96 244
spec 2806 130 2807
spec 2799 2609 2808
spec 2794 659 2809
= 0 2789
= 2789 0
spec 6 96 244
+ 1 2608
+ 1 2615
= 2815 5
= 2615 0
+ 1 2607
+ 1 2614
= 2819 5
= 2614 0
+ 1 2606
+ 1 2613
= 2823 5
= 2613 0
+ 96 1
add0 96
law 2827
= 2613 2
spec 56 96 244
refl 2606
law 2831
subst 2829 352 96 2830 2832
subst 2825 2826 96 2828 2833
refl 2822
law 2835
subst 2824 2606 96 2834 2836
+ 0 2613
= 2614 2838
refl 2607
law 2840
subst 2839 199 1 1136 2841
subst 2821 2822 1885 2837 2842
subst 2821 1885 96 2813 2843
refl 2818
law 2845
subst 2820 2607 96 2844 2846
+ 0 2614
= 2615 2848
refl 2608
law 2850
subst 2849 339 1 1093 2851
subst 2817 2818 1885 2847 2852
subst 2817 1885 96 2813 2853
refl 2814
law 2855
subst 2816 2608 96 2854 2856
+ 0 2615
= 2789 2858
refl 2609
law 2860
subst 2859 51 1 1104 2861
subst 2812 2814 1885 2857 2862
subst 2812 1885 96 2813 2863
subst 2811 2609 96 2864 2861
mp 2788 2810 2865
mp 812 2866 1114
subst 2605 2610 2603 2787 2867
refl 2590
law 2869
subst 2604 2590 2603 2868 2870
+ 2603 1333
+ 2602 662
= 2873 2602
+ 2619 669
= 2875 2619
+ 2623 1339
= 2877 2623
imp 2876 2878
imp 574 2879
+ 389 54
+ 371 2881
+ 331 2882
+ 2883 680
= 2884 8
+ 51 2883
+ 2886 1350
= 2887 582
imp 2885 2888
imp 574 2889
all 2890
+ 406 54
+ 389 2892
+ 353 2893
+ 2894 692
= 2895 8
+ 51 2894
+ 2897 1362
= 2898 217
imp 2896 2899
imp 587 2900
all 2901
all 2902
+ 2650 54
+ 406 2904
+ 372 2905
+ 2906 96
= 2907 8
+ 51 2906
+ 2909 415
= 2910 217
imp 2908 2911
imp 587 2912
all 2913
all 2914
all 2915
spec 609 2602 610
spec 2916 662 2917
spec 2903 1 2918
spec 2891 2602 2919
spec 2880 0 2920
mp 574 2921 616
+ 2601 661
= 2923 2601
+ 2618 668
= 2925 2618
+ 2676 721
= 2927 2676
imp 2926 2928
imp 574 2929
+ 2882 679
= 2931 8
+ 51 2882
+ 2933 728
= 2934 582
imp 2932 2935
imp 574 2936
all 2937
+ 2893 691
= 2939 8
+ 51 2893
+ 2941 736
= 2942 217
imp 2940 2943
imp 587 2944
all 2945
all 2946
+ 2905 96
= 2948 8
+ 51 2905
+ 2950 415
= 2951 217
imp 2949 2952
imp 587 2953
all 2954
all 2955
all 2956
spec 609 2601 610
spec 2957 661 2958
spec 2947 1 2959
spec 2938 2601 2960
spec 2930 8 2961
mp 574 2962 616
+ 2600 660
= 2964 2600
+ 2617 667
= 2966 2617
+ 2719 760
= 2968 2719
imp 2967 2969
imp 351 2970
+ 2881 678
= 2972 8
+ 55 2881
+ 2974 767
= 2975 383
imp 2973 2976
imp 351 2977
all 2978
+ 2892 690
= 2980 8
+ 55 2892
+ 2982 775
= 2983 217
imp 2981 2984
imp 388 2985
all 2986
all 2987
+ 2904 96
= 2989 8
+ 55 2904
+ 2991 415
= 2992 217
imp 2990 2993
imp 388 2994
all 2995
all 2996
all 2997
spec 431 2600 444
spec 2998 660 2999
spec 2988 54 3000
spec 2979 2600 3001
spec 2971 20 3002
mp 351 3003 450
+ 2758 787
= 3005 2758
imp 351 3006
imp 351 3007
= 3005 383
imp 792 3009
imp 351 3010
all 3011
= 3005 217
imp 792 3013
imp 388 3014
all 3015
all 3016
+ 2758 415
= 3018 217
imp 594 3019
imp 388 3020
all 3021
all 3022
all 3023
spec 431 54 444
spec 3024 1 3025
spec 3017 54 3026
spec 3012 54 3027
spec 3008 96 3028
mp 351 3029 450
mp 351 3030 450
mp 2965 3004 3031
mp 2924 2963 3032
mp 2874 2922 3033
= 2591 2603
+ 339 2619
= 2539 3036
+ 3036 0
= 2598 3038
imp 1510 3039
imp 3037 3040
= 2558 8
+ 2558 1
= 3043 11
imp 1510 3044
imp 3042 3045
all 3046
= 2577 8
+ 2577 20
= 3049 11
imp 187 3050
imp 3048 3051
all 3052
all 3053
spec 194 2591 244
spec 3054 1 3055
spec 3047 2603 3056
spec 3041 1333 3057
= 2539 0
+ 54 2545
+ 54 2538
= 3061 0
+ 330 2606
+ 339 3063
+ 51 3064
+ 838 3065
+ 837 3064
= 3067 2602
+ 352 2613
+ 199 3069
+ 845 3070
= 3071 2619
+ 51 3070
+ 850 3073
= 3074 2623
imp 3072 3075
imp 574 3076
+ 371 2627
+ 331 3078
+ 856 3079
= 3080 8
+ 51 3079
+ 861 3082
= 3083 582
imp 3081 3084
imp 574 3085
all 3086
+ 389 2638
+ 353 3088
+ 868 3089
= 3090 8
+ 51 3089
+ 873 3092
= 3093 217
imp 3091 3094
imp 587 3095
all 3096
all 3097
spec 892 3064 893
spec 3098 1 3099
spec 3087 2602 3100
spec 3077 0 3101
mp 574 3102 616
+ 344 3063
= 3104 2601
+ 357 3069
= 3106 2618
+ 51 3069
+ 903 3108
= 3109 2676
imp 3107 3110
imp 574 3111
+ 376 3078
= 3113 8
+ 51 3078
+ 911 3115
= 3116 582
imp 3114 3117
imp 574 3118
all 3119
+ 394 3088
= 3121 8
+ 51 3088
+ 920 3123
= 3124 217
imp 3122 3125
imp 587 3126
all 3127
all 3128
spec 937 3063 938
spec 3129 1 3130
spec 3120 2601 3131
spec 3112 8 3132
mp 574 3133 616
+ 340 2606
= 3135 2600
+ 354 2613
= 3137 2617
+ 55 2613
+ 530 3139
= 3140 2719
imp 3138 3141
imp 455 3142
+ 373 2627
= 3144 8
+ 55 2627
+ 539 3146
= 3147 383
imp 3145 3148
imp 455 3149
all 3150
+ 391 2638
= 3152 8
+ 55 2638
+ 548 3154
= 3155 217
imp 3153 3156
imp 474 3157
all 3158
all 3159
spec 969 2606 970
spec 3160 54 3161
spec 3151 2600 3162
spec 3143 20 3163
mp 455 3164 523
+ 575 2756
= 3166 2758
imp 351 3167
imp 455 3168
= 3166 383
imp 792 3170
imp 455 3171
all 3172
= 3166 217
imp 792 3174
imp 474 3175
all 3176
all 3177
+ 575 488
= 3179 217
imp 594 3180
imp 474 3181
all 3182
all 3183
all 3184
spec 504 54 517
spec 3185 1 3186
spec 3178 54 3187
spec 3173 54 3188
spec 3169 96 3189
mp 455 3190 523
mp 351 3191 450
mp 3136 3165 3192
mp 3105 3134 3193
mp 3068 3103 3194
= 2545 3065
= 2538 0
= 3061 984
imp 3197 3198
imp 982 3199
= 2557 0
+ 54 2557
= 3202 11
imp 3201 3203
imp 988 3204
all 3205
spec 999 2545 1000
spec 3206 838 3207
spec 3200 3065 3208
mp 980 3209 1047
+ 841 2609
+ 840 2608
= 3212 3064
+ 847 2615
= 3214 3070
+ 851 2621
= 3216 3073
imp 3215 3217
imp 574 3218
+ 858 2629
= 3220 8
+ 862 2632
= 3222 582
imp 3221 3223
imp 574 3224
all 3225
+ 870 2640
= 3227 8
+ 874 2643
= 3229 217
imp 3228 3230
imp 587 3231
all 3232
all 3233
+ 406 1774
+ 372 3235
+ 3236 96
= 3237 8
+ 51 3236
+ 3239 415
= 3240 217
imp 3238 3241
imp 587 3242
all 3243
all 3244
all 3245
spec 609 840 610
spec 3246 2608 3247
spec 3234 1 3248
spec 3226 3064 3249
spec 3219 0 3250
mp 574 3251 616
+ 839 2607
= 3253 3063
+ 846 2614
= 3255 3069
+ 904 2674
= 3257 3108
imp 3256 3258
imp 574 3259
+ 857 2628
= 3261 8
+ 912 2682
= 3263 582
imp 3262 3264
imp 574 3265
all 3266
+ 869 2639
= 3268 8
+ 921 2690
= 3270 217
imp 3269 3271
imp 587 3272
all 3273
all 3274
+ 3235 96
= 3276 8
+ 51 3235
+ 3278 415
= 3279 217
imp 3277 3280
imp 587 3281
all 3282
all 3283
all 3284
spec 609 839 610
spec 3285 2607 3286
spec 3275 1 3287
spec 3267 3063 3288
spec 3260 8 3289
mp 574 3290 616
+ 660 2606
= 3292 2606
+ 667 2613
= 3294 2613
+ 944 2717
= 3296 3139
imp 3295 3297
imp 351 3298
+ 678 2627
= 3300 8
+ 949 2725
= 3302 383
imp 3301 3303
imp 351 3304
all 3305
+ 690 2638
= 3307 8
+ 955 2733
= 3309 217
imp 3308 3310
imp 388 3311
all 3312
all 3313
+ 55 1774
+ 3315 415
= 3316 217
imp 1856 3317
imp 388 3318
all 3319
all 3320
all 3321
spec 431 660 444
spec 3322 2606 3323
spec 3314 54 3324
spec 3306 2606 3325
spec 3299 20 3326
mp 351 3327 450
+ 787 2756
= 3329 2756
imp 574 3330
imp 455 3331
= 573 8
= 3329 383
imp 3333 3334
imp 455 3335
all 3336
= 3329 217
imp 3333 3338
imp 474 3339
all 3340
all 3341
+ 787 488
= 3343 217
imp 1886 3344
imp 474 3345
all 3346
all 3347
all 3348
spec 504 1 517
spec 3349 1 3350
spec 3342 54 3351
spec 3337 1 3352
spec 3332 96 3353
mp 455 3354 523
mp 574 3355 616
mp 3293 3328 3356
mp 3254 3291 3357
mp 3213 3252 3358
= 96 1049
+ 1049 0
= 2538 3361
imp 989 3362
imp 3360 3363
= 207 0
= 2557 11
imp 3365 3366
imp 1914 3367
all 3368
= 2497 11
imp 187 3370
imp 2795 3371
all 3372
all 3373
spec 194 20 244
spec 3374 96 3375
spec 3369 841 3376
spec 3364 2609 3377
mp 979 3378 1110
mp 2788 3379 2865
subst 3197 3211 3065 3359 3380
mp 3196 3210 3381
subst 3062 3066 2603 3195 3382
spec 197 2545 244
subst 3059 3060 2603 3383 3384
mp 3035 3058 3385
mp 1506 3386 1960
subst 2599 2872 2603 3034 3387
subst 2599 2603 2590 2871 3388
mp 2596 2597 3389
intro 3390
mp 2556 2594 3391
= 2492 111
imp 3393 83
all 3394
imp 3395 83
= 2565 2044
imp 3397 83
all 3398
imp 3399 83
imp 2075 3400
imp 3396 3401
+ 206 0
= 3403 207
imp 3404 83
all 3405
imp 3406 83
+ 2801 0
+ 207 8
= 3408 3409
imp 3410 83
all 3411
imp 3412 83
imp 92 3413
imp 3407 3414
all 3415
+ 407 0
= 3417 96
imp 3418 83
all 3419
imp 3420 83
+ 407 20
+ 3422 0
= 3423 119
imp 3424 83
all 3425
imp 3426 83
imp 92 3427
imp 3421 3428
all 3429
all 3430
spec 128 96 244
spec 3431 20 3432
spec 3416 130 3433
spec 3402 96 3434
mp 116 3435 244
mp 233 3436 244
mp 2552 3392 3437
mp 2544 2546 3438
intro 3439
mp 242 2537 3440
mp 116 244 3441
mp 240 2529 3442
intro 3443
mp 236 3444 3442
intro 3445
mp 242 2537 244
mp 116 3446 3447
mp 243 244 3448
intro 3449
+ 2545 8
s 3451
+ 3452 0
= 3453 3451
imp 3454 83
all 3455
imp 3456 83
+ 8 20
+ 3458 0
spec 143 3459 244
+ 119 130
+ 3461 0
= 3462 3451
imp 3463 83
all 3464
imp 3465 83
= 3453 3461
imp 3467 83
all 3468
imp 3469 83
+ 2538 20
s 3471
+ 3472 0
+ 117 228
= 3473 3474
imp 3475 83
all 3476
imp 3477 83
+ 3474 0
= 3479 8
imp 3480 83
all 3481
imp 3482 83
= 3473 8
imp 3484 83
all 3485
imp 3486 83
imp 3483 3487
imp 3478 3488
+ 2557 96
s 3490
+ 3491 0
= 3492 20
imp 3493 83
all 3494
imp 3495 83
= 3492 8
imp 3497 83
all 3498
imp 3499 83
imp 92 3500
imp 3496 3501
all 3502
+ 28 9
s 3459
spec 109 3505 244
spec 3503 3504 3506
spec 3489 3459 3507
+ 3505 1
= 3509 3504
spec 3468 1 244
+ 3452 1
= 3512 0
= 0 3461
= 3461 0
+ 55 840
+ 3516 346
+ 840 345
= 3518 1536
+ 847 358
= 3520 1541
+ 55 847
+ 3522 365
= 3523 1544
imp 3521 3524
imp 351 3525
+ 858 377
= 3527 8
+ 55 858
+ 3529 381
= 3530 383
imp 3528 3531
imp 351 3532
all 3533
+ 870 395
= 3535 8
+ 55 870
+ 3537 399
= 3538 217
imp 3536 3539
imp 388 3540
all 3541
all 3542
+ 55 3236
+ 3544 415
= 3545 217
imp 3238 3546
imp 388 3547
all 3548
all 3549
all 3550
spec 431 840 444
spec 3551 345 3552
spec 3543 54 3553
spec 3534 1536 3554
spec 3526 0 3555
mp 351 3556 450
+ 839 344
= 3558 341
+ 846 357
= 3560 355
+ 904 459
= 3562 1585
imp 3561 3563
imp 455 3564
+ 857 376
= 3566 8
+ 912 468
= 3568 383
imp 3567 3569
imp 455 3570
all 3571
+ 869 394
= 3573 8
+ 921 478
= 3575 217
imp 3574 3576
imp 474 3577
all 3578
all 3579
+ 3278 488
= 3581 217
imp 3277 3582
imp 474 3583
all 3584
all 3585
all 3586
spec 504 839 517
spec 3587 344 3588
spec 3580 54 3589
spec 3572 341 3590
spec 3565 8 3591
mp 455 3592 523
+ 944 530
= 3594 529
imp 1835 3595
imp 351 3596
+ 949 539
= 3598 383
imp 1841 3599
imp 351 3600
all 3601
+ 955 548
= 3603 217
imp 1848 3604
imp 388 3605
all 3606
all 3607
spec 3322 340 3323
spec 3608 54 3609
spec 3602 340 3610
spec 3597 20 3611
mp 351 3612 450
mp 1833 3613 1900
mp 3559 3593 3614
mp 3519 3557 3615
= 28 3516
+ 329 847
= 119 3618
+ 3618 0
= 3461 3620
imp 635 3621
imp 3619 3622
= 117 8
= 3474 11
imp 641 3625
imp 3624 3626
all 3627
+ 207 96
= 3629 8
+ 3629 20
= 3631 11
imp 187 3632
imp 3630 3633
all 3634
all 3635
spec 194 28 244
spec 3636 9 3637
spec 3628 3516 3638
spec 3623 346 3639
= 119 0
+ 841 663
+ 840 662
= 3643 840
+ 847 669
= 3645 847
+ 851 673
= 3647 3522
imp 3646 3648
imp 455 3649
+ 858 680
= 3651 8
+ 862 684
= 3653 383
imp 3652 3654
imp 455 3655
all 3656
+ 870 692
= 3658 8
+ 874 696
= 3660 217
imp 3659 3661
imp 474 3662
all 3663
all 3664
+ 3239 488
= 3666 217
imp 3238 3667
imp 474 3668
all 3669
all 3670
all 3671
spec 504 840 517
spec 3672 662 3673
spec 3665 54 3674
spec 3657 840 3675
spec 3650 0 3676
mp 455 3677 523
+ 839 661
= 3679 839
+ 846 668
= 3681 846
+ 904 721
= 3683 904
imp 3682 3684
imp 574 3685
+ 857 679
= 3687 8
+ 912 728
= 3689 582
imp 3688 3690
imp 574 3691
all 3692
+ 869 691
= 3694 8
+ 921 736
= 3696 217
imp 3695 3697
imp 587 3698
all 3699
all 3700
spec 3285 661 3286
spec 3701 1 3702
spec 3693 839 3703
spec 3686 8 3704
mp 574 3705 616
+ 660 660
= 3707 660
+ 667 667
= 3709 667
+ 944 760
= 3711 944
imp 3710 3712
imp 351 3713
+ 678 678
= 3715 8
+ 949 767
= 3717 383
imp 3716 3718
imp 351 3719
all 3720
+ 690 690
= 3722 8
+ 955 775
= 3724 217
imp 3723 3725
imp 388 3726
all 3727
all 3728
spec 3322 660 3323
spec 3729 54 3730
spec 3721 660 3731
spec 3714 20 3732
mp 351 3733 450
+ 787 787
= 3735 787
imp 574 3736
imp 574 3737
= 3735 582
imp 3333 3739
imp 574 3740
all 3741
= 3735 217
imp 3333 3743
imp 587 3744
all 3745
all 3746
spec 1893 1 1894
spec 3747 1 3748
spec 3742 1 3749
spec 3738 96 3750
mp 574 3751 616
mp 574 3752 616
mp 3708 3734 3753
mp 3680 3706 3754
mp 3644 3678 3755
= 119 3361
imp 88 3757
imp 3360 3758
spec 3374 0 3375
spec 1918 841 3760
spec 3759 663 3761
mp 979 3762 1110
mp 811 3763 1163
subst 3641 3642 3516 3756 3764
mp 3617 3640 3765
mp 631 3766 1327
subst 3515 3517 1537 3616 3767
refl 3504
law 3769
subst 3514 3504 1537 3768 3770
+ 1537 1333
+ 1544 1339
= 3773 1544
imp 1655 3774
imp 351 3775
+ 1552 1350
= 3777 383
imp 1662 3778
imp 351 3779
all 3780
+ 1561 1362
= 3782 217
imp 1670 3783
imp 388 3784
all 3785
all 3786
+ 55 1678
+ 3788 415
= 3789 217
imp 1680 3790
imp 388 3791
all 3792
all 3793
all 3794
spec 431 1536 444
spec 3795 662 3796
spec 3787 54 3797
spec 3781 1536 3798
spec 3776 0 3799
mp 351 3800 450
mp 1653 3801 1724
= 3505 1537
+ 329 1541
= 3452 3804
+ 3804 0
= 3512 3806
imp 1510 3807
imp 3805 3808
= 3472 8
+ 3472 1
= 3811 11
imp 1510 3812
imp 3810 3813
all 3814
= 3491 8
+ 3491 20
= 3817 11
imp 187 3818
imp 3816 3819
all 3820
all 3821
spec 194 3505 244
spec 3822 1 3823
spec 3815 1537 3824
spec 3809 1333 3825
= 3452 0
+ 54 3459
+ 54 3451
= 3829 0
+ 329 839
+ 55 3831
+ 838 3832
+ 837 3831
= 3834 1536
+ 330 846
+ 845 3836
= 3837 1541
+ 55 3836
+ 850 3839
= 3840 1544
imp 3838 3841
imp 455 3842
+ 352 857
+ 856 3844
= 3845 8
+ 55 3844
+ 861 3847
= 3848 383
imp 3846 3849
imp 455 3850
all 3851
+ 371 869
+ 868 3853
= 3854 8
+ 55 3853
+ 873 3856
= 3857 217
imp 3855 3858
imp 474 3859
all 3860
all 3861
spec 1574 3831 1575
spec 3862 54 3863
spec 3852 1536 3864
spec 3843 0 3865
mp 455 3866 523
+ 55 846
+ 903 3868
= 3869 1585
imp 902 3870
imp 455 3871
+ 55 857
+ 911 3873
= 3874 383
imp 910 3875
imp 455 3876
all 3877
+ 55 869
+ 920 3879
= 3880 217
imp 919 3881
imp 474 3882
all 3883
all 3884
spec 1238 839 1239
spec 3885 54 3886
spec 3878 341 3887
spec 3872 8 3888
mp 455 3889 523
mp 900 3890 976
mp 3835 3867 3891
= 3459 3832
= 3451 0
= 3829 984
imp 3894 3895
imp 982 3896
= 3471 0
+ 54 3471
= 3899 11
imp 3898 3900
imp 988 3901
all 3902
spec 999 3459 1000
spec 3903 838 3904
spec 3897 3832 3905
mp 980 3906 1047
+ 51 3831
+ 3908 663
+ 3831 662
= 3910 3831
+ 3836 669
= 3912 3836
+ 51 3836
+ 3914 673
= 3915 3839
imp 3913 3916
imp 455 3917
+ 3844 680
= 3919 8
+ 51 3844
+ 3921 684
= 3922 383
imp 3920 3923
imp 455 3924
all 3925
+ 3853 692
= 3927 8
+ 51 3853
+ 3929 696
= 3930 217
imp 3928 3931
imp 474 3932
all 3933
all 3934
+ 389 3235
+ 3936 96
= 3937 8
+ 51 3936
+ 3939 488
= 3940 217
imp 3938 3941
imp 474 3942
all 3943
all 3944
all 3945
spec 504 3831 517
spec 3946 662 3947
spec 3935 54 3948
spec 3926 3831 3949
spec 3918 0 3950
mp 455 3951 523
+ 3868 721
= 3953 3868
imp 3682 3954
imp 351 3955
+ 3873 728
= 3957 383
imp 3688 3958
imp 351 3959
all 3960
+ 3879 736
= 3962 217
imp 3695 3963
imp 388 3964
all 3965
all 3966
+ 55 3235
+ 3968 415
= 3969 217
imp 3277 3970
imp 388 3971
all 3972
all 3973
all 3974
spec 431 839 444
spec 3975 661 3976
spec 3967 54 3977
spec 3961 839 3978
spec 3956 8 3979
mp 351 3980 450
mp 3680 3981 3754
mp 3911 3952 3982
= 3458 3908
+ 339 3836
= 2545 3985
+ 3985 0
= 3451 3987
imp 88 3988
imp 3986 3989
= 2538 8
= 3471 11
imp 187 3992
imp 3991 3993
all 3994
= 2557 8
+ 2557 20
= 3997 11
imp 187 3998
imp 3996 3999
all 4000
all 4001
spec 194 3458 244
spec 4002 0 4003
spec 3995 3908 4004
spec 3990 663 4005
= 2545 0
+ 1170 841
+ 1169 840
= 4009 3831
+ 1174 847
= 4011 3836
+ 1177 851
= 4013 3914
imp 4012 4014
imp 574 4015
+ 1182 858
= 4017 8
+ 1185 862
= 4019 582
imp 4018 4020
imp 574 4021
all 4022
+ 1191 870
= 4024 8
+ 1194 874
= 4026 217
imp 4025 4027
imp 587 4028
all 4029
all 4030
spec 1786 840 1787
spec 4031 1 4032
spec 4023 3831 4033
spec 4016 0 4034
mp 574 4035 616
+ 661 839
= 4037 839
+ 668 846
= 4039 846
+ 1210 904
= 4041 3868
imp 4040 4042
imp 351 4043
+ 679 857
= 4045 8
+ 1217 912
= 4047 383
imp 4046 4048
imp 351 4049
all 4050
+ 691 869
= 4052 8
+ 1225 921
= 4054 217
imp 4053 4055
imp 388 4056
all 4057
all 4058
spec 1825 839 1826
spec 4059 54 4060
spec 4051 839 4061
spec 4044 8 4062
mp 351 4063 450
+ 760 944
= 4065 944
imp 3710 4066
imp 455 4067
+ 767 949
= 4069 383
imp 3716 4070
imp 455 4071
all 4072
+ 775 955
= 4074 217
imp 3723 4075
imp 474 4076
all 4077
all 4078
spec 1864 660 1865
spec 4079 54 4080
spec 4073 660 4081
spec 4068 20 4082
mp 455 4083 523
mp 3708 4084 3753
mp 4038 4064 4085
mp 4010 4036 4086
= 2545 1905
imp 983 4088
imp 1904 4089
= 2538 11
imp 989 4091
imp 186 4092
all 4093
spec 1919 20 1920
spec 4094 1170 4095
spec 4090 841 4096
mp 1276 4097 1323
mp 979 4098 1110
subst 4007 4008 3908 4087 4099
mp 3984 4006 4100
mp 811 4101 1163
subst 3894 3909 3832 3983 4102
mp 3893 3907 4103
subst 3830 3833 1537 3892 4104
spec 197 3459 244
subst 3827 3828 1537 4105 4106
mp 3803 3826 4107
mp 1506 4108 1960
subst 3513 3772 1537 3802 4109
subst 3513 1537 3504 3771 4110
mp 3510 3511 4111
intro 4112
mp 3470 3508 4113
+ 119 0
= 4115 2545
imp 4116 83
all 4117
imp 4118 83
= 118 2538
imp 4120 83
all 4121
imp 4122 83
+ 2538 8
= 3479 4124
imp 4125 83
all 4126
imp 4127 83
imp 250 4128
imp 4123 4129
+ 3629 0
= 4131 2557
imp 4132 83
all 4133
imp 4134 83
+ 3631 0
+ 2557 8
= 4136 4137
imp 4138 83
all 4139
imp 4140 83
imp 92 4141
imp 4135 4142
all 4143
+ 206 111
+ 4145 0
= 4146 96
imp 4147 83
all 4148
imp 4149 83
+ 4145 20
+ 4151 0
= 4152 119
imp 4153 83
all 4154
imp 4155 83
imp 92 4156
imp 4150 4157
all 4158
all 4159
spec 128 28 244
spec 4160 3458 4161
spec 4144 9 4162
spec 4130 0 4163
= 2498 2044
imp 4165 83
all 4166
imp 4167 83
imp 92 4168
imp 3396 4169
all 4170
= 3403 96
imp 4172 83
all 4173
imp 4174 83
= 3408 119
imp 4176 83
all 4177
imp 4178 83
imp 92 4179
imp 4175 4180
all 4181
all 4182
spec 128 20 244
spec 4183 8 4184
spec 4171 0 4185
spec 125 20 4186
= 112 8
imp 4188 83
all 4189
imp 4190 83
imp 983 4191
spec 94 20 244
spec 4192 8 4193
subst 238 8 20 244 2080
mp 40 4194 4195
mp 101 4187 4196
spec 93 20 2084
mp 238 4198 244
mp 255 4197 4199
mp 4119 4164 4200
mp 166 4201 244
mp 3466 4114 4202
mp 3457 3460 4203
intro 4204
mp 182 258 4205
mp 158 246 4206
+ 119 20
s 4208
+ 4209 0
= 4210 4208
imp 4211 83
all 4212
imp 4213 83
spec 143 29 244
+ 2545 9
+ 4216 0
= 4217 4208
imp 4218 83
all 4219
imp 4220 83
= 4210 4216
imp 4222 83
all 4223
imp 4224 83
+ 117 96
s 4226
+ 4227 0
+ 2538 130
= 4228 4229
imp 4230 83
all 4231
imp 4232 83
+ 4229 0
= 4234 8
imp 4235 83
all 4236
imp 4237 83
= 4228 8
imp 4239 83
all 4240
imp 4241 83
imp 4238 4242
imp 4233 4243
+ 3629 111
s 4245
+ 4246 0
= 4247 20
imp 4248 83
all 4249
imp 4250 83
= 4247 8
imp 4252 83
all 4253
imp 4254 83
imp 92 4255
imp 4251 4256
all 4257
+ 3458 147
s 29
spec 109 4260 244
spec 4258 4259 4261
spec 4244 29 4262
+ 4260 1
= 4264 4259
spec 4223 1 244
+ 4209 1
= 4267 0
= 0 4216
= 4216 0
+ 3908 2162
+ 3831 837
= 4272 1536
+ 3836 845
= 4274 1541
+ 3914 2168
= 4276 1544
imp 4275 4277
imp 455 4278
+ 3844 856
= 4280 8
+ 3921 2175
= 4282 383
imp 4281 4283
imp 455 4284
all 4285
+ 3853 868
= 4287 8
+ 3929 2183
= 4289 217
imp 4288 4290
imp 474 4291
all 4292
all 4293
spec 3946 837 3947
spec 4294 54 4295
spec 4286 1536 4296
spec 4279 0 4297
mp 455 4298 523
+ 3868 903
= 4300 1585
imp 3561 4301
imp 351 4302
+ 3873 911
= 4304 383
imp 3567 4305
imp 351 4306
all 4307
+ 3879 920
= 4309 217
imp 3574 4310
imp 388 4311
all 4312
all 4313
spec 3975 344 3976
spec 4314 54 4315
spec 4308 341 4316
spec 4303 8 4317
mp 351 4318 450
mp 3559 4319 3614
mp 4273 4299 4320
= 4216 3987
imp 2218 4322
imp 3986 4323
= 4229 11
imp 635 4325
imp 3991 4326
all 4327
spec 4002 147 4003
spec 4328 3908 4329
spec 4324 2162 4330
mp 3984 4331 4100
mp 2217 4332 2292
subst 4270 4271 1537 4321 4333
refl 4259
law 4335
subst 4269 4259 1537 4334 4336
= 4260 1537
= 4209 3804
= 4267 3806
imp 1510 4340
imp 4339 4341
= 4227 8
+ 4227 1
= 4344 11
imp 1510 4345
imp 4343 4346
all 4347
= 4246 8
+ 4246 20
= 4350 11
imp 187 4351
imp 4349 4352
all 4353
all 4354
spec 194 4260 244
spec 4355 1 4356
spec 4348 1537 4357
spec 4342 1333 4358
= 4209 0
+ 54 29
+ 54 4208
= 4362 0
= 29 3832
= 4208 0
= 4362 984
imp 4365 4366
imp 982 4367
= 4226 0
+ 54 4226
= 4370 11
imp 4369 4371
imp 988 4372
all 4373
spec 999 29 1000
spec 4374 838 4375
spec 4368 3832 4376
mp 980 4377 1047
+ 3516 1170
+ 840 1169
= 4380 3831
+ 847 1174
= 4382 3836
+ 3522 1177
= 4384 3839
imp 4383 4385
imp 351 4386
+ 858 1182
= 4388 8
+ 3529 1185
= 4390 383
imp 4389 4391
imp 351 4392
all 4393
+ 870 1191
= 4395 8
+ 3537 1194
= 4397 217
imp 4396 4398
imp 388 4399
all 4400
all 4401
spec 3551 1169 3552
spec 4402 54 4403
spec 4394 3831 4404
spec 4387 0 4405
mp 351 4406 450
+ 904 1210
= 4408 3868
imp 3682 4409
imp 455 4410
+ 912 1217
= 4412 383
imp 3688 4413
imp 455 4414
all 4415
+ 921 1225
= 4417 217
imp 3695 4418
imp 474 4419
all 4420
all 4421
spec 3587 661 3588
spec 4422 54 4423
spec 4416 839 4424
spec 4411 8 4425
mp 455 4426 523
mp 3680 4427 3754
mp 4381 4407 4428
= 4208 3620
imp 187 4430
imp 3619 4431
= 4226 11
imp 983 4433
imp 3624 4434
all 4435
spec 3636 8 3637
spec 4436 3516 4437
spec 4432 1170 4438
mp 3617 4439 3765
mp 1276 4440 1323
subst 4365 4379 3832 4429 4441
mp 4364 4378 4442
subst 4363 3833 1537 3892 4443
spec 197 29 244
subst 4360 4361 1537 4444 4445
mp 4338 4359 4446
mp 1506 4447 1960
subst 4268 3772 1537 3802 4448
subst 4268 1537 4259 4337 4449
mp 4265 4266 4450
intro 4451
mp 4225 4263 4452
+ 2545 0
= 4454 119
imp 4455 83
all 4456
imp 4457 83
+ 2538 0
= 4459 117
imp 4460 83
all 4461
imp 4462 83
+ 117 8
= 4234 4464
imp 4465 83
all 4466
imp 4467 83
imp 166 4468
imp 4463 4469
+ 2557 0
= 4471 3629
imp 4472 83
all 4473
imp 4474 83
+ 3997 0
+ 3629 8
= 4476 4477
imp 4478 83
all 4479
imp 4480 83
imp 92 4481
imp 4475 4482
all 4483
+ 2576 0
= 4485 96
imp 4486 83
all 4487
imp 4488 83
+ 2576 20
+ 4490 0
= 4491 119
imp 4492 83
all 4493
imp 4494 83
imp 92 4495
imp 4489 4496
all 4497
all 4498
spec 128 3458 244
spec 4499 28 4500
spec 4484 147 4501
spec 4470 8 4502
= 28 96
imp 4504 83
all 4505
imp 4506 83
= 97 111
imp 4508 83
all 4509
imp 4510 83
= 4459 2044
imp 4512 83
all 4513
imp 4514 83
imp 4191 4515
imp 4511 4516
= 112 207
imp 4518 83
all 4519
imp 4520 83
= 118 3409
imp 4522 83
all 4523
imp 4524 83
imp 92 4525
imp 4521 4526
all 4527
spec 2506 20 2507
spec 4528 20 4529
spec 4517 0 4530
spec 2511 20 2512
mp 234 4532 244
mp 4507 4531 4533
spec 4192 0 4193
subst 243 0 20 244 2518
mp 187 4535 4536
mp 105 4534 4537
mp 4458 4503 4538
mp 178 4539 244
mp 4221 4453 4540
mp 4214 4215 4541
intro 4542
mp 2095 2097 4543
mp 92 4207 4544
intro 4545
imp 116 83
= 2492 8
imp 4548 83
all 4549
imp 4550 83
imp 4551 83
= 10 207
imp 4553 83
all 4554
imp 4555 83
imp 4552 4556
spec 180 96 244
spec 4557 20 4558
s 210
+ 4560 0
= 4561 210
imp 4562 83
all 4563
imp 4564 83
spec 143 188 244
+ 228 111
+ 4567 0
= 4568 210
imp 4569 83
all 4570
imp 4571 83
= 4561 4567
imp 4573 83
all 4574
imp 4575 83
+ 207 111
s 4577
+ 4578 0
+ 281 207
= 4579 4580
imp 4581 83
all 4582
imp 4583 83
+ 4580 0
= 4585 8
imp 4586 83
all 4587
imp 4588 83
= 4579 8
imp 4590 83
all 4591
imp 4592 83
imp 4589 4593
imp 4584 4594
s 208
+ 4596 0
= 4597 20
imp 4598 83
all 4599
imp 4600 83
= 4597 8
imp 4602 83
all 4603
imp 4604 83
imp 92 4605
imp 4601 4606
all 4607
+ 130 96
s 188
spec 109 4610 244
spec 4608 4609 4611
spec 4595 188 4612
+ 4610 1
= 4614 4609
spec 4574 1 244
+ 4560 1
= 4617 0
= 0 4567
= 4567 0
+ 659 2609
+ 342 2608
= 4622 2602
+ 356 2615
= 4624 2619
+ 672 2621
= 4626 2623
imp 4625 4627
imp 574 4628
+ 375 2629
= 4630 8
+ 683 2632
= 4632 582
imp 4631 4633
imp 574 4634
all 4635
+ 393 2640
= 4637 8
+ 695 2643
= 4639 217
imp 4638 4640
imp 587 4641
all 4642
all 4643
+ 703 415
= 4645 217
imp 413 4646
imp 587 4647
all 4648
all 4649
all 4650
spec 609 342 610
spec 4651 2608 4652
spec 4644 1 4653
spec 4636 2602 4654
spec 4629 0 4655
mp 574 4656 616
+ 341 2607
= 4658 2601
+ 355 2614
= 4660 2618
+ 458 2674
= 4662 2676
imp 4661 4663
imp 574 4664
+ 374 2628
= 4666 8
+ 467 2682
= 4668 582
imp 4667 4669
imp 574 4670
all 4671
+ 392 2639
= 4673 8
+ 477 2690
= 4675 217
imp 4674 4676
imp 587 4677
all 4678
all 4679
spec 749 2607 750
spec 4680 1 4681
spec 4672 2601 4682
spec 4665 8 4683
mp 574 4684 616
+ 529 2717
= 4686 2719
imp 3138 4687
imp 351 4688
+ 538 2725
= 4690 383
imp 3145 4691
imp 351 4692
all 4693
+ 547 2733
= 4695 217
imp 3153 4696
imp 388 4697
all 4698
all 4699
spec 564 2606 565
spec 4700 54 4701
spec 4694 2600 4702
spec 4689 20 4703
mp 351 4704 450
mp 3136 4705 3192
mp 4659 4685 4706
mp 4623 4657 4707
= 4567 815
imp 989 4709
imp 814 4710
= 4580 11
imp 3365 4712
imp 819 4713
all 4714
spec 830 96 831
spec 4715 659 4716
spec 4711 2609 4717
mp 812 4718 1114
mp 2788 4719 2865
subst 4620 4621 2603 4708 4720
refl 4609
law 4722
subst 4619 4609 2603 4721 4723
= 4610 2603
= 4560 3036
= 4617 3038
imp 1510 4727
imp 4726 4728
= 4578 8
+ 4578 1
= 4731 11
imp 1510 4732
imp 4730 4733
all 4734
= 4596 8
+ 4596 20
= 4737 11
imp 187 4738
imp 4736 4739
all 4740
all 4741
spec 194 4610 244
spec 4742 1 4743
spec 4735 2603 4744
spec 4729 1333 4745
= 4560 0
+ 54 188
+ 54 210
= 4749 0
= 188 3065
= 210 0
= 4749 984
imp 4752 4753
imp 982 4754
= 4577 0
+ 54 4577
= 4757 11
imp 4756 4758
imp 988 4759
all 4760
spec 999 188 1000
spec 4761 838 4762
spec 4755 3065 4763
mp 980 4764 1047
+ 2609 841
+ 2608 840
= 4767 3064
+ 2615 847
= 4769 3070
+ 2621 851
= 4771 3073
imp 4770 4772
imp 574 4773
+ 2629 858
= 4775 8
+ 2632 862
= 4777 582
imp 4776 4778
imp 574 4779
all 4780
+ 2640 870
= 4782 8
+ 2643 874
= 4784 217
imp 4783 4785
imp 587 4786
all 4787
all 4788
spec 2663 840 2664
spec 4789 1 4790
spec 4781 3064 4791
spec 4774 0 4792
mp 574 4793 616
+ 2607 839
= 4795 3063
+ 2614 846
= 4797 3069
+ 2674 904
= 4799 3108
imp 4798 4800
imp 574 4801
+ 2628 857
= 4803 8
+ 2682 912
= 4805 582
imp 4804 4806
imp 574 4807
all 4808
+ 2639 869
= 4810 8
+ 2690 921
= 4812 217
imp 4811 4813
imp 587 4814
all 4815
all 4816
spec 2706 839 2707
spec 4817 1 4818
spec 4809 3063 4819
spec 4802 8 4820
mp 574 4821 616
+ 2606 660
= 4823 2606
+ 2613 667
= 4825 2613
+ 2717 944
= 4827 3139
imp 4826 4828
imp 455 4829
+ 2627 678
= 4831 8
+ 2725 949
= 4833 383
imp 4832 4834
imp 455 4835
all 4836
+ 2638 690
= 4838 8
+ 2733 955
= 4840 217
imp 4839 4841
imp 474 4842
all 4843
all 4844
spec 2749 660 2750
spec 4845 54 4846
spec 4837 2606 4847
spec 4830 20 4848
mp 455 4849 523
+ 2756 787
= 4851 2756
imp 574 4852
imp 351 4853
= 4851 383
imp 3333 4855
imp 351 4856
all 4857
= 4851 217
imp 3333 4859
imp 388 4860
all 4861
all 4862
spec 2777 1 2778
spec 4863 54 4864
spec 4858 1 4865
spec 4854 96 4866
mp 351 4867 450
mp 574 4868 616
mp 4824 4850 4869
mp 4796 4822 4870
mp 4768 4794 4871
= 210 2791
imp 983 4873
imp 2790 4874
= 4577 11
imp 989 4876
imp 2795 4877
all 4878
spec 2806 20 2807
spec 4879 2609 4880
spec 4875 841 4881
mp 2788 4882 2865
mp 979 4883 1110
subst 4752 4766 3065 4872 4884
mp 4751 4765 4885
subst 4750 3066 2603 3195 4886
spec 197 188 244
subst 4747 4748 2603 4887 4888
mp 4725 4746 4889
mp 1506 4890 1960
subst 4618 2872 2603 3034 4891
subst 4618 2603 4609 4724 4892
mp 4615 4616 4893
intro 4894
mp 4576 4613 4895
= 2027 207
imp 4897 83
all 4898
imp 4899 83
= 4585 3409
imp 4901 83
all 4902
imp 4903 83
imp 4551 4904
imp 4900 4905
= 2038 206
imp 4907 83
all 4908
imp 4909 83
+ 206 8
= 2043 4911
imp 4912 83
all 4913
imp 4914 83
imp 92 4915
imp 4910 4916
all 4917
spec 2066 96 2067
spec 4918 96 4919
spec 4906 20 4920
mp 233 4921 244
mp 116 4922 244
mp 4572 4896 4923
mp 4565 4566 4924
intro 4925
mp 4547 4559 4926
mp 233 244 4927
mp 238 4546 4928
intro 4929
mp 234 4930 4928
mp 243 244 4931
intro 4932
mp 242 3450 4933
intro 4934
dne 4935
intro 4936
imp 241 83
imp 239 4938
mp 241 244 244
intro 4940
intro 4941
mp 4939 244 4942
intro 4943
dne 4944
mp 241 4937 4945
intro 4946
mp 239 244 244
intro 4948
intro 4949
mp 4939 244 4950
intro 4951
dne 4952
mp 239 4947 4953
intro 4954
imp 237 83
imp 235 4956
mp 237 244 244
intro 4958
intro 4959
mp 4957 244 4960
intro 4961
dne 4962
mp 237 4955 4963
intro 4964
mp 235 244 244
intro 4966
intro 4967
mp 4957 244 4968
intro 4969
dne 4970
mp 235 4965 4971
intro 4972
intro 4973
gen 4974
gen 4975
gen 4976
gen 4977
intro 4978
* 407 8
+ 4980 207
* 206 8
+ 4982 111
+ 4981 4983
= 4984 0
* 208 0
+ 4986 210
+ 407 206
* 4988 8
+ 4989 4577
= 4990 0
+ 70 210
* 96 8
+ 4993 4577
+ 4993 0
= 4994 4995
refl 4992
law 4997
subst 4996 210 8 244 4998
+ 64 4577
= 4990 5000
refl 4987
law 5002
subst 5001 208 20 244 5003
subst 4991 4992 217 4999 5004
* 0 207
* 0 206
+ 5007 2538
+ 5006 5008
= 0 4990
+ 5006 5007
+ 5011 2538
* 8 206
* 8 407
+ 5013 5014
+ 5015 0
+ 5014 0
+ 5013 5017
= 5016 5018
* 20 407
+ 5020 8
+ 5021 0
+ 5020 11
= 5022 5023
all 5024
spec 26 5006 244
spec 5025 5007 5026
spec 5019 2538 5027
+ 5011 210
+ 5015 4577
= 5030 5016
+ 0 207
= 2492 5032
spec 18 111 244
spec 5033 96 5034
refl 5029
law 5036
subst 5031 210 2538 5035 5037
+ 0 4577
= 4990 5039
= 4989 0
* 2576 0
+ 206 407
* 5043 8
= 5044 0
+ 214 212
+ 4982 4980
= 5047 0
+ 5006 212
+ 5013 4980
+ 5013 0
= 5050 5051
* 407 0
* 0 407
= 5053 5054
spec 66 206 244
spec 5055 0 5056
refl 5049
law 5058
subst 5052 212 5007 5057 5059
+ 0 4980
= 5047 5061
= 212 5007
spec 66 207 244
spec 5063 0 5064
refl 5046
law 5066
subst 5062 214 5006 5065 5067
subst 5048 5049 5011 5060 5068
* 5043 0
+ 212 5053
= 5070 5071
+ 407 8
* 5073 0
+ 5053 59
= 5074 5075
all 5076
spec 80 207 244
spec 5077 206 5078
spec 5072 0 5079
subst 5045 5046 5011 5069 5080
= 4989 64
+ 0 407
= 3417 5083
spec 18 206 244
spec 5084 207 5085
refl 4986
law 5087
subst 5082 208 2576 5086 5088
subst 5041 5042 5011 5081 5089
subst 5040 4986 5011 5090 5003
subst 4991 5029 5012 5038 5091
subst 4991 5012 5009 5028 5092
subst 5010 4987 5009 5093 5003
+ 5007 111
+ 5006 96
+ 5095 5096
+ 5014 207
+ 5013 111
+ 5098 5099
= 5100 0
+ 5006 2538
+ 5007 5102
+ 5014 5051
= 5104 5018
v n8
* 20 5106
+ 5107 11
+ 5107 0
+ 8 5109
= 5108 5110
all 5111
spec 37 5007 244
spec 5112 5006 5113
spec 5105 2538 5114
+ 111 5096
+ 5007 5116
+ 207 5099
+ 5014 5118
= 5119 5017
= 5118 0
+ 5006 210
+ 5013 4577
= 5123 5051
refl 5122
law 5125
subst 5124 210 2538 5035 5126
+ 207 5051
+ 5013 2492
= 5128 5129
+ 206 11
+ 8 3403
= 5131 5132
all 5133
spec 37 111 244
spec 5134 5006 5135
spec 5130 96 5136
subst 5121 5122 5102 5127 5137
refl 5117
law 5139
subst 5120 5116 5102 5138 5140
+ 5098 0
+ 5014 2492
= 5142 5143
+ 5107 8
+ 5145 0
= 5146 5108
all 5147
spec 26 5007 244
spec 5148 111 5149
spec 5144 5096 5150
subst 5101 5117 5103 5141 5151
subst 5101 5103 5009 5115 5152
+ 5095 215
+ 5098 4983
= 5155 5142
+ 0 111
= 4983 5157
refl 215
law 5159
subst 5158 214 5006 5065 5160
refl 5154
law 5162
subst 5156 215 5096 5161 5163
+ 0 4983
= 4984 5165
= 4981 5032
refl 213
law 5168
subst 5167 212 5007 5057 5169
refl 216
law 5171
subst 5166 213 5095 5170 5172
subst 4985 5154 5097 5164 5173
subst 4985 5097 5009 5153 5174
subst 4985 5009 4987 5094 5175
subst 4985 4987 217 5005 5176
intro 5177
intro 5178
gen 5179
gen 5180
gen 5181
gen 5182
gen 5183
gen 5184
gen 5185
mp 227 4979 5186
intro 5187
+ 331 8
= 0 5189
= 5189 0
spec 6 0 244
= 5189 16
refl 200
law 5194
subst 5193 199 1 1136 5195
subst 5191 5 0 5192 5196
subst 5190 200 0 5197 5195
subst 187 0 200 5198 244
intro 5199
gen 5200
gen 5201
gen 5202
mp 205 5188 5203
intro 5204
+ 0 54
spec 18 0 244
spec 17 54 5207
+ 8 54
= 0 5209
= 5209 0
s 2
s 1297
= 5213 147
refl 5212
law 5215
subst 5214 2 0 1120 5216
addS 0 1
law 5218
subst 5211 5212 147 5217 5219
refl 5206
law 5221
subst 5210 5206 147 5220 5222
subst 2218 5206 196 5208 5223
gen 5224
mp 198 5205 5225
intro 5226
= 2545 28
refl 3458
law 5229
subst 5228 20 0 244 5230
+ 0 96
= 210 5232
refl 188
law 5234
subst 5233 96 8 244 5235
subst 4752 3458 11 5231 5236
intro 5237
intro 5238
gen 5239
gen 5240
gen 5241
gen 5242
mp 195 5227 5243
intro 5244
imp 158 83
spec 180 0 244
spec 179 8 5247
mp 5246 5248 244
mp 166 244 5249
intro 5250
dne 5251
intro 5252
gen 5253
gen 5254
mp 185 5245 5255
intro 5256
imp 243 83
spec 169 0 244
spec 168 8 5259
imp 105 83
imp 5261 255
spec 160 8 244
spec 5262 0 5263
mp 154 5264 244
mp 158 5260 5265
spec 2511 0 2512
subst 243 0 8 244 2518
mp 88 5267 5268
mp 92 244 5269
intro 5270
mp 5258 5266 5271
intro 5272
gen 5273
gen 5274
mp 181 5257 5275
intro 5276
= 131 20
imp 5278 83
all 5279
imp 5280 83
spec 143 8 244
imp 92 250
imp 2026 5283
= 2027 20
imp 5285 83
all 5286
imp 5287 83
imp 92 2075
imp 5288 5289
all 5290
spec 109 9 244
spec 5291 0 5292
spec 5284 8 5293
imp 187 83
imp 5295 250
imp 105 5296
spec 169 8 244
spec 5297 0 5298
mp 92 5299 244
mp 162 5300 244
mp 166 5294 5301
mp 158 5302 244
mp 5281 5282 5303
intro 5304
dne 5305
intro 5306
intro 5307
gen 5308
gen 5309
mp 174 5277 5310
intro 5311
spec 152 0 244
mp 146 5313 244
spec 2029 0 244
= 2473 0
= 0 96
= 0 117
refl 119
law 5319
subst 5318 119 20 244 5320
refl 20
law 5322
subst 5317 20 119 5321 5323
= 2473 112
subst 238 8 147 244 2080
+ 54 5232
+ 96 147
+ 111 9
= 0 5329
= 5329 0
+ 96 196
+ 111 1167
= 5333 0
+ 54 97
+ 54 2044
= 5336 196
= 112 5157
spec 18 96 244
spec 5338 0 5339
refl 5335
law 5341
subst 5337 97 5232 5340 5342
+ 111 196
+ 54 112
= 5344 5345
+ 207 11
+ 8 2492
= 5347 5348
all 5349
spec 37 96 244
spec 5350 54 5351
spec 5346 0 5352
subst 5334 5335 5327 5343 5353
= 5329 112
refl 5328
law 5356
subst 5355 147 196 5224 5357
subst 5331 5332 5327 5354 5358
subst 5330 5328 5327 5359 5357
+ 593 0
+ 990 8
= 5362 0
+ 990 0
= 5364 5345
+ 1167 0
+ 54 11
= 5366 5367
all 5368
spec 26 54 244
spec 5369 96 5370
spec 5365 0 5371
subst 5363 5335 5327 5343 5372
= 2473 16
+ 96 54
spec 5338 54 5339
+ 111 54
= 0 5377
= 5377 0
s 2826
+ 111 1
s 5381
= 5382 147
refl 5380
law 5384
subst 5383 2826 96 2828 5385
addS 96 1
law 5387
subst 5379 5380 228 5386 5388
refl 5375
law 5390
subst 5378 5375 228 5389 5391
subst 1909 5375 593 5376 5392
refl 229
law 5394
subst 5374 228 593 5393 5395
subst 5316 5361 5327 5373 5396
subst 5316 5327 5328 5360 5397
subst 5325 147 8 5326 5398
subst 5316 119 20 5324 5399
mp 2023 5315 5400
intro 5401
mp 2031 244 5402
intro 5403
gen 5404
mp 150 5314 5405
intro 5406
dne 5407
mp 2026 244 5408
intro 5409
= 96 97
subst 243 0 1 244 2518
= 0 2826
refl 1062
law 5414
subst 5413 1062 20 1064 5415
subst 5411 1 0 5412 5416
subst 983 28 8 244 5417
mp 40 244 5418
intro 5419
dne 5420
mp 2026 244 5421
intro 5422
mp 146 5410 5423
intro 5424
dne 5425
mp 2026 244 5426
intro 5427
gen 5428
mp 91 244 5429
intro 5430
dne 5431
intro 5432
intro 5433
gen 5434
gen 5435
mp 170 5312 5436
intro 5437
= 11 130
imp 5439 83
all 5440
imp 5441 83
imp 182 5442
all 5443
imp 160 5444
all 5445
imp 86 83
= 11 1
imp 5448 83
all 5449
imp 5450 83
imp 5447 5451
all 5452
ind 160
spec 86 0 244
mp 86 244 5455
intro 5456
dne 5457
intro 5458
gen 5459
mp 5453 5454 5460
= 11 281
imp 5462 83
all 5463
imp 5464 83
spec 137 0 244
spec 136 20 5466
imp 4191 83
imp 5468 2534
spec 5469 0 244
= 2027 9
imp 5471 83
all 5472
imp 5473 83
imp 4191 5474
spec 137 20 244
spec 5475 0 5476
mp 105 5477 244
subst 2075 147 8 5326 5478
mp 2026 244 5479
intro 5480
mp 5261 5470 5481
mp 255 5467 5482
subst 5465 147 8 5326 5483
mp 2468 244 5484
intro 5485
gen 5486
mp 150 5314 5487
intro 5488
dne 5489
mp 5442 244 5490
intro 5491
spec 86 9 244
subst 2022 1 0 5412 5493
mp 5442 244 5494
intro 5495
mp 146 5492 5496
intro 5497
dne 5498
intro 5499
gen 5500
intro 5501
gen 5502
mp 5446 5461 5503
mp 161 5438 5504
intro 5505
= 147 1
imp 5507 83
= 9 147
imp 5509 83
all 5510
imp 5511 83
imp 5508 5512
imp 152 5513
all 5514
imp 1950 83
= 1 147
imp 5517 83
all 5518
imp 5519 83
imp 5516 5520
ind 152
mp 1950 244 1956
intro 5523
dne 5524
intro 5525
mp 5521 5522 5526
= 147 147
spec 5510 0 244
refl 147
law 5530
mp 5528 5529 5531
intro 5532
intro 5533
intro 5534
gen 5535
mp 5515 5527 5536
mp 153 5506 5537
intro 5538
nz 0
law 5540
+ 8 147
= 5542 1297
+ 0 9
= 5544 2
= 9 1
imp 5545 5546
+ 0 130
= 5548 16
imp 5549 2071
all 5550
spec 49 147 244
spec 5551 1 5552
spec 5547 8 5553
+ 20 9
= 5555 0
+ 130 8
= 5557 0
= 0 1062
refl 1297
law 5560
subst 5559 1297 8 1299 5561
subst 5558 8 1297 5562 244
+ 54 16
= 0 5557
+ 835 8
= 5566 0
+ 54 21
= 5568 196
= 28 45
spec 18 8 244
spec 5570 0 5571
refl 5367
law 5573
subst 5569 11 16 5572 5574
+ 835 0
+ 54 28
= 5576 5577
spec 5369 8 5370
spec 5578 0 5579
subst 5567 5367 5564 5575 5580
= 5557 16
spec 5570 54 5571
+ 20 54
= 0 5584
= 5584 0
s 1062
= 5587 147
refl 5213
law 5589
subst 5588 1297 8 1299 5590
addS 8 1
law 5592
subst 5586 5213 9 5591 5593
refl 5209
law 5595
subst 5585 5209 9 5594 5596
subst 635 5209 1167 5583 5597
refl 10
law 5599
subst 5582 9 1167 5598 5600
subst 5558 5366 5564 5581 5601
subst 5565 10 5564 5602 5600
+ 8 196
+ 20 1167
= 5605 0
+ 20 196
= 5607 5577
+ 96 11
+ 8 97
= 5609 5610
all 5611
spec 37 8 244
spec 5612 54 5613
spec 5608 0 5614
subst 5606 5367 5564 5575 5615
= 5555 28
refl 5542
law 5618
subst 5617 147 196 5224 5619
subst 5556 5604 5564 5616 5620
subst 5556 5564 10 5603 5621
subst 5556 10 1297 5563 5622
mp 5543 5554 5623
mp 5507 5541 5624
mp 83 244 5625
intro 5626
gen 5627
mp 141 244 5628
intro 5629
dne 5630
intro 5631
gen 5632
mp 144 5539 5633
intro 5634
= 229 130
imp 5636 83
all 5637
imp 5638 83
spec 5637 0 244
= 270 147
= 0 119
refl 28
law 5643
subst 5642 28 8 244 5644
subst 238 8 28 5645 2080
+ 54 45
s 28
s 119
= 0 5649
= 5649 0
+ 45 54
+ 8 96
+ 5653 54
= 5654 0
+ 0 835
= 5604 5367
spec 37 0 244
spec 36 54 5658
spec 5657 20 5659
+ 0 5584
+ 8 5375
= 5662 11
= 97 5232
spec 18 20 244
spec 5664 54 5665
refl 5661
law 5667
subst 5663 5584 835 5666 5668
+ 5653 0
= 5670 5610
spec 26 0 244
spec 25 20 5672
spec 5671 54 5673
subst 5655 5661 5656 5669 5674
subst 5655 5656 5647 5660 5675
s 45
= 0 5654
+ 45 1
s 5679
+ 5653 1
s 5681
= 5682 147
add0 45
law 5684
refl 5680
law 5686
subst 5683 5679 45 5685 5687
addS 45 1
law 5689
subst 5655 5680 5677 5688 5690
refl 5652
law 5692
subst 5678 5652 5677 5691 5693
= 5649 147
spec 5664 0 5665
refl 5648
law 5697
subst 5695 28 45 5696 5698
subst 5651 5677 5652 5694 5699
subst 5651 5652 5647 5676 5700
subst 5650 5648 5647 5701 5698
+ 593 8
= 5703 0
+ 54 119
= 5705 196
refl 5577
law 5707
subst 5706 28 45 5696 5708
= 5361 5335
spec 5369 20 5370
spec 5710 0 5711
subst 5704 5577 5647 5709 5712
= 270 16
= 0 5375
= 5375 0
= 5380 147
refl 5587
law 5718
subst 5717 1062 20 1064 5719
addS 20 1
law 5721
subst 5716 5587 130 5720 5722
refl 5584
law 5724
subst 5715 5584 130 5723 5725
subst 641 5584 835 5666 5726
refl 131
law 5728
subst 5714 130 835 5727 5729
subst 658 5576 5647 5713 5730
subst 658 5647 5648 5702 5731
subst 5641 28 8 5646 5732
mp 132 5640 5733
intro 5734
mp 5639 244 5735
intro 5736
gen 5737
mp 91 244 5738
intro 5739
dne 5740
intro 5741
gen 5742
gen 5743
mp 138 5635 5744
intro 5745
= 4131 117
imp 5747 83
all 5748
imp 5749 83
= 4146 3629
imp 5751 83
all 5752
imp 5753 83
+ 3629 11
= 5755 117
spec 5752 11 244
+ 4145 21
= 5758 5232
= 0 207
= 0 2801
refl 3409
law 5762
subst 5761 3409 111 244 5763
refl 111
law 5765
subst 5760 111 3409 5764 5766
= 5758 3408
= 0 2044
refl 97
law 5770
subst 5769 97 20 244 5771
subst 5317 20 97 5772 5323
= 5758 0
+ 96 207
+ 8 5775
+ 0 5776
+ 3409 97
+ 2801 2044
= 0 5779
= 5779 0
+ 8 207
+ 5782 5232
+ 20 206
+ 8 111
+ 5784 5785
= 5786 0
+ 0 5775
+ 8 5788
spec 5612 0 5613
spec 35 5775 5790
+ 207 5232
+ 8 5792
+ 206 5785
+ 20 5794
= 5795 28
= 5794 0
+ 0 3629
+ 8 4145
= 5799 11
+ 0 206
= 3403 5801
spec 18 207 244
spec 5802 96 5803
refl 5798
law 5805
subst 5800 3629 5775 5804 5806
+ 407 11
+ 8 3417
= 5808 5809
all 5810
spec 37 207 244
spec 5811 0 5812
spec 5133 96 5813
subst 5797 5798 5788 5807 5814
refl 5793
law 5816
subst 5796 5792 5788 5815 5817
+ 5784 0
+ 20 3403
= 5819 5820
= 4115 5609
all 5822
spec 26 8 244
spec 5823 207 5824
spec 5821 5232 5825
subst 5787 5793 5789 5818 5826
subst 5787 5789 5777 5791 5827
+ 5782 97
+ 5784 2044
= 5830 5819
refl 5829
law 5832
subst 5831 97 5232 5340 5833
+ 0 2044
= 5779 5835
spec 5802 8 5803
refl 5778
law 5838
subst 5836 3409 5782 5837 5839
subst 5781 5829 5783 5834 5840
subst 5781 5783 5777 5828 5841
subst 5780 5778 5777 5842 5839
+ 5775 16
+ 111 206
+ 5845 3458
= 5846 0
+ 0 5782
+ 96 5848
+ 8 5784
+ 111 5850
= 5851 0
+ 96 5782
+ 0 5853
+ 111 5784
+ 8 5855
= 5856 11
+ 111 28
+ 20 112
= 5858 5859
spec 5350 8 5351
spec 5860 207 5861
refl 5854
law 5863
subst 5857 5853 5776 5862 5864
+ 111 11
+ 8 112
= 5866 5867
spec 5350 0 5351
spec 5868 5782 5869
subst 5852 5854 5777 5865 5870
+ 207 16
+ 96 5872
+ 206 3458
+ 111 5874
= 5875 112
= 5874 0
+ 0 3409
+ 8 2801
= 5879 11
refl 5878
law 5881
subst 5880 3409 5782 5837 5882
spec 5133 8 5813
subst 5877 5878 5848 5883 5884
refl 5873
law 5886
subst 5876 5872 5848 5885 5887
+ 5845 0
+ 111 3403
= 5889 5890
+ 3409 0
= 5892 5347
all 5893
spec 26 96 244
spec 5894 207 5895
spec 5891 16 5896
subst 5847 5873 5849 5888 5897
subst 5847 5849 5777 5871 5898
+ 5775 11
+ 5845 21
= 5901 5889
refl 5900
law 5903
subst 5902 11 16 5572 5904
+ 0 21
= 5758 5906
refl 5755
law 5908
subst 5907 3629 5775 5804 5909
subst 5774 5900 5844 5905 5910
subst 5774 5844 5777 5899 5911
subst 5774 5777 5778 5843 5912
subst 5768 97 20 5773 5913
subst 5759 3409 111 5767 5914
mp 5756 5757 5915
intro 5916
mp 5754 244 5917
intro 5918
gen 5919
mp 100 244 5920
intro 5921
dne 5922
mp 5750 244 5923
intro 5924
gen 5925
mp 115 244 5926
intro 5927
dne 5928
intro 5929
intro 5930
gen 5931
gen 5932
gen 5933
gen 5934
mp 129 5746 5935
intro 5936
= 112 20
imp 5938 83
all 5939
imp 5940 83
= 5866 20
spec 2494 11 244
+ 207 21
= 5944 0
= 5944 16
= 0 111
= 0 2497
refl 2044
law 5949
subst 5948 2044 96 244 5950
refl 96
law 5952
subst 5947 96 2044 5951 5953
+ 0 5785
+ 2044 0
+ 2497 8
= 0 5957
= 5957 0
+ 5785 0
+ 20 207
+ 5961 8
= 5962 0
+ 8 5157
spec 35 111 5790
+ 20 3409
= 5966 28
spec 5033 0 5034
refl 5867
law 5969
subst 5967 112 5157 5968 5970
+ 5961 0
+ 20 2492
= 5972 5973
spec 5823 111 5824
spec 5974 0 5975
subst 5963 5867 5964 5971 5976
subst 5963 5964 5955 5965 5977
= 5957 16
spec 5033 8 5034
refl 5956
law 5981
subst 5979 2044 5785 5980 5982
subst 5959 5960 5955 5978 5983
subst 5958 5956 5955 5984 5982
+ 111 16
+ 207 3458
= 5987 0
+ 8 2497
= 5989 11
refl 5835
law 5991
subst 5990 2044 5785 5980 5992
spec 5134 0 5135
spec 5349 8 5994
subst 5988 5835 5955 5993 5995
= 5944 2492
refl 5866
law 5998
subst 5997 11 16 5572 5999
subst 5945 5986 5955 5996 6000
subst 5945 5955 5956 5985 6001
subst 5946 2044 96 5954 6002
subst 5945 97 20 5773 6003
mp 5942 5943 6004
intro 6005
mp 2496 244 6006
intro 6007
gen 6008
mp 100 244 6009
intro 6010
dne 6011
mp 5941 244 6012
intro 6013
gen 6014
mp 100 244 6015
intro 6016
dne 6017
intro 6018
intro 6019
gen 6020
gen 6021
gen 6022
mp 110 5937 6023
intro 6024
= 1297 0
spec 90 1 244
= 1062 0
subst 6028 8 0 244 1299
mp 6026 6027 6029
intro 6030
intro 6031
gen 6032
gen 6033
mp 95 6025 6034
intro 6035
spec 84 0 244
mp 6 6037 5192
intro 6038
gen 6039
mp 87 6036 6040
intro 6041
* 188 8
= 6043 0
* 0 21
* 8 188
= 6046 0
* 0 20
+ 6048 64
* 8 96
* 8 20
+ 6050 6051
= 6052 0
+ 70 64
+ 4993 6051
= 6055 4995
spec 66 0 244
spec 65 8 6057
refl 6054
law 6059
subst 6056 64 59 6058 6060
+ 0 6051
= 6052 6062
spec 65 20 6057
refl 6049
law 6065
subst 6063 6048 70 6064 6066
subst 6053 6054 77 6061 6067
* 8 97
+ 6050 59
= 6069 6070
spec 74 0 244
spec 73 20 6072
spec 6071 8 6073
subst 6047 6049 77 6068 6074
* 188 0
* 0 188
= 6076 6077
spec 66 21 244
spec 6078 0 6079
subst 6044 6045 77 6075 6080
gen 6081
gen 6082
gen 6083
mp 81 6042 6084
intro 6085
* 20 5542
* 20 147
+ 69 6088
= 6087 6089
imp 72 6090
all 6091
* 8 2
* 8 1
+ 59 6094
= 6093 6095
ind 72
* 20 1297
= 6098 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 6102 6103
* 20 1
= 0 6105
mul0 8
law 6107
refl 6094
law 6109
subst 6106 6094 1 6108 6110
refl 6101
law 6112
subst 6104 1 6094 6111 6113
= 0 6102
add0 59
law 6116
subst 6115 6101 59 6117 6113
subst 6100 6101 6095 6114 6118
= 6098 70
refl 6093
law 6121
subst 6120 2 0 1120 6122
subst 6099 59 6095 6119 6123
mp 6096 6097 6124
* 96 5555
= 6126 0
* 20 12
s 21
* 96 6129
= 6130 0
+ 68 20
* 96 21
+ 6133 96
= 6134 0
+ 71 20
* 96 20
+ 6137 4993
+ 6138 96
= 6139 0
+ 70 20
+ 69 6141
+ 4993 96
+ 6137 6143
+ 6137 0
= 6144 6145
* 96 9
= 0 6147
mulS 20 0
law 6149
refl 6088
law 6151
subst 6148 6088 6141 6150 6152
refl 6142
law 6154
subst 6146 6141 6088 6153 6155
+ 6138 0
+ 6137 4995
= 6157 6158
* 111 96
+ 6160 8
+ 6161 0
+ 6160 11
= 6162 6163
all 6164
spec 26 69 244
spec 6165 70 6166
spec 6159 20 6167
subst 6140 6142 6089 6156 6168
= 6134 5232
refl 6132
law 6171
subst 6170 68 71 244 6172
subst 6135 6136 6089 6169 6173
mulS 20 11
law 6175
subst 6131 6132 6089 6174 6176
* 96 0
= 6126 6178
addS 8 0
law 6180
refl 6087
law 6182
subst 6179 5542 12 6181 6183
subst 6127 6128 6089 6177 6184
intro 6185
gen 6186
mp 6092 6125 6187
gen 6188
gen 6189
mp 75 6086 6190
intro 6191
* 8 147
* 147 8
= 6193 6194
imp 65 6195
all 6196
* 0 1
= 6198 51
ind 65
= 6094 0
= 0 339
refl 51
law 6203
subst 6202 51 1 1104 6204
mul0 0
law 6206
subst 6201 1 51 6205 6207
mp 6199 6200 6208
* 20 9
= 6210 0
+ 59 8
+ 69 20
= 6213 0
+ 64 8
* 9 20
= 0 6216
spec 62 0 244
spec 61 8 6218
refl 6194
law 6220
subst 6217 6194 6215 6219 6221
= 6213 45
refl 6212
law 6224
subst 6223 59 64 244 6225
subst 6214 6215 6194 6222 6226
mulS 8 0
law 6228
subst 6211 6212 6194 6227 6229
intro 6230
gen 6231
mp 6197 6209 6232
gen 6233
mp 67 6192 6234
intro 6235
* 9 147
+ 6193 147
= 6237 6238
imp 61 6239
all 6240
* 147 1
+ 6198 1
= 6242 6243
ind 61
* 9 1
= 6246 0
+ 6094 1
= 0 6248
add0 6198
law 6250
refl 6243
law 6252
subst 6249 6243 6198 6251 6253
= 0 6094
refl 6198
law 6256
subst 6255 6198 1 6207 6257
subst 1510 6198 6243 6254 6258
mul0 147
law 6260
subst 6247 1 6243 6259 6261
mp 6244 6245 6262
* 130 9
= 6264 0
+ 58 9
* 130 8
+ 6267 130
= 6268 0
+ 60 9
+ 69 8
+ 6271 130
= 6272 0
+ 60 8
s 6274
+ 6271 20
s 6276
= 6277 0
+ 6212 0
s 6279
+ 6213 8
s 6281
= 6282 0
+ 6212 147
+ 6213 9
= 6285 5544
= 0 6210
refl 6193
law 6288
subst 6287 6193 6212 6229 6289
refl 6284
law 6291
subst 6286 6212 6193 6290 6292
= 0 6285
addS 6212 0
law 6295
subst 6294 6284 6280 6296 6292
subst 6283 6284 6238 6293 6297
= 6277 147
+ 6271 0
+ 6103 8
= 6300 6301
+ 6137 8
+ 6303 0
+ 6145 8
= 6304 6305
all 6306
spec 32 59 244
spec 6307 0 6308
spec 6302 8 6309
refl 6275
law 6311
subst 6299 6274 6279 6310 6312
subst 6278 6280 6238 6298 6313
addS 60 8
law 6315
subst 6273 6275 6238 6314 6316
= 6268 5548
refl 6266
law 6319
subst 6318 58 60 244 6320
subst 6269 6270 6238 6317 6321
mulS 9 0
law 6323
subst 6265 6266 6238 6322 6324
intro 6325
gen 6326
mp 6241 6263 6327
gen 6328
mp 63 6236 6329
intro 6330
* 54 147
= 6332 147
imp 56 6333
all 6334
* 54 1
= 6336 1
ind 56
mul0 54
law 6339
mp 6337 6338 6340
* 54 9
= 6342 0
+ 329 54
= 6344 0
s 2756
+ 329 1
s 6347
= 6348 0
s 55
s 329
= 6351 147
refl 6350
law 6353
subst 6352 55 0 244 6354
= 6348 147
add0 55
law 6357
refl 6346
law 6359
subst 6356 2756 55 6358 6360
subst 6349 6350 147 6355 6361
addS 55 1
law 6363
subst 6345 6346 147 6362 6364
mulS 54 0
law 6366
subst 6343 2758 147 6365 6367
intro 6368
gen 6369
mp 6335 6341 6370
mp 57 6331 6371
intro 6372
* 1 147
= 6374 1
imp 52 6375
all 6376
* 1 1
= 6378 1
ind 52
mul0 1
law 6381
mp 6379 6380 6382
* 1 9
= 6384 0
+ 339 1
= 6386 0
add0 51
law 6388
subst 6387 51 1 244 6389
mulS 1 0
law 6391
subst 6385 787 1 6390 6392
intro 6393
gen 6394
mp 6377 6383 6395
mp 53 6373 6396
intro 6397
= 97 28
= 96 20
imp 6399 6400
= 112 11
imp 6402 1914
all 6403
spec 43 20 244
spec 6404 8 6405
spec 6401 0 6406
= 5653 0
spec 17 8 5207
subst 6408 16 11 6409 244
subst 3641 45 11 6410 5696
mp 39 6407 6411
intro 6412
gen 6413
gen 6414
gen 6415
mp 50 6398 6416
intro 6417
+ 20 147
= 6419 5542
imp 6420 40
imp 41 6421
all 6422
= 1297 2
imp 6424 88
ind 41
subst 6028 2 0 1120 244
subst 187 1297 0 6427 5562
intro 6428
mp 6425 6426 6429
= 5648 12
inj 28 11
law 6432
+ 96 9
= 6434 0
subst 6435 5542 12 6181 244
= 0 6434
addS 20 0
law 6438
refl 6419
law 6440
subst 6437 6419 5648 6439 6441
subst 5651 6419 12 6436 6442
mp 6431 6433 6443
mp 39 244 6444
intro 6445
intro 6446
gen 6447
mp 6423 6430 6448
gen 6449
gen 6450
mp 44 6418 6451
intro 6452
+ 96 21
= 6454 0
+ 188 8
= 6456 0
+ 20 97
= 4454 6458
spec 5823 20 5824
spec 6459 0 6460
= 6456 16
spec 5664 8 5665
refl 22
law 6464
subst 6462 21 3458 6463 6465
subst 6457 3459 34 6461 6466
= 0 6456
+ 188 0
+ 96 28
= 6469 6470
= 5956 5866
all 6472
spec 26 20 244
spec 6473 8 6474
spec 6471 0 6475
subst 6468 22 23 6476 6465
subst 6455 22 34 6467 6477
gen 6478
gen 6479
gen 6480
mp 38 6453 6481
intro 6482
+ 20 16
= 0 4208
spec 6473 0 6474
spec 5822 8 6486
refl 29
law 6488
subst 6485 29 6484 6487 6489
= 6454 97
refl 23
law 6492
subst 6491 11 16 5572 6493
subst 6455 6484 29 6490 6494
subst 6457 23 29 6495 6476
gen 6496
gen 6497
gen 6498
mp 33 6483 6499
intro 6500
+ 21 147
+ 20 5542
= 6502 6503
imp 24 6504
all 6505
+ 11 1
+ 8 2
= 6507 6508
ind 24
+ 21 1
= 6511 0
= 21 28
= 0 1297
refl 2
law 6515
subst 6514 2 0 1120 6516
refl 11
law 6518
subst 6513 0 2 6517 6519
add0 11
law 6521
subst 6512 11 6508 6520 6522
mp 6509 6510 6523
+ 188 9
= 6525 0
s 22
s 6456
= 6528 0
s 23
s 6454
= 6531 0
+ 20 12
+ 96 6129
= 6534 97
= 0 5555
subst 6536 5542 12 6181 5619
refl 6533
law 6538
subst 6535 12 5542 6537 6539
= 0 6534
addS 20 11
law 6542
subst 6541 6533 6530 6543 6539
subst 6532 6533 6503 6540 6544
= 6528 147
refl 6527
law 6547
subst 6546 22 23 244 6548
subst 6529 6530 6503 6545 6549
addS 21 0
law 6551
subst 6526 6527 6503 6550 6552
intro 6553
gen 6554
mp 6506 6524 6555
gen 6556
gen 6557
mp 27 6501 6558
intro 6559
+ 147 8
= 5542 6561
imp 17 6562
all 6563
= 2 5
ind 17
= 0 1291
refl 5
law 6568
subst 6567 5 0 5192 6569
subst 6026 0 5 6570 1120
mp 6565 6566 6571
= 6129 0
s 16
+ 9 20
= 0 6575
spec 14 0 244
spec 13 8 6577
refl 6561
law 6579
subst 6576 6561 6574 6578 6580
= 6129 147
refl 12
law 6583
subst 6582 11 16 244 6584
subst 6573 6574 6561 6581 6585
subst 5556 12 6561 6586 6181
intro 6587
gen 6588
mp 6564 6572 6589
gen 6590
mp 19 6560 6591
intro 6592
+ 9 147
s 5542
= 6594 6595
imp 13 6596
all 6597
+ 147 1
= 6599 5212
ind 13
+ 9 1
= 6602 0
subst 5509 0 2 6517 5531
add0 147
law 6605
subst 6603 147 5212 6604 6606
mp 6600 6601 6607
+ 130 9
= 6609 0
s 10
s 5557
= 6612 0
s 12
s 6129
= 6615 147
refl 6614
law 6617
subst 6616 12 5542 6537 6618
= 6612 147
refl 6611
law 6621
subst 6620 10 12 244 6622
subst 6613 6614 6595 6619 6623
addS 9 0
law 6625
subst 6610 6611 6595 6624 6626
intro 6627
gen 6628
mp 6598 6608 6629
gen 6630
mp 15 6593 6631
intro 6632
+ 1 147
= 6634 147
imp 6 6635
all 6636
ind 6
mp 574 6638 1070
+ 1 9
= 6640 0
s 5
s 1291
= 6643 147
refl 6642
law 6645
subst 6644 5 0 244 6646
addS 1 0
law 6648
subst 6641 6642 147 6647 6649
intro 6650
gen 6651
mp 6637 6639 6652
mp 7 6633 6653
intro 6654
gen 1120
mp 4 6655 6656"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → (n3 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = (Nat.succ n1)))) → (n3 = n2))))))) :=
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
