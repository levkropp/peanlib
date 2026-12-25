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
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 1 3
= 11 3
imp 10 12
all 13"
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
= 5 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 8 0
= 28 8
imp 101 95
all 102
imp 103 95
imp 100 104
all 105
all 106
v n3
+ 108 0
= 109 20
imp 110 95
all 111
imp 112 95
= 109 8
imp 114 95
all 115
imp 116 95
imp 104 117
imp 113 118
all 119
all 120
all 121
s 20
+ 123 0
= 124 9
imp 125 95
all 126
imp 127 95
imp 104 128
all 129
all 130
= 10 8
imp 132 95
all 133
imp 134 95
imp 135 95
all 136
= 0 1
imp 138 95
s 0
= 8 140
imp 141 95
all 142
imp 143 95
imp 139 144
all 145
imp 104 95
= 11 20
imp 148 95
all 149
imp 150 95
imp 147 151
all 152
all 153
imp 100 95
= 124 8
imp 156 95
all 157
imp 158 95
imp 155 159
imp 104 160
all 161
all 162
imp 151 100
imp 104 164
all 165
all 166
= 10 20
imp 168 95
all 169
imp 170 95
imp 147 171
all 172
all 173
imp 159 95
imp 175 151
all 176
all 177
= 108 8
= 20 0
+ 108 20
= 181 11
imp 180 182
imp 179 183
all 184
all 185
all 186
all 187
+ 57 0
= 140 189
all 190
* 1 20
+ 192 0
= 8 193
imp 100 194
all 195
all 196
all 197
* 108 20
= 199 65
imp 180 200
imp 179 201
all 202
all 203
all 204
all 205
v n5
v n4
* 207 208
= 209 20
* 207 108
= 211 8
* 208 0
+ 213 108
* 207 214
+ 76 8
= 215 216
imp 212 217
imp 210 218
all 219
all 220
all 221
all 222
all 223
all 224
v n6
+ 226 207
= 227 20
+ 208 108
= 229 8
* 226 0
+ 231 208
* 207 0
+ 233 108
+ 232 234
= 235 216
imp 230 236
imp 228 237
all 238
all 239
all 240
all 241
all 242
all 243
all 244
* 57 8
= 11 246
imp 247 95
all 248
imp 249 95
+ 246 0
= 251 8
imp 252 95
all 253
imp 254 95
* 57 20
+ 256 0
= 257 8
imp 258 95
all 259
imp 260 95
= 11 256
imp 262 95
all 263
imp 264 95
= 246 0
imp 265 266
imp 261 267
hyp
spec 166 61 269
spec 268 0 270
= 10 246
imp 272 95
all 273
imp 274 95
imp 275 95
spec 177 0 269
spec 176 61 277
s 246
+ 279 0
= 280 246
imp 281 95
all 282
imp 283 95
spec 136 61 269
= 280 9
imp 286 95
all 287
imp 288 95
s 256
+ 290 0
= 291 123
imp 292 95
all 293
imp 294 95
= 291 8
imp 296 95
all 297
imp 298 95
imp 159 299
imp 295 300
* 57 108
s 302
+ 303 0
= 304 20
imp 305 95
all 306
imp 307 95
= 304 8
imp 309 95
all 310
imp 311 95
imp 104 312
imp 308 313
all 314
s 61
spec 121 316 269
spec 315 140 317
spec 301 61 318
+ 316 1
= 320 140
spec 287 1 269
+ 279 1
= 323 0
+ 61 57
= 0 9
= 9 0
+ 57 8
= 328 0
+ 54 57
+ 61 1
+ 330 331
+ 57 1
= 333 57
+ 1 57
= 335 57
= 332 325
imp 334 337
imp 336 338
= 333 8
+ 61 8
= 332 341
imp 340 342
imp 336 343
all 344
= 335 20
= 332 216
imp 340 347
imp 346 348
all 349
all 350
+ 57 108
= 352 8
+ 61 108
+ 330 354
= 355 216
imp 353 356
imp 346 357
all 358
all 359
all 360
+ 54 208
+ 362 354
= 363 216
imp 230 364
imp 346 365
all 366
all 367
all 368
all 369
+ 1 207
= 371 20
+ 362 234
= 373 216
imp 230 374
imp 372 375
all 376
all 377
all 378
all 379
all 380
spec 244 1 269
spec 381 57 382
spec 370 57 383
spec 361 1 384
spec 351 57 385
spec 345 57 386
spec 339 0 387
spec 6 57 269
mp 336 388 389
spec 3 57 269
mp 334 390 391
= 0 331
= 57 330
* 1 8
+ 395 57
= 57 396
+ 396 0
= 328 398
imp 100 399
imp 397 400
= 57 8
+ 57 20
= 403 11
imp 180 404
imp 402 405
all 406
all 407
spec 187 57 269
spec 408 0 409
spec 407 330 410
spec 401 331 411
= 57 57
= 57 0
+ 395 0
= 57 415
imp 414 416
spec 197 0 269
spec 196 57 418
spec 417 57 419
refl 57
law 421
mp 413 420 422
mp 394 412 423
+ 246 1
= 0 425
= 425 0
add0 0
law 428
= 425 2
spec 62 0 269
refl 331
law 432
subst 430 61 0 431 433
subst 427 2 0 429 434
subst 426 331 0 435 433
mp 393 424 436
subst 329 332 325 392 437
spec 190 0 269
subst 327 189 325 438 439
refl 140
law 441
subst 326 140 325 440 442
+ 54 1
+ 325 444
= 445 325
imp 334 446
imp 334 447
= 445 341
imp 340 449
imp 334 450
all 451
= 333 20
= 445 216
imp 340 454
imp 453 455
all 456
all 457
+ 54 108
+ 325 459
= 460 216
imp 353 461
imp 453 462
all 463
all 464
all 465
+ 61 208
+ 467 459
= 468 216
imp 230 469
imp 453 470
all 471
all 472
all 473
all 474
+ 57 207
= 476 20
+ 467 234
= 478 216
imp 230 479
imp 477 480
all 481
all 482
all 483
all 484
all 485
spec 244 57 269
spec 486 1 487
spec 475 57 488
spec 466 1 489
spec 458 57 490
spec 452 57 491
spec 448 0 492
mp 334 493 391
mp 334 494 391
= 1 444
= 316 325
+ 246 57
= 279 498
= 1 0
+ 498 0
= 323 501
imp 500 502
imp 499 503
= 290 8
+ 290 1
= 506 11
imp 500 507
imp 505 508
all 509
= 303 8
+ 303 20
= 512 11
imp 180 513
imp 511 514
all 515
all 516
spec 187 316 269
spec 517 1 518
spec 510 325 519
spec 504 444 520
= 279 0
+ 57 61
+ 57 246
= 524 0
= 61 331
= 524 398
imp 266 527
imp 397 528
= 256 0
+ 57 256
= 531 11
imp 530 532
imp 402 533
all 534
spec 408 61 409
spec 535 330 536
spec 529 331 537
mp 394 538 423
* 57 331
* 57 1
= 541 1
* 57 57
= 543 57
= 540 331
imp 542 545
imp 544 546
= 541 8
= 540 341
imp 548 549
imp 544 550
all 551
= 543 20
= 540 216
imp 548 554
imp 553 555
all 556
all 557
= 302 8
* 57 354
= 560 216
imp 559 561
imp 553 562
all 563
all 564
all 565
* 57 208
= 567 20
* 57 214
= 569 216
imp 559 570
imp 568 571
all 572
all 573
all 574
all 575
spec 224 57 269
spec 576 57 577
spec 566 1 578
spec 558 57 579
spec 552 1 580
spec 547 0 581
spec 59 57 269
mp 544 582 583
spec 52 57 269
mp 542 584 585
= 246 61
imp 100 587
imp 413 588
= 256 65
imp 180 590
imp 402 591
all 592
all 593
spec 205 57 269
spec 594 0 595
spec 593 57 596
spec 589 331 597
mp 413 598 422
mp 393 599 436
subst 266 540 331 586 600
mp 526 539 601
subst 525 332 325 392 602
spec 190 61 269
subst 522 523 325 603 604
mp 497 521 605
= 1 1
= 1 415
imp 500 608
spec 196 1 418
spec 609 1 610
refl 1
law 612
mp 607 611 613
mp 496 606 614
subst 324 445 325 495 615
subst 324 325 140 443 616
mp 321 322 617
intro 618
mp 289 319 619
mp 275 620 269
mp 284 285 621
intro 622
mp 276 278 623
mp 255 271 624
= 280 8
imp 626 95
all 627
imp 628 95
imp 629 95
imp 299 95
imp 631 265
spec 177 61 269
spec 632 0 633
spec 136 0 269
= 10 279
imp 636 95
all 637
imp 638 95
= 124 290
imp 640 95
all 641
imp 642 95
imp 299 159
imp 643 644
s 108
+ 646 0
= 647 20
imp 648 95
all 649
imp 650 95
= 647 8
imp 652 95
all 653
imp 654 95
imp 104 655
imp 651 656
all 657
spec 121 140 269
spec 658 316 659
spec 645 0 660
+ 140 1
= 662 316
spec 637 1 269
+ 9 1
= 665 0
= 0 279
refl 316
law 668
subst 667 316 325 605 669
= 140 325
= 9 498
= 665 501
imp 500 673
imp 672 674
= 123 8
+ 123 1
= 677 11
imp 500 678
imp 676 679
all 680
= 646 8
+ 646 20
= 683 11
imp 180 684
imp 682 685
all 686
all 687
spec 187 140 269
spec 688 1 689
spec 681 325 690
spec 675 444 691
mp 671 692 440
mp 496 693 614
subst 666 445 325 495 694
subst 666 325 316 670 695
mp 663 664 696
intro 697
mp 639 661 698
mp 629 699 269
mp 135 635 700
intro 701
mp 630 634 702
mp 250 625 703
intro 704
gen 705
intro 706
v n7
* 708 8
+ 709 207
* 226 8
+ 711 208
+ 710 712
= 713 0
* 227 0
+ 715 229
+ 708 226
* 717 8
+ 207 208
+ 718 719
= 720 0
+ 76 229
* 108 8
+ 723 719
+ 723 0
= 724 725
refl 722
law 727
subst 726 229 8 269 728
+ 70 719
= 720 730
refl 716
law 732
subst 731 227 20 269 733
subst 721 722 216 729 734
* 0 207
* 0 226
+ 108 208
+ 737 738
+ 736 739
= 0 720
+ 736 737
+ 742 738
* 8 226
* 8 708
+ 744 745
+ 746 0
+ 745 0
+ 744 748
= 747 749
* 20 708
+ 751 8
+ 752 0
+ 751 11
= 753 754
all 755
spec 26 736 269
spec 756 737 757
spec 750 738 758
+ 742 229
+ 746 719
= 761 747
+ 207 0
+ 0 207
= 763 764
spec 18 208 269
spec 765 108 766
refl 760
law 768
subst 762 229 738 767 769
+ 0 719
= 720 771
= 718 0
+ 207 226
* 774 0
+ 226 708
* 776 8
= 777 0
+ 233 231
+ 711 709
= 780 0
+ 736 231
+ 744 709
+ 744 0
= 783 784
* 708 0
* 0 708
= 786 787
spec 72 226 269
spec 788 0 789
refl 782
law 791
subst 785 231 737 790 792
+ 0 709
= 780 794
= 231 737
spec 72 207 269
spec 796 0 797
refl 779
law 799
subst 795 233 736 798 800
subst 781 782 742 793 801
* 776 0
+ 231 786
= 803 804
+ 708 8
* 806 0
+ 786 65
= 807 808
all 809
spec 86 207 269
spec 810 226 811
spec 805 0 812
subst 778 779 742 802 813
= 718 70
+ 708 0
+ 0 708
= 816 817
spec 18 226 269
spec 818 207 819
refl 715
law 821
subst 815 227 774 820 822
subst 773 775 742 814 823
subst 772 715 742 824 733
subst 721 760 743 770 825
subst 721 743 740 759 826
subst 741 716 740 827 733
+ 737 208
+ 736 108
+ 829 830
+ 745 207
+ 744 208
+ 832 833
= 834 0
+ 736 738
+ 737 836
+ 745 784
= 838 749
v n8
* 20 840
+ 841 11
+ 841 0
+ 8 843
= 842 844
all 845
spec 37 737 269
spec 846 736 847
spec 839 738 848
+ 208 830
+ 737 850
+ 207 833
+ 745 852
= 853 748
= 852 0
+ 736 229
+ 744 719
= 857 784
refl 856
law 859
subst 858 229 738 767 860
+ 207 784
+ 744 763
= 862 863
+ 226 11
+ 226 0
+ 8 866
= 865 867
all 868
spec 37 208 269
spec 869 736 870
spec 864 108 871
subst 855 856 836 861 872
refl 851
law 874
subst 854 850 836 873 875
+ 832 0
+ 745 763
= 877 878
+ 841 8
+ 880 0
= 881 842
all 882
spec 26 737 269
spec 883 208 884
spec 879 830 885
subst 835 851 837 876 886
subst 835 837 740 849 887
+ 829 234
+ 832 712
= 890 877
+ 0 208
= 712 892
refl 234
law 894
subst 893 233 736 798 895
refl 889
law 897
subst 891 234 830 896 898
+ 0 712
= 713 900
= 710 764
refl 232
law 903
subst 902 231 737 790 904
refl 235
law 906
subst 901 232 829 905 907
subst 714 889 831 899 908
subst 714 831 740 888 909
subst 714 740 716 828 910
subst 714 716 216 735 911
intro 912
intro 913
gen 914
gen 915
gen 916
gen 917
gen 918
gen 919
gen 920
mp 245 707 921
intro 922
* 207 8
+ 924 208
* 226 925
= 926 0
* 209 0
+ 928 211
* 226 207
* 930 8
* 226 208
+ 931 932
= 933 0
+ 76 211
+ 723 932
= 936 725
refl 935
law 938
subst 937 211 8 269 939
+ 70 932
= 933 941
refl 929
law 943
subst 942 209 20 269 944
subst 934 935 216 940 945
* 208 207
* 0 947
* 108 207
+ 948 949
= 0 933
+ 948 211
* 207 226
* 8 953
+ 954 932
+ 954 0
= 955 956
spec 796 108 797
refl 952
law 959
subst 957 211 949 958 960
+ 0 932
= 933 962
= 931 0
* 947 0
* 953 8
= 966 0
* 208 736
* 207 744
= 969 0
* 0 208
* 971 207
* 8 207
* 973 0
* 8 233
= 974 975
spec 92 0 269
spec 91 208 977
spec 976 207 978
* 213 207
* 924 226
= 981 737
= 233 736
spec 72 208 269
spec 983 0 984
refl 980
law 986
subst 982 213 971 985 987
= 0 981
* 924 0
* 207 65
= 990 991
* 711 0
* 226 65
= 993 994
all 995
spec 92 208 269
spec 996 0 997
spec 992 207 998
subst 989 980 968 999 987
subst 970 980 972 988 1000
subst 970 972 948 979 1001
* 208 233
* 207 711
= 1004 233
refl 1003
law 1006
subst 1005 233 736 798 1007
* 953 0
* 207 231
= 1009 1010
spec 996 207 997
spec 1011 0 1012
subst 967 1003 968 1008 1013
subst 967 968 948 1002 1014
= 931 70
spec 796 208 797
refl 928
law 1018
subst 1016 209 947 1017 1019
subst 964 965 948 1015 1020
subst 963 928 948 1021 944
subst 934 952 950 961 1022
subst 951 929 950 1023 944
+ 971 108
* 207 1025
+ 973 208
* 226 1027
= 1028 0
* 207 971
+ 1030 211
* 226 973
+ 1032 932
= 1033 0
= 1033 962
= 1032 0
* 0 209
* 8 930
= 1038 65
refl 1037
law 1040
subst 1039 209 947 1017 1041
* 736 208
* 744 0
* 8 231
= 1044 1045
spec 91 207 977
spec 1046 208 1047
* 233 208
* 711 207
= 1050 736
refl 1049
law 1052
subst 1051 233 736 798 1053
= 0 1050
* 709 0
* 708 65
= 1056 1057
all 1058
spec 92 207 269
spec 1059 0 1060
spec 995 208 1061
subst 1055 1049 1030 1062 1053
subst 1036 1049 1043 1054 1063
subst 1036 1043 1037 1048 1064
subst 1036 1037 948 1042 1065
refl 1031
law 1067
subst 1035 1030 948 1066 1068
subst 1034 952 950 961 1069
+ 973 0
* 226 1071
+ 1032 231
= 1072 1073
* 708 11
+ 709 786
= 1075 1076
all 1077
spec 80 207 269
spec 1078 971 1079
spec 1074 108 1080
subst 1029 1031 950 1070 1081
= 926 231
= 925 892
refl 214
law 1085
subst 1084 213 971 985 1086
refl 215
law 1088
subst 1083 214 1025 1087 1089
subst 927 1026 950 1082 1090
subst 927 950 929 1024 1091
subst 927 929 216 946 1092
intro 1093
intro 1094
gen 1095
gen 1096
gen 1097
gen 1098
gen 1099
gen 1100
mp 225 923 1101
intro 1102
* 208 108
= 1104 0
* 8 20
* 20 108
= 1107 76
refl 1106
law 1109
subst 1108 20 0 269 1110
* 0 108
= 1104 1112
refl 199
law 1114
subst 1113 108 8 269 1115
subst 1105 1106 65 1111 1116
intro 1117
intro 1118
gen 1119
gen 1120
gen 1121
gen 1122
mp 206 1103 1123
intro 1124
* 1 108
+ 1126 8
= 0 1127
= 1127 0
spec 6 0 269
= 1127 16
spec 55 20 269
refl 193
law 1133
subst 1131 192 1 1132 1134
subst 1129 5 0 1130 1135
subst 1128 193 0 1136 1134
subst 180 0 193 1137 269
intro 1138
gen 1139
gen 1140
gen 1141
mp 198 1125 1142
intro 1143
+ 0 57
spec 18 0 269
spec 17 57 1146
+ 8 57
= 0 1148
= 1148 0
s 2
+ 8 1
s 1152
= 1153 140
refl 1151
law 1155
subst 1154 2 0 429 1156
addS 0 1
law 1158
subst 1150 1151 140 1157 1159
refl 1145
law 1161
subst 1149 1145 140 1160 1162
subst 327 1145 189 1147 1163
gen 1164
mp 191 1144 1165
intro 1166
= 229 0
+ 8 20
+ 20 108
= 1170 28
refl 1169
law 1172
subst 1171 20 0 269 1173
+ 0 108
= 229 1175
refl 181
law 1177
subst 1176 108 8 269 1178
subst 1168 1169 11 1174 1179
intro 1180
intro 1181
gen 1182
gen 1183
gen 1184
gen 1185
mp 188 1167 1186
intro 1187
imp 151 95
spec 173 0 269
spec 172 8 1190
mp 1189 1191 269
mp 159 269 1192
intro 1193
dne 1194
intro 1195
gen 1196
gen 1197
mp 178 1188 1198
intro 1199
= 0 8
imp 1201 95
spec 162 0 269
spec 161 8 1203
imp 117 95
= 11 108
imp 1206 95
all 1207
imp 1208 95
imp 1205 1209
spec 153 8 269
spec 1210 0 1211
mp 147 1212 269
mp 151 1204 1213
imp 180 117
spec 106 8 269
spec 1215 0 1216
refl 0
law 1218
subst 1201 0 8 269 1219
mp 100 1217 1220
mp 104 269 1221
intro 1222
mp 1202 1214 1223
intro 1224
gen 1225
gen 1226
mp 174 1200 1227
intro 1228
= 124 20
imp 1230 95
all 1231
imp 1232 95
spec 136 8 269
s 208
+ 1235 0
= 1236 20
imp 1237 95
all 1238
imp 1239 95
= 1236 8
imp 1241 95
all 1242
imp 1243 95
imp 104 1244
imp 1240 1245
all 1246
spec 121 9 269
spec 1247 0 1248
spec 657 8 1249
imp 180 95
imp 1251 655
imp 117 1252
spec 162 8 269
spec 1253 0 1254
mp 104 1255 269
mp 155 1256 269
mp 159 1250 1257
mp 151 1258 269
mp 1233 1234 1259
intro 1260
dne 1261
intro 1262
intro 1263
gen 1264
gen 1265
mp 167 1229 1266
intro 1267
spec 145 0 269
mp 139 1269 269
= 1236 108
imp 1271 95
all 1272
imp 1273 95
spec 1272 0 269
+ 1235 8
= 1276 0
+ 108 8
= 0 108
+ 208 20
= 0 1280
refl 1278
law 1282
subst 1281 1278 20 269 1283
refl 20
law 1285
subst 1279 20 1278 1284 1286
+ 208 0
= 1276 1288
= 0 20
refl 8
law 1291
subst 1290 8 140 269 1292
+ 57 1175
+ 108 140
+ 208 9
= 0 1296
= 1296 0
+ 108 189
+ 208 328
= 1300 0
+ 57 109
+ 208 8
+ 57 1303
= 1304 189
= 1288 892
spec 18 108 269
spec 1306 0 1307
refl 1302
law 1309
subst 1305 109 1175 1308 1310
+ 208 189
+ 57 1288
= 1312 1313
+ 207 11
+ 8 763
= 1315 1316
all 1317
spec 37 108 269
spec 1318 57 1319
spec 1314 0 1320
subst 1301 1302 1294 1311 1321
= 1296 1288
refl 1295
law 1324
subst 1323 140 189 1164 1325
subst 1298 1299 1294 1322 1326
subst 1297 1295 1294 1327 1325
+ 352 0
+ 57 208
+ 1330 8
= 1331 0
+ 1330 0
= 1333 1313
+ 328 0
+ 57 11
= 1335 1336
all 1337
spec 26 57 269
spec 1338 108 1339
spec 1334 0 1340
subst 1332 1302 1294 1311 1341
= 1276 16
= 1235 0
+ 108 57
spec 1306 57 1307
+ 208 57
= 0 1347
= 1347 0
+ 108 1
s 1350
+ 208 1
s 1352
= 1353 140
add0 108
law 1355
refl 1351
law 1357
subst 1354 1350 108 1356 1358
addS 108 1
law 1360
subst 1349 1351 646 1359 1361
refl 1345
law 1363
subst 1348 1345 646 1362 1364
subst 1344 1345 352 1346 1365
refl 647
law 1367
subst 1343 646 352 1366 1368
subst 1277 1329 1294 1342 1369
subst 1277 1294 1295 1328 1370
subst 1289 140 8 1293 1371
subst 1277 1278 20 1287 1372
mp 648 1275 1373
intro 1374
mp 1274 269 1375
intro 1376
gen 1377
mp 143 1270 1378
intro 1379
dne 1380
mp 651 269 1381
intro 1382
= 108 0
= 108 109
subst 1201 0 1 269 1219
= 0 1350
+ 20 1
add0 20
law 1389
refl 1388
law 1391
subst 1387 1388 20 1390 1392
subst 1385 1 0 1386 1393
subst 1384 28 8 269 1394
mp 40 269 1395
intro 1396
dne 1397
mp 651 269 1398
intro 1399
mp 139 1383 1400
intro 1401
dne 1402
mp 651 269 1403
intro 1404
gen 1405
mp 103 269 1406
intro 1407
dne 1408
intro 1409
intro 1410
gen 1411
gen 1412
mp 163 1268 1413
intro 1414
= 11 123
imp 1416 95
all 1417
imp 1418 95
imp 175 1419
all 1420
imp 153 1421
all 1422
imp 98 95
= 11 1
imp 1425 95
all 1426
imp 1427 95
imp 1424 1428
all 1429
ind 153
spec 98 0 269
mp 98 269 1432
intro 1433
dne 1434
intro 1435
gen 1436
mp 1430 1431 1437
= 28 646
imp 1439 95
all 1440
imp 1441 95
= 11 1235
imp 1443 95
all 1444
imp 1445 95
spec 130 0 269
spec 129 20 1447
= 1288 8
imp 1449 95
all 1450
imp 1451 95
imp 1452 95
= 11 208
imp 1454 95
all 1455
imp 1456 95
imp 1453 1457
spec 1458 0 269
= 1236 9
imp 1460 95
all 1461
imp 1462 95
imp 1452 1463
spec 130 20 269
spec 1464 0 1465
mp 117 1466 269
subst 1244 140 8 1293 1467
mp 651 269 1468
intro 1469
mp 1205 1459 1470
mp 1209 1448 1471
subst 1446 140 8 1293 1472
mp 1442 269 1473
intro 1474
gen 1475
mp 143 1270 1476
intro 1477
dne 1478
mp 1419 269 1479
intro 1480
= 11 646
imp 1482 95
all 1483
imp 1484 95
spec 98 9 269
subst 1485 1 0 1386 1486
mp 1419 269 1487
intro 1488
mp 139 1481 1489
intro 1490
dne 1491
intro 1492
gen 1493
intro 1494
gen 1495
mp 1423 1438 1496
mp 154 1415 1497
intro 1498
= 140 1
imp 1500 95
= 9 140
imp 1502 95
all 1503
imp 1504 95
imp 1501 1505
imp 145 1506
all 1507
imp 607 95
= 1 140
imp 1510 95
all 1511
imp 1512 95
imp 1509 1513
ind 145
mp 607 269 613
intro 1516
dne 1517
intro 1518
mp 1514 1515 1519
= 140 140
spec 1503 0 269
mp 1521 1522 442
intro 1523
intro 1524
intro 1525
gen 1526
mp 1508 1520 1527
mp 146 1499 1528
intro 1529
nz 0
law 1531
+ 8 140
= 1533 1152
+ 0 9
= 1535 2
= 9 1
imp 1536 1537
+ 0 123
= 1539 16
imp 1540 676
all 1541
spec 49 140 269
spec 1542 1 1543
spec 1538 8 1544
+ 20 9
= 1546 0
+ 123 8
= 1548 0
= 0 1388
add0 8
law 1551
refl 1152
law 1553
subst 1550 1152 8 1552 1554
subst 1549 8 1152 1555 269
+ 57 16
= 0 1548
+ 403 8
= 1559 0
+ 57 21
= 1561 189
= 28 45
spec 18 8 269
spec 1563 0 1564
refl 1336
law 1566
subst 1562 11 16 1565 1567
+ 403 0
+ 57 28
= 1569 1570
spec 1338 8 1339
spec 1571 0 1572
subst 1560 1336 1557 1568 1573
= 1548 16
= 123 0
spec 1563 57 1564
+ 20 57
= 0 1578
= 1578 0
s 1388
= 1581 140
refl 1153
law 1583
subst 1582 1152 8 1552 1584
addS 8 1
law 1586
subst 1580 1153 9 1585 1587
refl 1148
law 1589
subst 1579 1148 9 1588 1590
subst 1576 1148 328 1577 1591
refl 10
law 1593
subst 1575 9 328 1592 1594
subst 1549 1335 1557 1574 1595
subst 1558 10 1557 1596 1594
+ 8 189
+ 20 328
= 1599 0
+ 20 189
= 1601 1570
+ 108 11
+ 8 109
= 1603 1604
all 1605
spec 37 8 269
spec 1606 57 1607
spec 1602 0 1608
subst 1600 1336 1557 1568 1609
= 1546 28
refl 1533
law 1612
subst 1611 140 189 1164 1613
subst 1547 1598 1557 1610 1614
subst 1547 1557 10 1597 1615
subst 1547 10 1152 1556 1616
mp 1534 1545 1617
mp 1500 1532 1618
mp 95 269 1619
intro 1620
gen 1621
mp 134 269 1622
intro 1623
dne 1624
intro 1625
gen 1626
mp 137 1530 1627
intro 1628
= 647 123
imp 1630 95
all 1631
imp 1632 95
spec 1631 0 269
+ 646 8
= 1635 140
= 0 1278
refl 28
law 1638
subst 1637 28 8 269 1639
subst 1290 8 28 1640 1292
= 1635 0
+ 57 45
s 28
s 1278
= 0 1645
= 1645 0
+ 45 57
+ 8 108
+ 1649 57
= 1650 0
+ 0 403
= 1598 1336
spec 37 0 269
spec 36 57 1654
spec 1653 20 1655
+ 0 1578
+ 8 1345
= 1658 11
= 109 1175
spec 18 20 269
spec 1660 57 1661
refl 1657
law 1663
subst 1659 1578 403 1662 1664
+ 1649 0
= 1666 1604
spec 26 0 269
spec 25 20 1668
spec 1667 57 1669
subst 1651 1657 1652 1665 1670
subst 1651 1652 1643 1656 1671
s 45
= 0 1650
+ 45 1
s 1675
+ 1649 1
s 1677
= 1678 140
add0 45
law 1680
refl 1676
law 1682
subst 1679 1675 45 1681 1683
addS 45 1
law 1685
subst 1651 1676 1673 1684 1686
refl 1648
law 1688
subst 1674 1648 1673 1687 1689
= 1645 140
spec 1660 0 1661
refl 1644
law 1693
subst 1691 28 45 1692 1694
subst 1647 1673 1648 1690 1695
subst 1647 1648 1643 1672 1696
subst 1646 1644 1643 1697 1694
+ 352 8
= 1699 0
+ 57 1278
= 1701 189
refl 1570
law 1703
subst 1702 28 45 1692 1704
= 1329 1302
spec 1338 20 1339
spec 1706 0 1707
subst 1700 1570 1643 1705 1708
= 1635 16
= 646 0
= 0 1345
= 1345 0
= 1351 140
refl 1581
law 1715
subst 1714 1388 20 1390 1716
addS 20 1
law 1718
subst 1713 1581 123 1717 1719
refl 1578
law 1721
subst 1712 1578 123 1720 1722
subst 1711 1578 403 1662 1723
refl 124
law 1725
subst 1710 123 403 1724 1726
subst 1642 1569 1643 1709 1727
subst 1642 1643 1644 1698 1728
subst 1636 28 8 1641 1729
mp 125 1634 1730
intro 1731
mp 1633 269 1732
intro 1733
gen 1734
mp 103 269 1735
intro 1736
dne 1737
intro 1738
gen 1739
gen 1740
mp 131 1629 1741
intro 1742
= 1288 20
imp 1744 95
all 1745
imp 1746 95
= 763 108
imp 1748 95
all 1749
imp 1750 95
+ 208 11
= 1752 20
spec 1749 11 269
+ 207 21
= 1755 0
= 0 1303
refl 109
law 1758
subst 1757 109 20 269 1759
subst 1279 20 109 1760 1286
= 1755 16
= 0 208
+ 207 20
= 0 1764
refl 1303
law 1766
subst 1765 1303 108 269 1767
refl 108
law 1769
subst 1763 108 1303 1768 1770
+ 8 208
+ 0 1772
+ 1303 0
+ 1764 8
= 0 1775
= 1775 0
+ 1772 0
+ 20 207
+ 1779 8
= 1780 0
+ 8 892
spec 1606 0 1607
spec 35 208 1783
+ 8 1288
+ 207 8
+ 20 1786
= 1787 28
spec 765 0 766
refl 1785
law 1790
subst 1788 1288 892 1789 1791
+ 1779 0
+ 20 763
= 1793 1794
+ 1278 0
= 1796 1603
all 1797
spec 26 8 269
spec 1798 208 1799
spec 1795 0 1800
subst 1781 1785 1782 1792 1801
subst 1781 1782 1773 1784 1802
= 1775 16
spec 765 8 766
refl 1774
law 1806
subst 1804 1303 1772 1805 1807
subst 1777 1778 1773 1803 1808
subst 1776 1774 1773 1809 1807
+ 208 16
+ 207 1169
= 1812 0
+ 0 1303
+ 8 1764
= 1815 11
refl 1814
law 1817
subst 1816 1303 1772 1805 1818
spec 869 0 870
spec 1317 8 1820
subst 1813 1814 1773 1819 1821
= 1755 763
refl 1752
law 1824
subst 1823 11 16 1565 1825
subst 1756 1811 1773 1822 1826
subst 1756 1773 1774 1810 1827
subst 1762 1303 108 1771 1828
subst 1756 109 20 1761 1829
mp 1753 1754 1830
intro 1831
mp 1751 269 1832
intro 1833
gen 1834
mp 112 269 1835
intro 1836
dne 1837
mp 1747 269 1838
intro 1839
gen 1840
mp 112 269 1841
intro 1842
dne 1843
intro 1844
intro 1845
gen 1846
gen 1847
gen 1848
mp 122 1743 1849
intro 1850
= 1152 0
spec 102 1 269
= 1388 0
subst 1854 8 0 269 1552
mp 1852 1853 1855
intro 1856
intro 1857
gen 1858
gen 1859
mp 107 1851 1860
intro 1861
spec 96 0 269
mp 6 1863 1130
intro 1864
gen 1865
mp 99 1862 1866
intro 1867
* 75 140
* 8 140
* 20 1870
= 1869 1871
imp 90 1872
all 1873
* 65 1
* 8 51
= 1875 1876
ind 90
* 75 1
= 1879 0
* 8 1
* 20 1
= 1882 76
= 0 1881
mul0 0
law 1885
refl 51
law 1887
subst 1884 51 1 1886 1888
refl 1881
law 1890
subst 1883 1 51 1889 1891
= 0 1882
mul0 8
law 1894
subst 1893 1881 1 1895 1891
subst 500 1881 1876 1892 1896
mul0 65
law 1898
subst 1880 1 1876 1897 1899
mp 1877 1878 1900
* 199 9
= 1902 0
+ 88 75
* 199 8
+ 1905 199
= 1906 0
+ 89 75
* 108 75
+ 1909 199
= 1910 0
+ 65 8
* 20 1912
+ 75 20
* 108 1914
* 108 0
= 1915 1916
* 20 9
= 0 1918
mulS 8 0
law 1920
refl 1870
law 1922
subst 1919 1870 1912 1921 1923
refl 1913
law 1925
subst 1917 1912 1870 1924 1926
= 0 1915
+ 75 0
* 108 1929
+ 1909 1916
= 1930 1931
* 208 11
* 208 8
+ 1934 213
= 1933 1935
all 1936
spec 80 20 269
spec 1937 65 1938
spec 1932 8 1939
subst 1928 1913 1908 1940 1926
subst 1911 1913 1871 1927 1941
+ 0 199
= 1906 1943
refl 1904
law 1945
subst 1944 88 89 269 1946
subst 1907 1908 1871 1942 1947
mulS 75 0
law 1949
subst 1903 1904 1871 1948 1950
intro 1951
gen 1952
mp 1874 1901 1953
gen 1954
gen 1955
mp 93 1868 1956
intro 1957
* 181 8
= 1959 0
* 0 21
* 8 181
= 1962 0
* 0 20
+ 1964 70
* 8 108
+ 1966 1106
= 1967 0
+ 76 70
+ 723 1106
= 1970 725
spec 72 0 269
spec 71 8 1972
refl 1969
law 1974
subst 1971 70 65 1973 1975
+ 0 1106
= 1967 1977
spec 71 20 1972
refl 1965
law 1980
subst 1978 1964 76 1979 1981
subst 1968 1969 83 1976 1982
* 8 109
+ 1966 65
= 1984 1985
spec 80 0 269
spec 79 20 1987
spec 1986 8 1988
subst 1963 1965 83 1983 1989
* 181 0
* 0 181
= 1991 1992
spec 72 21 269
spec 1993 0 1994
subst 1960 1961 83 1990 1995
gen 1996
gen 1997
gen 1998
mp 87 1958 1999
intro 2000
* 20 1533
* 20 140
+ 75 2003
= 2002 2004
imp 78 2005
all 2006
* 8 2
+ 65 1881
= 2008 2009
ind 78
* 20 1152
= 2012 0
= 75 0
+ 65 1
+ 75 1
= 2016 1929
refl 2015
law 2018
subst 2017 1 1881 1896 2019
= 0 2016
add0 65
law 2022
subst 2021 2015 65 2023 2019
subst 2014 2015 2009 2020 2024
= 2012 76
refl 2008
law 2027
subst 2026 2 0 429 2028
subst 2013 65 2009 2025 2029
mp 2010 2011 2030
* 108 1546
= 2032 0
* 20 12
s 21
* 108 2035
= 2036 0
+ 74 20
* 108 21
+ 2039 108
= 2040 0
+ 77 20
+ 199 723
+ 2043 108
= 2044 0
+ 76 20
+ 75 2046
+ 723 108
+ 199 2048
+ 199 0
= 2049 2050
* 108 9
= 0 2052
mulS 20 0
law 2054
refl 2003
law 2056
subst 2053 2003 2046 2055 2057
refl 2047
law 2059
subst 2051 2046 2003 2058 2060
+ 2043 0
+ 199 725
= 2062 2063
+ 1104 8
+ 2065 0
+ 1104 11
= 2066 2067
all 2068
spec 26 75 269
spec 2069 76 2070
spec 2064 20 2071
subst 2045 2047 2004 2061 2072
= 2040 1175
refl 2038
law 2075
subst 2074 74 77 269 2076
subst 2041 2042 2004 2073 2077
mulS 20 11
law 2079
subst 2037 2038 2004 2078 2080
= 2032 1916
addS 8 0
law 2083
refl 2002
law 2085
subst 2082 1533 12 2084 2086
subst 2033 2034 2004 2081 2087
intro 2088
gen 2089
mp 2007 2031 2090
gen 2091
gen 2092
mp 81 2001 2093
intro 2094
* 140 8
= 1870 2096
imp 71 2097
all 2098
= 51 54
ind 71
= 1881 0
= 0 395
spec 55 0 269
refl 54
law 2105
subst 2103 54 1 2104 2106
subst 2102 1 54 2107 1886
mp 2100 2101 2108
= 1918 0
= 1914 0
+ 70 8
* 9 20
= 0 2113
spec 68 0 269
spec 67 8 2115
refl 2096
law 2117
subst 2114 2096 2112 2116 2118
= 1914 45
refl 1912
law 2121
subst 2120 65 70 269 2122
subst 2111 2112 2096 2119 2123
subst 2110 1912 2096 2124 1921
intro 2125
gen 2126
mp 2099 2109 2127
gen 2128
mp 73 2095 2129
intro 2130
* 9 140
+ 1870 140
= 2132 2133
imp 67 2134
all 2135
* 140 1
+ 51 1
= 2137 2138
ind 67
* 9 1
= 2141 0
+ 1881 1
= 0 2143
add0 51
law 2145
refl 2138
law 2147
subst 2144 2138 51 2146 2148
subst 500 51 2138 2149 1889
mul0 140
law 2151
subst 2142 1 2138 2150 2152
mp 2139 2140 2153
* 123 9
= 2155 0
+ 64 9
* 123 8
+ 2158 123
= 2159 0
+ 66 9
+ 75 8
+ 2162 123
= 2163 0
+ 66 8
s 2165
+ 2162 20
s 2167
= 2168 0
+ 1912 0
s 2170
+ 1914 8
s 2172
= 2173 0
+ 1912 140
+ 1914 9
= 2176 1535
refl 2175
law 2178
subst 2177 1912 1870 1924 2179
= 0 2176
addS 1912 0
law 2182
subst 2181 2175 2171 2183 2179
subst 2174 2175 2133 2180 2184
= 2168 140
+ 2162 0
+ 1929 8
= 2187 2188
+ 199 8
+ 2190 0
+ 2050 8
= 2191 2192
all 2193
spec 32 65 269
spec 2194 0 2195
spec 2189 8 2196
refl 2166
law 2198
subst 2186 2165 2170 2197 2199
subst 2169 2171 2133 2185 2200
addS 66 8
law 2202
subst 2164 2166 2133 2201 2203
= 2159 1539
refl 2157
law 2206
subst 2205 64 66 269 2207
subst 2160 2161 2133 2204 2208
mulS 9 0
law 2210
subst 2156 2157 2133 2209 2211
intro 2212
gen 2213
mp 2136 2154 2214
gen 2215
mp 69 2131 2216
intro 2217
* 57 140
= 2219 140
imp 62 2220
all 2221
ind 62
mul0 57
law 2224
mp 542 2223 2225
* 57 9
= 2227 0
= 498 0
s 331
s 425
= 2231 0
= 279 140
subst 2233 61 0 269 669
= 2231 140
add0 61
law 2236
refl 2230
law 2238
subst 2235 331 61 2237 2239
subst 2232 316 140 2234 2240
addS 61 1
law 2242
subst 2229 2230 140 2241 2243
mulS 57 0
law 2245
subst 2228 325 140 2244 2246
intro 2247
gen 2248
mp 2222 2226 2249
mp 63 2218 2250
intro 2251
* 8 57
= 2253 0
+ 51 0
+ 1881 8
= 2256 0
= 2256 16
refl 2255
law 2259
subst 2258 51 1 1886 2260
subst 2257 5 0 1130 2261
mulS 0 1
law 2263
subst 2254 2255 0 2262 2264
gen 2265
mp 60 2252 2266
intro 2267
* 1 140
= 2269 1
imp 55 2270
all 2271
* 1 1
= 2273 1
ind 55
mul0 1
law 2276
mp 2274 2275 2277
* 1 9
= 2279 0
+ 395 1
= 2281 0
add0 54
law 2283
subst 2282 54 1 269 2284
mulS 1 0
law 2286
subst 2280 444 1 2285 2287
intro 2288
gen 2289
mp 2272 2278 2290
mp 56 2268 2291
intro 2292
gen 1886
mp 53 2293 2294
intro 2295
= 109 28
= 108 20
imp 2297 2298
= 1288 11
= 208 8
imp 2300 2301
all 2302
spec 43 20 269
spec 2303 8 2304
spec 2299 0 2305
= 1278 0
= 1649 0
spec 17 8 1146
subst 2308 16 11 2309 269
subst 2307 45 11 2310 1692
mp 39 2306 2311
intro 2312
gen 2313
gen 2314
gen 2315
mp 50 2296 2316
intro 2317
+ 20 140
= 2319 1533
imp 2320 40
imp 41 2321
all 2322
= 1152 2
imp 2324 100
ind 41
subst 1854 2 0 429 269
subst 180 1152 0 2327 1555
intro 2328
mp 2325 2326 2329
= 1644 12
inj 28 11
law 2332
+ 108 9
= 2334 0
subst 2335 1533 12 2084 269
= 0 2334
addS 20 0
law 2338
refl 2319
law 2340
subst 2337 2319 1644 2339 2341
subst 1647 2319 12 2336 2342
mp 2331 2333 2343
mp 39 269 2344
intro 2345
intro 2346
gen 2347
mp 2323 2330 2348
gen 2349
gen 2350
mp 44 2318 2351
intro 2352
+ 108 21
= 2354 0
+ 181 8
= 2356 0
+ 1169 0
+ 1170 0
+ 20 109
= 2359 2360
spec 1798 20 1799
spec 2361 0 2362
= 2356 16
spec 1660 8 1661
refl 22
law 2366
subst 2364 21 1169 2365 2367
subst 2357 2358 34 2363 2368
= 0 2356
+ 181 0
+ 108 28
= 2371 2372
= 1774 1752
all 2374
spec 26 20 269
spec 2375 8 2376
spec 2373 0 2377
subst 2370 22 23 2378 2367
subst 2355 22 34 2369 2379
gen 2380
gen 2381
gen 2382
mp 38 2353 2383
intro 2384
+ 20 16
+ 1278 20
= 0 2387
spec 2375 0 2376
spec 1797 8 2389
refl 29
law 2391
subst 2388 29 2386 2390 2392
= 2354 109
refl 23
law 2395
subst 2394 11 16 1565 2396
subst 2355 2386 29 2393 2397
subst 2357 23 29 2398 2378
gen 2399
gen 2400
gen 2401
mp 33 2385 2402
intro 2403
+ 21 140
+ 20 1533
= 2405 2406
imp 24 2407
all 2408
+ 11 1
+ 8 2
= 2410 2411
ind 24
+ 21 1
= 2414 0
= 21 28
= 0 1152
refl 2
law 2418
subst 2417 2 0 429 2419
refl 11
law 2421
subst 2416 0 2 2420 2422
add0 11
law 2424
subst 2415 11 2411 2423 2425
mp 2412 2413 2426
+ 181 9
= 2428 0
s 22
s 2356
= 2431 0
s 23
s 2354
= 2434 0
+ 20 12
+ 108 2035
= 2437 109
= 0 1546
subst 2439 1533 12 2084 1613
refl 2436
law 2441
subst 2438 12 1533 2440 2442
= 0 2437
addS 20 11
law 2445
subst 2444 2436 2433 2446 2442
subst 2435 2436 2406 2443 2447
= 2431 140
refl 2430
law 2450
subst 2449 22 23 269 2451
subst 2432 2433 2406 2448 2452
addS 21 0
law 2454
subst 2429 2430 2406 2453 2455
intro 2456
gen 2457
mp 2409 2427 2458
gen 2459
gen 2460
mp 27 2404 2461
intro 2462
+ 140 8
= 1533 2464
imp 17 2465
all 2466
= 2 5
ind 17
+ 1 8
= 0 2470
refl 5
law 2472
subst 2471 5 0 1130 2473
subst 1852 0 5 2474 429
mp 2468 2469 2475
= 2035 0
s 16
+ 9 20
= 0 2479
spec 14 0 269
spec 13 8 2481
refl 2464
law 2483
subst 2480 2464 2478 2482 2484
= 2035 140
refl 12
law 2487
subst 2486 11 16 269 2488
subst 2477 2478 2464 2485 2489
subst 1547 12 2464 2490 2084
intro 2491
gen 2492
mp 2467 2476 2493
gen 2494
mp 19 2463 2495
intro 2496
+ 9 140
s 1533
= 2498 2499
imp 13 2500
all 2501
= 662 1151
ind 13
subst 1502 0 2 2420 442
add0 140
law 2506
subst 666 140 1151 2505 2507
mp 2503 2504 2508
+ 123 9
= 2510 0
s 10
s 1548
= 2513 0
s 12
s 2035
= 2516 140
refl 2515
law 2518
subst 2517 12 1533 2440 2519
= 2513 140
refl 2512
law 2522
subst 2521 10 12 269 2523
subst 2514 2515 2499 2520 2524
addS 9 0
law 2526
subst 2511 2512 2499 2525 2527
intro 2528
gen 2529
mp 2502 2509 2530
gen 2531
mp 15 2497 2532
intro 2533
+ 1 140
= 2535 140
imp 6 2536
all 2537
+ 1 1
= 2539 1
ind 6
add0 1
law 2542
mp 2540 2541 2543
+ 1 9
= 2545 0
s 5
s 2470
= 2548 140
refl 2547
law 2550
subst 2549 5 0 269 2551
addS 1 0
law 2553
subst 2546 2547 140 2552 2554
intro 2555
gen 2556
mp 2538 2544 2557
mp 7 2534 2558
intro 2559
gen 429
mp 4 2560 2561"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (((Nat.succ 0) * n0) = n0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (((Nat.succ 0) * n0) = n0))) :=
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
