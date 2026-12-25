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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
imp 9 9
all 10
all 11"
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
imp 105 83
= 10 96
imp 221 83
all 222
imp 223 83
imp 220 224
hyp
spec 176 8 226
spec 225 0 227
s 21
+ 229 0
= 230 21
imp 231 83
all 232
imp 233 83
spec 143 11 226
+ 9 20
+ 236 0
= 237 21
imp 238 83
all 239
imp 240 83
= 230 236
imp 242 83
all 243
imp 244 83
s 180
+ 246 0
+ 130 96
= 247 248
imp 249 83
all 250
imp 251 83
+ 248 0
= 253 8
imp 254 83
all 255
imp 256 83
= 247 8
imp 258 83
all 259
imp 260 83
imp 257 261
imp 252 262
s 202
+ 264 0
= 265 20
imp 266 83
all 267
imp 268 83
= 265 8
imp 270 83
all 271
imp 272 83
imp 92 273
imp 269 274
all 275
+ 147 8
spec 109 12 226
spec 276 277 278
spec 263 11 279
+ 12 1
= 281 277
spec 243 1 226
+ 229 1
= 284 0
* 54 8
+ 286 54
+ 55 287
= 0 236
= 236 0
* 1 8
+ 291 54
+ 55 292
+ 286 1
+ 51 294
+ 293 295
+ 292 294
= 297 287
+ 54 1
= 299 54
+ 191 54
* 54 20
+ 302 1
+ 301 303
+ 302 54
= 304 305
+ 55 301
+ 51 303
+ 307 308
+ 55 305
= 309 310
imp 306 311
imp 300 312
* 1 96
+ 314 54
* 54 96
+ 316 1
+ 315 317
= 318 8
+ 55 315
+ 51 317
+ 320 321
+ 55 8
= 322 323
imp 319 324
imp 300 325
all 326
= 299 20
* 1 111
+ 329 54
* 54 111
+ 331 1
+ 330 332
= 333 8
+ 55 330
+ 51 332
+ 335 336
= 337 209
imp 334 338
imp 328 339
all 340
all 341
* 1 199
+ 343 54
+ 344 96
= 345 8
+ 55 344
+ 51 96
+ 347 348
= 349 209
imp 346 350
imp 328 351
all 352
all 353
all 354
+ 55 111
+ 356 348
= 357 209
imp 203 358
imp 328 359
all 360
all 361
all 362
all 363
+ 54 199
= 365 20
+ 356 207
= 367 209
imp 203 368
imp 366 369
all 370
all 371
all 372
all 373
all 374
spec 218 54 226
spec 375 1 376
spec 364 292 377
spec 355 294 378
spec 342 54 379
spec 327 287 380
spec 313 0 381
spec 3 54 226
mp 300 382 383
+ 1 54
= 385 54
+ 51 54
+ 55 1
+ 387 388
+ 55 54
= 389 390
imp 300 391
imp 386 392
= 299 8
= 389 323
imp 394 395
imp 386 396
all 397
= 385 20
= 389 209
imp 394 400
imp 399 401
all 402
all 403
+ 54 96
= 405 8
+ 55 96
+ 387 407
= 408 209
imp 406 409
imp 399 410
all 411
all 412
all 413
+ 51 111
+ 415 407
= 416 209
imp 203 417
imp 399 418
all 419
all 420
all 421
all 422
+ 1 199
= 424 20
+ 415 207
= 426 209
imp 203 427
imp 425 428
all 429
all 430
all 431
all 432
all 433
spec 218 1 226
spec 434 54 435
spec 423 54 436
spec 414 1 437
spec 404 54 438
spec 398 54 439
spec 393 8 440
spec 6 54 226
mp 386 441 442
mp 300 443 383
mp 298 384 444
= 8 295
= 147 293
+ 286 301
= 9 448
+ 448 0
= 236 450
imp 179 451
imp 449 452
= 130 8
= 96 0
= 248 11
imp 455 456
imp 454 457
all 458
s 96
= 460 8
+ 460 20
= 462 11
imp 179 463
imp 461 464
all 465
all 466
spec 186 147 226
spec 467 8 468
spec 459 293 469
spec 453 295 470
= 9 0
+ 54 8
= 473 0
+ 51 292
+ 291 1
+ 55 476
+ 475 477
+ 292 476
= 479 292
+ 191 1
+ 301 481
= 482 301
+ 51 301
+ 55 481
+ 484 485
= 486 307
imp 483 487
imp 386 488
+ 314 1
+ 315 490
= 491 8
+ 51 315
+ 55 490
+ 493 494
= 495 323
imp 492 496
imp 386 497
all 498
+ 329 1
+ 330 500
= 501 8
+ 51 330
+ 55 500
+ 503 504
= 505 209
imp 502 506
imp 399 507
all 508
all 509
+ 51 344
+ 511 407
= 512 209
imp 346 513
imp 399 514
all 515
all 516
all 517
spec 423 292 436
spec 518 476 519
spec 510 54 520
spec 499 292 521
spec 489 0 522
mp 386 523 442
+ 1 1
= 525 1
+ 51 1
+ 387 527
= 528 387
imp 300 529
imp 526 530
+ 51 8
= 528 532
imp 394 533
imp 526 534
all 535
= 525 20
= 528 209
imp 394 538
imp 537 539
all 540
all 541
+ 387 348
= 543 209
imp 406 544
imp 537 545
all 546
all 547
all 548
+ 415 348
= 550 209
imp 203 551
imp 537 552
all 553
all 554
all 555
all 556
spec 434 1 435
spec 557 54 558
spec 549 1 559
spec 542 1 560
spec 536 54 561
spec 531 8 562
spec 3 1 226
mp 526 563 564
mp 300 565 383
mp 480 524 566
= 0 477
= 54 475
+ 291 301
= 54 570
+ 570 0
= 473 572
imp 88 573
imp 571 574
= 54 8
+ 54 20
= 577 11
imp 179 578
imp 576 579
all 580
all 581
spec 186 54 226
spec 582 0 583
spec 581 475 584
spec 575 477 585
= 54 292
= 54 0
+ 291 0
= 54 589
imp 588 590
spec 196 0 226
spec 195 54 592
spec 591 292 593
= 54 54
= 54 192
imp 588 596
+ 314 0
= 8 598
imp 88 599
all 600
spec 196 8 226
spec 601 54 602
spec 597 54 603
refl 54
law 605
mp 595 604 606
mp 587 594 607
mp 569 586 608
+ 286 481
= 0 610
= 610 0
add0 0
law 613
+ 0 476
+ 8 481
= 616 11
= 481 0
add0 1
law 619
= 481 2
spec 52 8 226
refl 476
law 623
subst 621 291 1 622 624
subst 618 525 1 620 625
refl 615
law 627
subst 617 476 1 626 628
+ 0 481
= 610 630
spec 56 0 226
refl 477
law 633
subst 631 55 0 632 634
subst 612 615 2 629 635
subst 612 2 0 614 636
subst 611 477 0 637 634
mp 568 609 638
subst 474 478 293 567 639
spec 189 0 226
subst 472 188 293 640 641
mp 447 471 642
+ 291 303
= 0 644
= 644 0
+ 1 8
spec 6 8 226
+ 1 294
+ 1 303
= 650 5
= 303 0
+ 8 1
add0 8
law 654
= 303 2
spec 56 8 226
refl 294
law 658
subst 656 286 8 657 659
subst 652 653 8 655 660
refl 649
law 662
subst 651 294 8 661 663
+ 0 303
= 644 665
spec 52 0 226
refl 295
law 668
subst 666 51 1 667 669
subst 646 649 647 664 670
subst 646 647 8 648 671
subst 645 295 8 672 669
mp 446 643 673
subst 290 296 288 445 674
refl 277
law 676
subst 289 277 288 675 677
+ 51 476
+ 288 679
+ 287 476
= 681 287
+ 305 481
= 683 305
+ 51 481
+ 310 685
= 686 310
imp 684 687
imp 300 688
+ 316 54
+ 690 490
= 691 8
+ 55 690
+ 51 490
+ 693 694
= 695 323
imp 692 696
imp 300 697
all 698
+ 331 54
+ 700 500
= 701 8
+ 55 700
+ 51 500
+ 703 704
= 705 209
imp 702 706
imp 328 707
all 708
all 709
* 54 199
+ 711 54
+ 712 96
= 713 8
+ 55 712
+ 715 348
= 716 209
imp 714 717
imp 328 718
all 719
all 720
all 721
spec 364 287 377
spec 722 476 723
spec 710 54 724
spec 699 287 725
spec 689 0 726
mp 300 727 383
+ 390 527
= 729 390
imp 300 730
imp 300 731
= 729 323
imp 394 733
imp 300 734
all 735
= 729 209
imp 394 737
imp 328 738
all 739
all 740
+ 390 348
= 742 209
imp 406 743
imp 328 744
all 745
all 746
all 747
spec 364 54 377
spec 748 1 749
spec 741 54 750
spec 736 54 751
spec 732 8 752
mp 300 753 383
mp 300 754 383
mp 682 728 755
= 1 679
= 12 288
+ 286 305
= 229 759
= 1 0
+ 759 0
= 284 762
imp 761 763
imp 760 764
= 246 8
+ 246 1
= 767 11
imp 761 768
imp 766 769
all 770
= 264 8
+ 264 20
= 773 11
imp 179 774
imp 772 775
all 776
all 777
spec 186 12 226
spec 778 1 779
spec 771 288 780
spec 765 679 781
= 229 0
+ 54 11
+ 54 21
= 785 0
+ 55 294
+ 475 787
+ 55 303
+ 484 789
= 790 310
imp 306 791
imp 386 792
+ 55 317
+ 493 794
= 795 323
imp 319 796
imp 386 797
all 798
+ 55 332
+ 503 800
= 801 209
imp 334 802
imp 399 803
all 804
all 805
spec 518 294 519
spec 806 54 807
spec 799 287 808
spec 793 0 809
mp 386 810 442
mp 298 811 444
= 11 787
= 21 0
= 785 572
imp 814 815
imp 571 816
= 180 0
+ 54 180
= 819 11
imp 818 820
imp 576 821
all 822
spec 582 11 583
spec 823 475 824
spec 817 787 825
mp 569 826 608
+ 295 477
+ 294 476
= 829 294
+ 303 481
= 831 303
+ 308 485
= 833 789
imp 832 834
imp 386 835
+ 317 490
= 837 8
+ 321 494
= 839 323
imp 838 840
imp 386 841
all 842
+ 332 500
= 844 8
+ 336 504
= 846 209
imp 845 847
imp 399 848
all 849
all 850
+ 711 1
+ 852 96
= 853 8
+ 51 852
+ 855 407
= 856 209
imp 854 857
imp 399 858
all 859
all 860
all 861
spec 423 294 436
spec 862 476 863
spec 851 54 864
spec 843 294 865
spec 836 0 866
mp 386 867 442
+ 388 527
= 869 388
imp 526 870
imp 300 871
= 525 8
= 869 323
imp 873 874
imp 300 875
all 876
= 869 209
imp 873 878
imp 328 879
all 880
all 881
+ 1 96
= 883 8
+ 388 348
= 885 209
imp 884 886
imp 328 887
all 888
all 889
all 890
spec 364 1 377
spec 891 1 892
spec 882 54 893
spec 877 1 894
spec 872 8 895
mp 300 896 383
mp 526 897 564
mp 830 868 898
= 20 644
+ 644 0
= 21 901
imp 88 902
imp 900 903
= 111 8
= 117 11
imp 179 906
imp 905 907
all 908
all 909
spec 186 8 226
spec 910 0 911
spec 184 295 912
spec 904 477 913
mp 446 914 673
mp 568 915 638
subst 814 828 787 899 916
mp 813 827 917
subst 786 788 288 812 918
spec 189 11 226
subst 783 784 288 919 920
mp 758 782 921
= 1 476
= 1 589
imp 761 924
spec 195 1 592
spec 925 476 926
= 1 1
= 1 192
imp 761 929
spec 601 1 602
spec 930 1 931
refl 1
law 933
mp 928 932 934
mp 923 927 935
mp 757 922 936
subst 285 680 288 756 937
subst 285 288 277 678 938
mp 282 283 939
intro 940
mp 245 280 941
= 131 96
imp 943 83
all 944
imp 945 83
= 253 119
imp 947 83
all 948
imp 949 83
imp 105 950
imp 946 951
+ 460 0
= 953 111
imp 954 83
all 955
imp 956 83
+ 462 0
+ 111 8
= 958 959
imp 960 83
all 961
imp 962 83
imp 92 963
imp 957 964
all 965
s 111
+ 967 0
= 968 96
imp 969 83
all 970
imp 971 83
+ 967 20
+ 973 0
= 974 119
imp 975 83
all 976
imp 977 83
imp 92 978
imp 972 979
all 980
all 981
spec 128 147 226
spec 982 8 983
spec 966 8 984
spec 952 0 985
mp 174 986 226
mp 92 987 226
mp 241 942 988
mp 234 235 989
intro 990
mp 154 228 991
intro 992
gen 993
gen 994
intro 995
v n7
* 997 8
+ 998 199
* 198 8
+ 1000 111
+ 999 1001
= 1002 0
* 200 0
+ 1004 202
+ 997 198
* 1006 8
+ 199 111
+ 1007 1008
= 1009 0
+ 70 202
* 96 8
+ 1012 1008
+ 1012 0
= 1013 1014
refl 1011
law 1016
subst 1015 202 8 226 1017
+ 64 1008
= 1009 1019
refl 1005
law 1021
subst 1020 200 20 226 1022
subst 1010 1011 209 1018 1023
* 0 199
* 0 198
+ 96 111
+ 1026 1027
+ 1025 1028
= 0 1009
+ 1025 1026
+ 1031 1027
* 8 198
* 8 997
+ 1033 1034
+ 1035 0
+ 1034 0
+ 1033 1037
= 1036 1038
* 20 997
+ 1040 8
+ 1041 0
+ 1040 11
= 1042 1043
all 1044
spec 26 1025 226
spec 1045 1026 1046
spec 1039 1027 1047
+ 1031 202
+ 1035 1008
= 1050 1036
+ 199 0
+ 0 199
= 1052 1053
spec 18 111 226
spec 1054 96 1055
refl 1049
law 1057
subst 1051 202 1027 1056 1058
+ 0 1008
= 1009 1060
= 1007 0
+ 199 198
* 1063 0
+ 198 997
* 1065 8
= 1066 0
+ 206 204
+ 1000 998
= 1069 0
+ 1025 204
+ 1033 998
+ 1033 0
= 1072 1073
* 997 0
* 0 997
= 1075 1076
spec 66 198 226
spec 1077 0 1078
refl 1071
law 1080
subst 1074 204 1026 1079 1081
+ 0 998
= 1069 1083
= 204 1026
spec 66 199 226
spec 1085 0 1086
refl 1068
law 1088
subst 1084 206 1025 1087 1089
subst 1070 1071 1031 1082 1090
* 1065 0
+ 204 1075
= 1092 1093
+ 997 8
* 1095 0
+ 1075 59
= 1096 1097
all 1098
spec 80 199 226
spec 1099 198 1100
spec 1094 0 1101
subst 1067 1068 1031 1091 1102
= 1007 64
+ 997 0
+ 0 997
= 1105 1106
spec 18 198 226
spec 1107 199 1108
refl 1004
law 1110
subst 1104 200 1063 1109 1111
subst 1062 1064 1031 1103 1112
subst 1061 1004 1031 1113 1022
subst 1010 1049 1032 1059 1114
subst 1010 1032 1029 1048 1115
subst 1030 1005 1029 1116 1022
+ 1026 111
+ 1025 96
+ 1118 1119
+ 1034 199
+ 1033 111
+ 1121 1122
= 1123 0
+ 1025 1027
+ 1026 1125
+ 1034 1073
= 1127 1038
v n8
* 20 1129
+ 1130 11
+ 1130 0
+ 8 1132
= 1131 1133
all 1134
spec 37 1026 226
spec 1135 1025 1136
spec 1128 1027 1137
+ 111 1119
+ 1026 1139
+ 199 1122
+ 1034 1141
= 1142 1037
= 1141 0
+ 1025 202
+ 1033 1008
= 1146 1073
refl 1145
law 1148
subst 1147 202 1027 1056 1149
+ 199 1073
+ 1033 1052
= 1151 1152
+ 198 11
+ 198 0
+ 8 1155
= 1154 1156
all 1157
spec 37 111 226
spec 1158 1025 1159
spec 1153 96 1160
subst 1144 1145 1125 1150 1161
refl 1140
law 1163
subst 1143 1139 1125 1162 1164
+ 1121 0
+ 1034 1052
= 1166 1167
+ 1130 8
+ 1169 0
= 1170 1131
all 1171
spec 26 1026 226
spec 1172 111 1173
spec 1168 1119 1174
subst 1124 1140 1126 1165 1175
subst 1124 1126 1029 1138 1176
+ 1118 207
+ 1121 1001
= 1179 1166
+ 0 111
= 1001 1181
refl 207
law 1183
subst 1182 206 1025 1087 1184
refl 1178
law 1186
subst 1180 207 1119 1185 1187
+ 0 1001
= 1002 1189
= 999 1053
refl 205
law 1192
subst 1191 204 1026 1079 1193
refl 208
law 1195
subst 1190 205 1118 1194 1196
subst 1003 1178 1120 1188 1197
subst 1003 1120 1029 1177 1198
subst 1003 1029 1005 1117 1199
subst 1003 1005 209 1024 1200
intro 1201
intro 1202
gen 1203
gen 1204
gen 1205
gen 1206
gen 1207
gen 1208
gen 1209
mp 219 996 1210
intro 1211
+ 314 8
= 0 1213
= 1213 0
spec 6 0 226
= 1213 16
spec 52 20 226
refl 192
law 1219
subst 1217 191 1 1218 1220
subst 1215 5 0 1216 1221
subst 1214 192 0 1222 1220
subst 179 0 192 1223 226
intro 1224
gen 1225
gen 1226
gen 1227
mp 197 1212 1228
intro 1229
+ 0 54
spec 18 0 226
spec 17 54 1232
+ 8 54
= 0 1234
= 1234 0
s 2
s 653
= 1238 147
refl 1237
law 1240
subst 1239 2 0 614 1241
addS 0 1
law 1243
subst 1236 1237 147 1242 1244
refl 1231
law 1246
subst 1235 1231 147 1245 1247
subst 472 1231 188 1233 1248
gen 1249
mp 190 1230 1250
intro 1251
= 202 0
+ 8 20
+ 20 96
= 1255 28
refl 1254
law 1257
subst 1256 20 0 226 1258
+ 0 96
= 202 1260
refl 180
law 1262
subst 1261 96 8 226 1263
subst 1253 1254 11 1259 1264
intro 1265
intro 1266
gen 1267
gen 1268
gen 1269
gen 1270
mp 187 1252 1271
intro 1272
= 0 8
imp 1274 83
spec 169 0 226
spec 168 8 1276
= 11 96
imp 1278 83
all 1279
imp 1280 83
imp 220 1281
spec 160 8 226
spec 1282 0 1283
mp 154 1284 226
mp 158 1277 1285
imp 179 105
spec 94 8 226
spec 1287 0 1288
refl 0
law 1290
subst 1274 0 8 226 1291
mp 88 1289 1292
mp 92 226 1293
intro 1294
mp 1275 1286 1295
intro 1296
gen 1297
gen 1298
mp 177 1273 1299
intro 1300
= 953 20
imp 1302 83
all 1303
imp 1304 83
spec 152 0 226
mp 146 1306 226
spec 970 0 226
+ 967 8
= 1309 0
= 0 96
= 0 117
refl 119
law 1313
subst 1312 119 20 226 1314
refl 20
law 1316
subst 1311 20 119 1315 1317
= 1309 112
= 0 20
refl 8
law 1321
subst 1320 8 147 226 1322
+ 54 1260
+ 96 147
+ 111 9
= 0 1326
= 1326 0
+ 96 188
+ 111 473
= 1330 0
+ 54 97
+ 54 959
= 1333 188
= 112 1181
spec 18 96 226
spec 1335 0 1336
refl 1332
law 1338
subst 1334 97 1260 1337 1339
+ 111 188
+ 54 112
= 1341 1342
+ 199 11
+ 8 1052
= 1344 1345
all 1346
spec 37 96 226
spec 1347 54 1348
spec 1343 0 1349
subst 1331 1332 1324 1340 1350
= 1326 112
refl 1325
law 1353
subst 1352 147 188 1249 1354
subst 1328 1329 1324 1351 1355
subst 1327 1325 1324 1356 1354
+ 405 0
+ 54 111
+ 1359 8
= 1360 0
+ 1359 0
= 1362 1342
+ 473 0
= 1364 784
all 1365
spec 26 54 226
spec 1366 96 1367
spec 1363 0 1368
subst 1361 1332 1324 1340 1369
= 1309 16
= 967 0
+ 96 54
spec 1335 54 1336
+ 111 54
= 0 1375
= 1375 0
+ 96 1
s 1378
+ 111 1
s 1380
= 1381 147
add0 96
law 1383
refl 1379
law 1385
subst 1382 1378 96 1384 1386
addS 96 1
law 1388
subst 1377 1379 460 1387 1389
refl 1373
law 1391
subst 1376 1373 460 1390 1392
subst 1372 1373 405 1374 1393
refl 953
law 1395
subst 1371 460 405 1394 1396
subst 1310 1358 1324 1370 1397
subst 1310 1324 1325 1357 1398
subst 1319 147 8 1323 1399
subst 1310 119 20 1318 1400
mp 1302 1308 1401
intro 1402
mp 972 226 1403
intro 1404
gen 1405
mp 150 1307 1406
intro 1407
dne 1408
mp 1305 226 1409
intro 1410
= 96 97
subst 1274 0 1 226 1291
= 0 1378
+ 20 1
add0 20
law 1416
refl 1415
law 1418
subst 1414 1415 20 1417 1419
subst 1412 1 0 1413 1420
subst 455 28 8 226 1421
mp 40 226 1422
intro 1423
dne 1424
mp 1305 226 1425
intro 1426
mp 146 1411 1427
intro 1428
dne 1429
mp 1305 226 1430
intro 1431
gen 1432
mp 91 226 1433
intro 1434
dne 1435
intro 1436
intro 1437
gen 1438
gen 1439
mp 170 1301 1440
intro 1441
imp 166 83
= 11 130
imp 1444 83
all 1445
imp 1446 83
imp 1443 1447
all 1448
imp 160 1449
all 1450
imp 86 83
= 11 1
imp 1453 83
all 1454
imp 1455 83
imp 1452 1456
all 1457
ind 160
spec 86 0 226
mp 86 226 1460
intro 1461
dne 1462
intro 1463
gen 1464
mp 1458 1459 1465
= 28 460
imp 1467 83
all 1468
imp 1469 83
= 11 967
imp 1471 83
all 1472
imp 1473 83
spec 137 0 226
spec 136 20 1475
= 112 8
imp 1477 83
all 1478
imp 1479 83
imp 1480 83
= 11 111
imp 1482 83
all 1483
imp 1484 83
imp 1481 1485
spec 1486 0 226
= 968 8
imp 1488 83
all 1489
imp 1490 83
= 968 9
imp 1492 83
all 1493
imp 1494 83
imp 1480 1495
spec 137 20 226
spec 1496 0 1497
mp 105 1498 226
subst 1491 147 8 1323 1499
mp 1305 226 1500
intro 1501
mp 220 1487 1502
mp 1281 1476 1503
subst 1474 147 8 1323 1504
mp 1470 226 1505
intro 1506
gen 1507
mp 150 1307 1508
intro 1509
dne 1510
mp 1447 226 1511
intro 1512
= 11 460
imp 1514 83
all 1515
imp 1516 83
spec 86 9 226
subst 1517 1 0 1413 1518
mp 1447 226 1519
intro 1520
mp 146 1513 1521
intro 1522
dne 1523
intro 1524
gen 1525
intro 1526
gen 1527
mp 1451 1466 1528
mp 161 1442 1529
intro 1530
= 147 1
imp 1532 83
= 9 147
imp 1534 83
all 1535
imp 1536 83
imp 1533 1537
imp 152 1538
all 1539
imp 928 83
= 1 147
imp 1542 83
all 1543
imp 1544 83
imp 1541 1545
ind 152
mp 928 226 934
intro 1548
dne 1549
intro 1550
mp 1546 1547 1551
= 147 147
spec 1535 0 226
refl 147
law 1555
mp 1553 1554 1556
intro 1557
intro 1558
intro 1559
gen 1560
mp 1540 1552 1561
mp 153 1531 1562
intro 1563
nz 0
law 1565
+ 8 147
= 1567 653
+ 0 9
= 1569 2
= 9 1
imp 1570 1571
+ 0 130
= 1573 16
imp 1574 454
all 1575
spec 49 147 226
spec 1576 1 1577
spec 1572 8 1578
+ 20 9
= 1580 0
+ 130 8
= 1582 0
= 0 1415
refl 653
law 1585
subst 1584 653 8 655 1586
subst 1583 8 653 1587 226
+ 54 16
= 0 1582
+ 577 8
= 1591 0
= 785 188
= 28 45
spec 18 8 226
spec 1594 0 1595
refl 784
law 1597
subst 1593 11 16 1596 1598
+ 577 0
+ 54 28
= 1600 1601
spec 1366 8 1367
spec 1602 0 1603
subst 1592 784 1589 1599 1604
= 1582 16
= 130 0
spec 1594 54 1595
+ 20 54
= 0 1609
= 1609 0
s 1415
= 1612 147
refl 1238
law 1614
subst 1613 653 8 655 1615
addS 8 1
law 1617
subst 1611 1238 9 1616 1618
refl 1234
law 1620
subst 1610 1234 9 1619 1621
subst 1607 1234 473 1608 1622
refl 10
law 1624
subst 1606 9 473 1623 1625
subst 1583 1364 1589 1605 1626
subst 1590 10 1589 1627 1625
+ 8 188
+ 20 473
= 1630 0
+ 20 188
= 1632 1601
+ 96 11
+ 8 97
= 1634 1635
all 1636
spec 37 8 226
spec 1637 54 1638
spec 1633 0 1639
subst 1631 784 1589 1599 1640
= 1580 28
refl 1567
law 1643
subst 1642 147 188 1249 1644
subst 1581 1629 1589 1641 1645
subst 1581 1589 10 1628 1646
subst 1581 10 653 1588 1647
mp 1568 1579 1648
mp 1532 1566 1649
mp 83 226 1650
intro 1651
gen 1652
mp 141 226 1653
intro 1654
dne 1655
intro 1656
gen 1657
mp 144 1564 1658
intro 1659
= 953 130
imp 1661 83
all 1662
imp 1663 83
spec 1662 0 226
+ 460 8
= 1666 147
= 0 119
refl 28
law 1669
subst 1668 28 8 226 1670
subst 1320 8 28 1671 1322
= 1666 0
+ 54 45
s 28
s 119
= 0 1676
= 1676 0
+ 45 54
+ 8 96
+ 1680 54
= 1681 0
+ 0 577
= 1629 784
spec 37 0 226
spec 36 54 1685
spec 1684 20 1686
+ 0 1609
+ 8 1373
= 1689 11
= 97 1260
spec 18 20 226
spec 1691 54 1692
refl 1688
law 1694
subst 1690 1609 577 1693 1695
+ 1680 0
= 1697 1635
spec 26 0 226
spec 25 20 1699
spec 1698 54 1700
subst 1682 1688 1683 1696 1701
subst 1682 1683 1674 1687 1702
s 45
= 0 1681
+ 45 1
s 1706
+ 1680 1
s 1708
= 1709 147
add0 45
law 1711
refl 1707
law 1713
subst 1710 1706 45 1712 1714
addS 45 1
law 1716
subst 1682 1707 1704 1715 1717
refl 1679
law 1719
subst 1705 1679 1704 1718 1720
= 1676 147
spec 1691 0 1692
refl 1675
law 1724
subst 1722 28 45 1723 1725
subst 1678 1704 1679 1721 1726
subst 1678 1679 1674 1703 1727
subst 1677 1675 1674 1728 1725
+ 405 8
= 1730 0
+ 54 119
= 1732 188
refl 1601
law 1734
subst 1733 28 45 1723 1735
= 1358 1332
spec 1366 20 1367
spec 1737 0 1738
subst 1731 1601 1674 1736 1739
= 1666 16
= 460 0
= 0 1373
= 1373 0
= 1379 147
refl 1612
law 1746
subst 1745 1415 20 1417 1747
addS 20 1
law 1749
subst 1744 1612 130 1748 1750
refl 1609
law 1752
subst 1743 1609 130 1751 1753
subst 1742 1609 577 1693 1754
refl 131
law 1756
subst 1741 130 577 1755 1757
subst 1673 1600 1674 1740 1758
subst 1673 1674 1675 1729 1759
subst 1667 28 8 1672 1760
mp 132 1665 1761
intro 1762
mp 1664 226 1763
intro 1764
gen 1765
mp 91 226 1766
intro 1767
dne 1768
intro 1769
gen 1770
gen 1771
mp 138 1660 1772
intro 1773
+ 199 96
+ 1775 0
= 1776 117
imp 1777 83
all 1778
imp 1779 83
+ 198 111
+ 1781 0
= 1782 1775
imp 1783 83
all 1784
imp 1785 83
+ 1775 11
= 1787 117
spec 1784 11 226
+ 1781 21
= 1790 1260
+ 199 8
= 0 199
+ 198 20
= 0 1794
refl 1792
law 1796
subst 1795 1792 111 226 1797
refl 111
law 1799
subst 1793 111 1792 1798 1800
+ 1794 0
= 1790 1802
= 0 959
refl 97
law 1805
subst 1804 97 20 226 1806
subst 1311 20 97 1807 1317
= 1790 0
+ 96 199
+ 8 1810
+ 0 1811
+ 1792 97
+ 1794 959
= 0 1814
= 1814 0
+ 8 199
+ 1817 1260
+ 20 198
+ 8 111
+ 1819 1820
= 1821 0
+ 0 1810
+ 8 1823
spec 1637 0 1638
spec 35 1810 1825
+ 199 1260
+ 8 1827
+ 198 1820
+ 20 1829
= 1830 28
= 1829 0
+ 0 1775
+ 8 1781
= 1834 11
+ 0 198
= 1155 1836
spec 18 199 226
spec 1837 96 1838
refl 1833
law 1840
subst 1835 1775 1810 1839 1841
+ 997 11
+ 8 1105
= 1843 1844
all 1845
spec 37 199 226
spec 1846 0 1847
spec 1157 96 1848
subst 1832 1833 1823 1842 1849
refl 1828
law 1851
subst 1831 1827 1823 1850 1852
+ 1819 0
+ 20 1155
= 1854 1855
+ 119 0
= 1857 1634
all 1858
spec 26 8 226
spec 1859 199 1860
spec 1856 1260 1861
subst 1822 1828 1824 1853 1862
subst 1822 1824 1812 1826 1863
+ 1817 97
+ 1819 959
= 1866 1854
refl 1865
law 1868
subst 1867 97 1260 1337 1869
+ 0 959
= 1814 1871
spec 1837 8 1838
refl 1813
law 1874
subst 1872 1792 1817 1873 1875
subst 1816 1865 1818 1870 1876
subst 1816 1818 1812 1864 1877
subst 1815 1813 1812 1878 1875
+ 1810 16
+ 111 198
+ 1881 1254
= 1882 0
+ 0 1817
+ 96 1884
+ 8 1819
+ 111 1886
= 1887 0
+ 96 1817
+ 0 1889
+ 111 1819
+ 8 1891
= 1892 11
+ 111 28
+ 20 112
= 1894 1895
spec 1347 8 1348
spec 1896 199 1897
refl 1890
law 1899
subst 1893 1889 1811 1898 1900
+ 111 11
+ 8 112
= 1902 1903
spec 1347 0 1348
spec 1904 1817 1905
subst 1888 1890 1812 1901 1906
+ 199 16
+ 96 1908
+ 198 1254
+ 111 1910
= 1911 112
= 1910 0
+ 0 1792
+ 8 1794
= 1915 11
refl 1914
law 1917
subst 1916 1792 1817 1873 1918
spec 1157 8 1848
subst 1913 1914 1884 1919 1920
refl 1909
law 1922
subst 1912 1908 1884 1921 1923
+ 1881 0
+ 111 1155
= 1925 1926
+ 1792 0
= 1928 1344
all 1929
spec 26 96 226
spec 1930 199 1931
spec 1927 16 1932
subst 1883 1909 1885 1924 1933
subst 1883 1885 1812 1907 1934
+ 1810 11
+ 1881 21
= 1937 1925
refl 1936
law 1939
subst 1938 11 16 1596 1940
+ 0 21
= 1790 1942
refl 1787
law 1944
subst 1943 1775 1810 1839 1945
subst 1809 1936 1880 1941 1946
subst 1809 1880 1812 1935 1947
subst 1809 1812 1813 1879 1948
subst 1803 97 20 1808 1949
subst 1791 1792 111 1801 1950
mp 1788 1789 1951
intro 1952
mp 1786 226 1953
intro 1954
gen 1955
mp 100 226 1956
intro 1957
dne 1958
mp 1780 226 1959
intro 1960
gen 1961
mp 115 226 1962
intro 1963
dne 1964
intro 1965
intro 1966
gen 1967
gen 1968
gen 1969
gen 1970
mp 129 1774 1971
intro 1972
= 112 20
imp 1974 83
all 1975
imp 1976 83
= 1052 96
imp 1978 83
all 1979
imp 1980 83
= 1902 20
spec 1979 11 226
+ 199 21
= 1984 0
= 1984 16
= 0 111
+ 199 20
= 0 1988
refl 959
law 1990
subst 1989 959 96 226 1991
refl 96
law 1993
subst 1987 96 959 1992 1994
+ 0 1820
+ 959 0
+ 1988 8
= 0 1998
= 1998 0
+ 1820 0
+ 20 199
+ 2002 8
= 2003 0
+ 8 1181
spec 35 111 1825
+ 20 1792
= 2007 28
spec 1054 0 1055
refl 1903
law 2010
subst 2008 112 1181 2009 2011
+ 2002 0
+ 20 1052
= 2013 2014
spec 1859 111 1860
spec 2015 0 2016
subst 2004 1903 2005 2012 2017
subst 2004 2005 1996 2006 2018
= 1998 16
spec 1054 8 1055
refl 1997
law 2022
subst 2020 959 1820 2021 2023
subst 2000 2001 1996 2019 2024
subst 1999 1997 1996 2025 2023
+ 111 16
+ 199 1254
= 2028 0
+ 8 1988
= 2030 11
refl 1871
law 2032
subst 2031 959 1820 2021 2033
spec 1158 0 1159
spec 1346 8 2035
subst 2029 1871 1996 2034 2036
= 1984 1052
refl 1902
law 2039
subst 2038 11 16 1596 2040
subst 1985 2027 1996 2037 2041
subst 1985 1996 1997 2026 2042
subst 1986 959 96 1995 2043
subst 1985 97 20 1808 2044
mp 1982 1983 2045
intro 2046
mp 1981 226 2047
intro 2048
gen 2049
mp 100 226 2050
intro 2051
dne 2052
mp 1977 226 2053
intro 2054
gen 2055
mp 100 226 2056
intro 2057
dne 2058
intro 2059
intro 2060
gen 2061
gen 2062
gen 2063
mp 110 1973 2064
intro 2065
= 653 0
spec 90 1 226
= 1415 0
subst 2069 8 0 226 655
mp 2067 2068 2070
intro 2071
intro 2072
gen 2073
gen 2074
mp 95 2066 2075
intro 2076
spec 84 0 226
mp 6 2078 1216
intro 2079
gen 2080
mp 87 2077 2081
intro 2082
* 180 8
= 2084 0
* 0 21
* 8 180
= 2087 0
* 0 20
+ 2089 64
* 8 96
* 8 20
+ 2091 2092
= 2093 0
+ 70 64
+ 1012 2092
= 2096 1014
spec 66 0 226
spec 65 8 2098
refl 2095
law 2100
subst 2097 64 59 2099 2101
+ 0 2092
= 2093 2103
spec 65 20 2098
refl 2090
law 2106
subst 2104 2089 70 2105 2107
subst 2094 2095 77 2102 2108
* 8 97
+ 2091 59
= 2110 2111
spec 74 0 226
spec 73 20 2113
spec 2112 8 2114
subst 2088 2090 77 2109 2115
* 180 0
* 0 180
= 2117 2118
spec 66 21 226
spec 2119 0 2120
subst 2085 2086 77 2116 2121
gen 2122
gen 2123
gen 2124
mp 81 2083 2125
intro 2126
* 20 1567
* 20 147
+ 69 2129
= 2128 2130
imp 72 2131
all 2132
* 8 2
* 8 1
+ 59 2135
= 2134 2136
ind 72
* 20 653
= 2139 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2143 2144
* 20 1
= 0 2146
mul0 8
law 2148
refl 2135
law 2150
subst 2147 2135 1 2149 2151
refl 2142
law 2153
subst 2145 1 2135 2152 2154
= 0 2143
add0 59
law 2157
subst 2156 2142 59 2158 2154
subst 2141 2142 2136 2155 2159
= 2139 70
refl 2134
law 2162
subst 2161 2 0 614 2163
subst 2140 59 2136 2160 2164
mp 2137 2138 2165
* 96 1580
= 2167 0
* 20 12
* 96 229
= 2170 0
+ 68 20
* 96 21
+ 2173 96
= 2174 0
+ 71 20
* 96 20
+ 2177 1012
+ 2178 96
= 2179 0
+ 70 20
+ 69 2181
+ 1012 96
+ 2177 2183
+ 2177 0
= 2184 2185
* 96 9
= 0 2187
mulS 20 0
law 2189
refl 2129
law 2191
subst 2188 2129 2181 2190 2192
refl 2182
law 2194
subst 2186 2181 2129 2193 2195
+ 2178 0
+ 2177 1014
= 2197 2198
* 111 96
+ 2200 8
+ 2201 0
+ 2200 11
= 2202 2203
all 2204
spec 26 69 226
spec 2205 70 2206
spec 2199 20 2207
subst 2180 2182 2130 2196 2208
= 2174 1260
refl 2172
law 2211
subst 2210 68 71 226 2212
subst 2175 2176 2130 2209 2213
mulS 20 11
law 2215
subst 2171 2172 2130 2214 2216
* 96 0
= 2167 2218
addS 8 0
law 2220
refl 2128
law 2222
subst 2219 1567 12 2221 2223
subst 2168 2169 2130 2217 2224
intro 2225
gen 2226
mp 2133 2166 2227
gen 2228
gen 2229
mp 75 2127 2230
intro 2231
* 8 147
* 147 8
= 2233 2234
imp 65 2235
all 2236
* 0 1
= 2238 51
ind 65
= 2135 0
= 0 291
refl 51
law 2243
subst 2242 51 1 667 2244
mul0 0
law 2246
subst 2241 1 51 2245 2247
mp 2239 2240 2248
* 20 9
= 2250 0
+ 59 8
+ 69 20
= 2253 0
+ 64 8
* 9 20
= 0 2256
spec 62 0 226
spec 61 8 2258
refl 2234
law 2260
subst 2257 2234 2255 2259 2261
= 2253 45
refl 2252
law 2264
subst 2263 59 64 226 2265
subst 2254 2255 2234 2262 2266
mulS 8 0
law 2268
subst 2251 2252 2234 2267 2269
intro 2270
gen 2271
mp 2237 2249 2272
gen 2273
mp 67 2232 2274
intro 2275
* 9 147
+ 2233 147
= 2277 2278
imp 61 2279
all 2280
* 147 1
+ 2238 1
= 2282 2283
ind 61
* 9 1
= 2286 0
+ 2135 1
= 0 2288
add0 2238
law 2290
refl 2283
law 2292
subst 2289 2283 2238 2291 2293
= 0 2135
refl 2238
law 2296
subst 2295 2238 1 2247 2297
subst 761 2238 2283 2294 2298
mul0 147
law 2300
subst 2287 1 2283 2299 2301
mp 2284 2285 2302
* 130 9
= 2304 0
+ 58 9
* 130 8
+ 2307 130
= 2308 0
+ 60 9
+ 69 8
+ 2311 130
= 2312 0
+ 60 8
s 2314
+ 2311 20
s 2316
= 2317 0
+ 2252 0
s 2319
+ 2253 8
s 2321
= 2322 0
+ 2252 147
+ 2253 9
= 2325 1569
= 0 2250
refl 2233
law 2328
subst 2327 2233 2252 2269 2329
refl 2324
law 2331
subst 2326 2252 2233 2330 2332
= 0 2325
addS 2252 0
law 2335
subst 2334 2324 2320 2336 2332
subst 2323 2324 2278 2333 2337
= 2317 147
+ 2311 0
+ 2144 8
= 2340 2341
+ 2177 8
+ 2343 0
+ 2185 8
= 2344 2345
all 2346
spec 32 59 226
spec 2347 0 2348
spec 2342 8 2349
refl 2315
law 2351
subst 2339 2314 2319 2350 2352
subst 2318 2320 2278 2338 2353
addS 60 8
law 2355
subst 2313 2315 2278 2354 2356
= 2308 1573
refl 2306
law 2359
subst 2358 58 60 226 2360
subst 2309 2310 2278 2357 2361
mulS 9 0
law 2363
subst 2305 2306 2278 2362 2364
intro 2365
gen 2366
mp 2281 2303 2367
gen 2368
mp 63 2276 2369
intro 2370
* 54 147
= 2372 147
imp 56 2373
all 2374
* 54 1
= 2376 1
ind 56
mul0 54
law 2379
mp 2377 2378 2380
* 54 9
= 2382 0
= 287 0
s 388
s 294
= 2386 0
s 55
s 286
= 2389 147
refl 2388
law 2391
subst 2390 55 0 226 2392
= 2386 147
add0 55
law 2395
refl 2385
law 2397
subst 2394 388 55 2396 2398
subst 2387 2388 147 2393 2399
addS 55 1
law 2401
subst 2384 2385 147 2400 2402
mulS 54 0
law 2404
subst 2383 390 147 2403 2405
intro 2406
gen 2407
mp 2375 2381 2408
mp 57 2371 2409
intro 2410
* 1 147
= 2412 1
imp 52 2413
all 2414
* 1 1
= 2416 1
ind 52
mul0 1
law 2419
mp 2417 2418 2420
* 1 9
= 2422 0
= 476 0
add0 51
law 2425
subst 2424 51 1 226 2426
mulS 1 0
law 2428
subst 2423 527 1 2427 2429
intro 2430
gen 2431
mp 2415 2421 2432
mp 53 2411 2433
intro 2434
= 97 28
= 96 20
imp 2436 2437
= 112 11
imp 2439 905
all 2440
spec 43 20 226
spec 2441 8 2442
spec 2438 0 2443
= 119 0
= 1680 0
spec 17 8 1232
subst 2446 16 11 2447 226
subst 2445 45 11 2448 1723
mp 39 2444 2449
intro 2450
gen 2451
gen 2452
gen 2453
mp 50 2435 2454
intro 2455
+ 20 147
= 2457 1567
imp 2458 40
imp 41 2459
all 2460
= 653 2
imp 2462 88
ind 41
subst 2069 2 0 614 226
subst 179 653 0 2465 1587
intro 2466
mp 2463 2464 2467
= 1675 12
inj 28 11
law 2470
+ 96 9
= 2472 0
subst 2473 1567 12 2221 226
= 0 2472
addS 20 0
law 2476
refl 2457
law 2478
subst 2475 2457 1675 2477 2479
subst 1678 2457 12 2474 2480
mp 2469 2471 2481
mp 39 226 2482
intro 2483
intro 2484
gen 2485
mp 2461 2468 2486
gen 2487
gen 2488
mp 44 2456 2489
intro 2490
+ 96 21
= 2492 0
+ 180 8
= 2494 0
+ 1254 0
+ 1255 0
+ 20 97
= 2497 2498
spec 1859 20 1860
spec 2499 0 2500
= 2494 16
spec 1691 8 1692
refl 22
law 2504
subst 2502 21 1254 2503 2505
subst 2495 2496 34 2501 2506
= 0 2494
+ 180 0
+ 96 28
= 2509 2510
= 1997 1902
all 2512
spec 26 20 226
spec 2513 8 2514
spec 2511 0 2515
subst 2508 22 23 2516 2505
subst 2493 22 34 2507 2517
gen 2518
gen 2519
gen 2520
mp 38 2491 2521
intro 2522
+ 20 16
+ 119 20
= 0 2525
spec 2513 0 2514
spec 1858 8 2527
refl 29
law 2529
subst 2526 29 2524 2528 2530
= 2492 97
refl 23
law 2533
subst 2532 11 16 1596 2534
subst 2493 2524 29 2531 2535
subst 2495 23 29 2536 2516
gen 2537
gen 2538
gen 2539
mp 33 2523 2540
intro 2541
+ 21 147
+ 20 1567
= 2543 2544
imp 24 2545
all 2546
+ 11 1
+ 8 2
= 2548 2549
ind 24
+ 21 1
= 2552 0
= 21 28
= 0 653
refl 2
law 2556
subst 2555 2 0 614 2557
refl 11
law 2559
subst 2554 0 2 2558 2560
add0 11
law 2562
subst 2553 11 2549 2561 2563
mp 2550 2551 2564
+ 180 9
= 2566 0
s 22
s 2494
= 2569 0
s 23
s 2492
= 2572 0
+ 20 12
+ 96 229
= 2575 97
= 0 1580
subst 2577 1567 12 2221 1644
refl 2574
law 2579
subst 2576 12 1567 2578 2580
= 0 2575
addS 20 11
law 2583
subst 2582 2574 2571 2584 2580
subst 2573 2574 2544 2581 2585
= 2569 147
refl 2568
law 2588
subst 2587 22 23 226 2589
subst 2570 2571 2544 2586 2590
addS 21 0
law 2592
subst 2567 2568 2544 2591 2593
intro 2594
gen 2595
mp 2547 2565 2596
gen 2597
gen 2598
mp 27 2542 2599
intro 2600
= 1567 277
imp 17 2602
all 2603
= 2 5
ind 17
= 0 647
refl 5
law 2608
subst 2607 5 0 1216 2609
subst 2067 0 5 2610 614
mp 2605 2606 2611
s 16
spec 14 0 226
spec 13 8 2614
subst 289 277 2613 2615 677
= 229 147
refl 12
law 2618
subst 2617 11 16 226 2619
subst 783 2613 277 2616 2620
subst 1581 12 277 2621 2221
intro 2622
gen 2623
mp 2604 2612 2624
gen 2625
mp 19 2601 2626
intro 2627
+ 9 147
s 1567
= 2629 2630
imp 13 2631
all 2632
+ 147 1
= 2634 1237
ind 13
+ 9 1
= 2637 0
subst 1534 0 2 2558 1556
add0 147
law 2640
subst 2638 147 1237 2639 2641
mp 2635 2636 2642
+ 130 9
= 2644 0
s 10
s 1582
= 2647 0
s 12
s 229
= 2650 147
refl 2649
law 2652
subst 2651 12 1567 2578 2653
= 2647 147
refl 2646
law 2656
subst 2655 10 12 226 2657
subst 2648 2649 2630 2654 2658
addS 9 0
law 2660
subst 2645 2646 2630 2659 2661
intro 2662
gen 2663
mp 2633 2643 2664
gen 2665
mp 15 2628 2666
intro 2667
+ 1 147
= 2669 147
imp 6 2670
all 2671
ind 6
mp 526 2673 620
+ 1 9
= 2675 0
s 5
s 647
= 2678 147
refl 2677
law 2680
subst 2679 5 0 226 2681
addS 1 0
law 2683
subst 2676 2677 147 2682 2684
intro 2685
gen 2686
mp 2672 2674 2687
mp 7 2668 2688
intro 2689
gen 614
mp 4 2690 2691"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) :=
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
