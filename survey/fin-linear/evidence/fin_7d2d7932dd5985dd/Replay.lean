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
+ 0 2
z
+ 0 11
s 12
= 10 13
imp 14 6
all 15
imp 16 6
imp 9 17
all 18
all 19"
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
imp 147 83
imp 159 139
all 160
all 161
= 96 8
= 20 0
+ 96 20
= 165 11
imp 164 166
imp 163 167
all 168
all 169
all 170
all 171
+ 54 0
= 128 173
all 174
* 1 20
+ 176 0
= 8 177
imp 88 178
all 179
all 180
all 181
v n6
v n5
+ 183 184
= 185 20
v n4
+ 187 96
= 188 8
* 183 0
+ 190 187
* 184 0
+ 192 96
+ 191 193
+ 70 8
= 194 195
imp 189 196
imp 186 197
all 198
all 199
all 200
all 201
all 202
all 203
all 204
+ 8 1
s 206
s 207
+ 208 0
= 209 8
imp 210 83
all 211
imp 212 83
imp 213 83
+ 20 1
s 215
s 216
+ 217 0
= 218 8
imp 219 83
all 220
imp 221 83
imp 222 83
= 11 216
imp 224 83
all 225
imp 226 83
imp 223 227
s 2
hyp
spec 161 229 230
spec 228 0 231
spec 124 0 230
= 10 208
imp 234 83
all 235
imp 236 83
= 112 217
imp 238 83
all 239
imp 240 83
imp 222 147
imp 241 242
s 96
+ 244 0
= 245 20
imp 246 83
all 247
imp 248 83
= 245 8
imp 250 83
all 251
imp 252 83
imp 92 253
imp 249 254
all 255
s 229
spec 109 128 230
spec 256 257 258
spec 243 0 259
+ 128 54
= 261 257
spec 235 54 230
+ 9 54
= 264 0
* 1 8
s 54
+ 266 267
+ 55 268
= 0 208
= 208 0
+ 54 229
+ 54 207
= 273 0
+ 266 54
+ 51 275
+ 55 275
+ 276 277
+ 275 275
= 279 268
+ 1 54
= 281 54
+ 176 54
+ 283 283
+ 176 267
= 284 285
+ 51 283
+ 55 283
+ 287 288
+ 55 285
= 289 290
imp 286 291
imp 282 292
* 1 96
+ 294 54
+ 295 295
= 296 8
+ 51 295
+ 55 295
+ 298 299
+ 55 8
= 300 301
imp 297 302
imp 282 303
all 304
= 281 20
* 1 187
+ 307 54
+ 308 308
= 309 8
+ 51 308
+ 55 308
+ 311 312
= 313 195
imp 310 314
imp 306 315
all 316
all 317
* 1 184
+ 319 54
+ 320 96
= 321 8
+ 51 320
+ 55 96
+ 323 324
= 325 195
imp 322 326
imp 306 327
all 328
all 329
all 330
+ 51 187
+ 332 324
= 333 195
imp 189 334
imp 306 335
all 336
all 337
all 338
all 339
+ 1 184
= 341 20
+ 332 193
= 343 195
imp 189 344
imp 342 345
all 346
all 347
all 348
all 349
all 350
spec 204 1 230
spec 351 54 352
spec 340 275 353
spec 331 275 354
spec 318 54 355
spec 305 268 356
spec 293 0 357
spec 6 54 230
mp 282 358 359
+ 54 54
= 361 267
+ 1 1
= 363 1
+ 51 54
+ 365 365
+ 51 267
= 366 367
imp 362 368
imp 364 369
= 361 8
+ 51 8
= 366 372
imp 371 373
imp 364 374
all 375
= 363 20
= 366 195
imp 371 378
imp 377 379
all 380
all 381
+ 54 96
= 383 8
+ 51 96
+ 365 385
= 386 195
imp 384 387
imp 377 388
all 389
all 390
all 391
+ 332 385
= 393 195
imp 189 394
imp 377 395
all 396
all 397
all 398
all 399
spec 351 1 352
spec 400 54 401
spec 392 54 402
spec 382 1 403
spec 376 267 404
spec 370 8 405
spec 3 1 230
mp 364 406 407
= 361 0
+ 54 1
s 410
= 411 128
spec 3 54 230
refl 411
law 414
subst 412 410 54 413 415
addS 54 1
law 417
subst 409 411 267 416 418
mp 362 408 419
mp 280 360 420
= 229 277
= 54 276
+ 266 283
= 54 424
= 207 0
+ 424 0
= 273 427
imp 426 428
imp 425 429
= 54 8
= 216 0
+ 54 216
= 433 11
imp 432 434
imp 431 435
all 436
+ 54 20
= 438 11
imp 164 439
imp 431 440
all 441
all 442
spec 171 54 230
spec 443 229 444
spec 437 276 445
spec 430 277 446
= 54 275
= 54 0
+ 266 0
= 54 450
imp 449 451
spec 181 0 230
spec 180 54 453
spec 452 275 454
= 54 54
= 54 177
imp 449 457
+ 294 0
= 8 459
imp 88 460
all 461
spec 181 8 230
spec 462 54 463
spec 458 54 464
refl 54
law 466
mp 456 465 467
mp 448 455 468
mp 423 447 469
+ 54 2
+ 54 206
= 472 0
+ 266 1
+ 55 474
+ 276 475
+ 275 474
= 477 275
+ 176 1
+ 283 479
= 480 283
+ 55 479
+ 287 482
= 483 288
imp 481 484
imp 282 485
+ 294 1
+ 295 487
= 488 8
+ 55 487
+ 298 490
= 491 301
imp 489 492
imp 282 493
all 494
+ 307 1
+ 308 496
= 497 8
+ 55 496
+ 311 499
= 500 195
imp 498 501
imp 306 502
all 503
all 504
spec 331 474 354
spec 505 54 506
spec 495 275 507
spec 486 0 508
mp 282 509 359
= 410 54
+ 51 1
+ 365 512
= 513 365
imp 511 514
imp 364 515
= 410 8
= 513 372
imp 517 518
imp 364 519
all 520
= 513 195
imp 517 522
imp 377 523
all 524
all 525
spec 392 1 402
spec 526 1 527
spec 521 54 528
spec 516 8 529
mp 364 530 407
mp 511 531 413
mp 478 510 532
= 2 475
= 206 0
= 472 427
imp 535 536
imp 425 537
= 215 0
+ 54 215
= 540 11
imp 539 541
imp 431 542
all 543
spec 443 2 444
spec 544 276 545
spec 538 475 546
mp 423 547 469
+ 51 474
+ 475 549
+ 474 474
= 551 474
+ 479 479
= 553 479
+ 51 479
+ 482 555
= 556 482
imp 554 557
imp 511 558
+ 487 487
= 560 8
+ 51 487
+ 490 562
= 563 301
imp 561 564
imp 511 565
all 566
= 410 20
+ 496 496
= 569 8
+ 51 496
+ 499 571
= 572 195
imp 570 573
imp 568 574
all 575
all 576
+ 319 1
+ 578 96
= 579 8
+ 55 578
+ 581 385
= 582 195
imp 580 583
imp 568 584
all 585
all 586
all 587
+ 55 187
+ 589 385
= 590 195
imp 189 591
imp 568 592
all 593
all 594
all 595
all 596
+ 54 184
= 598 20
+ 589 193
= 600 195
imp 189 601
imp 599 602
all 603
all 604
all 605
all 606
all 607
spec 204 54 230
spec 608 1 609
spec 597 474 610
spec 588 474 611
spec 577 54 612
spec 567 474 613
spec 559 0 614
mp 511 615 413
+ 512 512
= 617 512
imp 364 618
imp 364 619
= 363 8
= 617 372
imp 621 622
imp 364 623
all 624
= 617 195
imp 621 626
imp 377 627
all 628
all 629
+ 1 96
= 631 8
+ 512 385
= 633 195
imp 632 634
imp 377 635
all 636
all 637
all 638
spec 400 1 401
spec 639 1 640
spec 630 1 641
spec 625 1 642
spec 620 8 643
mp 364 644 407
mp 364 645 407
mp 552 616 646
= 1 549
= 0 475
* 54 8
+ 650 479
= 8 651
= 1 0
+ 651 0
= 206 654
imp 653 655
imp 652 656
= 215 11
imp 653 658
imp 40 659
all 660
spec 171 0 230
spec 170 1 662
spec 661 475 663
spec 657 549 664
= 0 651
= 651 0
add0 0
law 668
+ 0 474
+ 8 479
= 671 11
= 479 0
add0 1
law 674
= 479 2
spec 52 8 230
refl 474
law 678
subst 676 266 1 677 679
subst 673 363 1 675 680
refl 670
law 682
subst 672 474 1 681 683
+ 0 479
= 651 685
spec 56 0 230
refl 475
law 688
subst 686 55 0 687 689
subst 667 670 2 684 690
subst 667 2 0 669 691
subst 666 475 0 692 689
mp 649 665 693
= 1 474
= 1 450
imp 653 696
spec 180 1 453
spec 697 474 698
= 1 1
= 1 177
imp 653 701
spec 462 1 463
spec 702 1 703
refl 1
law 705
mp 700 704 706
mp 695 699 707
mp 648 694 708
subst 535 550 475 647 709
mp 534 548 710
subst 473 476 277 533 711
spec 174 2 230
subst 426 471 277 712 713
mp 422 470 714
subst 274 278 269 421 715
spec 174 229 230
subst 271 272 269 716 717
refl 257
law 719
subst 270 257 269 718 720
+ 277 276
+ 288 287
= 723 290
imp 286 724
imp 511 725
+ 299 298
= 727 301
imp 297 728
imp 511 729
all 730
+ 312 311
= 732 195
imp 310 733
imp 568 734
all 735
all 736
+ 55 320
+ 738 385
= 739 195
imp 322 740
imp 568 741
all 742
all 743
all 744
spec 597 275 610
spec 745 275 746
spec 737 54 747
spec 731 268 748
spec 726 0 749
mp 511 750 413
mp 280 751 420
= 128 277
+ 650 283
= 9 754
+ 754 0
= 264 756
imp 449 757
imp 755 758
= 111 8
+ 111 54
= 761 11
imp 449 762
imp 760 763
all 764
= 244 8
+ 244 20
= 767 11
imp 164 768
imp 766 769
all 770
all 771
spec 171 128 230
spec 772 54 773
spec 765 277 774
spec 759 276 775
= 9 0
+ 54 8
= 778 0
= 778 427
imp 88 780
imp 425 781
spec 443 0 444
spec 442 276 783
spec 782 475 784
mp 423 785 469
mp 649 786 693
subst 779 476 277 533 787
spec 174 0 230
subst 777 173 277 788 789
mp 753 776 790
mp 423 791 469
subst 265 722 269 752 792
subst 265 269 257 721 793
mp 262 263 794
intro 795
mp 237 260 796
mp 213 797 230
mp 123 233 798
intro 799
mp 214 232 800
intro 801
gen 802
gen 803
intro 804
v n7
* 806 8
+ 807 184
* 183 8
+ 809 187
+ 808 810
= 811 0
* 185 0
+ 813 188
+ 806 183
* 815 8
+ 184 187
+ 816 817
= 818 0
+ 70 188
* 96 8
+ 821 817
+ 821 0
= 822 823
refl 820
law 825
subst 824 188 8 230 826
+ 64 817
= 818 828
refl 814
law 830
subst 829 185 20 230 831
subst 819 820 195 827 832
* 0 184
* 0 183
+ 96 187
+ 835 836
+ 834 837
= 0 818
+ 834 835
+ 840 836
* 8 183
* 8 806
+ 842 843
+ 844 0
+ 843 0
+ 842 846
= 845 847
* 20 806
+ 849 8
+ 850 0
+ 849 11
= 851 852
all 853
spec 26 834 230
spec 854 835 855
spec 848 836 856
+ 840 188
+ 844 817
= 859 845
+ 184 0
+ 0 184
= 861 862
spec 18 187 230
spec 863 96 864
refl 858
law 866
subst 860 188 836 865 867
+ 0 817
= 818 869
= 816 0
+ 184 183
* 872 0
+ 183 806
* 874 8
= 875 0
+ 192 190
+ 809 807
= 878 0
+ 834 190
+ 842 807
+ 842 0
= 881 882
* 806 0
* 0 806
= 884 885
spec 66 183 230
spec 886 0 887
refl 880
law 889
subst 883 190 835 888 890
+ 0 807
= 878 892
= 190 835
spec 66 184 230
spec 894 0 895
refl 877
law 897
subst 893 192 834 896 898
subst 879 880 840 891 899
* 874 0
+ 190 884
= 901 902
+ 806 8
* 904 0
+ 884 59
= 905 906
all 907
spec 80 184 230
spec 908 183 909
spec 903 0 910
subst 876 877 840 900 911
= 816 64
+ 806 0
+ 0 806
= 914 915
spec 18 183 230
spec 916 184 917
refl 813
law 919
subst 913 185 872 918 920
subst 871 873 840 912 921
subst 870 813 840 922 831
subst 819 858 841 868 923
subst 819 841 838 857 924
subst 839 814 838 925 831
+ 835 187
+ 834 96
+ 927 928
+ 843 184
+ 842 187
+ 930 931
= 932 0
+ 834 836
+ 835 934
+ 843 882
= 936 847
v n8
* 20 938
+ 939 11
+ 939 0
+ 8 941
= 940 942
all 943
spec 37 835 230
spec 944 834 945
spec 937 836 946
+ 187 928
+ 835 948
+ 184 931
+ 843 950
= 951 846
= 950 0
+ 834 188
+ 842 817
= 955 882
refl 954
law 957
subst 956 188 836 865 958
+ 184 882
+ 842 861
= 960 961
+ 183 11
+ 183 0
+ 8 964
= 963 965
all 966
spec 37 187 230
spec 967 834 968
spec 962 96 969
subst 953 954 934 959 970
refl 949
law 972
subst 952 948 934 971 973
+ 930 0
+ 843 861
= 975 976
+ 939 8
+ 978 0
= 979 940
all 980
spec 26 835 230
spec 981 187 982
spec 977 928 983
subst 933 949 935 974 984
subst 933 935 838 947 985
+ 927 193
+ 930 810
= 988 975
+ 0 187
= 810 990
refl 193
law 992
subst 991 192 834 896 993
refl 987
law 995
subst 989 193 928 994 996
+ 0 810
= 811 998
= 808 862
refl 191
law 1001
subst 1000 190 835 888 1002
refl 194
law 1004
subst 999 191 927 1003 1005
subst 812 987 929 997 1006
subst 812 929 838 986 1007
subst 812 838 814 926 1008
subst 812 814 195 833 1009
intro 1010
intro 1011
gen 1012
gen 1013
gen 1014
gen 1015
gen 1016
gen 1017
gen 1018
mp 205 805 1019
intro 1020
+ 294 8
= 0 1022
= 1022 0
spec 6 0 230
= 1022 16
spec 52 20 230
refl 177
law 1028
subst 1026 176 1 1027 1029
subst 1024 5 0 1025 1030
subst 1023 177 0 1031 1029
subst 164 0 177 1032 230
intro 1033
gen 1034
gen 1035
gen 1036
mp 182 1021 1037
intro 1038
+ 0 54
spec 18 0 230
spec 17 54 1041
+ 8 54
= 0 1043
= 1043 0
= 207 128
refl 229
law 1047
subst 1046 2 0 669 1048
addS 0 1
law 1050
subst 1045 229 128 1049 1051
refl 1040
law 1053
subst 1044 1040 128 1052 1054
subst 777 1040 173 1042 1055
gen 1056
mp 175 1039 1057
intro 1058
= 188 0
+ 8 20
+ 20 96
= 1062 28
refl 1061
law 1064
subst 1063 20 0 230 1065
+ 0 96
= 188 1067
refl 165
law 1069
subst 1068 96 8 230 1070
subst 1060 1061 11 1066 1071
intro 1072
intro 1073
gen 1074
gen 1075
gen 1076
gen 1077
mp 172 1059 1078
intro 1079
imp 139 83
spec 157 0 230
spec 156 8 1082
mp 1081 1083 230
mp 147 230 1084
intro 1085
dne 1086
intro 1087
gen 1088
gen 1089
mp 162 1080 1090
intro 1091
= 0 8
imp 1093 83
spec 150 0 230
spec 149 8 1095
imp 105 83
= 11 96
imp 1098 83
all 1099
imp 1100 83
imp 1097 1101
spec 141 8 230
spec 1102 0 1103
mp 135 1104 230
mp 139 1096 1105
imp 164 105
spec 94 8 230
spec 1107 0 1108
refl 0
law 1110
subst 1093 0 8 230 1111
mp 88 1109 1112
mp 92 230 1113
intro 1114
mp 1094 1106 1115
intro 1116
gen 1117
gen 1118
mp 158 1092 1119
intro 1120
spec 133 0 230
mp 127 1122 230
s 187
+ 1124 0
= 1125 96
imp 1126 83
all 1127
imp 1128 83
spec 1127 0 230
+ 1124 8
= 1131 0
+ 96 8
= 0 96
+ 187 20
= 0 1135
refl 1133
law 1137
subst 1136 1133 20 230 1138
refl 20
law 1140
subst 1134 20 1133 1139 1141
+ 187 0
= 1131 1143
= 0 20
refl 8
law 1146
subst 1145 8 128 230 1147
+ 54 1067
+ 96 128
+ 187 9
= 0 1151
= 1151 0
+ 96 173
+ 187 778
= 1155 0
+ 54 97
+ 187 8
+ 54 1158
= 1159 173
= 1143 990
spec 18 96 230
spec 1161 0 1162
refl 1157
law 1164
subst 1160 97 1067 1163 1165
+ 187 173
+ 54 1143
= 1167 1168
+ 184 11
+ 8 861
= 1170 1171
all 1172
spec 37 96 230
spec 1173 54 1174
spec 1169 0 1175
subst 1156 1157 1149 1166 1176
= 1151 1143
refl 1150
law 1179
subst 1178 128 173 1056 1180
subst 1153 1154 1149 1177 1181
subst 1152 1150 1149 1182 1180
+ 383 0
+ 54 187
+ 1185 8
= 1186 0
+ 1185 0
= 1188 1168
+ 778 0
+ 54 11
= 1190 1191
all 1192
spec 26 54 230
spec 1193 96 1194
spec 1189 0 1195
subst 1187 1157 1149 1166 1196
= 1131 16
= 1124 0
+ 96 54
spec 1161 54 1162
+ 187 54
= 0 1202
= 1202 0
+ 96 1
s 1205
+ 187 1
s 1207
= 1208 128
add0 96
law 1210
refl 1206
law 1212
subst 1209 1205 96 1211 1213
addS 96 1
law 1215
subst 1204 1206 244 1214 1216
refl 1200
law 1218
subst 1203 1200 244 1217 1219
subst 1199 1200 383 1201 1220
refl 245
law 1222
subst 1198 244 383 1221 1223
subst 1132 1184 1149 1197 1224
subst 1132 1149 1150 1183 1225
subst 1144 128 8 1148 1226
subst 1132 1133 20 1142 1227
mp 246 1130 1228
intro 1229
mp 1129 230 1230
intro 1231
gen 1232
mp 131 1123 1233
intro 1234
dne 1235
mp 249 230 1236
intro 1237
= 96 0
= 96 97
subst 1093 0 1 230 1111
= 0 1205
add0 20
law 1243
refl 215
law 1245
subst 1242 215 20 1244 1246
subst 1240 1 0 1241 1247
subst 1239 28 8 230 1248
mp 40 230 1249
intro 1250
dne 1251
mp 249 230 1252
intro 1253
mp 127 1238 1254
intro 1255
dne 1256
mp 249 230 1257
intro 1258
gen 1259
mp 91 230 1260
intro 1261
dne 1262
intro 1263
intro 1264
gen 1265
gen 1266
mp 151 1121 1267
intro 1268
= 11 111
imp 1270 83
all 1271
imp 1272 83
imp 159 1273
all 1274
imp 141 1275
all 1276
imp 86 83
= 11 1
imp 1279 83
all 1280
imp 1281 83
imp 1278 1282
all 1283
ind 141
spec 86 0 230
mp 86 230 1286
intro 1287
dne 1288
intro 1289
gen 1290
mp 1284 1285 1291
= 28 244
imp 1293 83
all 1294
imp 1295 83
= 11 1124
imp 1297 83
all 1298
imp 1299 83
spec 118 0 230
spec 117 20 1301
= 1143 8
imp 1303 83
all 1304
imp 1305 83
imp 1306 83
= 11 187
imp 1308 83
all 1309
imp 1310 83
imp 1307 1311
spec 1312 0 230
= 1125 8
imp 1314 83
all 1315
imp 1316 83
= 1125 9
imp 1318 83
all 1319
imp 1320 83
imp 1306 1321
spec 118 20 230
spec 1322 0 1323
mp 105 1324 230
subst 1317 128 8 1148 1325
mp 249 230 1326
intro 1327
mp 1097 1313 1328
mp 1101 1302 1329
subst 1300 128 8 1148 1330
mp 1296 230 1331
intro 1332
gen 1333
mp 131 1123 1334
intro 1335
dne 1336
mp 1273 230 1337
intro 1338
= 11 244
imp 1340 83
all 1341
imp 1342 83
spec 86 9 230
subst 1343 1 0 1241 1344
mp 1273 230 1345
intro 1346
mp 127 1339 1347
intro 1348
dne 1349
intro 1350
gen 1351
intro 1352
gen 1353
mp 1277 1292 1354
mp 142 1269 1355
intro 1356
= 128 1
imp 1358 83
= 9 128
imp 1360 83
all 1361
imp 1362 83
imp 1359 1363
imp 133 1364
all 1365
imp 700 83
= 1 128
imp 1368 83
all 1369
imp 1370 83
imp 1367 1371
ind 133
mp 700 230 706
intro 1374
dne 1375
intro 1376
mp 1372 1373 1377
= 128 128
spec 1361 0 230
refl 128
law 1381
mp 1379 1380 1382
intro 1383
intro 1384
intro 1385
gen 1386
mp 1366 1378 1387
mp 134 1357 1388
intro 1389
nz 0
law 1391
+ 8 128
= 1393 206
+ 0 9
= 1395 2
= 9 1
imp 1396 1397
+ 0 111
= 1399 16
imp 1400 760
all 1401
spec 49 128 230
spec 1402 1 1403
spec 1398 8 1404
+ 20 9
= 1406 0
+ 111 8
= 1408 0
= 0 215
add0 8
law 1411
refl 206
law 1413
subst 1410 206 8 1412 1414
subst 1409 8 206 1415 230
+ 54 16
= 0 1408
+ 438 8
= 1419 0
+ 54 21
= 1421 173
= 28 45
spec 18 8 230
spec 1423 0 1424
refl 1191
law 1426
subst 1422 11 16 1425 1427
+ 438 0
+ 54 28
= 1429 1430
spec 1193 8 1194
spec 1431 0 1432
subst 1420 1191 1417 1428 1433
= 1408 16
= 111 0
spec 1423 54 1424
+ 20 54
= 0 1438
= 1438 0
= 216 128
refl 207
law 1442
subst 1441 206 8 1412 1443
addS 8 1
law 1445
subst 1440 207 9 1444 1446
refl 1043
law 1448
subst 1439 1043 9 1447 1449
subst 1436 1043 778 1437 1450
refl 10
law 1452
subst 1435 9 778 1451 1453
subst 1409 1190 1417 1434 1454
subst 1418 10 1417 1455 1453
+ 8 173
+ 20 778
= 1458 0
+ 20 173
= 1460 1430
+ 96 11
+ 8 97
= 1462 1463
all 1464
spec 37 8 230
spec 1465 54 1466
spec 1461 0 1467
subst 1459 1191 1417 1428 1468
= 1406 28
refl 1393
law 1471
subst 1470 128 173 1056 1472
subst 1407 1457 1417 1469 1473
subst 1407 1417 10 1456 1474
subst 1407 10 206 1416 1475
mp 1394 1405 1476
mp 1358 1392 1477
mp 83 230 1478
intro 1479
gen 1480
mp 122 230 1481
intro 1482
dne 1483
intro 1484
gen 1485
mp 125 1390 1486
intro 1487
= 245 111
imp 1489 83
all 1490
imp 1491 83
spec 1490 0 230
+ 244 8
= 1494 128
= 0 1133
refl 28
law 1497
subst 1496 28 8 230 1498
subst 1145 8 28 1499 1147
= 1494 0
+ 54 45
s 28
s 1133
= 0 1504
= 1504 0
+ 45 54
+ 8 96
+ 1508 54
= 1509 0
+ 0 438
= 1457 1191
spec 37 0 230
spec 36 54 1513
spec 1512 20 1514
+ 0 1438
+ 8 1200
= 1517 11
= 97 1067
spec 18 20 230
spec 1519 54 1520
refl 1516
law 1522
subst 1518 1438 438 1521 1523
+ 1508 0
= 1525 1463
spec 26 0 230
spec 25 20 1527
spec 1526 54 1528
subst 1510 1516 1511 1524 1529
subst 1510 1511 1502 1515 1530
s 45
= 0 1509
+ 45 1
s 1534
+ 1508 1
s 1536
= 1537 128
add0 45
law 1539
refl 1535
law 1541
subst 1538 1534 45 1540 1542
addS 45 1
law 1544
subst 1510 1535 1532 1543 1545
refl 1507
law 1547
subst 1533 1507 1532 1546 1548
= 1504 128
spec 1519 0 1520
refl 1503
law 1552
subst 1550 28 45 1551 1553
subst 1506 1532 1507 1549 1554
subst 1506 1507 1502 1531 1555
subst 1505 1503 1502 1556 1553
+ 383 8
= 1558 0
+ 54 1133
= 1560 173
refl 1430
law 1562
subst 1561 28 45 1551 1563
= 1184 1157
spec 1193 20 1194
spec 1565 0 1566
subst 1559 1430 1502 1564 1567
= 1494 16
= 244 0
= 0 1200
= 1200 0
= 1206 128
refl 216
law 1574
subst 1573 215 20 1244 1575
addS 20 1
law 1577
subst 1572 216 111 1576 1578
refl 1438
law 1580
subst 1571 1438 111 1579 1581
subst 1570 1438 438 1521 1582
refl 112
law 1584
subst 1569 111 438 1583 1585
subst 1501 1429 1502 1568 1586
subst 1501 1502 1503 1557 1587
subst 1495 28 8 1500 1588
mp 113 1493 1589
intro 1590
mp 1492 230 1591
intro 1592
gen 1593
mp 91 230 1594
intro 1595
dne 1596
intro 1597
gen 1598
gen 1599
mp 119 1488 1600
intro 1601
= 1143 20
imp 1603 83
all 1604
imp 1605 83
= 861 96
imp 1607 83
all 1608
imp 1609 83
+ 187 11
= 1611 20
spec 1608 11 230
+ 184 21
= 1614 0
= 0 1158
refl 97
law 1617
subst 1616 97 20 230 1618
subst 1134 20 97 1619 1141
= 1614 16
= 0 187
+ 184 20
= 0 1623
refl 1158
law 1625
subst 1624 1158 96 230 1626
refl 96
law 1628
subst 1622 96 1158 1627 1629
+ 8 187
+ 0 1631
+ 1158 0
+ 1623 8
= 0 1634
= 1634 0
+ 1631 0
+ 20 184
+ 1638 8
= 1639 0
+ 8 990
spec 1465 0 1466
spec 35 187 1642
+ 8 1143
+ 184 8
+ 20 1645
= 1646 28
spec 863 0 864
refl 1644
law 1649
subst 1647 1143 990 1648 1650
+ 1638 0
+ 20 861
= 1652 1653
+ 1133 0
= 1655 1462
all 1656
spec 26 8 230
spec 1657 187 1658
spec 1654 0 1659
subst 1640 1644 1641 1651 1660
subst 1640 1641 1632 1643 1661
= 1634 16
spec 863 8 864
refl 1633
law 1665
subst 1663 1158 1631 1664 1666
subst 1636 1637 1632 1662 1667
subst 1635 1633 1632 1668 1666
+ 187 16
+ 184 1061
= 1671 0
+ 0 1158
+ 8 1623
= 1674 11
refl 1673
law 1676
subst 1675 1158 1631 1664 1677
spec 967 0 968
spec 1172 8 1679
subst 1672 1673 1632 1678 1680
= 1614 861
refl 1611
law 1683
subst 1682 11 16 1425 1684
subst 1615 1670 1632 1681 1685
subst 1615 1632 1633 1669 1686
subst 1621 1158 96 1630 1687
subst 1615 97 20 1620 1688
mp 1612 1613 1689
intro 1690
mp 1610 230 1691
intro 1692
gen 1693
mp 100 230 1694
intro 1695
dne 1696
mp 1606 230 1697
intro 1698
gen 1699
mp 100 230 1700
intro 1701
dne 1702
intro 1703
intro 1704
gen 1705
gen 1706
gen 1707
mp 110 1602 1708
intro 1709
spec 90 1 230
subst 539 8 0 230 1412
mp 535 1711 1712
intro 1713
intro 1714
gen 1715
gen 1716
mp 95 1710 1717
intro 1718
spec 84 0 230
mp 6 1720 1025
intro 1721
gen 1722
mp 87 1719 1723
intro 1724
* 165 8
= 1726 0
* 0 21
* 8 165
= 1729 0
* 0 20
+ 1731 64
* 8 96
* 8 20
+ 1733 1734
= 1735 0
+ 70 64
+ 821 1734
= 1738 823
spec 66 0 230
spec 65 8 1740
refl 1737
law 1742
subst 1739 64 59 1741 1743
+ 0 1734
= 1735 1745
spec 65 20 1740
refl 1732
law 1748
subst 1746 1731 70 1747 1749
subst 1736 1737 77 1744 1750
* 8 97
+ 1733 59
= 1752 1753
spec 74 0 230
spec 73 20 1755
spec 1754 8 1756
subst 1730 1732 77 1751 1757
* 165 0
* 0 165
= 1759 1760
spec 66 21 230
spec 1761 0 1762
subst 1727 1728 77 1758 1763
gen 1764
gen 1765
gen 1766
mp 81 1725 1767
intro 1768
* 20 1393
* 20 128
+ 69 1771
= 1770 1772
imp 72 1773
all 1774
* 8 2
* 8 1
+ 59 1777
= 1776 1778
ind 72
* 20 206
= 1781 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1785 1786
* 20 1
= 0 1788
mul0 8
law 1790
refl 1777
law 1792
subst 1789 1777 1 1791 1793
refl 1784
law 1795
subst 1787 1 1777 1794 1796
= 0 1785
add0 59
law 1799
subst 1798 1784 59 1800 1796
subst 1783 1784 1778 1797 1801
= 1781 70
refl 1776
law 1804
subst 1803 2 0 669 1805
subst 1782 59 1778 1802 1806
mp 1779 1780 1807
* 96 1406
= 1809 0
* 20 12
s 21
* 96 1812
= 1813 0
+ 68 20
* 96 21
+ 1816 96
= 1817 0
+ 71 20
* 96 20
+ 1820 821
+ 1821 96
= 1822 0
+ 70 20
+ 69 1824
+ 821 96
+ 1820 1826
+ 1820 0
= 1827 1828
* 96 9
= 0 1830
mulS 20 0
law 1832
refl 1771
law 1834
subst 1831 1771 1824 1833 1835
refl 1825
law 1837
subst 1829 1824 1771 1836 1838
+ 1821 0
+ 1820 823
= 1840 1841
* 187 96
+ 1843 8
+ 1844 0
+ 1843 11
= 1845 1846
all 1847
spec 26 69 230
spec 1848 70 1849
spec 1842 20 1850
subst 1823 1825 1772 1839 1851
= 1817 1067
refl 1815
law 1854
subst 1853 68 71 230 1855
subst 1818 1819 1772 1852 1856
mulS 20 11
law 1858
subst 1814 1815 1772 1857 1859
* 96 0
= 1809 1861
addS 8 0
law 1863
refl 1770
law 1865
subst 1862 1393 12 1864 1866
subst 1810 1811 1772 1860 1867
intro 1868
gen 1869
mp 1775 1808 1870
gen 1871
gen 1872
mp 75 1769 1873
intro 1874
* 8 128
* 128 8
= 1876 1877
imp 65 1878
all 1879
* 0 1
= 1881 51
ind 65
= 1777 0
= 0 266
spec 52 0 230
refl 51
law 1887
subst 1885 51 1 1886 1888
mul0 0
law 1890
subst 1884 1 51 1889 1891
mp 1882 1883 1892
* 20 9
= 1894 0
+ 59 8
+ 69 20
= 1897 0
+ 64 8
* 9 20
= 0 1900
spec 62 0 230
spec 61 8 1902
refl 1877
law 1904
subst 1901 1877 1899 1903 1905
= 1897 45
refl 1896
law 1908
subst 1907 59 64 230 1909
subst 1898 1899 1877 1906 1910
mulS 8 0
law 1912
subst 1895 1896 1877 1911 1913
intro 1914
gen 1915
mp 1880 1893 1916
gen 1917
mp 67 1875 1918
intro 1919
* 9 128
+ 1876 128
= 1921 1922
imp 61 1923
all 1924
* 128 1
+ 1881 1
= 1926 1927
ind 61
* 9 1
= 1930 0
+ 1777 1
= 0 1932
add0 1881
law 1934
refl 1927
law 1936
subst 1933 1927 1881 1935 1937
= 0 1777
refl 1881
law 1940
subst 1939 1881 1 1891 1941
subst 653 1881 1927 1938 1942
mul0 128
law 1944
subst 1931 1 1927 1943 1945
mp 1928 1929 1946
* 111 9
= 1948 0
+ 58 9
* 111 8
+ 1951 111
= 1952 0
+ 60 9
+ 69 8
+ 1955 111
= 1956 0
+ 60 8
s 1958
+ 1955 20
s 1960
= 1961 0
+ 1896 0
s 1963
+ 1897 8
s 1965
= 1966 0
+ 1896 128
+ 1897 9
= 1969 1395
= 0 1894
refl 1876
law 1972
subst 1971 1876 1896 1913 1973
refl 1968
law 1975
subst 1970 1896 1876 1974 1976
= 0 1969
addS 1896 0
law 1979
subst 1978 1968 1964 1980 1976
subst 1967 1968 1922 1977 1981
= 1961 128
+ 1955 0
+ 1786 8
= 1984 1985
+ 1820 8
+ 1987 0
+ 1828 8
= 1988 1989
all 1990
spec 32 59 230
spec 1991 0 1992
spec 1986 8 1993
refl 1959
law 1995
subst 1983 1958 1963 1994 1996
subst 1962 1964 1922 1982 1997
addS 60 8
law 1999
subst 1957 1959 1922 1998 2000
= 1952 1399
refl 1950
law 2003
subst 2002 58 60 230 2004
subst 1953 1954 1922 2001 2005
mulS 9 0
law 2007
subst 1949 1950 1922 2006 2008
intro 2009
gen 2010
mp 1925 1947 2011
gen 2012
mp 63 1920 2013
intro 2014
* 54 128
= 2016 128
imp 56 2017
all 2018
* 54 1
= 2020 1
ind 56
mul0 54
law 2023
mp 2021 2022 2024
* 54 9
= 2026 0
+ 55 54
+ 650 54
= 2029 0
+ 55 1
s 2031
+ 650 1
s 2033
= 2034 0
s 55
s 650
= 2037 128
refl 2036
law 2039
subst 2038 55 0 230 2040
= 2034 128
add0 55
law 2043
refl 2032
law 2045
subst 2042 2031 55 2044 2046
subst 2035 2036 128 2041 2047
addS 55 1
law 2049
subst 2030 2032 128 2048 2050
mulS 54 0
law 2052
subst 2027 2028 128 2051 2053
intro 2054
gen 2055
mp 2019 2025 2056
mp 57 2015 2057
intro 2058
* 1 128
= 2060 1
imp 52 2061
all 2062
* 1 1
= 2064 1
ind 52
mul0 1
law 2067
mp 2065 2066 2068
* 1 9
= 2070 0
= 474 0
add0 51
law 2073
subst 2072 51 1 230 2074
mulS 1 0
law 2076
subst 2071 512 1 2075 2077
intro 2078
gen 2079
mp 2063 2069 2080
mp 53 2059 2081
intro 2082
= 97 28
= 96 20
imp 2084 2085
= 1143 11
= 187 8
imp 2087 2088
all 2089
spec 43 20 230
spec 2090 8 2091
spec 2086 0 2092
= 1133 0
= 1508 0
spec 17 8 1041
subst 2095 16 11 2096 230
subst 2094 45 11 2097 1551
mp 39 2093 2098
intro 2099
gen 2100
gen 2101
gen 2102
mp 50 2083 2103
intro 2104
+ 20 128
= 2106 1393
imp 2107 40
imp 41 2108
all 2109
= 206 2
imp 2111 88
ind 41
subst 539 2 0 669 230
subst 164 206 0 2114 1415
intro 2115
mp 2112 2113 2116
= 1503 12
inj 28 11
law 2119
+ 96 9
= 2121 0
subst 2122 1393 12 1864 230
= 0 2121
addS 20 0
law 2125
refl 2106
law 2127
subst 2124 2106 1503 2126 2128
subst 1506 2106 12 2123 2129
mp 2118 2120 2130
mp 39 230 2131
intro 2132
intro 2133
gen 2134
mp 2110 2117 2135
gen 2136
gen 2137
mp 44 2105 2138
intro 2139
+ 96 21
= 2141 0
+ 165 8
= 2143 0
+ 1061 0
+ 1062 0
+ 20 97
= 2146 2147
spec 1657 20 1658
spec 2148 0 2149
= 2143 16
spec 1519 8 1520
refl 22
law 2153
subst 2151 21 1061 2152 2154
subst 2144 2145 34 2150 2155
= 0 2143
+ 165 0
+ 96 28
= 2158 2159
= 1633 1611
all 2161
spec 26 20 230
spec 2162 8 2163
spec 2160 0 2164
subst 2157 22 23 2165 2154
subst 2142 22 34 2156 2166
gen 2167
gen 2168
gen 2169
mp 38 2140 2170
intro 2171
+ 20 16
+ 1133 20
= 0 2174
spec 2162 0 2163
spec 1656 8 2176
refl 29
law 2178
subst 2175 29 2173 2177 2179
= 2141 97
refl 23
law 2182
subst 2181 11 16 1425 2183
subst 2142 2173 29 2180 2184
subst 2144 23 29 2185 2165
gen 2186
gen 2187
gen 2188
mp 33 2172 2189
intro 2190
+ 21 128
+ 20 1393
= 2192 2193
imp 24 2194
all 2195
+ 11 1
+ 8 2
= 2197 2198
ind 24
+ 21 1
= 2201 0
= 21 28
= 0 206
refl 2
law 2205
subst 2204 2 0 669 2206
refl 11
law 2208
subst 2203 0 2 2207 2209
add0 11
law 2211
subst 2202 11 2198 2210 2212
mp 2199 2200 2213
+ 165 9
= 2215 0
s 22
s 2143
= 2218 0
s 23
s 2141
= 2221 0
+ 20 12
+ 96 1812
= 2224 97
= 0 1406
subst 2226 1393 12 1864 1472
refl 2223
law 2228
subst 2225 12 1393 2227 2229
= 0 2224
addS 20 11
law 2232
subst 2231 2223 2220 2233 2229
subst 2222 2223 2193 2230 2234
= 2218 128
refl 2217
law 2237
subst 2236 22 23 230 2238
subst 2219 2220 2193 2235 2239
addS 21 0
law 2241
subst 2216 2217 2193 2240 2242
intro 2243
gen 2244
mp 2196 2214 2245
gen 2246
gen 2247
mp 27 2191 2248
intro 2249
+ 128 8
= 1393 2251
imp 17 2252
all 2253
= 2 5
ind 17
+ 1 8
= 0 2257
refl 5
law 2259
subst 2258 5 0 1025 2260
subst 535 0 5 2261 669
mp 2255 2256 2262
= 1812 0
s 16
+ 9 20
= 0 2266
spec 14 0 230
spec 13 8 2268
refl 2251
law 2270
subst 2267 2251 2265 2269 2271
= 1812 128
refl 12
law 2274
subst 2273 11 16 230 2275
subst 2264 2265 2251 2272 2276
subst 1407 12 2251 2277 1864
intro 2278
gen 2279
mp 2254 2263 2280
gen 2281
mp 19 2250 2282
intro 2283
+ 9 128
s 1393
= 2285 2286
imp 13 2287
all 2288
+ 128 1
= 2290 229
ind 13
+ 9 1
= 2293 0
subst 1360 0 2 2207 1382
add0 128
law 2296
subst 2294 128 229 2295 2297
mp 2291 2292 2298
+ 111 9
= 2300 0
s 10
s 1408
= 2303 0
s 12
s 1812
= 2306 128
refl 2305
law 2308
subst 2307 12 1393 2227 2309
= 2303 128
refl 2302
law 2312
subst 2311 10 12 230 2313
subst 2304 2305 2286 2310 2314
addS 9 0
law 2316
subst 2301 2302 2286 2315 2317
intro 2318
gen 2319
mp 2289 2299 2320
gen 2321
mp 15 2284 2322
intro 2323
+ 1 128
= 2325 128
imp 6 2326
all 2327
ind 6
mp 364 2329 675
+ 1 9
= 2331 0
s 5
s 2257
= 2334 128
refl 2333
law 2336
subst 2335 5 0 230 2337
addS 1 0
law 2339
subst 2332 2333 128 2338 2340
intro 2341
gen 2342
mp 2328 2330 2343
mp 7 2324 2344
intro 2345
gen 669
mp 4 2346 2347"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = (Nat.succ (n1 + 0))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, ((n1 + n2) = (Nat.succ (n1 + 0))))))) :=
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
