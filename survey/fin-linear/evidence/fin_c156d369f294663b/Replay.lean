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
* 0 3
+ 1 11
= 12 1
imp 10 13
all 14"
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
* 57 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 5 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 8 0
= 28 8
imp 98 92
all 99
imp 100 92
imp 97 101
all 102
all 103
v n3
+ 105 0
= 106 20
imp 107 92
all 108
imp 109 92
= 106 8
imp 111 92
all 112
imp 113 92
imp 101 114
imp 110 115
all 116
all 117
all 118
s 20
+ 120 0
= 121 9
imp 122 92
all 123
imp 124 92
imp 101 125
all 126
all 127
= 10 8
imp 129 92
all 130
imp 131 92
imp 132 92
all 133
= 0 1
imp 135 92
s 0
= 8 137
imp 138 92
all 139
imp 140 92
imp 136 141
all 142
imp 101 92
= 11 20
imp 145 92
all 146
imp 147 92
imp 144 148
all 149
all 150
imp 97 92
= 121 8
imp 153 92
all 154
imp 155 92
imp 152 156
imp 101 157
all 158
all 159
imp 148 97
imp 101 161
all 162
all 163
= 10 20
imp 165 92
all 166
imp 167 92
imp 144 168
all 169
all 170
imp 156 92
imp 172 148
all 173
all 174
= 105 8
= 20 0
+ 105 20
= 178 11
imp 177 179
imp 176 180
all 181
all 182
all 183
all 184
+ 57 0
= 137 186
all 187
* 1 20
+ 189 0
= 8 190
imp 97 191
all 192
all 193
all 194
* 105 20
= 196 62
imp 177 197
imp 176 198
all 199
all 200
all 201
all 202
v n5
v n4
* 204 205
= 206 20
* 204 105
= 208 8
* 205 0
+ 210 105
* 204 211
+ 73 8
= 212 213
imp 209 214
imp 207 215
all 216
all 217
all 218
all 219
all 220
all 221
v n6
+ 223 204
= 224 20
+ 205 105
= 226 8
* 223 0
+ 228 205
* 204 0
+ 230 105
+ 229 231
= 232 213
imp 227 233
imp 225 234
all 235
all 236
all 237
all 238
all 239
all 240
all 241
* 1 8
+ 57 243
= 186 244
imp 245 92
all 246
imp 247 92
+ 244 0
= 249 57
imp 250 92
all 251
imp 252 92
+ 57 189
+ 254 0
= 255 8
imp 256 92
all 257
imp 258 92
= 11 254
imp 260 92
all 261
imp 262 92
= 244 0
imp 263 264
imp 259 265
+ 57 54
hyp
spec 163 267 268
spec 266 57 269
s 57
+ 271 0
= 272 244
imp 273 92
all 274
imp 275 92
imp 276 92
= 272 8
imp 278 92
all 279
imp 280 92
imp 281 92
= 11 57
imp 283 92
all 284
imp 285 92
imp 282 286
spec 174 57 268
spec 287 267 288
s 244
+ 290 0
= 291 244
imp 292 92
all 293
imp 294 92
spec 133 267 268
= 291 271
imp 297 92
all 298
imp 299 92
s 254
+ 301 0
= 302 271
imp 303 92
all 304
imp 305 92
= 302 8
imp 307 92
all 308
imp 309 92
imp 281 310
imp 306 311
* 1 105
+ 57 313
s 314
+ 315 0
= 316 20
imp 317 92
all 318
imp 319 92
= 316 8
imp 321 92
all 322
imp 323 92
imp 101 324
imp 320 325
all 326
s 267
spec 118 328 268
spec 327 271 329
spec 312 267 330
+ 328 1
= 332 271
spec 298 1 268
+ 290 1
= 335 0
+ 54 271
= 0 271
= 271 0
+ 57 57
= 340 0
+ 54 57
+ 342 342
= 340 271
+ 1 1
= 345 1
= 343 337
imp 344 347
imp 346 348
= 340 8
+ 54 8
= 343 351
imp 350 352
imp 346 353
all 354
= 345 20
= 343 213
imp 350 357
imp 356 358
all 359
all 360
+ 57 105
= 362 8
+ 54 105
+ 342 364
= 365 213
imp 363 366
imp 356 367
all 368
all 369
all 370
+ 54 205
+ 372 364
= 373 213
imp 227 374
imp 356 375
all 376
all 377
all 378
all 379
+ 1 204
= 381 20
+ 372 231
= 383 213
imp 227 384
imp 382 385
all 386
all 387
all 388
all 389
all 390
spec 241 1 268
spec 391 1 392
spec 380 57 393
spec 371 57 394
spec 361 1 395
spec 355 271 396
spec 349 0 397
spec 3 1 268
mp 346 398 399
+ 57 1
s 401
= 402 137
spec 3 57 268
refl 402
law 405
subst 403 401 57 404 406
addS 57 1
law 408
subst 341 402 271 407 409
mp 344 400 410
= 57 342
+ 243 57
= 57 413
= 57 0
+ 413 0
= 340 416
imp 415 417
imp 414 418
= 57 8
= 340 11
imp 415 421
imp 420 422
all 423
+ 57 20
= 425 11
imp 177 426
imp 420 427
all 428
all 429
spec 184 57 268
spec 430 57 431
spec 424 342 432
spec 419 342 433
= 57 57
+ 243 0
= 57 436
imp 415 437
spec 194 0 268
spec 193 57 439
spec 438 57 440
refl 57
law 442
mp 435 441 443
mp 412 434 444
mp 412 445 444
subst 341 343 337 411 446
spec 187 57 268
subst 339 340 337 447 448
refl 271
law 450
subst 338 271 337 449 451
+ 54 1
+ 337 453
+ 271 1
= 455 271
= 454 337
imp 456 457
imp 346 458
= 455 8
= 454 351
imp 460 461
imp 346 462
all 463
= 454 213
imp 460 465
imp 356 466
all 467
all 468
+ 271 105
= 470 8
+ 337 364
= 472 213
imp 471 473
imp 356 474
all 475
all 476
all 477
spec 380 271 393
spec 478 1 479
spec 469 1 480
spec 464 271 481
spec 459 0 482
mp 346 483 399
spec 3 271 268
mp 456 484 485
= 1 453
= 328 337
+ 243 271
= 290 489
= 1 0
+ 489 0
= 335 492
imp 491 493
imp 490 494
= 301 8
+ 301 1
= 497 11
imp 491 498
imp 496 499
all 500
= 315 8
+ 315 20
= 503 11
imp 177 504
imp 502 505
all 506
all 507
spec 184 328 268
spec 508 1 509
spec 501 337 510
spec 495 453 511
= 290 0
+ 57 267
+ 57 244
= 515 0
= 267 342
= 515 416
imp 264 518
imp 414 519
= 254 0
+ 57 254
= 522 11
imp 521 523
imp 420 524
all 525
spec 430 267 431
spec 526 342 527
spec 520 342 528
mp 412 529 444
+ 342 453
= 401 57
= 531 342
imp 532 533
imp 346 534
= 401 8
= 531 351
imp 536 537
imp 346 538
all 539
= 531 213
imp 536 541
imp 356 542
all 543
all 544
spec 371 1 394
spec 545 1 546
spec 540 57 547
spec 535 0 548
mp 346 549 399
mp 532 550 404
= 54 453
= 243 0
= 244 416
imp 553 554
imp 414 555
= 189 0
= 254 11
imp 557 558
imp 420 559
all 560
spec 430 54 431
spec 561 342 562
spec 556 453 563
mp 412 564 444
+ 58 1
* 1 566
* 1 1
= 568 1
* 1 57
= 570 1
= 567 453
imp 569 572
imp 571 573
= 568 8
= 567 351
imp 575 576
imp 571 577
all 578
= 570 20
= 567 213
imp 575 581
imp 580 582
all 583
all 584
= 313 8
+ 58 105
* 1 587
= 588 213
imp 586 589
imp 580 590
all 591
all 592
all 593
* 1 205
= 595 20
* 1 211
= 597 213
imp 586 598
imp 596 599
all 600
all 601
all 602
all 603
spec 221 1 268
spec 604 57 605
spec 594 1 606
spec 585 1 607
spec 579 1 608
spec 574 0 609
spec 55 57 268
mp 571 610 611
spec 52 1 268
mp 569 612 613
= 0 566
= 1 1
= 243 54
imp 97 617
imp 616 618
= 1 8
= 189 62
imp 177 621
imp 620 622
all 623
all 624
spec 202 1 268
spec 625 0 626
spec 624 1 627
spec 619 566 628
refl 1
law 630
mp 616 629 631
* 57 8
+ 633 1
= 0 634
= 634 0
add0 0
law 637
= 634 2
spec 59 0 268
refl 566
law 641
subst 639 58 0 640 642
subst 636 2 0 638 643
subst 635 566 0 644 642
mp 615 632 645
subst 553 567 453 614 646
mp 552 565 647
subst 264 531 342 551 648
mp 517 530 649
subst 516 343 337 411 650
spec 187 267 268
subst 513 514 337 651 652
mp 488 512 653
= 1 436
imp 491 655
spec 193 1 439
spec 656 1 657
mp 616 658 631
mp 487 654 659
subst 336 454 337 486 660
subst 336 337 271 452 661
mp 333 334 662
intro 663
mp 300 331 664
mp 276 665 268
mp 295 296 666
intro 667
mp 277 289 668
mp 253 270 669
= 291 57
imp 671 92
all 672
imp 673 92
imp 674 92
imp 310 92
imp 676 263
spec 174 267 268
spec 677 57 678
= 272 57
imp 680 92
all 681
imp 682 92
spec 133 57 268
= 272 290
imp 685 92
all 686
imp 687 92
= 272 301
imp 689 92
all 690
imp 691 92
imp 310 281
imp 692 693
= 272 20
imp 695 92
all 696
imp 697 92
imp 101 281
imp 698 699
all 700
spec 118 271 268
spec 701 328 702
spec 694 57 703
= 455 328
spec 686 1 268
= 455 0
= 0 290
refl 328
law 709
subst 708 328 337 653 710
= 271 337
= 271 489
= 455 492
imp 491 714
imp 713 715
= 271 8
= 455 11
imp 491 718
imp 717 719
all 720
+ 271 20
= 722 11
imp 177 723
imp 717 724
all 725
all 726
spec 184 271 268
spec 727 1 728
spec 721 337 729
spec 716 453 730
mp 712 731 449
mp 487 732 659
subst 707 454 337 486 733
subst 707 337 328 711 734
mp 705 706 735
intro 736
mp 688 704 737
mp 674 738 268
mp 683 684 739
intro 740
mp 675 679 741
mp 248 670 742
intro 743
gen 744
intro 745
v n7
* 747 8
+ 748 204
* 223 8
+ 750 205
+ 749 751
= 752 0
* 224 0
+ 754 226
+ 747 223
* 756 8
+ 204 205
+ 757 758
= 759 0
+ 73 226
* 105 8
+ 762 758
+ 762 0
= 763 764
refl 761
law 766
subst 765 226 8 268 767
+ 67 758
= 759 769
refl 755
law 771
subst 770 224 20 268 772
subst 760 761 213 768 773
* 0 204
* 0 223
+ 105 205
+ 776 777
+ 775 778
= 0 759
+ 775 776
+ 781 777
* 8 223
* 8 747
+ 783 784
+ 785 0
+ 784 0
+ 783 787
= 786 788
* 20 747
+ 790 8
+ 791 0
+ 790 11
= 792 793
all 794
spec 26 775 268
spec 795 776 796
spec 789 777 797
+ 781 226
+ 785 758
= 800 786
+ 204 0
+ 0 204
= 802 803
spec 18 205 268
spec 804 105 805
refl 799
law 807
subst 801 226 777 806 808
+ 0 758
= 759 810
= 757 0
+ 204 223
* 813 0
+ 223 747
* 815 8
= 816 0
+ 230 228
+ 750 748
= 819 0
+ 775 228
+ 783 748
+ 783 0
= 822 823
* 747 0
* 0 747
= 825 826
spec 69 223 268
spec 827 0 828
refl 821
law 830
subst 824 228 776 829 831
+ 0 748
= 819 833
= 228 776
spec 69 204 268
spec 835 0 836
refl 818
law 838
subst 834 230 775 837 839
subst 820 821 781 832 840
* 815 0
+ 228 825
= 842 843
+ 747 8
* 845 0
+ 825 62
= 846 847
all 848
spec 83 204 268
spec 849 223 850
spec 844 0 851
subst 817 818 781 841 852
= 757 67
+ 747 0
+ 0 747
= 855 856
spec 18 223 268
spec 857 204 858
refl 754
law 860
subst 854 224 813 859 861
subst 812 814 781 853 862
subst 811 754 781 863 772
subst 760 799 782 809 864
subst 760 782 779 798 865
subst 780 755 779 866 772
+ 776 205
+ 775 105
+ 868 869
+ 784 204
+ 783 205
+ 871 872
= 873 0
+ 775 777
+ 776 875
+ 784 823
= 877 788
v n8
* 20 879
+ 880 11
+ 880 0
+ 8 882
= 881 883
all 884
spec 37 776 268
spec 885 775 886
spec 878 777 887
+ 205 869
+ 776 889
+ 204 872
+ 784 891
= 892 787
= 891 0
+ 775 226
+ 783 758
= 896 823
refl 895
law 898
subst 897 226 777 806 899
+ 204 823
+ 783 802
= 901 902
+ 223 11
+ 223 0
+ 8 905
= 904 906
all 907
spec 37 205 268
spec 908 775 909
spec 903 105 910
subst 894 895 875 900 911
refl 890
law 913
subst 893 889 875 912 914
+ 871 0
+ 784 802
= 916 917
+ 880 8
+ 919 0
= 920 881
all 921
spec 26 776 268
spec 922 205 923
spec 918 869 924
subst 874 890 876 915 925
subst 874 876 779 888 926
+ 868 231
+ 871 751
= 929 916
+ 0 205
= 751 931
refl 231
law 933
subst 932 230 775 837 934
refl 928
law 936
subst 930 231 869 935 937
+ 0 751
= 752 939
= 749 803
refl 229
law 942
subst 941 228 776 829 943
refl 232
law 945
subst 940 229 868 944 946
subst 753 928 870 938 947
subst 753 870 779 927 948
subst 753 779 755 867 949
subst 753 755 213 774 950
intro 951
intro 952
gen 953
gen 954
gen 955
gen 956
gen 957
gen 958
gen 959
mp 242 746 960
intro 961
* 204 8
+ 963 205
* 223 964
= 965 0
* 206 0
+ 967 208
* 223 204
* 969 8
* 223 205
+ 970 971
= 972 0
+ 73 208
+ 762 971
= 975 764
refl 974
law 977
subst 976 208 8 268 978
+ 67 971
= 972 980
refl 968
law 982
subst 981 206 20 268 983
subst 973 974 213 979 984
* 205 204
* 0 986
* 105 204
+ 987 988
= 0 972
+ 987 208
* 204 223
* 8 992
+ 993 971
+ 993 0
= 994 995
spec 835 105 836
refl 991
law 998
subst 996 208 988 997 999
+ 0 971
= 972 1001
= 970 0
* 986 0
* 992 8
= 1005 0
* 205 775
* 204 783
= 1008 0
* 0 205
* 1010 204
* 8 204
* 1012 0
* 8 230
= 1013 1014
spec 89 0 268
spec 88 205 1016
spec 1015 204 1017
* 210 204
* 963 223
= 1020 776
= 230 775
spec 69 205 268
spec 1022 0 1023
refl 1019
law 1025
subst 1021 210 1010 1024 1026
= 0 1020
* 963 0
* 204 62
= 1029 1030
* 750 0
* 223 62
= 1032 1033
all 1034
spec 89 205 268
spec 1035 0 1036
spec 1031 204 1037
subst 1028 1019 1007 1038 1026
subst 1009 1019 1011 1027 1039
subst 1009 1011 987 1018 1040
* 205 230
* 204 750
= 1043 230
refl 1042
law 1045
subst 1044 230 775 837 1046
* 992 0
* 204 228
= 1048 1049
spec 1035 204 1036
spec 1050 0 1051
subst 1006 1042 1007 1047 1052
subst 1006 1007 987 1041 1053
= 970 67
spec 835 205 836
refl 967
law 1057
subst 1055 206 986 1056 1058
subst 1003 1004 987 1054 1059
subst 1002 967 987 1060 983
subst 973 991 989 1000 1061
subst 990 968 989 1062 983
+ 1010 105
* 204 1064
+ 1012 205
* 223 1066
= 1067 0
* 204 1010
+ 1069 208
* 223 1012
+ 1071 971
= 1072 0
= 1072 1001
= 1071 0
* 0 206
* 8 969
= 1077 62
refl 1076
law 1079
subst 1078 206 986 1056 1080
* 775 205
* 783 0
* 8 228
= 1083 1084
spec 88 204 1016
spec 1085 205 1086
* 230 205
* 750 204
= 1089 775
refl 1088
law 1091
subst 1090 230 775 837 1092
= 0 1089
* 748 0
* 747 62
= 1095 1096
all 1097
spec 89 204 268
spec 1098 0 1099
spec 1034 205 1100
subst 1094 1088 1069 1101 1092
subst 1075 1088 1082 1093 1102
subst 1075 1082 1076 1087 1103
subst 1075 1076 987 1081 1104
refl 1070
law 1106
subst 1074 1069 987 1105 1107
subst 1073 991 989 1000 1108
+ 1012 0
* 223 1110
+ 1071 228
= 1111 1112
* 747 11
+ 748 825
= 1114 1115
all 1116
spec 77 204 268
spec 1117 1010 1118
spec 1113 105 1119
subst 1068 1070 989 1109 1120
= 965 228
= 964 931
refl 211
law 1124
subst 1123 210 1010 1024 1125
refl 212
law 1127
subst 1122 211 1064 1126 1128
subst 966 1065 989 1121 1129
subst 966 989 968 1063 1130
subst 966 968 213 985 1131
intro 1132
intro 1133
gen 1134
gen 1135
gen 1136
gen 1137
gen 1138
gen 1139
mp 222 962 1140
intro 1141
* 205 105
= 1143 0
* 8 20
* 20 105
= 1146 73
refl 1145
law 1148
subst 1147 20 0 268 1149
* 0 105
= 1143 1151
refl 196
law 1153
subst 1152 105 8 268 1154
subst 1144 1145 62 1150 1155
intro 1156
intro 1157
gen 1158
gen 1159
gen 1160
gen 1161
mp 203 1142 1162
intro 1163
+ 313 8
= 0 1165
= 1165 0
spec 6 0 268
= 1165 16
spec 55 20 268
refl 190
law 1171
subst 1169 189 1 1170 1172
subst 1167 5 0 1168 1173
subst 1166 190 0 1174 1172
subst 177 0 190 1175 268
intro 1176
gen 1177
gen 1178
gen 1179
mp 195 1164 1180
intro 1181
= 9 0
+ 0 57
spec 18 0 268
spec 17 57 1185
+ 8 57
= 0 1187
= 1187 0
s 2
+ 8 1
s 1191
= 1192 137
refl 1190
law 1194
subst 1193 2 0 638 1195
addS 0 1
law 1197
subst 1189 1190 137 1196 1198
refl 1184
law 1200
subst 1188 1184 137 1199 1201
subst 1183 1184 186 1186 1202
gen 1203
mp 188 1182 1204
intro 1205
= 226 0
+ 8 20
+ 20 105
= 1209 28
refl 1208
law 1211
subst 1210 20 0 268 1212
+ 0 105
= 226 1214
refl 178
law 1216
subst 1215 105 8 268 1217
subst 1207 1208 11 1213 1218
intro 1219
intro 1220
gen 1221
gen 1222
gen 1223
gen 1224
mp 185 1206 1225
intro 1226
imp 148 92
spec 170 0 268
spec 169 8 1229
mp 1228 1230 268
mp 156 268 1231
intro 1232
dne 1233
intro 1234
gen 1235
gen 1236
mp 175 1227 1237
intro 1238
= 0 8
imp 1240 92
spec 159 0 268
spec 158 8 1242
imp 114 92
= 11 105
imp 1245 92
all 1246
imp 1247 92
imp 1244 1248
spec 150 8 268
spec 1249 0 1250
mp 144 1251 268
mp 148 1243 1252
imp 177 114
spec 103 8 268
spec 1254 0 1255
refl 0
law 1257
subst 1240 0 8 268 1258
mp 97 1256 1259
mp 101 268 1260
intro 1261
mp 1241 1253 1262
intro 1263
gen 1264
gen 1265
mp 171 1239 1266
intro 1267
= 121 20
imp 1269 92
all 1270
imp 1271 92
spec 133 8 268
s 105
+ 1274 0
= 1275 20
imp 1276 92
all 1277
imp 1278 92
= 1275 8
imp 1280 92
all 1281
imp 1282 92
imp 101 1283
imp 1279 1284
s 205
+ 1286 0
= 1287 20
imp 1288 92
all 1289
imp 1290 92
= 1287 8
imp 1292 92
all 1293
imp 1294 92
imp 101 1295
imp 1291 1296
all 1297
spec 118 9 268
spec 1298 0 1299
spec 1285 8 1300
imp 177 92
imp 1302 1283
imp 114 1303
spec 159 8 268
spec 1304 0 1305
mp 101 1306 268
mp 152 1307 268
mp 156 1301 1308
mp 148 1309 268
mp 1272 1273 1310
intro 1311
dne 1312
intro 1313
intro 1314
gen 1315
gen 1316
mp 164 1268 1317
intro 1318
spec 142 0 268
mp 136 1320 268
= 1287 105
imp 1322 92
all 1323
imp 1324 92
spec 1323 0 268
+ 1286 8
= 1327 0
+ 105 8
= 0 105
+ 205 20
= 0 1331
refl 1329
law 1333
subst 1332 1329 20 268 1334
refl 20
law 1336
subst 1330 20 1329 1335 1337
+ 205 0
= 1327 1339
= 0 20
refl 8
law 1342
subst 1341 8 137 268 1343
+ 57 1214
+ 105 137
+ 205 9
= 0 1347
= 1347 0
+ 105 186
+ 57 8
+ 205 1351
= 1352 0
+ 57 106
+ 205 8
+ 57 1355
= 1356 186
= 1339 931
spec 18 105 268
spec 1358 0 1359
refl 1354
law 1361
subst 1357 106 1214 1360 1362
+ 205 186
+ 57 1339
= 1364 1365
+ 204 11
+ 8 802
= 1367 1368
all 1369
spec 37 105 268
spec 1370 57 1371
spec 1366 0 1372
subst 1353 1354 1345 1363 1373
= 1347 1339
refl 1346
law 1376
subst 1375 137 186 1203 1377
subst 1349 1350 1345 1374 1378
subst 1348 1346 1345 1379 1377
+ 362 0
+ 57 205
+ 1382 8
= 1383 0
+ 1382 0
= 1385 1365
+ 1351 0
+ 57 11
= 1387 1388
all 1389
spec 26 57 268
spec 1390 105 1391
spec 1386 0 1392
subst 1384 1354 1345 1363 1393
= 1327 16
= 1286 0
+ 105 57
spec 1358 57 1359
+ 205 57
= 0 1399
= 1399 0
+ 105 1
s 1402
+ 205 1
s 1404
= 1405 137
add0 105
law 1407
refl 1403
law 1409
subst 1406 1402 105 1408 1410
addS 105 1
law 1412
subst 1401 1403 1274 1411 1413
refl 1397
law 1415
subst 1400 1397 1274 1414 1416
subst 1396 1397 362 1398 1417
refl 1275
law 1419
subst 1395 1274 362 1418 1420
subst 1328 1381 1345 1394 1421
subst 1328 1345 1346 1380 1422
subst 1340 137 8 1344 1423
subst 1328 1329 20 1338 1424
mp 1276 1326 1425
intro 1426
mp 1325 268 1427
intro 1428
gen 1429
mp 140 1321 1430
intro 1431
dne 1432
mp 1279 268 1433
intro 1434
= 105 0
= 105 106
subst 1240 0 1 268 1258
= 0 1402
+ 20 1
add0 20
law 1441
refl 1440
law 1443
subst 1439 1440 20 1442 1444
subst 1437 1 0 1438 1445
subst 1436 28 8 268 1446
mp 40 268 1447
intro 1448
dne 1449
mp 1279 268 1450
intro 1451
mp 136 1435 1452
intro 1453
dne 1454
mp 1279 268 1455
intro 1456
gen 1457
mp 100 268 1458
intro 1459
dne 1460
intro 1461
intro 1462
gen 1463
gen 1464
mp 160 1319 1465
intro 1466
= 11 120
imp 1468 92
all 1469
imp 1470 92
imp 172 1471
all 1472
imp 150 1473
all 1474
imp 95 92
= 11 1
imp 1477 92
all 1478
imp 1479 92
imp 1476 1480
all 1481
ind 150
spec 95 0 268
mp 95 268 1484
intro 1485
dne 1486
intro 1487
gen 1488
mp 1482 1483 1489
= 28 1274
imp 1491 92
all 1492
imp 1493 92
= 11 1286
imp 1495 92
all 1496
imp 1497 92
spec 127 0 268
spec 126 20 1499
= 1339 8
imp 1501 92
all 1502
imp 1503 92
imp 1504 92
= 11 205
imp 1506 92
all 1507
imp 1508 92
imp 1505 1509
spec 1510 0 268
= 1287 9
imp 1512 92
all 1513
imp 1514 92
imp 1504 1515
spec 127 20 268
spec 1516 0 1517
mp 114 1518 268
subst 1295 137 8 1344 1519
mp 1279 268 1520
intro 1521
mp 1244 1511 1522
mp 1248 1500 1523
subst 1498 137 8 1344 1524
mp 1494 268 1525
intro 1526
gen 1527
mp 140 1321 1528
intro 1529
dne 1530
mp 1471 268 1531
intro 1532
= 11 1274
imp 1534 92
all 1535
imp 1536 92
spec 95 9 268
subst 1537 1 0 1438 1538
mp 1471 268 1539
intro 1540
mp 136 1533 1541
intro 1542
dne 1543
intro 1544
gen 1545
intro 1546
gen 1547
mp 1475 1490 1548
mp 151 1467 1549
intro 1550
= 137 1
imp 1552 92
= 9 137
imp 1554 92
all 1555
imp 1556 92
imp 1553 1557
imp 142 1558
all 1559
imp 616 92
= 1 137
imp 1562 92
all 1563
imp 1564 92
imp 1561 1565
ind 142
mp 616 268 631
intro 1568
dne 1569
intro 1570
mp 1566 1567 1571
= 137 137
spec 1555 0 268
refl 137
law 1575
mp 1573 1574 1576
intro 1577
intro 1578
intro 1579
gen 1580
mp 1560 1572 1581
mp 143 1551 1582
intro 1583
nz 0
law 1585
+ 8 137
= 1587 1191
+ 0 9
= 1589 2
= 9 1
imp 1590 1591
+ 0 120
= 1593 16
= 120 8
imp 1594 1595
all 1596
spec 49 137 268
spec 1597 1 1598
spec 1592 8 1599
+ 20 9
= 1601 0
+ 120 8
= 1603 0
= 0 1440
add0 8
law 1606
refl 1191
law 1608
subst 1605 1191 8 1607 1609
subst 1604 8 1191 1610 268
+ 57 16
= 0 1603
+ 425 8
= 1614 0
+ 57 21
= 1616 186
= 28 45
spec 18 8 268
spec 1618 0 1619
refl 1388
law 1621
subst 1617 11 16 1620 1622
+ 425 0
+ 57 28
= 1624 1625
spec 1390 8 1391
spec 1626 0 1627
subst 1615 1388 1612 1623 1628
= 1603 16
= 120 0
spec 1618 57 1619
+ 20 57
= 0 1633
= 1633 0
s 1440
= 1636 137
refl 1192
law 1638
subst 1637 1191 8 1607 1639
addS 8 1
law 1641
subst 1635 1192 9 1640 1642
refl 1187
law 1644
subst 1634 1187 9 1643 1645
subst 1631 1187 1351 1632 1646
refl 10
law 1648
subst 1630 9 1351 1647 1649
subst 1604 1387 1612 1629 1650
subst 1613 10 1612 1651 1649
+ 8 186
+ 20 1351
= 1654 0
+ 20 186
= 1656 1625
+ 105 11
+ 8 106
= 1658 1659
all 1660
spec 37 8 268
spec 1661 57 1662
spec 1657 0 1663
subst 1655 1388 1612 1623 1664
= 1601 28
refl 1587
law 1667
subst 1666 137 186 1203 1668
subst 1602 1653 1612 1665 1669
subst 1602 1612 10 1652 1670
subst 1602 10 1191 1611 1671
mp 1588 1600 1672
mp 1552 1586 1673
mp 92 268 1674
intro 1675
gen 1676
mp 131 268 1677
intro 1678
dne 1679
intro 1680
gen 1681
mp 134 1584 1682
intro 1683
= 1275 120
imp 1685 92
all 1686
imp 1687 92
spec 1686 0 268
+ 1274 8
= 1690 137
= 0 1329
refl 28
law 1693
subst 1692 28 8 268 1694
subst 1341 8 28 1695 1343
= 1690 0
+ 57 45
s 28
s 1329
= 0 1700
= 1700 0
+ 45 57
+ 8 105
+ 1704 57
= 1705 0
+ 0 425
= 1653 1388
spec 37 0 268
spec 36 57 1709
spec 1708 20 1710
+ 0 1633
+ 8 1397
= 1713 11
= 106 1214
spec 18 20 268
spec 1715 57 1716
refl 1712
law 1718
subst 1714 1633 425 1717 1719
+ 1704 0
= 1721 1659
spec 26 0 268
spec 25 20 1723
spec 1722 57 1724
subst 1706 1712 1707 1720 1725
subst 1706 1707 1698 1711 1726
s 45
= 0 1705
+ 45 1
s 1730
+ 1704 1
s 1732
= 1733 137
add0 45
law 1735
refl 1731
law 1737
subst 1734 1730 45 1736 1738
addS 45 1
law 1740
subst 1706 1731 1728 1739 1741
refl 1703
law 1743
subst 1729 1703 1728 1742 1744
= 1700 137
spec 1715 0 1716
refl 1699
law 1748
subst 1746 28 45 1747 1749
subst 1702 1728 1703 1745 1750
subst 1702 1703 1698 1727 1751
subst 1701 1699 1698 1752 1749
+ 362 8
= 1754 0
+ 57 1329
= 1756 186
refl 1625
law 1758
subst 1757 28 45 1747 1759
= 1381 1354
spec 1390 20 1391
spec 1761 0 1762
subst 1755 1625 1698 1760 1763
= 1690 16
= 1274 0
= 0 1397
= 1397 0
= 1403 137
refl 1636
law 1770
subst 1769 1440 20 1442 1771
addS 20 1
law 1773
subst 1768 1636 120 1772 1774
refl 1633
law 1776
subst 1767 1633 120 1775 1777
subst 1766 1633 425 1717 1778
refl 121
law 1780
subst 1765 120 425 1779 1781
subst 1697 1624 1698 1764 1782
subst 1697 1698 1699 1753 1783
subst 1691 28 8 1696 1784
mp 122 1689 1785
intro 1786
mp 1688 268 1787
intro 1788
gen 1789
mp 100 268 1790
intro 1791
dne 1792
intro 1793
gen 1794
gen 1795
mp 128 1684 1796
intro 1797
= 1339 20
imp 1799 92
all 1800
imp 1801 92
= 802 105
imp 1803 92
all 1804
imp 1805 92
+ 205 11
= 1807 20
spec 1804 11 268
+ 204 21
= 1810 0
= 0 1355
refl 106
law 1813
subst 1812 106 20 268 1814
subst 1330 20 106 1815 1337
= 1810 16
= 0 205
+ 204 20
= 0 1819
refl 1355
law 1821
subst 1820 1355 105 268 1822
refl 105
law 1824
subst 1818 105 1355 1823 1825
+ 8 205
+ 0 1827
+ 1355 0
+ 1819 8
= 0 1830
= 1830 0
+ 1827 0
+ 20 204
+ 1834 8
= 1835 0
+ 8 931
spec 1661 0 1662
spec 35 205 1838
+ 8 1339
+ 204 8
+ 20 1841
= 1842 28
spec 804 0 805
refl 1840
law 1845
subst 1843 1339 931 1844 1846
+ 1834 0
+ 20 802
= 1848 1849
+ 1329 0
= 1851 1658
all 1852
spec 26 8 268
spec 1853 205 1854
spec 1850 0 1855
subst 1836 1840 1837 1847 1856
subst 1836 1837 1828 1839 1857
= 1830 16
spec 804 8 805
refl 1829
law 1861
subst 1859 1355 1827 1860 1862
subst 1832 1833 1828 1858 1863
subst 1831 1829 1828 1864 1862
+ 205 16
+ 204 1208
= 1867 0
+ 0 1355
+ 8 1819
= 1870 11
refl 1869
law 1872
subst 1871 1355 1827 1860 1873
spec 908 0 909
spec 1369 8 1875
subst 1868 1869 1828 1874 1876
= 1810 802
refl 1807
law 1879
subst 1878 11 16 1620 1880
subst 1811 1866 1828 1877 1881
subst 1811 1828 1829 1865 1882
subst 1817 1355 105 1826 1883
subst 1811 106 20 1816 1884
mp 1808 1809 1885
intro 1886
mp 1806 268 1887
intro 1888
gen 1889
mp 109 268 1890
intro 1891
dne 1892
mp 1802 268 1893
intro 1894
gen 1895
mp 109 268 1896
intro 1897
dne 1898
intro 1899
intro 1900
gen 1901
gen 1902
gen 1903
mp 119 1798 1904
intro 1905
= 1191 0
spec 99 1 268
= 1440 0
subst 1909 8 0 268 1607
mp 1907 1908 1910
intro 1911
intro 1912
gen 1913
gen 1914
mp 104 1906 1915
intro 1916
spec 93 0 268
mp 6 1918 1168
intro 1919
gen 1920
mp 96 1917 1921
intro 1922
* 72 137
* 8 137
* 20 1925
= 1924 1926
imp 87 1927
all 1928
* 62 1
* 8 51
= 1930 1931
ind 87
* 72 1
= 1934 0
* 8 1
* 20 1
= 1937 73
= 0 1936
mul0 0
law 1940
refl 51
law 1942
subst 1939 51 1 1941 1943
refl 1936
law 1945
subst 1938 1 51 1944 1946
= 0 1937
mul0 8
law 1949
subst 1948 1936 1 1950 1946
subst 491 1936 1931 1947 1951
mul0 62
law 1953
subst 1935 1 1931 1952 1954
mp 1932 1933 1955
* 196 9
= 1957 0
+ 85 72
* 196 8
+ 1960 196
= 1961 0
+ 86 72
* 105 72
+ 1964 196
= 1965 0
+ 62 8
* 20 1967
+ 72 20
* 105 1969
* 105 0
= 1970 1971
* 20 9
= 0 1973
mulS 8 0
law 1975
refl 1925
law 1977
subst 1974 1925 1967 1976 1978
refl 1968
law 1980
subst 1972 1967 1925 1979 1981
= 0 1970
+ 72 0
* 105 1984
+ 1964 1971
= 1985 1986
* 205 11
* 205 8
+ 1989 210
= 1988 1990
all 1991
spec 77 20 268
spec 1992 62 1993
spec 1987 8 1994
subst 1983 1968 1963 1995 1981
subst 1966 1968 1926 1982 1996
+ 0 196
= 1961 1998
refl 1959
law 2000
subst 1999 85 86 268 2001
subst 1962 1963 1926 1997 2002
mulS 72 0
law 2004
subst 1958 1959 1926 2003 2005
intro 2006
gen 2007
mp 1929 1956 2008
gen 2009
gen 2010
mp 90 1923 2011
intro 2012
* 178 8
= 2014 0
* 0 21
* 8 178
= 2017 0
* 0 20
+ 2019 67
* 8 105
+ 2021 1145
= 2022 0
+ 73 67
+ 762 1145
= 2025 764
spec 69 0 268
spec 68 8 2027
refl 2024
law 2029
subst 2026 67 62 2028 2030
+ 0 1145
= 2022 2032
spec 68 20 2027
refl 2020
law 2035
subst 2033 2019 73 2034 2036
subst 2023 2024 80 2031 2037
* 8 106
+ 2021 62
= 2039 2040
spec 77 0 268
spec 76 20 2042
spec 2041 8 2043
subst 2018 2020 80 2038 2044
* 178 0
* 0 178
= 2046 2047
spec 69 21 268
spec 2048 0 2049
subst 2015 2016 80 2045 2050
gen 2051
gen 2052
gen 2053
mp 84 2013 2054
intro 2055
* 20 1587
* 20 137
+ 72 2058
= 2057 2059
imp 75 2060
all 2061
* 8 2
+ 62 1936
= 2063 2064
ind 75
* 20 1191
= 2067 0
= 72 0
+ 62 1
+ 72 1
= 2071 1984
refl 2070
law 2073
subst 2072 1 1936 1951 2074
= 0 2071
add0 62
law 2077
subst 2076 2070 62 2078 2074
subst 2069 2070 2064 2075 2079
= 2067 73
refl 2063
law 2082
subst 2081 2 0 638 2083
subst 2068 62 2064 2080 2084
mp 2065 2066 2085
* 105 1601
= 2087 0
* 20 12
s 21
* 105 2090
= 2091 0
+ 71 20
* 105 21
+ 2094 105
= 2095 0
+ 74 20
+ 196 762
+ 2098 105
= 2099 0
+ 73 20
+ 72 2101
+ 762 105
+ 196 2103
+ 196 0
= 2104 2105
* 105 9
= 0 2107
mulS 20 0
law 2109
refl 2058
law 2111
subst 2108 2058 2101 2110 2112
refl 2102
law 2114
subst 2106 2101 2058 2113 2115
+ 2098 0
+ 196 764
= 2117 2118
+ 1143 8
+ 2120 0
+ 1143 11
= 2121 2122
all 2123
spec 26 72 268
spec 2124 73 2125
spec 2119 20 2126
subst 2100 2102 2059 2116 2127
= 2095 1214
refl 2093
law 2130
subst 2129 71 74 268 2131
subst 2096 2097 2059 2128 2132
mulS 20 11
law 2134
subst 2092 2093 2059 2133 2135
= 2087 1971
addS 8 0
law 2138
refl 2057
law 2140
subst 2137 1587 12 2139 2141
subst 2088 2089 2059 2136 2142
intro 2143
gen 2144
mp 2062 2086 2145
gen 2146
gen 2147
mp 78 2056 2148
intro 2149
* 137 8
= 1925 2151
imp 68 2152
all 2153
= 51 54
ind 68
= 1936 0
= 0 243
spec 55 0 268
refl 54
law 2160
subst 2158 54 1 2159 2161
subst 2157 1 54 2162 1941
mp 2155 2156 2163
= 1973 0
= 1969 0
+ 67 8
* 9 20
= 0 2168
spec 65 0 268
spec 64 8 2170
refl 2151
law 2172
subst 2169 2151 2167 2171 2173
= 1969 45
refl 1967
law 2176
subst 2175 62 67 268 2177
subst 2166 2167 2151 2174 2178
subst 2165 1967 2151 2179 1976
intro 2180
gen 2181
mp 2154 2164 2182
gen 2183
mp 70 2150 2184
intro 2185
* 9 137
+ 1925 137
= 2187 2188
imp 64 2189
all 2190
* 137 1
+ 51 1
= 2192 2193
ind 64
* 9 1
= 2196 0
+ 1936 1
= 0 2198
add0 51
law 2200
refl 2193
law 2202
subst 2199 2193 51 2201 2203
subst 491 51 2193 2204 1944
mul0 137
law 2206
subst 2197 1 2193 2205 2207
mp 2194 2195 2208
* 120 9
= 2210 0
+ 61 9
* 120 8
+ 2213 120
= 2214 0
+ 63 9
+ 72 8
+ 2217 120
= 2218 0
+ 63 8
s 2220
+ 2217 20
s 2222
= 2223 0
+ 1967 0
s 2225
+ 1969 8
s 2227
= 2228 0
+ 1967 137
+ 1969 9
= 2231 1589
refl 2230
law 2233
subst 2232 1967 1925 1979 2234
= 0 2231
addS 1967 0
law 2237
subst 2236 2230 2226 2238 2234
subst 2229 2230 2188 2235 2239
= 2223 137
+ 2217 0
+ 1984 8
= 2242 2243
+ 196 8
+ 2245 0
+ 2105 8
= 2246 2247
all 2248
spec 32 62 268
spec 2249 0 2250
spec 2244 8 2251
refl 2221
law 2253
subst 2241 2220 2225 2252 2254
subst 2224 2226 2188 2240 2255
addS 63 8
law 2257
subst 2219 2221 2188 2256 2258
= 2214 1593
refl 2212
law 2261
subst 2260 61 63 268 2262
subst 2215 2216 2188 2259 2263
mulS 9 0
law 2265
subst 2211 2212 2188 2264 2266
intro 2267
gen 2268
mp 2191 2209 2269
gen 2270
mp 66 2186 2271
intro 2272
* 57 137
= 2274 137
imp 59 2275
all 2276
* 57 1
= 2278 1
ind 59
mul0 57
law 2281
mp 2279 2280 2282
* 57 9
= 2284 0
+ 58 57
+ 633 57
= 2287 0
s 566
s 634
= 2290 0
s 58
s 633
= 2293 137
refl 2292
law 2295
subst 2294 58 0 268 2296
= 2290 137
add0 58
law 2299
refl 2289
law 2301
subst 2298 566 58 2300 2302
subst 2291 2292 137 2297 2303
addS 58 1
law 2305
subst 2288 2289 137 2304 2306
mulS 57 0
law 2308
subst 2285 2286 137 2307 2309
intro 2310
gen 2311
mp 2277 2283 2312
mp 60 2273 2313
intro 2314
* 1 137
= 2316 1
imp 55 2317
all 2318
ind 55
mul0 1
law 2321
mp 569 2320 2322
* 1 9
= 2324 0
+ 243 1
= 2326 0
add0 54
law 2328
subst 2327 54 1 268 2329
mulS 1 0
law 2331
subst 2325 453 1 2330 2332
intro 2333
gen 2334
mp 2319 2323 2335
mp 56 2315 2336
intro 2337
gen 1941
mp 53 2338 2339
intro 2340
= 106 28
= 105 20
imp 2342 2343
= 1339 11
= 205 8
imp 2345 2346
all 2347
spec 43 20 268
spec 2348 8 2349
spec 2344 0 2350
= 1329 0
= 1704 0
spec 17 8 1185
subst 2353 16 11 2354 268
subst 2352 45 11 2355 1747
mp 39 2351 2356
intro 2357
gen 2358
gen 2359
gen 2360
mp 50 2341 2361
intro 2362
+ 20 137
= 2364 1587
imp 2365 40
imp 41 2366
all 2367
= 1191 2
imp 2369 97
ind 41
subst 1909 2 0 638 268
subst 177 1191 0 2372 1610
intro 2373
mp 2370 2371 2374
= 1699 12
inj 28 11
law 2377
+ 105 9
= 2379 0
subst 2380 1587 12 2139 268
= 0 2379
addS 20 0
law 2383
refl 2364
law 2385
subst 2382 2364 1699 2384 2386
subst 1702 2364 12 2381 2387
mp 2376 2378 2388
mp 39 268 2389
intro 2390
intro 2391
gen 2392
mp 2368 2375 2393
gen 2394
gen 2395
mp 44 2363 2396
intro 2397
+ 105 21
= 2399 0
+ 178 8
= 2401 0
+ 1208 0
+ 1209 0
+ 20 106
= 2404 2405
spec 1853 20 1854
spec 2406 0 2407
= 2401 16
spec 1715 8 1716
refl 22
law 2411
subst 2409 21 1208 2410 2412
subst 2402 2403 34 2408 2413
= 0 2401
+ 178 0
+ 105 28
= 2416 2417
= 1829 1807
all 2419
spec 26 20 268
spec 2420 8 2421
spec 2418 0 2422
subst 2415 22 23 2423 2412
subst 2400 22 34 2414 2424
gen 2425
gen 2426
gen 2427
mp 38 2398 2428
intro 2429
+ 20 16
+ 1329 20
= 0 2432
spec 2420 0 2421
spec 1852 8 2434
refl 29
law 2436
subst 2433 29 2431 2435 2437
= 2399 106
refl 23
law 2440
subst 2439 11 16 1620 2441
subst 2400 2431 29 2438 2442
subst 2402 23 29 2443 2423
gen 2444
gen 2445
gen 2446
mp 33 2430 2447
intro 2448
+ 21 137
+ 20 1587
= 2450 2451
imp 24 2452
all 2453
+ 11 1
+ 8 2
= 2455 2456
ind 24
+ 21 1
= 2459 0
= 21 28
= 0 1191
refl 2
law 2463
subst 2462 2 0 638 2464
refl 11
law 2466
subst 2461 0 2 2465 2467
add0 11
law 2469
subst 2460 11 2456 2468 2470
mp 2457 2458 2471
+ 178 9
= 2473 0
s 22
s 2401
= 2476 0
s 23
s 2399
= 2479 0
+ 20 12
+ 105 2090
= 2482 106
= 0 1601
subst 2484 1587 12 2139 1668
refl 2481
law 2486
subst 2483 12 1587 2485 2487
= 0 2482
addS 20 11
law 2490
subst 2489 2481 2478 2491 2487
subst 2480 2481 2451 2488 2492
= 2476 137
refl 2475
law 2495
subst 2494 22 23 268 2496
subst 2477 2478 2451 2493 2497
addS 21 0
law 2499
subst 2474 2475 2451 2498 2500
intro 2501
gen 2502
mp 2454 2472 2503
gen 2504
gen 2505
mp 27 2449 2506
intro 2507
+ 137 8
= 1587 2509
imp 17 2510
all 2511
= 2 5
ind 17
+ 1 8
= 0 2515
refl 5
law 2517
subst 2516 5 0 1168 2518
subst 1907 0 5 2519 638
mp 2513 2514 2520
= 2090 0
s 16
+ 9 20
= 0 2524
spec 14 0 268
spec 13 8 2526
refl 2509
law 2528
subst 2525 2509 2523 2527 2529
= 2090 137
refl 12
law 2532
subst 2531 11 16 268 2533
subst 2522 2523 2509 2530 2534
subst 1602 12 2509 2535 2139
intro 2536
gen 2537
mp 2512 2521 2538
gen 2539
mp 19 2508 2540
intro 2541
+ 9 137
s 1587
= 2543 2544
imp 13 2545
all 2546
+ 137 1
= 2548 1190
ind 13
+ 9 1
= 2551 0
subst 1554 0 2 2465 1576
add0 137
law 2554
subst 2552 137 1190 2553 2555
mp 2549 2550 2556
+ 120 9
= 2558 0
s 10
s 1603
= 2561 0
s 12
s 2090
= 2564 137
refl 2563
law 2566
subst 2565 12 1587 2485 2567
= 2561 137
refl 2560
law 2570
subst 2569 10 12 268 2571
subst 2562 2563 2544 2568 2572
addS 9 0
law 2574
subst 2559 2560 2544 2573 2575
intro 2576
gen 2577
mp 2547 2557 2578
gen 2579
mp 15 2542 2580
intro 2581
+ 1 137
= 2583 137
imp 6 2584
all 2585
ind 6
add0 1
law 2588
mp 346 2587 2589
+ 1 9
= 2591 0
s 5
s 2515
= 2594 137
refl 2593
law 2596
subst 2595 5 0 268 2597
addS 1 0
law 2599
subst 2592 2593 137 2598 2600
intro 2601
gen 2602
mp 2586 2590 2603
mp 7 2582 2604
intro 2605
gen 638
mp 4 2606 2607"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (((Nat.succ 0) + (0 * n0)) = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (((Nat.succ 0) + (0 * n0)) = (Nat.succ 0)))) :=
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
