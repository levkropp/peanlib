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
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
z
+ 10 17
s 18
= 3 19
imp 20 6
all 21
imp 22 6
+ 0 2
= 24 10
imp 25 6
all 26
imp 27 6
imp 23 28
imp 28 23
imp 30 6
imp 29 31
imp 32 6
imp 16 33
imp 9 34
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
+ 8 1
s 224
= 131 225
imp 226 83
all 227
imp 228 83
imp 92 229
imp 229 92
hyp
imp 174 83
spec 180 0 232
spec 179 8 234
+ 225 20
s 236
+ 237 0
= 238 236
imp 239 83
all 240
imp 241 83
s 2
+ 243 8
spec 143 244 232
+ 130 9
+ 246 0
= 247 236
imp 248 83
all 249
imp 250 83
= 238 246
imp 252 83
all 253
imp 254 83
+ 20 1
s 256
+ 257 96
s 258
+ 259 0
s 96
+ 261 130
= 260 262
imp 263 83
all 264
imp 265 83
+ 262 0
= 267 8
imp 268 83
all 269
imp 270 83
= 260 8
imp 272 83
all 273
imp 274 83
imp 271 275
imp 266 276
+ 96 1
s 278
+ 279 111
s 280
+ 281 0
= 282 20
imp 283 83
all 284
imp 285 83
= 282 8
imp 287 83
all 288
imp 289 83
imp 92 290
imp 286 291
all 292
+ 9 147
s 244
spec 109 295 232
spec 293 294 296
spec 277 244 297
+ 295 1
= 299 294
spec 253 1 232
+ 237 1
= 302 0
* 54 8
s 54
+ 195 305
+ 304 306
+ 55 307
= 0 246
= 246 0
+ 195 54
+ 304 311
+ 51 312
* 1 8
+ 314 311
+ 55 315
+ 313 316
+ 312 315
= 318 307
+ 1 54
= 320 54
* 54 20
* 1 96
+ 323 54
+ 322 324
+ 195 324
+ 325 326
+ 323 305
+ 322 328
= 327 329
+ 51 325
+ 55 326
+ 331 332
+ 55 329
= 333 334
imp 330 335
imp 321 336
* 54 96
* 1 111
+ 339 54
+ 338 340
+ 323 340
+ 341 342
= 343 8
+ 51 341
+ 55 342
+ 345 346
+ 55 8
= 347 348
imp 344 349
imp 321 350
all 351
= 320 20
* 54 111
* 1 203
+ 355 54
+ 354 356
+ 339 356
+ 357 358
= 359 8
+ 51 357
+ 55 358
+ 361 362
= 363 213
imp 360 364
imp 353 365
all 366
all 367
* 54 203
* 1 202
+ 370 54
+ 369 371
+ 372 96
= 373 8
+ 51 372
+ 55 96
+ 375 376
= 377 213
imp 374 378
imp 353 379
all 380
all 381
all 382
+ 51 111
+ 384 376
= 385 213
imp 207 386
imp 353 387
all 388
all 389
all 390
all 391
+ 1 203
= 393 20
+ 384 211
= 395 213
imp 207 396
imp 394 397
all 398
all 399
all 400
all 401
all 402
spec 222 1 232
spec 403 54 404
spec 392 312 405
spec 383 315 406
spec 368 54 407
spec 352 307 408
spec 337 0 409
spec 6 54 232
mp 321 410 411
+ 311 311
= 413 306
+ 54 1
= 415 54
+ 324 324
= 417 328
+ 55 324
+ 51 324
+ 419 420
+ 55 328
= 421 422
imp 418 423
imp 416 424
+ 340 340
= 426 8
+ 55 340
+ 51 340
+ 428 429
= 430 348
imp 427 431
imp 416 432
all 433
= 415 20
+ 356 356
= 436 8
+ 55 356
+ 51 356
+ 438 439
= 440 213
imp 437 441
imp 435 442
all 443
all 444
+ 371 96
= 446 8
+ 55 371
+ 51 96
+ 448 449
= 450 213
imp 447 451
imp 435 452
all 453
all 454
all 455
+ 55 111
+ 457 449
= 458 213
imp 207 459
imp 435 460
all 461
all 462
all 463
all 464
+ 54 203
= 466 20
+ 457 211
= 468 213
imp 207 469
imp 467 470
all 471
all 472
all 473
all 474
all 475
spec 222 54 232
spec 476 1 477
spec 465 311 478
spec 456 311 479
spec 445 54 480
spec 434 306 481
spec 425 8 482
spec 3 54 232
mp 416 483 484
+ 54 54
= 486 305
+ 1 1
= 488 1
+ 51 54
+ 490 490
+ 51 305
= 491 492
imp 487 493
imp 489 494
= 486 8
+ 51 8
= 491 497
imp 496 498
imp 489 499
all 500
= 488 20
= 491 213
imp 496 503
imp 502 504
all 505
all 506
+ 54 96
= 508 8
+ 490 449
= 510 213
imp 509 511
imp 502 512
all 513
all 514
all 515
+ 384 449
= 517 213
imp 207 518
imp 502 519
all 520
all 521
all 522
all 523
spec 403 1 404
spec 524 54 525
spec 516 54 526
spec 507 1 527
spec 501 305 528
spec 495 20 529
spec 3 1 232
mp 489 530 531
= 486 0
s 415
= 534 147
refl 534
law 536
subst 535 415 54 484 537
addS 54 1
law 539
subst 533 534 305 538 540
mp 487 532 541
mp 414 485 542
mp 319 412 543
= 147 316
= 9 313
+ 314 325
= 130 547
= 9 0
+ 547 0
= 246 550
imp 549 551
imp 548 552
= 261 8
= 130 0
= 262 11
imp 555 556
imp 554 557
all 558
s 111
= 560 8
+ 560 20
= 562 11
imp 183 563
imp 561 564
all 565
all 566
spec 190 9 232
spec 567 147 568
spec 559 313 569
spec 553 316 570
+ 54 8
+ 54 20
= 573 0
+ 51 315
+ 195 1
+ 304 576
+ 51 577
+ 575 578
+ 315 577
= 580 312
+ 323 1
+ 322 582
+ 326 583
= 584 325
+ 51 326
+ 51 583
+ 586 587
= 588 331
imp 585 589
imp 489 590
+ 339 1
+ 338 592
+ 342 593
= 594 8
+ 51 342
+ 51 593
+ 596 597
= 598 497
imp 595 599
imp 489 600
all 601
+ 355 1
+ 354 603
+ 358 604
= 605 8
+ 51 358
+ 51 604
+ 607 608
= 609 213
imp 606 610
imp 502 611
all 612
all 613
+ 355 371
+ 615 96
= 616 8
+ 51 615
+ 618 449
= 619 213
imp 617 620
imp 502 621
all 622
all 623
all 624
spec 524 315 525
spec 625 577 626
spec 614 1 627
spec 602 312 628
spec 591 0 629
mp 489 630 531
+ 311 576
= 632 311
+ 324 582
= 634 324
+ 55 582
+ 420 636
= 637 419
imp 635 638
imp 321 639
+ 340 592
= 641 8
+ 55 592
+ 429 643
= 644 348
imp 642 645
imp 321 646
all 647
+ 356 603
= 649 8
+ 55 603
+ 439 651
= 652 213
imp 650 653
imp 353 654
all 655
all 656
+ 51 371
+ 658 376
= 659 213
imp 447 660
imp 353 661
all 662
all 663
all 664
spec 392 311 405
spec 665 576 666
spec 657 54 667
spec 648 311 668
spec 640 8 669
mp 321 670 411
+ 51 1
+ 490 672
= 673 490
imp 416 674
imp 489 675
= 415 8
= 673 497
imp 677 678
imp 489 679
all 680
= 673 213
imp 677 682
imp 502 683
all 684
all 685
spec 516 1 526
spec 686 1 687
spec 681 54 688
spec 676 20 689
mp 489 690 531
mp 416 691 484
mp 633 671 692
mp 581 631 693
= 8 578
= 54 575
+ 314 326
= 54 697
+ 697 0
= 573 699
imp 183 700
imp 698 701
= 54 8
= 96 0
= 508 11
imp 704 705
imp 703 706
all 707
= 573 11
imp 183 709
imp 703 710
all 711
all 712
spec 190 54 232
spec 713 8 714
spec 708 575 715
spec 702 578 716
= 54 315
= 54 0
+ 314 0
= 54 720
imp 719 721
spec 200 0 232
spec 199 54 723
spec 722 315 724
= 54 311
= 54 196
imp 719 727
+ 323 0
= 8 729
imp 88 730
all 731
spec 200 8 232
spec 732 54 733
spec 728 311 734
= 54 54
= 54 729
imp 719 737
+ 339 0
= 8 739
imp 88 740
all 741
spec 200 20 232
spec 742 54 743
spec 738 54 744
refl 54
law 746
mp 736 745 747
mp 726 735 748
mp 718 725 749
mp 696 717 750
+ 314 583
= 0 752
= 752 0
+ 1 8
spec 6 8 232
+ 1 577
+ 1 583
= 758 5
= 583 0
add0 8
law 761
+ 8 576
+ 20 582
= 764 28
= 582 0
add0 1
law 767
= 582 2
spec 52 20 232
refl 576
law 771
subst 769 195 1 770 772
subst 766 488 1 768 773
refl 763
law 775
subst 765 576 1 774 776
+ 0 582
= 583 778
spec 56 8 232
refl 577
law 781
subst 779 304 8 780 782
subst 760 763 224 777 783
subst 760 224 8 762 784
refl 757
law 786
subst 759 577 8 785 787
+ 0 583
= 752 789
spec 52 0 232
refl 578
law 792
subst 790 51 1 791 793
subst 754 757 755 788 794
subst 754 755 8 756 795
subst 753 578 8 796 793
mp 695 751 797
subst 574 579 313 694 798
spec 193 8 232
subst 555 572 313 799 800
mp 546 571 801
= 572 0
+ 314 576
+ 55 804
+ 575 805
+ 315 804
= 807 315
+ 195 582
+ 326 809
= 810 326
+ 55 809
+ 586 812
= 813 332
imp 811 814
imp 321 815
+ 323 592
+ 342 817
= 818 8
+ 55 817
+ 596 820
= 821 348
imp 819 822
imp 321 823
all 824
+ 339 603
+ 358 826
= 827 8
+ 55 826
+ 607 829
= 830 213
imp 828 831
imp 353 832
all 833
all 834
+ 618 376
= 836 213
imp 617 837
imp 353 838
all 839
all 840
all 841
spec 392 315 405
spec 842 804 843
spec 835 54 844
spec 825 315 845
spec 816 0 846
mp 321 847 411
+ 51 582
+ 420 849
= 850 420
imp 635 851
imp 489 852
+ 51 592
+ 429 854
= 855 497
imp 642 856
imp 489 857
all 858
+ 51 603
+ 439 860
= 861 213
imp 650 862
imp 502 863
all 864
all 865
+ 658 449
= 867 213
imp 447 868
imp 502 869
all 870
all 871
all 872
spec 524 311 525
spec 873 576 874
spec 866 1 875
spec 859 311 876
spec 853 8 877
mp 489 878 531
mp 633 879 692
mp 808 848 880
= 0 805
= 572 699
imp 88 883
imp 698 884
spec 713 0 714
spec 712 575 886
spec 885 805 887
mp 696 888 750
+ 304 809
= 0 890
= 890 0
add0 0
law 893
+ 0 804
+ 8 809
= 896 11
= 809 0
+ 1 576
+ 1 582
= 900 5
refl 899
law 902
subst 901 576 1 774 903
= 809 778
spec 52 8 232
refl 804
law 907
subst 905 314 1 906 908
subst 898 899 488 904 909
subst 898 488 1 768 910
refl 895
law 912
subst 897 804 1 911 913
+ 0 809
= 890 915
spec 56 0 232
refl 805
law 918
subst 916 55 0 917 919
subst 892 895 2 914 920
subst 892 2 0 894 921
subst 891 805 0 922 919
mp 882 889 923
subst 803 806 316 881 924
spec 193 0 232
subst 549 192 316 925 926
mp 545 802 927
subst 310 317 308 544 928
refl 294
law 930
subst 309 294 308 929 931
+ 51 804
+ 308 933
+ 307 804
= 935 307
+ 329 809
= 937 329
+ 51 809
+ 334 939
= 940 334
imp 938 941
imp 416 942
+ 339 305
+ 338 944
+ 945 817
= 946 8
+ 55 945
+ 51 817
+ 948 949
= 950 348
imp 947 951
imp 416 952
all 953
+ 355 305
+ 354 955
+ 956 826
= 957 8
+ 55 956
+ 51 826
+ 959 960
= 961 213
imp 958 962
imp 435 963
all 964
all 965
+ 370 305
+ 369 967
+ 968 96
= 969 8
+ 55 968
+ 971 449
= 972 213
imp 970 973
imp 435 974
all 975
all 976
all 977
spec 465 307 478
spec 978 804 979
spec 966 54 980
spec 954 307 981
spec 943 0 982
mp 416 983 484
+ 306 576
= 985 306
+ 328 582
= 987 328
+ 422 849
= 989 422
imp 988 990
imp 416 991
+ 944 592
= 993 8
+ 55 944
+ 995 854
= 996 348
imp 994 997
imp 416 998
all 999
+ 955 603
= 1001 8
+ 55 955
+ 1003 860
= 1004 213
imp 1002 1005
imp 435 1006
all 1007
all 1008
+ 967 96
= 1010 8
+ 55 967
+ 1012 449
= 1013 213
imp 1011 1014
imp 435 1015
all 1016
all 1017
all 1018
spec 465 306 478
spec 1019 576 1020
spec 1009 54 1021
spec 1000 306 1022
spec 992 8 1023
mp 416 1024 484
+ 305 1
= 1026 305
+ 492 672
= 1028 492
imp 1027 1029
imp 489 1030
= 1026 8
= 1028 497
imp 1032 1033
imp 489 1034
all 1035
= 1028 213
imp 1032 1037
imp 502 1038
all 1039
all 1040
+ 305 96
= 1042 8
+ 492 449
= 1044 213
imp 1043 1045
imp 502 1046
all 1047
all 1048
all 1049
spec 524 305 525
spec 1050 1 1051
spec 1041 1 1052
spec 1036 305 1053
spec 1031 20 1054
mp 489 1055 531
spec 3 305 232
mp 1027 1056 1057
mp 986 1025 1058
mp 936 984 1059
= 1 933
= 295 308
+ 304 329
= 237 1063
= 1 0
+ 1063 0
= 302 1066
imp 1065 1067
imp 1064 1068
= 259 8
+ 259 1
= 1071 11
imp 1065 1072
imp 1070 1073
all 1074
= 281 8
+ 281 20
= 1077 11
imp 183 1078
imp 1076 1079
all 1080
all 1081
spec 190 295 232
spec 1082 1 1083
spec 1075 308 1084
spec 1069 933 1085
= 237 0
+ 54 244
+ 54 236
= 1089 0
+ 55 312
+ 575 1091
+ 315 312
= 1093 307
+ 326 325
= 1095 329
+ 55 325
+ 586 1097
= 1098 334
imp 1096 1099
imp 321 1100
+ 342 341
= 1102 8
+ 55 341
+ 596 1104
= 1105 348
imp 1103 1106
imp 321 1107
all 1108
+ 358 357
= 1110 8
+ 55 357
+ 607 1112
= 1113 213
imp 1111 1114
imp 353 1115
all 1116
all 1117
spec 842 312 843
spec 1118 54 1119
spec 1109 307 1120
spec 1101 0 1121
mp 321 1122 411
+ 420 419
= 1124 422
imp 418 1125
imp 321 1126
+ 429 428
= 1128 348
imp 427 1129
imp 321 1130
all 1131
+ 439 438
= 1133 213
imp 437 1134
imp 353 1135
all 1136
all 1137
spec 665 311 666
spec 1138 54 1139
spec 1132 306 1140
spec 1127 8 1141
mp 321 1142 411
mp 414 1143 542
mp 1094 1123 1144
= 244 1091
= 236 0
= 1089 699
imp 1147 1148
imp 698 1149
= 258 0
+ 54 258
= 1152 11
imp 1151 1153
imp 703 1154
all 1155
spec 713 244 714
spec 1156 575 1157
spec 1150 1091 1158
mp 696 1159 750
+ 316 578
+ 332 587
= 1162 1097
imp 585 1163
imp 416 1164
+ 346 597
= 1166 348
imp 595 1167
imp 416 1168
all 1169
+ 362 608
= 1171 213
imp 606 1172
imp 435 1173
all 1174
all 1175
+ 55 615
+ 1177 449
= 1178 213
imp 617 1179
imp 435 1180
all 1181
all 1182
all 1183
spec 465 315 478
spec 1184 577 1185
spec 1176 54 1186
spec 1170 312 1187
spec 1165 0 1188
mp 416 1189 484
mp 581 1190 693
= 243 316
+ 304 326
= 225 1193
+ 1193 0
= 236 1195
imp 183 1196
imp 1194 1197
= 257 8
= 258 11
imp 704 1200
imp 1199 1201
all 1202
= 279 8
+ 279 20
= 1205 11
imp 183 1206
imp 1204 1207
all 1208
all 1209
spec 190 243 232
spec 1210 8 1211
spec 1203 316 1212
spec 1198 578 1213
= 225 0
+ 54 2
+ 54 224
= 1217 0
= 2 805
= 224 0
= 1217 699
imp 1220 1221
imp 698 1222
= 256 0
+ 54 256
= 1225 11
imp 1224 1226
imp 703 1227
all 1228
spec 713 2 714
spec 1229 575 1230
spec 1223 805 1231
mp 696 1232 750
+ 805 933
+ 804 804
= 1235 804
+ 809 809
= 1237 809
+ 812 939
= 1239 812
imp 1238 1240
imp 416 1241
+ 817 817
= 1243 8
+ 820 949
= 1245 348
imp 1244 1246
imp 416 1247
all 1248
+ 826 826
= 1250 8
+ 829 960
= 1252 213
imp 1251 1253
imp 435 1254
all 1255
all 1256
+ 370 1
+ 355 1258
+ 1259 96
= 1260 8
+ 55 1259
+ 1262 449
= 1263 213
imp 1261 1264
imp 435 1265
all 1266
all 1267
all 1268
spec 465 804 478
spec 1269 804 1270
spec 1257 54 1271
spec 1249 804 1272
spec 1242 0 1273
mp 416 1274 484
+ 576 576
= 1276 576
+ 582 582
= 1278 582
+ 849 849
= 1280 849
imp 1279 1281
imp 489 1282
+ 592 592
= 1284 8
+ 854 854
= 1286 497
imp 1285 1287
imp 489 1288
all 1289
+ 603 603
= 1291 8
+ 860 860
= 1293 213
imp 1292 1294
imp 502 1295
all 1296
all 1297
+ 1258 96
= 1299 8
+ 51 1258
+ 1301 449
= 1302 213
imp 1300 1303
imp 502 1304
all 1305
all 1306
all 1307
spec 524 576 525
spec 1308 576 1309
spec 1298 1 1310
spec 1290 576 1311
spec 1283 8 1312
mp 489 1313 531
+ 672 672
= 1315 672
imp 489 1316
imp 489 1317
= 488 8
= 1315 497
imp 1319 1320
imp 489 1321
all 1322
= 1315 213
imp 1319 1324
imp 502 1325
all 1326
all 1327
+ 1 96
= 1329 8
+ 672 449
= 1331 213
imp 1330 1332
imp 502 1333
all 1334
all 1335
all 1336
spec 524 1 525
spec 1337 1 1338
spec 1328 1 1339
spec 1323 1 1340
spec 1318 20 1341
mp 489 1342 531
mp 489 1343 531
mp 1277 1314 1344
mp 1236 1275 1345
= 8 890
+ 890 0
= 224 1348
imp 1065 1349
imp 1347 1350
= 256 11
imp 1065 1352
imp 40 1353
all 1354
spec 190 0 232
spec 189 1 1356
spec 1355 805 1357
spec 1351 933 1358
mp 882 1359 923
= 1 804
= 1 720
imp 1065 1362
spec 199 1 723
spec 1363 804 1364
= 1 576
= 1 196
imp 1065 1367
spec 732 1 733
spec 1368 576 1369
= 1 1
= 1 729
imp 1065 1372
spec 742 1 743
spec 1373 1 1374
refl 1
law 1376
mp 1371 1375 1377
mp 1366 1370 1378
mp 1361 1365 1379
mp 1061 1360 1380
subst 1220 1234 805 1346 1381
mp 1219 1233 1382
subst 1218 806 316 881 1383
spec 193 2 232
subst 1215 1216 316 1384 1385
mp 1192 1214 1386
mp 695 1387 797
subst 1147 1161 1091 1191 1388
mp 1146 1160 1389
subst 1090 1092 308 1145 1390
spec 193 244 232
subst 1087 1088 308 1391 1392
mp 1062 1086 1393
mp 1061 1394 1380
subst 303 934 308 1060 1395
subst 303 308 294 932 1396
mp 300 301 1397
intro 1398
mp 255 298 1399
+ 261 0
= 1401 257
imp 1402 83
all 1403
imp 1404 83
+ 257 8
= 267 1406
imp 1407 83
all 1408
imp 1409 83
imp 166 1410
imp 1405 1411
+ 560 0
= 1413 279
imp 1414 83
all 1415
imp 1416 83
+ 562 0
+ 279 8
= 1418 1419
imp 1420 83
all 1421
imp 1422 83
imp 92 1423
imp 1417 1424
all 1425
s 203
+ 1427 0
= 1428 96
imp 1429 83
all 1430
imp 1431 83
+ 1427 20
+ 1433 0
= 1434 119
imp 1435 83
all 1436
imp 1437 83
imp 92 1438
imp 1432 1439
all 1440
all 1441
spec 128 9 232
spec 1442 243 1443
spec 1426 147 1444
spec 1412 8 1445
mp 229 1446 232
mp 174 1447 232
mp 251 1400 1448
mp 242 245 1449
intro 1450
mp 233 235 1451
intro 1452
mp 231 232 1453
+ 225 0
= 1455 20
imp 1456 83
all 1457
imp 1458 83
imp 1459 83
+ 257 0
= 1461 8
imp 1462 83
all 1463
imp 1464 83
imp 1465 83
= 10 257
imp 1467 83
all 1468
imp 1469 83
imp 1466 1470
spec 176 243 232
spec 1471 8 1472
+ 8 20
s 1474
+ 1475 0
= 1476 1474
imp 1477 83
all 1478
imp 1479 83
spec 143 16 232
+ 20 225
+ 1482 0
= 1483 1474
imp 1484 83
all 1485
imp 1486 83
= 1476 1482
imp 1488 83
all 1489
imp 1490 83
+ 20 96
s 1492
+ 1493 0
+ 96 257
= 1494 1495
imp 1496 83
all 1497
imp 1498 83
+ 1495 0
= 1500 8
imp 1501 83
all 1502
imp 1503 83
= 1494 8
imp 1505 83
all 1506
imp 1507 83
imp 1504 1508
imp 1499 1509
+ 96 111
s 1511
+ 1512 0
= 1513 20
imp 1514 83
all 1515
imp 1516 83
= 1513 8
imp 1518 83
all 1519
imp 1520 83
imp 92 1521
imp 1517 1522
all 1523
+ 8 243
s 16
spec 109 1526 232
spec 1524 1525 1527
spec 1510 16 1528
+ 1526 1
= 1530 1525
spec 1489 1 232
+ 1475 1
= 1533 0
= 0 1482
= 1482 0
+ 578 316
+ 577 315
= 1538 312
+ 583 326
= 1540 325
+ 587 332
= 1542 1097
imp 1541 1543
imp 321 1544
+ 593 342
= 1546 8
+ 597 346
= 1548 348
imp 1547 1549
imp 321 1550
all 1551
+ 604 358
= 1553 8
+ 608 362
= 1555 213
imp 1554 1556
imp 353 1557
all 1558
all 1559
+ 369 1258
+ 1561 96
= 1562 8
+ 51 1561
+ 1564 376
= 1565 213
imp 1563 1566
imp 353 1567
all 1568
all 1569
all 1570
spec 392 577 405
spec 1571 315 1572
spec 1560 54 1573
spec 1552 312 1574
spec 1545 0 1575
mp 321 1576 411
+ 576 311
= 1578 311
+ 582 324
= 1580 324
+ 636 420
= 1582 419
imp 1581 1583
imp 416 1584
+ 592 340
= 1586 8
+ 643 429
= 1588 348
imp 1587 1589
imp 416 1590
all 1591
+ 603 356
= 1593 8
+ 651 439
= 1595 213
imp 1594 1596
imp 435 1597
all 1598
all 1599
+ 55 1258
+ 1601 449
= 1602 213
imp 1300 1603
imp 435 1604
all 1605
all 1606
all 1607
spec 465 576 478
spec 1608 311 1609
spec 1600 54 1610
spec 1592 311 1611
spec 1585 8 1612
mp 416 1613 484
+ 672 490
= 1615 490
imp 321 1616
imp 489 1617
= 320 8
= 1615 497
imp 1619 1620
imp 489 1621
all 1622
= 1615 213
imp 1619 1624
imp 502 1625
all 1626
all 1627
spec 1337 54 1338
spec 1628 1 1629
spec 1623 54 1630
spec 1618 20 1631
mp 489 1632 531
mp 321 1633 411
mp 1579 1614 1634
mp 1539 1577 1635
= 20 752
+ 752 0
= 1482 1638
imp 1215 1639
imp 1637 1640
= 257 0
= 1495 11
imp 1642 1643
imp 182 1644
all 1645
= 111 8
= 117 11
imp 183 1648
imp 1647 1649
all 1650
all 1651
spec 190 8 232
spec 1652 243 1653
spec 1646 578 1654
spec 1641 316 1655
mp 695 1656 797
mp 1192 1657 1386
subst 1536 1537 1091 1636 1658
refl 1525
law 1660
subst 1535 1525 1091 1659 1661
+ 1091 933
+ 312 804
= 1664 312
+ 325 809
= 1666 325
+ 1097 939
= 1668 1097
imp 1667 1669
imp 416 1670
+ 341 817
= 1672 8
+ 1104 949
= 1674 348
imp 1673 1675
imp 416 1676
all 1677
+ 357 826
= 1679 8
+ 1112 960
= 1681 213
imp 1680 1682
imp 435 1683
all 1684
all 1685
+ 55 372
+ 1687 449
= 1688 213
imp 374 1689
imp 435 1690
all 1691
all 1692
all 1693
spec 465 312 478
spec 1694 804 1695
spec 1686 54 1696
spec 1678 312 1697
spec 1671 0 1698
mp 416 1699 484
+ 419 849
= 1701 419
imp 635 1702
imp 416 1703
+ 428 854
= 1705 348
imp 642 1706
imp 416 1707
all 1708
+ 438 860
= 1710 213
imp 650 1711
imp 435 1712
all 1713
all 1714
spec 456 576 479
spec 1715 54 1716
spec 1709 311 1717
spec 1704 8 1718
mp 416 1719 484
mp 633 1720 692
mp 1665 1700 1721
= 1526 1091
+ 304 325
= 1475 1724
+ 1724 0
= 1533 1726
imp 1065 1727
imp 1725 1728
= 1493 8
+ 1493 1
= 1731 11
imp 1065 1732
imp 1730 1733
all 1734
= 1512 8
+ 1512 20
= 1737 11
imp 183 1738
imp 1736 1739
all 1740
all 1741
spec 190 1526 232
spec 1742 1 1743
spec 1735 1091 1744
spec 1729 933 1745
= 1475 0
+ 54 16
+ 54 1474
= 1749 0
+ 55 577
+ 575 1751
+ 55 583
+ 586 1753
= 1754 1097
imp 585 1755
imp 321 1756
+ 55 593
+ 596 1758
= 1759 348
imp 595 1760
imp 321 1761
all 1762
+ 55 604
+ 607 1764
= 1765 213
imp 606 1766
imp 353 1767
all 1768
all 1769
spec 842 577 843
spec 1770 54 1771
spec 1763 312 1772
spec 1757 0 1773
mp 321 1774 411
mp 581 1775 693
= 16 1751
= 1474 0
= 1749 699
imp 1778 1779
imp 698 1780
= 1492 0
+ 54 1492
= 1783 11
imp 1782 1784
imp 703 1785
all 1786
spec 713 16 714
spec 1787 575 1788
spec 1781 1751 1789
mp 696 1790 750
+ 805 578
+ 804 577
= 1793 577
+ 809 583
= 1795 583
+ 812 587
= 1797 1753
imp 1796 1798
imp 416 1799
+ 817 593
= 1801 8
+ 820 597
= 1803 348
imp 1802 1804
imp 416 1805
all 1806
+ 826 604
= 1808 8
+ 829 608
= 1810 213
imp 1809 1811
imp 435 1812
all 1813
all 1814
spec 1269 577 1270
spec 1815 54 1816
spec 1807 577 1817
spec 1800 0 1818
mp 416 1819 484
+ 849 636
= 1821 636
imp 1279 1822
imp 321 1823
+ 854 643
= 1825 348
imp 1285 1826
imp 321 1827
all 1828
+ 860 651
= 1830 213
imp 1292 1831
imp 353 1832
all 1833
all 1834
+ 1301 376
= 1836 213
imp 1300 1837
imp 353 1838
all 1839
all 1840
all 1841
spec 392 576 405
spec 1842 576 1843
spec 1835 54 1844
spec 1829 576 1845
spec 1824 8 1846
mp 321 1847 411
mp 1277 1848 1344
mp 1794 1820 1849
= 1474 1348
imp 183 1851
imp 1347 1852
= 1492 11
imp 704 1854
imp 40 1855
all 1856
spec 189 8 1356
spec 1857 805 1858
spec 1853 578 1859
mp 882 1860 923
mp 695 1861 797
subst 1778 1792 1751 1850 1862
mp 1777 1791 1863
subst 1750 1752 1091 1776 1864
spec 193 16 232
subst 1747 1748 1091 1865 1866
mp 1723 1746 1867
mp 1061 1868 1380
subst 1534 1663 1091 1722 1869
subst 1534 1091 1525 1662 1870
mp 1531 1532 1871
intro 1872
mp 1491 1529 1873
= 1500 21
imp 1875 83
all 1876
imp 1877 83
imp 1465 1878
imp 101 1879
+ 203 0
= 1881 96
imp 1882 83
all 1883
imp 1884 83
+ 203 20
+ 1886 0
= 1887 119
imp 1888 83
all 1889
imp 1890 83
imp 92 1891
imp 1885 1892
all 1893
all 1894
spec 128 8 232
spec 1895 0 1896
spec 126 243 1897
spec 1880 8 1898
mp 92 1899 232
mp 1459 1900 232
mp 1487 1874 1901
mp 1480 1481 1902
intro 1903
mp 1460 1473 1904
intro 1905
mp 230 1454 1906
intro 1907
intro 1908
intro 1909
gen 1910
gen 1911
gen 1912
intro 1913
v n7
* 1915 8
+ 1916 203
* 202 8
+ 1918 111
+ 1917 1919
= 1920 0
* 204 0
+ 1922 206
+ 1915 202
* 1924 8
+ 203 111
+ 1925 1926
= 1927 0
+ 70 206
* 96 8
+ 1930 1926
+ 1930 0
= 1931 1932
refl 1929
law 1934
subst 1933 206 8 232 1935
+ 64 1926
= 1927 1937
refl 1923
law 1939
subst 1938 204 20 232 1940
subst 1928 1929 213 1936 1941
* 0 203
* 0 202
+ 1944 1511
+ 1943 1945
= 0 1927
+ 1943 1944
+ 1948 1511
* 8 202
* 8 1915
+ 1950 1951
+ 1952 0
+ 1951 0
+ 1950 1954
= 1953 1955
* 20 1915
+ 1957 8
+ 1958 0
+ 1957 11
= 1959 1960
all 1961
spec 26 1943 232
spec 1962 1944 1963
spec 1956 1511 1964
+ 1948 206
+ 1952 1926
= 1967 1953
+ 0 203
= 1881 1969
spec 18 111 232
spec 1970 96 1971
refl 1966
law 1973
subst 1968 206 1511 1972 1974
+ 0 1926
= 1927 1976
= 1925 0
+ 203 202
* 1979 0
+ 202 1915
* 1981 8
= 1982 0
+ 210 208
+ 1918 1916
= 1985 0
+ 1943 208
+ 1950 1916
+ 1950 0
= 1988 1989
* 1915 0
* 0 1915
= 1991 1992
spec 66 202 232
spec 1993 0 1994
refl 1987
law 1996
subst 1990 208 1944 1995 1997
+ 0 1916
= 1985 1999
= 208 1944
spec 66 203 232
spec 2001 0 2002
refl 1984
law 2004
subst 2000 210 1943 2003 2005
subst 1986 1987 1948 1998 2006
* 1981 0
+ 208 1991
= 2008 2009
+ 1915 8
* 2011 0
+ 1991 59
= 2012 2013
all 2014
spec 80 203 232
spec 2015 202 2016
spec 2010 0 2017
subst 1983 1984 1948 2007 2018
= 1925 64
+ 1915 0
+ 0 1915
= 2021 2022
spec 18 202 232
spec 2023 203 2024
refl 1922
law 2026
subst 2020 204 1979 2025 2027
subst 1978 1980 1948 2019 2028
subst 1977 1922 1948 2029 1940
subst 1928 1966 1949 1975 2030
subst 1928 1949 1946 1965 2031
subst 1947 1923 1946 2032 1940
+ 1944 111
+ 1943 96
+ 2034 2035
+ 1951 203
+ 1950 111
+ 2037 2038
= 2039 0
+ 1943 1511
+ 1944 2041
+ 1951 1989
= 2043 1955
v n8
* 20 2045
+ 2046 11
+ 2046 0
+ 8 2048
= 2047 2049
all 2050
spec 37 1944 232
spec 2051 1943 2052
spec 2044 1511 2053
+ 111 2035
+ 1944 2055
+ 203 2038
+ 1951 2057
= 2058 1954
= 2057 0
+ 1943 206
+ 1950 1926
= 2062 1989
refl 2061
law 2064
subst 2063 206 1511 1972 2065
+ 203 1989
+ 1950 1881
= 2067 2068
+ 202 11
+ 202 0
+ 8 2071
= 2070 2072
all 2073
spec 37 111 232
spec 2074 1943 2075
spec 2069 96 2076
subst 2060 2061 2041 2066 2077
refl 2056
law 2079
subst 2059 2055 2041 2078 2080
+ 2037 0
+ 1951 1881
= 2082 2083
+ 2046 8
+ 2085 0
= 2086 2047
all 2087
spec 26 1944 232
spec 2088 111 2089
spec 2084 2035 2090
subst 2040 2056 2042 2081 2091
subst 2040 2042 1946 2054 2092
+ 2034 211
+ 2037 1919
= 2095 2082
+ 0 111
= 1919 2097
refl 211
law 2099
subst 2098 210 1943 2003 2100
refl 2094
law 2102
subst 2096 211 2035 2101 2103
+ 0 1919
= 1920 2105
= 1917 1969
refl 209
law 2108
subst 2107 208 1944 1995 2109
refl 212
law 2111
subst 2106 209 2034 2110 2112
subst 1921 2094 2036 2104 2113
subst 1921 2036 1946 2093 2114
subst 1921 1946 1923 2033 2115
subst 1921 1923 213 1942 2116
intro 2117
intro 2118
gen 2119
gen 2120
gen 2121
gen 2122
gen 2123
gen 2124
gen 2125
mp 223 1914 2126
intro 2127
+ 323 8
= 0 2129
= 2129 0
spec 6 0 232
= 2129 16
refl 196
law 2134
subst 2133 195 1 770 2135
subst 2131 5 0 2132 2136
subst 2130 196 0 2137 2135
subst 183 0 196 2138 232
intro 2139
gen 2140
gen 2141
gen 2142
mp 201 2128 2143
intro 2144
+ 0 54
spec 18 0 232
spec 17 54 2147
+ 8 54
= 0 2149
= 2149 0
= 225 147
refl 243
law 2153
subst 2152 2 0 894 2154
addS 0 1
law 2156
subst 2151 243 147 2155 2157
refl 2146
law 2159
subst 2150 2146 147 2158 2160
subst 549 2146 192 2148 2161
gen 2162
mp 194 2145 2163
intro 2164
= 206 0
= 1492 28
refl 1474
law 2168
subst 2167 20 0 232 2169
+ 0 96
= 206 2171
refl 184
law 2173
subst 2172 96 8 232 2174
subst 2166 1474 11 2170 2175
intro 2176
intro 2177
gen 2178
gen 2179
gen 2180
gen 2181
mp 191 2165 2182
intro 2183
imp 158 83
spec 176 0 232
spec 175 8 2186
mp 2185 2187 232
mp 166 232 2188
intro 2189
dne 2190
intro 2191
gen 2192
gen 2193
mp 181 2184 2194
intro 2195
= 0 8
imp 2197 83
spec 169 0 232
spec 168 8 2199
imp 105 83
= 11 96
imp 2202 83
all 2203
imp 2204 83
imp 2201 2205
spec 160 8 232
spec 2206 0 2207
mp 154 2208 232
mp 158 2200 2209
imp 183 105
spec 94 8 232
spec 2211 0 2212
refl 0
law 2214
subst 2197 0 8 232 2215
mp 88 2213 2216
mp 92 232 2217
intro 2218
mp 2198 2210 2219
intro 2220
gen 2221
gen 2222
mp 177 2196 2223
intro 2224
= 1401 20
imp 2226 83
all 2227
imp 2228 83
spec 152 0 232
mp 146 2230 232
= 1413 96
imp 2232 83
all 2233
imp 2234 83
spec 2233 0 232
+ 560 8
= 2237 0
= 0 96
= 0 117
refl 119
law 2241
subst 2240 119 20 232 2242
refl 20
law 2244
subst 2239 20 119 2243 2245
= 2237 112
= 0 20
refl 8
law 2249
subst 2248 8 147 232 2250
+ 54 2171
+ 96 147
+ 111 9
= 0 2254
= 2254 0
+ 96 192
+ 111 572
= 2258 0
+ 54 97
+ 111 8
+ 54 2261
= 2262 192
= 112 2097
spec 18 96 232
spec 2264 0 2265
refl 2260
law 2267
subst 2263 97 2171 2266 2268
+ 111 192
+ 54 112
= 2270 2271
+ 203 11
+ 8 1881
= 2273 2274
all 2275
spec 37 96 232
spec 2276 54 2277
spec 2272 0 2278
subst 2259 2260 2252 2269 2279
= 2254 112
refl 2253
law 2282
subst 2281 147 192 2162 2283
subst 2256 2257 2252 2280 2284
subst 2255 2253 2252 2285 2283
+ 508 0
+ 54 111
+ 2288 8
= 2289 0
+ 2288 0
= 2291 2271
+ 572 0
+ 54 11
= 2293 2294
all 2295
spec 26 54 232
spec 2296 96 2297
spec 2292 0 2298
subst 2290 2260 2252 2269 2299
= 2237 16
= 560 0
+ 96 54
spec 2264 54 2265
+ 111 54
= 0 2305
= 2305 0
+ 111 1
s 2308
= 2309 147
add0 96
law 2311
refl 279
law 2313
subst 2310 278 96 2312 2314
addS 96 1
law 2316
subst 2307 279 261 2315 2317
refl 2303
law 2319
subst 2306 2303 261 2318 2320
subst 2302 2303 508 2304 2321
refl 1401
law 2323
subst 2301 261 508 2322 2324
subst 2238 2287 2252 2300 2325
subst 2238 2252 2253 2286 2326
subst 2247 147 8 2251 2327
subst 2238 119 20 2246 2328
mp 2226 2236 2329
intro 2330
mp 2235 232 2331
intro 2332
gen 2333
mp 150 2231 2334
intro 2335
dne 2336
mp 2229 232 2337
intro 2338
= 96 97
subst 2197 0 1 232 2215
= 0 278
add0 20
law 2343
refl 256
law 2345
subst 2342 256 20 2344 2346
subst 2340 1 0 2341 2347
subst 704 28 8 232 2348
mp 40 232 2349
intro 2350
dne 2351
mp 2229 232 2352
intro 2353
mp 146 2339 2354
intro 2355
dne 2356
mp 2229 232 2357
intro 2358
gen 2359
mp 91 232 2360
intro 2361
dne 2362
intro 2363
intro 2364
gen 2365
gen 2366
mp 170 2225 2367
intro 2368
= 11 130
imp 2370 83
all 2371
imp 2372 83
imp 178 2373
all 2374
imp 160 2375
all 2376
imp 86 83
= 11 1
imp 2379 83
all 2380
imp 2381 83
imp 2378 2382
all 2383
ind 160
spec 86 0 232
mp 86 232 2386
intro 2387
dne 2388
intro 2389
gen 2390
mp 2384 2385 2391
= 28 261
imp 2393 83
all 2394
imp 2395 83
= 11 560
imp 2397 83
all 2398
imp 2399 83
spec 137 0 232
spec 136 20 2401
= 112 8
imp 2403 83
all 2404
imp 2405 83
imp 2406 83
= 11 111
imp 2408 83
all 2409
imp 2410 83
imp 2407 2411
spec 2412 0 232
= 1413 8
imp 2414 83
all 2415
imp 2416 83
= 1413 9
imp 2418 83
all 2419
imp 2420 83
imp 2406 2421
spec 137 20 232
spec 2422 0 2423
mp 105 2424 232
subst 2417 147 8 2251 2425
mp 2229 232 2426
intro 2427
mp 2201 2413 2428
mp 2205 2402 2429
subst 2400 147 8 2251 2430
mp 2396 232 2431
intro 2432
gen 2433
mp 150 2231 2434
intro 2435
dne 2436
mp 2373 232 2437
intro 2438
= 11 261
imp 2440 83
all 2441
imp 2442 83
spec 86 9 232
subst 2443 1 0 2341 2444
mp 2373 232 2445
intro 2446
mp 146 2439 2447
intro 2448
dne 2449
intro 2450
gen 2451
intro 2452
gen 2453
mp 2377 2392 2454
mp 161 2369 2455
intro 2456
= 147 1
imp 2458 83
= 9 147
imp 2460 83
all 2461
imp 2462 83
imp 2459 2463
imp 152 2464
all 2465
imp 1371 83
= 1 147
imp 2468 83
all 2469
imp 2470 83
imp 2467 2471
ind 152
mp 1371 232 1377
intro 2474
dne 2475
intro 2476
mp 2472 2473 2477
= 147 147
spec 2461 0 232
refl 147
law 2481
mp 2479 2480 2482
intro 2483
intro 2484
intro 2485
gen 2486
mp 2466 2478 2487
mp 153 2457 2488
intro 2489
nz 0
law 2491
+ 8 147
= 2493 224
+ 0 9
= 2495 2
= 9 1
imp 2496 2497
+ 0 130
= 2499 16
= 130 8
imp 2500 2501
all 2502
spec 49 147 232
spec 2503 1 2504
spec 2498 8 2505
+ 20 9
= 2507 0
+ 130 8
= 2509 0
= 0 256
refl 224
law 2512
subst 2511 224 8 762 2513
subst 2510 8 224 2514 232
= 0 2509
+ 573 8
= 2517 0
+ 54 21
= 2519 192
= 28 45
spec 18 8 232
spec 2521 0 2522
refl 2294
law 2524
subst 2520 11 16 2523 2525
+ 573 0
+ 54 28
= 2527 2528
spec 2296 8 2297
spec 2529 0 2530
subst 2518 2294 1748 2526 2531
= 2509 16
spec 2521 54 2522
+ 20 54
= 0 2535
= 2535 0
= 257 147
refl 225
law 2539
subst 2538 224 8 762 2540
addS 8 1
law 2542
subst 2537 225 9 2541 2543
refl 2149
law 2545
subst 2536 2149 9 2544 2546
subst 555 2149 572 2534 2547
refl 10
law 2549
subst 2533 9 572 2548 2550
subst 2510 2293 1748 2532 2551
subst 2516 10 1748 2552 2550
+ 8 192
+ 20 572
= 2555 0
+ 20 192
= 2557 2528
+ 96 11
+ 8 97
= 2559 2560
all 2561
spec 37 8 232
spec 2562 54 2563
spec 2558 0 2564
subst 2556 2294 1748 2526 2565
= 2507 28
refl 2493
law 2568
subst 2567 147 192 2162 2569
subst 2508 2554 1748 2566 2570
subst 2508 1748 10 2553 2571
subst 2508 10 224 2515 2572
mp 2494 2506 2573
mp 2458 2492 2574
mp 83 232 2575
intro 2576
gen 2577
mp 141 232 2578
intro 2579
dne 2580
intro 2581
gen 2582
mp 144 2490 2583
intro 2584
= 1401 130
imp 2586 83
all 2587
imp 2588 83
spec 2587 0 232
+ 261 8
= 2591 147
= 0 119
refl 28
law 2594
subst 2593 28 8 232 2595
subst 2248 8 28 2596 2250
= 2591 0
+ 54 45
s 28
s 119
= 0 2601
= 2601 0
+ 45 54
+ 8 96
+ 2605 54
= 2606 0
+ 0 573
= 2554 2294
spec 37 0 232
spec 36 54 2610
spec 2609 20 2611
+ 0 2535
+ 8 2303
= 2614 11
= 97 2171
spec 18 20 232
spec 2616 54 2617
refl 2613
law 2619
subst 2615 2535 573 2618 2620
+ 2605 0
= 2622 2560
spec 26 0 232
spec 25 20 2624
spec 2623 54 2625
subst 2607 2613 2608 2621 2626
subst 2607 2608 2599 2612 2627
s 45
= 0 2606
+ 45 1
s 2631
+ 2605 1
s 2633
= 2634 147
add0 45
law 2636
refl 2632
law 2638
subst 2635 2631 45 2637 2639
addS 45 1
law 2641
subst 2607 2632 2629 2640 2642
refl 2604
law 2644
subst 2630 2604 2629 2643 2645
= 2601 147
spec 2616 0 2617
refl 2600
law 2649
subst 2647 28 45 2648 2650
subst 2603 2629 2604 2646 2651
subst 2603 2604 2599 2628 2652
subst 2602 2600 2599 2653 2650
+ 508 8
= 2655 0
+ 54 119
= 2657 192
refl 2528
law 2659
subst 2658 28 45 2648 2660
= 2287 2260
spec 2296 20 2297
spec 2662 0 2663
subst 2656 2528 2599 2661 2664
= 2591 16
= 261 0
= 0 2303
= 2303 0
= 279 147
refl 257
law 2671
subst 2670 256 20 2344 2672
addS 20 1
law 2674
subst 2669 257 130 2673 2675
refl 2535
law 2677
subst 2668 2535 130 2676 2678
subst 2667 2535 573 2618 2679
refl 131
law 2681
subst 2666 130 573 2680 2682
subst 2598 2527 2599 2665 2683
subst 2598 2599 2600 2654 2684
subst 2592 28 8 2597 2685
mp 132 2590 2686
intro 2687
mp 2589 232 2688
intro 2689
gen 2690
mp 91 232 2691
intro 2692
dne 2693
intro 2694
gen 2695
gen 2696
mp 138 2585 2697
intro 2698
+ 203 96
+ 2700 0
= 2701 117
imp 2702 83
all 2703
imp 2704 83
+ 202 111
+ 2706 0
= 2707 2700
imp 2708 83
all 2709
imp 2710 83
+ 2700 11
= 2712 117
spec 2709 11 232
+ 2706 21
= 2715 2171
+ 203 8
= 0 203
+ 202 20
= 0 2719
refl 2717
law 2721
subst 2720 2717 111 232 2722
refl 111
law 2724
subst 2718 111 2717 2723 2725
+ 2719 0
= 2715 2727
= 0 2261
refl 97
law 2730
subst 2729 97 20 232 2731
subst 2239 20 97 2732 2245
= 2715 0
+ 96 203
+ 8 2735
+ 0 2736
+ 2717 97
+ 2719 2261
= 0 2739
= 2739 0
+ 8 203
+ 2742 2171
+ 20 202
+ 8 111
+ 2744 2745
= 2746 0
+ 0 2735
+ 8 2748
spec 2562 0 2563
spec 35 2735 2750
+ 203 2171
+ 8 2752
+ 202 2745
+ 20 2754
= 2755 28
= 2754 0
+ 0 2700
+ 8 2706
= 2759 11
+ 0 202
= 2071 2761
spec 18 203 232
spec 2762 96 2763
refl 2758
law 2765
subst 2760 2700 2735 2764 2766
+ 1915 11
+ 8 2021
= 2768 2769
all 2770
spec 37 203 232
spec 2771 0 2772
spec 2073 96 2773
subst 2757 2758 2748 2767 2774
refl 2753
law 2776
subst 2756 2752 2748 2775 2777
+ 2744 0
+ 20 2071
= 2779 2780
+ 119 0
= 2782 2559
all 2783
spec 26 8 232
spec 2784 203 2785
spec 2781 2171 2786
subst 2747 2753 2749 2778 2787
subst 2747 2749 2737 2751 2788
+ 2742 97
+ 2744 2261
= 2791 2779
refl 2790
law 2793
subst 2792 97 2171 2266 2794
+ 0 2261
= 2739 2796
spec 2762 8 2763
refl 2738
law 2799
subst 2797 2717 2742 2798 2800
subst 2741 2790 2743 2795 2801
subst 2741 2743 2737 2789 2802
subst 2740 2738 2737 2803 2800
+ 2735 16
+ 111 202
+ 2806 1474
= 2807 0
+ 0 2742
+ 96 2809
+ 8 2744
+ 111 2811
= 2812 0
+ 96 2742
+ 0 2814
+ 111 2744
+ 8 2816
= 2817 11
+ 111 28
+ 20 112
= 2819 2820
spec 2276 8 2277
spec 2821 203 2822
refl 2815
law 2824
subst 2818 2814 2736 2823 2825
+ 111 11
+ 8 112
= 2827 2828
spec 2276 0 2277
spec 2829 2742 2830
subst 2813 2815 2737 2826 2831
+ 203 16
+ 96 2833
+ 202 1474
+ 111 2835
= 2836 112
= 2835 0
+ 0 2717
+ 8 2719
= 2840 11
refl 2839
law 2842
subst 2841 2717 2742 2798 2843
spec 2073 8 2773
subst 2838 2839 2809 2844 2845
refl 2834
law 2847
subst 2837 2833 2809 2846 2848
+ 2806 0
+ 111 2071
= 2850 2851
+ 2717 0
= 2853 2273
all 2854
spec 26 96 232
spec 2855 203 2856
spec 2852 16 2857
subst 2808 2834 2810 2849 2858
subst 2808 2810 2737 2832 2859
+ 2735 11
+ 2806 21
= 2862 2850
refl 2861
law 2864
subst 2863 11 16 2523 2865
+ 0 21
= 2715 2867
refl 2712
law 2869
subst 2868 2700 2735 2764 2870
subst 2734 2861 2805 2866 2871
subst 2734 2805 2737 2860 2872
subst 2734 2737 2738 2804 2873
subst 2728 97 20 2733 2874
subst 2716 2717 111 2726 2875
mp 2713 2714 2876
intro 2877
mp 2711 232 2878
intro 2879
gen 2880
mp 100 232 2881
intro 2882
dne 2883
mp 2705 232 2884
intro 2885
gen 2886
mp 115 232 2887
intro 2888
dne 2889
intro 2890
intro 2891
gen 2892
gen 2893
gen 2894
gen 2895
mp 129 2699 2896
intro 2897
= 112 20
imp 2899 83
all 2900
imp 2901 83
= 2827 20
spec 1883 11 232
+ 203 21
= 2905 0
= 2905 16
= 0 111
= 0 1886
refl 2261
law 2910
subst 2909 2261 96 232 2911
refl 96
law 2913
subst 2908 96 2261 2912 2914
+ 0 2745
+ 2261 0
+ 1886 8
= 0 2918
= 2918 0
+ 2745 0
+ 20 203
+ 2922 8
= 2923 0
+ 8 2097
spec 35 111 2750
+ 20 2717
= 2927 28
spec 1970 0 1971
refl 2828
law 2930
subst 2928 112 2097 2929 2931
+ 2922 0
+ 20 1881
= 2933 2934
spec 2784 111 2785
spec 2935 0 2936
subst 2924 2828 2925 2932 2937
subst 2924 2925 2916 2926 2938
= 2918 16
spec 1970 8 1971
refl 2917
law 2942
subst 2940 2261 2745 2941 2943
subst 2920 2921 2916 2939 2944
subst 2919 2917 2916 2945 2943
+ 111 16
+ 203 1474
= 2948 0
+ 8 1886
= 2950 11
refl 2796
law 2952
subst 2951 2261 2745 2941 2953
spec 2074 0 2075
spec 2275 8 2955
subst 2949 2796 2916 2954 2956
= 2905 1881
refl 2827
law 2959
subst 2958 11 16 2523 2960
subst 2906 2947 2916 2957 2961
subst 2906 2916 2917 2946 2962
subst 2907 2261 96 2915 2963
subst 2906 97 20 2733 2964
mp 2903 2904 2965
intro 2966
mp 1885 232 2967
intro 2968
gen 2969
mp 100 232 2970
intro 2971
dne 2972
mp 2902 232 2973
intro 2974
gen 2975
mp 100 232 2976
intro 2977
dne 2978
intro 2979
intro 2980
gen 2981
gen 2982
gen 2983
mp 110 2898 2984
intro 2985
spec 90 1 232
subst 1224 8 0 232 762
mp 1220 2987 2988
intro 2989
intro 2990
gen 2991
gen 2992
mp 95 2986 2993
intro 2994
spec 84 0 232
mp 6 2996 2132
intro 2997
gen 2998
mp 87 2995 2999
intro 3000
* 184 8
= 3002 0
* 0 21
* 8 184
= 3005 0
* 0 20
+ 3007 64
* 8 96
* 8 20
+ 3009 3010
= 3011 0
+ 70 64
+ 1930 3010
= 3014 1932
spec 66 0 232
spec 65 8 3016
refl 3013
law 3018
subst 3015 64 59 3017 3019
+ 0 3010
= 3011 3021
spec 65 20 3016
refl 3008
law 3024
subst 3022 3007 70 3023 3025
subst 3012 3013 77 3020 3026
* 8 97
+ 3009 59
= 3028 3029
spec 74 0 232
spec 73 20 3031
spec 3030 8 3032
subst 3006 3008 77 3027 3033
* 184 0
* 0 184
= 3035 3036
spec 66 21 232
spec 3037 0 3038
subst 3003 3004 77 3034 3039
gen 3040
gen 3041
gen 3042
mp 81 3001 3043
intro 3044
* 20 2493
* 20 147
+ 69 3047
= 3046 3048
imp 72 3049
all 3050
* 8 2
* 8 1
+ 59 3053
= 3052 3054
ind 72
* 20 224
= 3057 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3061 3062
* 20 1
= 0 3064
mul0 8
law 3066
refl 3053
law 3068
subst 3065 3053 1 3067 3069
refl 3060
law 3071
subst 3063 1 3053 3070 3072
= 0 3061
add0 59
law 3075
subst 3074 3060 59 3076 3072
subst 3059 3060 3054 3073 3077
= 3057 70
refl 3052
law 3080
subst 3079 2 0 894 3081
subst 3058 59 3054 3078 3082
mp 3055 3056 3083
* 96 2507
= 3085 0
* 20 12
s 21
* 96 3088
= 3089 0
+ 68 20
* 96 21
+ 3092 96
= 3093 0
+ 71 20
* 96 20
+ 3096 1930
+ 3097 96
= 3098 0
+ 70 20
+ 69 3100
+ 1930 96
+ 3096 3102
+ 3096 0
= 3103 3104
* 96 9
= 0 3106
mulS 20 0
law 3108
refl 3047
law 3110
subst 3107 3047 3100 3109 3111
refl 3101
law 3113
subst 3105 3100 3047 3112 3114
+ 3097 0
+ 3096 1932
= 3116 3117
* 111 96
+ 3119 8
+ 3120 0
+ 3119 11
= 3121 3122
all 3123
spec 26 69 232
spec 3124 70 3125
spec 3118 20 3126
subst 3099 3101 3048 3115 3127
= 3093 2171
refl 3091
law 3130
subst 3129 68 71 232 3131
subst 3094 3095 3048 3128 3132
mulS 20 11
law 3134
subst 3090 3091 3048 3133 3135
* 96 0
= 3085 3137
addS 8 0
law 3139
refl 3046
law 3141
subst 3138 2493 12 3140 3142
subst 3086 3087 3048 3136 3143
intro 3144
gen 3145
mp 3051 3084 3146
gen 3147
gen 3148
mp 75 3045 3149
intro 3150
* 8 147
* 147 8
= 3152 3153
imp 65 3154
all 3155
* 0 1
= 3157 51
ind 65
= 3053 0
= 0 314
refl 51
law 3162
subst 3161 51 1 791 3163
mul0 0
law 3165
subst 3160 1 51 3164 3166
mp 3158 3159 3167
* 20 9
= 3169 0
+ 59 8
+ 69 20
= 3172 0
+ 64 8
* 9 20
= 0 3175
spec 62 0 232
spec 61 8 3177
refl 3153
law 3179
subst 3176 3153 3174 3178 3180
= 3172 45
refl 3171
law 3183
subst 3182 59 64 232 3184
subst 3173 3174 3153 3181 3185
mulS 8 0
law 3187
subst 3170 3171 3153 3186 3188
intro 3189
gen 3190
mp 3156 3168 3191
gen 3192
mp 67 3151 3193
intro 3194
* 9 147
+ 3152 147
= 3196 3197
imp 61 3198
all 3199
* 147 1
+ 3157 1
= 3201 3202
ind 61
* 9 1
= 3205 0
+ 3053 1
= 0 3207
add0 3157
law 3209
refl 3202
law 3211
subst 3208 3202 3157 3210 3212
= 0 3053
refl 3157
law 3215
subst 3214 3157 1 3166 3216
subst 1065 3157 3202 3213 3217
mul0 147
law 3219
subst 3206 1 3202 3218 3220
mp 3203 3204 3221
* 130 9
= 3223 0
+ 58 9
* 130 8
+ 3226 130
= 3227 0
+ 60 9
+ 69 8
+ 3230 130
= 3231 0
+ 60 8
s 3233
+ 3230 20
s 3235
= 3236 0
+ 3171 0
s 3238
+ 3172 8
s 3240
= 3241 0
+ 3171 147
+ 3172 9
= 3244 2495
= 0 3169
refl 3152
law 3247
subst 3246 3152 3171 3188 3248
refl 3243
law 3250
subst 3245 3171 3152 3249 3251
= 0 3244
addS 3171 0
law 3254
subst 3253 3243 3239 3255 3251
subst 3242 3243 3197 3252 3256
= 3236 147
+ 3230 0
+ 3062 8
= 3259 3260
+ 3096 8
+ 3262 0
+ 3104 8
= 3263 3264
all 3265
spec 32 59 232
spec 3266 0 3267
spec 3261 8 3268
refl 3234
law 3270
subst 3258 3233 3238 3269 3271
subst 3237 3239 3197 3257 3272
addS 60 8
law 3274
subst 3232 3234 3197 3273 3275
= 3227 2499
refl 3225
law 3278
subst 3277 58 60 232 3279
subst 3228 3229 3197 3276 3280
mulS 9 0
law 3282
subst 3224 3225 3197 3281 3283
intro 3284
gen 3285
mp 3200 3222 3286
gen 3287
mp 63 3195 3288
intro 3289
* 54 147
= 3291 147
imp 56 3292
all 3293
* 54 1
= 3295 1
ind 56
mul0 54
law 3298
mp 3296 3297 3299
* 54 9
= 3301 0
+ 55 54
+ 304 54
= 3304 0
+ 55 1
s 3306
+ 304 1
s 3308
= 3309 0
s 55
s 304
= 3312 147
refl 3311
law 3314
subst 3313 55 0 232 3315
= 3309 147
add0 55
law 3318
refl 3307
law 3320
subst 3317 3306 55 3319 3321
subst 3310 3311 147 3316 3322
addS 55 1
law 3324
subst 3305 3307 147 3323 3325
mulS 54 0
law 3327
subst 3302 3303 147 3326 3328
intro 3329
gen 3330
mp 3294 3300 3331
mp 57 3290 3332
intro 3333
* 1 147
= 3335 1
imp 52 3336
all 3337
* 1 1
= 3339 1
ind 52
mul0 1
law 3342
mp 3340 3341 3343
* 1 9
= 3345 0
+ 314 1
= 3347 0
add0 51
law 3349
subst 3348 51 1 232 3350
mulS 1 0
law 3352
subst 3346 672 1 3351 3353
intro 3354
gen 3355
mp 3338 3344 3356
mp 53 3334 3357
intro 3358
= 97 28
= 96 20
imp 3360 3361
= 112 11
imp 3363 1647
all 3364
spec 43 20 232
spec 3365 8 3366
spec 3362 0 3367
= 119 0
= 2605 0
spec 17 8 2147
subst 3370 16 11 3371 232
subst 3369 45 11 3372 2648
mp 39 3368 3373
intro 3374
gen 3375
gen 3376
gen 3377
mp 50 3359 3378
intro 3379
+ 20 147
= 3381 2493
imp 3382 40
imp 41 3383
all 3384
= 224 2
imp 3386 88
ind 41
subst 1224 2 0 894 232
subst 183 224 0 3389 2514
intro 3390
mp 3387 3388 3391
= 2600 12
inj 28 11
law 3394
+ 96 9
= 3396 0
subst 3397 2493 12 3140 232
= 0 3396
addS 20 0
law 3400
refl 3381
law 3402
subst 3399 3381 2600 3401 3403
subst 2603 3381 12 3398 3404
mp 3393 3395 3405
mp 39 232 3406
intro 3407
intro 3408
gen 3409
mp 3385 3392 3410
gen 3411
gen 3412
mp 44 3380 3413
intro 3414
+ 96 21
= 3416 0
+ 184 8
= 3418 0
+ 1474 0
+ 1492 0
+ 20 97
= 3421 3422
spec 2784 20 2785
spec 3423 0 3424
= 3418 16
spec 2616 8 2617
refl 22
law 3428
subst 3426 21 1474 3427 3429
subst 3419 3420 34 3425 3430
= 0 3418
+ 184 0
+ 96 28
= 3433 3434
= 2917 2827
all 3436
spec 26 20 232
spec 3437 8 3438
spec 3435 0 3439
subst 3432 22 23 3440 3429
subst 3417 22 34 3431 3441
gen 3442
gen 3443
gen 3444
mp 38 3415 3445
intro 3446
+ 20 16
+ 119 20
= 0 3449
spec 3437 0 3438
spec 2783 8 3451
refl 29
law 3453
subst 3450 29 3448 3452 3454
= 3416 97
refl 23
law 3457
subst 3456 11 16 2523 3458
subst 3417 3448 29 3455 3459
subst 3419 23 29 3460 3440
gen 3461
gen 3462
gen 3463
mp 33 3447 3464
intro 3465
+ 21 147
+ 20 2493
= 3467 3468
imp 24 3469
all 3470
+ 11 1
+ 8 2
= 3472 3473
ind 24
+ 21 1
= 3476 0
= 21 28
= 0 224
refl 2
law 3480
subst 3479 2 0 894 3481
refl 11
law 3483
subst 3478 0 2 3482 3484
add0 11
law 3486
subst 3477 11 3473 3485 3487
mp 3474 3475 3488
+ 184 9
= 3490 0
s 22
s 3418
= 3493 0
s 23
s 3416
= 3496 0
+ 20 12
+ 96 3088
= 3499 97
= 0 2507
subst 3501 2493 12 3140 2569
refl 3498
law 3503
subst 3500 12 2493 3502 3504
= 0 3499
addS 20 11
law 3507
subst 3506 3498 3495 3508 3504
subst 3497 3498 3468 3505 3509
= 3493 147
refl 3492
law 3512
subst 3511 22 23 232 3513
subst 3494 3495 3468 3510 3514
addS 21 0
law 3516
subst 3491 3492 3468 3515 3517
intro 3518
gen 3519
mp 3471 3489 3520
gen 3521
gen 3522
mp 27 3466 3523
intro 3524
+ 147 8
= 2493 3526
imp 17 3527
all 3528
= 2 5
ind 17
= 0 755
refl 5
law 3533
subst 3532 5 0 2132 3534
subst 1220 0 5 3535 894
mp 3530 3531 3536
= 3088 0
+ 9 20
= 0 3539
spec 14 0 232
spec 13 8 3541
refl 3526
law 3543
subst 3540 3526 1526 3542 3544
= 3088 147
refl 12
law 3547
subst 3546 11 16 232 3548
subst 3538 1526 3526 3545 3549
subst 2508 12 3526 3550 3140
intro 3551
gen 3552
mp 3529 3537 3553
gen 3554
mp 19 3525 3555
intro 3556
s 2493
= 294 3558
imp 13 3559
all 3560
+ 147 1
= 3562 243
ind 13
+ 9 1
= 3565 0
subst 2460 0 2 3482 2482
add0 147
law 3568
subst 3566 147 243 3567 3569
mp 3563 3564 3570
s 10
s 2509
= 3573 0
s 12
s 3088
= 3576 147
refl 3575
law 3578
subst 3577 12 2493 3502 3579
= 3573 147
refl 3572
law 3582
subst 3581 10 12 232 3583
subst 3574 3575 3558 3580 3584
addS 9 0
law 3586
subst 310 3572 3558 3585 3587
intro 3588
gen 3589
mp 3561 3571 3590
gen 3591
mp 15 3557 3592
intro 3593
+ 1 147
= 3595 147
imp 6 3596
all 3597
ind 6
mp 489 3599 768
+ 1 9
= 3601 0
s 5
s 755
= 3604 147
refl 3603
law 3606
subst 3605 5 0 232 3607
addS 1 0
law 3609
subst 3602 3603 147 3608 3610
intro 3611
gen 3612
mp 3598 3600 3613
mp 7 3594 3614
intro 3615
gen 894
mp 4 3616 3617"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (n2 + 0))) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (n2 + 0))) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (n2 + 0)))) → (∃ n3 : Nat, ((n1 + n3) = n2))) ∧ ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (n2 + 0))))))))))) :=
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
