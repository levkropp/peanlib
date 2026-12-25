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
z
s 5
+ 4 6
= 3 7
bot
imp 8 9
all 10
imp 11 9
+ 2 5
s 13
+ 0 5
s 15
= 14 16
imp 17 9
= 3 16
imp 19 9
all 20
imp 21 9
imp 18 22
imp 12 23
all 24
all 25"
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
= 96 8
= 20 0
+ 96 20
= 161 11
imp 160 162
imp 159 163
all 164
all 165
all 166
all 167
+ 54 0
= 128 169
all 170
* 1 20
+ 172 0
= 8 173
imp 88 174
all 175
all 176
all 177
v n6
v n5
+ 179 180
= 181 20
v n4
+ 183 96
= 184 8
* 179 0
+ 186 183
* 180 0
+ 188 96
+ 187 189
+ 70 8
= 190 191
imp 185 192
imp 182 193
all 194
all 195
all 196
all 197
all 198
all 199
all 200
+ 8 1
s 202
+ 203 0
= 204 8
imp 205 83
all 206
imp 207 83
imp 208 83
+ 20 1
s 210
+ 211 0
= 212 8
imp 213 83
all 214
imp 215 83
imp 216 83
= 10 211
imp 218 83
all 219
imp 220 83
imp 217 221
s 2
hyp
spec 157 223 224
spec 222 0 225
spec 124 0 224
= 10 203
imp 228 83
all 229
imp 230 83
= 112 211
imp 232 83
all 233
imp 234 83
imp 216 147
imp 235 236
s 96
+ 238 0
= 239 20
imp 240 83
all 241
imp 242 83
= 239 8
imp 244 83
all 245
imp 246 83
imp 92 247
imp 243 248
all 249
spec 109 128 224
spec 250 223 251
spec 237 0 252
+ 128 1
= 254 223
spec 229 1 224
+ 9 1
= 257 0
* 1 8
+ 259 54
+ 55 260
= 0 203
= 203 0
+ 54 2
+ 54 202
= 265 0
+ 51 260
+ 259 1
+ 55 268
+ 267 269
+ 260 268
= 271 260
+ 1 54
= 273 54
+ 172 54
+ 172 1
+ 275 276
= 277 275
+ 51 275
+ 55 276
+ 279 280
+ 55 275
= 281 282
imp 278 283
imp 274 284
* 1 96
+ 286 54
+ 286 1
+ 287 288
= 289 8
+ 51 287
+ 55 288
+ 291 292
+ 55 8
= 293 294
imp 290 295
imp 274 296
all 297
= 273 20
* 1 183
+ 300 54
+ 300 1
+ 301 302
= 303 8
+ 51 301
+ 55 302
+ 305 306
= 307 191
imp 304 308
imp 299 309
all 310
all 311
* 1 180
+ 313 54
+ 314 96
= 315 8
+ 51 314
+ 55 96
+ 317 318
= 319 191
imp 316 320
imp 299 321
all 322
all 323
all 324
+ 51 183
+ 326 318
= 327 191
imp 185 328
imp 299 329
all 330
all 331
all 332
all 333
+ 1 180
= 335 20
+ 326 189
= 337 191
imp 185 338
imp 336 339
all 340
all 341
all 342
all 343
all 344
spec 200 1 224
spec 345 54 346
spec 334 260 347
spec 325 268 348
spec 312 54 349
spec 298 260 350
spec 285 0 351
spec 6 54 224
mp 274 352 353
+ 54 1
= 355 54
+ 1 1
= 357 1
+ 51 54
+ 51 1
+ 359 360
= 361 359
imp 356 362
imp 358 363
= 355 8
+ 51 8
= 361 366
imp 365 367
imp 358 368
all 369
= 357 20
= 361 191
imp 365 372
imp 371 373
all 374
all 375
+ 54 96
= 377 8
+ 51 96
+ 359 379
= 380 191
imp 378 381
imp 371 382
all 383
all 384
all 385
+ 326 379
= 387 191
imp 185 388
imp 371 389
all 390
all 391
all 392
all 393
spec 345 1 346
spec 394 54 395
spec 386 1 396
spec 376 1 397
spec 370 54 398
spec 364 8 399
spec 3 1 224
mp 358 400 401
spec 3 54 224
mp 356 402 403
mp 272 354 404
= 2 269
= 54 267
+ 259 275
= 54 408
= 202 0
+ 408 0
= 265 411
imp 410 412
imp 409 413
= 54 8
= 210 0
+ 54 210
= 417 11
imp 416 418
imp 415 419
all 420
+ 54 20
= 422 11
imp 160 423
imp 415 424
all 425
all 426
spec 167 54 224
spec 427 2 428
spec 421 267 429
spec 414 269 430
= 54 260
= 54 0
+ 259 0
= 54 434
imp 433 435
spec 177 0 224
spec 176 54 437
spec 436 260 438
= 54 54
= 54 173
imp 433 441
+ 286 0
= 8 443
imp 88 444
all 445
spec 177 8 224
spec 446 54 447
spec 442 54 448
refl 54
law 450
mp 440 449 451
mp 432 439 452
mp 407 431 453
+ 51 268
+ 269 455
+ 268 268
= 457 268
+ 276 276
= 459 276
+ 51 276
+ 280 461
= 462 280
imp 460 463
imp 356 464
+ 288 288
= 466 8
+ 51 288
+ 292 468
= 469 294
imp 467 470
imp 356 471
all 472
= 355 20
+ 302 302
= 475 8
+ 51 302
+ 306 477
= 478 191
imp 476 479
imp 474 480
all 481
all 482
+ 313 1
+ 484 96
= 485 8
+ 55 484
+ 487 379
= 488 191
imp 486 489
imp 474 490
all 491
all 492
all 493
+ 55 183
+ 495 379
= 496 191
imp 185 497
imp 474 498
all 499
all 500
all 501
all 502
+ 54 180
= 504 20
+ 495 189
= 506 191
imp 185 507
imp 505 508
all 509
all 510
all 511
all 512
all 513
spec 200 54 224
spec 514 1 515
spec 503 268 516
spec 494 268 517
spec 483 54 518
spec 473 268 519
spec 465 0 520
mp 356 521 403
+ 360 360
= 523 360
imp 358 524
imp 358 525
= 357 8
= 523 366
imp 527 528
imp 358 529
all 530
= 523 191
imp 527 532
imp 371 533
all 534
all 535
+ 1 96
= 537 8
+ 360 379
= 539 191
imp 538 540
imp 371 541
all 542
all 543
all 544
spec 394 1 395
spec 545 1 546
spec 536 1 547
spec 531 1 548
spec 526 8 549
mp 358 550 401
mp 358 551 401
mp 458 522 552
= 1 455
= 0 269
* 54 8
+ 556 276
= 8 557
= 1 0
+ 557 0
= 202 560
imp 559 561
imp 558 562
= 210 11
imp 559 564
imp 40 565
all 566
spec 167 0 224
spec 166 1 568
spec 567 269 569
spec 563 455 570
= 0 557
= 557 0
add0 0
law 574
+ 0 268
+ 8 276
= 577 11
= 276 0
add0 1
law 580
= 276 2
spec 52 8 224
refl 268
law 584
subst 582 259 1 583 585
subst 579 357 1 581 586
refl 576
law 588
subst 578 268 1 587 589
+ 0 276
= 557 591
spec 56 0 224
refl 269
law 594
subst 592 55 0 593 595
subst 573 576 2 590 596
subst 573 2 0 575 597
subst 572 269 0 598 595
mp 555 571 599
= 1 268
= 1 434
imp 559 602
spec 176 1 437
spec 603 268 604
= 1 1
= 1 173
imp 559 607
spec 446 1 447
spec 608 1 609
refl 1
law 611
mp 606 610 612
mp 601 605 613
mp 554 600 614
subst 410 456 269 553 615
mp 406 454 616
subst 266 270 261 405 617
spec 170 2 224
subst 263 264 261 618 619
refl 223
law 621
subst 262 223 261 620 622
+ 261 455
+ 282 461
= 625 282
imp 278 626
imp 356 627
+ 55 287
+ 629 468
= 630 294
imp 290 631
imp 356 632
all 633
+ 55 301
+ 635 477
= 636 191
imp 304 637
imp 474 638
all 639
all 640
+ 55 314
+ 642 379
= 643 191
imp 316 644
imp 474 645
all 646
all 647
all 648
spec 503 260 516
spec 649 268 650
spec 641 54 651
spec 634 260 652
spec 628 0 653
mp 356 654 403
mp 272 655 404
= 128 261
+ 556 275
= 9 658
+ 658 0
= 257 660
imp 559 661
imp 659 662
= 111 8
+ 111 1
= 665 11
imp 559 666
imp 664 667
all 668
= 238 8
+ 238 20
= 671 11
imp 160 672
imp 670 673
all 674
all 675
spec 167 128 224
spec 676 1 677
spec 669 261 678
spec 663 455 679
= 9 0
+ 54 8
= 682 0
= 682 411
imp 88 684
imp 409 685
spec 427 0 428
spec 426 267 687
spec 686 269 688
mp 407 689 453
mp 555 690 599
subst 683 270 261 405 691
spec 170 0 224
subst 681 169 261 692 693
mp 657 680 694
mp 554 695 614
subst 258 624 261 656 696
subst 258 261 223 623 697
mp 255 256 698
intro 699
mp 231 253 700
mp 208 701 224
mp 123 227 702
intro 703
mp 209 226 704
intro 705
intro 706
gen 707
gen 708
intro 709
v n7
* 711 8
+ 712 180
* 179 8
+ 714 183
+ 713 715
= 716 0
* 181 0
+ 718 184
+ 711 179
* 720 8
+ 180 183
+ 721 722
= 723 0
+ 70 184
* 96 8
+ 726 722
+ 726 0
= 727 728
refl 725
law 730
subst 729 184 8 224 731
+ 64 722
= 723 733
refl 719
law 735
subst 734 181 20 224 736
subst 724 725 191 732 737
* 0 180
* 0 179
+ 96 183
+ 740 741
+ 739 742
= 0 723
+ 739 740
+ 745 741
* 8 179
* 8 711
+ 747 748
+ 749 0
+ 748 0
+ 747 751
= 750 752
* 20 711
+ 754 8
+ 755 0
+ 754 11
= 756 757
all 758
spec 26 739 224
spec 759 740 760
spec 753 741 761
+ 745 184
+ 749 722
= 764 750
+ 180 0
+ 0 180
= 766 767
spec 18 183 224
spec 768 96 769
refl 763
law 771
subst 765 184 741 770 772
+ 0 722
= 723 774
= 721 0
+ 180 179
* 777 0
+ 179 711
* 779 8
= 780 0
+ 188 186
+ 714 712
= 783 0
+ 739 186
+ 747 712
+ 747 0
= 786 787
* 711 0
* 0 711
= 789 790
spec 66 179 224
spec 791 0 792
refl 785
law 794
subst 788 186 740 793 795
+ 0 712
= 783 797
= 186 740
spec 66 180 224
spec 799 0 800
refl 782
law 802
subst 798 188 739 801 803
subst 784 785 745 796 804
* 779 0
+ 186 789
= 806 807
+ 711 8
* 809 0
+ 789 59
= 810 811
all 812
spec 80 180 224
spec 813 179 814
spec 808 0 815
subst 781 782 745 805 816
= 721 64
+ 711 0
+ 0 711
= 819 820
spec 18 179 224
spec 821 180 822
refl 718
law 824
subst 818 181 777 823 825
subst 776 778 745 817 826
subst 775 718 745 827 736
subst 724 763 746 773 828
subst 724 746 743 762 829
subst 744 719 743 830 736
+ 740 183
+ 739 96
+ 832 833
+ 748 180
+ 747 183
+ 835 836
= 837 0
+ 739 741
+ 740 839
+ 748 787
= 841 752
v n8
* 20 843
+ 844 11
+ 844 0
+ 8 846
= 845 847
all 848
spec 37 740 224
spec 849 739 850
spec 842 741 851
+ 183 833
+ 740 853
+ 180 836
+ 748 855
= 856 751
= 855 0
+ 739 184
+ 747 722
= 860 787
refl 859
law 862
subst 861 184 741 770 863
+ 180 787
+ 747 766
= 865 866
+ 179 11
+ 179 0
+ 8 869
= 868 870
all 871
spec 37 183 224
spec 872 739 873
spec 867 96 874
subst 858 859 839 864 875
refl 854
law 877
subst 857 853 839 876 878
+ 835 0
+ 748 766
= 880 881
+ 844 8
+ 883 0
= 884 845
all 885
spec 26 740 224
spec 886 183 887
spec 882 833 888
subst 838 854 840 879 889
subst 838 840 743 852 890
+ 832 189
+ 835 715
= 893 880
+ 0 183
= 715 895
refl 189
law 897
subst 896 188 739 801 898
refl 892
law 900
subst 894 189 833 899 901
+ 0 715
= 716 903
= 713 767
refl 187
law 906
subst 905 186 740 793 907
refl 190
law 909
subst 904 187 832 908 910
subst 717 892 834 902 911
subst 717 834 743 891 912
subst 717 743 719 831 913
subst 717 719 191 738 914
intro 915
intro 916
gen 917
gen 918
gen 919
gen 920
gen 921
gen 922
gen 923
mp 201 710 924
intro 925
+ 286 8
= 0 927
= 927 0
spec 6 0 224
= 927 16
spec 52 20 224
refl 173
law 933
subst 931 172 1 932 934
subst 929 5 0 930 935
subst 928 173 0 936 934
subst 160 0 173 937 224
intro 938
gen 939
gen 940
gen 941
mp 178 926 942
intro 943
+ 0 54
spec 18 0 224
spec 17 54 946
+ 8 54
= 0 948
= 948 0
= 203 128
subst 951 2 0 575 622
addS 0 1
law 953
subst 950 223 128 952 954
refl 945
law 956
subst 949 945 128 955 957
subst 681 945 169 947 958
gen 959
mp 171 944 960
intro 961
= 184 0
+ 8 20
+ 20 96
= 965 28
refl 964
law 967
subst 966 20 0 224 968
+ 0 96
= 184 970
refl 161
law 972
subst 971 96 8 224 973
subst 963 964 11 969 974
intro 975
intro 976
gen 977
gen 978
gen 979
gen 980
mp 168 962 981
intro 982
= 0 8
imp 984 83
spec 150 0 224
spec 149 8 986
imp 105 83
= 11 96
imp 989 83
all 990
imp 991 83
imp 988 992
spec 141 8 224
spec 993 0 994
mp 135 995 224
mp 139 987 996
imp 160 105
spec 94 8 224
spec 998 0 999
refl 0
law 1001
subst 984 0 8 224 1002
mp 88 1000 1003
mp 92 224 1004
intro 1005
mp 985 997 1006
intro 1007
gen 1008
gen 1009
mp 158 983 1010
intro 1011
spec 133 0 224
mp 127 1013 224
s 183
+ 1015 0
= 1016 96
imp 1017 83
all 1018
imp 1019 83
spec 1018 0 224
+ 1015 8
= 1022 0
+ 96 8
= 0 96
+ 183 20
= 0 1026
refl 1024
law 1028
subst 1027 1024 20 224 1029
refl 20
law 1031
subst 1025 20 1024 1030 1032
+ 183 0
= 1022 1034
= 0 20
refl 8
law 1037
subst 1036 8 128 224 1038
+ 54 970
+ 96 128
+ 183 9
= 0 1042
= 1042 0
+ 96 169
+ 183 682
= 1046 0
+ 54 97
+ 183 8
+ 54 1049
= 1050 169
= 1034 895
spec 18 96 224
spec 1052 0 1053
refl 1048
law 1055
subst 1051 97 970 1054 1056
+ 183 169
+ 54 1034
= 1058 1059
+ 180 11
+ 8 766
= 1061 1062
all 1063
spec 37 96 224
spec 1064 54 1065
spec 1060 0 1066
subst 1047 1048 1040 1057 1067
= 1042 1034
refl 1041
law 1070
subst 1069 128 169 959 1071
subst 1044 1045 1040 1068 1072
subst 1043 1041 1040 1073 1071
+ 377 0
+ 54 183
+ 1076 8
= 1077 0
+ 1076 0
= 1079 1059
+ 682 0
+ 54 11
= 1081 1082
all 1083
spec 26 54 224
spec 1084 96 1085
spec 1080 0 1086
subst 1078 1048 1040 1057 1087
= 1022 16
= 1015 0
+ 96 54
spec 1052 54 1053
+ 183 54
= 0 1093
= 1093 0
+ 96 1
s 1096
+ 183 1
s 1098
= 1099 128
add0 96
law 1101
refl 1097
law 1103
subst 1100 1096 96 1102 1104
addS 96 1
law 1106
subst 1095 1097 238 1105 1107
refl 1091
law 1109
subst 1094 1091 238 1108 1110
subst 1090 1091 377 1092 1111
refl 239
law 1113
subst 1089 238 377 1112 1114
subst 1023 1075 1040 1088 1115
subst 1023 1040 1041 1074 1116
subst 1035 128 8 1039 1117
subst 1023 1024 20 1033 1118
mp 240 1021 1119
intro 1120
mp 1020 224 1121
intro 1122
gen 1123
mp 131 1014 1124
intro 1125
dne 1126
mp 243 224 1127
intro 1128
= 96 0
= 96 97
subst 984 0 1 224 1002
= 0 1096
add0 20
law 1134
refl 210
law 1136
subst 1133 210 20 1135 1137
subst 1131 1 0 1132 1138
subst 1130 28 8 224 1139
mp 40 224 1140
intro 1141
dne 1142
mp 243 224 1143
intro 1144
mp 127 1129 1145
intro 1146
dne 1147
mp 243 224 1148
intro 1149
gen 1150
mp 91 224 1151
intro 1152
dne 1153
intro 1154
intro 1155
gen 1156
gen 1157
mp 151 1012 1158
intro 1159
imp 147 83
= 11 111
imp 1162 83
all 1163
imp 1164 83
imp 1161 1165
all 1166
imp 141 1167
all 1168
imp 86 83
= 11 1
imp 1171 83
all 1172
imp 1173 83
imp 1170 1174
all 1175
ind 141
spec 86 0 224
mp 86 224 1178
intro 1179
dne 1180
intro 1181
gen 1182
mp 1176 1177 1183
= 28 238
imp 1185 83
all 1186
imp 1187 83
= 11 1015
imp 1189 83
all 1190
imp 1191 83
spec 118 0 224
spec 117 20 1193
= 1034 8
imp 1195 83
all 1196
imp 1197 83
imp 1198 83
= 11 183
imp 1200 83
all 1201
imp 1202 83
imp 1199 1203
spec 1204 0 224
= 1016 8
imp 1206 83
all 1207
imp 1208 83
= 1016 9
imp 1210 83
all 1211
imp 1212 83
imp 1198 1213
spec 118 20 224
spec 1214 0 1215
mp 105 1216 224
subst 1209 128 8 1039 1217
mp 243 224 1218
intro 1219
mp 988 1205 1220
mp 992 1194 1221
subst 1192 128 8 1039 1222
mp 1188 224 1223
intro 1224
gen 1225
mp 131 1014 1226
intro 1227
dne 1228
mp 1165 224 1229
intro 1230
= 11 238
imp 1232 83
all 1233
imp 1234 83
spec 86 9 224
subst 1235 1 0 1132 1236
mp 1165 224 1237
intro 1238
mp 127 1231 1239
intro 1240
dne 1241
intro 1242
gen 1243
intro 1244
gen 1245
mp 1169 1184 1246
mp 142 1160 1247
intro 1248
= 128 1
imp 1250 83
= 9 128
imp 1252 83
all 1253
imp 1254 83
imp 1251 1255
imp 133 1256
all 1257
imp 606 83
= 1 128
imp 1260 83
all 1261
imp 1262 83
imp 1259 1263
ind 133
mp 606 224 612
intro 1266
dne 1267
intro 1268
mp 1264 1265 1269
= 128 128
spec 1253 0 224
refl 128
law 1273
mp 1271 1272 1274
intro 1275
intro 1276
intro 1277
gen 1278
mp 1258 1270 1279
mp 134 1249 1280
intro 1281
nz 0
law 1283
+ 8 128
= 1285 202
+ 0 9
= 1287 2
= 9 1
imp 1288 1289
+ 0 111
= 1291 16
imp 1292 664
all 1293
spec 49 128 224
spec 1294 1 1295
spec 1290 8 1296
+ 20 9
= 1298 0
+ 111 8
= 1300 0
= 0 210
add0 8
law 1303
refl 202
law 1305
subst 1302 202 8 1304 1306
subst 1301 8 202 1307 224
+ 54 16
= 0 1300
+ 422 8
= 1311 0
+ 54 21
= 1313 169
= 28 45
spec 18 8 224
spec 1315 0 1316
refl 1082
law 1318
subst 1314 11 16 1317 1319
+ 422 0
+ 54 28
= 1321 1322
spec 1084 8 1085
spec 1323 0 1324
subst 1312 1082 1309 1320 1325
= 1300 16
= 111 0
spec 1315 54 1316
+ 20 54
= 0 1330
= 1330 0
= 211 128
refl 203
law 1334
subst 1333 202 8 1304 1335
addS 8 1
law 1337
subst 1332 203 9 1336 1338
refl 948
law 1340
subst 1331 948 9 1339 1341
subst 1328 948 682 1329 1342
refl 10
law 1344
subst 1327 9 682 1343 1345
subst 1301 1081 1309 1326 1346
subst 1310 10 1309 1347 1345
+ 8 169
+ 20 682
= 1350 0
+ 20 169
= 1352 1322
+ 96 11
+ 8 97
= 1354 1355
all 1356
spec 37 8 224
spec 1357 54 1358
spec 1353 0 1359
subst 1351 1082 1309 1320 1360
= 1298 28
refl 1285
law 1363
subst 1362 128 169 959 1364
subst 1299 1349 1309 1361 1365
subst 1299 1309 10 1348 1366
subst 1299 10 202 1308 1367
mp 1286 1297 1368
mp 1250 1284 1369
mp 83 224 1370
intro 1371
gen 1372
mp 122 224 1373
intro 1374
dne 1375
intro 1376
gen 1377
mp 125 1282 1378
intro 1379
= 239 111
imp 1381 83
all 1382
imp 1383 83
spec 1382 0 224
+ 238 8
= 1386 128
= 0 1024
refl 28
law 1389
subst 1388 28 8 224 1390
subst 1036 8 28 1391 1038
= 1386 0
+ 54 45
s 28
s 1024
= 0 1396
= 1396 0
+ 45 54
+ 8 96
+ 1400 54
= 1401 0
+ 0 422
= 1349 1082
spec 37 0 224
spec 36 54 1405
spec 1404 20 1406
+ 0 1330
+ 8 1091
= 1409 11
= 97 970
spec 18 20 224
spec 1411 54 1412
refl 1408
law 1414
subst 1410 1330 422 1413 1415
+ 1400 0
= 1417 1355
spec 26 0 224
spec 25 20 1419
spec 1418 54 1420
subst 1402 1408 1403 1416 1421
subst 1402 1403 1394 1407 1422
s 45
= 0 1401
+ 45 1
s 1426
+ 1400 1
s 1428
= 1429 128
add0 45
law 1431
refl 1427
law 1433
subst 1430 1426 45 1432 1434
addS 45 1
law 1436
subst 1402 1427 1424 1435 1437
refl 1399
law 1439
subst 1425 1399 1424 1438 1440
= 1396 128
spec 1411 0 1412
refl 1395
law 1444
subst 1442 28 45 1443 1445
subst 1398 1424 1399 1441 1446
subst 1398 1399 1394 1423 1447
subst 1397 1395 1394 1448 1445
+ 377 8
= 1450 0
+ 54 1024
= 1452 169
refl 1322
law 1454
subst 1453 28 45 1443 1455
= 1075 1048
spec 1084 20 1085
spec 1457 0 1458
subst 1451 1322 1394 1456 1459
= 1386 16
= 238 0
= 0 1091
= 1091 0
= 1097 128
refl 211
law 1466
subst 1465 210 20 1135 1467
addS 20 1
law 1469
subst 1464 211 111 1468 1470
refl 1330
law 1472
subst 1463 1330 111 1471 1473
subst 1462 1330 422 1413 1474
refl 112
law 1476
subst 1461 111 422 1475 1477
subst 1393 1321 1394 1460 1478
subst 1393 1394 1395 1449 1479
subst 1387 28 8 1392 1480
mp 113 1385 1481
intro 1482
mp 1384 224 1483
intro 1484
gen 1485
mp 91 224 1486
intro 1487
dne 1488
intro 1489
gen 1490
gen 1491
mp 119 1380 1492
intro 1493
= 1034 20
imp 1495 83
all 1496
imp 1497 83
= 766 96
imp 1499 83
all 1500
imp 1501 83
+ 183 11
= 1503 20
spec 1500 11 224
+ 180 21
= 1506 0
= 0 1049
refl 97
law 1509
subst 1508 97 20 224 1510
subst 1025 20 97 1511 1032
= 1506 16
= 0 183
+ 180 20
= 0 1515
refl 1049
law 1517
subst 1516 1049 96 224 1518
refl 96
law 1520
subst 1514 96 1049 1519 1521
+ 8 183
+ 0 1523
+ 1049 0
+ 1515 8
= 0 1526
= 1526 0
+ 1523 0
+ 20 180
+ 1530 8
= 1531 0
+ 8 895
spec 1357 0 1358
spec 35 183 1534
+ 8 1034
+ 180 8
+ 20 1537
= 1538 28
spec 768 0 769
refl 1536
law 1541
subst 1539 1034 895 1540 1542
+ 1530 0
+ 20 766
= 1544 1545
+ 1024 0
= 1547 1354
all 1548
spec 26 8 224
spec 1549 183 1550
spec 1546 0 1551
subst 1532 1536 1533 1543 1552
subst 1532 1533 1524 1535 1553
= 1526 16
spec 768 8 769
refl 1525
law 1557
subst 1555 1049 1523 1556 1558
subst 1528 1529 1524 1554 1559
subst 1527 1525 1524 1560 1558
+ 183 16
+ 180 964
= 1563 0
+ 0 1049
+ 8 1515
= 1566 11
refl 1565
law 1568
subst 1567 1049 1523 1556 1569
spec 872 0 873
spec 1063 8 1571
subst 1564 1565 1524 1570 1572
= 1506 766
refl 1503
law 1575
subst 1574 11 16 1317 1576
subst 1507 1562 1524 1573 1577
subst 1507 1524 1525 1561 1578
subst 1513 1049 96 1522 1579
subst 1507 97 20 1512 1580
mp 1504 1505 1581
intro 1582
mp 1502 224 1583
intro 1584
gen 1585
mp 100 224 1586
intro 1587
dne 1588
mp 1498 224 1589
intro 1590
gen 1591
mp 100 224 1592
intro 1593
dne 1594
intro 1595
intro 1596
gen 1597
gen 1598
gen 1599
mp 110 1494 1600
intro 1601
spec 90 1 224
subst 416 8 0 224 1304
mp 410 1603 1604
intro 1605
intro 1606
gen 1607
gen 1608
mp 95 1602 1609
intro 1610
spec 84 0 224
mp 6 1612 930
intro 1613
gen 1614
mp 87 1611 1615
intro 1616
* 161 8
= 1618 0
* 0 21
* 8 161
= 1621 0
* 0 20
+ 1623 64
* 8 96
* 8 20
+ 1625 1626
= 1627 0
+ 70 64
+ 726 1626
= 1630 728
spec 66 0 224
spec 65 8 1632
refl 1629
law 1634
subst 1631 64 59 1633 1635
+ 0 1626
= 1627 1637
spec 65 20 1632
refl 1624
law 1640
subst 1638 1623 70 1639 1641
subst 1628 1629 77 1636 1642
* 8 97
+ 1625 59
= 1644 1645
spec 74 0 224
spec 73 20 1647
spec 1646 8 1648
subst 1622 1624 77 1643 1649
* 161 0
* 0 161
= 1651 1652
spec 66 21 224
spec 1653 0 1654
subst 1619 1620 77 1650 1655
gen 1656
gen 1657
gen 1658
mp 81 1617 1659
intro 1660
* 20 1285
* 20 128
+ 69 1663
= 1662 1664
imp 72 1665
all 1666
* 8 2
* 8 1
+ 59 1669
= 1668 1670
ind 72
* 20 202
= 1673 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1677 1678
* 20 1
= 0 1680
mul0 8
law 1682
refl 1669
law 1684
subst 1681 1669 1 1683 1685
refl 1676
law 1687
subst 1679 1 1669 1686 1688
= 0 1677
add0 59
law 1691
subst 1690 1676 59 1692 1688
subst 1675 1676 1670 1689 1693
= 1673 70
refl 1668
law 1696
subst 1695 2 0 575 1697
subst 1674 59 1670 1694 1698
mp 1671 1672 1699
* 96 1298
= 1701 0
* 20 12
s 21
* 96 1704
= 1705 0
+ 68 20
* 96 21
+ 1708 96
= 1709 0
+ 71 20
* 96 20
+ 1712 726
+ 1713 96
= 1714 0
+ 70 20
+ 69 1716
+ 726 96
+ 1712 1718
+ 1712 0
= 1719 1720
* 96 9
= 0 1722
mulS 20 0
law 1724
refl 1663
law 1726
subst 1723 1663 1716 1725 1727
refl 1717
law 1729
subst 1721 1716 1663 1728 1730
+ 1713 0
+ 1712 728
= 1732 1733
* 183 96
+ 1735 8
+ 1736 0
+ 1735 11
= 1737 1738
all 1739
spec 26 69 224
spec 1740 70 1741
spec 1734 20 1742
subst 1715 1717 1664 1731 1743
= 1709 970
refl 1707
law 1746
subst 1745 68 71 224 1747
subst 1710 1711 1664 1744 1748
mulS 20 11
law 1750
subst 1706 1707 1664 1749 1751
* 96 0
= 1701 1753
addS 8 0
law 1755
refl 1662
law 1757
subst 1754 1285 12 1756 1758
subst 1702 1703 1664 1752 1759
intro 1760
gen 1761
mp 1667 1700 1762
gen 1763
gen 1764
mp 75 1661 1765
intro 1766
* 8 128
* 128 8
= 1768 1769
imp 65 1770
all 1771
* 0 1
= 1773 51
ind 65
= 1669 0
= 0 259
spec 52 0 224
refl 51
law 1779
subst 1777 51 1 1778 1780
mul0 0
law 1782
subst 1776 1 51 1781 1783
mp 1774 1775 1784
* 20 9
= 1786 0
+ 59 8
+ 69 20
= 1789 0
+ 64 8
* 9 20
= 0 1792
spec 62 0 224
spec 61 8 1794
refl 1769
law 1796
subst 1793 1769 1791 1795 1797
= 1789 45
refl 1788
law 1800
subst 1799 59 64 224 1801
subst 1790 1791 1769 1798 1802
mulS 8 0
law 1804
subst 1787 1788 1769 1803 1805
intro 1806
gen 1807
mp 1772 1785 1808
gen 1809
mp 67 1767 1810
intro 1811
* 9 128
+ 1768 128
= 1813 1814
imp 61 1815
all 1816
* 128 1
+ 1773 1
= 1818 1819
ind 61
* 9 1
= 1822 0
+ 1669 1
= 0 1824
add0 1773
law 1826
refl 1819
law 1828
subst 1825 1819 1773 1827 1829
= 0 1669
refl 1773
law 1832
subst 1831 1773 1 1783 1833
subst 559 1773 1819 1830 1834
mul0 128
law 1836
subst 1823 1 1819 1835 1837
mp 1820 1821 1838
* 111 9
= 1840 0
+ 58 9
* 111 8
+ 1843 111
= 1844 0
+ 60 9
+ 69 8
+ 1847 111
= 1848 0
+ 60 8
s 1850
+ 1847 20
s 1852
= 1853 0
+ 1788 0
s 1855
+ 1789 8
s 1857
= 1858 0
+ 1788 128
+ 1789 9
= 1861 1287
= 0 1786
refl 1768
law 1864
subst 1863 1768 1788 1805 1865
refl 1860
law 1867
subst 1862 1788 1768 1866 1868
= 0 1861
addS 1788 0
law 1871
subst 1870 1860 1856 1872 1868
subst 1859 1860 1814 1869 1873
= 1853 128
+ 1847 0
+ 1678 8
= 1876 1877
+ 1712 8
+ 1879 0
+ 1720 8
= 1880 1881
all 1882
spec 32 59 224
spec 1883 0 1884
spec 1878 8 1885
refl 1851
law 1887
subst 1875 1850 1855 1886 1888
subst 1854 1856 1814 1874 1889
addS 60 8
law 1891
subst 1849 1851 1814 1890 1892
= 1844 1291
refl 1842
law 1895
subst 1894 58 60 224 1896
subst 1845 1846 1814 1893 1897
mulS 9 0
law 1899
subst 1841 1842 1814 1898 1900
intro 1901
gen 1902
mp 1817 1839 1903
gen 1904
mp 63 1812 1905
intro 1906
* 54 128
= 1908 128
imp 56 1909
all 1910
* 54 1
= 1912 1
ind 56
mul0 54
law 1915
mp 1913 1914 1916
* 54 9
= 1918 0
+ 55 54
+ 556 54
= 1921 0
+ 55 1
s 1923
+ 556 1
s 1925
= 1926 0
s 55
s 556
= 1929 128
refl 1928
law 1931
subst 1930 55 0 224 1932
= 1926 128
add0 55
law 1935
refl 1924
law 1937
subst 1934 1923 55 1936 1938
subst 1927 1928 128 1933 1939
addS 55 1
law 1941
subst 1922 1924 128 1940 1942
mulS 54 0
law 1944
subst 1919 1920 128 1943 1945
intro 1946
gen 1947
mp 1911 1917 1948
mp 57 1907 1949
intro 1950
* 1 128
= 1952 1
imp 52 1953
all 1954
* 1 1
= 1956 1
ind 52
mul0 1
law 1959
mp 1957 1958 1960
* 1 9
= 1962 0
= 268 0
add0 51
law 1965
subst 1964 51 1 224 1966
mulS 1 0
law 1968
subst 1963 360 1 1967 1969
intro 1970
gen 1971
mp 1955 1961 1972
mp 53 1951 1973
intro 1974
= 97 28
= 96 20
imp 1976 1977
= 1034 11
= 183 8
imp 1979 1980
all 1981
spec 43 20 224
spec 1982 8 1983
spec 1978 0 1984
= 1024 0
= 1400 0
spec 17 8 946
subst 1987 16 11 1988 224
subst 1986 45 11 1989 1443
mp 39 1985 1990
intro 1991
gen 1992
gen 1993
gen 1994
mp 50 1975 1995
intro 1996
+ 20 128
= 1998 1285
imp 1999 40
imp 41 2000
all 2001
= 202 2
imp 2003 88
ind 41
subst 416 2 0 575 224
subst 160 202 0 2006 1307
intro 2007
mp 2004 2005 2008
= 1395 12
inj 28 11
law 2011
+ 96 9
= 2013 0
subst 2014 1285 12 1756 224
= 0 2013
addS 20 0
law 2017
refl 1998
law 2019
subst 2016 1998 1395 2018 2020
subst 1398 1998 12 2015 2021
mp 2010 2012 2022
mp 39 224 2023
intro 2024
intro 2025
gen 2026
mp 2002 2009 2027
gen 2028
gen 2029
mp 44 1997 2030
intro 2031
+ 96 21
= 2033 0
+ 161 8
= 2035 0
+ 964 0
+ 965 0
+ 20 97
= 2038 2039
spec 1549 20 1550
spec 2040 0 2041
= 2035 16
spec 1411 8 1412
refl 22
law 2045
subst 2043 21 964 2044 2046
subst 2036 2037 34 2042 2047
= 0 2035
+ 161 0
+ 96 28
= 2050 2051
= 1525 1503
all 2053
spec 26 20 224
spec 2054 8 2055
spec 2052 0 2056
subst 2049 22 23 2057 2046
subst 2034 22 34 2048 2058
gen 2059
gen 2060
gen 2061
mp 38 2032 2062
intro 2063
+ 20 16
+ 1024 20
= 0 2066
spec 2054 0 2055
spec 1548 8 2068
refl 29
law 2070
subst 2067 29 2065 2069 2071
= 2033 97
refl 23
law 2074
subst 2073 11 16 1317 2075
subst 2034 2065 29 2072 2076
subst 2036 23 29 2077 2057
gen 2078
gen 2079
gen 2080
mp 33 2064 2081
intro 2082
+ 21 128
+ 20 1285
= 2084 2085
imp 24 2086
all 2087
+ 11 1
+ 8 2
= 2089 2090
ind 24
+ 21 1
= 2093 0
= 21 28
= 0 202
refl 2
law 2097
subst 2096 2 0 575 2098
refl 11
law 2100
subst 2095 0 2 2099 2101
add0 11
law 2103
subst 2094 11 2090 2102 2104
mp 2091 2092 2105
+ 161 9
= 2107 0
s 22
s 2035
= 2110 0
s 23
s 2033
= 2113 0
+ 20 12
+ 96 1704
= 2116 97
= 0 1298
subst 2118 1285 12 1756 1364
refl 2115
law 2120
subst 2117 12 1285 2119 2121
= 0 2116
addS 20 11
law 2124
subst 2123 2115 2112 2125 2121
subst 2114 2115 2085 2122 2126
= 2110 128
refl 2109
law 2129
subst 2128 22 23 224 2130
subst 2111 2112 2085 2127 2131
addS 21 0
law 2133
subst 2108 2109 2085 2132 2134
intro 2135
gen 2136
mp 2088 2106 2137
gen 2138
gen 2139
mp 27 2083 2140
intro 2141
+ 128 8
= 1285 2143
imp 17 2144
all 2145
= 2 5
ind 17
+ 1 8
= 0 2149
refl 5
law 2151
subst 2150 5 0 930 2152
subst 410 0 5 2153 575
mp 2147 2148 2154
= 1704 0
s 16
+ 9 20
= 0 2158
spec 14 0 224
spec 13 8 2160
refl 2143
law 2162
subst 2159 2143 2157 2161 2163
= 1704 128
refl 12
law 2166
subst 2165 11 16 224 2167
subst 2156 2157 2143 2164 2168
subst 1299 12 2143 2169 1756
intro 2170
gen 2171
mp 2146 2155 2172
gen 2173
mp 19 2142 2174
intro 2175
+ 9 128
s 1285
= 2177 2178
imp 13 2179
all 2180
ind 13
subst 1252 0 2 2099 1274
add0 128
law 2184
subst 258 128 223 2183 2185
mp 255 2182 2186
+ 111 9
= 2188 0
s 10
s 1300
= 2191 0
s 12
s 1704
= 2194 128
refl 2193
law 2196
subst 2195 12 1285 2119 2197
= 2191 128
refl 2190
law 2200
subst 2199 10 12 224 2201
subst 2192 2193 2178 2198 2202
addS 9 0
law 2204
subst 2189 2190 2178 2203 2205
intro 2206
gen 2207
mp 2181 2187 2208
gen 2209
mp 15 2176 2210
intro 2211
+ 1 128
= 2213 128
imp 6 2214
all 2215
ind 6
mp 358 2217 581
+ 1 9
= 2219 0
s 5
s 2149
= 2222 128
refl 2221
law 2224
subst 2223 5 0 224 2225
addS 1 0
law 2227
subst 2220 2221 128 2226 2228
intro 2229
gen 2230
mp 2216 2218 2231
mp 7 2212 2232
intro 2233
gen 575
mp 4 2234 2235"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → ((((Nat.succ (n1 + 0)) = (Nat.succ (n0 + 0))) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (n1 + 0))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 + (Nat.succ 0)))) → ((((Nat.succ (n1 + 0)) = (Nat.succ (n0 + 0))) → False) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (n1 + 0)))))))) :=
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
