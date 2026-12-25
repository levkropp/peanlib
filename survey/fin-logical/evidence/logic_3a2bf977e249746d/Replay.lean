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
s 2
v n2
* 3 4
s 5
v n0
+ 6 7
v n1
= 8 9
bot
imp 10 11
all 12
imp 13 11
* 3 9
s 15
+ 16 7
= 17 4
imp 18 11
all 19
imp 20 11
imp 21 11
imp 14 22
all 23
all 24"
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
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
v n3
+ 100 0
= 101 20
imp 102 95
all 103
imp 104 95
= 28 8
imp 106 95
all 107
imp 108 95
= 101 8
imp 110 95
all 111
imp 112 95
imp 109 113
imp 105 114
all 115
all 116
all 117
v n4
+ 119 0
= 120 100
imp 121 95
all 122
imp 123 95
+ 119 20
+ 125 0
+ 100 8
= 126 127
imp 128 95
all 129
imp 130 95
imp 109 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 20
+ 138 0
* 100 8
= 139 140
imp 141 95
all 142
imp 143 95
imp 109 144
imp 124 145
all 146
all 147
all 148
all 149
= 10 8
imp 151 95
all 152
imp 153 95
imp 154 95
all 155
= 100 8
= 20 0
+ 100 20
= 159 11
imp 158 160
imp 157 161
all 162
all 163
all 164
all 165
s 0
+ 57 0
= 167 168
all 169
= 8 0
* 1 20
+ 172 0
= 8 173
imp 171 174
all 175
all 176
all 177
* 100 20
= 179 65
imp 158 180
imp 157 181
all 182
all 183
all 184
all 185
v n5
* 187 119
= 188 20
* 187 100
= 190 8
* 119 0
+ 192 100
* 187 193
+ 76 8
= 194 195
imp 191 196
imp 189 197
all 198
all 199
all 200
all 201
all 202
all 203
v n6
+ 205 187
= 206 20
+ 119 100
= 208 8
* 205 0
+ 210 119
* 187 0
+ 212 100
+ 211 213
= 214 195
imp 209 215
imp 207 216
all 217
all 218
all 219
all 220
all 221
all 222
all 223
s 57
s 225
* 8 226
+ 227 20
s 228
+ 229 0
= 230 228
imp 231 95
all 232
imp 233 95
* 0 226
+ 235 8
hyp
spec 155 236 237
* 226 20
s 239
* 240 226
* 226 8
s 242
+ 241 243
+ 244 0
= 245 228
imp 246 95
all 247
imp 248 95
= 230 244
imp 250 95
all 251
imp 252 95
* 20 226
+ 254 100
s 255
+ 256 0
* 226 100
s 258
* 259 226
+ 260 240
= 257 261
imp 262 95
all 263
imp 264 95
+ 261 0
= 266 8
imp 267 95
all 268
imp 269 95
= 257 8
imp 271 95
all 272
imp 273 95
imp 270 274
imp 265 275
* 100 226
+ 277 119
s 278
+ 279 0
= 280 20
imp 281 95
all 282
imp 283 95
= 280 8
imp 285 95
all 286
imp 287 95
imp 109 288
imp 284 289
all 290
* 243 226
* 226 0
s 293
+ 292 294
s 236
spec 117 296 237
spec 291 295 297
spec 276 236 298
s 226
s 300
s 301
s 302
s 303
* 304 8
+ 226 305
+ 296 306
= 307 295
spec 251 306 237
* 304 20
+ 226 310
+ 229 311
= 312 0
s 304
* 314 8
+ 315 300
+ 293 316
= 0 244
= 244 0
+ 315 226
+ 54 320
* 1 8
+ 322 57
+ 293 323
+ 321 324
+ 320 323
= 326 316
+ 1 226
= 328 226
* 314 20
+ 330 226
+ 172 57
+ 331 332
+ 330 300
= 333 334
+ 54 331
+ 293 332
+ 336 337
+ 293 334
= 338 339
imp 335 340
imp 329 341
* 314 100
+ 343 226
* 1 100
+ 345 57
+ 344 346
= 347 8
+ 54 344
+ 293 346
+ 349 350
+ 293 8
= 351 352
imp 348 353
imp 329 354
all 355
= 328 20
* 314 119
+ 358 226
* 1 119
+ 360 57
+ 359 361
= 362 8
+ 54 359
+ 293 361
+ 364 365
= 366 195
imp 363 367
imp 357 368
all 369
all 370
* 314 187
+ 372 226
+ 373 100
= 374 8
+ 54 373
+ 293 100
+ 376 377
= 378 195
imp 375 379
imp 357 380
all 381
all 382
all 383
+ 54 119
+ 385 377
= 386 195
imp 209 387
imp 357 388
all 389
all 390
all 391
all 392
+ 1 187
= 394 20
+ 385 213
= 396 195
imp 209 397
imp 395 398
all 399
all 400
all 401
all 402
all 403
spec 223 1 237
spec 404 226 405
spec 393 320 406
spec 384 323 407
spec 371 226 408
spec 356 316 409
spec 342 0 410
spec 6 226 237
mp 329 411 412
+ 226 57
= 414 300
+ 314 1
= 416 314
* 314 0
+ 418 226
+ 54 57
+ 419 420
+ 418 300
= 421 422
imp 415 423
imp 417 424
= 414 8
+ 418 8
= 421 427
imp 426 428
imp 417 429
all 430
= 416 20
= 421 195
imp 426 433
imp 432 434
all 435
all 436
+ 226 100
= 438 8
+ 54 100
+ 419 440
= 441 195
imp 439 442
imp 432 443
all 444
all 445
all 446
+ 418 119
+ 448 440
= 449 195
imp 209 450
imp 432 451
all 452
all 453
all 454
all 455
+ 314 187
= 457 20
+ 448 213
= 459 195
imp 209 460
imp 458 461
all 462
all 463
all 464
all 465
all 466
spec 223 314 237
spec 467 1 468
spec 456 226 469
spec 447 57 470
spec 437 314 471
spec 431 300 472
spec 425 8 473
spec 3 314 237
mp 417 474 475
= 414 0
+ 226 1
s 478
= 479 167
spec 3 226 237
refl 479
law 482
subst 480 478 226 481 483
addS 226 1
law 485
subst 477 479 300 484 486
mp 415 476 487
mp 327 413 488
= 294 324
= 292 321
+ 322 331
= 241 492
= 243 0
+ 492 0
= 244 495
imp 494 496
imp 493 497
= 260 8
= 240 0
= 261 11
imp 500 501
imp 499 502
all 503
* 226 119
s 505
* 506 226
= 507 8
+ 507 20
= 509 11
imp 158 510
imp 508 511
all 512
all 513
spec 165 292 237
spec 514 294 515
spec 504 321 516
spec 498 324 517
= 241 0
* 226 243
* 226 240
= 521 0
+ 242 57
+ 54 523
* 226 524
* 226 523
= 526 320
* 226 1
= 528 1
+ 239 57
* 226 530
= 531 331
+ 54 530
* 226 533
= 534 336
imp 532 535
imp 529 536
+ 258 57
* 226 538
= 539 8
+ 54 538
* 226 541
+ 54 8
= 542 543
imp 540 544
imp 529 545
all 546
= 528 20
+ 505 57
* 226 549
= 550 8
+ 54 549
* 226 552
= 553 195
imp 551 554
imp 548 555
all 556
all 557
= 258 8
* 226 440
= 560 195
imp 559 561
imp 548 562
all 563
all 564
all 565
= 505 20
* 226 193
= 568 195
imp 559 569
imp 567 570
all 571
all 572
all 573
all 574
spec 203 226 237
spec 575 1 576
spec 566 523 577
spec 558 1 578
spec 547 320 579
spec 537 0 580
spec 52 226 237
mp 529 581 582
* 226 57
= 584 226
* 226 226
= 586 314
+ 293 57
* 226 588
= 589 419
imp 585 590
imp 587 591
= 584 8
= 589 427
imp 593 594
imp 587 595
all 596
= 586 20
= 589 195
imp 593 599
imp 598 600
all 601
all 602
* 226 377
= 604 195
imp 559 605
imp 598 606
all 607
all 608
all 609
spec 575 226 576
spec 610 57 611
spec 603 314 612
spec 597 226 613
spec 592 8 614
= 586 0
* 226 225
+ 617 226
= 618 0
+ 302 226
= 620 0
+ 302 225
s 622
= 623 167
= 622 0
+ 302 57
s 626
= 627 167
= 626 0
+ 302 1
s 630
= 631 167
spec 3 302 237
refl 631
law 634
subst 632 630 302 633 635
addS 302 1
law 637
subst 629 631 303 636 638
refl 627
law 640
subst 628 626 303 639 641
addS 302 57
law 643
subst 625 627 304 642 644
refl 623
law 646
subst 624 622 304 645 647
addS 302 225
law 649
subst 621 623 314 648 650
= 226 226
= 617 302
= 226 0
+ 302 0
= 618 655
imp 654 656
imp 653 657
= 617 8
= 618 11
imp 654 660
imp 659 661
all 662
+ 617 20
= 664 11
imp 158 665
imp 659 666
all 667
all 668
spec 165 617 237
spec 669 226 670
spec 663 302 671
spec 658 226 672
= 617 0
+ 584 226
= 675 0
+ 226 226
= 677 0
+ 226 225
s 679
= 680 167
= 679 0
s 414
= 683 167
refl 683
law 685
subst 684 414 300 487 686
addS 226 57
law 688
subst 682 683 301 687 689
refl 680
law 691
subst 681 679 301 690 692
addS 226 225
law 694
subst 678 680 302 693 695
+ 226 0
= 675 697
imp 654 698
imp 585 699
= 675 11
imp 654 701
imp 593 702
all 703
+ 584 20
= 705 11
imp 158 706
imp 593 707
all 708
all 709
spec 165 584 237
spec 710 226 711
spec 704 226 712
spec 700 226 713
spec 59 226 237
mp 585 714 715
refl 226
law 717
mp 652 716 718
subst 676 677 302 696 719
mulS 226 57
law 721
subst 674 675 302 720 722
mp 653 673 723
mp 652 724 718
subst 619 620 314 651 725
mulS 226 225
law 727
subst 616 618 314 726 728
mp 587 615 729
mp 585 730 715
mp 527 583 731
= 243 524
= 521 293
imp 500 734
imp 652 735
= 226 8
= 259 0
* 226 259
= 739 65
imp 738 740
imp 737 741
all 742
= 239 65
imp 158 744
imp 737 745
all 746
all 747
spec 185 226 237
spec 748 243 749
spec 743 226 750
spec 736 524 751
mp 652 752 718
+ 57 242
+ 57 239
= 755 0
+ 54 323
+ 242 1
+ 54 758
+ 757 759
+ 323 758
= 761 523
+ 1 1
= 763 1
+ 239 1
+ 332 765
= 766 530
+ 54 332
+ 54 765
+ 768 769
= 770 533
imp 767 771
imp 764 772
+ 258 1
+ 346 774
= 775 8
+ 54 346
+ 54 774
+ 777 778
= 779 543
imp 776 780
imp 764 781
all 782
= 763 20
+ 505 1
+ 361 785
= 786 8
+ 54 361
+ 54 785
+ 788 789
= 790 195
imp 787 791
imp 784 792
all 793
all 794
* 1 187
+ 796 57
+ 797 100
= 798 8
+ 54 797
+ 800 440
= 801 195
imp 799 802
imp 784 803
all 804
all 805
all 806
+ 385 440
= 808 195
imp 209 809
imp 784 810
all 811
all 812
all 813
all 814
spec 404 1 405
spec 815 323 816
spec 807 758 817
spec 795 1 818
spec 783 523 819
spec 773 0 820
spec 3 1 237
mp 764 821 822
+ 57 1
= 824 57
+ 293 1
+ 420 826
= 827 588
imp 825 828
imp 329 829
= 824 8
= 827 352
imp 831 832
imp 329 833
all 834
= 827 195
imp 831 836
imp 357 837
all 838
all 839
+ 57 100
= 841 8
+ 420 377
= 843 195
imp 842 844
imp 357 845
all 846
all 847
all 848
spec 393 57 406
spec 849 1 850
spec 840 226 851
spec 835 57 852
spec 830 8 853
mp 329 854 412
spec 3 57 237
mp 825 855 856
mp 762 823 857
= 242 759
= 57 757
+ 322 332
= 57 861
= 239 0
+ 861 0
= 755 864
imp 863 865
imp 862 866
= 57 8
= 258 0
+ 57 258
= 870 11
imp 869 871
imp 868 872
all 873
+ 57 20
= 875 11
imp 158 876
imp 868 877
all 878
all 879
spec 165 57 237
spec 880 242 881
spec 874 757 882
spec 867 759 883
= 57 323
= 57 0
+ 322 0
= 57 887
imp 886 888
spec 177 0 237
spec 176 57 890
spec 889 323 891
= 57 57
= 57 173
imp 886 894
+ 345 0
= 8 896
imp 171 897
all 898
spec 177 8 237
spec 899 57 900
spec 895 57 901
refl 57
law 903
mp 893 902 904
mp 885 892 905
mp 860 884 906
* 57 8
+ 908 1
+ 54 909
* 226 910
* 226 909
= 912 758
* 57 20
+ 914 1
* 226 915
= 916 765
+ 54 915
* 226 918
= 919 769
imp 917 920
imp 529 921
* 57 100
+ 923 1
* 226 924
= 925 8
+ 54 924
* 226 927
= 928 543
imp 926 929
imp 529 930
all 931
* 57 119
+ 933 1
* 226 934
= 935 8
+ 54 934
* 226 937
= 938 195
imp 936 939
imp 548 940
all 941
all 942
spec 566 909 577
spec 943 1 944
spec 932 758 945
spec 922 0 946
mp 529 947 582
+ 61 1
* 226 949
= 950 826
imp 529 951
imp 585 952
= 528 8
= 950 352
imp 954 955
imp 585 956
all 957
= 584 20
= 950 195
imp 954 960
imp 959 961
all 962
all 963
+ 61 100
* 226 965
= 966 195
imp 559 967
imp 959 968
all 969
all 970
all 971
spec 575 57 576
spec 972 1 973
spec 964 226 974
spec 958 1 975
spec 953 8 976
mp 585 977 715
mp 529 978 582
mp 913 948 979
= 8 910
= 239 293
imp 158 982
imp 652 983
= 100 0
= 258 65
imp 985 986
imp 737 987
all 988
spec 748 8 749
spec 989 226 990
spec 984 910 991
mp 652 992 718
+ 322 915
= 0 994
= 994 0
+ 1 8
spec 6 8 237
+ 1 909
+ 1 915
= 1000 5
= 915 0
+ 8 1
add0 8
law 1004
= 915 2
spec 62 8 237
refl 909
law 1008
subst 1006 908 8 1007 1009
subst 1002 1003 8 1005 1010
refl 999
law 1012
subst 1001 909 8 1011 1013
+ 0 915
= 994 1015
spec 55 0 237
refl 910
law 1018
subst 1016 54 1 1017 1019
subst 996 999 997 1014 1020
subst 996 997 8 998 1021
subst 995 910 8 1022 1019
mp 981 993 1023
subst 863 911 759 980 1024
mp 859 907 1025
subst 756 760 524 858 1026
spec 169 242 237
subst 500 754 524 1027 1028
mp 733 753 1029
subst 522 525 321 732 1030
* 240 0
* 0 240
= 1032 1033
spec 72 243 237
spec 1034 226 1035
subst 519 520 321 1031 1036
mp 491 518 1037
+ 57 293
= 754 0
+ 322 1
+ 293 1041
+ 757 1042
+ 323 1041
= 1044 323
+ 172 1
+ 332 1046
= 1047 332
+ 293 1046
+ 768 1049
= 1050 337
imp 1048 1051
imp 329 1052
+ 345 1
+ 346 1054
= 1055 8
+ 293 1054
+ 777 1057
= 1058 352
imp 1056 1059
imp 329 1060
all 1061
+ 360 1
+ 361 1063
= 1064 8
+ 293 1063
+ 788 1066
= 1067 195
imp 1065 1068
imp 357 1069
all 1070
all 1071
+ 800 377
= 1073 195
imp 799 1074
imp 357 1075
all 1076
all 1077
all 1078
spec 393 323 406
spec 1079 1041 1080
spec 1072 226 1081
spec 1062 323 1082
spec 1053 0 1083
mp 329 1084 412
+ 54 1
+ 420 1086
= 1087 420
imp 825 1088
imp 764 1089
= 1087 543
imp 831 1091
imp 764 1092
all 1093
= 1087 195
imp 831 1095
imp 784 1096
all 1097
all 1098
+ 420 440
= 1100 195
imp 842 1101
imp 784 1102
all 1103
all 1104
all 1105
spec 815 57 816
spec 1106 1 1107
spec 1099 1 1108
spec 1094 57 1109
spec 1090 8 1110
mp 764 1111 822
mp 825 1112 856
mp 1045 1085 1113
= 293 1042
= 242 0
= 754 864
imp 1116 1117
imp 862 1118
= 755 11
imp 863 1120
imp 868 1121
all 1122
spec 880 293 881
spec 1123 757 1124
spec 1119 1042 1125
mp 860 1126 906
+ 61 1041
* 226 1128
* 226 1041
= 1130 1041
* 226 1046
= 1132 1046
+ 61 1046
* 226 1134
= 1135 1049
imp 1133 1136
imp 585 1137
* 226 1054
= 1139 8
+ 61 1054
* 226 1141
= 1142 352
imp 1140 1143
imp 585 1144
all 1145
* 226 1063
= 1147 8
+ 61 1063
* 226 1149
= 1150 195
imp 1148 1151
imp 959 1152
all 1153
all 1154
spec 972 1041 973
spec 1155 226 1156
spec 1146 1041 1157
spec 1138 0 1158
mp 585 1159 715
* 226 1086
= 1161 1086
imp 529 1162
imp 529 1163
= 1161 543
imp 954 1165
imp 529 1166
all 1167
= 1161 195
imp 954 1169
imp 548 1170
all 1171
all 1172
spec 566 1 577
spec 1173 1 1174
spec 1168 1 1175
spec 1164 8 1176
mp 529 1177 582
mp 529 1178 582
mp 1131 1160 1179
= 0 1128
= 242 293
imp 171 1182
imp 652 1183
spec 748 0 749
spec 747 226 1185
spec 1184 1128 1186
mp 652 1187 718
+ 908 1046
= 0 1189
= 1189 0
add0 0
law 1192
+ 0 1041
+ 8 1046
= 1195 11
= 1046 0
add0 1
law 1198
= 1046 2
spec 55 8 237
refl 1041
law 1202
subst 1200 322 1 1201 1203
subst 1197 763 1 1199 1204
refl 1194
law 1206
subst 1196 1041 1 1205 1207
+ 0 1046
= 1189 1209
spec 62 0 237
refl 1128
law 1212
subst 1210 61 0 1211 1213
subst 1191 1194 2 1208 1214
subst 1191 2 0 1193 1215
subst 1190 1128 0 1216 1213
mp 1181 1188 1217
subst 1116 1129 1042 1180 1218
mp 1115 1127 1219
subst 1040 1043 324 1114 1220
spec 169 293 237
subst 494 1039 324 1221 1222
mp 490 1038 1223
subst 319 325 317 489 1224
refl 295
law 1226
subst 318 295 317 1225 1227
+ 908 57
+ 293 1229
+ 305 226
+ 54 1231
+ 1230 1232
+ 1229 1231
= 1234 316
= 478 226
+ 914 57
+ 310 226
+ 1237 1238
= 1239 334
+ 293 1237
+ 54 1238
+ 1241 1242
= 1243 339
imp 1240 1244
imp 1236 1245
+ 923 57
* 304 100
+ 1248 226
+ 1247 1249
= 1250 8
+ 293 1247
+ 54 1249
+ 1252 1253
= 1254 352
imp 1251 1255
imp 1236 1256
all 1257
= 478 20
+ 933 57
* 304 119
+ 1261 226
+ 1260 1262
= 1263 8
+ 293 1260
+ 54 1262
+ 1265 1266
= 1267 195
imp 1264 1268
imp 1259 1269
all 1270
all 1271
* 57 187
+ 1273 57
+ 1274 100
= 1275 8
+ 293 1274
+ 1277 440
= 1278 195
imp 1276 1279
imp 1259 1280
all 1281
all 1282
all 1283
+ 293 119
+ 1285 440
= 1286 195
imp 209 1287
imp 1259 1288
all 1289
all 1290
all 1291
all 1292
+ 226 187
= 1294 20
+ 1285 213
= 1296 195
imp 209 1297
imp 1295 1298
all 1299
all 1300
all 1301
all 1302
all 1303
spec 223 226 237
spec 1304 1 1305
spec 1293 1229 1306
spec 1284 1231 1307
spec 1272 226 1308
spec 1258 316 1309
spec 1246 0 1310
mp 1236 1311 481
+ 57 226
= 1313 300
+ 57 304
= 1315 314
+ 61 57
* 304 0
+ 1318 226
+ 1317 1319
= 1320 422
imp 1314 1321
imp 1316 1322
= 1313 8
= 1320 427
imp 1324 1325
imp 1316 1326
all 1327
= 1315 20
= 1320 195
imp 1324 1330
imp 1329 1331
all 1332
all 1333
+ 1318 100
+ 1317 1335
= 1336 195
imp 842 1337
imp 1329 1338
all 1339
all 1340
all 1341
+ 61 119
+ 1343 1335
= 1344 195
imp 209 1345
imp 1329 1346
all 1347
all 1348
all 1349
all 1350
+ 57 187
= 1352 20
+ 1343 213
= 1354 195
imp 209 1355
imp 1353 1356
all 1357
all 1358
all 1359
all 1360
all 1361
spec 223 57 237
spec 1362 304 1363
spec 1351 57 1364
spec 1342 226 1365
spec 1334 314 1366
spec 1328 300 1367
spec 1323 8 1368
= 1315 0
+ 304 57
= 1371 0
+ 304 1
s 1373
= 1374 167
spec 3 304 237
refl 1374
law 1377
subst 1375 1373 304 1376 1378
addS 304 1
law 1380
subst 1372 1374 314 1379 1381
+ 0 57
= 168 1383
spec 18 57 237
spec 1384 304 1385
subst 1370 1371 314 1382 1386
mp 1316 1369 1387
= 1313 0
spec 1384 226 1385
subst 1389 414 300 487 1390
mp 1314 1388 1391
mp 1235 1312 1392
= 306 1232
= 296 1230
+ 242 1237
= 229 1396
= 311 0
+ 1396 0
= 312 1399
imp 1398 1400
imp 1397 1401
= 256 8
+ 226 1248
= 1404 0
+ 256 1404
= 1406 11
imp 1405 1407
imp 1403 1408
all 1409
= 279 8
+ 279 20
= 1412 11
imp 158 1413
imp 1411 1414
all 1415
all 1416
spec 165 296 237
spec 1417 306 1418
spec 1410 1230 1419
spec 1402 1232 1420
= 229 0
+ 57 236
+ 57 228
= 1424 0
+ 293 909
+ 757 1426
+ 323 909
= 1428 1229
+ 332 915
= 1430 1237
+ 293 915
+ 768 1432
= 1433 1241
imp 1431 1434
imp 329 1435
+ 346 924
= 1437 8
+ 293 924
+ 777 1439
= 1440 352
imp 1438 1441
imp 329 1442
all 1443
+ 361 934
= 1445 8
+ 293 934
+ 788 1447
= 1448 195
imp 1446 1449
imp 357 1450
all 1451
all 1452
spec 1079 909 1080
spec 1453 226 1454
spec 1444 1229 1455
spec 1436 0 1456
mp 329 1457 412
+ 1 57
= 1459 57
+ 420 949
= 1461 1317
imp 825 1462
imp 1460 1463
+ 61 8
= 1461 1465
imp 831 1466
imp 1460 1467
all 1468
= 1459 20
= 1461 195
imp 831 1471
imp 1470 1472
all 1473
all 1474
+ 420 965
= 1476 195
imp 842 1477
imp 1470 1478
all 1479
all 1480
all 1481
+ 385 965
= 1483 195
imp 209 1484
imp 1470 1485
all 1486
all 1487
all 1488
all 1489
spec 404 57 405
spec 1490 57 1491
spec 1482 1 1492
spec 1475 57 1493
spec 1469 57 1494
spec 1464 8 1495
spec 6 57 237
mp 1460 1496 1497
mp 825 1498 856
mp 1429 1458 1499
= 236 1426
= 228 0
= 1424 864
imp 1502 1503
imp 862 1504
= 255 0
+ 57 255
= 1507 11
imp 1506 1508
imp 868 1509
all 1510
spec 880 236 881
spec 1511 757 1512
spec 1505 1426 1513
mp 860 1514 906
+ 1042 910
+ 1041 909
= 1517 909
+ 1046 915
= 1519 915
+ 1049 918
= 1521 1432
imp 1520 1522
imp 1236 1523
+ 1054 924
= 1525 8
+ 1057 927
= 1527 352
imp 1526 1528
imp 1236 1529
all 1530
+ 1063 934
= 1532 8
+ 1066 937
= 1534 195
imp 1533 1535
imp 1259 1536
all 1537
all 1538
+ 796 1
+ 1540 100
= 1541 8
+ 293 1540
+ 1543 440
= 1544 195
imp 1542 1545
imp 1259 1546
all 1547
all 1548
all 1549
spec 1293 1041 1306
spec 1550 909 1551
spec 1539 226 1552
spec 1531 909 1553
spec 1524 0 1554
mp 1236 1555 481
+ 1086 949
= 1557 949
imp 764 1558
imp 1460 1559
= 763 8
= 1557 1465
imp 1561 1562
imp 1460 1563
all 1564
= 1557 195
imp 1561 1566
imp 1470 1567
all 1568
all 1569
+ 1 100
= 1571 8
+ 1086 965
= 1573 195
imp 1572 1574
imp 1470 1575
all 1576
all 1577
all 1578
spec 1490 1 1491
spec 1579 1 1580
spec 1570 57 1581
spec 1565 1 1582
spec 1560 8 1583
mp 1460 1584 1497
mp 764 1585 822
mp 1518 1556 1586
= 235 1042
+ 242 1046
= 227 1589
+ 1589 0
= 228 1591
imp 158 1592
imp 1590 1593
= 254 8
= 255 11
imp 985 1596
imp 1595 1597
all 1598
= 277 8
+ 277 20
= 1601 11
imp 158 1602
imp 1600 1603
all 1604
all 1605
spec 165 235 237
spec 1606 8 1607
spec 1599 1042 1608
spec 1594 910 1609
= 227 0
spec 72 0 237
spec 71 226 1612
subst 1611 293 1042 1219 1613
mp 1588 1610 1614
mp 981 1615 1023
subst 1502 1516 1426 1587 1616
mp 1501 1515 1617
subst 1425 1427 1230 1500 1618
spec 169 236 237
subst 1422 1423 1230 1619 1620
mp 1395 1421 1621
+ 322 226
+ 54 1623
+ 305 1
+ 54 1625
+ 1624 1626
+ 1623 1625
= 1628 1231
+ 172 226
+ 310 1
+ 1630 1631
= 1632 1238
+ 54 1630
+ 54 1631
+ 1634 1635
= 1636 1242
imp 1633 1637
imp 764 1638
+ 345 226
+ 1248 1
+ 1640 1641
= 1642 8
+ 54 1640
+ 54 1641
+ 1644 1645
= 1646 543
imp 1643 1647
imp 764 1648
all 1649
+ 360 226
+ 1261 1
+ 1651 1652
= 1653 8
+ 54 1651
+ 54 1652
+ 1655 1656
= 1657 195
imp 1654 1658
imp 784 1659
all 1660
all 1661
+ 796 226
+ 1663 100
= 1664 8
+ 54 1663
+ 1666 440
= 1667 195
imp 1665 1668
imp 784 1669
all 1670
all 1671
all 1672
spec 815 1623 816
spec 1673 1625 1674
spec 1662 1 1675
spec 1650 1231 1676
spec 1639 0 1677
mp 764 1678 822
+ 1 304
= 1680 304
+ 54 226
+ 1318 1
+ 1682 1683
= 1684 1319
imp 1236 1685
imp 1681 1686
= 478 8
+ 1318 8
= 1684 1689
imp 1688 1690
imp 1681 1691
all 1692
= 1680 20
= 1684 195
imp 1688 1695
imp 1694 1696
all 1697
all 1698
+ 1682 1335
= 1700 195
imp 439 1701
imp 1694 1702
all 1703
all 1704
all 1705
+ 385 1335
= 1707 195
imp 209 1708
imp 1694 1709
all 1710
all 1711
all 1712
all 1713
spec 404 304 405
spec 1714 226 1715
spec 1706 1 1716
spec 1699 304 1717
spec 1693 226 1718
spec 1687 8 1719
spec 6 304 237
mp 1681 1720 1721
mp 1236 1722 481
mp 1629 1679 1723
= 305 1626
= 226 1624
+ 322 1630
= 226 1727
= 310 0
+ 1727 0
= 311 1730
imp 1729 1731
imp 1728 1732
= 1248 0
= 1404 11
imp 1734 1735
imp 737 1736
all 1737
+ 226 20
= 1739 11
imp 158 1740
imp 737 1741
all 1742
all 1743
spec 165 226 237
spec 1744 305 1745
spec 1738 1624 1746
spec 1733 1626 1747
= 226 1623
= 226 887
imp 654 1750
spec 176 226 890
spec 1751 1623 1752
= 226 173
imp 654 1754
spec 899 226 900
spec 1755 226 1756
mp 652 1757 718
mp 1749 1753 1758
mp 1726 1748 1759
* 304 910
* 304 909
= 1762 1625
* 304 1
= 1764 1
* 304 915
= 1766 1631
* 304 918
= 1768 1635
imp 1767 1769
imp 1765 1770
* 304 924
= 1772 8
* 304 927
= 1774 543
imp 1773 1775
imp 1765 1776
all 1777
= 1764 20
* 304 934
= 1780 8
* 304 937
= 1782 195
imp 1781 1783
imp 1779 1784
all 1785
all 1786
= 1248 8
* 304 440
= 1789 195
imp 1788 1790
imp 1779 1791
all 1792
all 1793
all 1794
= 1261 20
* 304 193
= 1797 195
imp 1788 1798
imp 1796 1799
all 1800
all 1801
all 1802
all 1803
spec 203 304 237
spec 1804 1 1805
spec 1795 909 1806
spec 1787 1 1807
spec 1778 1625 1808
spec 1771 0 1809
spec 52 304 237
mp 1765 1810 1811
* 304 57
= 1813 304
* 304 949
= 1815 1683
imp 1765 1816
imp 1814 1817
= 1764 8
= 1815 1689
imp 1819 1820
imp 1814 1821
all 1822
= 1813 20
= 1815 195
imp 1819 1825
imp 1824 1826
all 1827
all 1828
* 304 965
= 1830 195
imp 1788 1831
imp 1824 1832
all 1833
all 1834
all 1835
spec 1804 57 1805
spec 1836 1 1837
spec 1829 304 1838
spec 1823 1 1839
spec 1818 8 1840
spec 59 304 237
mp 1814 1841 1842
mp 1765 1843 1811
mp 1763 1812 1844
= 304 304
= 310 1318
imp 158 1847
imp 1846 1848
= 304 8
= 1248 65
imp 985 1851
imp 1850 1852
all 1853
= 310 65
imp 158 1855
imp 1850 1856
all 1857
all 1858
spec 185 304 237
spec 1859 8 1860
spec 1854 304 1861
spec 1849 910 1862
refl 304
law 1864
mp 1846 1863 1865
mp 981 1866 1023
subst 1729 1761 1626 1845 1867
mp 1725 1760 1868
subst 1398 1627 1232 1724 1869
mp 1394 1622 1870
subst 313 1233 317 1393 1871
subst 313 317 295 1228 1872
mp 308 309 1873
intro 1874
mp 253 299 1875
+ 243 0
= 1877 20
imp 1878 95
all 1879
imp 1880 95
+ 241 0
= 1882 227
imp 1883 95
all 1884
imp 1885 95
+ 260 0
= 1887 254
imp 1888 95
all 1889
imp 1890 95
+ 240 0
= 1892 8
imp 1893 95
all 1894
imp 1895 95
+ 254 8
= 266 1897
imp 1898 95
all 1899
imp 1900 95
imp 1896 1901
imp 1891 1902
+ 507 0
= 1904 277
imp 1905 95
all 1906
imp 1907 95
+ 509 0
+ 277 8
= 1909 1910
imp 1911 95
all 1912
imp 1913 95
imp 109 1914
imp 1908 1915
all 1916
* 226 187
s 1918
* 1919 226
+ 1920 0
= 1921 100
imp 1922 95
all 1923
imp 1924 95
+ 1920 20
+ 1926 0
= 1927 127
imp 1928 95
all 1929
imp 1930 95
imp 109 1931
imp 1925 1932
all 1933
all 1934
spec 136 292 237
spec 1935 235 1936
spec 1917 294 1937
spec 1903 8 1938
= 697 226
imp 1940 95
all 1941
imp 1942 95
+ 259 0
= 1944 20
imp 1945 95
all 1946
imp 1947 95
= 697 8
imp 1949 95
all 1950
imp 1951 95
= 1887 75
imp 1953 95
all 1954
imp 1955 95
imp 1952 1956
imp 1948 1957
+ 506 0
= 1959 100
imp 1960 95
all 1961
imp 1962 95
* 506 20
+ 1964 0
= 1965 140
imp 1966 95
all 1967
imp 1968 95
imp 109 1969
imp 1963 1970
all 1971
+ 1919 0
= 1973 100
imp 1974 95
all 1975
imp 1976 95
* 1919 20
+ 1978 0
= 1979 140
imp 1980 95
all 1981
imp 1982 95
imp 109 1983
imp 1977 1984
all 1985
all 1986
spec 149 243 237
spec 1987 0 1988
spec 1972 226 1989
spec 1958 226 1990
mp 1896 1991 237
spec 98 226 237
mp 1943 1992 1993
mp 1886 1939 1994
mp 1881 1995 237
mp 249 1876 1996
mp 234 238 1997
intro 1998
intro 1999
gen 2000
gen 2001
intro 2002
v n7
* 2004 8
+ 2005 187
* 205 8
+ 2007 119
+ 2006 2008
= 2009 0
* 206 0
+ 2011 208
+ 2004 205
* 2013 8
+ 187 119
+ 2014 2015
= 2016 0
+ 76 208
+ 140 2015
+ 140 0
= 2019 2020
refl 2018
law 2022
subst 2021 208 8 237 2023
+ 70 2015
= 2016 2025
refl 2012
law 2027
subst 2026 206 20 237 2028
subst 2017 2018 195 2024 2029
* 0 187
* 0 205
+ 100 119
+ 2032 2033
+ 2031 2034
= 0 2016
+ 2031 2032
+ 2037 2033
* 8 205
* 8 2004
+ 2039 2040
+ 2041 0
+ 2040 0
+ 2039 2043
= 2042 2044
* 20 2004
+ 2046 8
+ 2047 0
+ 2046 11
= 2048 2049
all 2050
spec 26 2031 237
spec 2051 2032 2052
spec 2045 2033 2053
+ 2037 208
+ 2041 2015
= 2056 2042
+ 187 0
+ 0 187
= 2058 2059
spec 18 119 237
spec 2060 100 2061
refl 2055
law 2063
subst 2057 208 2033 2062 2064
+ 0 2015
= 2016 2066
= 2014 0
+ 187 205
* 2069 0
+ 205 2004
* 2071 8
= 2072 0
+ 212 210
+ 2007 2005
= 2075 0
+ 2031 210
+ 2039 2005
+ 2039 0
= 2078 2079
* 2004 0
* 0 2004
= 2081 2082
spec 72 205 237
spec 2083 0 2084
refl 2077
law 2086
subst 2080 210 2032 2085 2087
+ 0 2005
= 2075 2089
= 210 2032
spec 72 187 237
spec 2091 0 2092
refl 2074
law 2094
subst 2090 212 2031 2093 2095
subst 2076 2077 2037 2088 2096
* 2071 0
+ 210 2081
= 2098 2099
+ 2004 8
* 2101 0
+ 2081 65
= 2102 2103
all 2104
spec 86 187 237
spec 2105 205 2106
spec 2100 0 2107
subst 2073 2074 2037 2097 2108
= 2014 70
+ 2004 0
+ 0 2004
= 2111 2112
spec 18 205 237
spec 2113 187 2114
refl 2011
law 2116
subst 2110 206 2069 2115 2117
subst 2068 2070 2037 2109 2118
subst 2067 2011 2037 2119 2028
subst 2017 2055 2038 2065 2120
subst 2017 2038 2035 2054 2121
subst 2036 2012 2035 2122 2028
+ 2032 119
+ 2031 100
+ 2124 2125
+ 2040 187
+ 2039 119
+ 2127 2128
= 2129 0
+ 2031 2033
+ 2032 2131
+ 2040 2079
= 2133 2044
v n8
* 20 2135
+ 2136 11
+ 2136 0
+ 8 2138
= 2137 2139
all 2140
spec 37 2032 237
spec 2141 2031 2142
spec 2134 2033 2143
+ 119 2125
+ 2032 2145
+ 187 2128
+ 2040 2147
= 2148 2043
= 2147 0
+ 2031 208
+ 2039 2015
= 2152 2079
refl 2151
law 2154
subst 2153 208 2033 2062 2155
+ 187 2079
+ 2039 2058
= 2157 2158
+ 205 11
+ 205 0
+ 8 2161
= 2160 2162
all 2163
spec 37 119 237
spec 2164 2031 2165
spec 2159 100 2166
subst 2150 2151 2131 2156 2167
refl 2146
law 2169
subst 2149 2145 2131 2168 2170
+ 2127 0
+ 2040 2058
= 2172 2173
+ 2136 8
+ 2175 0
= 2176 2137
all 2177
spec 26 2032 237
spec 2178 119 2179
spec 2174 2125 2180
subst 2130 2146 2132 2171 2181
subst 2130 2132 2035 2144 2182
+ 2124 213
+ 2127 2008
= 2185 2172
+ 0 119
= 2008 2187
refl 213
law 2189
subst 2188 212 2031 2093 2190
refl 2184
law 2192
subst 2186 213 2125 2191 2193
+ 0 2008
= 2009 2195
= 2006 2059
refl 211
law 2198
subst 2197 210 2032 2085 2199
refl 214
law 2201
subst 2196 211 2124 2200 2202
subst 2010 2184 2126 2194 2203
subst 2010 2126 2035 2183 2204
subst 2010 2035 2012 2123 2205
subst 2010 2012 195 2030 2206
intro 2207
intro 2208
gen 2209
gen 2210
gen 2211
gen 2212
gen 2213
gen 2214
gen 2215
mp 224 2003 2216
intro 2217
* 187 8
+ 2219 119
* 205 2220
= 2221 0
* 188 0
+ 2223 190
* 205 187
* 2225 8
* 205 119
+ 2226 2227
= 2228 0
+ 76 190
+ 140 2227
= 2231 2020
refl 2230
law 2233
subst 2232 190 8 237 2234
+ 70 2227
= 2228 2236
refl 2224
law 2238
subst 2237 188 20 237 2239
subst 2229 2230 195 2235 2240
* 119 187
* 0 2242
* 100 187
+ 2243 2244
= 0 2228
+ 2243 190
* 187 205
* 8 2248
+ 2249 2227
+ 2249 0
= 2250 2251
spec 2091 100 2092
refl 2247
law 2254
subst 2252 190 2244 2253 2255
+ 0 2227
= 2228 2257
= 2226 0
* 2242 0
* 2248 8
= 2261 0
* 119 2031
* 187 2039
= 2264 0
* 0 119
* 2266 187
* 8 187
* 2268 0
* 8 212
= 2269 2270
spec 92 0 237
spec 91 119 2272
spec 2271 187 2273
* 192 187
* 2219 205
= 2276 2032
= 212 2031
spec 72 119 237
spec 2278 0 2279
refl 2275
law 2281
subst 2277 192 2266 2280 2282
= 0 2276
* 2219 0
* 187 65
= 2285 2286
* 2007 0
* 205 65
= 2288 2289
all 2290
spec 92 119 237
spec 2291 0 2292
spec 2287 187 2293
subst 2284 2275 2263 2294 2282
subst 2265 2275 2267 2283 2295
subst 2265 2267 2243 2274 2296
* 119 212
* 187 2007
= 2299 212
refl 2298
law 2301
subst 2300 212 2031 2093 2302
* 2248 0
* 187 210
= 2304 2305
spec 2291 187 2292
spec 2306 0 2307
subst 2262 2298 2263 2303 2308
subst 2262 2263 2243 2297 2309
= 2226 70
spec 2091 119 2092
refl 2223
law 2313
subst 2311 188 2242 2312 2314
subst 2259 2260 2243 2310 2315
subst 2258 2223 2243 2316 2239
subst 2229 2247 2245 2256 2317
subst 2246 2224 2245 2318 2239
+ 2266 100
* 187 2320
+ 2268 119
* 205 2322
= 2323 0
* 187 2266
+ 2325 190
* 205 2268
+ 2327 2227
= 2328 0
= 2328 2257
= 2327 0
* 0 188
* 8 2225
= 2333 65
refl 2332
law 2335
subst 2334 188 2242 2312 2336
* 2031 119
* 2039 0
* 8 210
= 2339 2340
spec 91 187 2272
spec 2341 119 2342
* 212 119
* 2007 187
= 2345 2031
refl 2344
law 2347
subst 2346 212 2031 2093 2348
= 0 2345
* 2005 0
* 2004 65
= 2351 2352
all 2353
spec 92 187 237
spec 2354 0 2355
spec 2290 119 2356
subst 2350 2344 2325 2357 2348
subst 2331 2344 2338 2349 2358
subst 2331 2338 2332 2343 2359
subst 2331 2332 2243 2337 2360
refl 2326
law 2362
subst 2330 2325 2243 2361 2363
subst 2329 2247 2245 2256 2364
+ 2268 0
* 205 2366
+ 2327 210
= 2367 2368
* 2004 11
+ 2005 2081
= 2370 2371
all 2372
spec 80 187 237
spec 2373 2266 2374
spec 2369 100 2375
subst 2324 2326 2245 2365 2376
= 2221 210
= 2220 2187
refl 193
law 2380
subst 2379 192 2266 2280 2381
refl 194
law 2383
subst 2378 193 2320 2382 2384
subst 2222 2321 2245 2377 2385
subst 2222 2245 2224 2319 2386
subst 2222 2224 195 2241 2387
intro 2388
intro 2389
gen 2390
gen 2391
gen 2392
gen 2393
gen 2394
gen 2395
mp 204 2218 2396
intro 2397
* 119 100
= 2399 0
* 8 20
* 20 100
= 2402 76
refl 2401
law 2404
subst 2403 20 0 237 2405
* 0 100
= 2399 2407
refl 179
law 2409
subst 2408 100 8 237 2410
subst 2400 2401 65 2406 2411
intro 2412
intro 2413
gen 2414
gen 2415
gen 2416
gen 2417
mp 186 2398 2418
intro 2419
+ 345 8
= 0 2421
= 2421 0
spec 6 0 237
= 2421 16
spec 55 20 237
refl 173
law 2427
subst 2425 172 1 2426 2428
subst 2423 5 0 2424 2429
subst 2422 173 0 2430 2428
subst 158 0 173 2431 237
intro 2432
gen 2433
gen 2434
gen 2435
mp 178 2420 2436
intro 2437
= 9 0
spec 18 0 237
spec 17 57 2440
+ 8 57
= 0 2442
= 2442 0
s 2
s 1003
= 2446 167
refl 2445
law 2448
subst 2447 2 0 1193 2449
addS 0 1
law 2451
subst 2444 2445 167 2450 2452
refl 1383
law 2454
subst 2443 1383 167 2453 2455
subst 2439 1383 168 2441 2456
gen 2457
mp 170 2438 2458
intro 2459
= 208 0
+ 8 20
+ 20 100
= 2463 28
refl 2462
law 2465
subst 2464 20 0 237 2466
+ 0 100
= 208 2468
refl 159
law 2470
subst 2469 100 8 237 2471
subst 2461 2462 11 2467 2472
intro 2473
intro 2474
gen 2475
gen 2476
gen 2477
gen 2478
mp 166 2460 2479
intro 2480
= 167 1
nz 0
law 2483
+ 8 167
= 2485 1003
+ 0 9
= 2487 2
= 9 1
imp 2488 2489
s 20
+ 0 2491
= 2492 16
= 2491 8
imp 2493 2494
all 2495
spec 49 167 237
spec 2496 1 2497
spec 2490 8 2498
+ 20 9
= 2500 0
+ 2491 8
= 2502 0
+ 20 1
= 0 2504
refl 1003
law 2506
subst 2505 1003 8 1005 2507
subst 2503 8 1003 2508 237
+ 57 16
= 0 2502
+ 57 8
+ 2512 0
+ 875 8
= 2514 0
+ 57 11
+ 57 21
= 2517 168
= 28 45
spec 18 8 237
spec 2519 0 2520
refl 2516
law 2522
subst 2518 11 16 2521 2523
+ 875 0
+ 57 28
= 2525 2526
= 2513 2516
all 2528
spec 26 57 237
spec 2529 8 2530
spec 2527 0 2531
subst 2515 2516 2510 2524 2532
= 2502 16
= 2491 0
spec 2519 57 2520
+ 20 57
= 0 2537
= 2537 0
s 2504
= 2540 167
refl 2446
law 2542
subst 2541 1003 8 1005 2543
addS 8 1
law 2545
subst 2539 2446 9 2544 2546
refl 2442
law 2548
subst 2538 2442 9 2547 2549
subst 2535 2442 2512 2536 2550
refl 10
law 2552
subst 2534 9 2512 2551 2553
subst 2503 2513 2510 2533 2554
subst 2511 10 2510 2555 2553
+ 8 168
+ 20 2512
= 2558 0
+ 20 168
= 2560 2526
+ 100 11
+ 8 101
= 2562 2563
all 2564
spec 37 8 237
spec 2565 57 2566
spec 2561 0 2567
subst 2559 2516 2510 2524 2568
= 2500 28
refl 2485
law 2571
subst 2570 167 168 2457 2572
subst 2501 2557 2510 2569 2573
subst 2501 2510 10 2556 2574
subst 2501 10 1003 2509 2575
mp 2486 2499 2576
mp 2482 2484 2577
mp 95 237 2578
intro 2579
gen 2580
mp 153 237 2581
intro 2582
dne 2583
intro 2584
gen 2585
mp 156 2481 2586
intro 2587
+ 190 0
= 2589 138
imp 2590 95
all 2591
imp 2592 95
+ 2227 0
= 2594 190
imp 2595 95
all 2596
imp 2597 95
* 8 100
+ 2599 192
+ 190 2600
= 2601 138
spec 2596 2600 237
* 20 119
+ 2604 70
+ 2227 2605
= 2606 2407
+ 187 8
= 0 187
+ 205 20
= 0 2610
refl 2608
law 2612
subst 2611 2608 119 237 2613
refl 119
law 2615
subst 2609 119 2608 2614 2616
* 2610 8
+ 2604 2618
+ 2227 2619
* 2610 0
= 2620 2621
= 0 100
+ 119 8
= 0 2624
refl 101
law 2626
subst 2625 101 20 237 2627
refl 20
law 2629
subst 2623 20 101 2628 2630
= 2620 0
+ 2599 2244
+ 2031 2633
+ 70 2634
* 2608 101
* 2610 2624
= 0 2637
= 2637 0
+ 8 187
* 2640 2468
+ 20 205
+ 8 119
* 2642 2643
= 2644 0
+ 70 2599
+ 2031 2244
+ 2646 2647
+ 2401 2604
* 119 205
+ 2039 2650
+ 2649 2651
= 2652 0
+ 2599 2647
+ 70 2654
+ 2604 2651
+ 2401 2656
+ 2401 0
= 2657 2658
+ 2604 2079
+ 2604 0
+ 2039 2661
= 2660 2662
+ 2244 11
+ 2244 0
+ 8 2665
= 2664 2666
all 2667
spec 37 2599 237
spec 2668 2031 2669
spec 2663 2244 2670
refl 2655
law 2672
subst 2659 2654 2634 2671 2673
+ 2649 0
+ 2401 2661
= 2675 2676
+ 2402 8
+ 2678 0
+ 2402 11
= 2679 2680
all 2681
spec 26 70 237
spec 2682 2599 2683
spec 2677 2647 2684
subst 2653 2655 2635 2674 2685
* 8 2468
* 187 2468
+ 2687 2688
* 20 2643
* 205 2643
+ 2690 2691
= 2692 0
+ 2646 2688
+ 2649 2691
= 2695 2675
= 2691 0
+ 212 190
+ 2007 2227
= 2699 0
+ 2031 190
+ 2039 2227
= 2702 2079
refl 2701
law 2704
subst 2703 190 2244 2253 2705
= 2699 2257
refl 2698
law 2708
subst 2707 212 2031 2093 2709
subst 2700 2701 2647 2706 2710
* 205 11
+ 2007 210
= 2712 2713
spec 2373 0 2374
spec 2714 100 2715
subst 2697 2698 2647 2711 2716
refl 2694
law 2718
subst 2696 2688 2647 2717 2719
+ 0 2691
= 2692 2721
= 2690 0
+ 65 2599
+ 75 2604
+ 0 2604
= 2725 2726
* 0 20
= 76 2728
spec 72 8 237
spec 2729 0 2730
refl 2724
law 2732
subst 2727 65 70 2731 2733
* 100 11
* 100 0
+ 140 2736
= 2735 2737
all 2738
spec 80 8 237
spec 2739 0 2740
spec 78 100 2741
subst 2723 2724 2646 2734 2742
refl 2689
law 2744
subst 2722 2687 2646 2743 2745
subst 2693 2694 2648 2720 2746
* 2642 0
+ 76 210
= 2748 2749
* 127 0
+ 2736 65
= 2751 2752
all 2753
spec 86 8 237
spec 2754 187 2755
spec 2750 2468 2756
subst 2645 2689 2648 2747 2757
subst 2645 2648 2635 2686 2758
* 2640 101
* 2642 2624
= 2761 2748
= 120 2187
spec 18 100 237
spec 2763 0 2764
refl 2760
law 2766
subst 2762 101 2468 2765 2767
* 0 2624
= 2637 2769
+ 0 205
= 2161 2771
spec 18 187 237
spec 2772 8 2773
refl 2636
law 2775
subst 2770 2608 2640 2774 2776
subst 2639 2760 2641 2768 2777
subst 2639 2641 2635 2759 2778
subst 2638 2636 2635 2779 2776
+ 2031 2599
+ 70 2781
+ 2244 2782
+ 2039 2604
+ 2401 2784
+ 2650 2785
= 2786 0
+ 2244 2781
+ 70 2788
+ 2650 2784
+ 2401 2790
= 2791 2658
= 2790 0
+ 2244 2599
+ 2031 2794
+ 2650 2604
+ 2039 2796
= 2797 2079
+ 2650 0
+ 0 2650
= 2799 2800
spec 18 2244 237
spec 2801 2599 2802
refl 2795
law 2804
subst 2798 2794 2633 2803 2805
+ 2650 2079
+ 2039 2799
= 2807 2808
* 187 2004
+ 2810 11
+ 2810 0
+ 8 2812
= 2811 2813
all 2814
spec 37 2244 237
spec 2815 2031 2816
spec 2809 2599 2817
subst 2793 2795 2634 2806 2818
refl 2789
law 2820
subst 2792 2788 2634 2819 2821
+ 2650 2658
+ 2401 2799
= 2823 2824
spec 2815 70 2816
spec 2825 2781 2826
subst 2787 2789 2635 2822 2827
* 2608 0
+ 2599 2829
+ 2244 2830
+ 2650 2619
= 2832 2799
= 2619 0
+ 70 2031
+ 2599 2835
+ 2401 2039
+ 2604 2837
= 2838 0
+ 2599 2031
+ 70 2840
+ 2604 2039
+ 2401 2842
= 2843 2658
= 2661 2726
spec 18 2599 237
spec 2845 2031 2846
refl 2841
law 2848
subst 2844 2840 2781 2847 2849
+ 2604 2658
= 2851 2676
spec 2668 70 2669
spec 2852 2031 2853
subst 2839 2841 2782 2850 2854
= 2619 2661
= 2618 0
* 2640 0
* 2642 8
= 2859 0
+ 65 212
+ 75 2007
= 2862 0
+ 70 212
+ 2401 2007
= 2865 2658
refl 2864
law 2867
subst 2866 212 2031 2093 2868
+ 0 2007
= 2862 2870
refl 2861
law 2872
subst 2871 65 70 2731 2873
subst 2863 2864 2835 2869 2874
spec 2750 0 2756
subst 2860 2861 2835 2875 2876
= 2618 70
refl 2829
law 2879
subst 2878 2608 2640 2774 2880
subst 2857 2858 2835 2877 2881
refl 2830
law 2883
subst 2856 2829 2835 2882 2884
subst 2834 2836 2782 2855 2885
refl 2831
law 2887
subst 2833 2830 2782 2886 2888
+ 0 2619
= 2620 2890
+ 190 2830
refl 2892
law 2893
subst 2891 190 2244 2253 2894
subst 2632 2831 2783 2889 2895
subst 2632 2783 2635 2828 2896
subst 2632 2635 2636 2780 2897
subst 2622 101 20 2631 2898
subst 2607 2608 119 2617 2899
mp 2602 2603 2900
intro 2901
mp 2598 237 2902
intro 2903
gen 2904
mp 104 237 2905
intro 2906
dne 2907
mp 2593 237 2908
intro 2909
gen 2910
mp 123 237 2911
intro 2912
dne 2913
intro 2914
intro 2915
gen 2916
gen 2917
gen 2918
gen 2919
mp 150 2588 2920
intro 2921
+ 187 100
+ 2923 0
= 2924 125
imp 2925 95
all 2926
imp 2927 95
+ 205 119
+ 2929 0
= 2930 2923
imp 2931 95
all 2932
imp 2933 95
+ 2923 11
= 2935 125
spec 2932 11 237
+ 2929 21
= 2938 2468
+ 2610 0
= 2938 2940
= 2938 0
+ 100 187
+ 8 2943
+ 0 2944
+ 2608 101
+ 2610 2624
= 0 2947
= 2947 0
+ 2640 2468
+ 2642 2643
= 2951 0
+ 0 2943
+ 8 2953
spec 2565 0 2566
spec 35 2943 2955
+ 187 2468
+ 8 2957
+ 205 2643
+ 20 2959
= 2960 28
= 2959 0
+ 0 2923
+ 8 2929
= 2964 11
spec 2772 100 2773
refl 2963
law 2967
subst 2965 2923 2943 2966 2968
+ 2004 11
+ 8 2111
= 2970 2971
all 2972
spec 37 187 237
spec 2973 0 2974
spec 2163 100 2975
subst 2962 2963 2953 2969 2976
refl 2958
law 2978
subst 2961 2957 2953 2977 2979
+ 2642 0
+ 20 2161
= 2981 2982
+ 127 0
= 2984 2562
all 2985
spec 26 8 237
spec 2986 187 2987
spec 2983 2468 2988
subst 2952 2958 2954 2980 2989
subst 2952 2954 2945 2956 2990
+ 2640 101
+ 2642 2624
= 2993 2981
refl 2992
law 2995
subst 2994 101 2468 2765 2996
+ 0 2624
= 2947 2998
refl 2946
law 3000
subst 2999 2608 2640 2774 3001
subst 2949 2992 2950 2997 3002
subst 2949 2950 2945 2991 3003
subst 2948 2946 2945 3004 3001
+ 2943 16
+ 119 205
+ 3007 2462
= 3008 0
+ 0 2640
+ 100 3010
+ 8 2642
+ 119 3012
= 3013 0
+ 100 2640
+ 0 3015
+ 119 2642
+ 8 3017
= 3018 11
+ 119 28
+ 20 120
= 3020 3021
+ 187 11
+ 8 2058
= 3023 3024
all 3025
spec 37 100 237
spec 3026 8 3027
spec 3022 187 3028
refl 3016
law 3030
subst 3019 3015 2944 3029 3031
+ 119 11
+ 8 120
= 3033 3034
spec 3026 0 3027
spec 3035 2640 3036
subst 3014 3016 2945 3032 3037
+ 187 16
+ 100 3039
+ 205 2462
+ 119 3041
= 3042 120
= 3041 0
+ 0 2608
+ 8 2610
= 3046 11
refl 3045
law 3048
subst 3047 2608 2640 2774 3049
spec 2163 8 2975
subst 3044 3045 3010 3050 3051
refl 3040
law 3053
subst 3043 3039 3010 3052 3054
+ 3007 0
+ 119 2161
= 3056 3057
+ 2608 0
= 3059 3023
all 3060
spec 26 100 237
spec 3061 187 3062
spec 3058 16 3063
subst 3009 3040 3011 3055 3064
subst 3009 3011 2945 3038 3065
+ 2943 11
+ 3007 21
= 3068 3056
refl 3067
law 3070
subst 3069 11 16 2521 3071
+ 0 21
= 2938 3073
refl 2935
law 3075
subst 3074 2923 2943 2966 3076
subst 2942 3067 3006 3072 3077
subst 2942 3006 2945 3066 3078
subst 2942 2945 2946 3005 3079
subst 2941 101 20 2631 3080
subst 2939 2608 119 2617 3081
mp 2936 2937 3082
intro 3083
mp 2934 237 3084
intro 3085
gen 3086
mp 104 237 3087
intro 3088
dne 3089
mp 2928 237 3090
intro 3091
gen 3092
mp 123 237 3093
intro 3094
dne 3095
intro 3096
intro 3097
gen 3098
gen 3099
gen 3100
gen 3101
mp 137 2922 3102
intro 3103
= 120 20
imp 3105 95
all 3106
imp 3107 95
= 2058 100
imp 3109 95
all 3110
imp 3111 95
= 3033 20
spec 3110 11 237
+ 187 21
= 3115 0
= 3115 16
= 0 119
+ 187 20
= 0 3119
refl 2624
law 3121
subst 3120 2624 100 237 3122
refl 100
law 3124
subst 3118 100 2624 3123 3125
+ 0 2643
+ 2624 0
+ 3119 8
= 0 3129
= 3129 0
+ 2643 0
+ 20 187
+ 3133 8
= 3134 0
+ 8 2187
spec 35 119 2955
+ 20 2608
= 3138 28
spec 2060 0 2061
refl 3034
law 3141
subst 3139 120 2187 3140 3142
+ 3133 0
+ 20 2058
= 3144 3145
spec 2986 119 2987
spec 3146 0 3147
subst 3135 3034 3136 3143 3148
subst 3135 3136 3127 3137 3149
= 3129 16
spec 2060 8 2061
refl 3128
law 3153
subst 3151 2624 2643 3152 3154
subst 3131 3132 3127 3150 3155
subst 3130 3128 3127 3156 3154
+ 119 16
+ 187 2462
= 3159 0
+ 8 3119
= 3161 11
refl 2998
law 3163
subst 3162 2624 2643 3152 3164
spec 2164 0 2165
spec 3025 8 3166
subst 3160 2998 3127 3165 3167
= 3115 2058
refl 3033
law 3170
subst 3169 11 16 2521 3171
subst 3116 3158 3127 3168 3172
subst 3116 3127 3128 3157 3173
subst 3117 2624 100 3126 3174
subst 3116 101 20 2631 3175
mp 3113 3114 3176
intro 3177
mp 3112 237 3178
intro 3179
gen 3180
mp 104 237 3181
intro 3182
dne 3183
mp 3108 237 3184
intro 3185
gen 3186
mp 104 237 3187
intro 3188
dne 3189
intro 3190
intro 3191
gen 3192
gen 3193
gen 3194
mp 118 3104 3195
intro 3196
spec 96 1 237
mp 3 3198 1193
intro 3199
gen 3200
mp 99 3197 3201
intro 3202
* 75 167
* 8 167
* 20 3205
= 3204 3206
imp 90 3207
all 3208
* 65 1
* 8 51
= 3210 3211
ind 90
* 75 1
= 3214 0
= 1 0
* 8 1
* 20 1
= 3218 76
= 0 3217
mul0 0
law 3221
refl 51
law 3223
subst 3220 51 1 3222 3224
refl 3217
law 3226
subst 3219 1 51 3225 3227
= 0 3218
mul0 8
law 3230
subst 3229 3217 1 3231 3227
subst 3216 3217 3211 3228 3232
mul0 65
law 3234
subst 3215 1 3211 3233 3235
mp 3212 3213 3236
* 179 9
= 3238 0
+ 88 75
* 179 8
+ 3241 179
= 3242 0
+ 89 75
* 100 75
+ 3245 179
= 3246 0
+ 65 8
* 20 3248
+ 75 20
* 100 3250
= 3251 2736
* 20 9
= 0 3253
mulS 8 0
law 3255
refl 3205
law 3257
subst 3254 3205 3248 3256 3258
refl 3249
law 3260
subst 3252 3248 3205 3259 3261
= 0 3251
+ 75 0
* 100 3264
+ 3245 2736
= 3265 3266
* 119 11
* 119 8
+ 3269 192
= 3268 3270
all 3271
spec 80 20 237
spec 3272 65 3273
spec 3267 8 3274
subst 3263 3249 3244 3275 3261
subst 3247 3249 3206 3262 3276
+ 0 179
= 3242 3278
refl 3240
law 3280
subst 3279 88 89 237 3281
subst 3243 3244 3206 3277 3282
mulS 75 0
law 3284
subst 3239 3240 3206 3283 3285
intro 3286
gen 3287
mp 3209 3237 3288
gen 3289
gen 3290
mp 93 3203 3291
intro 3292
* 159 8
= 3294 0
* 0 21
* 8 159
= 3297 0
+ 2728 70
+ 2599 2401
= 3300 0
+ 76 70
+ 140 2401
= 3303 2020
spec 71 8 1612
refl 3302
law 3306
subst 3304 70 65 3305 3307
+ 0 2401
= 3300 3309
spec 71 20 1612
refl 3299
law 3312
subst 3310 2728 76 3311 3313
subst 3301 3302 83 3308 3314
* 8 101
+ 2599 65
= 3316 3317
spec 80 0 237
spec 79 20 3319
spec 3318 8 3320
subst 3298 3299 83 3315 3321
* 159 0
* 0 159
= 3323 3324
spec 72 21 237
spec 3325 0 3326
subst 3295 3296 83 3322 3327
gen 3328
gen 3329
gen 3330
mp 87 3293 3331
intro 3332
* 20 2485
* 20 167
+ 75 3335
= 3334 3336
imp 78 3337
all 3338
* 8 2
+ 65 3217
= 3340 3341
ind 78
* 20 1003
= 3344 0
= 75 0
+ 65 1
+ 75 1
= 3348 3264
refl 3347
law 3350
subst 3349 1 3217 3232 3351
= 0 3348
add0 65
law 3354
subst 3353 3347 65 3355 3351
subst 3346 3347 3341 3352 3356
= 3344 76
refl 3340
law 3359
subst 3358 2 0 1193 3360
subst 3345 65 3341 3357 3361
mp 3342 3343 3362
* 100 2500
= 3364 0
* 20 12
s 21
* 100 3367
= 3368 0
+ 74 20
* 100 21
+ 3371 100
= 3372 0
+ 77 20
+ 179 140
+ 3375 100
= 3376 0
+ 76 20
+ 75 3378
+ 140 100
+ 179 3380
+ 179 0
= 3381 3382
* 100 9
= 0 3384
mulS 20 0
law 3386
refl 3335
law 3388
subst 3385 3335 3378 3387 3389
refl 3379
law 3391
subst 3383 3378 3335 3390 3392
+ 3375 0
+ 179 2020
= 3394 3395
+ 2399 8
+ 3397 0
+ 2399 11
= 3398 3399
all 3400
spec 26 75 237
spec 3401 76 3402
spec 3396 20 3403
subst 3377 3379 3336 3393 3404
= 3372 2468
refl 3370
law 3407
subst 3406 74 77 237 3408
subst 3373 3374 3336 3405 3409
mulS 20 11
law 3411
subst 3369 3370 3336 3410 3412
= 3364 2736
addS 8 0
law 3415
refl 3334
law 3417
subst 3414 2485 12 3416 3418
subst 3365 3366 3336 3413 3419
intro 3420
gen 3421
mp 3339 3363 3422
gen 3423
gen 3424
mp 81 3333 3425
intro 3426
* 167 8
= 3205 3428
imp 71 3429
all 3430
= 51 54
ind 71
= 3217 0
= 0 322
refl 54
law 3436
subst 3435 54 1 1017 3437
subst 3434 1 54 3438 3222
mp 3432 3433 3439
= 3253 0
= 3250 0
+ 70 8
* 9 20
= 0 3444
spec 68 0 237
spec 67 8 3446
refl 3428
law 3448
subst 3445 3428 3443 3447 3449
= 3250 45
refl 3248
law 3452
subst 3451 65 70 237 3453
subst 3442 3443 3428 3450 3454
subst 3441 3248 3428 3455 3256
intro 3456
gen 3457
mp 3431 3440 3458
gen 3459
mp 73 3427 3460
intro 3461
* 9 167
+ 3205 167
= 3463 3464
imp 67 3465
all 3466
* 167 1
+ 51 1
= 3468 3469
ind 67
* 9 1
= 3472 0
+ 3217 1
= 0 3474
add0 51
law 3476
refl 3469
law 3478
subst 3475 3469 51 3477 3479
subst 3216 51 3469 3480 3225
mul0 167
law 3482
subst 3473 1 3469 3481 3483
mp 3470 3471 3484
* 2491 9
= 3486 0
+ 64 9
* 2491 8
+ 3489 2491
= 3490 0
+ 66 9
+ 75 8
+ 3493 2491
= 3494 0
+ 66 8
s 3496
+ 3493 20
s 3498
= 3499 0
+ 3248 0
s 3501
+ 3250 8
s 3503
= 3504 0
+ 3248 167
+ 3250 9
= 3507 2487
refl 3506
law 3509
subst 3508 3248 3205 3259 3510
= 0 3507
addS 3248 0
law 3513
subst 3512 3506 3502 3514 3510
subst 3505 3506 3464 3511 3515
= 3499 167
+ 3493 0
+ 3264 8
= 3518 3519
+ 179 8
+ 3521 0
+ 3382 8
= 3522 3523
all 3524
spec 32 65 237
spec 3525 0 3526
spec 3520 8 3527
refl 3497
law 3529
subst 3517 3496 3501 3528 3530
subst 3500 3502 3464 3516 3531
addS 66 8
law 3533
subst 3495 3497 3464 3532 3534
= 3490 2492
refl 3488
law 3537
subst 3536 64 66 237 3538
subst 3491 3492 3464 3535 3539
mulS 9 0
law 3541
subst 3487 3488 3464 3540 3542
intro 3543
gen 3544
mp 3467 3485 3545
gen 3546
mp 69 3462 3547
intro 3548
* 57 167
= 3550 167
imp 62 3551
all 3552
* 57 1
= 3554 1
ind 62
mul0 57
law 3557
mp 3555 3556 3558
* 57 9
= 3560 0
= 1229 0
s 949
s 909
= 3564 0
s 61
s 908
= 3567 167
refl 3566
law 3569
subst 3568 61 0 237 3570
= 3564 167
add0 61
law 3573
refl 3563
law 3575
subst 3572 949 61 3574 3576
subst 3565 3566 167 3571 3577
addS 61 1
law 3579
subst 3562 3563 167 3578 3580
mulS 57 0
law 3582
subst 3561 1317 167 3581 3583
intro 3584
gen 3585
mp 3553 3559 3586
mp 63 3549 3587
intro 3588
* 8 57
= 3590 0
+ 51 0
+ 3217 8
= 3593 0
= 3593 16
refl 3592
law 3596
subst 3595 51 1 3222 3597
subst 3594 5 0 2424 3598
mulS 0 1
law 3600
subst 3591 3592 0 3599 3601
gen 3602
mp 60 3589 3603
intro 3604
* 1 167
= 3606 1
imp 55 3607
all 3608
* 1 1
= 3610 1
ind 55
mul0 1
law 3613
mp 3611 3612 3614
* 1 9
= 3616 0
= 1041 0
add0 54
law 3619
subst 3618 54 1 237 3620
mulS 1 0
law 3622
subst 3617 1086 1 3621 3623
intro 3624
gen 3625
mp 3609 3615 3626
mp 56 3605 3627
intro 3628
gen 3222
mp 53 3629 3630
intro 3631
= 101 28
= 100 20
imp 3633 3634
= 120 11
= 119 8
imp 3636 3637
all 3638
spec 43 20 237
spec 3639 8 3640
spec 3635 0 3641
= 127 0
+ 8 100
= 3644 0
spec 17 8 2440
subst 3645 16 11 3646 237
= 101 2468
spec 18 20 237
spec 3648 0 3649
subst 3643 45 11 3647 3650
mp 39 3642 3651
intro 3652
gen 3653
gen 3654
gen 3655
mp 50 3632 3656
intro 3657
+ 20 167
= 3659 2485
imp 3660 40
imp 41 3661
all 3662
= 1003 2
imp 3664 171
ind 41
= 2504 0
subst 3667 2 0 1193 237
subst 158 1003 0 3668 2508
intro 3669
mp 3665 3666 3670
s 28
= 3672 12
inj 28 11
law 3674
s 127
= 3676 0
+ 100 9
= 3678 0
subst 3679 2485 12 3416 237
= 0 3678
addS 20 0
law 3682
refl 3659
law 3684
subst 3681 3659 3672 3683 3685
subst 3677 3659 12 3680 3686
mp 3673 3675 3687
mp 39 237 3688
intro 3689
intro 3690
gen 3691
mp 3663 3671 3692
gen 3693
gen 3694
mp 44 3658 3695
intro 3696
+ 100 21
= 3698 0
+ 159 8
= 3700 0
+ 2462 0
+ 2463 0
+ 20 101
= 3703 3704
spec 2986 20 2987
spec 3705 0 3706
= 3700 16
spec 3648 8 3649
refl 22
law 3710
subst 3708 21 2462 3709 3711
subst 3701 3702 34 3707 3712
= 0 3700
+ 159 0
+ 100 28
= 3715 3716
= 3128 3033
all 3718
spec 26 20 237
spec 3719 8 3720
spec 3717 0 3721
subst 3714 22 23 3722 3711
subst 3699 22 34 3713 3723
gen 3724
gen 3725
gen 3726
mp 38 3697 3727
intro 3728
+ 20 16
+ 127 20
= 0 3731
spec 3719 0 3720
spec 2985 8 3733
refl 29
law 3735
subst 3732 29 3730 3734 3736
= 3698 101
refl 23
law 3739
subst 3738 11 16 2521 3740
subst 3699 3730 29 3737 3741
subst 3701 23 29 3742 3722
gen 3743
gen 3744
gen 3745
mp 33 3729 3746
intro 3747
+ 21 167
+ 20 2485
= 3749 3750
imp 24 3751
all 3752
+ 11 1
+ 8 2
= 3754 3755
ind 24
+ 21 1
= 3758 0
= 21 28
= 0 1003
refl 2
law 3762
subst 3761 2 0 1193 3763
refl 11
law 3765
subst 3760 0 2 3764 3766
add0 11
law 3768
subst 3759 11 3755 3767 3769
mp 3756 3757 3770
+ 159 9
= 3772 0
s 22
s 3700
= 3775 0
s 23
s 3698
= 3778 0
+ 20 12
+ 100 3367
= 3781 101
= 0 2500
subst 3783 2485 12 3416 2572
refl 3780
law 3785
subst 3782 12 2485 3784 3786
= 0 3781
addS 20 11
law 3789
subst 3788 3780 3777 3790 3786
subst 3779 3780 3750 3787 3791
= 3775 167
refl 3774
law 3794
subst 3793 22 23 237 3795
subst 3776 3777 3750 3792 3796
addS 21 0
law 3798
subst 3773 3774 3750 3797 3799
intro 3800
gen 3801
mp 3753 3771 3802
gen 3803
gen 3804
mp 27 3748 3805
intro 3806
+ 167 8
= 2485 3808
imp 17 3809
all 3810
= 2 5
ind 17
= 1003 0
= 0 997
refl 5
law 3816
subst 3815 5 0 2424 3817
subst 3814 0 5 3818 1193
mp 3812 3813 3819
= 3367 0
s 16
+ 9 20
= 0 3823
spec 14 0 237
spec 13 8 3825
refl 3808
law 3827
subst 3824 3808 3822 3826 3828
= 3367 167
refl 12
law 3831
subst 3830 11 16 237 3832
subst 3821 3822 3808 3829 3833
subst 2501 12 3808 3834 3416
intro 3835
gen 3836
mp 3811 3820 3837
gen 3838
mp 19 3807 3839
intro 3840
+ 9 167
s 2485
= 3842 3843
imp 13 3844
all 3845
+ 167 1
= 3847 2445
ind 13
+ 9 1
= 3850 0
= 9 167
refl 167
law 3853
subst 3852 0 2 3764 3854
add0 167
law 3856
subst 3851 167 2445 3855 3857
mp 3848 3849 3858
+ 2491 9
= 3860 0
s 10
s 2502
= 3863 0
s 12
s 3367
= 3866 167
refl 3865
law 3868
subst 3867 12 2485 3784 3869
= 3863 167
refl 3862
law 3872
subst 3871 10 12 237 3873
subst 3864 3865 3843 3870 3874
addS 9 0
law 3876
subst 3861 3862 3843 3875 3877
intro 3878
gen 3879
mp 3846 3859 3880
gen 3881
mp 15 3841 3882
intro 3883
+ 1 167
= 3885 167
imp 6 3886
all 3887
ind 6
mp 764 3889 1199
+ 1 9
= 3891 0
s 5
s 997
= 3894 167
refl 3893
law 3896
subst 3895 5 0 237 3897
addS 1 0
law 3899
subst 3892 3893 167 3898 3900
intro 3901
gen 3902
mp 3888 3890 3903
mp 7 3884 3904
intro 3905
gen 1193
mp 4 3906 3907"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) + n2) = n0) → False)) → False) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)) + n2) = n0)) → False)))) :=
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
