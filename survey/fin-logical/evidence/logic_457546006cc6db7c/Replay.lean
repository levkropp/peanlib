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
z
s 5
+ 4 6
= 3 7
bot
imp 8 9
all 10
imp 11 9
v n1
s 13
+ 14 2
= 15 7
imp 16 9
all 17
imp 18 9
+ 13 5
s 20
+ 0 5
s 22
= 21 23
imp 24 9
+ 23 2
= 26 13
imp 27 9
all 28
imp 29 9
= 3 13
imp 31 9
all 32
imp 33 9
imp 30 34
imp 34 30
imp 36 9
imp 35 37
imp 38 9
imp 25 39
imp 19 40
imp 12 41
all 42
all 43
all 44"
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
imp 166 83
imp 220 158
all 221
all 222
+ 20 1
s 224
+ 225 0
= 226 8
imp 227 83
all 228
imp 229 83
imp 166 230
imp 230 166
hyp
imp 158 83
spec 176 0 233
spec 175 8 235
+ 8 20
s 237
+ 238 0
= 239 237
imp 240 83
all 241
imp 242 83
spec 143 16 233
+ 225 8
+ 245 0
= 246 237
imp 247 83
all 248
imp 249 83
= 239 245
imp 251 83
all 252
imp 253 83
+ 20 96
s 255
+ 256 0
+ 96 1
s 258
+ 259 20
= 257 260
imp 261 83
all 262
imp 263 83
+ 260 0
= 265 8
imp 266 83
all 267
imp 268 83
= 257 8
imp 270 83
all 271
imp 272 83
imp 269 273
imp 264 274
+ 96 111
s 276
+ 277 0
= 278 20
imp 279 83
all 280
imp 281 83
= 278 8
imp 283 83
all 284
imp 285 83
imp 92 286
imp 282 287
all 288
+ 8 1
s 290
+ 291 0
s 16
spec 109 293 233
spec 289 292 294
spec 275 16 295
+ 293 1
= 297 292
spec 252 1 233
+ 238 1
= 300 0
* 54 8
+ 191 54
+ 302 303
+ 55 304
= 0 245
= 245 0
+ 51 304
* 1 8
+ 191 1
+ 309 310
+ 55 311
+ 308 312
+ 304 311
= 314 304
+ 1 54
= 316 54
* 54 20
* 1 96
+ 319 54
+ 318 320
+ 319 1
+ 191 322
+ 321 323
= 324 321
+ 51 321
+ 55 323
+ 326 327
+ 55 321
= 328 329
imp 325 330
imp 317 331
* 54 96
* 1 111
+ 334 54
+ 333 335
+ 334 1
+ 319 337
+ 336 338
= 339 8
+ 51 336
+ 55 338
+ 341 342
+ 55 8
= 343 344
imp 340 345
imp 317 346
all 347
= 316 20
* 54 111
* 1 199
+ 351 54
+ 350 352
+ 351 1
+ 334 354
+ 353 355
= 356 8
+ 51 353
+ 55 355
+ 358 359
= 360 209
imp 357 361
imp 349 362
all 363
all 364
* 54 199
* 1 198
+ 367 54
+ 366 368
+ 369 96
= 370 8
+ 51 369
+ 55 96
+ 372 373
= 374 209
imp 371 375
imp 349 376
all 377
all 378
all 379
+ 51 111
+ 381 373
= 382 209
imp 203 383
imp 349 384
all 385
all 386
all 387
all 388
+ 1 199
= 390 20
+ 381 207
= 392 209
imp 203 393
imp 391 394
all 395
all 396
all 397
all 398
all 399
spec 218 1 233
spec 400 54 401
spec 389 304 402
spec 380 311 403
spec 365 54 404
spec 348 304 405
spec 332 0 406
spec 6 54 233
mp 317 407 408
+ 303 310
= 410 303
+ 54 1
= 412 54
+ 320 322
= 414 320
+ 55 320
+ 51 322
+ 416 417
= 418 416
imp 415 419
imp 413 420
+ 335 337
= 422 8
+ 55 335
+ 51 337
+ 424 425
= 426 344
imp 423 427
imp 413 428
all 429
= 412 20
+ 352 354
= 432 8
+ 55 352
+ 51 354
+ 434 435
= 436 209
imp 433 437
imp 431 438
all 439
all 440
+ 368 96
= 442 8
+ 55 368
+ 51 96
+ 444 445
= 446 209
imp 443 447
imp 431 448
all 449
all 450
all 451
+ 55 111
+ 453 445
= 454 209
imp 203 455
imp 431 456
all 457
all 458
all 459
all 460
+ 54 199
= 462 20
+ 453 207
= 464 209
imp 203 465
imp 463 466
all 467
all 468
all 469
all 470
all 471
spec 218 54 233
spec 472 1 473
spec 461 303 474
spec 452 310 475
spec 441 54 476
spec 430 303 477
spec 421 8 478
spec 3 54 233
mp 413 479 480
+ 1 1
= 482 1
+ 51 54
+ 51 1
+ 484 485
= 486 484
imp 413 487
imp 483 488
= 412 8
+ 51 8
= 486 491
imp 490 492
imp 483 493
all 494
= 482 20
= 486 209
imp 490 497
imp 496 498
all 499
all 500
+ 54 96
= 502 8
+ 484 445
= 504 209
imp 503 505
imp 496 506
all 507
all 508
all 509
+ 381 445
= 511 209
imp 203 512
imp 496 513
all 514
all 515
all 516
all 517
spec 400 1 401
spec 518 54 519
spec 510 1 520
spec 501 1 521
spec 495 54 522
spec 489 20 523
spec 3 1 233
mp 483 524 525
mp 413 526 480
mp 411 481 527
mp 315 409 528
= 0 312
= 291 308
+ 309 321
= 225 532
+ 532 0
= 245 534
imp 88 535
imp 533 536
= 259 8
= 260 11
imp 179 539
imp 538 540
all 541
+ 111 1
s 543
= 544 8
+ 544 20
= 546 11
imp 179 547
imp 545 548
all 549
all 550
spec 186 291 233
spec 551 0 552
spec 542 308 553
spec 537 312 554
= 225 0
+ 54 290
+ 54 224
= 558 0
+ 309 303
+ 51 560
+ 302 310
+ 51 562
+ 561 563
+ 560 562
= 565 304
+ 191 320
+ 318 322
+ 567 568
= 569 321
+ 51 567
+ 51 568
+ 571 572
= 573 326
imp 570 574
imp 483 575
+ 319 335
+ 333 337
+ 577 578
= 579 8
+ 51 577
+ 51 578
+ 581 582
= 583 491
imp 580 584
imp 483 585
all 586
+ 334 352
+ 350 354
+ 588 589
= 590 8
+ 51 588
+ 51 589
+ 592 593
= 594 209
imp 591 595
imp 496 596
all 597
all 598
+ 351 368
+ 600 96
= 601 8
+ 51 600
+ 603 445
= 604 209
imp 602 605
imp 496 606
all 607
all 608
all 609
spec 518 560 519
spec 610 562 611
spec 599 1 612
spec 587 304 613
spec 576 0 614
mp 483 615 525
+ 51 320
+ 55 322
+ 617 618
= 619 416
imp 415 620
imp 317 621
+ 51 335
+ 55 337
+ 623 624
= 625 344
imp 423 626
imp 317 627
all 628
+ 51 352
+ 55 354
+ 630 631
= 632 209
imp 433 633
imp 349 634
all 635
all 636
+ 51 368
+ 638 373
= 639 209
imp 443 640
imp 349 641
all 642
all 643
all 644
spec 389 303 402
spec 645 310 646
spec 637 54 647
spec 629 303 648
spec 622 8 649
mp 317 650 408
mp 411 651 527
mp 566 616 652
= 290 563
= 54 561
+ 309 567
= 54 656
= 224 0
+ 656 0
= 558 659
imp 658 660
imp 657 661
= 54 8
= 258 0
+ 54 258
= 665 11
imp 664 666
imp 663 667
all 668
+ 54 20
= 670 11
imp 179 671
imp 663 672
all 673
all 674
spec 186 54 233
spec 675 290 676
spec 669 561 677
spec 662 563 678
= 54 560
= 54 0
+ 309 0
= 54 682
imp 681 683
spec 196 0 233
spec 195 54 685
spec 684 560 686
= 54 303
= 54 192
imp 681 689
+ 319 0
= 8 691
imp 88 692
all 693
spec 196 8 233
spec 694 54 695
spec 690 303 696
= 54 54
= 54 691
imp 681 699
+ 334 0
= 8 701
imp 88 702
all 703
spec 196 20 233
spec 704 54 705
spec 700 54 706
refl 54
law 708
mp 698 707 709
mp 688 697 710
mp 680 687 711
mp 655 679 712
+ 51 311
+ 563 714
+ 562 311
= 716 562
+ 568 323
= 718 568
+ 51 323
+ 572 720
= 721 572
imp 719 722
imp 483 723
+ 578 338
= 725 8
+ 51 338
+ 582 727
= 728 491
imp 726 729
imp 483 730
all 731
+ 589 355
= 733 8
+ 51 355
+ 593 735
= 736 209
imp 734 737
imp 496 738
all 739
all 740
+ 367 1
+ 366 742
+ 743 96
= 744 8
+ 51 743
+ 746 445
= 747 209
imp 745 748
imp 496 749
all 750
all 751
all 752
spec 518 562 519
spec 753 311 754
spec 741 1 755
spec 732 562 756
spec 724 0 757
mp 483 758 525
+ 310 310
= 760 310
+ 322 322
= 762 322
+ 618 417
= 764 618
imp 763 765
imp 413 766
+ 337 337
= 768 8
+ 624 425
= 770 344
imp 769 771
imp 413 772
all 773
+ 354 354
= 775 8
+ 631 435
= 777 209
imp 776 778
imp 431 779
all 780
all 781
+ 742 96
= 783 8
+ 55 742
+ 785 445
= 786 209
imp 784 787
imp 431 788
all 789
all 790
all 791
spec 461 310 474
spec 792 310 793
spec 782 54 794
spec 774 310 795
spec 767 8 796
mp 413 797 480
+ 485 485
= 799 485
imp 483 800
imp 483 801
= 482 8
= 799 491
imp 803 804
imp 483 805
all 806
= 799 209
imp 803 808
imp 496 809
all 810
all 811
+ 1 96
= 813 8
+ 485 445
= 815 209
imp 814 816
imp 496 817
all 818
all 819
all 820
spec 518 1 519
spec 821 1 822
spec 812 1 823
spec 807 1 824
spec 802 20 825
mp 483 826 525
mp 483 827 525
mp 761 798 828
mp 717 759 829
= 1 714
= 8 563
+ 309 568
= 20 833
= 1 0
+ 833 0
= 224 836
imp 835 837
imp 834 838
= 258 11
imp 835 840
imp 178 841
all 842
= 111 8
= 117 11
imp 179 845
imp 844 846
all 847
all 848
spec 186 8 233
spec 849 1 850
spec 843 563 851
spec 839 714 852
= 0 833
= 833 0
+ 1 8
spec 6 8 233
+ 1 562
+ 1 568
= 859 5
= 568 0
add0 8
law 862
+ 8 310
+ 20 322
= 865 28
= 322 0
add0 1
law 868
= 322 2
spec 52 20 233
refl 310
law 872
subst 870 191 1 871 873
subst 867 482 1 869 874
refl 864
law 876
subst 866 310 1 875 877
+ 0 322
= 568 879
spec 56 8 233
refl 562
law 882
subst 880 302 8 881 883
subst 861 864 290 878 884
subst 861 290 8 863 885
refl 858
law 887
subst 860 562 8 886 888
+ 0 568
= 833 890
spec 52 0 233
refl 563
law 893
subst 891 51 1 892 894
subst 855 858 856 889 895
subst 855 856 8 857 896
subst 854 563 8 897 894
mp 832 853 898
= 1 311
= 1 682
imp 835 901
spec 195 1 685
spec 902 311 903
= 1 310
= 1 192
imp 835 906
spec 694 1 695
spec 907 310 908
= 1 1
= 1 691
imp 835 911
spec 704 1 705
spec 912 1 913
refl 1
law 915
mp 910 914 916
mp 905 909 917
mp 900 904 918
mp 831 899 919
subst 658 715 563 830 920
mp 654 713 921
subst 559 564 308 653 922
spec 189 290 233
subst 556 557 308 923 924
mp 531 555 925
+ 302 323
= 0 927
= 927 0
add0 0
law 930
+ 0 311
+ 8 323
= 933 11
= 323 0
+ 1 310
+ 1 322
= 937 5
refl 936
law 939
subst 938 310 1 875 940
= 323 879
spec 52 8 233
refl 311
law 944
subst 942 309 1 943 945
subst 935 936 482 941 946
subst 935 482 1 869 947
refl 932
law 949
subst 934 311 1 948 950
+ 0 323
= 927 952
spec 56 0 233
refl 312
law 955
subst 953 55 0 954 956
subst 929 932 2 951 957
subst 929 2 0 931 958
subst 928 312 0 959 956
mp 530 926 960
subst 307 313 305 529 961
refl 292
law 963
subst 306 292 305 962 964
+ 305 714
+ 329 720
= 967 329
imp 325 968
imp 413 969
+ 55 336
+ 971 727
= 972 344
imp 340 973
imp 413 974
all 975
+ 55 353
+ 977 735
= 978 209
imp 357 979
imp 431 980
all 981
all 982
+ 55 369
+ 984 445
= 985 209
imp 371 986
imp 431 987
all 988
all 989
all 990
spec 461 304 474
spec 991 311 992
spec 983 54 993
spec 976 304 994
spec 970 0 995
mp 413 996 480
mp 315 997 528
= 293 305
+ 302 321
= 238 1000
+ 1000 0
= 300 1002
imp 835 1003
imp 1001 1004
= 256 8
+ 256 1
= 1007 11
imp 835 1008
imp 1006 1009
all 1010
= 277 8
+ 277 20
= 1013 11
imp 179 1014
imp 1012 1015
all 1016
all 1017
spec 186 293 233
spec 1018 1 1019
spec 1011 305 1020
spec 1005 714 1021
= 238 0
+ 54 16
+ 54 237
= 1025 0
+ 55 562
+ 561 1027
+ 55 568
+ 571 1029
= 1030 329
imp 570 1031
imp 317 1032
+ 55 578
+ 581 1034
= 1035 344
imp 580 1036
imp 317 1037
all 1038
+ 55 589
+ 592 1040
= 1041 209
imp 591 1042
imp 349 1043
all 1044
all 1045
+ 603 373
= 1047 209
imp 602 1048
imp 349 1049
all 1050
all 1051
all 1052
spec 389 560 402
spec 1053 562 1054
spec 1046 54 1055
spec 1039 304 1056
spec 1033 0 1057
mp 317 1058 408
mp 566 1059 652
= 16 1027
= 237 0
= 1025 659
imp 1062 1063
imp 657 1064
= 255 0
+ 54 255
= 1067 11
imp 1066 1068
imp 663 1069
all 1070
spec 675 16 676
spec 1071 561 1072
spec 1065 1027 1073
mp 655 1074 712
+ 312 563
+ 311 562
= 1077 562
+ 323 568
= 1079 568
+ 327 572
= 1081 1029
imp 1080 1082
imp 413 1083
+ 338 578
= 1085 8
+ 342 582
= 1087 344
imp 1086 1088
imp 413 1089
all 1090
+ 355 589
= 1092 8
+ 359 593
= 1094 209
imp 1093 1095
imp 431 1096
all 1097
all 1098
+ 351 742
+ 1100 96
= 1101 8
+ 55 1100
+ 1103 445
= 1104 209
imp 1102 1105
imp 431 1106
all 1107
all 1108
all 1109
spec 461 311 474
spec 1110 562 1111
spec 1099 54 1112
spec 1091 562 1113
spec 1084 0 1114
mp 413 1115 480
+ 417 618
= 1117 618
imp 763 1118
imp 317 1119
+ 425 624
= 1121 344
imp 769 1122
imp 317 1123
all 1124
+ 435 631
= 1126 209
imp 776 1127
imp 349 1128
all 1129
all 1130
+ 51 742
+ 1132 373
= 1133 209
imp 784 1134
imp 349 1135
all 1136
all 1137
all 1138
spec 389 310 402
spec 1139 310 1140
spec 1131 54 1141
spec 1125 310 1142
spec 1120 8 1143
mp 317 1144 408
mp 761 1145 828
mp 1078 1116 1146
= 8 927
+ 927 0
= 237 1149
imp 179 1150
imp 1148 1151
= 96 0
= 255 11
imp 1153 1154
imp 40 1155
all 1156
spec 186 0 233
spec 185 8 1158
spec 1157 312 1159
spec 1152 563 1160
mp 530 1161 960
mp 832 1162 898
subst 1062 1076 1027 1147 1163
mp 1061 1075 1164
subst 1026 1028 305 1060 1165
spec 189 16 233
subst 1023 1024 305 1166 1167
mp 999 1022 1168
mp 831 1169 919
subst 301 966 305 998 1170
subst 301 305 292 965 1171
mp 298 299 1172
intro 1173
mp 254 296 1174
+ 259 0
= 1176 20
imp 1177 83
all 1178
imp 1179 83
= 265 21
imp 1181 83
all 1182
imp 1183 83
imp 92 1184
imp 1180 1185
+ 544 0
= 1187 96
imp 1188 83
all 1189
imp 1190 83
+ 546 0
= 1192 119
imp 1193 83
all 1194
imp 1195 83
imp 92 1196
imp 1191 1197
all 1198
+ 199 1
s 1200
+ 1201 0
= 1202 96
imp 1203 83
all 1204
imp 1205 83
+ 1201 20
+ 1207 0
= 1208 119
imp 1209 83
all 1210
imp 1211 83
imp 92 1212
imp 1206 1213
all 1214
all 1215
spec 128 291 233
spec 1216 0 1217
spec 1199 0 1218
spec 1186 8 1219
mp 230 1220 233
mp 158 1221 233
mp 250 1175 1222
mp 243 244 1223
intro 1224
mp 234 236 1225
intro 1226
mp 232 233 1227
= 10 225
imp 1229 83
all 1230
imp 1231 83
imp 1232 83
spec 222 0 233
spec 221 291 1234
+ 8 225
s 1236
+ 1237 0
= 1238 1236
imp 1239 83
all 1240
imp 1241 83
+ 0 291
spec 143 1243 233
+ 130 9
+ 1245 0
= 1246 1236
imp 1247 83
all 1248
imp 1249 83
= 1238 1245
imp 1251 83
all 1252
imp 1253 83
+ 20 259
s 1255
+ 1256 0
s 96
+ 1258 130
= 1257 1259
imp 1260 83
all 1261
imp 1262 83
+ 1259 0
= 1264 8
imp 1265 83
all 1266
imp 1267 83
= 1257 8
imp 1269 83
all 1270
imp 1271 83
imp 1268 1272
imp 1263 1273
+ 96 544
s 1275
+ 1276 0
= 1277 20
imp 1278 83
all 1279
imp 1280 83
= 1277 8
imp 1282 83
all 1283
imp 1284 83
imp 92 1285
imp 1281 1286
all 1287
+ 9 147
s 1243
spec 109 1290 233
spec 1288 1289 1291
spec 1274 1243 1292
+ 1290 1
= 1294 1289
spec 1252 1 233
+ 1237 1
= 1297 0
s 54
+ 191 1299
+ 302 1300
+ 55 1301
= 0 1245
= 1245 0
+ 55 560
+ 308 1305
+ 304 560
= 1307 1301
+ 321 567
+ 319 1299
+ 318 1310
= 1309 1311
+ 55 567
+ 326 1313
+ 55 1311
= 1314 1315
imp 1312 1316
imp 317 1317
+ 336 577
= 1319 8
+ 55 577
+ 341 1321
= 1322 344
imp 1320 1323
imp 317 1324
all 1325
+ 353 588
= 1327 8
+ 55 588
+ 358 1329
= 1330 209
imp 1328 1331
imp 349 1332
all 1333
all 1334
spec 380 560 403
spec 1335 54 1336
spec 1326 1301 1337
spec 1318 0 1338
mp 317 1339 408
+ 303 303
= 1341 1300
+ 320 320
= 1343 1310
+ 416 617
+ 55 1310
= 1345 1346
imp 1344 1347
imp 413 1348
+ 335 335
= 1350 8
+ 424 623
= 1352 344
imp 1351 1353
imp 413 1354
all 1355
+ 352 352
= 1357 8
+ 434 630
= 1359 209
imp 1358 1360
imp 431 1361
all 1362
all 1363
spec 452 303 475
spec 1364 54 1365
spec 1356 1300 1366
spec 1349 8 1367
mp 413 1368 480
+ 54 54
= 1370 1299
+ 484 484
+ 51 1299
= 1372 1373
imp 1371 1374
imp 483 1375
= 1370 8
= 1372 491
imp 1377 1378
imp 483 1379
all 1380
= 1372 209
imp 1377 1382
imp 496 1383
all 1384
all 1385
spec 510 54 520
spec 1386 1 1387
spec 1381 1299 1388
spec 1376 20 1389
mp 483 1390 525
= 1370 0
s 412
= 1393 147
refl 1393
law 1395
subst 1394 412 54 480 1396
addS 54 1
law 1398
subst 1392 1393 1299 1397 1399
mp 1371 1391 1400
mp 1342 1369 1401
mp 1308 1340 1402
= 147 1305
= 9 308
= 130 532
= 9 0
= 1245 534
imp 1407 1408
imp 1406 1409
= 1258 8
= 130 0
= 1259 11
imp 1412 1413
imp 1411 1414
all 1415
s 111
= 1417 8
+ 1417 20
= 1419 11
imp 179 1420
imp 1418 1421
all 1422
all 1423
spec 186 9 233
spec 1424 147 1425
spec 1416 308 1426
spec 1410 1305 1427
+ 54 8
= 670 0
= 670 659
imp 179 1431
imp 657 1432
= 502 11
imp 1153 1434
imp 663 1435
all 1436
spec 675 8 676
spec 1437 561 1438
spec 1433 563 1439
mp 655 1440 712
mp 832 1441 898
subst 1430 564 308 653 1442
spec 189 8 233
subst 1412 1429 308 1443 1444
mp 1405 1428 1445
= 1429 0
+ 561 312
+ 560 311
= 1449 560
+ 567 323
= 1451 567
+ 571 327
= 1453 1313
imp 1452 1454
imp 317 1455
+ 577 338
= 1457 8
+ 581 342
= 1459 344
imp 1458 1460
imp 317 1461
all 1462
+ 588 355
= 1464 8
+ 592 359
= 1466 209
imp 1465 1467
imp 349 1468
all 1469
all 1470
spec 1053 311 1054
spec 1471 54 1472
spec 1463 560 1473
spec 1456 0 1474
mp 317 1475 408
+ 617 417
= 1477 617
imp 415 1478
imp 483 1479
+ 623 425
= 1481 491
imp 423 1482
imp 483 1483
all 1484
+ 630 435
= 1486 209
imp 433 1487
imp 496 1488
all 1489
all 1490
+ 638 445
= 1492 209
imp 443 1493
imp 496 1494
all 1495
all 1496
all 1497
spec 518 303 519
spec 1498 310 1499
spec 1491 1 1500
spec 1485 303 1501
spec 1480 8 1502
mp 483 1503 525
mp 411 1504 527
mp 1450 1476 1505
= 1429 659
imp 88 1507
imp 657 1508
spec 675 0 676
spec 674 561 1510
spec 1509 312 1511
mp 655 1512 712
mp 530 1513 960
subst 1447 1448 1305 1506 1514
spec 189 0 233
subst 1407 188 1305 1515 1516
mp 1404 1446 1517
subst 1304 1306 1302 1403 1518
refl 1289
law 1520
subst 1303 1289 1302 1519 1521
+ 1302 714
+ 1301 311
= 1524 1301
+ 1311 323
= 1526 1311
+ 1315 720
= 1528 1315
imp 1527 1529
imp 413 1530
+ 334 1299
+ 333 1532
+ 1533 338
= 1534 8
+ 55 1533
+ 1536 727
= 1537 344
imp 1535 1538
imp 413 1539
all 1540
+ 351 1299
+ 350 1542
+ 1543 355
= 1544 8
+ 55 1543
+ 1546 735
= 1547 209
imp 1545 1548
imp 431 1549
all 1550
all 1551
+ 367 1299
+ 366 1553
+ 1554 96
= 1555 8
+ 55 1554
+ 1557 445
= 1558 209
imp 1556 1559
imp 431 1560
all 1561
all 1562
all 1563
spec 461 1301 474
spec 1564 311 1565
spec 1552 54 1566
spec 1541 1301 1567
spec 1531 0 1568
mp 413 1569 480
+ 1300 310
= 1571 1300
+ 1310 322
= 1573 1310
+ 1346 417
= 1575 1346
imp 1574 1576
imp 413 1577
+ 1532 337
= 1579 8
+ 55 1532
+ 1581 425
= 1582 344
imp 1580 1583
imp 413 1584
all 1585
+ 1542 354
= 1587 8
+ 55 1542
+ 1589 435
= 1590 209
imp 1588 1591
imp 431 1592
all 1593
all 1594
+ 1553 96
= 1596 8
+ 55 1553
+ 1598 445
= 1599 209
imp 1597 1600
imp 431 1601
all 1602
all 1603
all 1604
spec 461 1300 474
spec 1605 310 1606
spec 1595 54 1607
spec 1586 1300 1608
spec 1578 8 1609
mp 413 1610 480
+ 1299 1
= 1612 1299
+ 1373 485
= 1614 1373
imp 1613 1615
imp 483 1616
= 1612 8
= 1614 491
imp 1618 1619
imp 483 1620
all 1621
= 1614 209
imp 1618 1623
imp 496 1624
all 1625
all 1626
+ 1299 96
= 1628 8
+ 1373 445
= 1630 209
imp 1629 1631
imp 496 1632
all 1633
all 1634
all 1635
spec 518 1299 519
spec 1636 1 1637
spec 1627 1 1638
spec 1622 1299 1639
spec 1617 20 1640
mp 483 1641 525
spec 3 1299 233
mp 1613 1642 1643
mp 1572 1611 1644
mp 1525 1570 1645
= 1290 1302
+ 302 1311
= 1237 1648
+ 1648 0
= 1297 1650
imp 835 1651
imp 1649 1652
= 1256 8
+ 1256 1
= 1655 11
imp 835 1656
imp 1654 1657
all 1658
= 1276 8
+ 1276 20
= 1661 11
imp 179 1662
imp 1660 1663
all 1664
all 1665
spec 186 1290 233
spec 1666 1 1667
spec 1659 1302 1668
spec 1653 714 1669
= 1237 0
+ 54 1243
+ 54 1236
= 1673 0
+ 561 305
+ 560 304
= 1676 1301
+ 567 321
= 1678 1311
+ 571 329
= 1680 1315
imp 1679 1681
imp 317 1682
+ 577 336
= 1684 8
+ 581 971
= 1686 344
imp 1685 1687
imp 317 1688
all 1689
+ 588 353
= 1691 8
+ 592 977
= 1693 209
imp 1692 1694
imp 349 1695
all 1696
all 1697
spec 1053 304 1054
spec 1698 54 1699
spec 1690 1301 1700
spec 1683 0 1701
mp 317 1702 408
+ 617 416
= 1704 1346
imp 1344 1705
imp 317 1706
+ 623 424
= 1708 344
imp 1351 1709
imp 317 1710
all 1711
+ 630 434
= 1713 209
imp 1358 1714
imp 349 1715
all 1716
all 1717
spec 645 303 646
spec 1718 54 1719
spec 1712 1300 1720
spec 1707 8 1721
mp 317 1722 408
mp 1342 1723 1401
mp 1677 1703 1724
= 1243 305
= 1236 0
= 1673 659
imp 1727 1728
imp 657 1729
= 1255 0
+ 54 1255
= 1732 11
imp 1731 1733
imp 663 1734
all 1735
spec 675 1243 676
spec 1736 561 1737
spec 1730 305 1738
mp 655 1739 712
+ 312 308
+ 311 304
= 1742 304
+ 323 321
= 1744 321
+ 327 326
= 1746 329
imp 1745 1747
imp 413 1748
+ 338 336
= 1750 8
+ 342 341
= 1752 344
imp 1751 1753
imp 413 1754
all 1755
+ 355 353
= 1757 8
+ 359 358
= 1759 209
imp 1758 1760
imp 431 1761
all 1762
all 1763
spec 1110 304 1111
spec 1764 54 1765
spec 1756 304 1766
spec 1749 0 1767
mp 413 1768 480
+ 310 303
= 1770 303
+ 322 320
= 1772 320
+ 417 416
= 1774 416
imp 1773 1775
imp 317 1776
+ 337 335
= 1778 8
+ 425 424
= 1780 344
imp 1779 1781
imp 317 1782
all 1783
+ 354 352
= 1785 8
+ 435 434
= 1787 209
imp 1786 1788
imp 349 1789
all 1790
all 1791
spec 1139 303 1140
spec 1792 54 1793
spec 1784 303 1794
spec 1777 8 1795
mp 317 1796 408
+ 485 484
= 1798 484
imp 317 1799
imp 483 1800
= 316 8
= 1798 491
imp 1802 1803
imp 483 1804
all 1805
= 1798 209
imp 1802 1807
imp 496 1808
all 1809
all 1810
spec 821 54 822
spec 1811 1 1812
spec 1806 54 1813
spec 1801 20 1814
mp 483 1815 525
mp 317 1816 408
mp 1771 1797 1817
mp 1743 1769 1818
= 1236 1149
imp 556 1820
imp 1148 1821
= 259 0
= 1255 11
imp 1823 1824
imp 40 1825
all 1826
spec 185 291 1158
spec 1827 312 1828
spec 1822 308 1829
mp 530 1830 960
mp 531 1831 925
subst 1727 1741 305 1819 1832
mp 1726 1740 1833
subst 1674 1675 1302 1725 1834
spec 189 1243 233
subst 1671 1672 1302 1835 1836
mp 1647 1670 1837
mp 831 1838 919
subst 1298 1523 1302 1646 1839
subst 1298 1302 1289 1522 1840
mp 1295 1296 1841
intro 1842
mp 1254 1293 1843
+ 1258 0
= 1845 20
imp 1846 83
all 1847
imp 1848 83
= 1264 21
imp 1850 83
all 1851
imp 1852 83
imp 166 1853
imp 1849 1854
+ 1417 0
= 1856 96
imp 1857 83
all 1858
imp 1859 83
+ 1419 0
= 1861 119
imp 1862 83
all 1863
imp 1864 83
imp 92 1865
imp 1860 1866
all 1867
s 199
+ 1869 0
= 1870 96
imp 1871 83
all 1872
imp 1873 83
+ 1869 20
+ 1875 0
= 1876 119
imp 1877 83
all 1878
imp 1879 83
imp 92 1880
imp 1874 1881
all 1882
all 1883
spec 128 9 233
spec 1884 0 1885
spec 1868 147 1886
spec 1855 291 1887
mp 166 1888 233
mp 1232 1889 233
mp 1250 1844 1890
mp 1242 1244 1891
intro 1892
mp 1233 1235 1893
intro 1894
mp 231 1228 1895
intro 1896
intro 1897
intro 1898
intro 1899
gen 1900
gen 1901
gen 1902
intro 1903
mp 234 236 233
mp 166 233 1905
intro 1906
dne 1907
intro 1908
gen 1909
gen 1910
mp 223 1904 1911
intro 1912
v n7
* 1914 8
+ 1915 199
* 198 8
+ 1917 111
+ 1916 1918
= 1919 0
* 200 0
+ 1921 202
+ 1914 198
* 1923 8
+ 199 111
+ 1924 1925
= 1926 0
+ 70 202
* 96 8
+ 1929 1925
+ 1929 0
= 1930 1931
refl 1928
law 1933
subst 1932 202 8 233 1934
+ 64 1925
= 1926 1936
refl 1922
law 1938
subst 1937 200 20 233 1939
subst 1927 1928 209 1935 1940
* 0 199
* 0 198
+ 1943 276
+ 1942 1944
= 0 1926
+ 1942 1943
+ 1947 276
* 8 198
* 8 1914
+ 1949 1950
+ 1951 0
+ 1950 0
+ 1949 1953
= 1952 1954
* 20 1914
+ 1956 8
+ 1957 0
+ 1956 11
= 1958 1959
all 1960
spec 26 1942 233
spec 1961 1943 1962
spec 1955 276 1963
+ 1947 202
+ 1951 1925
= 1966 1952
+ 199 0
+ 0 199
= 1968 1969
spec 18 111 233
spec 1970 96 1971
refl 1965
law 1973
subst 1967 202 276 1972 1974
+ 0 1925
= 1926 1976
= 1924 0
+ 199 198
* 1979 0
+ 198 1914
* 1981 8
= 1982 0
+ 206 204
+ 1917 1915
= 1985 0
+ 1942 204
+ 1949 1915
+ 1949 0
= 1988 1989
* 1914 0
* 0 1914
= 1991 1992
spec 66 198 233
spec 1993 0 1994
refl 1987
law 1996
subst 1990 204 1943 1995 1997
+ 0 1915
= 1985 1999
= 204 1943
spec 66 199 233
spec 2001 0 2002
refl 1984
law 2004
subst 2000 206 1942 2003 2005
subst 1986 1987 1947 1998 2006
* 1981 0
+ 204 1991
= 2008 2009
+ 1914 8
* 2011 0
+ 1991 59
= 2012 2013
all 2014
spec 80 199 233
spec 2015 198 2016
spec 2010 0 2017
subst 1983 1984 1947 2007 2018
= 1924 64
+ 1914 0
+ 0 1914
= 2021 2022
spec 18 198 233
spec 2023 199 2024
refl 1921
law 2026
subst 2020 200 1979 2025 2027
subst 1978 1980 1947 2019 2028
subst 1977 1921 1947 2029 1939
subst 1927 1965 1948 1975 2030
subst 1927 1948 1945 1964 2031
subst 1946 1922 1945 2032 1939
+ 1943 111
+ 1942 96
+ 2034 2035
+ 1950 199
+ 1949 111
+ 2037 2038
= 2039 0
+ 1942 276
+ 1943 2041
+ 1950 1989
= 2043 1954
v n8
* 20 2045
+ 2046 11
+ 2046 0
+ 8 2048
= 2047 2049
all 2050
spec 37 1943 233
spec 2051 1942 2052
spec 2044 276 2053
+ 111 2035
+ 1943 2055
+ 199 2038
+ 1950 2057
= 2058 1953
= 2057 0
+ 1942 202
+ 1949 1925
= 2062 1989
refl 2061
law 2064
subst 2063 202 276 1972 2065
+ 199 1989
+ 1949 1968
= 2067 2068
+ 198 11
+ 198 0
+ 8 2071
= 2070 2072
all 2073
spec 37 111 233
spec 2074 1942 2075
spec 2069 96 2076
subst 2060 2061 2041 2066 2077
refl 2056
law 2079
subst 2059 2055 2041 2078 2080
+ 2037 0
+ 1950 1968
= 2082 2083
+ 2046 8
+ 2085 0
= 2086 2047
all 2087
spec 26 1943 233
spec 2088 111 2089
spec 2084 2035 2090
subst 2040 2056 2042 2081 2091
subst 2040 2042 1945 2054 2092
+ 2034 207
+ 2037 1918
= 2095 2082
+ 0 111
= 1918 2097
refl 207
law 2099
subst 2098 206 1942 2003 2100
refl 2094
law 2102
subst 2096 207 2035 2101 2103
+ 0 1918
= 1919 2105
= 1916 1969
refl 205
law 2108
subst 2107 204 1943 1995 2109
refl 208
law 2111
subst 2106 205 2034 2110 2112
subst 1920 2094 2036 2104 2113
subst 1920 2036 1945 2093 2114
subst 1920 1945 1922 2033 2115
subst 1920 1922 209 1941 2116
intro 2117
intro 2118
gen 2119
gen 2120
gen 2121
gen 2122
gen 2123
gen 2124
gen 2125
mp 219 1913 2126
intro 2127
+ 319 8
= 0 2129
= 2129 0
spec 6 0 233
= 2129 16
refl 192
law 2134
subst 2133 191 1 871 2135
subst 2131 5 0 2132 2136
subst 2130 192 0 2137 2135
subst 179 0 192 2138 233
intro 2139
gen 2140
gen 2141
gen 2142
mp 197 2128 2143
intro 2144
+ 0 54
spec 18 0 233
spec 17 54 2147
+ 8 54
= 0 2149
= 2149 0
s 2
= 291 147
refl 2152
law 2154
subst 2153 2 0 931 2155
addS 0 1
law 2157
subst 2151 2152 147 2156 2158
refl 2146
law 2160
subst 2150 2146 147 2159 2161
subst 1407 2146 188 2148 2162
gen 2163
mp 190 2145 2164
intro 2165
= 202 0
= 255 28
refl 237
law 2169
subst 2168 20 0 233 2170
+ 0 96
= 202 2172
refl 180
law 2174
subst 2173 96 8 233 2175
subst 2167 237 11 2171 2176
intro 2177
intro 2178
gen 2179
gen 2180
gen 2181
gen 2182
mp 187 2166 2183
intro 2184
= 0 8
imp 2186 83
spec 169 0 233
spec 168 8 2188
imp 105 83
= 11 96
imp 2191 83
all 2192
imp 2193 83
imp 2190 2194
spec 160 8 233
spec 2195 0 2196
mp 154 2197 233
mp 158 2189 2198
imp 179 105
spec 94 8 233
spec 2200 0 2201
refl 0
law 2203
subst 2186 0 8 233 2204
mp 88 2202 2205
mp 92 233 2206
intro 2207
mp 2187 2199 2208
intro 2209
gen 2210
gen 2211
mp 177 2185 2212
intro 2213
spec 152 0 233
mp 146 2215 233
spec 1858 0 233
+ 1417 8
= 2218 0
= 0 96
= 0 117
refl 119
law 2222
subst 2221 119 20 233 2223
refl 20
law 2225
subst 2220 20 119 2224 2226
= 2218 112
= 0 20
refl 8
law 2230
subst 2229 8 147 233 2231
+ 54 2172
+ 96 147
+ 111 9
= 0 2235
= 2235 0
+ 96 188
+ 111 1429
= 2239 0
+ 54 97
+ 111 8
+ 54 2242
= 2243 188
= 112 2097
spec 18 96 233
spec 2245 0 2246
refl 2241
law 2248
subst 2244 97 2172 2247 2249
+ 111 188
+ 54 112
= 2251 2252
+ 199 11
+ 8 1968
= 2254 2255
all 2256
spec 37 96 233
spec 2257 54 2258
spec 2253 0 2259
subst 2240 2241 2233 2250 2260
= 2235 112
refl 2234
law 2263
subst 2262 147 188 2163 2264
subst 2237 2238 2233 2261 2265
subst 2236 2234 2233 2266 2264
+ 502 0
+ 54 111
+ 2269 8
= 2270 0
+ 2269 0
= 2272 2252
+ 1429 0
+ 54 11
= 2274 2275
all 2276
spec 26 54 233
spec 2277 96 2278
spec 2273 0 2279
subst 2271 2241 2233 2250 2280
= 2218 16
= 1417 0
+ 96 54
spec 2245 54 2246
+ 111 54
= 0 2286
= 2286 0
= 544 147
add0 96
law 2290
refl 259
law 2292
subst 2289 258 96 2291 2293
addS 96 1
law 2295
subst 2288 259 1258 2294 2296
refl 2284
law 2298
subst 2287 2284 1258 2297 2299
subst 2283 2284 502 2285 2300
refl 1845
law 2302
subst 2282 1258 502 2301 2303
subst 2219 2268 2233 2281 2304
subst 2219 2233 2234 2267 2305
subst 2228 147 8 2232 2306
subst 2219 119 20 2227 2307
mp 1846 2217 2308
intro 2309
mp 1860 233 2310
intro 2311
gen 2312
mp 150 2216 2313
intro 2314
dne 2315
mp 1849 233 2316
intro 2317
= 96 97
subst 2186 0 1 233 2204
= 0 258
add0 20
law 2322
refl 224
law 2324
subst 2321 224 20 2323 2325
subst 2319 1 0 2320 2326
subst 1153 28 8 233 2327
mp 40 233 2328
intro 2329
dne 2330
mp 1849 233 2331
intro 2332
mp 146 2318 2333
intro 2334
dne 2335
mp 1849 233 2336
intro 2337
gen 2338
mp 91 233 2339
intro 2340
dne 2341
intro 2342
intro 2343
gen 2344
gen 2345
mp 170 2214 2346
intro 2347
= 11 130
imp 2349 83
all 2350
imp 2351 83
imp 220 2352
all 2353
imp 160 2354
all 2355
imp 86 83
= 11 1
imp 2358 83
all 2359
imp 2360 83
imp 2357 2361
all 2362
ind 160
spec 86 0 233
mp 86 233 2365
intro 2366
dne 2367
intro 2368
gen 2369
mp 2363 2364 2370
= 28 1258
imp 2372 83
all 2373
imp 2374 83
= 11 1417
imp 2376 83
all 2377
imp 2378 83
spec 137 0 233
spec 136 20 2380
= 112 8
imp 2382 83
all 2383
imp 2384 83
imp 2385 83
= 11 111
imp 2387 83
all 2388
imp 2389 83
imp 2386 2390
spec 2391 0 233
= 1856 8
imp 2393 83
all 2394
imp 2395 83
= 1856 9
imp 2397 83
all 2398
imp 2399 83
imp 2385 2400
spec 137 20 233
spec 2401 0 2402
mp 105 2403 233
subst 2396 147 8 2232 2404
mp 1849 233 2405
intro 2406
mp 2190 2392 2407
mp 2194 2381 2408
subst 2379 147 8 2232 2409
mp 2375 233 2410
intro 2411
gen 2412
mp 150 2216 2413
intro 2414
dne 2415
mp 2352 233 2416
intro 2417
= 11 1258
imp 2419 83
all 2420
imp 2421 83
spec 86 9 233
subst 2422 1 0 2320 2423
mp 2352 233 2424
intro 2425
mp 146 2418 2426
intro 2427
dne 2428
intro 2429
gen 2430
intro 2431
gen 2432
mp 2356 2371 2433
mp 161 2348 2434
intro 2435
= 147 1
imp 2437 83
= 9 147
imp 2439 83
all 2440
imp 2441 83
imp 2438 2442
imp 152 2443
all 2444
imp 910 83
= 1 147
imp 2447 83
all 2448
imp 2449 83
imp 2446 2450
ind 152
mp 910 233 916
intro 2453
dne 2454
intro 2455
mp 2451 2452 2456
= 147 147
spec 2440 0 233
refl 147
law 2460
mp 2458 2459 2461
intro 2462
intro 2463
intro 2464
gen 2465
mp 2445 2457 2466
mp 153 2436 2467
intro 2468
nz 0
law 2470
+ 8 147
= 2472 290
+ 0 9
= 2474 2
= 9 1
imp 2475 2476
+ 0 130
= 2478 16
= 130 8
imp 2479 2480
all 2481
spec 49 147 233
spec 2482 1 2483
spec 2477 8 2484
+ 20 9
= 2486 0
+ 130 8
= 2488 0
= 0 224
refl 290
law 2491
subst 2490 290 8 863 2492
subst 2489 8 290 2493 233
= 0 2488
+ 670 8
= 2496 0
+ 54 21
= 2498 188
= 28 45
spec 18 8 233
spec 2500 0 2501
refl 2275
law 2503
subst 2499 11 16 2502 2504
+ 670 0
+ 54 28
= 2506 2507
spec 2277 8 2278
spec 2508 0 2509
subst 2497 2275 1024 2505 2510
= 2488 16
spec 2500 54 2501
+ 20 54
= 0 2514
= 2514 0
= 225 147
refl 291
law 2518
subst 2517 290 8 863 2519
addS 8 1
law 2521
subst 2516 291 9 2520 2522
refl 2149
law 2524
subst 2515 2149 9 2523 2525
subst 1412 2149 1429 2513 2526
refl 10
law 2528
subst 2512 9 1429 2527 2529
subst 2489 2274 1024 2511 2530
subst 2495 10 1024 2531 2529
+ 8 188
+ 20 1429
= 2534 0
+ 20 188
= 2536 2507
+ 96 11
+ 8 97
= 2538 2539
all 2540
spec 37 8 233
spec 2541 54 2542
spec 2537 0 2543
subst 2535 2275 1024 2505 2544
= 2486 28
refl 2472
law 2547
subst 2546 147 188 2163 2548
subst 2487 2533 1024 2545 2549
subst 2487 1024 10 2532 2550
subst 2487 10 290 2494 2551
mp 2473 2485 2552
mp 2437 2471 2553
mp 83 233 2554
intro 2555
gen 2556
mp 141 233 2557
intro 2558
dne 2559
intro 2560
gen 2561
mp 144 2469 2562
intro 2563
= 1845 130
imp 2565 83
all 2566
imp 2567 83
spec 2566 0 233
+ 1258 8
= 2570 147
= 0 119
refl 28
law 2573
subst 2572 28 8 233 2574
subst 2229 8 28 2575 2231
= 2570 0
+ 54 45
s 28
s 119
= 0 2580
= 2580 0
+ 45 54
+ 8 96
+ 2584 54
= 2585 0
+ 0 670
= 2533 2275
spec 37 0 233
spec 36 54 2589
spec 2588 20 2590
+ 0 2514
+ 8 2284
= 2593 11
= 97 2172
spec 18 20 233
spec 2595 54 2596
refl 2592
law 2598
subst 2594 2514 670 2597 2599
+ 2584 0
= 2601 2539
spec 26 0 233
spec 25 20 2603
spec 2602 54 2604
subst 2586 2592 2587 2600 2605
subst 2586 2587 2578 2591 2606
s 45
= 0 2585
+ 45 1
s 2610
+ 2584 1
s 2612
= 2613 147
add0 45
law 2615
refl 2611
law 2617
subst 2614 2610 45 2616 2618
addS 45 1
law 2620
subst 2586 2611 2608 2619 2621
refl 2583
law 2623
subst 2609 2583 2608 2622 2624
= 2580 147
spec 2595 0 2596
refl 2579
law 2628
subst 2626 28 45 2627 2629
subst 2582 2608 2583 2625 2630
subst 2582 2583 2578 2607 2631
subst 2581 2579 2578 2632 2629
+ 502 8
= 2634 0
+ 54 119
= 2636 188
refl 2507
law 2638
subst 2637 28 45 2627 2639
= 2268 2241
spec 2277 20 2278
spec 2641 0 2642
subst 2635 2507 2578 2640 2643
= 2570 16
= 1258 0
= 0 2284
= 2284 0
= 259 147
refl 225
law 2650
subst 2649 224 20 2323 2651
addS 20 1
law 2653
subst 2648 225 130 2652 2654
refl 2514
law 2656
subst 2647 2514 130 2655 2657
subst 2646 2514 670 2597 2658
refl 131
law 2660
subst 2645 130 670 2659 2661
subst 2577 2506 2578 2644 2662
subst 2577 2578 2579 2633 2663
subst 2571 28 8 2576 2664
mp 132 2569 2665
intro 2666
mp 2568 233 2667
intro 2668
gen 2669
mp 91 233 2670
intro 2671
dne 2672
intro 2673
gen 2674
gen 2675
mp 138 2564 2676
intro 2677
+ 199 96
+ 2679 0
= 2680 117
imp 2681 83
all 2682
imp 2683 83
+ 198 111
+ 2685 0
= 2686 2679
imp 2687 83
all 2688
imp 2689 83
+ 2679 11
= 2691 117
spec 2688 11 233
+ 2685 21
= 2694 2172
+ 199 8
= 0 199
+ 198 20
= 0 2698
refl 2696
law 2700
subst 2699 2696 111 233 2701
refl 111
law 2703
subst 2697 111 2696 2702 2704
+ 2698 0
= 2694 2706
= 0 2242
refl 97
law 2709
subst 2708 97 20 233 2710
subst 2220 20 97 2711 2226
= 2694 0
+ 96 199
+ 8 2714
+ 0 2715
+ 2696 97
+ 2698 2242
= 0 2718
= 2718 0
+ 8 199
+ 2721 2172
+ 20 198
+ 8 111
+ 2723 2724
= 2725 0
+ 0 2714
+ 8 2727
spec 2541 0 2542
spec 35 2714 2729
+ 199 2172
+ 8 2731
+ 198 2724
+ 20 2733
= 2734 28
= 2733 0
+ 0 2679
+ 8 2685
= 2738 11
+ 0 198
= 2071 2740
spec 18 199 233
spec 2741 96 2742
refl 2737
law 2744
subst 2739 2679 2714 2743 2745
+ 1914 11
+ 8 2021
= 2747 2748
all 2749
spec 37 199 233
spec 2750 0 2751
spec 2073 96 2752
subst 2736 2737 2727 2746 2753
refl 2732
law 2755
subst 2735 2731 2727 2754 2756
+ 2723 0
+ 20 2071
= 2758 2759
+ 119 0
= 2761 2538
all 2762
spec 26 8 233
spec 2763 199 2764
spec 2760 2172 2765
subst 2726 2732 2728 2757 2766
subst 2726 2728 2716 2730 2767
+ 2721 97
+ 2723 2242
= 2770 2758
refl 2769
law 2772
subst 2771 97 2172 2247 2773
+ 0 2242
= 2718 2775
spec 2741 8 2742
refl 2717
law 2778
subst 2776 2696 2721 2777 2779
subst 2720 2769 2722 2774 2780
subst 2720 2722 2716 2768 2781
subst 2719 2717 2716 2782 2779
+ 2714 16
+ 111 198
+ 2785 237
= 2786 0
+ 0 2721
+ 96 2788
+ 8 2723
+ 111 2790
= 2791 0
+ 96 2721
+ 0 2793
+ 111 2723
+ 8 2795
= 2796 11
+ 111 28
+ 20 112
= 2798 2799
spec 2257 8 2258
spec 2800 199 2801
refl 2794
law 2803
subst 2797 2793 2715 2802 2804
+ 111 11
+ 8 112
= 2806 2807
spec 2257 0 2258
spec 2808 2721 2809
subst 2792 2794 2716 2805 2810
+ 199 16
+ 96 2812
+ 198 237
+ 111 2814
= 2815 112
= 2814 0
+ 0 2696
+ 8 2698
= 2819 11
refl 2818
law 2821
subst 2820 2696 2721 2777 2822
spec 2073 8 2752
subst 2817 2818 2788 2823 2824
refl 2813
law 2826
subst 2816 2812 2788 2825 2827
+ 2785 0
+ 111 2071
= 2829 2830
+ 2696 0
= 2832 2254
all 2833
spec 26 96 233
spec 2834 199 2835
spec 2831 16 2836
subst 2787 2813 2789 2828 2837
subst 2787 2789 2716 2811 2838
+ 2714 11
+ 2785 21
= 2841 2829
refl 2840
law 2843
subst 2842 11 16 2502 2844
+ 0 21
= 2694 2846
refl 2691
law 2848
subst 2847 2679 2714 2743 2849
subst 2713 2840 2784 2845 2850
subst 2713 2784 2716 2839 2851
subst 2713 2716 2717 2783 2852
subst 2707 97 20 2712 2853
subst 2695 2696 111 2705 2854
mp 2692 2693 2855
intro 2856
mp 2690 233 2857
intro 2858
gen 2859
mp 100 233 2860
intro 2861
dne 2862
mp 2684 233 2863
intro 2864
gen 2865
mp 115 233 2866
intro 2867
dne 2868
intro 2869
intro 2870
gen 2871
gen 2872
gen 2873
gen 2874
mp 129 2678 2875
intro 2876
= 112 20
imp 2878 83
all 2879
imp 2880 83
= 1968 96
imp 2882 83
all 2883
imp 2884 83
= 2806 20
spec 2883 11 233
+ 199 21
= 2888 0
= 2888 16
= 0 111
+ 199 20
= 0 2892
refl 2242
law 2894
subst 2893 2242 96 233 2895
refl 96
law 2897
subst 2891 96 2242 2896 2898
+ 0 2724
+ 2242 0
+ 2892 8
= 0 2902
= 2902 0
+ 2724 0
+ 20 199
+ 2906 8
= 2907 0
+ 8 2097
spec 35 111 2729
+ 20 2696
= 2911 28
spec 1970 0 1971
refl 2807
law 2914
subst 2912 112 2097 2913 2915
+ 2906 0
+ 20 1968
= 2917 2918
spec 2763 111 2764
spec 2919 0 2920
subst 2908 2807 2909 2916 2921
subst 2908 2909 2900 2910 2922
= 2902 16
spec 1970 8 1971
refl 2901
law 2926
subst 2924 2242 2724 2925 2927
subst 2904 2905 2900 2923 2928
subst 2903 2901 2900 2929 2927
+ 111 16
+ 199 237
= 2932 0
+ 8 2892
= 2934 11
refl 2775
law 2936
subst 2935 2242 2724 2925 2937
spec 2074 0 2075
spec 2256 8 2939
subst 2933 2775 2900 2938 2940
= 2888 1968
refl 2806
law 2943
subst 2942 11 16 2502 2944
subst 2889 2931 2900 2941 2945
subst 2889 2900 2901 2930 2946
subst 2890 2242 96 2899 2947
subst 2889 97 20 2712 2948
mp 2886 2887 2949
intro 2950
mp 2885 233 2951
intro 2952
gen 2953
mp 100 233 2954
intro 2955
dne 2956
mp 2881 233 2957
intro 2958
gen 2959
mp 100 233 2960
intro 2961
dne 2962
intro 2963
intro 2964
gen 2965
gen 2966
gen 2967
mp 110 2877 2968
intro 2969
= 290 0
spec 90 1 233
subst 658 8 0 233 863
mp 2971 2972 2973
intro 2974
intro 2975
gen 2976
gen 2977
mp 95 2970 2978
intro 2979
spec 84 0 233
mp 6 2981 2132
intro 2982
gen 2983
mp 87 2980 2984
intro 2985
* 180 8
= 2987 0
* 0 21
* 8 180
= 2990 0
* 0 20
+ 2992 64
* 8 96
* 8 20
+ 2994 2995
= 2996 0
+ 70 64
+ 1929 2995
= 2999 1931
spec 66 0 233
spec 65 8 3001
refl 2998
law 3003
subst 3000 64 59 3002 3004
+ 0 2995
= 2996 3006
spec 65 20 3001
refl 2993
law 3009
subst 3007 2992 70 3008 3010
subst 2997 2998 77 3005 3011
* 8 97
+ 2994 59
= 3013 3014
spec 74 0 233
spec 73 20 3016
spec 3015 8 3017
subst 2991 2993 77 3012 3018
* 180 0
* 0 180
= 3020 3021
spec 66 21 233
spec 3022 0 3023
subst 2988 2989 77 3019 3024
gen 3025
gen 3026
gen 3027
mp 81 2986 3028
intro 3029
* 20 2472
* 20 147
+ 69 3032
= 3031 3033
imp 72 3034
all 3035
* 8 2
* 8 1
+ 59 3038
= 3037 3039
ind 72
* 20 290
= 3042 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3046 3047
* 20 1
= 0 3049
mul0 8
law 3051
refl 3038
law 3053
subst 3050 3038 1 3052 3054
refl 3045
law 3056
subst 3048 1 3038 3055 3057
= 0 3046
add0 59
law 3060
subst 3059 3045 59 3061 3057
subst 3044 3045 3039 3058 3062
= 3042 70
refl 3037
law 3065
subst 3064 2 0 931 3066
subst 3043 59 3039 3063 3067
mp 3040 3041 3068
* 96 2486
= 3070 0
* 20 12
s 21
* 96 3073
= 3074 0
+ 68 20
* 96 21
+ 3077 96
= 3078 0
+ 71 20
* 96 20
+ 3081 1929
+ 3082 96
= 3083 0
+ 70 20
+ 69 3085
+ 1929 96
+ 3081 3087
+ 3081 0
= 3088 3089
* 96 9
= 0 3091
mulS 20 0
law 3093
refl 3032
law 3095
subst 3092 3032 3085 3094 3096
refl 3086
law 3098
subst 3090 3085 3032 3097 3099
+ 3082 0
+ 3081 1931
= 3101 3102
* 111 96
+ 3104 8
+ 3105 0
+ 3104 11
= 3106 3107
all 3108
spec 26 69 233
spec 3109 70 3110
spec 3103 20 3111
subst 3084 3086 3033 3100 3112
= 3078 2172
refl 3076
law 3115
subst 3114 68 71 233 3116
subst 3079 3080 3033 3113 3117
mulS 20 11
law 3119
subst 3075 3076 3033 3118 3120
* 96 0
= 3070 3122
addS 8 0
law 3124
refl 3031
law 3126
subst 3123 2472 12 3125 3127
subst 3071 3072 3033 3121 3128
intro 3129
gen 3130
mp 3036 3069 3131
gen 3132
gen 3133
mp 75 3030 3134
intro 3135
* 8 147
* 147 8
= 3137 3138
imp 65 3139
all 3140
* 0 1
= 3142 51
ind 65
= 3038 0
= 0 309
refl 51
law 3147
subst 3146 51 1 892 3148
mul0 0
law 3150
subst 3145 1 51 3149 3151
mp 3143 3144 3152
* 20 9
= 3154 0
+ 59 8
+ 69 20
= 3157 0
+ 64 8
* 9 20
= 0 3160
spec 62 0 233
spec 61 8 3162
refl 3138
law 3164
subst 3161 3138 3159 3163 3165
= 3157 45
refl 3156
law 3168
subst 3167 59 64 233 3169
subst 3158 3159 3138 3166 3170
mulS 8 0
law 3172
subst 3155 3156 3138 3171 3173
intro 3174
gen 3175
mp 3141 3153 3176
gen 3177
mp 67 3136 3178
intro 3179
* 9 147
+ 3137 147
= 3181 3182
imp 61 3183
all 3184
* 147 1
+ 3142 1
= 3186 3187
ind 61
* 9 1
= 3190 0
+ 3038 1
= 0 3192
add0 3142
law 3194
refl 3187
law 3196
subst 3193 3187 3142 3195 3197
= 0 3038
refl 3142
law 3200
subst 3199 3142 1 3151 3201
subst 835 3142 3187 3198 3202
mul0 147
law 3204
subst 3191 1 3187 3203 3205
mp 3188 3189 3206
* 130 9
= 3208 0
+ 58 9
* 130 8
+ 3211 130
= 3212 0
+ 60 9
+ 69 8
+ 3215 130
= 3216 0
+ 60 8
s 3218
+ 3215 20
s 3220
= 3221 0
+ 3156 0
s 3223
+ 3157 8
s 3225
= 3226 0
+ 3156 147
+ 3157 9
= 3229 2474
= 0 3154
refl 3137
law 3232
subst 3231 3137 3156 3173 3233
refl 3228
law 3235
subst 3230 3156 3137 3234 3236
= 0 3229
addS 3156 0
law 3239
subst 3238 3228 3224 3240 3236
subst 3227 3228 3182 3237 3241
= 3221 147
+ 3215 0
+ 3047 8
= 3244 3245
+ 3081 8
+ 3247 0
+ 3089 8
= 3248 3249
all 3250
spec 32 59 233
spec 3251 0 3252
spec 3246 8 3253
refl 3219
law 3255
subst 3243 3218 3223 3254 3256
subst 3222 3224 3182 3242 3257
addS 60 8
law 3259
subst 3217 3219 3182 3258 3260
= 3212 2478
refl 3210
law 3263
subst 3262 58 60 233 3264
subst 3213 3214 3182 3261 3265
mulS 9 0
law 3267
subst 3209 3210 3182 3266 3268
intro 3269
gen 3270
mp 3185 3207 3271
gen 3272
mp 63 3180 3273
intro 3274
* 54 147
= 3276 147
imp 56 3277
all 3278
* 54 1
= 3280 1
ind 56
mul0 54
law 3283
mp 3281 3282 3284
* 54 9
= 3286 0
+ 55 54
+ 302 54
= 3289 0
+ 55 1
s 3291
+ 302 1
s 3293
= 3294 0
s 55
s 302
= 3297 147
refl 3296
law 3299
subst 3298 55 0 233 3300
= 3294 147
add0 55
law 3303
refl 3292
law 3305
subst 3302 3291 55 3304 3306
subst 3295 3296 147 3301 3307
addS 55 1
law 3309
subst 3290 3292 147 3308 3310
mulS 54 0
law 3312
subst 3287 3288 147 3311 3313
intro 3314
gen 3315
mp 3279 3285 3316
mp 57 3275 3317
intro 3318
* 1 147
= 3320 1
imp 52 3321
all 3322
* 1 1
= 3324 1
ind 52
mul0 1
law 3327
mp 3325 3326 3328
* 1 9
= 3330 0
+ 309 1
= 3332 0
add0 51
law 3334
subst 3333 51 1 233 3335
mulS 1 0
law 3337
subst 3331 485 1 3336 3338
intro 3339
gen 3340
mp 3323 3329 3341
mp 53 3319 3342
intro 3343
= 97 28
= 96 20
imp 3345 3346
= 112 11
imp 3348 844
all 3349
spec 43 20 233
spec 3350 8 3351
spec 3347 0 3352
= 119 0
= 2584 0
spec 17 8 2147
subst 3355 16 11 3356 233
subst 3354 45 11 3357 2627
mp 39 3353 3358
intro 3359
gen 3360
gen 3361
gen 3362
mp 50 3344 3363
intro 3364
+ 20 147
= 3366 2472
imp 3367 40
imp 41 3368
all 3369
= 290 2
imp 3371 88
ind 41
subst 658 2 0 931 233
subst 179 290 0 3374 2493
intro 3375
mp 3372 3373 3376
= 2579 12
inj 28 11
law 3379
+ 96 9
= 3381 0
subst 3382 2472 12 3125 233
= 0 3381
addS 20 0
law 3385
refl 3366
law 3387
subst 3384 3366 2579 3386 3388
subst 2582 3366 12 3383 3389
mp 3378 3380 3390
mp 39 233 3391
intro 3392
intro 3393
gen 3394
mp 3370 3377 3395
gen 3396
gen 3397
mp 44 3365 3398
intro 3399
+ 96 21
= 3401 0
+ 180 8
= 3403 0
+ 237 0
+ 255 0
+ 20 97
= 3406 3407
spec 2763 20 2764
spec 3408 0 3409
= 3403 16
spec 2595 8 2596
refl 22
law 3413
subst 3411 21 237 3412 3414
subst 3404 3405 34 3410 3415
= 0 3403
+ 180 0
+ 96 28
= 3418 3419
= 2901 2806
all 3421
spec 26 20 233
spec 3422 8 3423
spec 3420 0 3424
subst 3417 22 23 3425 3414
subst 3402 22 34 3416 3426
gen 3427
gen 3428
gen 3429
mp 38 3400 3430
intro 3431
+ 20 16
+ 119 20
= 0 3434
spec 3422 0 3423
spec 2762 8 3436
refl 29
law 3438
subst 3435 29 3433 3437 3439
= 3401 97
refl 23
law 3442
subst 3441 11 16 2502 3443
subst 3402 3433 29 3440 3444
subst 3404 23 29 3445 3425
gen 3446
gen 3447
gen 3448
mp 33 3432 3449
intro 3450
+ 21 147
+ 20 2472
= 3452 3453
imp 24 3454
all 3455
+ 11 1
+ 8 2
= 3457 3458
ind 24
+ 21 1
= 3461 0
= 21 28
= 0 290
refl 2
law 3465
subst 3464 2 0 931 3466
refl 11
law 3468
subst 3463 0 2 3467 3469
add0 11
law 3471
subst 3462 11 3458 3470 3472
mp 3459 3460 3473
+ 180 9
= 3475 0
s 22
s 3403
= 3478 0
s 23
s 3401
= 3481 0
+ 20 12
+ 96 3073
= 3484 97
= 0 2486
subst 3486 2472 12 3125 2548
refl 3483
law 3488
subst 3485 12 2472 3487 3489
= 0 3484
addS 20 11
law 3492
subst 3491 3483 3480 3493 3489
subst 3482 3483 3453 3490 3494
= 3478 147
refl 3477
law 3497
subst 3496 22 23 233 3498
subst 3479 3480 3453 3495 3499
addS 21 0
law 3501
subst 3476 3477 3453 3500 3502
intro 3503
gen 3504
mp 3456 3474 3505
gen 3506
gen 3507
mp 27 3451 3508
intro 3509
+ 147 8
= 2472 3511
imp 17 3512
all 3513
= 2 5
ind 17
= 0 856
refl 5
law 3518
subst 3517 5 0 2132 3519
subst 2971 0 5 3520 931
mp 3515 3516 3521
= 3073 0
+ 9 20
= 0 3524
spec 14 0 233
spec 13 8 3526
refl 3511
law 3528
subst 3525 3511 293 3527 3529
= 3073 147
refl 12
law 3532
subst 3531 11 16 233 3533
subst 3523 293 3511 3530 3534
subst 2487 12 3511 3535 3125
intro 3536
gen 3537
mp 3514 3522 3538
gen 3539
mp 19 3510 3540
intro 3541
s 2472
= 1289 3543
imp 13 3544
all 3545
+ 147 1
= 3547 2152
ind 13
+ 9 1
= 3550 0
subst 2439 0 2 3467 2461
add0 147
law 3553
subst 3551 147 2152 3552 3554
mp 3548 3549 3555
s 10
s 2488
= 3558 0
s 12
s 3073
= 3561 147
refl 3560
law 3563
subst 3562 12 2472 3487 3564
= 3558 147
refl 3557
law 3567
subst 3566 10 12 233 3568
subst 3559 3560 3543 3565 3569
addS 9 0
law 3571
subst 1304 3557 3543 3570 3572
intro 3573
gen 3574
mp 3546 3556 3575
gen 3576
mp 15 3542 3577
intro 3578
+ 1 147
= 3580 147
imp 6 3581
all 3582
ind 6
mp 483 3584 869
+ 1 9
= 3586 0
s 5
s 856
= 3589 147
refl 3588
law 3591
subst 3590 5 0 233 3592
addS 1 0
law 3594
subst 3587 3588 147 3593 3595
intro 3596
gen 3597
mp 3583 3585 3598
mp 7 3579 3599
intro 3600
gen 931
mp 4 3601 3602"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → ((((Nat.succ (n1 + 0)) = (Nat.succ (n0 + 0))) → False) → (((((∀ n3 : Nat, ((((Nat.succ (n1 + 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n1 + 0)) + n3) = n2) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ 0)))) → ((((Nat.succ (n1 + 0)) = (Nat.succ (n0 + 0))) → False) → (((∃ n3 : Nat, (((Nat.succ (n1 + 0)) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2))) ∧ ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ (n1 + 0)) + n3) = n2)))))))))) :=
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
