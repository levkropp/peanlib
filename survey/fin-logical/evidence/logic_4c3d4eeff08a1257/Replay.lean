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
+ 0 17
s 18
+ 19 2
= 20 10
imp 21 6
all 22
imp 23 6
= 3 10
imp 25 6
all 26
imp 27 6
imp 24 28
imp 28 24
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
gen 1899
gen 1900
gen 1901
intro 1902
mp 234 236 233
mp 166 233 1904
intro 1905
dne 1906
intro 1907
gen 1908
gen 1909
mp 223 1903 1910
intro 1911
v n7
* 1913 8
+ 1914 199
* 198 8
+ 1916 111
+ 1915 1917
= 1918 0
* 200 0
+ 1920 202
+ 1913 198
* 1922 8
+ 199 111
+ 1923 1924
= 1925 0
+ 70 202
* 96 8
+ 1928 1924
+ 1928 0
= 1929 1930
refl 1927
law 1932
subst 1931 202 8 233 1933
+ 64 1924
= 1925 1935
refl 1921
law 1937
subst 1936 200 20 233 1938
subst 1926 1927 209 1934 1939
* 0 199
* 0 198
+ 1942 276
+ 1941 1943
= 0 1925
+ 1941 1942
+ 1946 276
* 8 198
* 8 1913
+ 1948 1949
+ 1950 0
+ 1949 0
+ 1948 1952
= 1951 1953
* 20 1913
+ 1955 8
+ 1956 0
+ 1955 11
= 1957 1958
all 1959
spec 26 1941 233
spec 1960 1942 1961
spec 1954 276 1962
+ 1946 202
+ 1950 1924
= 1965 1951
+ 199 0
+ 0 199
= 1967 1968
spec 18 111 233
spec 1969 96 1970
refl 1964
law 1972
subst 1966 202 276 1971 1973
+ 0 1924
= 1925 1975
= 1923 0
+ 199 198
* 1978 0
+ 198 1913
* 1980 8
= 1981 0
+ 206 204
+ 1916 1914
= 1984 0
+ 1941 204
+ 1948 1914
+ 1948 0
= 1987 1988
* 1913 0
* 0 1913
= 1990 1991
spec 66 198 233
spec 1992 0 1993
refl 1986
law 1995
subst 1989 204 1942 1994 1996
+ 0 1914
= 1984 1998
= 204 1942
spec 66 199 233
spec 2000 0 2001
refl 1983
law 2003
subst 1999 206 1941 2002 2004
subst 1985 1986 1946 1997 2005
* 1980 0
+ 204 1990
= 2007 2008
+ 1913 8
* 2010 0
+ 1990 59
= 2011 2012
all 2013
spec 80 199 233
spec 2014 198 2015
spec 2009 0 2016
subst 1982 1983 1946 2006 2017
= 1923 64
+ 1913 0
+ 0 1913
= 2020 2021
spec 18 198 233
spec 2022 199 2023
refl 1920
law 2025
subst 2019 200 1978 2024 2026
subst 1977 1979 1946 2018 2027
subst 1976 1920 1946 2028 1938
subst 1926 1964 1947 1974 2029
subst 1926 1947 1944 1963 2030
subst 1945 1921 1944 2031 1938
+ 1942 111
+ 1941 96
+ 2033 2034
+ 1949 199
+ 1948 111
+ 2036 2037
= 2038 0
+ 1941 276
+ 1942 2040
+ 1949 1988
= 2042 1953
v n8
* 20 2044
+ 2045 11
+ 2045 0
+ 8 2047
= 2046 2048
all 2049
spec 37 1942 233
spec 2050 1941 2051
spec 2043 276 2052
+ 111 2034
+ 1942 2054
+ 199 2037
+ 1949 2056
= 2057 1952
= 2056 0
+ 1941 202
+ 1948 1924
= 2061 1988
refl 2060
law 2063
subst 2062 202 276 1971 2064
+ 199 1988
+ 1948 1967
= 2066 2067
+ 198 11
+ 198 0
+ 8 2070
= 2069 2071
all 2072
spec 37 111 233
spec 2073 1941 2074
spec 2068 96 2075
subst 2059 2060 2040 2065 2076
refl 2055
law 2078
subst 2058 2054 2040 2077 2079
+ 2036 0
+ 1949 1967
= 2081 2082
+ 2045 8
+ 2084 0
= 2085 2046
all 2086
spec 26 1942 233
spec 2087 111 2088
spec 2083 2034 2089
subst 2039 2055 2041 2080 2090
subst 2039 2041 1944 2053 2091
+ 2033 207
+ 2036 1917
= 2094 2081
+ 0 111
= 1917 2096
refl 207
law 2098
subst 2097 206 1941 2002 2099
refl 2093
law 2101
subst 2095 207 2034 2100 2102
+ 0 1917
= 1918 2104
= 1915 1968
refl 205
law 2107
subst 2106 204 1942 1994 2108
refl 208
law 2110
subst 2105 205 2033 2109 2111
subst 1919 2093 2035 2103 2112
subst 1919 2035 1944 2092 2113
subst 1919 1944 1921 2032 2114
subst 1919 1921 209 1940 2115
intro 2116
intro 2117
gen 2118
gen 2119
gen 2120
gen 2121
gen 2122
gen 2123
gen 2124
mp 219 1912 2125
intro 2126
+ 319 8
= 0 2128
= 2128 0
spec 6 0 233
= 2128 16
refl 192
law 2133
subst 2132 191 1 871 2134
subst 2130 5 0 2131 2135
subst 2129 192 0 2136 2134
subst 179 0 192 2137 233
intro 2138
gen 2139
gen 2140
gen 2141
mp 197 2127 2142
intro 2143
+ 0 54
spec 18 0 233
spec 17 54 2146
+ 8 54
= 0 2148
= 2148 0
s 2
= 291 147
refl 2151
law 2153
subst 2152 2 0 931 2154
addS 0 1
law 2156
subst 2150 2151 147 2155 2157
refl 2145
law 2159
subst 2149 2145 147 2158 2160
subst 1407 2145 188 2147 2161
gen 2162
mp 190 2144 2163
intro 2164
= 202 0
= 255 28
refl 237
law 2168
subst 2167 20 0 233 2169
+ 0 96
= 202 2171
refl 180
law 2173
subst 2172 96 8 233 2174
subst 2166 237 11 2170 2175
intro 2176
intro 2177
gen 2178
gen 2179
gen 2180
gen 2181
mp 187 2165 2182
intro 2183
= 0 8
imp 2185 83
spec 169 0 233
spec 168 8 2187
imp 105 83
= 11 96
imp 2190 83
all 2191
imp 2192 83
imp 2189 2193
spec 160 8 233
spec 2194 0 2195
mp 154 2196 233
mp 158 2188 2197
imp 179 105
spec 94 8 233
spec 2199 0 2200
refl 0
law 2202
subst 2185 0 8 233 2203
mp 88 2201 2204
mp 92 233 2205
intro 2206
mp 2186 2198 2207
intro 2208
gen 2209
gen 2210
mp 177 2184 2211
intro 2212
spec 152 0 233
mp 146 2214 233
spec 1858 0 233
+ 1417 8
= 2217 0
= 0 96
= 0 117
refl 119
law 2221
subst 2220 119 20 233 2222
refl 20
law 2224
subst 2219 20 119 2223 2225
= 2217 112
= 0 20
refl 8
law 2229
subst 2228 8 147 233 2230
+ 54 2171
+ 96 147
+ 111 9
= 0 2234
= 2234 0
+ 96 188
+ 111 1429
= 2238 0
+ 54 97
+ 111 8
+ 54 2241
= 2242 188
= 112 2096
spec 18 96 233
spec 2244 0 2245
refl 2240
law 2247
subst 2243 97 2171 2246 2248
+ 111 188
+ 54 112
= 2250 2251
+ 199 11
+ 8 1967
= 2253 2254
all 2255
spec 37 96 233
spec 2256 54 2257
spec 2252 0 2258
subst 2239 2240 2232 2249 2259
= 2234 112
refl 2233
law 2262
subst 2261 147 188 2162 2263
subst 2236 2237 2232 2260 2264
subst 2235 2233 2232 2265 2263
+ 502 0
+ 54 111
+ 2268 8
= 2269 0
+ 2268 0
= 2271 2251
+ 1429 0
+ 54 11
= 2273 2274
all 2275
spec 26 54 233
spec 2276 96 2277
spec 2272 0 2278
subst 2270 2240 2232 2249 2279
= 2217 16
= 1417 0
+ 96 54
spec 2244 54 2245
+ 111 54
= 0 2285
= 2285 0
= 544 147
add0 96
law 2289
refl 259
law 2291
subst 2288 258 96 2290 2292
addS 96 1
law 2294
subst 2287 259 1258 2293 2295
refl 2283
law 2297
subst 2286 2283 1258 2296 2298
subst 2282 2283 502 2284 2299
refl 1845
law 2301
subst 2281 1258 502 2300 2302
subst 2218 2267 2232 2280 2303
subst 2218 2232 2233 2266 2304
subst 2227 147 8 2231 2305
subst 2218 119 20 2226 2306
mp 1846 2216 2307
intro 2308
mp 1860 233 2309
intro 2310
gen 2311
mp 150 2215 2312
intro 2313
dne 2314
mp 1849 233 2315
intro 2316
= 96 97
subst 2185 0 1 233 2203
= 0 258
add0 20
law 2321
refl 224
law 2323
subst 2320 224 20 2322 2324
subst 2318 1 0 2319 2325
subst 1153 28 8 233 2326
mp 40 233 2327
intro 2328
dne 2329
mp 1849 233 2330
intro 2331
mp 146 2317 2332
intro 2333
dne 2334
mp 1849 233 2335
intro 2336
gen 2337
mp 91 233 2338
intro 2339
dne 2340
intro 2341
intro 2342
gen 2343
gen 2344
mp 170 2213 2345
intro 2346
= 11 130
imp 2348 83
all 2349
imp 2350 83
imp 220 2351
all 2352
imp 160 2353
all 2354
imp 86 83
= 11 1
imp 2357 83
all 2358
imp 2359 83
imp 2356 2360
all 2361
ind 160
spec 86 0 233
mp 86 233 2364
intro 2365
dne 2366
intro 2367
gen 2368
mp 2362 2363 2369
= 28 1258
imp 2371 83
all 2372
imp 2373 83
= 11 1417
imp 2375 83
all 2376
imp 2377 83
spec 137 0 233
spec 136 20 2379
= 112 8
imp 2381 83
all 2382
imp 2383 83
imp 2384 83
= 11 111
imp 2386 83
all 2387
imp 2388 83
imp 2385 2389
spec 2390 0 233
= 1856 8
imp 2392 83
all 2393
imp 2394 83
= 1856 9
imp 2396 83
all 2397
imp 2398 83
imp 2384 2399
spec 137 20 233
spec 2400 0 2401
mp 105 2402 233
subst 2395 147 8 2231 2403
mp 1849 233 2404
intro 2405
mp 2189 2391 2406
mp 2193 2380 2407
subst 2378 147 8 2231 2408
mp 2374 233 2409
intro 2410
gen 2411
mp 150 2215 2412
intro 2413
dne 2414
mp 2351 233 2415
intro 2416
= 11 1258
imp 2418 83
all 2419
imp 2420 83
spec 86 9 233
subst 2421 1 0 2319 2422
mp 2351 233 2423
intro 2424
mp 146 2417 2425
intro 2426
dne 2427
intro 2428
gen 2429
intro 2430
gen 2431
mp 2355 2370 2432
mp 161 2347 2433
intro 2434
= 147 1
imp 2436 83
= 9 147
imp 2438 83
all 2439
imp 2440 83
imp 2437 2441
imp 152 2442
all 2443
imp 910 83
= 1 147
imp 2446 83
all 2447
imp 2448 83
imp 2445 2449
ind 152
mp 910 233 916
intro 2452
dne 2453
intro 2454
mp 2450 2451 2455
= 147 147
spec 2439 0 233
refl 147
law 2459
mp 2457 2458 2460
intro 2461
intro 2462
intro 2463
gen 2464
mp 2444 2456 2465
mp 153 2435 2466
intro 2467
nz 0
law 2469
+ 8 147
= 2471 290
+ 0 9
= 2473 2
= 9 1
imp 2474 2475
+ 0 130
= 2477 16
= 130 8
imp 2478 2479
all 2480
spec 49 147 233
spec 2481 1 2482
spec 2476 8 2483
+ 20 9
= 2485 0
+ 130 8
= 2487 0
= 0 224
refl 290
law 2490
subst 2489 290 8 863 2491
subst 2488 8 290 2492 233
= 0 2487
+ 670 8
= 2495 0
+ 54 21
= 2497 188
= 28 45
spec 18 8 233
spec 2499 0 2500
refl 2274
law 2502
subst 2498 11 16 2501 2503
+ 670 0
+ 54 28
= 2505 2506
spec 2276 8 2277
spec 2507 0 2508
subst 2496 2274 1024 2504 2509
= 2487 16
spec 2499 54 2500
+ 20 54
= 0 2513
= 2513 0
= 225 147
refl 291
law 2517
subst 2516 290 8 863 2518
addS 8 1
law 2520
subst 2515 291 9 2519 2521
refl 2148
law 2523
subst 2514 2148 9 2522 2524
subst 1412 2148 1429 2512 2525
refl 10
law 2527
subst 2511 9 1429 2526 2528
subst 2488 2273 1024 2510 2529
subst 2494 10 1024 2530 2528
+ 8 188
+ 20 1429
= 2533 0
+ 20 188
= 2535 2506
+ 96 11
+ 8 97
= 2537 2538
all 2539
spec 37 8 233
spec 2540 54 2541
spec 2536 0 2542
subst 2534 2274 1024 2504 2543
= 2485 28
refl 2471
law 2546
subst 2545 147 188 2162 2547
subst 2486 2532 1024 2544 2548
subst 2486 1024 10 2531 2549
subst 2486 10 290 2493 2550
mp 2472 2484 2551
mp 2436 2470 2552
mp 83 233 2553
intro 2554
gen 2555
mp 141 233 2556
intro 2557
dne 2558
intro 2559
gen 2560
mp 144 2468 2561
intro 2562
= 1845 130
imp 2564 83
all 2565
imp 2566 83
spec 2565 0 233
+ 1258 8
= 2569 147
= 0 119
refl 28
law 2572
subst 2571 28 8 233 2573
subst 2228 8 28 2574 2230
= 2569 0
+ 54 45
s 28
s 119
= 0 2579
= 2579 0
+ 45 54
+ 8 96
+ 2583 54
= 2584 0
+ 0 670
= 2532 2274
spec 37 0 233
spec 36 54 2588
spec 2587 20 2589
+ 0 2513
+ 8 2283
= 2592 11
= 97 2171
spec 18 20 233
spec 2594 54 2595
refl 2591
law 2597
subst 2593 2513 670 2596 2598
+ 2583 0
= 2600 2538
spec 26 0 233
spec 25 20 2602
spec 2601 54 2603
subst 2585 2591 2586 2599 2604
subst 2585 2586 2577 2590 2605
s 45
= 0 2584
+ 45 1
s 2609
+ 2583 1
s 2611
= 2612 147
add0 45
law 2614
refl 2610
law 2616
subst 2613 2609 45 2615 2617
addS 45 1
law 2619
subst 2585 2610 2607 2618 2620
refl 2582
law 2622
subst 2608 2582 2607 2621 2623
= 2579 147
spec 2594 0 2595
refl 2578
law 2627
subst 2625 28 45 2626 2628
subst 2581 2607 2582 2624 2629
subst 2581 2582 2577 2606 2630
subst 2580 2578 2577 2631 2628
+ 502 8
= 2633 0
+ 54 119
= 2635 188
refl 2506
law 2637
subst 2636 28 45 2626 2638
= 2267 2240
spec 2276 20 2277
spec 2640 0 2641
subst 2634 2506 2577 2639 2642
= 2569 16
= 1258 0
= 0 2283
= 2283 0
= 259 147
refl 225
law 2649
subst 2648 224 20 2322 2650
addS 20 1
law 2652
subst 2647 225 130 2651 2653
refl 2513
law 2655
subst 2646 2513 130 2654 2656
subst 2645 2513 670 2596 2657
refl 131
law 2659
subst 2644 130 670 2658 2660
subst 2576 2505 2577 2643 2661
subst 2576 2577 2578 2632 2662
subst 2570 28 8 2575 2663
mp 132 2568 2664
intro 2665
mp 2567 233 2666
intro 2667
gen 2668
mp 91 233 2669
intro 2670
dne 2671
intro 2672
gen 2673
gen 2674
mp 138 2563 2675
intro 2676
+ 199 96
+ 2678 0
= 2679 117
imp 2680 83
all 2681
imp 2682 83
+ 198 111
+ 2684 0
= 2685 2678
imp 2686 83
all 2687
imp 2688 83
+ 2678 11
= 2690 117
spec 2687 11 233
+ 2684 21
= 2693 2171
+ 199 8
= 0 199
+ 198 20
= 0 2697
refl 2695
law 2699
subst 2698 2695 111 233 2700
refl 111
law 2702
subst 2696 111 2695 2701 2703
+ 2697 0
= 2693 2705
= 0 2241
refl 97
law 2708
subst 2707 97 20 233 2709
subst 2219 20 97 2710 2225
= 2693 0
+ 96 199
+ 8 2713
+ 0 2714
+ 2695 97
+ 2697 2241
= 0 2717
= 2717 0
+ 8 199
+ 2720 2171
+ 20 198
+ 8 111
+ 2722 2723
= 2724 0
+ 0 2713
+ 8 2726
spec 2540 0 2541
spec 35 2713 2728
+ 199 2171
+ 8 2730
+ 198 2723
+ 20 2732
= 2733 28
= 2732 0
+ 0 2678
+ 8 2684
= 2737 11
+ 0 198
= 2070 2739
spec 18 199 233
spec 2740 96 2741
refl 2736
law 2743
subst 2738 2678 2713 2742 2744
+ 1913 11
+ 8 2020
= 2746 2747
all 2748
spec 37 199 233
spec 2749 0 2750
spec 2072 96 2751
subst 2735 2736 2726 2745 2752
refl 2731
law 2754
subst 2734 2730 2726 2753 2755
+ 2722 0
+ 20 2070
= 2757 2758
+ 119 0
= 2760 2537
all 2761
spec 26 8 233
spec 2762 199 2763
spec 2759 2171 2764
subst 2725 2731 2727 2756 2765
subst 2725 2727 2715 2729 2766
+ 2720 97
+ 2722 2241
= 2769 2757
refl 2768
law 2771
subst 2770 97 2171 2246 2772
+ 0 2241
= 2717 2774
spec 2740 8 2741
refl 2716
law 2777
subst 2775 2695 2720 2776 2778
subst 2719 2768 2721 2773 2779
subst 2719 2721 2715 2767 2780
subst 2718 2716 2715 2781 2778
+ 2713 16
+ 111 198
+ 2784 237
= 2785 0
+ 0 2720
+ 96 2787
+ 8 2722
+ 111 2789
= 2790 0
+ 96 2720
+ 0 2792
+ 111 2722
+ 8 2794
= 2795 11
+ 111 28
+ 20 112
= 2797 2798
spec 2256 8 2257
spec 2799 199 2800
refl 2793
law 2802
subst 2796 2792 2714 2801 2803
+ 111 11
+ 8 112
= 2805 2806
spec 2256 0 2257
spec 2807 2720 2808
subst 2791 2793 2715 2804 2809
+ 199 16
+ 96 2811
+ 198 237
+ 111 2813
= 2814 112
= 2813 0
+ 0 2695
+ 8 2697
= 2818 11
refl 2817
law 2820
subst 2819 2695 2720 2776 2821
spec 2072 8 2751
subst 2816 2817 2787 2822 2823
refl 2812
law 2825
subst 2815 2811 2787 2824 2826
+ 2784 0
+ 111 2070
= 2828 2829
+ 2695 0
= 2831 2253
all 2832
spec 26 96 233
spec 2833 199 2834
spec 2830 16 2835
subst 2786 2812 2788 2827 2836
subst 2786 2788 2715 2810 2837
+ 2713 11
+ 2784 21
= 2840 2828
refl 2839
law 2842
subst 2841 11 16 2501 2843
+ 0 21
= 2693 2845
refl 2690
law 2847
subst 2846 2678 2713 2742 2848
subst 2712 2839 2783 2844 2849
subst 2712 2783 2715 2838 2850
subst 2712 2715 2716 2782 2851
subst 2706 97 20 2711 2852
subst 2694 2695 111 2704 2853
mp 2691 2692 2854
intro 2855
mp 2689 233 2856
intro 2857
gen 2858
mp 100 233 2859
intro 2860
dne 2861
mp 2683 233 2862
intro 2863
gen 2864
mp 115 233 2865
intro 2866
dne 2867
intro 2868
intro 2869
gen 2870
gen 2871
gen 2872
gen 2873
mp 129 2677 2874
intro 2875
= 112 20
imp 2877 83
all 2878
imp 2879 83
= 1967 96
imp 2881 83
all 2882
imp 2883 83
= 2805 20
spec 2882 11 233
+ 199 21
= 2887 0
= 2887 16
= 0 111
+ 199 20
= 0 2891
refl 2241
law 2893
subst 2892 2241 96 233 2894
refl 96
law 2896
subst 2890 96 2241 2895 2897
+ 0 2723
+ 2241 0
+ 2891 8
= 0 2901
= 2901 0
+ 2723 0
+ 20 199
+ 2905 8
= 2906 0
+ 8 2096
spec 35 111 2728
+ 20 2695
= 2910 28
spec 1969 0 1970
refl 2806
law 2913
subst 2911 112 2096 2912 2914
+ 2905 0
+ 20 1967
= 2916 2917
spec 2762 111 2763
spec 2918 0 2919
subst 2907 2806 2908 2915 2920
subst 2907 2908 2899 2909 2921
= 2901 16
spec 1969 8 1970
refl 2900
law 2925
subst 2923 2241 2723 2924 2926
subst 2903 2904 2899 2922 2927
subst 2902 2900 2899 2928 2926
+ 111 16
+ 199 237
= 2931 0
+ 8 2891
= 2933 11
refl 2774
law 2935
subst 2934 2241 2723 2924 2936
spec 2073 0 2074
spec 2255 8 2938
subst 2932 2774 2899 2937 2939
= 2887 1967
refl 2805
law 2942
subst 2941 11 16 2501 2943
subst 2888 2930 2899 2940 2944
subst 2888 2899 2900 2929 2945
subst 2889 2241 96 2898 2946
subst 2888 97 20 2711 2947
mp 2885 2886 2948
intro 2949
mp 2884 233 2950
intro 2951
gen 2952
mp 100 233 2953
intro 2954
dne 2955
mp 2880 233 2956
intro 2957
gen 2958
mp 100 233 2959
intro 2960
dne 2961
intro 2962
intro 2963
gen 2964
gen 2965
gen 2966
mp 110 2876 2967
intro 2968
= 290 0
spec 90 1 233
subst 658 8 0 233 863
mp 2970 2971 2972
intro 2973
intro 2974
gen 2975
gen 2976
mp 95 2969 2977
intro 2978
spec 84 0 233
mp 6 2980 2131
intro 2981
gen 2982
mp 87 2979 2983
intro 2984
* 180 8
= 2986 0
* 0 21
* 8 180
= 2989 0
* 0 20
+ 2991 64
* 8 96
* 8 20
+ 2993 2994
= 2995 0
+ 70 64
+ 1928 2994
= 2998 1930
spec 66 0 233
spec 65 8 3000
refl 2997
law 3002
subst 2999 64 59 3001 3003
+ 0 2994
= 2995 3005
spec 65 20 3000
refl 2992
law 3008
subst 3006 2991 70 3007 3009
subst 2996 2997 77 3004 3010
* 8 97
+ 2993 59
= 3012 3013
spec 74 0 233
spec 73 20 3015
spec 3014 8 3016
subst 2990 2992 77 3011 3017
* 180 0
* 0 180
= 3019 3020
spec 66 21 233
spec 3021 0 3022
subst 2987 2988 77 3018 3023
gen 3024
gen 3025
gen 3026
mp 81 2985 3027
intro 3028
* 20 2471
* 20 147
+ 69 3031
= 3030 3032
imp 72 3033
all 3034
* 8 2
* 8 1
+ 59 3037
= 3036 3038
ind 72
* 20 290
= 3041 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3045 3046
* 20 1
= 0 3048
mul0 8
law 3050
refl 3037
law 3052
subst 3049 3037 1 3051 3053
refl 3044
law 3055
subst 3047 1 3037 3054 3056
= 0 3045
add0 59
law 3059
subst 3058 3044 59 3060 3056
subst 3043 3044 3038 3057 3061
= 3041 70
refl 3036
law 3064
subst 3063 2 0 931 3065
subst 3042 59 3038 3062 3066
mp 3039 3040 3067
* 96 2485
= 3069 0
* 20 12
s 21
* 96 3072
= 3073 0
+ 68 20
* 96 21
+ 3076 96
= 3077 0
+ 71 20
* 96 20
+ 3080 1928
+ 3081 96
= 3082 0
+ 70 20
+ 69 3084
+ 1928 96
+ 3080 3086
+ 3080 0
= 3087 3088
* 96 9
= 0 3090
mulS 20 0
law 3092
refl 3031
law 3094
subst 3091 3031 3084 3093 3095
refl 3085
law 3097
subst 3089 3084 3031 3096 3098
+ 3081 0
+ 3080 1930
= 3100 3101
* 111 96
+ 3103 8
+ 3104 0
+ 3103 11
= 3105 3106
all 3107
spec 26 69 233
spec 3108 70 3109
spec 3102 20 3110
subst 3083 3085 3032 3099 3111
= 3077 2171
refl 3075
law 3114
subst 3113 68 71 233 3115
subst 3078 3079 3032 3112 3116
mulS 20 11
law 3118
subst 3074 3075 3032 3117 3119
* 96 0
= 3069 3121
addS 8 0
law 3123
refl 3030
law 3125
subst 3122 2471 12 3124 3126
subst 3070 3071 3032 3120 3127
intro 3128
gen 3129
mp 3035 3068 3130
gen 3131
gen 3132
mp 75 3029 3133
intro 3134
* 8 147
* 147 8
= 3136 3137
imp 65 3138
all 3139
* 0 1
= 3141 51
ind 65
= 3037 0
= 0 309
refl 51
law 3146
subst 3145 51 1 892 3147
mul0 0
law 3149
subst 3144 1 51 3148 3150
mp 3142 3143 3151
* 20 9
= 3153 0
+ 59 8
+ 69 20
= 3156 0
+ 64 8
* 9 20
= 0 3159
spec 62 0 233
spec 61 8 3161
refl 3137
law 3163
subst 3160 3137 3158 3162 3164
= 3156 45
refl 3155
law 3167
subst 3166 59 64 233 3168
subst 3157 3158 3137 3165 3169
mulS 8 0
law 3171
subst 3154 3155 3137 3170 3172
intro 3173
gen 3174
mp 3140 3152 3175
gen 3176
mp 67 3135 3177
intro 3178
* 9 147
+ 3136 147
= 3180 3181
imp 61 3182
all 3183
* 147 1
+ 3141 1
= 3185 3186
ind 61
* 9 1
= 3189 0
+ 3037 1
= 0 3191
add0 3141
law 3193
refl 3186
law 3195
subst 3192 3186 3141 3194 3196
= 0 3037
refl 3141
law 3199
subst 3198 3141 1 3150 3200
subst 835 3141 3186 3197 3201
mul0 147
law 3203
subst 3190 1 3186 3202 3204
mp 3187 3188 3205
* 130 9
= 3207 0
+ 58 9
* 130 8
+ 3210 130
= 3211 0
+ 60 9
+ 69 8
+ 3214 130
= 3215 0
+ 60 8
s 3217
+ 3214 20
s 3219
= 3220 0
+ 3155 0
s 3222
+ 3156 8
s 3224
= 3225 0
+ 3155 147
+ 3156 9
= 3228 2473
= 0 3153
refl 3136
law 3231
subst 3230 3136 3155 3172 3232
refl 3227
law 3234
subst 3229 3155 3136 3233 3235
= 0 3228
addS 3155 0
law 3238
subst 3237 3227 3223 3239 3235
subst 3226 3227 3181 3236 3240
= 3220 147
+ 3214 0
+ 3046 8
= 3243 3244
+ 3080 8
+ 3246 0
+ 3088 8
= 3247 3248
all 3249
spec 32 59 233
spec 3250 0 3251
spec 3245 8 3252
refl 3218
law 3254
subst 3242 3217 3222 3253 3255
subst 3221 3223 3181 3241 3256
addS 60 8
law 3258
subst 3216 3218 3181 3257 3259
= 3211 2477
refl 3209
law 3262
subst 3261 58 60 233 3263
subst 3212 3213 3181 3260 3264
mulS 9 0
law 3266
subst 3208 3209 3181 3265 3267
intro 3268
gen 3269
mp 3184 3206 3270
gen 3271
mp 63 3179 3272
intro 3273
* 54 147
= 3275 147
imp 56 3276
all 3277
* 54 1
= 3279 1
ind 56
mul0 54
law 3282
mp 3280 3281 3283
* 54 9
= 3285 0
+ 55 54
+ 302 54
= 3288 0
+ 55 1
s 3290
+ 302 1
s 3292
= 3293 0
s 55
s 302
= 3296 147
refl 3295
law 3298
subst 3297 55 0 233 3299
= 3293 147
add0 55
law 3302
refl 3291
law 3304
subst 3301 3290 55 3303 3305
subst 3294 3295 147 3300 3306
addS 55 1
law 3308
subst 3289 3291 147 3307 3309
mulS 54 0
law 3311
subst 3286 3287 147 3310 3312
intro 3313
gen 3314
mp 3278 3284 3315
mp 57 3274 3316
intro 3317
* 1 147
= 3319 1
imp 52 3320
all 3321
* 1 1
= 3323 1
ind 52
mul0 1
law 3326
mp 3324 3325 3327
* 1 9
= 3329 0
+ 309 1
= 3331 0
add0 51
law 3333
subst 3332 51 1 233 3334
mulS 1 0
law 3336
subst 3330 485 1 3335 3337
intro 3338
gen 3339
mp 3322 3328 3340
mp 53 3318 3341
intro 3342
= 97 28
= 96 20
imp 3344 3345
= 112 11
imp 3347 844
all 3348
spec 43 20 233
spec 3349 8 3350
spec 3346 0 3351
= 119 0
= 2583 0
spec 17 8 2146
subst 3354 16 11 3355 233
subst 3353 45 11 3356 2626
mp 39 3352 3357
intro 3358
gen 3359
gen 3360
gen 3361
mp 50 3343 3362
intro 3363
+ 20 147
= 3365 2471
imp 3366 40
imp 41 3367
all 3368
= 290 2
imp 3370 88
ind 41
subst 658 2 0 931 233
subst 179 290 0 3373 2492
intro 3374
mp 3371 3372 3375
= 2578 12
inj 28 11
law 3378
+ 96 9
= 3380 0
subst 3381 2471 12 3124 233
= 0 3380
addS 20 0
law 3384
refl 3365
law 3386
subst 3383 3365 2578 3385 3387
subst 2581 3365 12 3382 3388
mp 3377 3379 3389
mp 39 233 3390
intro 3391
intro 3392
gen 3393
mp 3369 3376 3394
gen 3395
gen 3396
mp 44 3364 3397
intro 3398
+ 96 21
= 3400 0
+ 180 8
= 3402 0
+ 237 0
+ 255 0
+ 20 97
= 3405 3406
spec 2762 20 2763
spec 3407 0 3408
= 3402 16
spec 2594 8 2595
refl 22
law 3412
subst 3410 21 237 3411 3413
subst 3403 3404 34 3409 3414
= 0 3402
+ 180 0
+ 96 28
= 3417 3418
= 2900 2805
all 3420
spec 26 20 233
spec 3421 8 3422
spec 3419 0 3423
subst 3416 22 23 3424 3413
subst 3401 22 34 3415 3425
gen 3426
gen 3427
gen 3428
mp 38 3399 3429
intro 3430
+ 20 16
+ 119 20
= 0 3433
spec 3421 0 3422
spec 2761 8 3435
refl 29
law 3437
subst 3434 29 3432 3436 3438
= 3400 97
refl 23
law 3441
subst 3440 11 16 2501 3442
subst 3401 3432 29 3439 3443
subst 3403 23 29 3444 3424
gen 3445
gen 3446
gen 3447
mp 33 3431 3448
intro 3449
+ 21 147
+ 20 2471
= 3451 3452
imp 24 3453
all 3454
+ 11 1
+ 8 2
= 3456 3457
ind 24
+ 21 1
= 3460 0
= 21 28
= 0 290
refl 2
law 3464
subst 3463 2 0 931 3465
refl 11
law 3467
subst 3462 0 2 3466 3468
add0 11
law 3470
subst 3461 11 3457 3469 3471
mp 3458 3459 3472
+ 180 9
= 3474 0
s 22
s 3402
= 3477 0
s 23
s 3400
= 3480 0
+ 20 12
+ 96 3072
= 3483 97
= 0 2485
subst 3485 2471 12 3124 2547
refl 3482
law 3487
subst 3484 12 2471 3486 3488
= 0 3483
addS 20 11
law 3491
subst 3490 3482 3479 3492 3488
subst 3481 3482 3452 3489 3493
= 3477 147
refl 3476
law 3496
subst 3495 22 23 233 3497
subst 3478 3479 3452 3494 3498
addS 21 0
law 3500
subst 3475 3476 3452 3499 3501
intro 3502
gen 3503
mp 3455 3473 3504
gen 3505
gen 3506
mp 27 3450 3507
intro 3508
+ 147 8
= 2471 3510
imp 17 3511
all 3512
= 2 5
ind 17
= 0 856
refl 5
law 3517
subst 3516 5 0 2131 3518
subst 2970 0 5 3519 931
mp 3514 3515 3520
= 3072 0
+ 9 20
= 0 3523
spec 14 0 233
spec 13 8 3525
refl 3510
law 3527
subst 3524 3510 293 3526 3528
= 3072 147
refl 12
law 3531
subst 3530 11 16 233 3532
subst 3522 293 3510 3529 3533
subst 2486 12 3510 3534 3124
intro 3535
gen 3536
mp 3513 3521 3537
gen 3538
mp 19 3509 3539
intro 3540
s 2471
= 1289 3542
imp 13 3543
all 3544
+ 147 1
= 3546 2151
ind 13
+ 9 1
= 3549 0
subst 2438 0 2 3466 2460
add0 147
law 3552
subst 3550 147 2151 3551 3553
mp 3547 3548 3554
s 10
s 2487
= 3557 0
s 12
s 3072
= 3560 147
refl 3559
law 3562
subst 3561 12 2471 3486 3563
= 3557 147
refl 3556
law 3566
subst 3565 10 12 233 3567
subst 3558 3559 3542 3564 3568
addS 9 0
law 3570
subst 1304 3556 3542 3569 3571
intro 3572
gen 3573
mp 3545 3555 3574
gen 3575
mp 15 3541 3576
intro 3577
+ 1 147
= 3579 147
imp 6 3580
all 3581
ind 6
mp 483 3583 869
+ 1 9
= 3585 0
s 5
s 856
= 3588 147
refl 3587
law 3590
subst 3589 5 0 233 3591
addS 1 0
law 3593
subst 3586 3587 147 3592 3594
intro 3595
gen 3596
mp 3582 3584 3597
mp 7 3578 3598
intro 3599
gen 931
mp 4 3600 3601"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (n1 + 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n1 + 0)) + n3) = n2) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ (n1 + 0)) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2))) ∧ ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ (n1 + 0)) + n3) = n2))))))))) :=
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
