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
v n4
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
v n3
+ 17 0
+ 18 2
+ 17 10
= 19 20
imp 21 6
all 22
imp 23 6
+ 0 2
= 25 10
imp 26 6
all 27
imp 28 6
imp 24 29
imp 29 24
imp 31 6
imp 30 32
imp 33 6
imp 16 34
imp 9 35
all 36
all 37
all 38
all 39"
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
+ 184 0
= 224 119
imp 225 83
all 226
imp 227 83
imp 92 228
imp 228 92
hyp
imp 174 83
spec 180 0 231
spec 179 8 233
+ 119 20
s 235
+ 236 0
= 237 235
imp 238 83
all 239
imp 240 83
spec 143 29 231
+ 184 9
+ 243 0
= 244 235
imp 245 83
all 246
imp 247 83
= 237 243
imp 249 83
all 250
imp 251 83
+ 117 96
s 253
+ 254 0
+ 206 130
= 255 256
imp 257 83
all 258
imp 259 83
+ 256 0
= 261 8
imp 262 83
all 263
imp 264 83
= 255 8
imp 266 83
all 267
imp 268 83
imp 265 269
imp 260 270
+ 203 96
+ 272 111
s 273
+ 274 0
= 275 20
imp 276 83
all 277
imp 278 83
= 275 8
imp 280 83
all 281
imp 282 83
imp 92 283
imp 279 284
all 285
+ 21 147
s 29
spec 109 288 231
spec 286 287 289
spec 271 29 290
+ 288 1
= 292 287
spec 250 1 231
+ 236 1
= 295 0
* 54 8
* 54 20
* 1 96
+ 299 54
+ 298 300
+ 297 301
+ 55 302
= 0 243
= 243 0
+ 299 1
+ 298 306
+ 297 307
+ 51 308
* 1 8
+ 195 300
+ 310 311
+ 55 312
+ 309 313
+ 308 312
= 315 302
+ 1 54
= 317 54
* 54 96
* 1 111
+ 320 1
+ 319 321
+ 298 322
+ 320 54
+ 299 324
+ 195 325
+ 323 326
+ 319 324
+ 298 328
= 327 329
+ 51 323
+ 55 326
+ 331 332
+ 55 329
= 333 334
imp 330 335
imp 318 336
* 54 111
* 1 203
+ 339 1
+ 338 340
+ 319 341
+ 339 54
+ 320 343
+ 299 344
+ 342 345
= 346 8
+ 51 342
+ 55 345
+ 348 349
+ 55 8
= 350 351
imp 347 352
imp 318 353
all 354
= 317 20
* 54 203
* 1 202
+ 358 1
+ 357 359
+ 338 360
+ 358 54
+ 339 362
+ 320 363
+ 361 364
= 365 8
+ 51 361
+ 55 364
+ 367 368
= 369 213
imp 366 370
imp 356 371
all 372
all 373
* 54 202
v n7
* 1 376
+ 377 1
+ 375 378
+ 357 379
+ 380 96
= 381 8
+ 51 380
+ 55 96
+ 383 384
= 385 213
imp 382 386
imp 356 387
all 388
all 389
all 390
+ 51 111
+ 392 384
= 393 213
imp 207 394
imp 356 395
all 396
all 397
all 398
all 399
+ 1 203
= 401 20
+ 392 211
= 403 213
imp 207 404
imp 402 405
all 406
all 407
all 408
all 409
all 410
spec 222 1 231
spec 411 54 412
spec 400 308 413
spec 391 312 414
spec 374 54 415
spec 355 302 416
spec 337 0 417
spec 6 54 231
mp 318 418 419
+ 307 311
= 421 301
+ 54 1
= 423 54
+ 322 325
= 425 328
+ 55 322
+ 51 325
+ 427 428
+ 55 328
= 429 430
imp 426 431
imp 424 432
+ 341 344
= 434 8
+ 55 341
+ 51 344
+ 436 437
= 438 351
imp 435 439
imp 424 440
all 441
= 423 20
+ 360 363
= 444 8
+ 55 360
+ 51 363
+ 446 447
= 448 213
imp 445 449
imp 443 450
all 451
all 452
+ 379 96
= 454 8
+ 55 379
+ 51 96
+ 456 457
= 458 213
imp 455 459
imp 443 460
all 461
all 462
all 463
+ 55 111
+ 465 457
= 466 213
imp 207 467
imp 443 468
all 469
all 470
all 471
all 472
+ 54 203
= 474 20
+ 465 211
= 476 213
imp 207 477
imp 475 478
all 479
all 480
all 481
all 482
all 483
spec 222 54 231
spec 484 1 485
spec 473 307 486
spec 464 311 487
spec 453 54 488
spec 442 301 489
spec 433 8 490
spec 3 54 231
mp 424 491 492
+ 306 300
= 494 300
+ 321 324
= 496 324
+ 55 321
+ 51 324
+ 498 499
+ 55 324
= 500 501
imp 497 502
imp 424 503
+ 340 343
= 505 8
+ 55 340
+ 51 343
+ 507 508
= 509 351
imp 506 510
imp 424 511
all 512
+ 359 362
= 514 8
+ 55 359
+ 51 362
+ 516 517
= 518 213
imp 515 519
imp 443 520
all 521
all 522
+ 378 96
= 524 8
+ 55 378
+ 526 457
= 527 213
imp 525 528
imp 443 529
all 530
all 531
all 532
spec 473 306 486
spec 533 300 534
spec 523 54 535
spec 513 300 536
spec 504 20 537
mp 424 538 492
+ 1 1
= 540 1
+ 51 1
+ 51 54
+ 542 543
= 544 543
imp 318 545
imp 541 546
= 317 8
+ 51 8
= 544 549
imp 548 550
imp 541 551
all 552
= 540 20
= 544 213
imp 548 555
imp 554 556
all 557
all 558
+ 1 96
= 560 8
+ 542 457
= 562 213
imp 561 563
imp 554 564
all 565
all 566
all 567
+ 392 457
= 569 213
imp 207 570
imp 554 571
all 572
all 573
all 574
all 575
spec 411 1 412
spec 576 1 577
spec 568 54 578
spec 559 1 579
spec 553 54 580
spec 547 96 581
spec 3 1 231
mp 541 582 583
mp 318 584 419
mp 495 539 585
mp 422 493 586
mp 316 420 587
= 147 313
= 21 309
+ 310 323
= 184 591
= 9 0
+ 591 0
= 243 594
imp 593 595
imp 592 596
= 130 0
= 256 11
imp 598 599
imp 207 600
all 601
+ 203 111
= 603 8
+ 603 20
= 605 11
imp 183 606
imp 604 607
all 608
all 609
spec 190 21 231
spec 610 147 611
spec 602 309 612
spec 597 313 613
= 184 0
+ 310 307
+ 51 616
+ 195 306
+ 297 618
+ 51 619
+ 617 620
+ 616 619
= 622 308
+ 195 322
+ 299 321
+ 298 625
+ 624 626
= 627 323
+ 51 624
+ 51 626
+ 629 630
= 631 331
imp 628 632
imp 541 633
+ 299 341
+ 320 340
+ 319 636
+ 635 637
= 638 8
+ 51 635
+ 51 637
+ 640 641
= 642 549
imp 639 643
imp 541 644
all 645
+ 320 360
+ 339 359
+ 338 648
+ 647 649
= 650 8
+ 51 647
+ 51 649
+ 652 653
= 654 213
imp 651 655
imp 554 656
all 657
all 658
+ 339 379
+ 660 96
= 661 8
+ 51 660
+ 663 457
= 664 213
imp 662 665
imp 554 666
all 667
all 668
all 669
spec 576 616 577
spec 670 619 671
spec 659 1 672
spec 646 308 673
spec 634 0 674
mp 541 675 583
+ 307 618
= 677 307
+ 322 625
= 679 322
+ 51 322
+ 55 625
+ 681 682
= 683 427
imp 680 684
imp 318 685
+ 341 636
= 687 8
+ 51 341
+ 55 636
+ 689 690
= 691 351
imp 688 692
imp 318 693
all 694
+ 360 648
= 696 8
+ 51 360
+ 55 648
+ 698 699
= 700 213
imp 697 701
imp 356 702
all 703
all 704
+ 51 379
+ 706 384
= 707 213
imp 455 708
imp 356 709
all 710
all 711
all 712
spec 400 307 413
spec 713 618 714
spec 705 54 715
spec 695 307 716
spec 686 8 717
mp 318 718 419
+ 306 306
= 720 306
+ 321 321
= 722 321
+ 51 321
+ 498 724
= 725 498
imp 723 726
imp 424 727
+ 340 340
= 729 8
+ 51 340
+ 507 731
= 732 351
imp 730 733
imp 424 734
all 735
+ 359 359
= 737 8
+ 51 359
+ 516 739
= 740 213
imp 738 741
imp 443 742
all 743
all 744
spec 533 306 534
spec 745 54 746
spec 736 306 747
spec 728 20 748
mp 424 749 492
+ 542 542
= 751 542
imp 541 752
imp 541 753
= 540 8
= 751 549
imp 755 756
imp 541 757
all 758
= 751 213
imp 755 760
imp 554 761
all 762
all 763
spec 568 1 578
spec 764 1 765
spec 759 1 766
spec 754 96 767
mp 541 768 583
mp 541 769 583
mp 721 750 770
mp 678 719 771
mp 623 676 772
= 8 620
= 20 617
+ 310 624
= 96 776
+ 776 0
= 184 778
imp 183 779
imp 777 780
= 111 8
= 96 0
= 206 11
imp 783 784
imp 782 785
all 786
= 203 8
+ 203 20
= 789 11
imp 183 790
imp 788 791
all 792
all 793
spec 190 20 231
spec 794 8 795
spec 787 617 796
spec 781 620 797
= 0 776
= 776 0
+ 1 20
spec 6 20 231
+ 1 616
+ 1 624
= 804 5
= 624 0
+ 1 307
+ 1 322
= 808 5
= 322 0
+ 20 1
add0 20
law 812
+ 20 306
+ 96 321
= 815 97
= 321 0
add0 1
law 818
= 321 2
spec 52 96 231
refl 306
law 822
subst 820 299 1 821 823
subst 817 540 1 819 824
refl 814
law 826
subst 816 306 1 825 827
+ 0 321
= 322 829
spec 56 20 231
refl 307
law 832
subst 830 298 20 831 833
subst 810 814 811 828 834
subst 810 811 20 813 835
refl 807
law 837
subst 809 307 20 836 838
+ 0 322
= 624 840
spec 52 8 231
refl 616
law 843
subst 841 310 1 842 844
subst 806 807 801 839 845
subst 806 801 20 802 846
refl 803
law 848
subst 805 616 20 847 849
+ 0 624
= 776 851
spec 52 0 231
refl 617
law 854
subst 852 51 1 853 855
subst 800 803 801 850 856
subst 800 801 20 802 857
subst 799 617 20 858 855
mp 775 798 859
+ 310 626
= 0 861
= 861 0
+ 1 8
spec 6 8 231
+ 1 619
+ 1 626
= 867 5
= 626 0
+ 8 1
add0 8
law 871
+ 8 618
+ 20 625
= 874 28
= 625 0
+ 1 306
+ 1 321
= 878 5
refl 877
law 880
subst 879 306 1 825 881
= 625 829
spec 52 20 231
refl 618
law 885
subst 883 195 1 884 886
subst 876 877 540 882 887
subst 876 540 1 819 888
refl 873
law 890
subst 875 618 1 889 891
+ 0 625
= 626 893
spec 56 8 231
refl 619
law 896
subst 894 297 8 895 897
subst 869 873 870 892 898
subst 869 870 8 872 899
refl 866
law 901
subst 868 619 8 900 902
+ 0 626
= 861 904
refl 620
law 906
subst 905 51 1 853 907
subst 863 866 864 903 908
subst 863 864 8 865 909
subst 862 620 8 910 907
mp 774 860 911
subst 615 621 309 773 912
mp 590 614 913
+ 54 8
= 915 0
+ 51 312
+ 310 618
+ 55 918
+ 917 919
+ 312 918
= 921 312
+ 195 625
+ 326 923
= 924 326
+ 51 326
+ 55 923
+ 926 927
= 928 332
imp 925 929
imp 318 930
+ 299 636
+ 345 932
= 933 8
+ 51 345
+ 55 932
+ 935 936
= 937 351
imp 934 938
imp 318 939
all 940
+ 320 648
+ 364 942
= 943 8
+ 51 364
+ 55 942
+ 945 946
= 947 213
imp 944 948
imp 356 949
all 950
all 951
+ 377 54
+ 358 953
+ 339 954
+ 955 96
= 956 8
+ 51 955
+ 958 384
= 959 213
imp 957 960
imp 356 961
all 962
all 963
all 964
spec 400 312 413
spec 965 918 966
spec 952 54 967
spec 941 312 968
spec 931 0 969
mp 318 970 419
+ 311 618
= 972 311
+ 325 625
= 974 325
+ 51 625
+ 428 976
= 977 428
imp 975 978
imp 541 979
+ 344 636
= 981 8
+ 51 636
+ 437 983
= 984 549
imp 982 985
imp 541 986
all 987
+ 363 648
= 989 8
+ 51 648
+ 447 991
= 992 213
imp 990 993
imp 554 994
all 995
all 996
+ 954 96
= 998 8
+ 51 954
+ 1000 457
= 1001 213
imp 999 1002
imp 554 1003
all 1004
all 1005
all 1006
spec 576 311 577
spec 1007 618 1008
spec 997 1 1009
spec 988 311 1010
spec 980 8 1011
mp 541 1012 583
+ 300 306
= 1014 300
+ 324 321
= 1016 324
+ 499 724
= 1018 499
imp 1017 1019
imp 541 1020
+ 343 340
= 1022 8
+ 508 731
= 1024 549
imp 1023 1025
imp 541 1026
all 1027
+ 362 359
= 1029 8
+ 517 739
= 1031 213
imp 1030 1032
imp 554 1033
all 1034
all 1035
+ 953 96
= 1037 8
+ 51 953
+ 1039 457
= 1040 213
imp 1038 1041
imp 554 1042
all 1043
all 1044
all 1045
spec 576 300 577
spec 1046 306 1047
spec 1036 1 1048
spec 1028 300 1049
spec 1021 20 1050
mp 541 1051 583
+ 543 542
= 1053 543
imp 424 1054
imp 541 1055
= 423 8
= 1053 549
imp 1057 1058
imp 541 1059
all 1060
= 1053 213
imp 1057 1062
imp 554 1063
all 1064
all 1065
+ 54 96
= 1067 8
+ 543 457
= 1069 213
imp 1068 1070
imp 554 1071
all 1072
all 1073
all 1074
spec 576 54 577
spec 1075 1 1076
spec 1066 1 1077
spec 1061 54 1078
spec 1056 96 1079
mp 541 1080 583
mp 424 1081 492
mp 1015 1052 1082
mp 973 1013 1083
mp 922 971 1084
= 0 919
= 54 917
+ 310 326
= 54 1088
+ 1088 0
= 915 1090
imp 88 1091
imp 1089 1092
= 54 8
+ 54 20
= 1095 11
imp 183 1096
imp 1094 1097
all 1098
all 1099
spec 190 54 231
spec 1100 0 1101
spec 1099 917 1102
spec 1093 919 1103
= 54 312
= 54 0
+ 310 0
= 54 1107
imp 1106 1108
spec 200 0 231
spec 199 54 1110
spec 1109 312 1111
= 54 311
= 54 196
imp 1106 1114
+ 299 0
= 8 1116
imp 88 1117
all 1118
spec 200 8 231
spec 1119 54 1120
spec 1115 311 1121
= 54 300
= 54 1116
imp 1106 1124
+ 320 0
= 8 1126
imp 88 1127
all 1128
spec 200 20 231
spec 1129 54 1130
spec 1125 300 1131
= 54 54
= 54 1126
imp 1106 1134
+ 339 0
= 8 1136
imp 88 1137
all 1138
spec 200 96 231
spec 1139 54 1140
spec 1135 54 1141
refl 54
law 1143
mp 1133 1142 1144
mp 1123 1132 1145
mp 1113 1122 1146
mp 1105 1112 1147
mp 1087 1104 1148
+ 297 923
= 0 1150
= 1150 0
add0 0
law 1153
+ 0 918
+ 8 923
= 1156 11
= 923 0
+ 1 618
+ 1 625
= 1160 5
refl 1159
law 1162
subst 1161 618 1 889 1163
= 923 893
refl 918
law 1166
subst 1165 310 1 842 1167
subst 1158 1159 540 1164 1168
subst 1158 540 1 819 1169
refl 1155
law 1171
subst 1157 918 1 1170 1172
+ 0 923
= 1150 1174
spec 56 0 231
refl 919
law 1177
subst 1175 55 0 1176 1178
subst 1152 1155 2 1173 1179
subst 1152 2 0 1154 1180
subst 1151 919 0 1181 1178
mp 1086 1149 1182
subst 916 920 313 1085 1183
spec 193 0 231
subst 593 192 313 1184 1185
mp 589 914 1186
subst 305 314 303 588 1187
refl 287
law 1189
subst 304 287 303 1188 1190
+ 51 918
+ 303 1192
+ 302 918
= 1194 302
+ 329 923
= 1196 329
+ 51 923
+ 334 1198
= 1199 334
imp 1197 1200
imp 424 1201
+ 338 343
+ 319 1203
+ 1204 932
= 1205 8
+ 55 1204
+ 51 932
+ 1207 1208
= 1209 351
imp 1206 1210
imp 424 1211
all 1212
+ 357 362
+ 338 1214
+ 1215 942
= 1216 8
+ 55 1215
+ 51 942
+ 1218 1219
= 1220 213
imp 1217 1221
imp 443 1222
all 1223
all 1224
+ 375 953
+ 357 1226
+ 1227 96
= 1228 8
+ 55 1227
+ 1230 457
= 1231 213
imp 1229 1232
imp 443 1233
all 1234
all 1235
all 1236
spec 473 302 486
spec 1237 918 1238
spec 1225 54 1239
spec 1213 302 1240
spec 1202 0 1241
mp 424 1242 492
+ 301 618
= 1244 301
+ 328 625
= 1246 328
+ 430 976
= 1248 430
imp 1247 1249
imp 424 1250
+ 1203 636
= 1252 8
+ 55 1203
+ 1254 983
= 1255 351
imp 1253 1256
imp 424 1257
all 1258
+ 1214 648
= 1260 8
+ 55 1214
+ 1262 991
= 1263 213
imp 1261 1264
imp 443 1265
all 1266
all 1267
+ 1226 96
= 1269 8
+ 55 1226
+ 1271 457
= 1272 213
imp 1270 1273
imp 443 1274
all 1275
all 1276
all 1277
spec 473 301 486
spec 1278 618 1279
spec 1268 54 1280
spec 1259 301 1281
spec 1251 8 1282
mp 424 1283 492
+ 501 724
= 1285 501
imp 1017 1286
imp 424 1287
+ 55 343
+ 1289 731
= 1290 351
imp 1023 1291
imp 424 1292
all 1293
+ 55 362
+ 1295 739
= 1296 213
imp 1030 1297
imp 443 1298
all 1299
all 1300
+ 55 953
+ 1302 457
= 1303 213
imp 1038 1304
imp 443 1305
all 1306
all 1307
all 1308
spec 473 300 486
spec 1309 306 1310
spec 1301 54 1311
spec 1294 300 1312
spec 1288 20 1313
mp 424 1314 492
mp 1015 1315 1082
mp 1245 1284 1316
mp 1195 1243 1317
= 1 1192
= 288 303
+ 297 329
= 236 1321
= 1 0
+ 1321 0
= 295 1324
imp 1323 1325
imp 1322 1326
= 254 8
+ 254 1
= 1329 11
imp 1323 1330
imp 1328 1331
all 1332
= 274 8
+ 274 20
= 1335 11
imp 183 1336
imp 1334 1337
all 1338
all 1339
spec 190 288 231
spec 1340 1 1341
spec 1333 303 1342
spec 1327 1192 1343
= 236 0
+ 54 29
+ 54 235
= 1347 0
+ 55 308
+ 917 1349
+ 312 308
= 1351 302
+ 326 323
= 1353 329
+ 55 323
+ 926 1355
= 1356 334
imp 1354 1357
imp 318 1358
+ 345 342
= 1360 8
+ 55 342
+ 935 1362
= 1363 351
imp 1361 1364
imp 318 1365
all 1366
+ 364 361
= 1368 8
+ 55 361
+ 945 1370
= 1371 213
imp 1369 1372
imp 356 1373
all 1374
all 1375
spec 965 308 966
spec 1376 54 1377
spec 1367 302 1378
spec 1359 0 1379
mp 318 1380 419
+ 311 307
= 1382 301
+ 325 322
= 1384 328
+ 428 427
= 1386 430
imp 1385 1387
imp 318 1388
+ 344 341
= 1390 8
+ 437 436
= 1392 351
imp 1391 1393
imp 318 1394
all 1395
+ 363 360
= 1397 8
+ 447 446
= 1399 213
imp 1398 1400
imp 356 1401
all 1402
all 1403
+ 1000 384
= 1405 213
imp 999 1406
imp 356 1407
all 1408
all 1409
all 1410
spec 400 311 413
spec 1411 307 1412
spec 1404 54 1413
spec 1396 301 1414
spec 1389 8 1415
mp 318 1416 419
+ 499 498
= 1418 501
imp 1017 1419
imp 318 1420
+ 508 507
= 1422 351
imp 1023 1423
imp 318 1424
all 1425
+ 517 516
= 1427 213
imp 1030 1428
imp 356 1429
all 1430
all 1431
+ 1039 384
= 1433 213
imp 1038 1434
imp 356 1435
all 1436
all 1437
all 1438
spec 400 300 413
spec 1439 306 1440
spec 1432 54 1441
spec 1426 300 1442
spec 1421 20 1443
mp 318 1444 419
mp 1015 1445 1082
mp 1383 1417 1446
mp 1352 1381 1447
= 29 1349
= 235 0
= 1347 1090
imp 1450 1451
imp 1089 1452
= 253 0
+ 54 253
= 1455 11
imp 1454 1456
imp 1094 1457
all 1458
spec 1100 29 1101
spec 1459 917 1460
spec 1453 1349 1461
mp 1087 1462 1148
+ 55 616
+ 1464 620
+ 55 624
+ 1466 630
= 1467 1355
imp 628 1468
imp 424 1469
+ 55 635
+ 1471 641
= 1472 351
imp 639 1473
imp 424 1474
all 1475
+ 55 647
+ 1477 653
= 1478 213
imp 651 1479
imp 443 1480
all 1481
all 1482
+ 55 660
+ 1484 457
= 1485 213
imp 662 1486
imp 443 1487
all 1488
all 1489
all 1490
spec 473 616 486
spec 1491 619 1492
spec 1483 54 1493
spec 1476 308 1494
spec 1470 0 1495
mp 424 1496 492
mp 623 1497 772
= 28 1464
+ 297 624
= 119 1500
+ 1500 0
= 235 1502
imp 183 1503
imp 1501 1504
= 117 8
= 253 11
imp 783 1507
imp 1506 1508
all 1509
= 272 8
+ 272 20
= 1512 11
imp 183 1513
imp 1511 1514
all 1515
all 1516
spec 190 28 231
spec 1517 8 1518
spec 1510 1464 1519
spec 1505 620 1520
= 119 0
+ 617 919
+ 616 918
= 1524 616
+ 624 923
= 1526 624
+ 629 927
= 1528 1466
imp 1527 1529
imp 318 1530
+ 635 932
= 1532 8
+ 640 936
= 1534 351
imp 1533 1535
imp 318 1536
all 1537
+ 647 942
= 1539 8
+ 652 946
= 1541 213
imp 1540 1542
imp 356 1543
all 1544
all 1545
+ 663 384
= 1547 213
imp 662 1548
imp 356 1549
all 1550
all 1551
all 1552
spec 400 616 413
spec 1553 918 1554
spec 1546 54 1555
spec 1538 616 1556
spec 1531 0 1557
mp 318 1558 419
+ 681 976
= 1560 681
imp 680 1561
imp 541 1562
+ 689 983
= 1564 549
imp 688 1565
imp 541 1566
all 1567
+ 698 991
= 1569 213
imp 697 1570
imp 554 1571
all 1572
all 1573
+ 706 457
= 1575 213
imp 455 1576
imp 554 1577
all 1578
all 1579
all 1580
spec 576 307 577
spec 1581 618 1582
spec 1574 1 1583
spec 1568 307 1584
spec 1563 8 1585
mp 541 1586 583
mp 678 1587 771
mp 1525 1559 1588
= 119 778
imp 88 1590
imp 777 1591
= 117 11
imp 183 1593
imp 782 1594
all 1595
spec 794 0 795
spec 1596 617 1597
spec 1592 919 1598
mp 775 1599 859
mp 1086 1600 1182
subst 1522 1523 1464 1589 1601
mp 1499 1521 1602
mp 774 1603 911
subst 1450 1465 1349 1498 1604
mp 1449 1463 1605
subst 1348 1350 303 1448 1606
spec 193 29 231
subst 1345 1346 303 1607 1608
mp 1320 1344 1609
= 1 918
= 1 1107
imp 1323 1612
spec 199 1 1110
spec 1613 918 1614
= 1 618
= 1 196
imp 1323 1617
spec 1119 1 1120
spec 1618 618 1619
= 1 306
= 1 1116
imp 1323 1622
spec 1129 1 1130
spec 1623 306 1624
= 1 1
= 1 1126
imp 1323 1627
spec 1139 1 1140
spec 1628 1 1629
refl 1
law 1631
mp 1626 1630 1632
mp 1621 1625 1633
mp 1616 1620 1634
mp 1611 1615 1635
mp 1319 1610 1636
subst 296 1193 303 1318 1637
subst 296 303 287 1191 1638
mp 293 294 1639
intro 1640
mp 252 291 1641
+ 206 0
= 1643 117
imp 1644 83
all 1645
imp 1646 83
+ 117 8
= 261 1648
imp 1649 83
all 1650
imp 1651 83
imp 166 1652
imp 1647 1653
+ 603 0
= 1655 272
imp 1656 83
all 1657
imp 1658 83
+ 605 0
+ 272 8
= 1660 1661
imp 1662 83
all 1663
imp 1664 83
imp 92 1665
imp 1659 1666
all 1667
+ 204 0
= 1669 96
imp 1670 83
all 1671
imp 1672 83
+ 204 20
+ 1674 0
= 1675 119
imp 1676 83
all 1677
imp 1678 83
imp 92 1679
imp 1673 1680
all 1681
all 1682
spec 128 21 231
spec 1683 28 1684
spec 1668 147 1685
spec 1654 8 1686
mp 228 1687 231
mp 174 1688 231
mp 248 1642 1689
mp 241 242 1690
intro 1691
mp 232 234 1692
intro 1693
mp 230 231 1694
s 119
+ 1696 0
= 1697 184
imp 1698 83
all 1699
imp 1700 83
imp 1701 83
s 117
+ 1703 0
= 1704 8
imp 1705 83
all 1706
imp 1707 83
imp 1708 83
= 11 117
imp 1710 83
all 1711
imp 1712 83
imp 1709 1713
spec 180 28 231
spec 1714 21 1715
+ 8 184
s 1717
+ 1718 0
= 1719 1717
imp 1720 83
all 1721
imp 1722 83
+ 0 21
spec 143 1724 231
+ 20 1696
+ 1726 0
= 1727 1717
imp 1728 83
all 1729
imp 1730 83
= 1719 1726
imp 1732 83
all 1733
imp 1734 83
+ 20 206
s 1736
+ 1737 0
+ 96 1703
= 1738 1739
imp 1740 83
all 1741
imp 1742 83
+ 1739 0
= 1744 8
imp 1745 83
all 1746
imp 1747 83
= 1738 8
imp 1749 83
all 1750
imp 1751 83
imp 1748 1752
imp 1743 1753
+ 96 603
s 1755
+ 1756 0
= 1757 20
imp 1758 83
all 1759
imp 1760 83
= 1757 8
imp 1762 83
all 1763
imp 1764 83
imp 92 1765
imp 1761 1766
all 1767
s 28
+ 8 1769
s 1724
spec 109 1771 231
spec 1768 1770 1772
spec 1754 1724 1773
+ 1771 1
= 1775 1770
spec 1733 1 231
+ 1718 1
= 1778 0
= 0 1726
= 1726 0
+ 310 301
+ 55 1782
+ 620 1783
+ 619 1782
= 1785 302
+ 195 328
+ 626 1787
= 1788 329
+ 55 1787
+ 630 1790
= 1791 334
imp 1789 1792
imp 318 1793
+ 299 1203
+ 637 1795
= 1796 8
+ 55 1795
+ 641 1798
= 1799 351
imp 1797 1800
imp 318 1801
all 1802
+ 320 1214
+ 649 1804
= 1805 8
+ 55 1804
+ 653 1807
= 1808 213
imp 1806 1809
imp 356 1810
all 1811
all 1812
+ 358 378
+ 357 1814
+ 1815 96
= 1816 8
+ 51 1815
+ 1818 384
= 1819 213
imp 1817 1820
imp 356 1821
all 1822
all 1823
all 1824
spec 400 619 413
spec 1825 1782 1826
spec 1813 54 1827
spec 1803 302 1828
spec 1794 0 1829
mp 318 1830 419
+ 618 301
= 1832 301
+ 625 328
= 1834 328
+ 51 328
+ 682 1836
= 1837 430
imp 1835 1838
imp 424 1839
+ 636 1203
= 1841 8
+ 51 1203
+ 690 1843
= 1844 351
imp 1842 1845
imp 424 1846
all 1847
+ 648 1214
= 1849 8
+ 51 1214
+ 699 1851
= 1852 213
imp 1850 1853
imp 443 1854
all 1855
all 1856
+ 1814 96
= 1858 8
+ 55 1814
+ 1860 457
= 1861 213
imp 1859 1862
imp 443 1863
all 1864
all 1865
all 1866
spec 473 618 486
spec 1867 301 1868
spec 1857 54 1869
spec 1848 301 1870
spec 1840 8 1871
mp 424 1872 492
+ 724 501
= 1874 501
imp 497 1875
imp 318 1876
+ 731 1289
= 1878 351
imp 506 1879
imp 318 1880
all 1881
+ 739 1295
= 1883 213
imp 515 1884
imp 356 1885
all 1886
all 1887
+ 51 378
+ 1889 384
= 1890 213
imp 525 1891
imp 356 1892
all 1893
all 1894
all 1895
spec 400 306 413
spec 1896 300 1897
spec 1888 54 1898
spec 1882 300 1899
spec 1877 20 1900
mp 318 1901 419
mp 495 1902 585
mp 1833 1873 1903
mp 1786 1831 1904
= 1769 1783
= 20 861
= 1696 0
+ 861 0
= 1726 1909
imp 1908 1910
imp 1907 1911
= 1703 0
= 1739 11
imp 1913 1914
imp 182 1915
all 1916
all 1596
spec 190 8 231
spec 1918 1769 1919
spec 1917 620 1920
spec 1912 1783 1921
mp 774 1922 911
+ 54 28
+ 54 119
= 1925 0
+ 917 1464
+ 312 616
= 1928 1782
+ 326 624
= 1930 1787
+ 926 1466
= 1932 1790
imp 1931 1933
imp 318 1934
+ 345 635
= 1936 8
+ 935 1471
= 1938 351
imp 1937 1939
imp 318 1940
all 1941
+ 364 647
= 1943 8
+ 945 1477
= 1945 213
imp 1944 1946
imp 356 1947
all 1948
all 1949
spec 965 616 966
spec 1950 54 1951
spec 1942 1782 1952
spec 1935 0 1953
mp 318 1954 419
+ 428 681
= 1956 1836
imp 1385 1957
imp 541 1958
+ 437 689
= 1960 549
imp 1391 1961
imp 541 1962
all 1963
+ 447 698
= 1965 213
imp 1398 1966
imp 554 1967
all 1968
all 1969
spec 1007 307 1008
spec 1970 1 1971
spec 1964 301 1972
spec 1959 8 1973
mp 541 1974 583
mp 1383 1975 1446
mp 1929 1955 1976
= 1925 1090
imp 1522 1978
imp 1089 1979
= 117 0
+ 54 117
= 1982 11
imp 1981 1983
imp 1094 1984
all 1985
spec 1100 28 1101
spec 1986 917 1987
spec 1980 1464 1988
mp 1087 1989 1148
mp 1499 1990 1602
subst 1926 1927 1783 1977 1991
spec 193 28 231
subst 1908 1924 1783 1992 1993
mp 1906 1923 1994
subst 1781 1784 303 1905 1995
refl 1770
law 1997
subst 1780 1770 303 1996 1998
= 1771 303
= 1718 1321
= 1778 1324
imp 1323 2002
imp 2001 2003
= 1737 8
+ 1737 1
= 2006 11
imp 1323 2007
imp 2005 2008
all 2009
= 1756 8
+ 1756 20
= 2012 11
imp 183 2013
imp 2011 2014
all 2015
all 2016
spec 190 1771 231
spec 2017 1 2018
spec 2010 303 2019
spec 2004 1192 2020
= 1718 0
+ 54 1724
+ 54 1717
= 2024 0
= 1724 1349
= 1717 0
= 2024 1090
imp 2027 2028
imp 1089 2029
= 1736 0
+ 54 1736
= 2032 11
imp 2031 2033
imp 1094 2034
all 2035
spec 1100 1724 1101
spec 2036 917 2037
spec 2030 1349 2038
mp 1087 2039 1148
+ 919 309
+ 918 308
= 2042 308
+ 923 323
= 2044 323
+ 927 331
= 2046 1355
imp 2045 2047
imp 424 2048
+ 932 342
= 2050 8
+ 936 348
= 2052 351
imp 2051 2053
imp 424 2054
all 2055
+ 942 361
= 2057 8
+ 946 367
= 2059 213
imp 2058 2060
imp 443 2061
all 2062
all 2063
+ 339 1814
+ 2065 96
= 2066 8
+ 55 2065
+ 2068 457
= 2069 213
imp 2067 2070
imp 443 2071
all 2072
all 2073
all 2074
spec 473 918 486
spec 2075 308 2076
spec 2064 54 2077
spec 2056 308 2078
spec 2049 0 2079
mp 424 2080 492
+ 618 307
= 2082 307
+ 625 322
= 2084 322
+ 976 427
= 2086 427
imp 2085 2087
imp 318 2088
+ 636 341
= 2090 8
+ 983 436
= 2092 351
imp 2091 2093
imp 318 2094
all 2095
+ 648 360
= 2097 8
+ 991 446
= 2099 213
imp 2098 2100
imp 356 2101
all 2102
all 2103
+ 51 1814
+ 2105 384
= 2106 213
imp 1859 2107
imp 356 2108
all 2109
all 2110
all 2111
spec 400 618 413
spec 2112 307 2113
spec 2104 54 2114
spec 2096 307 2115
spec 2089 8 2116
mp 318 2117 419
+ 724 498
= 2119 498
imp 723 2120
imp 318 2121
+ 731 507
= 2123 351
imp 730 2124
imp 318 2125
all 2126
+ 739 516
= 2128 213
imp 738 2129
imp 356 2130
all 2131
all 2132
spec 1896 306 1897
spec 2133 54 2134
spec 2127 306 2135
spec 2122 20 2136
mp 318 2137 419
mp 721 2138 770
mp 2083 2118 2139
mp 2043 2081 2140
= 8 1150
+ 1150 0
= 1717 2143
imp 615 2144
imp 2142 2145
= 206 0
= 1736 11
imp 2147 2148
imp 40 2149
all 2150
spec 190 0 231
spec 189 21 2152
spec 2151 919 2153
spec 2146 309 2154
mp 1086 2155 1182
mp 590 2156 913
subst 2027 2041 1349 2141 2157
mp 2026 2040 2158
subst 2025 1350 303 1448 2159
spec 193 1724 231
subst 2022 2023 303 2160 2161
mp 2000 2021 2162
mp 1319 2163 1636
subst 1779 1193 303 1318 2164
subst 1779 303 1770 1999 2165
mp 1776 1777 2166
intro 2167
mp 1735 1774 2168
= 1744 21
imp 2170 83
all 2171
imp 2172 83
imp 1708 2173
imp 101 2174
+ 203 0
= 2176 96
imp 2177 83
all 2178
imp 2179 83
+ 789 0
= 2181 119
imp 2182 83
all 2183
imp 2184 83
imp 92 2185
imp 2180 2186
all 2187
all 2188
spec 128 8 231
spec 2189 0 2190
spec 126 1769 2191
spec 2175 21 2192
mp 92 2193 231
mp 1701 2194 231
mp 1731 2169 2195
mp 1723 1725 2196
intro 2197
mp 1702 1716 2198
intro 2199
mp 229 1695 2200
intro 2201
intro 2202
intro 2203
gen 2204
gen 2205
gen 2206
gen 2207
intro 2208
* 376 8
+ 2210 203
* 202 8
+ 2212 111
+ 2211 2213
= 2214 0
* 204 0
+ 2216 206
+ 376 202
* 2218 8
+ 2219 603
= 2220 0
+ 70 206
* 96 8
+ 2223 603
+ 2223 0
= 2224 2225
refl 2222
law 2227
subst 2226 206 8 231 2228
+ 64 603
= 2220 2230
refl 2217
law 2232
subst 2231 204 20 231 2233
subst 2221 2222 213 2229 2234
* 0 203
* 0 202
+ 96 111
+ 2237 2238
+ 2236 2239
= 0 2220
+ 2236 2237
+ 2242 2238
* 8 202
* 8 376
+ 2244 2245
+ 2246 0
+ 2245 0
+ 2244 2248
= 2247 2249
* 20 376
+ 2251 8
+ 2252 0
+ 2251 11
= 2253 2254
all 2255
spec 26 2236 231
spec 2256 2237 2257
spec 2250 2238 2258
+ 2242 206
+ 2246 603
= 2261 2247
+ 0 203
= 2176 2263
spec 18 111 231
spec 2264 96 2265
refl 2260
law 2267
subst 2262 206 2238 2266 2268
+ 0 603
= 2220 2270
= 2219 0
+ 203 202
* 2273 0
+ 202 376
* 2275 8
= 2276 0
+ 210 208
+ 2212 2210
= 2279 0
+ 2236 208
+ 2244 2210
+ 2244 0
= 2282 2283
* 376 0
* 0 376
= 2285 2286
spec 66 202 231
spec 2287 0 2288
refl 2281
law 2290
subst 2284 208 2237 2289 2291
+ 0 2210
= 2279 2293
= 208 2237
spec 66 203 231
spec 2295 0 2296
refl 2278
law 2298
subst 2294 210 2236 2297 2299
subst 2280 2281 2242 2292 2300
* 2275 0
+ 208 2285
= 2302 2303
+ 376 8
* 2305 0
+ 2285 59
= 2306 2307
all 2308
spec 80 203 231
spec 2309 202 2310
spec 2304 0 2311
subst 2277 2278 2242 2301 2312
= 2219 64
+ 376 0
+ 0 376
= 2315 2316
spec 18 202 231
spec 2317 203 2318
refl 2216
law 2320
subst 2314 204 2273 2319 2321
subst 2272 2274 2242 2313 2322
subst 2271 2216 2242 2323 2233
subst 2221 2260 2243 2269 2324
subst 2221 2243 2240 2259 2325
subst 2241 2217 2240 2326 2233
+ 2237 111
+ 2236 96
+ 2328 2329
+ 2245 203
+ 2244 111
+ 2331 2332
= 2333 0
+ 2236 2238
+ 2237 2335
+ 2245 2283
= 2337 2249
v n8
* 20 2339
+ 2340 11
+ 2340 0
+ 8 2342
= 2341 2343
all 2344
spec 37 2237 231
spec 2345 2236 2346
spec 2338 2238 2347
+ 111 2329
+ 2237 2349
+ 203 2332
+ 2245 2351
= 2352 2248
= 2351 0
+ 2236 206
+ 2244 603
= 2356 2283
refl 2355
law 2358
subst 2357 206 2238 2266 2359
+ 203 2283
+ 2244 2176
= 2361 2362
+ 202 11
+ 202 0
+ 8 2365
= 2364 2366
all 2367
spec 37 111 231
spec 2368 2236 2369
spec 2363 96 2370
subst 2354 2355 2335 2360 2371
refl 2350
law 2373
subst 2353 2349 2335 2372 2374
+ 2331 0
+ 2245 2176
= 2376 2377
+ 2340 8
+ 2379 0
= 2380 2341
all 2381
spec 26 2237 231
spec 2382 111 2383
spec 2378 2329 2384
subst 2334 2350 2336 2375 2385
subst 2334 2336 2240 2348 2386
+ 2328 211
+ 2331 2213
= 2389 2376
+ 0 111
= 2213 2391
refl 211
law 2393
subst 2392 210 2236 2297 2394
refl 2388
law 2396
subst 2390 211 2329 2395 2397
+ 0 2213
= 2214 2399
= 2211 2263
refl 209
law 2402
subst 2401 208 2237 2289 2403
refl 212
law 2405
subst 2400 209 2328 2404 2406
subst 2215 2388 2330 2398 2407
subst 2215 2330 2240 2387 2408
subst 2215 2240 2217 2327 2409
subst 2215 2217 213 2235 2410
intro 2411
intro 2412
gen 2413
gen 2414
gen 2415
gen 2416
gen 2417
gen 2418
gen 2419
mp 223 2209 2420
intro 2421
+ 299 8
= 0 2423
= 2423 0
spec 6 0 231
= 2423 16
refl 196
law 2428
subst 2427 195 1 884 2429
subst 2425 5 0 2426 2430
subst 2424 196 0 2431 2429
subst 183 0 196 2432 231
intro 2433
gen 2434
gen 2435
gen 2436
mp 201 2422 2437
intro 2438
+ 0 54
spec 18 0 231
spec 17 54 2441
+ 8 54
= 0 2443
= 2443 0
s 2
s 870
= 2447 147
refl 2446
law 2449
subst 2448 2 0 1154 2450
addS 0 1
law 2452
subst 2445 2446 147 2451 2453
refl 2440
law 2455
subst 2444 2440 147 2454 2456
subst 593 2440 192 2442 2457
gen 2458
mp 194 2439 2459
intro 2460
+ 8 20
+ 20 96
= 2463 28
refl 2462
law 2465
subst 2464 20 0 231 2466
+ 0 96
= 206 2468
refl 184
law 2470
subst 2469 96 8 231 2471
subst 2147 2462 11 2467 2472
intro 2473
intro 2474
gen 2475
gen 2476
gen 2477
gen 2478
mp 191 2461 2479
intro 2480
imp 158 83
spec 176 0 231
spec 175 8 2483
mp 2482 2484 231
mp 166 231 2485
intro 2486
dne 2487
intro 2488
gen 2489
gen 2490
mp 181 2481 2491
intro 2492
= 0 8
imp 2494 83
spec 169 0 231
spec 168 8 2496
imp 105 83
= 11 96
imp 2499 83
all 2500
imp 2501 83
imp 2498 2502
spec 160 8 231
spec 2503 0 2504
mp 154 2505 231
mp 158 2497 2506
imp 183 105
spec 94 8 231
spec 2508 0 2509
refl 0
law 2511
subst 2494 0 8 231 2512
mp 88 2510 2513
mp 92 231 2514
intro 2515
mp 2495 2507 2516
intro 2517
gen 2518
gen 2519
mp 177 2493 2520
intro 2521
s 96
+ 2523 0
= 2524 20
imp 2525 83
all 2526
imp 2527 83
spec 152 0 231
mp 146 2529 231
s 111
+ 2531 0
= 2532 96
imp 2533 83
all 2534
imp 2535 83
spec 2534 0 231
+ 2531 8
= 2538 0
= 0 96
= 0 117
refl 119
law 2542
subst 2541 119 20 231 2543
refl 20
law 2545
subst 2540 20 119 2544 2546
= 2538 112
= 0 20
refl 8
law 2550
subst 2549 8 147 231 2551
+ 54 2468
+ 96 147
+ 111 9
= 0 2555
= 2555 0
+ 96 192
+ 111 915
= 2559 0
+ 54 97
+ 111 8
+ 54 2562
= 2563 192
= 112 2391
spec 18 96 231
spec 2565 0 2566
refl 2561
law 2568
subst 2564 97 2468 2567 2569
+ 111 192
+ 54 112
= 2571 2572
+ 203 11
+ 8 2176
= 2574 2575
all 2576
spec 37 96 231
spec 2577 54 2578
spec 2573 0 2579
subst 2560 2561 2553 2570 2580
= 2555 112
refl 2554
law 2583
subst 2582 147 192 2458 2584
subst 2557 2558 2553 2581 2585
subst 2556 2554 2553 2586 2584
+ 1067 0
+ 54 111
+ 2589 8
= 2590 0
+ 2589 0
= 2592 2572
+ 915 0
+ 54 11
= 2594 2595
all 2596
spec 26 54 231
spec 2597 96 2598
spec 2593 0 2599
subst 2591 2561 2553 2570 2600
= 2538 16
= 2531 0
+ 96 54
spec 2565 54 2566
+ 111 54
= 0 2606
= 2606 0
+ 96 1
s 2609
+ 111 1
s 2611
= 2612 147
add0 96
law 2614
refl 2610
law 2616
subst 2613 2609 96 2615 2617
addS 96 1
law 2619
subst 2608 2610 2523 2618 2620
refl 2604
law 2622
subst 2607 2604 2523 2621 2623
subst 2603 2604 1067 2605 2624
refl 2524
law 2626
subst 2602 2523 1067 2625 2627
subst 2539 2588 2553 2601 2628
subst 2539 2553 2554 2587 2629
subst 2548 147 8 2552 2630
subst 2539 119 20 2547 2631
mp 2525 2537 2632
intro 2633
mp 2536 231 2634
intro 2635
gen 2636
mp 150 2530 2637
intro 2638
dne 2639
mp 2528 231 2640
intro 2641
= 96 97
subst 2494 0 1 231 2512
= 0 2609
refl 811
law 2646
subst 2645 811 20 813 2647
subst 2643 1 0 2644 2648
subst 783 28 8 231 2649
mp 40 231 2650
intro 2651
dne 2652
mp 2528 231 2653
intro 2654
mp 146 2642 2655
intro 2656
dne 2657
mp 2528 231 2658
intro 2659
gen 2660
mp 91 231 2661
intro 2662
dne 2663
intro 2664
intro 2665
gen 2666
gen 2667
mp 170 2522 2668
intro 2669
= 11 130
imp 2671 83
all 2672
imp 2673 83
imp 178 2674
all 2675
imp 160 2676
all 2677
imp 86 83
= 11 1
imp 2680 83
all 2681
imp 2682 83
imp 2679 2683
all 2684
ind 160
spec 86 0 231
mp 86 231 2687
intro 2688
dne 2689
intro 2690
gen 2691
mp 2685 2686 2692
= 28 2523
imp 2694 83
all 2695
imp 2696 83
= 11 2531
imp 2698 83
all 2699
imp 2700 83
spec 137 0 231
spec 136 20 2702
= 112 8
imp 2704 83
all 2705
imp 2706 83
imp 2707 83
= 11 111
imp 2709 83
all 2710
imp 2711 83
imp 2708 2712
spec 2713 0 231
= 2532 8
imp 2715 83
all 2716
imp 2717 83
= 2532 9
imp 2719 83
all 2720
imp 2721 83
imp 2707 2722
spec 137 20 231
spec 2723 0 2724
mp 105 2725 231
subst 2718 147 8 2552 2726
mp 2528 231 2727
intro 2728
mp 2498 2714 2729
mp 2502 2703 2730
subst 2701 147 8 2552 2731
mp 2697 231 2732
intro 2733
gen 2734
mp 150 2530 2735
intro 2736
dne 2737
mp 2674 231 2738
intro 2739
= 11 2523
imp 2741 83
all 2742
imp 2743 83
spec 86 9 231
subst 2744 1 0 2644 2745
mp 2674 231 2746
intro 2747
mp 146 2740 2748
intro 2749
dne 2750
intro 2751
gen 2752
intro 2753
gen 2754
mp 2678 2693 2755
mp 161 2670 2756
intro 2757
= 147 1
imp 2759 83
= 9 147
imp 2761 83
all 2762
imp 2763 83
imp 2760 2764
imp 152 2765
all 2766
imp 1626 83
= 1 147
imp 2769 83
all 2770
imp 2771 83
imp 2768 2772
ind 152
mp 1626 231 1632
intro 2775
dne 2776
intro 2777
mp 2773 2774 2778
= 147 147
spec 2762 0 231
refl 147
law 2782
mp 2780 2781 2783
intro 2784
intro 2785
intro 2786
gen 2787
mp 2767 2779 2788
mp 153 2758 2789
intro 2790
nz 0
law 2792
+ 8 147
= 2794 870
+ 0 9
= 2796 2
= 9 1
imp 2797 2798
+ 0 130
= 2800 16
= 130 8
imp 2801 2802
all 2803
spec 49 147 231
spec 2804 1 2805
spec 2799 8 2806
+ 20 9
= 2808 0
+ 130 8
= 2810 0
= 0 811
refl 870
law 2813
subst 2812 870 8 872 2814
subst 2811 8 870 2815 231
+ 54 16
= 0 2810
+ 1095 8
= 2819 0
+ 54 21
= 2821 192
= 28 45
spec 18 8 231
spec 2823 0 2824
refl 2595
law 2826
subst 2822 11 16 2825 2827
+ 1095 0
= 2829 1924
spec 2597 8 2598
spec 2830 0 2831
subst 2820 2595 2817 2828 2832
= 2810 16
spec 2823 54 2824
+ 20 54
= 0 2836
= 2836 0
s 811
= 2839 147
refl 2447
law 2841
subst 2840 870 8 872 2842
addS 8 1
law 2844
subst 2838 2447 9 2843 2845
refl 2443
law 2847
subst 2837 2443 9 2846 2848
subst 598 2443 915 2835 2849
refl 10
law 2851
subst 2834 9 915 2850 2852
subst 2811 2594 2817 2833 2853
subst 2818 10 2817 2854 2852
+ 8 192
+ 20 915
= 2857 0
+ 20 192
= 2859 1924
+ 96 11
+ 8 97
= 2861 2862
all 2863
spec 37 8 231
spec 2864 54 2865
spec 2860 0 2866
subst 2858 2595 2817 2828 2867
= 2808 28
refl 2794
law 2870
subst 2869 147 192 2458 2871
subst 2809 2856 2817 2868 2872
subst 2809 2817 10 2855 2873
subst 2809 10 870 2816 2874
mp 2795 2807 2875
mp 2759 2793 2876
mp 83 231 2877
intro 2878
gen 2879
mp 141 231 2880
intro 2881
dne 2882
intro 2883
gen 2884
mp 144 2791 2885
intro 2886
= 2524 130
imp 2888 83
all 2889
imp 2890 83
spec 2889 0 231
+ 2523 8
= 2893 147
= 0 119
refl 28
law 2896
subst 2895 28 8 231 2897
subst 2549 8 28 2898 2551
= 2893 0
+ 54 45
= 0 1696
+ 45 54
+ 8 96
+ 2904 54
= 2905 0
+ 0 1095
= 2856 2595
spec 37 0 231
spec 36 54 2909
spec 2908 20 2910
+ 0 2836
+ 8 2604
= 2913 11
= 97 2468
spec 18 20 231
spec 2915 54 2916
refl 2912
law 2918
subst 2914 2836 1095 2917 2919
+ 2904 0
= 2921 2862
spec 26 0 231
spec 25 20 2923
spec 2922 54 2924
subst 2906 2912 2907 2920 2925
subst 2906 2907 2901 2911 2926
s 45
= 0 2905
+ 45 1
s 2930
+ 2904 1
s 2932
= 2933 147
add0 45
law 2935
refl 2931
law 2937
subst 2934 2930 45 2936 2938
addS 45 1
law 2940
subst 2906 2931 2928 2939 2941
refl 2903
law 2943
subst 2929 2903 2928 2942 2944
= 1696 147
spec 2915 0 2916
refl 1769
law 2948
subst 2946 28 45 2947 2949
subst 1908 2928 2903 2945 2950
subst 1908 2903 2901 2927 2951
subst 2902 1769 2901 2952 2949
+ 1067 8
= 2954 0
= 1925 192
refl 1924
law 2957
subst 2956 28 45 2947 2958
= 2588 2561
spec 2597 20 2598
spec 2960 0 2961
subst 2955 1924 2901 2959 2962
= 2893 16
= 2523 0
= 0 2604
= 2604 0
= 2610 147
refl 2839
law 2969
subst 2968 811 20 813 2970
addS 20 1
law 2972
subst 2967 2839 130 2971 2973
refl 2836
law 2975
subst 2966 2836 130 2974 2976
subst 2965 2836 1095 2917 2977
refl 131
law 2979
subst 2964 130 1095 2978 2980
subst 2900 2829 2901 2963 2981
subst 2900 2901 1769 2953 2982
subst 2894 28 8 2899 2983
mp 132 2892 2984
intro 2985
mp 2891 231 2986
intro 2987
gen 2988
mp 91 231 2989
intro 2990
dne 2991
intro 2992
gen 2993
gen 2994
mp 138 2887 2995
intro 2996
+ 272 0
= 2998 117
imp 2999 83
all 3000
imp 3001 83
+ 202 111
+ 3003 0
= 3004 272
imp 3005 83
all 3006
imp 3007 83
+ 272 11
= 3009 117
spec 3006 11 231
+ 3003 21
= 3012 2468
+ 203 8
= 0 203
+ 202 20
= 0 3016
refl 3014
law 3018
subst 3017 3014 111 231 3019
refl 111
law 3021
subst 3015 111 3014 3020 3022
+ 3016 0
= 3012 3024
= 0 2562
refl 97
law 3027
subst 3026 97 20 231 3028
subst 2540 20 97 3029 2546
= 3012 0
+ 96 203
+ 8 3032
+ 0 3033
+ 3014 97
+ 3016 2562
= 0 3036
= 3036 0
+ 8 203
+ 3039 2468
+ 20 202
+ 8 111
+ 3041 3042
= 3043 0
+ 0 3032
+ 8 3045
spec 2864 0 2865
spec 35 3032 3047
+ 203 2468
+ 8 3049
+ 202 3042
+ 20 3051
= 3052 28
= 3051 0
+ 0 272
+ 8 3003
= 3056 11
+ 0 202
= 2365 3058
spec 18 203 231
spec 3059 96 3060
refl 3055
law 3062
subst 3057 272 3032 3061 3063
+ 376 11
+ 8 2315
= 3065 3066
all 3067
spec 37 203 231
spec 3068 0 3069
spec 2367 96 3070
subst 3054 3055 3045 3064 3071
refl 3050
law 3073
subst 3053 3049 3045 3072 3074
+ 3041 0
+ 20 2365
= 3076 3077
+ 119 0
= 3079 2861
all 3080
spec 26 8 231
spec 3081 203 3082
spec 3078 2468 3083
subst 3044 3050 3046 3075 3084
subst 3044 3046 3034 3048 3085
+ 3039 97
+ 3041 2562
= 3088 3076
refl 3087
law 3090
subst 3089 97 2468 2567 3091
+ 0 2562
= 3036 3093
spec 3059 8 3060
refl 3035
law 3096
subst 3094 3014 3039 3095 3097
subst 3038 3087 3040 3092 3098
subst 3038 3040 3034 3086 3099
subst 3037 3035 3034 3100 3097
+ 3032 16
+ 111 202
+ 3103 2462
= 3104 0
+ 0 3039
+ 96 3106
+ 8 3041
+ 111 3108
= 3109 0
+ 96 3039
+ 0 3111
+ 111 3041
+ 8 3113
= 3114 11
+ 111 28
+ 20 112
= 3116 3117
spec 2577 8 2578
spec 3118 203 3119
refl 3112
law 3121
subst 3115 3111 3033 3120 3122
+ 111 11
+ 8 112
= 3124 3125
spec 2577 0 2578
spec 3126 3039 3127
subst 3110 3112 3034 3123 3128
+ 203 16
+ 96 3130
+ 202 2462
+ 111 3132
= 3133 112
= 3132 0
+ 0 3014
+ 8 3016
= 3137 11
refl 3136
law 3139
subst 3138 3014 3039 3095 3140
spec 2367 8 3070
subst 3135 3136 3106 3141 3142
refl 3131
law 3144
subst 3134 3130 3106 3143 3145
+ 3103 0
+ 111 2365
= 3147 3148
+ 3014 0
= 3150 2574
all 3151
spec 26 96 231
spec 3152 203 3153
spec 3149 16 3154
subst 3105 3131 3107 3146 3155
subst 3105 3107 3034 3129 3156
+ 3032 11
+ 3103 21
= 3159 3147
refl 3158
law 3161
subst 3160 11 16 2825 3162
= 3012 1724
refl 3009
law 3165
subst 3164 272 3032 3061 3166
subst 3031 3158 3102 3163 3167
subst 3031 3102 3034 3157 3168
subst 3031 3034 3035 3101 3169
subst 3025 97 20 3030 3170
subst 3013 3014 111 3023 3171
mp 3010 3011 3172
intro 3173
mp 3008 231 3174
intro 3175
gen 3176
mp 100 231 3177
intro 3178
dne 3179
mp 3002 231 3180
intro 3181
gen 3182
mp 115 231 3183
intro 3184
dne 3185
intro 3186
intro 3187
gen 3188
gen 3189
gen 3190
gen 3191
mp 129 2997 3192
intro 3193
= 112 20
imp 3195 83
all 3196
imp 3197 83
= 3124 20
spec 2178 11 231
+ 203 21
= 3201 0
= 3201 16
= 0 111
= 0 789
refl 2562
law 3206
subst 3205 2562 96 231 3207
refl 96
law 3209
subst 3204 96 2562 3208 3210
+ 0 3042
+ 2562 0
+ 789 8
= 0 3214
= 3214 0
+ 3042 0
+ 20 203
+ 3218 8
= 3219 0
+ 8 2391
spec 35 111 3047
+ 20 3014
= 3223 28
spec 2264 0 2265
refl 3125
law 3226
subst 3224 112 2391 3225 3227
+ 3218 0
+ 20 2176
= 3229 3230
spec 3081 111 3082
spec 3231 0 3232
subst 3220 3125 3221 3228 3233
subst 3220 3221 3212 3222 3234
= 3214 16
spec 2264 8 2265
refl 3213
law 3238
subst 3236 2562 3042 3237 3239
subst 3216 3217 3212 3235 3240
subst 3215 3213 3212 3241 3239
+ 111 16
+ 203 2462
= 3244 0
+ 8 789
= 3246 11
refl 3093
law 3248
subst 3247 2562 3042 3237 3249
spec 2368 0 2369
spec 2576 8 3251
subst 3245 3093 3212 3250 3252
= 3201 2176
refl 3124
law 3255
subst 3254 11 16 2825 3256
subst 3202 3243 3212 3253 3257
subst 3202 3212 3213 3242 3258
subst 3203 2562 96 3211 3259
subst 3202 97 20 3030 3260
mp 3199 3200 3261
intro 3262
mp 2180 231 3263
intro 3264
gen 3265
mp 100 231 3266
intro 3267
dne 3268
mp 3198 231 3269
intro 3270
gen 3271
mp 100 231 3272
intro 3273
dne 3274
intro 3275
intro 3276
gen 3277
gen 3278
gen 3279
mp 110 3194 3280
intro 3281
= 870 0
spec 90 1 231
= 811 0
subst 3285 8 0 231 872
mp 3283 3284 3286
intro 3287
intro 3288
gen 3289
gen 3290
mp 95 3282 3291
intro 3292
spec 84 0 231
mp 6 3294 2426
intro 3295
gen 3296
mp 87 3293 3297
intro 3298
* 184 8
= 3300 0
* 0 21
* 8 184
= 3303 0
* 0 20
+ 3305 64
* 8 96
* 8 20
+ 3307 3308
= 3309 0
+ 70 64
+ 2223 3308
= 3312 2225
spec 66 0 231
spec 65 8 3314
refl 3311
law 3316
subst 3313 64 59 3315 3317
+ 0 3308
= 3309 3319
spec 65 20 3314
refl 3306
law 3322
subst 3320 3305 70 3321 3323
subst 3310 3311 77 3318 3324
* 8 97
+ 3307 59
= 3326 3327
spec 74 0 231
spec 73 20 3329
spec 3328 8 3330
subst 3304 3306 77 3325 3331
* 184 0
* 0 184
= 3333 3334
spec 66 21 231
spec 3335 0 3336
subst 3301 3302 77 3332 3337
gen 3338
gen 3339
gen 3340
mp 81 3299 3341
intro 3342
* 20 2794
* 20 147
+ 69 3345
= 3344 3346
imp 72 3347
all 3348
* 8 2
* 8 1
+ 59 3351
= 3350 3352
ind 72
* 20 870
= 3355 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3359 3360
* 20 1
= 0 3362
mul0 8
law 3364
refl 3351
law 3366
subst 3363 3351 1 3365 3367
refl 3358
law 3369
subst 3361 1 3351 3368 3370
= 0 3359
add0 59
law 3373
subst 3372 3358 59 3374 3370
subst 3357 3358 3352 3371 3375
= 3355 70
refl 3350
law 3378
subst 3377 2 0 1154 3379
subst 3356 59 3352 3376 3380
mp 3353 3354 3381
* 96 2808
= 3383 0
* 20 12
s 21
* 96 3386
= 3387 0
+ 68 20
* 96 21
+ 3390 96
= 3391 0
+ 71 20
* 96 20
+ 3394 2223
+ 3395 96
= 3396 0
+ 70 20
+ 69 3398
+ 2223 96
+ 3394 3400
+ 3394 0
= 3401 3402
* 96 9
= 0 3404
mulS 20 0
law 3406
refl 3345
law 3408
subst 3405 3345 3398 3407 3409
refl 3399
law 3411
subst 3403 3398 3345 3410 3412
+ 3395 0
+ 3394 2225
= 3414 3415
* 111 96
+ 3417 8
+ 3418 0
+ 3417 11
= 3419 3420
all 3421
spec 26 69 231
spec 3422 70 3423
spec 3416 20 3424
subst 3397 3399 3346 3413 3425
= 3391 2468
refl 3389
law 3428
subst 3427 68 71 231 3429
subst 3392 3393 3346 3426 3430
mulS 20 11
law 3432
subst 3388 3389 3346 3431 3433
* 96 0
= 3383 3435
addS 8 0
law 3437
refl 3344
law 3439
subst 3436 2794 12 3438 3440
subst 3384 3385 3346 3434 3441
intro 3442
gen 3443
mp 3349 3382 3444
gen 3445
gen 3446
mp 75 3343 3447
intro 3448
* 8 147
* 147 8
= 3450 3451
imp 65 3452
all 3453
* 0 1
= 3455 51
ind 65
= 3351 0
= 0 310
refl 51
law 3460
subst 3459 51 1 853 3461
mul0 0
law 3463
subst 3458 1 51 3462 3464
mp 3456 3457 3465
* 20 9
= 3467 0
+ 59 8
+ 69 20
= 3470 0
+ 64 8
* 9 20
= 0 3473
spec 62 0 231
spec 61 8 3475
refl 3451
law 3477
subst 3474 3451 3472 3476 3478
= 3470 45
refl 3469
law 3481
subst 3480 59 64 231 3482
subst 3471 3472 3451 3479 3483
mulS 8 0
law 3485
subst 3468 3469 3451 3484 3486
intro 3487
gen 3488
mp 3454 3466 3489
gen 3490
mp 67 3449 3491
intro 3492
* 9 147
+ 3450 147
= 3494 3495
imp 61 3496
all 3497
* 147 1
+ 3455 1
= 3499 3500
ind 61
* 9 1
= 3503 0
+ 3351 1
= 0 3505
add0 3455
law 3507
refl 3500
law 3509
subst 3506 3500 3455 3508 3510
= 0 3351
refl 3455
law 3513
subst 3512 3455 1 3464 3514
subst 1323 3455 3500 3511 3515
mul0 147
law 3517
subst 3504 1 3500 3516 3518
mp 3501 3502 3519
* 130 9
= 3521 0
+ 58 9
* 130 8
+ 3524 130
= 3525 0
+ 60 9
+ 69 8
+ 3528 130
= 3529 0
+ 60 8
s 3531
+ 3528 20
s 3533
= 3534 0
+ 3469 0
s 3536
+ 3470 8
s 3538
= 3539 0
+ 3469 147
+ 3470 9
= 3542 2796
= 0 3467
refl 3450
law 3545
subst 3544 3450 3469 3486 3546
refl 3541
law 3548
subst 3543 3469 3450 3547 3549
= 0 3542
addS 3469 0
law 3552
subst 3551 3541 3537 3553 3549
subst 3540 3541 3495 3550 3554
= 3534 147
+ 3528 0
+ 3360 8
= 3557 3558
+ 3394 8
+ 3560 0
+ 3402 8
= 3561 3562
all 3563
spec 32 59 231
spec 3564 0 3565
spec 3559 8 3566
refl 3532
law 3568
subst 3556 3531 3536 3567 3569
subst 3535 3537 3495 3555 3570
addS 60 8
law 3572
subst 3530 3532 3495 3571 3573
= 3525 2800
refl 3523
law 3576
subst 3575 58 60 231 3577
subst 3526 3527 3495 3574 3578
mulS 9 0
law 3580
subst 3522 3523 3495 3579 3581
intro 3582
gen 3583
mp 3498 3520 3584
gen 3585
mp 63 3493 3586
intro 3587
* 54 147
= 3589 147
imp 56 3590
all 3591
* 54 1
= 3593 1
ind 56
mul0 54
law 3596
mp 3594 3595 3597
* 54 9
= 3599 0
+ 55 54
+ 297 54
= 3602 0
+ 55 1
s 3604
+ 297 1
s 3606
= 3607 0
s 55
s 297
= 3610 147
refl 3609
law 3612
subst 3611 55 0 231 3613
= 3607 147
add0 55
law 3616
refl 3605
law 3618
subst 3615 3604 55 3617 3619
subst 3608 3609 147 3614 3620
addS 55 1
law 3622
subst 3603 3605 147 3621 3623
mulS 54 0
law 3625
subst 3600 3601 147 3624 3626
intro 3627
gen 3628
mp 3592 3598 3629
mp 57 3588 3630
intro 3631
* 1 147
= 3633 1
imp 52 3634
all 3635
* 1 1
= 3637 1
ind 52
mul0 1
law 3640
mp 3638 3639 3641
* 1 9
= 3643 0
+ 310 1
= 3645 0
add0 51
law 3647
subst 3646 51 1 231 3648
mulS 1 0
law 3650
subst 3644 542 1 3649 3651
intro 3652
gen 3653
mp 3636 3642 3654
mp 53 3632 3655
intro 3656
= 97 28
= 96 20
imp 3658 3659
= 112 11
imp 3661 782
all 3662
spec 43 20 231
spec 3663 8 3664
spec 3660 0 3665
= 2904 0
spec 17 8 2441
subst 3667 16 11 3668 231
subst 1522 45 11 3669 2947
mp 39 3666 3670
intro 3671
gen 3672
gen 3673
gen 3674
mp 50 3657 3675
intro 3676
+ 20 147
= 3678 2794
imp 3679 40
imp 41 3680
all 3681
= 870 2
imp 3683 88
ind 41
subst 3285 2 0 1154 231
subst 183 870 0 3686 2815
intro 3687
mp 3684 3685 3688
= 1769 12
inj 28 11
law 3691
+ 96 9
= 3693 0
subst 3694 2794 12 3438 231
= 0 3693
addS 20 0
law 3697
refl 3678
law 3699
subst 3696 3678 1769 3698 3700
subst 1908 3678 12 3695 3701
mp 3690 3692 3702
mp 39 231 3703
intro 3704
intro 3705
gen 3706
mp 3682 3689 3707
gen 3708
gen 3709
mp 44 3677 3710
intro 3711
+ 96 21
= 3713 0
+ 184 8
= 3715 0
+ 2462 0
+ 2463 0
+ 20 97
= 3718 3719
spec 3081 20 3082
spec 3720 0 3721
= 3715 16
spec 2915 8 2916
refl 22
law 3725
subst 3723 21 2462 3724 3726
subst 3716 3717 34 3722 3727
= 0 3715
+ 96 28
= 224 3730
= 3213 3124
all 3732
spec 26 20 231
spec 3733 8 3734
spec 3731 0 3735
subst 3729 22 23 3736 3726
subst 3714 22 34 3728 3737
gen 3738
gen 3739
gen 3740
mp 38 3712 3741
intro 3742
+ 20 16
= 0 235
spec 3733 0 3734
spec 3080 8 3746
refl 29
law 3748
subst 3745 29 3744 3747 3749
= 3713 97
refl 23
law 3752
subst 3751 11 16 2825 3753
subst 3714 3744 29 3750 3754
subst 3716 23 29 3755 3736
gen 3756
gen 3757
gen 3758
mp 33 3743 3759
intro 3760
+ 20 2794
= 287 3762
imp 24 3763
all 3764
+ 11 1
+ 8 2
= 3766 3767
ind 24
+ 21 1
= 3770 0
= 21 28
= 0 870
refl 2
law 3774
subst 3773 2 0 1154 3775
refl 11
law 3777
subst 3772 0 2 3776 3778
add0 11
law 3780
subst 3771 11 3767 3779 3781
mp 3768 3769 3782
s 22
s 3715
= 3785 0
s 23
s 3713
= 3788 0
+ 20 12
+ 96 3386
= 3791 97
= 0 2808
subst 3793 2794 12 3438 2871
refl 3790
law 3795
subst 3792 12 2794 3794 3796
= 0 3791
addS 20 11
law 3799
subst 3798 3790 3787 3800 3796
subst 3789 3790 3762 3797 3801
= 3785 147
refl 3784
law 3804
subst 3803 22 23 231 3805
subst 3786 3787 3762 3802 3806
addS 21 0
law 3808
subst 305 3784 3762 3807 3809
intro 3810
gen 3811
mp 3765 3783 3812
gen 3813
gen 3814
mp 27 3761 3815
intro 3816
+ 147 8
= 2794 3818
imp 17 3819
all 3820
= 2 5
ind 17
= 0 864
refl 5
law 3825
subst 3824 5 0 2426 3826
subst 3283 0 5 3827 1154
mp 3822 3823 3828
= 3386 0
s 16
+ 9 20
= 0 3832
spec 14 0 231
spec 13 8 3834
refl 3818
law 3836
subst 3833 3818 3831 3835 3837
= 3386 147
refl 12
law 3840
subst 3839 11 16 231 3841
subst 3830 3831 3818 3838 3842
subst 2809 12 3818 3843 3438
intro 3844
gen 3845
mp 3821 3829 3846
gen 3847
mp 19 3817 3848
intro 3849
+ 9 147
s 2794
= 3851 3852
imp 13 3853
all 3854
+ 147 1
= 3856 2446
ind 13
+ 9 1
= 3859 0
subst 2761 0 2 3776 2783
add0 147
law 3862
subst 3860 147 2446 3861 3863
mp 3857 3858 3864
+ 130 9
= 3866 0
s 10
s 2810
= 3869 0
s 12
s 3386
= 3872 147
refl 3871
law 3874
subst 3873 12 2794 3794 3875
= 3869 147
refl 3868
law 3878
subst 3877 10 12 231 3879
subst 3870 3871 3852 3876 3880
addS 9 0
law 3882
subst 3867 3868 3852 3881 3883
intro 3884
gen 3885
mp 3855 3865 3886
gen 3887
mp 15 3850 3888
intro 3889
+ 1 147
= 3891 147
imp 6 3892
all 3893
ind 6
mp 541 3895 819
+ 1 9
= 3897 0
s 5
s 864
= 3900 147
refl 3899
law 3902
subst 3901 5 0 231 3903
addS 1 0
law 3905
subst 3898 3899 147 3904 3906
intro 3907
gen 3908
mp 3894 3896 3909
mp 7 3890 3910
intro 3911
gen 1154
mp 4 3912 3913"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((((∀ n4 : Nat, ((((n1 + n2) + n4) = (n1 + n3)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)) → ((((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((n1 + n2) + n4) = (n1 + n3)) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → (((∃ n4 : Nat, (((n1 + n2) + n4) = (n1 + n3))) → (∃ n4 : Nat, ((n2 + n4) = n3))) ∧ ((∃ n4 : Nat, ((n2 + n4) = n3)) → (∃ n4 : Nat, (((n1 + n2) + n4) = (n1 + n3))))))))))) :=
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
