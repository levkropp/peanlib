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
= 2 0
imp 20 9
+ 0 2
= 22 13
imp 23 9
all 24
imp 25 9
= 13 0
imp 27 9
imp 26 28
imp 21 29
imp 19 30
imp 12 31
all 32
all 33
all 34"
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
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
imp 166 83
imp 182 158
all 183
all 184
= 96 8
= 20 0
+ 96 20
= 188 11
imp 187 189
imp 186 190
all 191
all 192
all 193
all 194
+ 54 0
= 147 196
all 197
* 1 20
+ 199 0
= 8 200
imp 88 201
all 202
all 203
all 204
v n6
v n5
+ 206 207
= 208 20
+ 111 96
= 210 8
* 206 0
+ 212 111
* 207 0
+ 214 96
+ 213 215
+ 70 8
= 216 217
imp 211 218
imp 209 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
= 0 20
hyp
= 11 96
imp 230 83
all 231
imp 232 83
spec 173 0 229
spec 172 20 234
s 96
+ 236 0
= 237 8
imp 238 83
all 239
imp 240 83
imp 241 83
s 111
+ 243 0
= 244 8
imp 245 83
all 246
imp 247 83
imp 248 83
= 11 111
imp 250 83
all 251
imp 252 83
imp 249 253
spec 184 20 229
spec 254 0 255
+ 96 54
+ 257 8
s 258
+ 259 0
= 260 258
imp 261 83
all 262
imp 263 83
+ 20 54
+ 265 0
spec 143 266 229
+ 9 236
+ 268 0
= 269 258
imp 270 83
all 271
imp 272 83
= 260 268
imp 274 83
all 275
imp 276 83
+ 111 54
+ 278 20
s 279
+ 280 0
+ 130 243
= 281 282
imp 283 83
all 284
imp 285 83
+ 282 0
= 287 8
imp 288 83
all 289
imp 290 83
= 281 8
imp 292 83
all 293
imp 294 83
imp 291 295
imp 286 296
+ 207 54
+ 298 96
s 299
+ 300 0
= 301 20
imp 302 83
all 303
imp 304 83
= 301 8
imp 306 83
all 307
imp 308 83
imp 92 309
imp 305 310
all 311
+ 147 130
s 266
spec 109 314 229
spec 312 313 315
spec 297 266 316
+ 314 1
= 318 313
spec 275 1 229
+ 259 1
= 321 0
* 1 8
* 54 20
s 54
+ 324 325
+ 323 326
+ 55 327
= 0 268
= 268 0
+ 199 54
+ 323 331
+ 55 332
+ 324 54
+ 323 334
+ 51 335
+ 333 336
+ 332 335
= 338 327
+ 54 1
= 340 54
* 1 96
+ 342 54
+ 199 343
* 54 96
+ 345 54
+ 199 346
+ 344 347
+ 345 325
+ 199 349
= 348 350
+ 55 344
+ 51 347
+ 352 353
+ 55 350
= 354 355
imp 351 356
imp 341 357
* 1 111
+ 359 54
+ 342 360
* 54 111
+ 362 54
+ 342 363
+ 361 364
= 365 8
+ 55 361
+ 51 364
+ 367 368
+ 55 8
= 369 370
imp 366 371
imp 341 372
all 373
= 340 20
* 1 207
+ 376 54
+ 359 377
* 54 207
+ 379 54
+ 359 380
+ 378 381
= 382 8
+ 55 378
+ 51 381
+ 384 385
= 386 217
imp 383 387
imp 375 388
all 389
all 390
* 1 206
+ 392 54
+ 376 393
+ 394 96
= 395 8
+ 55 394
+ 51 96
+ 397 398
= 399 217
imp 396 400
imp 375 401
all 402
all 403
all 404
+ 55 111
+ 406 398
= 407 217
imp 211 408
imp 375 409
all 410
all 411
all 412
all 413
+ 54 207
= 415 20
+ 406 215
= 417 217
imp 211 418
imp 416 419
all 420
all 421
all 422
all 423
all 424
spec 226 54 229
spec 425 1 426
spec 414 332 427
spec 405 335 428
spec 391 54 429
spec 374 327 430
spec 358 0 431
spec 3 54 229
mp 341 432 433
+ 331 334
= 435 326
+ 1 1
= 437 1
+ 343 346
= 439 349
+ 51 343
+ 51 346
+ 441 442
+ 51 349
= 443 444
imp 440 445
imp 438 446
+ 360 363
= 448 8
+ 51 360
+ 51 363
+ 450 451
+ 51 8
= 452 453
imp 449 454
imp 438 455
all 456
= 437 20
+ 377 380
= 459 8
+ 51 377
+ 51 380
+ 461 462
= 463 217
imp 460 464
imp 458 465
all 466
all 467
+ 393 96
= 469 8
+ 51 393
+ 471 398
= 472 217
imp 470 473
imp 458 474
all 475
all 476
all 477
+ 51 111
+ 479 398
= 480 217
imp 211 481
imp 458 482
all 483
all 484
all 485
all 486
+ 1 207
= 488 20
+ 479 215
= 490 217
imp 211 491
imp 489 492
all 493
all 494
all 495
all 496
all 497
spec 226 1 229
spec 498 1 499
spec 487 331 500
spec 478 334 501
spec 468 1 502
spec 457 326 503
spec 447 8 504
spec 3 1 229
mp 438 505 506
+ 54 54
= 508 325
+ 1 54
= 510 54
+ 51 54
+ 55 54
+ 512 513
+ 55 325
= 514 515
imp 509 516
imp 511 517
= 508 8
= 514 370
imp 519 520
imp 511 521
all 522
= 510 20
= 514 217
imp 519 525
imp 524 526
all 527
all 528
+ 54 96
= 530 8
+ 55 96
+ 512 532
= 533 217
imp 531 534
imp 524 535
all 536
all 537
all 538
+ 479 532
= 540 217
imp 211 541
imp 524 542
all 543
all 544
all 545
all 546
spec 498 54 499
spec 547 54 548
spec 539 54 549
spec 529 54 550
spec 523 325 551
spec 518 20 552
spec 6 54 229
mp 511 553 554
= 508 0
s 340
= 557 147
refl 557
law 559
subst 558 340 54 433 560
addS 54 1
law 562
subst 556 557 325 561 563
mp 509 555 564
mp 436 507 565
mp 339 434 566
= 130 336
= 147 333
* 54 8
+ 570 344
= 9 571
= 236 0
+ 571 0
= 268 574
imp 573 575
imp 572 576
= 130 8
= 243 0
= 282 11
imp 579 580
imp 578 581
all 582
= 236 8
+ 236 20
= 585 11
imp 187 586
imp 584 587
all 588
all 589
spec 194 147 229
spec 590 130 591
spec 583 333 592
spec 577 336 593
= 9 0
+ 54 8
= 596 0
+ 51 332
+ 199 1
+ 323 599
+ 55 600
+ 598 601
+ 332 600
= 603 332
+ 342 1
+ 199 605
+ 344 606
= 607 344
+ 51 344
+ 55 606
+ 609 610
= 611 352
imp 608 612
imp 511 613
+ 359 1
+ 342 615
+ 361 616
= 617 8
+ 51 361
+ 55 616
+ 619 620
= 621 370
imp 618 622
imp 511 623
all 624
+ 376 1
+ 359 626
+ 378 627
= 628 8
+ 51 378
+ 55 627
+ 630 631
= 632 217
imp 629 633
imp 524 634
all 635
all 636
+ 51 394
+ 638 532
= 639 217
imp 396 640
imp 524 641
all 642
all 643
all 644
spec 547 332 548
spec 645 600 646
spec 637 54 647
spec 625 332 648
spec 614 0 649
mp 511 650 554
+ 331 599
= 652 331
+ 343 605
= 654 343
+ 51 605
+ 441 656
= 657 441
imp 655 658
imp 438 659
+ 360 615
= 661 8
+ 51 615
+ 450 663
= 664 453
imp 662 665
imp 438 666
all 667
+ 377 626
= 669 8
+ 51 626
+ 461 671
= 672 217
imp 670 673
imp 458 674
all 675
all 676
spec 478 599 501
spec 677 1 678
spec 668 331 679
spec 660 8 680
mp 438 681 506
+ 51 1
+ 512 683
= 684 512
imp 341 685
imp 438 686
= 340 8
= 684 453
imp 688 689
imp 438 690
all 691
= 684 217
imp 688 693
imp 458 694
all 695
all 696
+ 512 398
= 698 217
imp 531 699
imp 458 700
all 701
all 702
all 703
spec 487 54 500
spec 704 1 705
spec 697 1 706
spec 692 54 707
spec 687 20 708
mp 438 709 506
mp 341 710 433
mp 653 682 711
mp 604 651 712
= 0 601
= 54 598
+ 323 344
= 54 716
+ 716 0
= 596 718
imp 88 719
imp 717 720
= 54 8
+ 54 20
= 723 11
imp 187 724
imp 722 725
all 726
all 727
spec 194 54 229
spec 728 0 729
spec 727 598 730
spec 721 601 731
= 54 332
= 54 0
+ 323 0
= 54 735
imp 734 736
spec 204 0 229
spec 203 54 738
spec 737 332 739
= 54 331
= 54 200
imp 734 742
+ 342 0
= 8 744
imp 88 745
all 746
spec 204 8 229
spec 747 54 748
spec 743 331 749
= 54 54
= 54 744
imp 734 752
+ 359 0
= 8 754
imp 88 755
all 756
spec 204 20 229
spec 757 54 758
spec 753 54 759
refl 54
law 761
mp 751 760 762
mp 741 750 763
mp 733 740 764
mp 715 732 765
+ 570 606
= 0 767
= 767 0
add0 0
law 770
+ 0 600
+ 8 606
= 773 11
= 606 0
add0 1
law 776
+ 1 599
+ 1 605
= 779 5
= 605 0
= 605 2
spec 52 20 229
refl 599
law 784
subst 782 199 1 783 785
subst 781 437 1 777 786
refl 778
law 788
subst 780 599 1 787 789
+ 0 605
= 606 791
spec 52 8 229
refl 600
law 794
subst 792 323 1 793 795
subst 775 778 437 790 796
subst 775 437 1 777 797
refl 772
law 799
subst 774 600 1 798 800
+ 0 606
= 767 802
spec 56 0 229
refl 601
law 805
subst 803 55 0 804 806
subst 769 772 2 801 807
subst 769 2 0 771 808
subst 768 601 0 809 806
mp 714 766 810
subst 597 602 333 713 811
spec 197 0 229
subst 595 196 333 812 813
mp 569 594 814
= 530 0
+ 324 1
+ 323 817
+ 51 818
+ 598 819
+ 332 818
= 821 335
+ 345 1
+ 199 823
+ 344 824
= 825 347
+ 51 824
+ 609 827
= 828 353
imp 826 829
imp 438 830
+ 362 1
+ 342 832
+ 361 833
= 834 8
+ 51 833
+ 619 836
= 837 453
imp 835 838
imp 438 839
all 840
+ 379 1
+ 359 842
+ 378 843
= 844 8
+ 51 843
+ 630 846
= 847 217
imp 845 848
imp 458 849
all 850
all 851
+ 638 398
= 853 217
imp 396 854
imp 458 855
all 856
all 857
all 858
spec 487 332 500
spec 859 818 860
spec 852 1 861
spec 841 335 862
spec 831 0 863
mp 438 864 506
+ 331 817
= 866 334
+ 343 823
= 868 346
+ 51 823
+ 441 870
= 871 442
imp 869 872
imp 438 873
+ 360 832
= 875 8
+ 51 832
+ 450 877
= 878 453
imp 876 879
imp 438 880
all 881
+ 377 842
= 883 8
+ 51 842
+ 461 885
= 886 217
imp 884 887
imp 458 888
all 889
all 890
spec 478 817 501
spec 891 1 892
spec 882 334 893
spec 874 8 894
mp 438 895 506
+ 55 1
+ 512 897
= 898 513
imp 341 899
imp 511 900
= 898 370
imp 688 902
imp 511 903
all 904
= 898 217
imp 688 906
imp 524 907
all 908
all 909
spec 539 1 549
spec 910 54 911
spec 905 54 912
spec 901 20 913
mp 511 914 554
mp 341 915 433
mp 867 896 916
mp 822 865 917
= 20 819
= 96 0
= 530 718
imp 920 921
imp 717 922
= 111 0
+ 54 111
= 925 11
imp 924 926
imp 722 927
all 928
spec 728 20 729
spec 929 598 930
spec 923 819 931
mp 715 932 765
+ 323 824
= 0 934
= 934 0
+ 1 20
spec 6 20 229
+ 1 818
+ 1 824
= 940 5
= 824 0
+ 1 817
+ 1 823
= 944 5
= 823 0
+ 20 1
add0 20
law 948
= 823 2
spec 56 20 229
refl 817
law 952
subst 950 324 20 951 953
subst 946 947 20 949 954
refl 943
law 956
subst 945 817 20 955 957
+ 0 823
= 824 959
refl 818
law 961
subst 960 323 1 793 962
subst 942 943 937 958 963
subst 942 937 20 938 964
refl 939
law 966
subst 941 818 20 965 967
+ 0 824
= 934 969
spec 52 0 229
refl 819
law 972
subst 970 51 1 971 973
subst 936 939 937 968 974
subst 936 937 20 938 975
subst 935 819 20 976 973
mp 919 933 977
subst 816 820 336 918 978
spec 197 20 229
subst 573 723 336 979 980
mp 568 815 981
subst 330 337 328 567 982
refl 313
law 984
subst 329 313 328 983 985
+ 51 600
+ 328 987
+ 327 600
= 989 327
+ 350 606
= 991 350
+ 51 606
+ 355 993
= 994 355
imp 992 995
imp 341 996
+ 362 325
+ 342 998
+ 999 616
= 1000 8
+ 55 999
+ 51 616
+ 1002 1003
= 1004 370
imp 1001 1005
imp 341 1006
all 1007
+ 379 325
+ 359 1009
+ 1010 627
= 1011 8
+ 55 1010
+ 51 627
+ 1013 1014
= 1015 217
imp 1012 1016
imp 375 1017
all 1018
all 1019
* 54 206
+ 1021 325
+ 376 1022
+ 1023 96
= 1024 8
+ 55 1023
+ 1026 398
= 1027 217
imp 1025 1028
imp 375 1029
all 1030
all 1031
all 1032
spec 414 327 427
spec 1033 600 1034
spec 1020 54 1035
spec 1008 327 1036
spec 997 0 1037
mp 341 1038 433
+ 326 599
= 1040 326
+ 349 605
= 1042 349
+ 444 656
= 1044 444
imp 1043 1045
imp 438 1046
+ 998 615
= 1048 8
+ 51 998
+ 1050 663
= 1051 453
imp 1049 1052
imp 438 1053
all 1054
+ 1009 626
= 1056 8
+ 51 1009
+ 1058 671
= 1059 217
imp 1057 1060
imp 458 1061
all 1062
all 1063
+ 1022 96
= 1065 8
+ 51 1022
+ 1067 398
= 1068 217
imp 1066 1069
imp 458 1070
all 1071
all 1072
all 1073
spec 487 326 500
spec 1074 599 1075
spec 1064 1 1076
spec 1055 326 1077
spec 1047 8 1078
mp 438 1079 506
+ 325 1
= 1081 325
+ 515 683
= 1083 515
imp 1082 1084
imp 341 1085
= 1081 8
= 1083 370
imp 1087 1088
imp 341 1089
all 1090
= 1083 217
imp 1087 1092
imp 375 1093
all 1094
all 1095
+ 325 96
= 1097 8
+ 515 398
= 1099 217
imp 1098 1100
imp 375 1101
all 1102
all 1103
all 1104
spec 414 325 427
spec 1105 1 1106
spec 1096 54 1107
spec 1091 325 1108
spec 1086 20 1109
mp 341 1110 433
spec 3 325 229
mp 1082 1111 1112
mp 1041 1080 1113
mp 990 1039 1114
= 1 987
= 314 328
+ 570 350
= 259 1118
= 1 0
+ 1118 0
= 321 1121
imp 1120 1122
imp 1119 1123
= 280 8
+ 280 1
= 1126 11
imp 1120 1127
imp 1125 1128
all 1129
= 300 8
+ 300 20
= 1132 11
imp 187 1133
imp 1131 1134
all 1135
all 1136
spec 194 314 229
spec 1137 1 1138
spec 1130 328 1139
spec 1124 987 1140
= 259 0
+ 54 266
+ 54 258
= 1144 0
+ 55 335
+ 598 1146
+ 55 347
+ 609 1148
= 1149 355
imp 351 1150
imp 511 1151
+ 55 364
+ 619 1153
= 1154 370
imp 366 1155
imp 511 1156
all 1157
+ 55 381
+ 630 1159
= 1160 217
imp 383 1161
imp 524 1162
all 1163
all 1164
spec 645 335 646
spec 1165 54 1166
spec 1158 327 1167
spec 1152 0 1168
mp 511 1169 554
mp 339 1170 566
= 266 1146
= 258 0
= 1144 718
imp 1173 1174
imp 717 1175
= 279 0
+ 54 279
= 1178 11
imp 1177 1179
imp 722 1180
all 1181
spec 728 266 729
spec 1182 598 1183
spec 1176 1146 1184
mp 715 1185 765
+ 336 601
+ 335 600
= 1188 335
+ 347 606
= 1190 347
+ 353 610
= 1192 1148
imp 1191 1193
imp 511 1194
+ 364 616
= 1196 8
+ 368 620
= 1198 370
imp 1197 1199
imp 511 1200
all 1201
+ 381 627
= 1203 8
+ 385 631
= 1205 217
imp 1204 1206
imp 524 1207
all 1208
all 1209
+ 1021 54
+ 376 1211
+ 1212 96
= 1213 8
+ 51 1212
+ 1215 532
= 1216 217
imp 1214 1217
imp 524 1218
all 1219
all 1220
all 1221
spec 547 335 548
spec 1222 600 1223
spec 1210 54 1224
spec 1202 335 1225
spec 1195 0 1226
mp 511 1227 554
+ 334 599
= 1229 334
+ 346 605
= 1231 346
+ 442 656
= 1233 442
imp 1232 1234
imp 438 1235
+ 363 615
= 1237 8
+ 451 663
= 1239 453
imp 1238 1240
imp 438 1241
all 1242
+ 380 626
= 1244 8
+ 462 671
= 1246 217
imp 1245 1247
imp 458 1248
all 1249
all 1250
+ 1211 96
= 1252 8
+ 51 1211
+ 1254 398
= 1255 217
imp 1253 1256
imp 458 1257
all 1258
all 1259
all 1260
spec 487 334 500
spec 1261 599 1262
spec 1251 1 1263
spec 1243 334 1264
spec 1236 8 1265
mp 438 1266 506
+ 513 683
= 1268 513
imp 341 1269
imp 341 1270
= 1268 370
imp 688 1272
imp 341 1273
all 1274
= 1268 217
imp 688 1276
imp 375 1277
all 1278
all 1279
+ 513 398
= 1281 217
imp 531 1282
imp 375 1283
all 1284
all 1285
all 1286
spec 414 54 427
spec 1287 1 1288
spec 1280 54 1289
spec 1275 54 1290
spec 1271 20 1291
mp 341 1292 433
mp 341 1293 433
mp 1230 1267 1294
mp 1189 1228 1295
= 265 336
+ 323 347
= 257 1298
+ 1298 0
= 258 1300
imp 88 1301
imp 1299 1302
= 278 8
= 279 11
imp 187 1305
imp 1304 1306
all 1307
= 298 8
+ 298 20
= 1310 11
imp 187 1311
imp 1309 1312
all 1313
all 1314
spec 194 265 229
spec 1315 0 1316
spec 1308 336 1317
spec 1303 601 1318
= 257 0
+ 819 598
+ 818 332
= 1322 335
+ 824 344
= 1324 347
+ 827 609
= 1326 353
imp 1325 1327
imp 438 1328
+ 833 361
= 1330 8
+ 836 619
= 1332 453
imp 1331 1333
imp 438 1334
all 1335
+ 843 378
= 1337 8
+ 846 630
= 1339 217
imp 1338 1340
imp 458 1341
all 1342
all 1343
+ 1021 1
+ 376 1345
+ 1346 96
= 1347 8
+ 51 1346
+ 1349 398
= 1350 217
imp 1348 1351
imp 458 1352
all 1353
all 1354
all 1355
spec 487 818 500
spec 1356 332 1357
spec 1344 1 1358
spec 1336 335 1359
spec 1329 0 1360
mp 438 1361 506
+ 817 331
= 1363 334
+ 823 343
= 1365 346
+ 870 441
= 1367 442
imp 1366 1368
imp 438 1369
+ 832 360
= 1371 8
+ 877 450
= 1373 453
imp 1372 1374
imp 438 1375
all 1376
+ 842 377
= 1378 8
+ 885 461
= 1380 217
imp 1379 1381
imp 458 1382
all 1383
all 1384
+ 1345 96
= 1386 8
+ 51 1345
+ 1388 398
= 1389 217
imp 1387 1390
imp 458 1391
all 1392
all 1393
all 1394
spec 487 817 500
spec 1395 331 1396
spec 1385 1 1397
spec 1377 334 1398
spec 1370 8 1399
mp 438 1400 506
+ 897 512
= 1402 513
imp 511 1403
imp 341 1404
= 510 8
= 1402 370
imp 1406 1407
imp 341 1408
all 1409
= 1402 217
imp 1406 1411
imp 375 1412
all 1413
all 1414
+ 1 96
= 1416 8
+ 897 398
= 1418 217
imp 1417 1419
imp 375 1420
all 1421
all 1422
all 1423
spec 414 1 427
spec 1424 54 1425
spec 1415 54 1426
spec 1410 54 1427
spec 1405 20 1428
mp 341 1429 433
mp 511 1430 554
mp 1364 1401 1431
mp 1323 1362 1432
= 96 934
+ 934 0
= 257 1435
imp 734 1436
imp 1434 1437
= 111 8
= 278 11
imp 734 1440
imp 1439 1441
all 1442
= 207 8
+ 207 20
= 1445 11
imp 187 1446
imp 1444 1447
all 1448
all 1449
spec 194 20 229
spec 1450 54 1451
spec 1443 819 1452
spec 1438 598 1453
mp 919 1454 977
mp 715 1455 765
subst 1320 1321 336 1433 1456
mp 1297 1319 1457
mp 714 1458 810
subst 1173 1187 1146 1296 1459
mp 1172 1186 1460
subst 1145 1147 328 1171 1461
spec 197 266 229
subst 1142 1143 328 1462 1463
mp 1117 1141 1464
= 1 600
= 1 735
imp 1120 1467
spec 203 1 738
spec 1468 600 1469
= 1 599
= 1 200
imp 1120 1472
spec 747 1 748
spec 1473 599 1474
= 1 1
= 1 744
imp 1120 1477
spec 757 1 758
spec 1478 1 1479
refl 1
law 1481
mp 1476 1480 1482
mp 1471 1475 1483
mp 1466 1470 1484
mp 1116 1465 1485
subst 322 988 328 1115 1486
subst 322 328 313 986 1487
mp 319 320 1488
intro 1489
mp 277 317 1490
= 10 257
imp 1492 83
all 1493
imp 1494 83
= 131 278
imp 1496 83
all 1497
imp 1498 83
+ 278 8
= 287 1500
imp 1501 83
all 1502
imp 1503 83
imp 248 1504
imp 1499 1505
= 237 298
imp 1507 83
all 1508
imp 1509 83
+ 585 0
+ 298 8
= 1511 1512
imp 1513 83
all 1514
imp 1515 83
imp 92 1516
imp 1510 1517
all 1518
= 244 96
imp 1520 83
all 1521
imp 1522 83
+ 243 20
+ 1524 0
= 1525 119
imp 1526 83
all 1527
imp 1528 83
imp 92 1529
imp 1523 1530
all 1531
all 1532
spec 128 147 229
spec 1533 265 1534
spec 1519 130 1535
spec 1506 0 1536
mp 1495 1537 229
mp 241 1538 229
mp 273 1491 1539
mp 264 267 1540
intro 1541
mp 242 256 1542
mp 233 235 1543
= 10 96
imp 1545 83
all 1546
imp 1547 83
imp 1548 83
spec 184 0 229
spec 183 20 1550
+ 8 20
+ 1552 96
s 1553
+ 1554 0
= 1555 1553
imp 1556 83
all 1557
imp 1558 83
+ 16 20
spec 143 1560 229
+ 20 96
+ 1562 9
+ 1563 0
= 1564 1553
imp 1565 83
all 1566
imp 1567 83
= 1555 1563
imp 1569 83
all 1570
imp 1571 83
+ 1562 111
s 1573
+ 1574 0
+ 96 111
+ 1576 130
= 1575 1577
imp 1578 83
all 1579
imp 1580 83
+ 1577 0
= 1582 8
imp 1583 83
all 1584
imp 1585 83
= 1575 8
imp 1587 83
all 1588
imp 1589 83
imp 1586 1590
imp 1581 1591
+ 1576 207
s 1593
+ 1594 0
= 1595 20
imp 1596 83
all 1597
imp 1598 83
= 1595 8
imp 1600 83
all 1601
imp 1602 83
imp 92 1603
imp 1599 1604
all 1605
+ 1552 147
s 1560
spec 109 1608 229
spec 1606 1607 1609
spec 1592 1560 1610
+ 1608 1
= 1612 1607
spec 1570 1 229
+ 1554 1
= 1615 0
+ 570 334
+ 55 1617
= 0 1563
= 1563 0
+ 570 817
+ 51 1621
+ 1622 333
+ 1621 332
= 1624 1617
+ 324 823
+ 1626 344
+ 324 346
= 1627 1628
+ 51 1626
+ 1630 352
+ 55 1628
= 1631 1632
imp 1629 1633
imp 511 1634
+ 345 832
+ 1636 361
= 1637 8
+ 51 1636
+ 1639 367
= 1640 370
imp 1638 1641
imp 511 1642
all 1643
+ 362 842
+ 1645 378
= 1646 8
+ 51 1645
+ 1648 384
= 1649 217
imp 1647 1650
imp 524 1651
all 1652
all 1653
+ 379 1345
+ 1655 96
= 1656 8
+ 51 1655
+ 1658 532
= 1659 217
imp 1657 1660
imp 524 1661
all 1662
all 1663
all 1664
spec 547 1621 548
spec 1665 332 1666
spec 1654 54 1667
spec 1644 1617 1668
spec 1635 0 1669
mp 511 1670 554
+ 55 823
+ 1672 441
+ 55 346
= 1673 1674
imp 1366 1675
imp 341 1676
+ 55 832
+ 1678 450
= 1679 370
imp 1372 1680
imp 341 1681
all 1682
+ 55 842
+ 1684 461
= 1685 217
imp 1379 1686
imp 375 1687
all 1688
all 1689
+ 55 1345
+ 1691 398
= 1692 217
imp 1387 1693
imp 375 1694
all 1695
all 1696
all 1697
spec 414 817 427
spec 1698 331 1699
spec 1690 54 1700
spec 1683 334 1701
spec 1677 8 1702
mp 341 1703 433
mp 1364 1704 1431
mp 1625 1671 1705
= 1552 1622
+ 323 1626
= 1562 1708
+ 1708 0
= 1563 1710
imp 595 1711
imp 1709 1712
= 1576 8
= 130 0
= 1577 11
imp 1715 1716
imp 1714 1717
all 1718
+ 111 207
= 1720 8
+ 1720 20
= 1722 11
imp 187 1723
imp 1721 1724
all 1725
all 1726
spec 194 1552 229
spec 1727 147 1728
spec 1719 1622 1729
spec 1713 333 1730
= 1562 0
+ 570 599
+ 51 1733
+ 1734 819
+ 1733 818
= 1736 1621
+ 324 605
+ 1738 824
= 1739 1626
+ 51 1738
+ 1741 827
= 1742 1630
imp 1740 1743
imp 438 1744
+ 345 615
+ 1746 833
= 1747 8
+ 51 1746
+ 1749 836
= 1750 453
imp 1748 1751
imp 438 1752
all 1753
+ 362 626
+ 1755 843
= 1756 8
+ 51 1755
+ 1758 846
= 1759 217
imp 1757 1760
imp 458 1761
all 1762
all 1763
+ 392 1
+ 379 1765
+ 1766 96
= 1767 8
+ 51 1766
+ 1769 398
= 1770 217
imp 1768 1771
imp 458 1772
all 1773
all 1774
all 1775
spec 487 1733 500
spec 1776 818 1777
spec 1764 1 1778
spec 1754 1621 1779
spec 1745 0 1780
mp 438 1781 506
+ 599 817
= 1783 817
+ 605 823
= 1785 823
+ 55 605
+ 1787 870
= 1788 1672
imp 1786 1789
imp 341 1790
+ 615 832
= 1792 8
+ 55 615
+ 1794 877
= 1795 370
imp 1793 1796
imp 341 1797
all 1798
+ 626 842
= 1800 8
+ 55 626
+ 1802 885
= 1803 217
imp 1801 1804
imp 375 1805
all 1806
all 1807
+ 1765 96
= 1809 8
+ 55 1765
+ 1811 398
= 1812 217
imp 1810 1813
imp 375 1814
all 1815
all 1816
all 1817
spec 414 599 427
spec 1818 817 1819
spec 1808 54 1820
spec 1799 817 1821
spec 1791 8 1822
mp 341 1823 433
+ 683 897
= 1825 897
imp 438 1826
imp 511 1827
= 437 8
= 1825 370
imp 1829 1830
imp 511 1831
all 1832
= 1825 217
imp 1829 1834
imp 524 1835
all 1836
all 1837
+ 683 532
= 1839 217
imp 1417 1840
imp 524 1841
all 1842
all 1843
all 1844
spec 547 1 548
spec 1845 1 1846
spec 1838 54 1847
spec 1833 1 1848
spec 1828 20 1849
mp 511 1850 554
mp 438 1851 506
mp 1784 1824 1852
mp 1737 1782 1853
= 8 1734
+ 323 1738
= 20 1856
+ 1856 0
= 1562 1858
imp 920 1859
imp 1857 1860
= 1576 11
imp 924 1862
imp 186 1863
all 1864
= 117 11
imp 187 1866
imp 1439 1867
all 1868
all 1869
spec 194 8 229
spec 1870 20 1871
spec 1865 1734 1872
spec 1861 819 1873
= 0 1856
= 1856 0
+ 1 8
spec 6 8 229
+ 1 1733
+ 1 1738
= 1880 5
= 1738 0
+ 8 1
add0 8
law 1884
+ 8 599
+ 20 605
= 1887 28
refl 1886
law 1889
subst 1888 599 1 787 1890
= 1738 791
spec 56 8 229
refl 1733
law 1894
subst 1892 570 8 1893 1895
subst 1882 1886 1883 1891 1896
subst 1882 1883 8 1885 1897
refl 1879
law 1899
subst 1881 1733 8 1898 1900
+ 0 1738
= 1856 1902
refl 1734
law 1904
subst 1903 51 1 971 1905
subst 1876 1879 1877 1901 1906
subst 1876 1877 8 1878 1907
subst 1875 1734 8 1908 1905
mp 1855 1874 1909
mp 919 1910 977
subst 1732 1735 1622 1854 1911
mp 1707 1731 1912
mp 569 1913 814
subst 1620 1623 1618 1706 1914
refl 1607
law 1916
subst 1619 1607 1618 1915 1917
+ 1618 987
+ 1617 600
= 1920 1617
+ 1628 606
= 1922 1628
+ 1632 993
= 1924 1632
imp 1923 1925
imp 341 1926
+ 345 363
+ 1928 616
= 1929 8
+ 55 1928
+ 1931 1003
= 1932 370
imp 1930 1933
imp 341 1934
all 1935
+ 362 380
+ 1937 627
= 1938 8
+ 55 1937
+ 1940 1014
= 1941 217
imp 1939 1942
imp 375 1943
all 1944
all 1945
+ 379 1211
+ 1947 96
= 1948 8
+ 55 1947
+ 1950 398
= 1951 217
imp 1949 1952
imp 375 1953
all 1954
all 1955
all 1956
spec 414 1617 427
spec 1957 600 1958
spec 1946 54 1959
spec 1936 1617 1960
spec 1927 0 1961
mp 341 1962 433
+ 1674 656
= 1964 1674
imp 1232 1965
imp 341 1966
+ 55 363
+ 1968 663
= 1969 370
imp 1238 1970
imp 341 1971
all 1972
+ 55 380
+ 1974 671
= 1975 217
imp 1245 1976
imp 375 1977
all 1978
all 1979
+ 55 1211
+ 1981 398
= 1982 217
imp 1253 1983
imp 375 1984
all 1985
all 1986
all 1987
spec 414 334 427
spec 1988 599 1989
spec 1980 54 1990
spec 1973 334 1991
spec 1967 8 1992
mp 341 1993 433
mp 1230 1994 1294
mp 1921 1963 1995
= 1608 1618
+ 570 1628
= 1554 1998
+ 1998 0
= 1615 2000
imp 1120 2001
imp 1999 2002
= 1574 8
+ 1574 1
= 2005 11
imp 1120 2006
imp 2004 2007
all 2008
= 1594 8
+ 1594 20
= 2011 11
imp 187 2012
imp 2010 2013
all 2014
all 2015
spec 194 1608 229
spec 2016 1 2017
spec 2009 1618 2018
spec 2003 987 2019
= 1554 0
+ 54 1560
+ 54 1553
= 2023 0
+ 55 1621
+ 598 2025
+ 332 1621
= 2027 1617
+ 344 1626
= 2029 1628
+ 55 1626
+ 609 2031
= 2032 1632
imp 2030 2033
imp 511 2034
+ 361 1636
= 2036 8
+ 55 1636
+ 619 2038
= 2039 370
imp 2037 2040
imp 511 2041
all 2042
+ 378 1645
= 2044 8
+ 55 1645
+ 630 2046
= 2047 217
imp 2045 2048
imp 524 2049
all 2050
all 2051
spec 645 1621 646
spec 2052 54 2053
spec 2043 1617 2054
spec 2035 0 2055
mp 511 2056 554
+ 441 1672
= 2058 1674
imp 869 2059
imp 511 2060
+ 450 1678
= 2062 370
imp 876 2063
imp 511 2064
all 2065
+ 461 1684
= 2067 217
imp 884 2068
imp 524 2069
all 2070
all 2071
+ 471 532
= 2073 217
imp 470 2074
imp 524 2075
all 2076
all 2077
all 2078
spec 547 331 548
spec 2079 817 2080
spec 2072 54 2081
spec 2066 334 2082
spec 2061 8 2083
mp 511 2084 554
mp 867 2085 916
mp 2028 2057 2086
= 1560 2025
= 1553 0
= 2023 718
imp 2089 2090
imp 717 2091
= 1573 0
+ 54 1573
= 2094 11
imp 2093 2095
imp 722 2096
all 2097
spec 728 1560 729
spec 2098 598 2099
spec 2092 2025 2100
mp 715 2101 765
+ 55 1733
+ 2103 819
+ 55 1738
+ 2105 827
= 2106 2031
imp 1740 2107
imp 341 2108
+ 55 1746
+ 2110 836
= 2111 370
imp 1748 2112
imp 341 2113
all 2114
+ 55 1755
+ 2116 846
= 2117 217
imp 1757 2118
imp 375 2119
all 2120
all 2121
+ 55 1766
+ 2123 398
= 2124 217
imp 1768 2125
imp 375 2126
all 2127
all 2128
all 2129
spec 414 1733 427
spec 2130 818 2131
spec 2122 54 2132
spec 2115 1621 2133
spec 2109 0 2134
mp 341 2135 433
mp 1737 2136 1853
= 16 2103
+ 570 1738
= 1552 2139
+ 2139 0
= 1553 2141
imp 920 2142
imp 2140 2143
= 1562 8
= 1573 11
imp 924 2146
imp 2145 2147
all 2148
+ 1576 20
= 2150 11
imp 187 2151
imp 1714 2152
all 2153
all 2154
spec 194 16 229
spec 2155 20 2156
spec 2149 2103 2157
spec 2144 819 2158
= 1552 0
+ 601 1734
+ 600 1733
= 2162 1733
+ 606 1738
= 2164 1738
+ 610 1741
= 2166 2105
imp 2165 2167
imp 341 2168
+ 616 1746
= 2170 8
+ 620 1749
= 2172 370
imp 2171 2173
imp 341 2174
all 2175
+ 627 1755
= 2177 8
+ 631 1758
= 2179 217
imp 2178 2180
imp 375 2181
all 2182
all 2183
+ 376 1765
+ 2185 96
= 2186 8
+ 55 2185
+ 2188 398
= 2189 217
imp 2187 2190
imp 375 2191
all 2192
all 2193
all 2194
spec 414 600 427
spec 2195 1733 2196
spec 2184 54 2197
spec 2176 1733 2198
spec 2169 0 2199
mp 341 2200 433
+ 599 599
= 2202 599
+ 605 605
= 2204 605
+ 656 1787
= 2206 1787
imp 2205 2207
imp 511 2208
+ 615 615
= 2210 8
+ 663 1794
= 2212 370
imp 2211 2213
imp 511 2214
all 2215
+ 626 626
= 2217 8
+ 671 1802
= 2219 217
imp 2218 2220
imp 524 2221
all 2222
all 2223
+ 51 1765
+ 2225 532
= 2226 217
imp 1810 2227
imp 524 2228
all 2229
all 2230
all 2231
spec 547 599 548
spec 2232 599 2233
spec 2224 54 2234
spec 2216 599 2235
spec 2209 8 2236
mp 511 2237 554
+ 683 683
= 2239 683
imp 438 2240
imp 438 2241
= 2239 453
imp 1829 2243
imp 438 2244
all 2245
= 2239 217
imp 1829 2247
imp 458 2248
all 2249
all 2250
+ 683 398
= 2252 217
imp 1417 2253
imp 458 2254
all 2255
all 2256
all 2257
spec 487 1 500
spec 2258 1 2259
spec 2251 1 2260
spec 2246 1 2261
spec 2242 20 2262
mp 438 2263 506
mp 438 2264 506
mp 2203 2238 2265
mp 2163 2201 2266
= 8 767
+ 767 0
= 1552 2269
imp 187 2270
imp 2268 2271
= 1562 11
imp 920 2273
imp 40 2274
all 2275
spec 194 0 229
spec 193 8 2277
spec 2276 601 2278
spec 2272 1734 2279
mp 714 2280 810
mp 1855 2281 1909
subst 2160 2161 2103 2267 2282
mp 2138 2159 2283
mp 919 2284 977
subst 2089 2104 2025 2137 2285
mp 2088 2102 2286
subst 2024 2026 1618 2087 2287
spec 197 1560 229
subst 2021 2022 1618 2288 2289
mp 1997 2020 2290
mp 1116 2291 1485
subst 1616 1919 1618 1996 2292
subst 1616 1618 1607 1918 2293
mp 1613 1614 2294
intro 2295
mp 1572 1611 2296
+ 1562 0
= 2298 1552
imp 2299 83
all 2300
imp 2301 83
+ 1576 0
= 2303 1562
imp 2304 83
all 2305
imp 2306 83
+ 1562 8
= 1582 2308
imp 2309 83
all 2310
imp 2311 83
imp 166 2312
imp 2307 2313
+ 1720 0
= 2315 1576
imp 2316 83
all 2317
imp 2318 83
+ 1722 0
+ 1576 8
= 2320 2321
imp 2322 83
all 2323
imp 2324 83
imp 92 2325
imp 2319 2326
all 2327
+ 207 206
+ 2329 0
= 2330 96
imp 2331 83
all 2332
imp 2333 83
+ 2329 20
+ 2335 0
= 2336 119
imp 2337 83
all 2338
imp 2339 83
imp 92 2340
imp 2334 2341
all 2342
all 2343
spec 128 1552 229
spec 2344 16 2345
spec 2328 147 2346
spec 2314 20 2347
= 112 8
imp 2349 83
all 2350
imp 2351 83
= 2303 21
imp 2353 83
all 2354
imp 2355 83
imp 2352 2356
imp 101 2357
+ 207 0
= 2359 96
imp 2360 83
all 2361
imp 2362 83
+ 1445 0
= 2364 119
imp 2365 83
all 2366
imp 2367 83
imp 92 2368
imp 2363 2369
all 2370
all 2371
spec 128 8 229
spec 2372 0 2373
spec 126 20 2374
spec 2358 8 2375
mp 92 2376 229
imp 920 2352
spec 94 20 229
spec 2378 8 2379
refl 8
law 2381
subst 228 8 20 229 2382
mp 40 2380 2383
mp 101 2377 2384
mp 2302 2348 2385
mp 1548 2386 229
mp 1568 2297 2387
mp 1559 1561 2388
intro 2389
mp 1549 1551 2390
mp 105 1544 2391
mp 228 229 2392
intro 2393
intro 2394
intro 2395
intro 2396
intro 2397
gen 2398
gen 2399
gen 2400
intro 2401
v n7
* 2403 8
+ 2404 207
* 206 8
+ 2406 111
+ 2405 2407
= 2408 0
* 208 0
+ 2410 210
+ 2403 206
* 2412 8
+ 207 111
+ 2413 2414
= 2415 0
+ 70 210
* 96 8
+ 2418 2414
+ 2418 0
= 2419 2420
refl 2417
law 2422
subst 2421 210 8 229 2423
+ 64 2414
= 2415 2425
refl 2411
law 2427
subst 2426 208 20 229 2428
subst 2416 2417 217 2424 2429
* 0 207
* 0 206
+ 2432 1576
+ 2431 2433
= 0 2415
+ 2431 2432
+ 2436 1576
* 8 206
* 8 2403
+ 2438 2439
+ 2440 0
+ 2439 0
+ 2438 2442
= 2441 2443
* 20 2403
+ 2445 8
+ 2446 0
+ 2445 11
= 2447 2448
all 2449
spec 26 2431 229
spec 2450 2432 2451
spec 2444 1576 2452
+ 2436 210
+ 2440 2414
= 2455 2441
+ 0 207
= 2359 2457
spec 18 111 229
spec 2458 96 2459
refl 2454
law 2461
subst 2456 210 1576 2460 2462
+ 0 2414
= 2415 2464
= 2413 0
* 2329 0
+ 206 2403
* 2468 8
= 2469 0
+ 214 212
+ 2406 2404
= 2472 0
+ 2431 212
+ 2438 2404
+ 2438 0
= 2475 2476
* 2403 0
* 0 2403
= 2478 2479
spec 66 206 229
spec 2480 0 2481
refl 2474
law 2483
subst 2477 212 2432 2482 2484
+ 0 2404
= 2472 2486
= 212 2432
spec 66 207 229
spec 2488 0 2489
refl 2471
law 2491
subst 2487 214 2431 2490 2492
subst 2473 2474 2436 2485 2493
* 2468 0
+ 212 2478
= 2495 2496
+ 2403 8
* 2498 0
+ 2478 59
= 2499 2500
all 2501
spec 80 207 229
spec 2502 206 2503
spec 2497 0 2504
subst 2470 2471 2436 2494 2505
= 2413 64
+ 2403 0
+ 0 2403
= 2508 2509
spec 18 206 229
spec 2510 207 2511
refl 2410
law 2513
subst 2507 208 2329 2512 2514
subst 2466 2467 2436 2506 2515
subst 2465 2410 2436 2516 2428
subst 2416 2454 2437 2463 2517
subst 2416 2437 2434 2453 2518
subst 2435 2411 2434 2519 2428
+ 2432 111
+ 2431 96
+ 2521 2522
+ 2439 207
+ 2438 111
+ 2524 2525
= 2526 0
+ 2431 1576
+ 2432 2528
+ 2439 2476
= 2530 2443
v n8
* 20 2532
+ 2533 11
+ 2533 0
+ 8 2535
= 2534 2536
all 2537
spec 37 2432 229
spec 2538 2431 2539
spec 2531 1576 2540
+ 111 2522
+ 2432 2542
+ 207 2525
+ 2439 2544
= 2545 2442
= 2544 0
+ 2431 210
+ 2438 2414
= 2549 2476
refl 2548
law 2551
subst 2550 210 1576 2460 2552
+ 207 2476
+ 2438 2359
= 2554 2555
+ 206 11
+ 206 0
+ 8 2558
= 2557 2559
all 2560
spec 37 111 229
spec 2561 2431 2562
spec 2556 96 2563
subst 2547 2548 2528 2553 2564
refl 2543
law 2566
subst 2546 2542 2528 2565 2567
+ 2524 0
+ 2439 2359
= 2569 2570
+ 2533 8
+ 2572 0
= 2573 2534
all 2574
spec 26 2432 229
spec 2575 111 2576
spec 2571 2522 2577
subst 2527 2543 2529 2568 2578
subst 2527 2529 2434 2541 2579
+ 2521 215
+ 2524 2407
= 2582 2569
+ 0 111
= 2407 2584
refl 215
law 2586
subst 2585 214 2431 2490 2587
refl 2581
law 2589
subst 2583 215 2522 2588 2590
+ 0 2407
= 2408 2592
= 2405 2457
refl 213
law 2595
subst 2594 212 2432 2482 2596
refl 216
law 2598
subst 2593 213 2521 2597 2599
subst 2409 2581 2523 2591 2600
subst 2409 2523 2434 2580 2601
subst 2409 2434 2411 2520 2602
subst 2409 2411 217 2430 2603
intro 2604
intro 2605
gen 2606
gen 2607
gen 2608
gen 2609
gen 2610
gen 2611
gen 2612
mp 227 2402 2613
intro 2614
+ 342 8
= 0 2616
= 2616 0
spec 6 0 229
= 2616 16
refl 200
law 2621
subst 2620 199 1 783 2622
subst 2618 5 0 2619 2623
subst 2617 200 0 2624 2622
subst 187 0 200 2625 229
intro 2626
gen 2627
gen 2628
gen 2629
mp 205 2615 2630
intro 2631
+ 0 54
spec 18 0 229
spec 17 54 2634
+ 8 54
= 0 2636
= 2636 0
s 2
s 1883
= 2640 147
refl 2639
law 2642
subst 2641 2 0 771 2643
addS 0 1
law 2645
subst 2638 2639 147 2644 2646
refl 2633
law 2648
subst 2637 2633 147 2647 2649
subst 595 2633 196 2635 2650
gen 2651
mp 198 2632 2652
intro 2653
= 210 0
= 1562 28
refl 1552
law 2657
subst 2656 20 0 229 2658
+ 0 96
= 210 2660
refl 188
law 2662
subst 2661 96 8 229 2663
subst 2655 1552 11 2659 2664
intro 2665
intro 2666
gen 2667
gen 2668
gen 2669
gen 2670
mp 195 2654 2671
intro 2672
imp 158 83
spec 180 0 229
spec 179 8 2675
mp 2674 2676 229
mp 166 229 2677
intro 2678
dne 2679
intro 2680
gen 2681
gen 2682
mp 185 2673 2683
intro 2684
= 0 8
imp 2686 83
spec 169 0 229
spec 168 8 2688
imp 105 83
imp 2690 233
spec 160 8 229
spec 2691 0 2692
mp 154 2693 229
mp 158 2689 2694
imp 187 105
spec 94 8 229
spec 2696 0 2697
refl 0
law 2699
subst 2686 0 8 229 2700
mp 88 2698 2701
mp 92 229 2702
intro 2703
mp 2687 2695 2704
intro 2705
gen 2706
gen 2707
mp 181 2685 2708
intro 2709
= 131 20
imp 2711 83
all 2712
imp 2713 83
spec 143 8 229
= 237 20
imp 2716 83
all 2717
imp 2718 83
imp 92 241
imp 2719 2720
= 244 20
imp 2722 83
all 2723
imp 2724 83
imp 92 248
imp 2725 2726
all 2727
spec 109 9 229
spec 2728 0 2729
spec 2721 8 2730
imp 187 83
imp 2732 241
imp 105 2733
spec 169 8 229
spec 2734 0 2735
mp 92 2736 229
mp 162 2737 229
mp 166 2731 2738
mp 158 2739 229
mp 2714 2715 2740
intro 2741
dne 2742
intro 2743
intro 2744
gen 2745
gen 2746
mp 174 2710 2747
intro 2748
spec 152 0 229
mp 146 2750 229
spec 1521 0 229
+ 243 8
= 2753 0
= 0 96
= 0 117
refl 119
law 2757
subst 2756 119 20 229 2758
refl 20
law 2760
subst 2755 20 119 2759 2761
= 2753 112
subst 228 8 147 229 2382
+ 54 2660
+ 96 147
+ 111 9
= 0 2767
= 2767 0
+ 96 196
+ 111 596
= 2771 0
+ 54 97
+ 111 8
+ 54 2774
= 2775 196
= 112 2584
spec 18 96 229
spec 2777 0 2778
refl 2773
law 2780
subst 2776 97 2660 2779 2781
+ 111 196
+ 54 112
= 2783 2784
+ 207 11
+ 8 2359
= 2786 2787
all 2788
spec 37 96 229
spec 2789 54 2790
spec 2785 0 2791
subst 2772 2773 2765 2782 2792
= 2767 112
refl 2766
law 2795
subst 2794 147 196 2651 2796
subst 2769 2770 2765 2793 2797
subst 2768 2766 2765 2798 2796
+ 530 0
+ 925 8
= 2801 0
+ 925 0
= 2803 2784
+ 596 0
+ 54 11
= 2805 2806
all 2807
spec 26 54 229
spec 2808 96 2809
spec 2804 0 2810
subst 2802 2773 2765 2782 2811
= 2753 16
spec 2777 54 2778
= 0 278
= 278 0
+ 96 1
s 2817
+ 111 1
s 2819
= 2820 147
add0 96
law 2822
refl 2818
law 2824
subst 2821 2817 96 2823 2825
addS 96 1
law 2827
subst 2816 2818 236 2826 2828
refl 257
law 2830
subst 2815 257 236 2829 2831
subst 579 257 530 2814 2832
refl 237
law 2834
subst 2813 236 530 2833 2835
subst 2754 2800 2765 2812 2836
subst 2754 2765 2766 2799 2837
subst 2763 147 8 2764 2838
subst 2754 119 20 2762 2839
mp 2716 2752 2840
intro 2841
mp 1523 229 2842
intro 2843
gen 2844
mp 150 2751 2845
intro 2846
dne 2847
mp 2719 229 2848
intro 2849
= 96 97
subst 2686 0 1 229 2700
= 0 2817
refl 947
law 2854
subst 2853 947 20 949 2855
subst 2851 1 0 2852 2856
subst 920 28 8 229 2857
mp 40 229 2858
intro 2859
dne 2860
mp 2719 229 2861
intro 2862
mp 146 2850 2863
intro 2864
dne 2865
mp 2719 229 2866
intro 2867
gen 2868
mp 91 229 2869
intro 2870
dne 2871
intro 2872
intro 2873
gen 2874
gen 2875
mp 170 2749 2876
intro 2877
= 11 130
imp 2879 83
all 2880
imp 2881 83
imp 182 2882
all 2883
imp 160 2884
all 2885
imp 86 83
= 11 1
imp 2888 83
all 2889
imp 2890 83
imp 2887 2891
all 2892
ind 160
spec 86 0 229
mp 86 229 2895
intro 2896
dne 2897
intro 2898
gen 2899
mp 2893 2894 2900
= 28 236
imp 2902 83
all 2903
imp 2904 83
= 11 243
imp 2906 83
all 2907
imp 2908 83
spec 137 0 229
spec 136 20 2910
imp 2352 83
imp 2912 253
spec 2913 0 229
= 244 9
imp 2915 83
all 2916
imp 2917 83
imp 2352 2918
spec 137 20 229
spec 2919 0 2920
mp 105 2921 229
subst 248 147 8 2764 2922
mp 2719 229 2923
intro 2924
mp 2690 2914 2925
mp 233 2911 2926
subst 2909 147 8 2764 2927
mp 2905 229 2928
intro 2929
gen 2930
mp 150 2751 2931
intro 2932
dne 2933
mp 2882 229 2934
intro 2935
= 11 236
imp 2937 83
all 2938
imp 2939 83
spec 86 9 229
subst 2940 1 0 2852 2941
mp 2882 229 2942
intro 2943
mp 146 2936 2944
intro 2945
dne 2946
intro 2947
gen 2948
intro 2949
gen 2950
mp 2886 2901 2951
mp 161 2878 2952
intro 2953
= 147 1
imp 2955 83
= 9 147
imp 2957 83
all 2958
imp 2959 83
imp 2956 2960
imp 152 2961
all 2962
imp 1476 83
= 1 147
imp 2965 83
all 2966
imp 2967 83
imp 2964 2968
ind 152
mp 1476 229 1482
intro 2971
dne 2972
intro 2973
mp 2969 2970 2974
= 147 147
spec 2958 0 229
refl 147
law 2978
mp 2976 2977 2979
intro 2980
intro 2981
intro 2982
gen 2983
mp 2963 2975 2984
mp 153 2954 2985
intro 2986
nz 0
law 2988
+ 8 147
= 2990 1883
+ 0 9
= 2992 2
= 9 1
imp 2993 2994
+ 0 130
= 2996 16
imp 2997 578
all 2998
spec 49 147 229
spec 2999 1 3000
spec 2995 8 3001
+ 20 9
= 3003 0
+ 130 8
= 3005 0
= 0 947
refl 1883
law 3008
subst 3007 1883 8 1885 3009
subst 3006 8 1883 3010 229
+ 54 16
= 0 3005
+ 723 8
= 3014 0
+ 54 21
= 3016 196
= 28 45
spec 18 8 229
spec 3018 0 3019
refl 2806
law 3021
subst 3017 11 16 3020 3022
+ 723 0
+ 54 28
= 3024 3025
spec 2808 8 2809
spec 3026 0 3027
subst 3015 2806 3012 3023 3028
= 3005 16
spec 3018 54 3019
= 0 265
= 265 0
s 947
= 3034 147
refl 2640
law 3036
subst 3035 1883 8 1885 3037
addS 8 1
law 3039
subst 3033 2640 9 3038 3040
refl 2636
law 3042
subst 3032 2636 9 3041 3043
subst 1715 2636 596 3031 3044
refl 10
law 3046
subst 3030 9 596 3045 3047
subst 3006 2805 3012 3029 3048
subst 3013 10 3012 3049 3047
+ 8 196
+ 20 596
= 3052 0
+ 20 196
= 3054 3025
+ 96 11
+ 8 97
= 3056 3057
all 3058
spec 37 8 229
spec 3059 54 3060
spec 3055 0 3061
subst 3053 2806 3012 3023 3062
= 3003 28
refl 2990
law 3065
subst 3064 147 196 2651 3066
subst 3004 3051 3012 3063 3067
subst 3004 3012 10 3050 3068
subst 3004 10 1883 3011 3069
mp 2991 3002 3070
mp 2955 2989 3071
mp 83 229 3072
intro 3073
gen 3074
mp 141 229 3075
intro 3076
dne 3077
intro 3078
gen 3079
mp 144 2987 3080
intro 3081
= 237 130
imp 3083 83
all 3084
imp 3085 83
spec 3084 0 229
+ 236 8
= 3088 147
= 0 119
refl 28
law 3091
subst 3090 28 8 229 3092
subst 228 8 28 3093 2382
= 3088 0
+ 54 45
s 28
s 119
= 0 3098
= 3098 0
+ 45 54
+ 8 96
+ 3102 54
= 3103 0
+ 0 723
= 3051 2806
spec 37 0 229
spec 36 54 3107
spec 3106 20 3108
+ 0 265
+ 8 257
= 3111 11
= 97 2660
spec 18 20 229
spec 3113 54 3114
refl 3110
law 3116
subst 3112 265 723 3115 3117
+ 3102 0
= 3119 3057
spec 26 0 229
spec 25 20 3121
spec 3120 54 3122
subst 3104 3110 3105 3118 3123
subst 3104 3105 3096 3109 3124
s 45
= 0 3103
+ 45 1
s 3128
+ 3102 1
s 3130
= 3131 147
add0 45
law 3133
refl 3129
law 3135
subst 3132 3128 45 3134 3136
addS 45 1
law 3138
subst 3104 3129 3126 3137 3139
refl 3101
law 3141
subst 3127 3101 3126 3140 3142
= 3098 147
spec 3113 0 3114
refl 3097
law 3146
subst 3144 28 45 3145 3147
subst 3100 3126 3101 3143 3148
subst 3100 3101 3096 3125 3149
subst 3099 3097 3096 3150 3147
+ 530 8
= 3152 0
+ 54 119
= 3154 196
refl 3025
law 3156
subst 3155 28 45 3145 3157
= 2800 2773
spec 2808 20 2809
spec 3159 0 3160
subst 3153 3025 3096 3158 3161
= 3088 16
= 0 257
= 2818 147
refl 3034
law 3166
subst 3165 947 20 949 3167
addS 20 1
law 3169
subst 1320 3034 130 3168 3170
refl 265
law 3172
subst 3164 265 130 3171 3173
subst 573 265 723 3115 3174
refl 131
law 3176
subst 3163 130 723 3175 3177
subst 3095 3024 3096 3162 3178
subst 3095 3096 3097 3151 3179
subst 3089 28 8 3094 3180
mp 132 3087 3181
intro 3182
mp 3086 229 3183
intro 3184
gen 3185
mp 91 229 3186
intro 3187
dne 3188
intro 3189
gen 3190
gen 3191
mp 138 3082 3192
intro 3193
+ 207 96
+ 3195 0
= 3196 117
imp 3197 83
all 3198
imp 3199 83
+ 206 111
+ 3201 0
= 3202 3195
imp 3203 83
all 3204
imp 3205 83
+ 3195 11
= 3207 117
spec 3204 11 229
+ 3201 21
= 3210 2660
+ 207 8
= 0 207
+ 206 20
= 0 3214
refl 3212
law 3216
subst 3215 3212 111 229 3217
refl 111
law 3219
subst 3213 111 3212 3218 3220
+ 3214 0
= 3210 3222
= 0 2774
refl 97
law 3225
subst 3224 97 20 229 3226
subst 2755 20 97 3227 2761
= 3210 0
+ 96 207
+ 8 3230
+ 0 3231
+ 3212 97
+ 3214 2774
= 0 3234
= 3234 0
+ 8 207
+ 3237 2660
+ 20 206
+ 8 111
+ 3239 3240
= 3241 0
+ 0 3230
+ 8 3243
spec 3059 0 3060
spec 35 3230 3245
+ 207 2660
+ 8 3247
+ 206 3240
+ 20 3249
= 3250 28
= 3249 0
+ 0 3195
+ 8 3201
= 3254 11
+ 0 206
= 2558 3256
spec 18 207 229
spec 3257 96 3258
refl 3253
law 3260
subst 3255 3195 3230 3259 3261
+ 2403 11
+ 8 2508
= 3263 3264
all 3265
spec 37 207 229
spec 3266 0 3267
spec 2560 96 3268
subst 3252 3253 3243 3262 3269
refl 3248
law 3271
subst 3251 3247 3243 3270 3272
+ 3239 0
+ 20 2558
= 3274 3275
+ 119 0
= 3277 3056
all 3278
spec 26 8 229
spec 3279 207 3280
spec 3276 2660 3281
subst 3242 3248 3244 3273 3282
subst 3242 3244 3232 3246 3283
+ 3237 97
+ 3239 2774
= 3286 3274
refl 3285
law 3288
subst 3287 97 2660 2779 3289
+ 0 2774
= 3234 3291
spec 3257 8 3258
refl 3233
law 3294
subst 3292 3212 3237 3293 3295
subst 3236 3285 3238 3290 3296
subst 3236 3238 3232 3284 3297
subst 3235 3233 3232 3298 3295
+ 3230 16
+ 111 206
+ 3301 1552
= 3302 0
+ 0 3237
+ 96 3304
+ 8 3239
+ 111 3306
= 3307 0
+ 96 3237
+ 0 3309
+ 111 3239
+ 8 3311
= 3312 11
+ 111 28
+ 20 112
= 3314 3315
spec 2789 8 2790
spec 3316 207 3317
refl 3310
law 3319
subst 3313 3309 3231 3318 3320
+ 111 11
+ 8 112
= 3322 3323
spec 2789 0 2790
spec 3324 3237 3325
subst 3308 3310 3232 3321 3326
+ 207 16
+ 96 3328
+ 206 1552
+ 111 3330
= 3331 112
= 3330 0
+ 0 3212
+ 8 3214
= 3335 11
refl 3334
law 3337
subst 3336 3212 3237 3293 3338
spec 2560 8 3268
subst 3333 3334 3304 3339 3340
refl 3329
law 3342
subst 3332 3328 3304 3341 3343
+ 3301 0
+ 111 2558
= 3345 3346
+ 3212 0
= 3348 2786
all 3349
spec 26 96 229
spec 3350 207 3351
spec 3347 16 3352
subst 3303 3329 3305 3344 3353
subst 3303 3305 3232 3327 3354
+ 3230 11
+ 3301 21
= 3357 3345
refl 3356
law 3359
subst 3358 11 16 3020 3360
+ 0 21
= 3210 3362
refl 3207
law 3364
subst 3363 3195 3230 3259 3365
subst 3229 3356 3300 3361 3366
subst 3229 3300 3232 3355 3367
subst 3229 3232 3233 3299 3368
subst 3223 97 20 3228 3369
subst 3211 3212 111 3221 3370
mp 3208 3209 3371
intro 3372
mp 3206 229 3373
intro 3374
gen 3375
mp 100 229 3376
intro 3377
dne 3378
mp 3200 229 3379
intro 3380
gen 3381
mp 115 229 3382
intro 3383
dne 3384
intro 3385
intro 3386
gen 3387
gen 3388
gen 3389
gen 3390
mp 129 3194 3391
intro 3392
= 112 20
imp 3394 83
all 3395
imp 3396 83
= 3322 20
spec 2361 11 229
+ 207 21
= 3400 0
= 3400 16
= 0 111
= 0 1445
refl 2774
law 3405
subst 3404 2774 96 229 3406
refl 96
law 3408
subst 3403 96 2774 3407 3409
+ 0 3240
+ 2774 0
+ 1445 8
= 0 3413
= 3413 0
+ 3240 0
+ 20 207
+ 3417 8
= 3418 0
+ 8 2584
spec 35 111 3245
+ 20 3212
= 3422 28
spec 2458 0 2459
refl 3323
law 3425
subst 3423 112 2584 3424 3426
+ 3417 0
+ 20 2359
= 3428 3429
spec 3279 111 3280
spec 3430 0 3431
subst 3419 3323 3420 3427 3432
subst 3419 3420 3411 3421 3433
= 3413 16
spec 2458 8 2459
refl 3412
law 3437
subst 3435 2774 3240 3436 3438
subst 3415 3416 3411 3434 3439
subst 3414 3412 3411 3440 3438
+ 111 16
+ 207 1552
= 3443 0
+ 8 1445
= 3445 11
refl 3291
law 3447
subst 3446 2774 3240 3436 3448
spec 2561 0 2562
spec 2788 8 3450
subst 3444 3291 3411 3449 3451
= 3400 2359
refl 3322
law 3454
subst 3453 11 16 3020 3455
subst 3401 3442 3411 3452 3456
subst 3401 3411 3412 3441 3457
subst 3402 2774 96 3410 3458
subst 3401 97 20 3228 3459
mp 3398 3399 3460
intro 3461
mp 2363 229 3462
intro 3463
gen 3464
mp 100 229 3465
intro 3466
dne 3467
mp 3397 229 3468
intro 3469
gen 3470
mp 100 229 3471
intro 3472
dne 3473
intro 3474
intro 3475
gen 3476
gen 3477
gen 3478
mp 110 3393 3479
intro 3480
= 1883 0
spec 90 1 229
= 947 0
subst 3484 8 0 229 1885
mp 3482 3483 3485
intro 3486
intro 3487
gen 3488
gen 3489
mp 95 3481 3490
intro 3491
spec 84 0 229
mp 6 3493 2619
intro 3494
gen 3495
mp 87 3492 3496
intro 3497
* 188 8
= 3499 0
* 0 21
* 8 188
= 3502 0
* 0 20
+ 3504 64
* 8 96
* 8 20
+ 3506 3507
= 3508 0
+ 70 64
+ 2418 3507
= 3511 2420
spec 66 0 229
spec 65 8 3513
refl 3510
law 3515
subst 3512 64 59 3514 3516
+ 0 3507
= 3508 3518
spec 65 20 3513
refl 3505
law 3521
subst 3519 3504 70 3520 3522
subst 3509 3510 77 3517 3523
* 8 97
+ 3506 59
= 3525 3526
spec 74 0 229
spec 73 20 3528
spec 3527 8 3529
subst 3503 3505 77 3524 3530
* 188 0
* 0 188
= 3532 3533
spec 66 21 229
spec 3534 0 3535
subst 3500 3501 77 3531 3536
gen 3537
gen 3538
gen 3539
mp 81 3498 3540
intro 3541
* 20 2990
* 20 147
+ 69 3544
= 3543 3545
imp 72 3546
all 3547
* 8 2
* 8 1
+ 59 3550
= 3549 3551
ind 72
* 20 1883
= 3554 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3558 3559
* 20 1
= 0 3561
mul0 8
law 3563
refl 3550
law 3565
subst 3562 3550 1 3564 3566
refl 3557
law 3568
subst 3560 1 3550 3567 3569
= 0 3558
add0 59
law 3572
subst 3571 3557 59 3573 3569
subst 3556 3557 3551 3570 3574
= 3554 70
refl 3549
law 3577
subst 3576 2 0 771 3578
subst 3555 59 3551 3575 3579
mp 3552 3553 3580
* 96 3003
= 3582 0
* 20 12
s 21
* 96 3585
= 3586 0
+ 68 20
* 96 21
+ 3589 96
= 3590 0
+ 71 20
* 96 20
+ 3593 2418
+ 3594 96
= 3595 0
+ 70 20
+ 69 3597
+ 2418 96
+ 3593 3599
+ 3593 0
= 3600 3601
* 96 9
= 0 3603
mulS 20 0
law 3605
refl 3544
law 3607
subst 3604 3544 3597 3606 3608
refl 3598
law 3610
subst 3602 3597 3544 3609 3611
+ 3594 0
+ 3593 2420
= 3613 3614
* 111 96
+ 3616 8
+ 3617 0
+ 3616 11
= 3618 3619
all 3620
spec 26 69 229
spec 3621 70 3622
spec 3615 20 3623
subst 3596 3598 3545 3612 3624
= 3590 2660
refl 3588
law 3627
subst 3626 68 71 229 3628
subst 3591 3592 3545 3625 3629
mulS 20 11
law 3631
subst 3587 3588 3545 3630 3632
* 96 0
= 3582 3634
addS 8 0
law 3636
refl 3543
law 3638
subst 3635 2990 12 3637 3639
subst 3583 3584 3545 3633 3640
intro 3641
gen 3642
mp 3548 3581 3643
gen 3644
gen 3645
mp 75 3542 3646
intro 3647
* 8 147
* 147 8
= 3649 3650
imp 65 3651
all 3652
* 0 1
= 3654 51
ind 65
= 3550 0
= 0 323
refl 51
law 3659
subst 3658 51 1 971 3660
mul0 0
law 3662
subst 3657 1 51 3661 3663
mp 3655 3656 3664
* 20 9
= 3666 0
+ 59 8
+ 69 20
= 3669 0
+ 64 8
* 9 20
= 0 3672
spec 62 0 229
spec 61 8 3674
refl 3650
law 3676
subst 3673 3650 3671 3675 3677
= 3669 45
refl 3668
law 3680
subst 3679 59 64 229 3681
subst 3670 3671 3650 3678 3682
mulS 8 0
law 3684
subst 3667 3668 3650 3683 3685
intro 3686
gen 3687
mp 3653 3665 3688
gen 3689
mp 67 3648 3690
intro 3691
* 9 147
+ 3649 147
= 3693 3694
imp 61 3695
all 3696
* 147 1
+ 3654 1
= 3698 3699
ind 61
* 9 1
= 3702 0
+ 3550 1
= 0 3704
add0 3654
law 3706
refl 3699
law 3708
subst 3705 3699 3654 3707 3709
= 0 3550
refl 3654
law 3712
subst 3711 3654 1 3663 3713
subst 1120 3654 3699 3710 3714
mul0 147
law 3716
subst 3703 1 3699 3715 3717
mp 3700 3701 3718
* 130 9
= 3720 0
+ 58 9
* 130 8
+ 3723 130
= 3724 0
+ 60 9
+ 69 8
+ 3727 130
= 3728 0
+ 60 8
s 3730
+ 3727 20
s 3732
= 3733 0
+ 3668 0
s 3735
+ 3669 8
s 3737
= 3738 0
+ 3668 147
+ 3669 9
= 3741 2992
= 0 3666
refl 3649
law 3744
subst 3743 3649 3668 3685 3745
refl 3740
law 3747
subst 3742 3668 3649 3746 3748
= 0 3741
addS 3668 0
law 3751
subst 3750 3740 3736 3752 3748
subst 3739 3740 3694 3749 3753
= 3733 147
+ 3727 0
+ 3559 8
= 3756 3757
+ 3593 8
+ 3759 0
+ 3601 8
= 3760 3761
all 3762
spec 32 59 229
spec 3763 0 3764
spec 3758 8 3765
refl 3731
law 3767
subst 3755 3730 3735 3766 3768
subst 3734 3736 3694 3754 3769
addS 60 8
law 3771
subst 3729 3731 3694 3770 3772
= 3724 2996
refl 3722
law 3775
subst 3774 58 60 229 3776
subst 3725 3726 3694 3773 3777
mulS 9 0
law 3779
subst 3721 3722 3694 3778 3780
intro 3781
gen 3782
mp 3697 3719 3783
gen 3784
mp 63 3692 3785
intro 3786
* 54 147
= 3788 147
imp 56 3789
all 3790
* 54 1
= 3792 1
ind 56
mul0 54
law 3795
mp 3793 3794 3796
* 54 9
= 3798 0
+ 570 54
= 3800 0
s 897
+ 570 1
s 3803
= 3804 0
s 55
s 570
= 3807 147
refl 3806
law 3809
subst 3808 55 0 229 3810
= 3804 147
add0 55
law 3813
refl 3802
law 3815
subst 3812 897 55 3814 3816
subst 3805 3806 147 3811 3817
addS 55 1
law 3819
subst 3801 3802 147 3818 3820
mulS 54 0
law 3822
subst 3799 513 147 3821 3823
intro 3824
gen 3825
mp 3791 3797 3826
mp 57 3787 3827
intro 3828
* 1 147
= 3830 1
imp 52 3831
all 3832
* 1 1
= 3834 1
ind 52
mul0 1
law 3837
mp 3835 3836 3838
* 1 9
= 3840 0
+ 323 1
= 3842 0
add0 51
law 3844
subst 3843 51 1 229 3845
mulS 1 0
law 3847
subst 3841 683 1 3846 3848
intro 3849
gen 3850
mp 3833 3839 3851
mp 53 3829 3852
intro 3853
= 97 28
= 96 20
imp 3855 3856
= 112 11
imp 3858 1439
all 3859
spec 43 20 229
spec 3860 8 3861
spec 3857 0 3862
= 119 0
= 3102 0
spec 17 8 2634
subst 3865 16 11 3866 229
subst 3864 45 11 3867 3145
mp 39 3863 3868
intro 3869
gen 3870
gen 3871
gen 3872
mp 50 3854 3873
intro 3874
+ 20 147
= 3876 2990
imp 3877 40
imp 41 3878
all 3879
= 1883 2
imp 3881 88
ind 41
subst 3484 2 0 771 229
subst 187 1883 0 3884 3010
intro 3885
mp 3882 3883 3886
= 3097 12
inj 28 11
law 3889
+ 96 9
= 3891 0
subst 3892 2990 12 3637 229
= 0 3891
addS 20 0
law 3895
refl 3876
law 3897
subst 3894 3876 3097 3896 3898
subst 3100 3876 12 3893 3899
mp 3888 3890 3900
mp 39 229 3901
intro 3902
intro 3903
gen 3904
mp 3880 3887 3905
gen 3906
gen 3907
mp 44 3875 3908
intro 3909
+ 96 21
= 3911 0
+ 188 8
= 3913 0
+ 1552 0
+ 20 97
= 2298 3916
spec 3279 20 3280
spec 3917 0 3918
= 3913 16
spec 3113 8 3114
refl 22
law 3922
subst 3920 21 1552 3921 3923
subst 3914 3915 34 3919 3924
= 0 3913
+ 188 0
+ 96 28
= 3927 3928
= 3412 3322
all 3930
spec 26 20 229
spec 3931 8 3932
spec 3929 0 3933
subst 3926 22 23 3934 3923
subst 3912 22 34 3925 3935
gen 3936
gen 3937
gen 3938
mp 38 3910 3939
intro 3940
+ 20 16
+ 119 20
= 0 3943
spec 3931 0 3932
spec 3278 8 3945
refl 29
law 3947
subst 3944 29 3942 3946 3948
= 3911 97
refl 23
law 3951
subst 3950 11 16 3020 3952
subst 3912 3942 29 3949 3953
subst 3914 23 29 3954 3934
gen 3955
gen 3956
gen 3957
mp 33 3941 3958
intro 3959
+ 21 147
+ 20 2990
= 3961 3962
imp 24 3963
all 3964
+ 11 1
+ 8 2
= 3966 3967
ind 24
+ 21 1
= 3970 0
= 21 28
= 0 1883
refl 2
law 3974
subst 3973 2 0 771 3975
refl 11
law 3977
subst 3972 0 2 3976 3978
add0 11
law 3980
subst 3971 11 3967 3979 3981
mp 3968 3969 3982
+ 188 9
= 3984 0
s 22
s 3913
= 3987 0
s 23
s 3911
= 3990 0
+ 20 12
+ 96 3585
= 3993 97
= 0 3003
subst 3995 2990 12 3637 3066
refl 3992
law 3997
subst 3994 12 2990 3996 3998
= 0 3993
addS 20 11
law 4001
subst 4000 3992 3989 4002 3998
subst 3991 3992 3962 3999 4003
= 3987 147
refl 3986
law 4006
subst 4005 22 23 229 4007
subst 3988 3989 3962 4004 4008
addS 21 0
law 4010
subst 3985 3986 3962 4009 4011
intro 4012
gen 4013
mp 3965 3983 4014
gen 4015
gen 4016
mp 27 3960 4017
intro 4018
+ 147 8
= 2990 4020
imp 17 4021
all 4022
= 2 5
ind 17
= 0 1877
refl 5
law 4027
subst 4026 5 0 2619 4028
subst 3482 0 5 4029 771
mp 4024 4025 4030
= 3585 0
s 16
+ 9 20
= 0 4034
spec 14 0 229
spec 13 8 4036
refl 4020
law 4038
subst 4035 4020 4033 4037 4039
= 3585 147
refl 12
law 4042
subst 4041 11 16 229 4043
subst 4032 4033 4020 4040 4044
subst 3004 12 4020 4045 3637
intro 4046
gen 4047
mp 4023 4031 4048
gen 4049
mp 19 4019 4050
intro 4051
+ 9 147
s 2990
= 4053 4054
imp 13 4055
all 4056
+ 147 1
= 4058 2639
ind 13
+ 9 1
= 4061 0
subst 2957 0 2 3976 2979
add0 147
law 4064
subst 4062 147 2639 4063 4065
mp 4059 4060 4066
+ 130 9
= 4068 0
s 10
s 3005
= 4071 0
s 12
s 3585
= 4074 147
refl 4073
law 4076
subst 4075 12 2990 3996 4077
= 4071 147
refl 4070
law 4080
subst 4079 10 12 229 4081
subst 4072 4073 4054 4078 4082
addS 9 0
law 4084
subst 4069 4070 4054 4083 4085
intro 4086
gen 4087
mp 4057 4067 4088
gen 4089
mp 15 4052 4090
intro 4091
+ 1 147
= 4093 147
imp 6 4094
all 4095
ind 6
mp 438 4097 777
+ 1 9
= 4099 0
s 5
s 1877
= 4102 147
refl 4101
law 4104
subst 4103 5 0 229 4105
addS 1 0
law 4107
subst 4100 4101 147 4106 4108
intro 4109
gen 4110
mp 4096 4098 4111
mp 7 4092 4112
intro 4113
gen 771
mp 4 4114 4115"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((n2 = n0) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((n1 = n0) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ 0)))) → (((n2 = n0) → False) → ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((n1 = n0) → False)))))))) :=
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
