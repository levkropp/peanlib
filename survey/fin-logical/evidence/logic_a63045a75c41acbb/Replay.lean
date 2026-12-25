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


namespace Replay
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
= 12 0
imp 17 6
all 18
imp 19 6
z
+ 2 21
s 22
= 23 0
imp 24 6
imp 20 25
imp 16 26
imp 9 27
all 28
all 29
all 30"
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
= 8 0
= 28 8
bot
imp 83 84
all 85
imp 86 84
imp 82 87
all 88
all 89
v n3
+ 91 0
= 92 20
imp 93 84
all 94
imp 95 84
= 92 8
imp 97 84
all 98
imp 99 84
imp 87 100
imp 96 101
all 102
all 103
all 104
v n4
+ 106 0
= 107 91
imp 108 84
all 109
imp 110 84
+ 106 20
+ 112 0
+ 91 8
= 113 114
imp 115 84
all 116
imp 117 84
imp 87 118
imp 111 119
all 120
all 121
all 122
all 123
= 10 8
imp 125 84
all 126
imp 127 84
imp 128 84
all 129
= 91 8
= 20 0
+ 91 20
= 133 11
imp 132 134
imp 131 135
all 136
all 137
all 138
all 139
s 0
+ 54 0
= 141 142
all 143
* 1 20
+ 145 0
= 8 146
imp 82 147
all 148
all 149
all 150
v n6
v n5
+ 152 153
= 154 20
+ 106 91
= 156 8
* 152 0
+ 158 106
* 153 0
+ 160 91
+ 159 161
+ 70 8
= 162 163
imp 157 164
imp 155 165
all 166
all 167
all 168
all 169
all 170
all 171
all 172
+ 8 1
s 174
+ 133 175
s 176
+ 177 0
= 178 176
imp 179 84
all 180
imp 181 84
s 2
+ 21 183
hyp
spec 129 184 185
s 20
+ 187 9
+ 188 91
+ 189 0
= 190 176
imp 191 84
all 192
imp 193 84
= 178 189
imp 195 84
all 196
imp 197 84
+ 20 1
s 199
+ 156 200
s 201
+ 202 0
s 91
+ 204 187
+ 205 106
= 203 206
imp 207 84
all 208
imp 209 84
+ 206 0
= 211 8
imp 212 84
all 213
imp 214 84
= 203 8
imp 216 84
all 217
imp 218 84
imp 215 219
imp 210 220
+ 153 106
+ 91 1
s 223
+ 222 224
s 225
+ 226 0
= 227 20
imp 228 84
all 229
imp 230 84
= 227 8
imp 232 84
all 233
imp 234 84
imp 87 235
imp 231 236
all 237
+ 9 141
+ 239 20
s 184
spec 104 241 185
spec 238 240 242
spec 221 184 243
+ 241 1
= 245 240
spec 196 1 185
+ 177 1
= 248 0
* 54 8
* 54 20
s 54
+ 251 252
+ 250 253
+ 55 254
= 0 189
= 189 0
+ 145 252
+ 250 258
+ 55 259
* 1 8
+ 251 1
+ 261 262
+ 51 263
+ 260 264
+ 259 263
= 266 254
+ 54 1
= 268 54
* 1 91
+ 270 252
+ 251 271
* 54 91
+ 273 1
+ 145 274
+ 272 275
+ 273 252
+ 251 277
= 276 278
+ 55 272
+ 51 275
+ 280 281
+ 55 278
= 282 283
imp 279 284
imp 269 285
* 1 106
+ 287 252
+ 273 288
* 54 106
+ 290 1
+ 270 291
+ 289 292
= 293 8
+ 55 289
+ 51 292
+ 295 296
+ 55 8
= 297 298
imp 294 299
imp 269 300
all 301
= 268 20
* 1 153
+ 304 252
+ 290 305
* 54 153
+ 307 1
+ 287 308
+ 306 309
= 310 8
+ 55 306
+ 51 309
+ 312 313
= 314 163
imp 311 315
imp 303 316
all 317
all 318
* 1 152
+ 320 252
+ 307 321
+ 322 91
= 323 8
+ 55 322
+ 51 91
+ 325 326
= 327 163
imp 324 328
imp 303 329
all 330
all 331
all 332
+ 55 106
+ 334 326
= 335 163
imp 157 336
imp 303 337
all 338
all 339
all 340
all 341
+ 54 153
= 343 20
+ 334 161
= 345 163
imp 157 346
imp 344 347
all 348
all 349
all 350
all 351
all 352
spec 172 54 185
spec 353 1 354
spec 342 259 355
spec 333 263 356
spec 319 54 357
spec 302 254 358
spec 286 0 359
spec 3 54 185
mp 269 360 361
+ 258 262
= 363 253
+ 271 274
= 365 277
+ 55 271
+ 51 274
+ 367 368
+ 55 277
= 369 370
imp 366 371
imp 269 372
+ 288 291
= 374 8
+ 55 288
+ 51 291
+ 376 377
= 378 298
imp 375 379
imp 269 380
all 381
+ 305 308
= 383 8
+ 55 305
+ 51 308
+ 385 386
= 387 163
imp 384 388
imp 303 389
all 390
all 391
+ 321 91
= 393 8
+ 55 321
+ 395 326
= 396 163
imp 394 397
imp 303 398
all 399
all 400
all 401
spec 342 258 355
spec 402 262 403
spec 392 54 404
spec 382 253 405
spec 373 8 406
mp 269 407 361
+ 252 1
= 409 252
+ 1 54
= 411 54
+ 51 252
+ 55 1
+ 413 414
+ 55 252
= 415 416
imp 410 417
imp 412 418
= 409 8
= 415 298
imp 420 421
imp 412 422
all 423
= 411 20
= 415 163
imp 420 426
imp 425 427
all 428
all 429
+ 252 91
= 431 8
+ 55 91
+ 413 433
= 434 163
imp 432 435
imp 425 436
all 437
all 438
all 439
+ 51 106
+ 441 433
= 442 163
imp 157 443
imp 425 444
all 445
all 446
all 447
all 448
+ 1 153
= 450 20
+ 441 161
= 452 163
imp 157 453
imp 451 454
all 455
all 456
all 457
all 458
all 459
spec 172 1 185
spec 460 54 461
spec 449 252 462
spec 440 1 463
spec 430 54 464
spec 424 252 465
spec 419 20 466
spec 6 54 185
mp 412 467 468
spec 3 252 185
mp 410 469 470
mp 364 408 471
mp 267 362 472
= 20 264
= 239 260
+ 250 272
= 188 476
= 91 0
+ 476 0
= 189 479
imp 478 480
imp 477 481
= 205 8
= 106 0
= 206 11
imp 484 485
imp 483 486
all 487
s 106
+ 489 204
= 490 8
+ 490 20
= 492 11
imp 132 493
imp 491 494
all 495
all 496
spec 139 239 185
spec 497 20 498
spec 488 260 499
spec 482 264 500
= 188 0
+ 145 54
+ 250 503
+ 51 504
+ 261 503
+ 55 506
+ 505 507
+ 504 506
= 509 259
+ 270 54
+ 251 511
+ 145 511
+ 512 513
= 514 272
+ 51 512
+ 55 513
+ 516 517
= 518 280
imp 515 519
imp 412 520
+ 287 54
+ 273 522
+ 270 522
+ 523 524
= 525 8
+ 51 523
+ 55 524
+ 527 528
= 529 298
imp 526 530
imp 412 531
all 532
+ 304 54
+ 290 534
+ 287 534
+ 535 536
= 537 8
+ 51 535
+ 55 536
+ 539 540
= 541 163
imp 538 542
imp 425 543
all 544
all 545
+ 320 54
+ 307 547
+ 548 91
= 549 8
+ 51 548
+ 551 433
= 552 163
imp 550 553
imp 425 554
all 555
all 556
all 557
spec 449 504 462
spec 558 506 559
spec 546 54 560
spec 533 259 561
spec 521 0 562
mp 412 563 468
+ 503 503
= 565 258
+ 511 511
= 567 271
+ 55 511
+ 51 511
+ 569 570
= 571 367
imp 568 572
imp 269 573
+ 522 522
= 575 8
+ 55 522
+ 51 522
+ 577 578
= 579 298
imp 576 580
imp 269 581
all 582
+ 534 534
= 584 8
+ 55 534
+ 51 534
+ 586 587
= 588 163
imp 585 589
imp 303 590
all 591
all 592
+ 547 91
= 594 8
+ 55 547
+ 596 326
= 597 163
imp 595 598
imp 303 599
all 600
all 601
all 602
spec 342 503 355
spec 603 503 604
spec 593 54 605
spec 583 258 606
spec 574 8 607
mp 269 608 361
+ 54 54
= 610 252
+ 1 1
= 612 1
+ 51 54
+ 614 614
= 615 413
imp 611 616
imp 613 617
= 610 8
+ 51 8
= 615 620
imp 619 621
imp 613 622
all 623
= 612 20
= 615 163
imp 619 626
imp 625 627
all 628
all 629
+ 54 91
= 631 8
+ 614 326
= 633 163
imp 632 634
imp 625 635
all 636
all 637
all 638
+ 441 326
= 640 163
imp 157 641
imp 625 642
all 643
all 644
all 645
all 646
spec 460 1 461
spec 647 54 648
spec 639 54 649
spec 630 1 650
spec 624 252 651
spec 618 20 652
spec 3 1 185
mp 613 653 654
= 610 0
s 268
= 657 141
refl 657
law 659
subst 658 268 54 361 660
addS 54 1
law 662
subst 656 657 252 661 663
mp 611 655 664
mp 566 609 665
mp 510 564 666
= 141 507
= 9 505
+ 261 512
= 187 670
= 9 0
+ 670 0
= 188 673
imp 672 674
imp 671 675
= 204 8
= 187 0
= 205 11
imp 678 679
imp 677 680
all 681
= 489 8
+ 489 20
= 684 11
imp 132 685
imp 683 686
all 687
all 688
spec 139 9 185
spec 689 141 690
spec 682 505 691
spec 676 507 692
+ 54 8
+ 54 20
= 695 0
+ 51 506
+ 145 1
+ 250 698
+ 51 699
+ 697 700
+ 506 699
= 702 504
+ 270 1
+ 251 704
+ 513 705
= 706 512
+ 51 513
+ 51 705
+ 708 709
= 710 516
imp 707 711
imp 613 712
+ 287 1
+ 273 714
+ 524 715
= 716 8
+ 51 524
+ 51 715
+ 718 719
= 720 620
imp 717 721
imp 613 722
all 723
+ 304 1
+ 290 725
+ 536 726
= 727 8
+ 51 536
+ 51 726
+ 729 730
= 731 163
imp 728 732
imp 625 733
all 734
all 735
+ 304 547
+ 737 91
= 738 8
+ 51 737
+ 740 326
= 741 163
imp 739 742
imp 625 743
all 744
all 745
all 746
spec 647 506 648
spec 747 699 748
spec 736 1 749
spec 724 504 750
spec 713 0 751
mp 613 752 654
+ 503 698
= 754 503
+ 511 704
= 756 511
+ 55 704
+ 570 758
= 759 569
imp 757 760
imp 412 761
+ 522 714
= 763 8
+ 55 714
+ 578 765
= 766 298
imp 764 767
imp 412 768
all 769
+ 534 725
= 771 8
+ 55 725
+ 587 773
= 774 163
imp 772 775
imp 425 776
all 777
all 778
+ 51 547
+ 780 433
= 781 163
imp 595 782
imp 425 783
all 784
all 785
all 786
spec 449 503 462
spec 787 698 788
spec 779 54 789
spec 770 503 790
spec 762 8 791
mp 412 792 468
+ 51 1
+ 614 794
= 795 614
imp 269 796
imp 613 797
= 268 8
= 795 620
imp 799 800
imp 613 801
all 802
= 795 163
imp 799 804
imp 625 805
all 806
all 807
spec 639 1 649
spec 808 1 809
spec 803 54 810
spec 798 20 811
mp 613 812 654
mp 269 813 361
mp 755 793 814
mp 703 753 815
= 8 700
= 54 697
+ 261 513
= 54 819
+ 819 0
= 695 821
imp 132 822
imp 820 823
= 54 8
= 631 11
imp 478 826
imp 825 827
all 828
= 695 11
imp 132 830
imp 825 831
all 832
all 833
spec 139 54 185
spec 834 8 835
spec 829 697 836
spec 824 700 837
= 54 506
= 54 0
+ 261 0
= 54 841
imp 840 842
spec 150 0 185
spec 149 54 844
spec 843 506 845
= 54 503
= 54 146
imp 840 848
+ 270 0
= 8 850
imp 82 851
all 852
spec 150 8 185
spec 853 54 854
spec 849 503 855
= 54 54
= 54 850
imp 840 858
+ 287 0
= 8 860
imp 82 861
all 862
spec 150 20 185
spec 863 54 864
spec 859 54 865
refl 54
law 867
mp 857 866 868
mp 847 856 869
mp 839 846 870
mp 818 838 871
+ 261 705
= 0 873
= 873 0
+ 1 8
spec 6 8 185
+ 1 699
+ 1 705
= 879 5
= 705 0
add0 8
law 882
+ 8 698
+ 20 704
= 885 28
= 704 0
add0 1
law 888
= 704 2
spec 52 20 185
refl 698
law 892
subst 890 145 1 891 893
subst 887 612 1 889 894
refl 884
law 896
subst 886 698 1 895 897
+ 0 704
= 705 899
spec 56 8 185
refl 699
law 902
subst 900 250 8 901 903
subst 881 884 174 898 904
subst 881 174 8 883 905
refl 878
law 907
subst 880 699 8 906 908
+ 0 705
= 873 910
spec 52 0 185
refl 700
law 913
subst 911 51 1 912 914
subst 875 878 876 909 915
subst 875 876 8 877 916
subst 874 700 8 917 914
mp 817 872 918
subst 696 701 505 816 919
spec 143 8 185
subst 678 694 505 920 921
mp 669 693 922
= 694 0
+ 261 698
+ 55 925
+ 697 926
+ 506 925
= 928 506
+ 145 704
+ 513 930
= 931 513
+ 55 930
+ 708 933
= 934 517
imp 932 935
imp 412 936
+ 270 714
+ 524 938
= 939 8
+ 55 938
+ 718 941
= 942 298
imp 940 943
imp 412 944
all 945
+ 287 725
+ 536 947
= 948 8
+ 55 947
+ 729 950
= 951 163
imp 949 952
imp 425 953
all 954
all 955
+ 740 433
= 957 163
imp 739 958
imp 425 959
all 960
all 961
all 962
spec 449 506 462
spec 963 925 964
spec 956 54 965
spec 946 506 966
spec 937 0 967
mp 412 968 468
+ 51 704
+ 570 970
= 971 570
imp 757 972
imp 613 973
+ 51 714
+ 578 975
= 976 620
imp 764 977
imp 613 978
all 979
+ 51 725
+ 587 981
= 982 163
imp 772 983
imp 625 984
all 985
all 986
+ 780 326
= 988 163
imp 595 989
imp 625 990
all 991
all 992
all 993
spec 647 503 648
spec 994 698 995
spec 987 1 996
spec 980 503 997
spec 974 8 998
mp 613 999 654
mp 755 1000 814
mp 929 969 1001
= 0 926
= 694 821
imp 82 1004
imp 820 1005
spec 834 0 835
spec 833 697 1007
spec 1006 926 1008
mp 818 1009 871
+ 250 930
= 0 1011
= 1011 0
add0 0
law 1014
+ 0 925
+ 8 930
= 1017 11
= 930 0
+ 1 698
+ 1 704
= 1021 5
refl 1020
law 1023
subst 1022 698 1 895 1024
= 930 899
spec 52 8 185
refl 925
law 1028
subst 1026 261 1 1027 1029
subst 1019 1020 612 1025 1030
subst 1019 612 1 889 1031
refl 1016
law 1033
subst 1018 925 1 1032 1034
+ 0 930
= 1011 1036
spec 56 0 185
refl 926
law 1039
subst 1037 55 0 1038 1040
subst 1013 1016 2 1035 1041
subst 1013 2 0 1015 1042
subst 1012 926 0 1043 1040
mp 1003 1010 1044
subst 924 927 507 1002 1045
spec 143 0 185
subst 672 142 507 1046 1047
mp 668 923 1048
subst 502 508 260 667 1049
mp 475 501 1050
+ 261 275
= 0 1052
= 1052 0
+ 1 20
spec 6 20 185
+ 1 263
+ 1 275
= 1058 5
= 275 0
+ 1 262
+ 1 274
= 1062 5
= 274 0
add0 20
law 1065
= 274 2
spec 56 20 185
refl 262
law 1069
subst 1067 251 20 1068 1070
subst 1064 199 20 1066 1071
refl 1061
law 1073
subst 1063 262 20 1072 1074
+ 0 274
= 275 1076
refl 263
law 1078
subst 1077 261 1 1027 1079
subst 1060 1061 1055 1075 1080
subst 1060 1055 20 1056 1081
refl 1057
law 1083
subst 1059 263 20 1082 1084
+ 0 275
= 1052 1086
refl 264
law 1088
subst 1087 51 1 912 1089
subst 1054 1057 1055 1085 1090
subst 1054 1055 20 1056 1091
subst 1053 264 20 1092 1089
mp 474 1051 1093
subst 257 265 255 473 1094
refl 240
law 1096
subst 256 240 255 1095 1097
+ 51 925
+ 255 1099
+ 254 925
= 1101 254
+ 278 930
= 1103 278
+ 51 930
+ 283 1105
= 1106 283
imp 1104 1107
imp 269 1108
+ 290 252
+ 273 1110
+ 1111 938
= 1112 8
+ 55 1111
+ 51 938
+ 1114 1115
= 1116 298
imp 1113 1117
imp 269 1118
all 1119
+ 307 252
+ 290 1121
+ 1122 947
= 1123 8
+ 55 1122
+ 51 947
+ 1125 1126
= 1127 163
imp 1124 1128
imp 303 1129
all 1130
all 1131
* 54 152
+ 1133 252
+ 307 1134
+ 1135 91
= 1136 8
+ 55 1135
+ 1138 326
= 1139 163
imp 1137 1140
imp 303 1141
all 1142
all 1143
all 1144
spec 342 254 355
spec 1145 925 1146
spec 1132 54 1147
spec 1120 254 1148
spec 1109 0 1149
mp 269 1150 361
+ 253 698
= 1152 253
+ 277 704
= 1154 277
+ 370 970
= 1156 370
imp 1155 1157
imp 269 1158
+ 1110 714
= 1160 8
+ 55 1110
+ 1162 975
= 1163 298
imp 1161 1164
imp 269 1165
all 1166
+ 1121 725
= 1168 8
+ 55 1121
+ 1170 981
= 1171 163
imp 1169 1172
imp 303 1173
all 1174
all 1175
+ 1134 91
= 1177 8
+ 55 1134
+ 1179 326
= 1180 163
imp 1178 1181
imp 303 1182
all 1183
all 1184
all 1185
spec 342 253 355
spec 1186 698 1187
spec 1176 54 1188
spec 1167 253 1189
spec 1159 8 1190
mp 269 1191 361
+ 416 794
= 1193 416
imp 410 1194
imp 269 1195
= 1193 298
imp 420 1197
imp 269 1198
all 1199
= 1193 163
imp 420 1201
imp 303 1202
all 1203
all 1204
+ 416 326
= 1206 163
imp 432 1207
imp 303 1208
all 1209
all 1210
all 1211
spec 342 252 355
spec 1212 1 1213
spec 1205 54 1214
spec 1200 252 1215
spec 1196 20 1216
mp 269 1217 361
mp 410 1218 470
mp 1153 1192 1219
mp 1102 1151 1220
= 1 1099
= 241 255
+ 250 278
= 177 1224
= 1 0
+ 1224 0
= 248 1227
imp 1226 1228
imp 1225 1229
= 202 8
+ 202 1
= 1232 11
imp 1226 1233
imp 1231 1234
all 1235
= 226 8
+ 226 20
= 1238 11
imp 132 1239
imp 1237 1240
all 1241
all 1242
spec 139 241 185
spec 1243 1 1244
spec 1236 255 1245
spec 1230 1099 1246
= 177 0
+ 54 184
+ 54 176
= 1250 0
+ 251 54
+ 250 1252
+ 55 1253
+ 697 1254
+ 506 1253
= 1256 254
+ 273 54
+ 251 1258
+ 513 1259
= 1260 278
+ 55 1259
+ 708 1262
= 1263 283
imp 1261 1264
imp 412 1265
+ 290 54
+ 273 1267
+ 524 1268
= 1269 8
+ 55 1268
+ 718 1271
= 1272 298
imp 1270 1273
imp 412 1274
all 1275
+ 307 54
+ 290 1277
+ 536 1278
= 1279 8
+ 55 1278
+ 729 1281
= 1282 163
imp 1280 1283
imp 425 1284
all 1285
all 1286
spec 963 1253 964
spec 1287 54 1288
spec 1276 254 1289
spec 1266 0 1290
mp 412 1291 468
+ 503 1252
= 1293 253
+ 511 1258
= 1295 277
+ 55 1258
+ 570 1297
= 1298 370
imp 1296 1299
imp 412 1300
+ 522 1267
= 1302 8
+ 55 1267
+ 578 1304
= 1305 298
imp 1303 1306
imp 412 1307
all 1308
+ 534 1277
= 1310 8
+ 55 1277
+ 587 1312
= 1313 163
imp 1311 1314
imp 425 1315
all 1316
all 1317
spec 787 1252 788
spec 1318 54 1319
spec 1309 253 1320
spec 1301 8 1321
mp 412 1322 468
+ 55 54
+ 614 1324
= 1325 416
imp 611 1326
imp 412 1327
= 1325 298
imp 619 1329
imp 412 1330
all 1331
= 1325 163
imp 619 1333
imp 425 1334
all 1335
all 1336
+ 614 433
= 1338 163
imp 632 1339
imp 425 1340
all 1341
all 1342
all 1343
spec 449 54 462
spec 1344 54 1345
spec 1337 54 1346
spec 1332 252 1347
spec 1328 20 1348
mp 412 1349 468
mp 611 1350 664
mp 1294 1323 1351
mp 1257 1292 1352
= 184 1254
= 176 0
= 1250 821
imp 1355 1356
imp 820 1357
= 201 0
+ 54 201
= 1360 11
imp 1359 1361
imp 825 1362
all 1363
spec 834 184 835
spec 1364 697 1365
spec 1358 1254 1366
mp 818 1367 871
+ 250 262
+ 51 1369
+ 1370 507
+ 1369 506
= 1372 1253
+ 251 274
+ 1374 513
= 1375 1259
+ 51 1374
+ 1377 517
= 1378 1262
imp 1376 1379
imp 412 1380
+ 273 291
+ 1382 524
= 1383 8
+ 51 1382
+ 1385 528
= 1386 298
imp 1384 1387
imp 412 1388
all 1389
+ 290 308
+ 1391 536
= 1392 8
+ 51 1391
+ 1394 540
= 1395 163
imp 1393 1396
imp 425 1397
all 1398
all 1399
+ 1133 1
+ 307 1401
+ 1402 91
= 1403 8
+ 51 1402
+ 1405 433
= 1406 163
imp 1404 1407
imp 425 1408
all 1409
all 1410
all 1411
spec 449 1369 462
spec 1412 506 1413
spec 1400 54 1414
spec 1390 1253 1415
spec 1381 0 1416
mp 412 1417 468
+ 262 503
= 1419 1252
+ 274 511
= 1421 1258
+ 55 274
+ 1423 570
= 1424 1297
imp 1422 1425
imp 269 1426
+ 291 522
= 1428 8
+ 55 291
+ 1430 578
= 1431 298
imp 1429 1432
imp 269 1433
all 1434
+ 308 534
= 1436 8
+ 55 308
+ 1438 587
= 1439 163
imp 1437 1440
imp 303 1441
all 1442
all 1443
+ 1401 91
= 1445 8
+ 55 1401
+ 1447 326
= 1448 163
imp 1446 1449
imp 303 1450
all 1451
all 1452
all 1453
spec 342 262 355
spec 1454 503 1455
spec 1444 54 1456
spec 1435 1252 1457
spec 1427 8 1458
mp 269 1459 361
+ 414 614
= 1461 1324
imp 412 1462
imp 269 1463
= 411 8
= 1461 298
imp 1465 1466
imp 269 1467
all 1468
= 1461 163
imp 1465 1470
imp 303 1471
all 1472
all 1473
+ 1 91
= 1475 8
+ 414 326
= 1477 163
imp 1476 1478
imp 303 1479
all 1480
all 1481
all 1482
spec 342 1 355
spec 1483 54 1484
spec 1474 54 1485
spec 1469 54 1486
spec 1464 20 1487
mp 269 1488 361
mp 412 1489 468
mp 1420 1460 1490
mp 1373 1418 1491
= 183 507
= 21 1370
+ 261 1374
= 133 1495
= 175 0
+ 1495 0
= 176 1498
imp 1497 1499
imp 1496 1500
= 200 0
= 201 11
imp 1502 1503
imp 157 1504
all 1505
= 222 8
+ 222 20
= 1508 11
imp 132 1509
imp 1507 1510
all 1511
all 1512
spec 139 21 185
spec 1513 183 1514
spec 1506 1370 1515
spec 1501 507 1516
= 133 0
+ 264 700
+ 263 699
= 1520 1369
+ 275 705
= 1522 1374
+ 281 709
= 1524 1377
imp 1523 1525
imp 613 1526
+ 292 715
= 1528 8
+ 296 719
= 1530 620
imp 1529 1531
imp 613 1532
all 1533
+ 309 726
= 1535 8
+ 313 730
= 1537 163
imp 1536 1538
imp 625 1539
all 1540
all 1541
+ 304 1401
+ 1543 91
= 1544 8
+ 51 1543
+ 1546 326
= 1547 163
imp 1545 1548
imp 625 1549
all 1550
all 1551
all 1552
spec 647 263 648
spec 1553 699 1554
spec 1542 1 1555
spec 1534 1369 1556
spec 1527 0 1557
mp 613 1558 654
+ 262 698
= 1560 262
+ 274 704
= 1562 274
+ 368 758
= 1564 1423
imp 1563 1565
imp 412 1566
+ 291 714
= 1568 8
+ 377 765
= 1570 298
imp 1569 1571
imp 412 1572
all 1573
+ 308 725
= 1575 8
+ 386 773
= 1577 163
imp 1576 1578
imp 425 1579
all 1580
all 1581
+ 51 1401
+ 1583 433
= 1584 163
imp 1446 1585
imp 425 1586
all 1587
all 1588
all 1589
spec 449 262 462
spec 1590 698 1591
spec 1582 54 1592
spec 1574 262 1593
spec 1567 8 1594
mp 412 1595 468
+ 414 794
= 1597 414
imp 613 1598
imp 269 1599
= 612 8
= 1597 298
imp 1601 1602
imp 269 1603
all 1604
= 1597 163
imp 1601 1606
imp 303 1607
all 1608
all 1609
spec 1483 1 1484
spec 1610 54 1611
spec 1605 1 1612
spec 1600 20 1613
mp 269 1614 361
mp 613 1615 654
mp 1561 1596 1616
mp 1521 1559 1617
= 91 1052
+ 1052 0
= 133 1620
imp 132 1621
imp 1619 1622
= 106 8
= 156 11
imp 478 1625
imp 1624 1626
all 1627
= 153 8
+ 153 20
= 1630 11
imp 132 1631
imp 1629 1632
all 1633
all 1634
spec 139 20 185
spec 1635 8 1636
spec 1628 264 1637
spec 1623 700 1638
mp 474 1639 1093
mp 817 1640 918
subst 1518 1519 1370 1618 1641
mp 1494 1517 1642
+ 54 2
+ 54 174
= 1645 0
= 2 926
= 174 0
= 1645 821
imp 1648 1649
imp 820 1650
= 199 0
+ 54 199
= 1653 11
imp 1652 1654
imp 825 1655
all 1656
spec 834 2 835
spec 1657 697 1658
spec 1651 926 1659
mp 818 1660 871
+ 926 1099
+ 925 925
= 1663 925
+ 930 930
= 1665 930
+ 933 1105
= 1667 933
imp 1666 1668
imp 269 1669
+ 938 938
= 1671 8
+ 941 1115
= 1673 298
imp 1672 1674
imp 269 1675
all 1676
+ 947 947
= 1678 8
+ 950 1126
= 1680 163
imp 1679 1681
imp 303 1682
all 1683
all 1684
+ 320 1
+ 304 1686
+ 1687 91
= 1688 8
+ 55 1687
+ 1690 326
= 1691 163
imp 1689 1692
imp 303 1693
all 1694
all 1695
all 1696
spec 342 925 355
spec 1697 925 1698
spec 1685 54 1699
spec 1677 925 1700
spec 1670 0 1701
mp 269 1702 361
+ 698 698
= 1704 698
+ 704 704
= 1706 704
+ 970 970
= 1708 970
imp 1707 1709
imp 613 1710
+ 714 714
= 1712 8
+ 975 975
= 1714 620
imp 1713 1715
imp 613 1716
all 1717
+ 725 725
= 1719 8
+ 981 981
= 1721 163
imp 1720 1722
imp 625 1723
all 1724
all 1725
+ 1686 91
= 1727 8
+ 51 1686
+ 1729 326
= 1730 163
imp 1728 1731
imp 625 1732
all 1733
all 1734
all 1735
spec 647 698 648
spec 1736 698 1737
spec 1726 1 1738
spec 1718 698 1739
spec 1711 8 1740
mp 613 1741 654
+ 794 794
= 1743 794
imp 613 1744
imp 613 1745
= 1743 620
imp 1601 1747
imp 613 1748
all 1749
= 1743 163
imp 1601 1751
imp 625 1752
all 1753
all 1754
+ 794 326
= 1756 163
imp 1476 1757
imp 625 1758
all 1759
all 1760
all 1761
spec 647 1 648
spec 1762 1 1763
spec 1755 1 1764
spec 1750 1 1765
spec 1746 20 1766
mp 613 1767 654
mp 613 1768 654
mp 1705 1742 1769
mp 1664 1703 1770
= 8 1011
+ 1011 0
= 174 1773
imp 1226 1774
imp 1772 1775
= 199 11
imp 1226 1777
imp 40 1778
all 1779
spec 139 0 185
spec 138 1 1781
spec 1780 926 1782
spec 1776 1099 1783
mp 1003 1784 1044
= 1 925
= 1 841
imp 1226 1787
spec 149 1 844
spec 1788 925 1789
= 1 698
= 1 146
imp 1226 1792
spec 853 1 854
spec 1793 698 1794
= 1 1
= 1 850
imp 1226 1797
spec 863 1 864
spec 1798 1 1799
refl 1
law 1801
mp 1796 1800 1802
mp 1791 1795 1803
mp 1786 1790 1804
mp 1222 1785 1805
subst 1648 1662 926 1771 1806
mp 1647 1661 1807
subst 1646 927 507 1002 1808
spec 143 2 185
subst 1497 1644 507 1809 1810
mp 1493 1643 1811
subst 1355 1371 1254 1492 1812
mp 1354 1368 1813
subst 1251 1255 255 1353 1814
spec 143 184 185
subst 1248 1249 255 1815 1816
mp 1223 1247 1817
mp 1222 1818 1805
subst 249 1100 255 1221 1819
subst 249 255 240 1098 1820
mp 246 247 1821
intro 1822
mp 198 244 1823
= 92 175
imp 1825 84
all 1826
imp 1827 84
+ 188 0
= 1829 133
imp 1830 84
all 1831
imp 1832 84
+ 205 0
= 1834 156
imp 1835 84
all 1836
imp 1837 84
= 107 8
imp 1839 84
all 1840
imp 1841 84
+ 156 8
= 211 1843
imp 1844 84
all 1845
imp 1846 84
imp 1842 1847
imp 1838 1848
+ 490 0
= 1850 222
imp 1851 84
all 1852
imp 1853 84
+ 492 0
+ 222 8
= 1855 1856
imp 1857 84
all 1858
imp 1859 84
imp 87 1860
imp 1854 1861
all 1862
s 153
+ 1864 489
+ 1865 0
= 1866 91
imp 1867 84
all 1868
imp 1869 84
+ 1865 20
+ 1871 0
= 1872 114
imp 1873 84
all 1874
imp 1875 84
imp 87 1876
imp 1870 1877
all 1878
all 1879
spec 123 239 185
spec 1880 21 1881
spec 1863 20 1882
spec 1849 183 1883
= 10 20
imp 1885 84
all 1886
imp 1887 84
+ 187 0
= 1889 91
imp 1890 84
all 1891
imp 1892 84
+ 204 0
= 1894 106
imp 1895 84
all 1896
imp 1897 84
= 1889 8
imp 1899 84
all 1900
imp 1901 84
+ 106 8
= 1834 1903
imp 1904 84
all 1905
imp 1906 84
imp 1902 1907
imp 1898 1908
+ 489 0
= 1910 153
imp 1911 84
all 1912
imp 1913 84
+ 684 0
+ 153 8
= 1915 1916
imp 1917 84
all 1918
imp 1919 84
imp 87 1920
imp 1914 1921
all 1922
+ 1864 0
= 1924 91
imp 1925 84
all 1926
imp 1927 84
+ 1864 20
+ 1929 0
= 1930 114
imp 1931 84
all 1932
imp 1933 84
imp 87 1934
imp 1928 1935
all 1936
all 1937
spec 123 9 185
spec 1938 20 1939
spec 1923 141 1940
spec 1909 8 1941
mp 1893 1942 185
mp 1888 1943 185
mp 1833 1884 1944
= 20 183
imp 478 1842
spec 89 20 185
spec 1947 183 1948
= 0 175
refl 183
law 1951
subst 1950 183 20 185 1952
mp 1946 1949 1953
mp 1828 1945 1954
mp 194 1824 1955
mp 182 186 1956
intro 1957
intro 1958
intro 1959
intro 1960
gen 1961
gen 1962
gen 1963
intro 1964
v n7
* 1966 8
+ 1967 153
* 152 8
+ 1969 106
+ 1968 1970
= 1971 0
* 154 0
+ 1973 156
+ 1966 152
* 1975 8
+ 1976 222
= 1977 0
+ 70 156
* 91 8
+ 1980 222
+ 1980 0
= 1981 1982
refl 1979
law 1984
subst 1983 156 8 185 1985
+ 64 222
= 1977 1987
refl 1974
law 1989
subst 1988 154 20 185 1990
subst 1978 1979 163 1986 1991
* 0 153
* 0 152
+ 91 106
+ 1994 1995
+ 1993 1996
= 0 1977
+ 1993 1994
+ 1999 1995
* 8 152
* 8 1966
+ 2001 2002
+ 2003 0
+ 2002 0
+ 2001 2005
= 2004 2006
* 20 1966
+ 2008 8
+ 2009 0
+ 2008 11
= 2010 2011
all 2012
spec 26 1993 185
spec 2013 1994 2014
spec 2007 1995 2015
+ 1999 156
+ 2003 222
= 2018 2004
+ 153 0
+ 0 153
= 2020 2021
spec 18 106 185
spec 2022 91 2023
refl 2017
law 2025
subst 2019 156 1995 2024 2026
+ 0 222
= 1977 2028
= 1976 0
+ 153 152
* 2031 0
+ 152 1966
* 2033 8
= 2034 0
+ 160 158
+ 1969 1967
= 2037 0
+ 1993 158
+ 2001 1967
+ 2001 0
= 2040 2041
* 1966 0
* 0 1966
= 2043 2044
spec 66 152 185
spec 2045 0 2046
refl 2039
law 2048
subst 2042 158 1994 2047 2049
+ 0 1967
= 2037 2051
= 158 1994
spec 66 153 185
spec 2053 0 2054
refl 2036
law 2056
subst 2052 160 1993 2055 2057
subst 2038 2039 1999 2050 2058
* 2033 0
+ 158 2043
= 2060 2061
+ 1966 8
* 2063 0
+ 2043 59
= 2064 2065
all 2066
spec 80 153 185
spec 2067 152 2068
spec 2062 0 2069
subst 2035 2036 1999 2059 2070
= 1976 64
+ 1966 0
+ 0 1966
= 2073 2074
spec 18 152 185
spec 2075 153 2076
refl 1973
law 2078
subst 2072 154 2031 2077 2079
subst 2030 2032 1999 2071 2080
subst 2029 1973 1999 2081 1990
subst 1978 2017 2000 2027 2082
subst 1978 2000 1997 2016 2083
subst 1998 1974 1997 2084 1990
+ 1994 106
+ 1993 91
+ 2086 2087
+ 2002 153
+ 2001 106
+ 2089 2090
= 2091 0
+ 1993 1995
+ 1994 2093
+ 2002 2041
= 2095 2006
v n8
* 20 2097
+ 2098 11
+ 2098 0
+ 8 2100
= 2099 2101
all 2102
spec 37 1994 185
spec 2103 1993 2104
spec 2096 1995 2105
+ 106 2087
+ 1994 2107
+ 153 2090
+ 2002 2109
= 2110 2005
= 2109 0
+ 1993 156
+ 2001 222
= 2114 2041
refl 2113
law 2116
subst 2115 156 1995 2024 2117
+ 153 2041
+ 2001 2020
= 2119 2120
+ 152 11
+ 152 0
+ 8 2123
= 2122 2124
all 2125
spec 37 106 185
spec 2126 1993 2127
spec 2121 91 2128
subst 2112 2113 2093 2118 2129
refl 2108
law 2131
subst 2111 2107 2093 2130 2132
+ 2089 0
+ 2002 2020
= 2134 2135
+ 2098 8
+ 2137 0
= 2138 2099
all 2139
spec 26 1994 185
spec 2140 106 2141
spec 2136 2087 2142
subst 2092 2108 2094 2133 2143
subst 2092 2094 1997 2106 2144
+ 2086 161
+ 2089 1970
= 2147 2134
+ 0 106
= 1970 2149
refl 161
law 2151
subst 2150 160 1993 2055 2152
refl 2146
law 2154
subst 2148 161 2087 2153 2155
+ 0 1970
= 1971 2157
= 1968 2021
refl 159
law 2160
subst 2159 158 1994 2047 2161
refl 162
law 2163
subst 2158 159 2086 2162 2164
subst 1972 2146 2088 2156 2165
subst 1972 2088 1997 2145 2166
subst 1972 1997 1974 2085 2167
subst 1972 1974 163 1992 2168
intro 2169
intro 2170
gen 2171
gen 2172
gen 2173
gen 2174
gen 2175
gen 2176
gen 2177
mp 173 1965 2178
intro 2179
+ 270 8
= 0 2181
= 2181 0
spec 6 0 185
= 2181 16
refl 146
law 2186
subst 2185 145 1 891 2187
subst 2183 5 0 2184 2188
subst 2182 146 0 2189 2187
subst 132 0 146 2190 185
intro 2191
gen 2192
gen 2193
gen 2194
mp 151 2180 2195
intro 2196
+ 0 54
spec 18 0 185
spec 17 54 2199
+ 8 54
= 0 2201
= 2201 0
= 175 141
subst 2204 2 0 1015 1952
addS 0 1
law 2206
subst 2203 183 141 2205 2207
refl 2198
law 2209
subst 2202 2198 141 2208 2210
subst 672 2198 142 2200 2211
gen 2212
mp 144 2197 2213
intro 2214
= 156 0
+ 8 20
+ 20 91
= 2218 28
refl 2217
law 2220
subst 2219 20 0 185 2221
+ 0 91
= 156 2223
refl 133
law 2225
subst 2224 91 8 185 2226
subst 2216 2217 11 2222 2227
intro 2228
intro 2229
gen 2230
gen 2231
gen 2232
gen 2233
mp 140 2215 2234
intro 2235
= 141 1
nz 0
law 2238
+ 8 141
= 2240 174
+ 0 9
= 2242 2
= 9 1
imp 2243 2244
+ 0 187
= 2246 16
= 187 8
imp 2247 2248
all 2249
spec 49 141 185
spec 2250 1 2251
spec 2245 8 2252
+ 20 9
= 2254 0
+ 187 8
= 2256 0
= 0 199
refl 174
law 2259
subst 2258 174 8 883 2260
subst 2257 8 174 2261 185
+ 54 16
= 0 2256
+ 694 0
+ 695 8
= 2266 0
+ 54 11
+ 54 21
= 2269 142
= 28 45
spec 18 8 185
spec 2271 0 2272
refl 2268
law 2274
subst 2270 11 16 2273 2275
+ 695 0
+ 54 28
= 2277 2278
= 2265 2268
all 2280
spec 26 54 185
spec 2281 8 2282
spec 2279 0 2283
subst 2267 2268 2263 2276 2284
= 2256 16
spec 2271 54 2272
+ 20 54
= 0 2288
= 2288 0
= 200 141
refl 175
law 2292
subst 2291 174 8 883 2293
addS 8 1
law 2295
subst 2290 175 9 2294 2296
refl 2201
law 2298
subst 2289 2201 9 2297 2299
subst 678 2201 694 2287 2300
refl 10
law 2302
subst 2286 9 694 2301 2303
subst 2257 2265 2263 2285 2304
subst 2264 10 2263 2305 2303
+ 8 142
+ 20 694
= 2308 0
+ 20 142
= 2310 2278
+ 91 11
+ 8 92
= 2312 2313
all 2314
spec 37 8 185
spec 2315 54 2316
spec 2311 0 2317
subst 2309 2268 2263 2276 2318
= 2254 28
refl 2240
law 2321
subst 2320 141 142 2212 2322
subst 2255 2307 2263 2319 2323
subst 2255 2263 10 2306 2324
subst 2255 10 174 2262 2325
mp 2241 2253 2326
mp 2237 2239 2327
mp 84 185 2328
intro 2329
gen 2330
mp 127 185 2331
intro 2332
dne 2333
intro 2334
gen 2335
mp 130 2236 2336
intro 2337
+ 153 91
+ 2339 0
= 2340 112
imp 2341 84
all 2342
imp 2343 84
+ 152 106
+ 2345 0
= 2346 2339
imp 2347 84
all 2348
imp 2349 84
+ 2339 11
= 2351 112
spec 2348 11 185
+ 2345 21
= 2354 2223
= 0 153
+ 152 20
= 0 2357
refl 1916
law 2359
subst 2358 1916 106 185 2360
refl 106
law 2362
subst 2356 106 1916 2361 2363
+ 2357 0
= 2354 2365
= 0 91
= 0 1903
refl 92
law 2369
subst 2368 92 20 185 2370
refl 20
law 2372
subst 2367 20 92 2371 2373
= 2354 0
+ 91 153
+ 8 2376
+ 0 2377
+ 1916 92
+ 2357 1903
= 0 2380
= 2380 0
+ 8 153
+ 2383 2223
+ 20 152
+ 8 106
+ 2385 2386
= 2387 0
+ 0 2376
+ 8 2389
spec 2315 0 2316
spec 35 2376 2391
+ 153 2223
+ 8 2393
+ 152 2386
+ 20 2395
= 2396 28
= 2395 0
+ 0 2339
+ 8 2345
= 2400 11
+ 0 152
= 2123 2402
spec 18 153 185
spec 2403 91 2404
refl 2399
law 2406
subst 2401 2339 2376 2405 2407
+ 1966 11
+ 8 2073
= 2409 2410
all 2411
spec 37 153 185
spec 2412 0 2413
spec 2125 91 2414
subst 2398 2399 2389 2408 2415
refl 2394
law 2417
subst 2397 2393 2389 2416 2418
+ 2385 0
+ 20 2123
= 2420 2421
+ 114 0
= 2423 2312
all 2424
spec 26 8 185
spec 2425 153 2426
spec 2422 2223 2427
subst 2388 2394 2390 2419 2428
subst 2388 2390 2378 2392 2429
+ 2383 92
+ 2385 1903
= 2432 2420
= 107 2149
spec 18 91 185
spec 2434 0 2435
refl 2431
law 2437
subst 2433 92 2223 2436 2438
+ 0 1903
= 2380 2440
spec 2403 8 2404
refl 2379
law 2443
subst 2441 1916 2383 2442 2444
subst 2382 2431 2384 2439 2445
subst 2382 2384 2378 2430 2446
subst 2381 2379 2378 2447 2444
+ 2376 16
+ 106 152
+ 2450 2217
= 2451 0
+ 0 2383
+ 91 2453
+ 8 2385
+ 106 2455
= 2456 0
+ 91 2383
+ 0 2458
+ 106 2385
+ 8 2460
= 2461 11
+ 106 28
+ 20 107
= 2463 2464
+ 153 11
+ 8 2020
= 2466 2467
all 2468
spec 37 91 185
spec 2469 8 2470
spec 2465 153 2471
refl 2459
law 2473
subst 2462 2458 2377 2472 2474
+ 106 11
+ 8 107
= 2476 2477
spec 2469 0 2470
spec 2478 2383 2479
subst 2457 2459 2378 2475 2480
+ 153 16
+ 91 2482
+ 152 2217
+ 106 2484
= 2485 107
= 2484 0
+ 0 1916
+ 8 2357
= 2489 11
refl 2488
law 2491
subst 2490 1916 2383 2442 2492
spec 2125 8 2414
subst 2487 2488 2453 2493 2494
refl 2483
law 2496
subst 2486 2482 2453 2495 2497
+ 2450 0
+ 106 2123
= 2499 2500
+ 1916 0
= 2502 2466
all 2503
spec 26 91 185
spec 2504 153 2505
spec 2501 16 2506
subst 2452 2483 2454 2498 2507
subst 2452 2454 2378 2481 2508
+ 2376 11
+ 2450 21
= 2511 2499
refl 2510
law 2513
subst 2512 11 16 2273 2514
+ 0 21
= 2354 2516
refl 2351
law 2518
subst 2517 2339 2376 2405 2519
subst 2375 2510 2449 2515 2520
subst 2375 2449 2378 2509 2521
subst 2375 2378 2379 2448 2522
subst 2366 92 20 2374 2523
subst 2355 1916 106 2364 2524
mp 2352 2353 2525
intro 2526
mp 2350 185 2527
intro 2528
gen 2529
mp 95 185 2530
intro 2531
dne 2532
mp 2344 185 2533
intro 2534
gen 2535
mp 110 185 2536
intro 2537
dne 2538
intro 2539
intro 2540
gen 2541
gen 2542
gen 2543
gen 2544
mp 124 2338 2545
intro 2546
= 107 20
imp 2548 84
all 2549
imp 2550 84
= 2020 91
imp 2552 84
all 2553
imp 2554 84
= 2476 20
spec 2553 11 185
+ 153 21
= 2558 0
= 2558 16
= 0 106
= 0 1630
refl 1903
law 2563
subst 2562 1903 91 185 2564
refl 91
law 2566
subst 2561 91 1903 2565 2567
+ 0 2386
+ 1903 0
+ 1630 8
= 0 2571
= 2571 0
+ 2386 0
+ 20 153
+ 2575 8
= 2576 0
+ 8 2149
spec 35 106 2391
+ 20 1916
= 2580 28
spec 2022 0 2023
refl 2477
law 2583
subst 2581 107 2149 2582 2584
+ 2575 0
+ 20 2020
= 2586 2587
spec 2425 106 2426
spec 2588 0 2589
subst 2577 2477 2578 2585 2590
subst 2577 2578 2569 2579 2591
= 2571 16
spec 2022 8 2023
refl 2570
law 2595
subst 2593 1903 2386 2594 2596
subst 2573 2574 2569 2592 2597
subst 2572 2570 2569 2598 2596
+ 106 16
+ 153 2217
= 2601 0
+ 8 1630
= 2603 11
refl 2440
law 2605
subst 2604 1903 2386 2594 2606
spec 2126 0 2127
spec 2468 8 2608
subst 2602 2440 2569 2607 2609
= 2558 2020
refl 2476
law 2612
subst 2611 11 16 2273 2613
subst 2559 2600 2569 2610 2614
subst 2559 2569 2570 2599 2615
subst 2560 1903 91 2568 2616
subst 2559 92 20 2374 2617
mp 2556 2557 2618
intro 2619
mp 2555 185 2620
intro 2621
gen 2622
mp 95 185 2623
intro 2624
dne 2625
mp 2551 185 2626
intro 2627
gen 2628
mp 95 185 2629
intro 2630
dne 2631
intro 2632
intro 2633
gen 2634
gen 2635
gen 2636
mp 105 2547 2637
intro 2638
spec 85 1 185
subst 1652 8 0 185 883
mp 1648 2640 2641
intro 2642
intro 2643
gen 2644
gen 2645
mp 90 2639 2646
intro 2647
* 133 8
= 2649 0
* 0 21
* 8 133
= 2652 0
* 0 20
+ 2654 64
* 8 91
* 8 20
+ 2656 2657
= 2658 0
+ 70 64
+ 1980 2657
= 2661 1982
spec 66 0 185
spec 65 8 2663
refl 2660
law 2665
subst 2662 64 59 2664 2666
+ 0 2657
= 2658 2668
spec 65 20 2663
refl 2655
law 2671
subst 2669 2654 70 2670 2672
subst 2659 2660 77 2667 2673
* 8 92
+ 2656 59
= 2675 2676
spec 74 0 185
spec 73 20 2678
spec 2677 8 2679
subst 2653 2655 77 2674 2680
* 133 0
* 0 133
= 2682 2683
spec 66 21 185
spec 2684 0 2685
subst 2650 2651 77 2681 2686
gen 2687
gen 2688
gen 2689
mp 81 2648 2690
intro 2691
* 20 2240
* 20 141
+ 69 2694
= 2693 2695
imp 72 2696
all 2697
* 8 2
* 8 1
+ 59 2700
= 2699 2701
ind 72
* 20 174
= 2704 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2708 2709
* 20 1
= 0 2711
mul0 8
law 2713
refl 2700
law 2715
subst 2712 2700 1 2714 2716
refl 2707
law 2718
subst 2710 1 2700 2717 2719
= 0 2708
add0 59
law 2722
subst 2721 2707 59 2723 2719
subst 2706 2707 2701 2720 2724
= 2704 70
refl 2699
law 2727
subst 2726 2 0 1015 2728
subst 2705 59 2701 2725 2729
mp 2702 2703 2730
* 91 2254
= 2732 0
* 20 12
s 21
* 91 2735
= 2736 0
+ 68 20
* 91 21
+ 2739 91
= 2740 0
+ 71 20
* 91 20
+ 2743 1980
+ 2744 91
= 2745 0
+ 70 20
+ 69 2747
+ 1980 91
+ 2743 2749
+ 2743 0
= 2750 2751
* 91 9
= 0 2753
mulS 20 0
law 2755
refl 2694
law 2757
subst 2754 2694 2747 2756 2758
refl 2748
law 2760
subst 2752 2747 2694 2759 2761
+ 2744 0
+ 2743 1982
= 2763 2764
* 106 91
+ 2766 8
+ 2767 0
+ 2766 11
= 2768 2769
all 2770
spec 26 69 185
spec 2771 70 2772
spec 2765 20 2773
subst 2746 2748 2695 2762 2774
= 2740 2223
refl 2738
law 2777
subst 2776 68 71 185 2778
subst 2741 2742 2695 2775 2779
mulS 20 11
law 2781
subst 2737 2738 2695 2780 2782
* 91 0
= 2732 2784
addS 8 0
law 2786
refl 2693
law 2788
subst 2785 2240 12 2787 2789
subst 2733 2734 2695 2783 2790
intro 2791
gen 2792
mp 2698 2731 2793
gen 2794
gen 2795
mp 75 2692 2796
intro 2797
* 8 141
* 141 8
= 2799 2800
imp 65 2801
all 2802
* 0 1
= 2804 51
ind 65
= 2700 0
= 0 261
refl 51
law 2809
subst 2808 51 1 912 2810
mul0 0
law 2812
subst 2807 1 51 2811 2813
mp 2805 2806 2814
* 20 9
= 2816 0
+ 59 8
+ 69 20
= 2819 0
+ 64 8
* 9 20
= 0 2822
spec 62 0 185
spec 61 8 2824
refl 2800
law 2826
subst 2823 2800 2821 2825 2827
= 2819 45
refl 2818
law 2830
subst 2829 59 64 185 2831
subst 2820 2821 2800 2828 2832
mulS 8 0
law 2834
subst 2817 2818 2800 2833 2835
intro 2836
gen 2837
mp 2803 2815 2838
gen 2839
mp 67 2798 2840
intro 2841
* 9 141
+ 2799 141
= 2843 2844
imp 61 2845
all 2846
* 141 1
+ 2804 1
= 2848 2849
ind 61
* 9 1
= 2852 0
+ 2700 1
= 0 2854
add0 2804
law 2856
refl 2849
law 2858
subst 2855 2849 2804 2857 2859
= 0 2700
refl 2804
law 2862
subst 2861 2804 1 2813 2863
subst 1226 2804 2849 2860 2864
mul0 141
law 2866
subst 2853 1 2849 2865 2867
mp 2850 2851 2868
* 187 9
= 2870 0
+ 58 9
* 187 8
+ 2873 187
= 2874 0
+ 60 9
+ 69 8
+ 2877 187
= 2878 0
+ 60 8
s 2880
+ 2877 20
s 2882
= 2883 0
+ 2818 0
s 2885
+ 2819 8
s 2887
= 2888 0
+ 2818 141
+ 2819 9
= 2891 2242
= 0 2816
refl 2799
law 2894
subst 2893 2799 2818 2835 2895
refl 2890
law 2897
subst 2892 2818 2799 2896 2898
= 0 2891
addS 2818 0
law 2901
subst 2900 2890 2886 2902 2898
subst 2889 2890 2844 2899 2903
= 2883 141
+ 2877 0
+ 2709 8
= 2906 2907
+ 2743 8
+ 2909 0
+ 2751 8
= 2910 2911
all 2912
spec 32 59 185
spec 2913 0 2914
spec 2908 8 2915
refl 2881
law 2917
subst 2905 2880 2885 2916 2918
subst 2884 2886 2844 2904 2919
addS 60 8
law 2921
subst 2879 2881 2844 2920 2922
= 2874 2246
refl 2872
law 2925
subst 2924 58 60 185 2926
subst 2875 2876 2844 2923 2927
mulS 9 0
law 2929
subst 2871 2872 2844 2928 2930
intro 2931
gen 2932
mp 2847 2869 2933
gen 2934
mp 63 2842 2935
intro 2936
* 54 141
= 2938 141
imp 56 2939
all 2940
* 54 1
= 2942 1
ind 56
mul0 54
law 2945
mp 2943 2944 2946
* 54 9
= 2948 0
+ 250 54
= 2950 0
s 414
+ 250 1
s 2953
= 2954 0
s 55
s 250
= 2957 141
refl 2956
law 2959
subst 2958 55 0 185 2960
= 2954 141
add0 55
law 2963
refl 2952
law 2965
subst 2962 414 55 2964 2966
subst 2955 2956 141 2961 2967
addS 55 1
law 2969
subst 2951 2952 141 2968 2970
mulS 54 0
law 2972
subst 2949 1324 141 2971 2973
intro 2974
gen 2975
mp 2941 2947 2976
mp 57 2937 2977
intro 2978
* 1 141
= 2980 1
imp 52 2981
all 2982
* 1 1
= 2984 1
ind 52
mul0 1
law 2987
mp 2985 2986 2988
* 1 9
= 2990 0
+ 261 1
= 2992 0
add0 51
law 2994
subst 2993 51 1 185 2995
mulS 1 0
law 2997
subst 2991 794 1 2996 2998
intro 2999
gen 3000
mp 2983 2989 3001
mp 53 2979 3002
intro 3003
= 92 28
= 91 20
imp 3005 3006
= 107 11
imp 3008 1624
all 3009
spec 43 20 185
spec 3010 8 3011
spec 3007 0 3012
= 114 0
+ 8 91
= 3015 0
spec 17 8 2199
subst 3016 16 11 3017 185
= 92 2223
spec 18 20 185
spec 3019 0 3020
subst 3014 45 11 3018 3021
mp 39 3013 3022
intro 3023
gen 3024
gen 3025
gen 3026
mp 50 3004 3027
intro 3028
+ 20 141
= 3030 2240
imp 3031 40
imp 41 3032
all 3033
= 174 2
imp 3035 82
ind 41
subst 1652 2 0 1015 185
subst 132 174 0 3038 2261
intro 3039
mp 3036 3037 3040
s 28
= 3042 12
inj 28 11
law 3044
s 114
= 3046 0
+ 91 9
= 3048 0
subst 3049 2240 12 2787 185
= 0 3048
addS 20 0
law 3052
refl 3030
law 3054
subst 3051 3030 3042 3053 3055
subst 3047 3030 12 3050 3056
mp 3043 3045 3057
mp 39 185 3058
intro 3059
intro 3060
gen 3061
mp 3034 3041 3062
gen 3063
gen 3064
mp 44 3029 3065
intro 3066
+ 91 21
= 3068 0
+ 133 8
= 3070 0
+ 2217 0
+ 2218 0
+ 20 92
= 3073 3074
spec 2425 20 2426
spec 3075 0 3076
= 3070 16
spec 3019 8 3020
refl 22
law 3080
subst 3078 21 2217 3079 3081
subst 3071 3072 34 3077 3082
= 0 3070
+ 133 0
+ 91 28
= 3085 3086
= 2570 2476
all 3088
spec 26 20 185
spec 3089 8 3090
spec 3087 0 3091
subst 3084 22 23 3092 3081
subst 3069 22 34 3083 3093
gen 3094
gen 3095
gen 3096
mp 38 3067 3097
intro 3098
+ 20 16
+ 114 20
= 0 3101
spec 3089 0 3090
spec 2424 8 3103
refl 29
law 3105
subst 3102 29 3100 3104 3106
= 3068 92
refl 23
law 3109
subst 3108 11 16 2273 3110
subst 3069 3100 29 3107 3111
subst 3071 23 29 3112 3092
gen 3113
gen 3114
gen 3115
mp 33 3099 3116
intro 3117
+ 21 141
+ 20 2240
= 3119 3120
imp 24 3121
all 3122
+ 11 1
+ 8 2
= 3124 3125
ind 24
+ 21 1
= 3128 0
= 21 28
= 0 174
refl 2
law 3132
subst 3131 2 0 1015 3133
refl 11
law 3135
subst 3130 0 2 3134 3136
add0 11
law 3138
subst 3129 11 3125 3137 3139
mp 3126 3127 3140
+ 133 9
= 3142 0
s 22
s 3070
= 3145 0
s 23
s 3068
= 3148 0
+ 20 12
+ 91 2735
= 3151 92
= 0 2254
subst 3153 2240 12 2787 2322
refl 3150
law 3155
subst 3152 12 2240 3154 3156
= 0 3151
addS 20 11
law 3159
subst 3158 3150 3147 3160 3156
subst 3149 3150 3120 3157 3161
= 3145 141
refl 3144
law 3164
subst 3163 22 23 185 3165
subst 3146 3147 3120 3162 3166
addS 21 0
law 3168
subst 3143 3144 3120 3167 3169
intro 3170
gen 3171
mp 3123 3141 3172
gen 3173
gen 3174
mp 27 3118 3175
intro 3176
+ 141 8
= 2240 3178
imp 17 3179
all 3180
= 2 5
ind 17
= 0 876
refl 5
law 3185
subst 3184 5 0 2184 3186
subst 1648 0 5 3187 1015
mp 3182 3183 3188
= 2735 0
s 16
+ 9 20
= 0 3192
spec 14 0 185
spec 13 8 3194
refl 3178
law 3196
subst 3193 3178 3191 3195 3197
= 2735 141
refl 12
law 3200
subst 3199 11 16 185 3201
subst 3190 3191 3178 3198 3202
subst 2255 12 3178 3203 2787
intro 3204
gen 3205
mp 3181 3189 3206
gen 3207
mp 19 3177 3208
intro 3209
s 2240
= 239 3211
imp 13 3212
all 3213
+ 141 1
= 3215 183
ind 13
+ 9 1
= 3218 0
= 9 141
refl 141
law 3221
subst 3220 0 2 3134 3222
add0 141
law 3224
subst 3219 141 183 3223 3225
mp 3216 3217 3226
s 10
s 2256
= 3229 0
s 12
s 2735
= 3232 141
refl 3231
law 3234
subst 3233 12 2240 3154 3235
= 3229 141
refl 3228
law 3238
subst 3237 10 12 185 3239
subst 3230 3231 3211 3236 3240
addS 9 0
law 3242
subst 502 3228 3211 3241 3243
intro 3244
gen 3245
mp 3214 3227 3246
gen 3247
mp 15 3210 3248
intro 3249
+ 1 141
= 3251 141
imp 6 3252
all 3253
ind 6
mp 613 3255 889
+ 1 9
= 3257 0
s 5
s 876
= 3260 141
refl 3259
law 3262
subst 3261 5 0 185 3263
addS 1 0
law 3265
subst 3258 3259 141 3264 3266
intro 3267
gen 3268
mp 3254 3256 3269
mp 7 3250 3270
intro 3271
gen 1015
mp 4 3272 3273"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((Nat.succ (n2 + 0)) = n0) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (((Nat.succ (n2 + 0)) = n0) → False))))))) :=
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
