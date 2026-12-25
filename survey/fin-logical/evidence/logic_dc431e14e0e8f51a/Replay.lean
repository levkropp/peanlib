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
+ 10 0
+ 2 0
= 17 18
= 10 2
imp 19 20
imp 20 19
imp 22 6
imp 21 23
imp 24 6
imp 16 25
imp 9 26
all 27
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
+ 8 20
= 228 45
imp 88 229
imp 229 88
hyp
= 11 96
imp 233 83
all 234
imp 235 83
imp 236 187
imp 105 237
spec 173 8 232
spec 238 0 239
imp 178 83
spec 184 0 232
spec 183 8 242
+ 8 96
+ 244 20
s 245
+ 246 0
= 247 245
imp 248 83
all 249
imp 250 83
+ 45 8
spec 143 252 232
+ 20 96
+ 254 9
+ 255 0
= 256 245
imp 257 83
all 258
imp 259 83
= 247 255
imp 261 83
all 262
imp 263 83
+ 20 111
+ 265 96
s 266
+ 267 0
+ 96 111
+ 269 130
= 268 270
imp 271 83
all 272
imp 273 83
+ 270 0
= 275 8
imp 276 83
all 277
imp 278 83
= 268 8
imp 280 83
all 281
imp 282 83
imp 279 283
imp 274 284
+ 96 207
+ 286 111
s 287
+ 288 0
= 289 20
imp 290 83
all 291
imp 292 83
= 289 8
imp 294 83
all 295
imp 296 83
imp 92 297
imp 293 298
all 299
+ 228 147
s 252
spec 109 302 232
spec 300 301 303
spec 285 252 304
+ 302 1
= 306 301
spec 262 1 232
+ 246 1
= 309 0
* 54 8
* 54 20
* 1 96
+ 313 54
+ 312 314
+ 311 315
+ 55 316
= 0 255
= 255 0
+ 313 1
+ 312 320
+ 311 321
+ 51 322
* 1 8
+ 199 314
+ 324 325
+ 55 326
+ 323 327
+ 322 326
= 329 316
+ 1 54
= 331 54
* 54 96
* 1 111
+ 334 1
+ 333 335
+ 312 336
+ 334 54
+ 313 338
+ 199 339
+ 337 340
+ 333 338
+ 312 342
= 341 343
+ 51 337
+ 55 340
+ 345 346
+ 55 343
= 347 348
imp 344 349
imp 332 350
* 54 111
* 1 207
+ 353 1
+ 352 354
+ 333 355
+ 353 54
+ 334 357
+ 313 358
+ 356 359
= 360 8
+ 51 356
+ 55 359
+ 362 363
+ 55 8
= 364 365
imp 361 366
imp 332 367
all 368
= 331 20
* 54 207
* 1 206
+ 372 1
+ 371 373
+ 352 374
+ 372 54
+ 353 376
+ 334 377
+ 375 378
= 379 8
+ 51 375
+ 55 378
+ 381 382
= 383 217
imp 380 384
imp 370 385
all 386
all 387
* 54 206
v n7
* 1 390
+ 391 1
+ 389 392
+ 371 393
+ 394 96
= 395 8
+ 51 394
+ 55 96
+ 397 398
= 399 217
imp 396 400
imp 370 401
all 402
all 403
all 404
+ 51 111
+ 406 398
= 407 217
imp 211 408
imp 370 409
all 410
all 411
all 412
all 413
+ 1 207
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
spec 226 1 232
spec 425 54 426
spec 414 322 427
spec 405 326 428
spec 388 54 429
spec 369 316 430
spec 351 0 431
spec 6 54 232
mp 332 432 433
+ 321 325
= 435 315
+ 54 1
= 437 54
+ 336 339
= 439 342
+ 55 336
+ 51 339
+ 441 442
+ 55 342
= 443 444
imp 440 445
imp 438 446
+ 355 358
= 448 8
+ 55 355
+ 51 358
+ 450 451
= 452 365
imp 449 453
imp 438 454
all 455
= 437 20
+ 374 377
= 458 8
+ 55 374
+ 51 377
+ 460 461
= 462 217
imp 459 463
imp 457 464
all 465
all 466
+ 393 96
= 468 8
+ 55 393
+ 51 96
+ 470 471
= 472 217
imp 469 473
imp 457 474
all 475
all 476
all 477
+ 55 111
+ 479 471
= 480 217
imp 211 481
imp 457 482
all 483
all 484
all 485
all 486
+ 54 207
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
spec 226 54 232
spec 498 1 499
spec 487 321 500
spec 478 325 501
spec 467 54 502
spec 456 315 503
spec 447 8 504
spec 3 54 232
mp 438 505 506
+ 320 314
= 508 314
+ 335 338
= 510 338
+ 55 335
+ 51 338
+ 512 513
+ 55 338
= 514 515
imp 511 516
imp 438 517
+ 354 357
= 519 8
+ 55 354
+ 51 357
+ 521 522
= 523 365
imp 520 524
imp 438 525
all 526
+ 373 376
= 528 8
+ 55 373
+ 51 376
+ 530 531
= 532 217
imp 529 533
imp 457 534
all 535
all 536
+ 392 96
= 538 8
+ 55 392
+ 540 471
= 541 217
imp 539 542
imp 457 543
all 544
all 545
all 546
spec 487 320 500
spec 547 314 548
spec 537 54 549
spec 527 314 550
spec 518 20 551
mp 438 552 506
+ 1 1
= 554 1
+ 51 1
+ 51 54
+ 556 557
= 558 557
imp 332 559
imp 555 560
= 331 8
+ 51 8
= 558 563
imp 562 564
imp 555 565
all 566
= 554 20
= 558 217
imp 562 569
imp 568 570
all 571
all 572
+ 1 96
= 574 8
+ 556 471
= 576 217
imp 575 577
imp 568 578
all 579
all 580
all 581
+ 406 471
= 583 217
imp 211 584
imp 568 585
all 586
all 587
all 588
all 589
spec 425 1 426
spec 590 1 591
spec 582 54 592
spec 573 1 593
spec 567 54 594
spec 561 96 595
spec 3 1 232
mp 555 596 597
mp 332 598 433
mp 509 553 599
mp 436 507 600
mp 330 434 601
= 147 327
= 228 323
+ 324 337
= 254 605
= 9 0
+ 605 0
= 255 608
imp 607 609
imp 606 610
= 269 8
= 130 0
= 270 11
imp 613 614
imp 612 615
all 616
+ 111 207
= 618 8
+ 618 20
= 620 11
imp 187 621
imp 619 622
all 623
all 624
spec 194 228 232
spec 625 147 626
spec 617 323 627
spec 611 327 628
= 254 0
+ 199 320
+ 311 631
+ 51 632
+ 324 321
+ 51 634
+ 633 635
+ 632 634
= 637 322
+ 313 335
+ 312 639
+ 199 336
+ 640 641
= 642 337
+ 51 640
+ 51 641
+ 644 645
= 646 345
imp 643 647
imp 555 648
+ 334 354
+ 333 650
+ 313 355
+ 651 652
= 653 8
+ 51 651
+ 51 652
+ 655 656
= 657 563
imp 654 658
imp 555 659
all 660
+ 353 373
+ 352 662
+ 334 374
+ 663 664
= 665 8
+ 51 663
+ 51 664
+ 667 668
= 669 217
imp 666 670
imp 568 671
all 672
all 673
+ 372 392
+ 371 675
+ 676 96
= 677 8
+ 51 676
+ 679 471
= 680 217
imp 678 681
imp 568 682
all 683
all 684
all 685
spec 590 632 591
spec 686 634 687
spec 674 1 688
spec 661 322 689
spec 649 0 690
mp 555 691 597
+ 631 321
= 693 321
+ 639 336
= 695 336
+ 55 639
+ 51 336
+ 697 698
= 699 441
imp 696 700
imp 438 701
+ 650 355
= 703 8
+ 55 650
+ 51 355
+ 705 706
= 707 365
imp 704 708
imp 438 709
all 710
+ 662 374
= 712 8
+ 55 662
+ 51 374
+ 714 715
= 716 217
imp 713 717
imp 457 718
all 719
all 720
+ 675 96
= 722 8
+ 55 675
+ 724 471
= 725 217
imp 723 726
imp 457 727
all 728
all 729
all 730
spec 487 631 500
spec 731 321 732
spec 721 54 733
spec 711 321 734
spec 702 8 735
mp 438 736 506
+ 320 320
= 738 320
+ 335 335
= 740 335
+ 51 335
+ 742 512
= 743 512
imp 741 744
imp 332 745
+ 354 354
= 747 8
+ 51 354
+ 749 521
= 750 365
imp 748 751
imp 332 752
all 753
+ 373 373
= 755 8
+ 51 373
+ 757 530
= 758 217
imp 756 759
imp 370 760
all 761
all 762
+ 51 392
+ 764 398
= 765 217
imp 539 766
imp 370 767
all 768
all 769
all 770
spec 414 320 427
spec 771 320 772
spec 763 54 773
spec 754 320 774
spec 746 20 775
mp 332 776 433
+ 556 556
= 778 556
imp 555 779
imp 555 780
= 554 8
= 778 563
imp 782 783
imp 555 784
all 785
= 778 217
imp 782 787
imp 568 788
all 789
all 790
spec 582 1 592
spec 791 1 792
spec 786 1 793
spec 781 96 794
mp 555 795 597
mp 555 796 597
mp 739 777 797
mp 694 737 798
mp 638 692 799
= 20 635
= 8 633
+ 324 640
= 20 803
= 96 0
+ 803 0
= 254 806
imp 805 807
imp 804 808
= 111 0
= 269 11
imp 810 811
imp 186 812
all 813
= 111 8
= 117 11
imp 187 816
imp 815 817
all 818
all 819
spec 194 8 232
spec 820 20 821
spec 814 633 822
spec 809 635 823
= 0 803
= 803 0
+ 1 8
spec 6 8 232
+ 1 632
+ 1 640
= 830 5
= 640 0
+ 8 1
add0 8
law 834
+ 8 631
+ 20 639
= 837 28
= 639 0
add0 1
law 840
+ 1 320
+ 1 335
= 843 5
= 335 0
= 335 2
spec 52 96 232
refl 320
law 848
subst 846 313 1 847 849
subst 845 554 1 841 850
refl 842
law 852
subst 844 320 1 851 853
+ 0 335
= 639 855
spec 52 20 232
refl 631
law 858
subst 856 199 1 857 859
subst 839 842 554 854 860
subst 839 554 1 841 861
refl 836
law 863
subst 838 631 1 862 864
+ 0 639
= 640 866
spec 56 8 232
refl 632
law 869
subst 867 311 8 868 870
subst 832 836 833 865 871
subst 832 833 8 835 872
refl 829
law 874
subst 831 632 8 873 875
+ 0 640
= 803 877
spec 52 0 232
refl 633
law 880
subst 878 51 1 879 881
subst 826 829 827 876 882
subst 826 827 8 828 883
subst 825 633 8 884 881
mp 802 824 885
+ 324 641
= 0 887
= 887 0
+ 1 20
spec 6 20 232
+ 1 634
+ 1 641
= 893 5
= 641 0
+ 1 321
+ 1 336
= 897 5
= 336 0
+ 20 1
add0 20
law 901
+ 20 320
+ 96 335
= 904 97
refl 903
law 906
subst 905 320 1 851 907
= 336 855
spec 56 20 232
refl 321
law 911
subst 909 312 20 910 912
subst 899 903 900 908 913
subst 899 900 20 902 914
refl 896
law 916
subst 898 321 20 915 917
+ 0 336
= 641 919
spec 52 8 232
refl 634
law 922
subst 920 324 1 921 923
subst 895 896 890 918 924
subst 895 890 20 891 925
refl 892
law 927
subst 894 634 20 926 928
+ 0 641
= 887 930
refl 635
law 932
subst 931 51 1 879 933
subst 889 892 890 929 934
subst 889 890 20 891 935
subst 888 635 20 936 933
mp 801 886 937
subst 630 636 323 800 938
mp 604 629 939
+ 54 8
= 941 0
+ 51 326
+ 324 631
+ 55 944
+ 943 945
+ 326 944
= 947 326
+ 199 639
+ 340 949
= 950 340
+ 51 340
+ 55 949
+ 952 953
= 954 346
imp 951 955
imp 332 956
+ 313 650
+ 359 958
= 959 8
+ 51 359
+ 55 958
+ 961 962
= 963 365
imp 960 964
imp 332 965
all 966
+ 334 662
+ 378 968
= 969 8
+ 51 378
+ 55 968
+ 971 972
= 973 217
imp 970 974
imp 370 975
all 976
all 977
+ 391 54
+ 372 979
+ 353 980
+ 981 96
= 982 8
+ 51 981
+ 984 398
= 985 217
imp 983 986
imp 370 987
all 988
all 989
all 990
spec 414 326 427
spec 991 944 992
spec 978 54 993
spec 967 326 994
spec 957 0 995
mp 332 996 433
+ 325 631
= 998 325
+ 339 639
= 1000 339
+ 51 639
+ 442 1002
= 1003 442
imp 1001 1004
imp 555 1005
+ 358 650
= 1007 8
+ 51 650
+ 451 1009
= 1010 563
imp 1008 1011
imp 555 1012
all 1013
+ 377 662
= 1015 8
+ 51 662
+ 461 1017
= 1018 217
imp 1016 1019
imp 568 1020
all 1021
all 1022
+ 980 96
= 1024 8
+ 51 980
+ 1026 471
= 1027 217
imp 1025 1028
imp 568 1029
all 1030
all 1031
all 1032
spec 590 325 591
spec 1033 631 1034
spec 1023 1 1035
spec 1014 325 1036
spec 1006 8 1037
mp 555 1038 597
+ 314 320
= 1040 314
+ 338 335
= 1042 338
+ 513 742
= 1044 513
imp 1043 1045
imp 555 1046
+ 357 354
= 1048 8
+ 522 749
= 1050 563
imp 1049 1051
imp 555 1052
all 1053
+ 376 373
= 1055 8
+ 531 757
= 1057 217
imp 1056 1058
imp 568 1059
all 1060
all 1061
+ 979 96
= 1063 8
+ 51 979
+ 1065 471
= 1066 217
imp 1064 1067
imp 568 1068
all 1069
all 1070
all 1071
spec 590 314 591
spec 1072 320 1073
spec 1062 1 1074
spec 1054 314 1075
spec 1047 20 1076
mp 555 1077 597
+ 557 556
= 1079 557
imp 438 1080
imp 555 1081
= 437 8
= 1079 563
imp 1083 1084
imp 555 1085
all 1086
= 1079 217
imp 1083 1088
imp 568 1089
all 1090
all 1091
+ 54 96
= 1093 8
+ 557 471
= 1095 217
imp 1094 1096
imp 568 1097
all 1098
all 1099
all 1100
spec 590 54 591
spec 1101 1 1102
spec 1092 1 1103
spec 1087 54 1104
spec 1082 96 1105
mp 555 1106 597
mp 438 1107 506
mp 1041 1078 1108
mp 999 1039 1109
mp 948 997 1110
= 0 945
= 54 943
+ 324 340
= 54 1114
+ 1114 0
= 941 1116
imp 88 1117
imp 1115 1118
= 54 8
+ 54 20
= 1121 11
imp 187 1122
imp 1120 1123
all 1124
all 1125
spec 194 54 232
spec 1126 0 1127
spec 1125 943 1128
spec 1119 945 1129
= 54 326
= 54 0
+ 324 0
= 54 1133
imp 1132 1134
spec 204 0 232
spec 203 54 1136
spec 1135 326 1137
= 54 325
= 54 200
imp 1132 1140
+ 313 0
= 8 1142
imp 88 1143
all 1144
spec 204 8 232
spec 1145 54 1146
spec 1141 325 1147
= 54 314
= 54 1142
imp 1132 1150
+ 334 0
= 8 1152
imp 88 1153
all 1154
spec 204 20 232
spec 1155 54 1156
spec 1151 314 1157
= 54 54
= 54 1152
imp 1132 1160
+ 353 0
= 8 1162
imp 88 1163
all 1164
spec 204 96 232
spec 1165 54 1166
spec 1161 54 1167
refl 54
law 1169
mp 1159 1168 1170
mp 1149 1158 1171
mp 1139 1148 1172
mp 1131 1138 1173
mp 1113 1130 1174
+ 311 949
= 0 1176
= 1176 0
add0 0
law 1179
+ 0 944
+ 8 949
= 1182 11
= 949 0
+ 1 631
+ 1 639
= 1186 5
refl 1185
law 1188
subst 1187 631 1 862 1189
= 949 866
refl 944
law 1192
subst 1191 324 1 921 1193
subst 1184 1185 554 1190 1194
subst 1184 554 1 841 1195
refl 1181
law 1197
subst 1183 944 1 1196 1198
+ 0 949
= 1176 1200
spec 56 0 232
refl 945
law 1203
subst 1201 55 0 1202 1204
subst 1178 1181 2 1199 1205
subst 1178 2 0 1180 1206
subst 1177 945 0 1207 1204
mp 1112 1175 1208
subst 942 946 327 1111 1209
spec 197 0 232
subst 607 196 327 1210 1211
mp 603 940 1212
subst 319 328 317 602 1213
refl 301
law 1215
subst 318 301 317 1214 1216
+ 51 944
+ 317 1218
+ 316 944
= 1220 316
+ 343 949
= 1222 343
+ 51 949
+ 348 1224
= 1225 348
imp 1223 1226
imp 438 1227
+ 352 357
+ 333 1229
+ 1230 958
= 1231 8
+ 55 1230
+ 51 958
+ 1233 1234
= 1235 365
imp 1232 1236
imp 438 1237
all 1238
+ 371 376
+ 352 1240
+ 1241 968
= 1242 8
+ 55 1241
+ 51 968
+ 1244 1245
= 1246 217
imp 1243 1247
imp 457 1248
all 1249
all 1250
+ 389 979
+ 371 1252
+ 1253 96
= 1254 8
+ 55 1253
+ 1256 471
= 1257 217
imp 1255 1258
imp 457 1259
all 1260
all 1261
all 1262
spec 487 316 500
spec 1263 944 1264
spec 1251 54 1265
spec 1239 316 1266
spec 1228 0 1267
mp 438 1268 506
+ 315 631
= 1270 315
+ 342 639
= 1272 342
+ 444 1002
= 1274 444
imp 1273 1275
imp 438 1276
+ 1229 650
= 1278 8
+ 55 1229
+ 1280 1009
= 1281 365
imp 1279 1282
imp 438 1283
all 1284
+ 1240 662
= 1286 8
+ 55 1240
+ 1288 1017
= 1289 217
imp 1287 1290
imp 457 1291
all 1292
all 1293
+ 1252 96
= 1295 8
+ 55 1252
+ 1297 471
= 1298 217
imp 1296 1299
imp 457 1300
all 1301
all 1302
all 1303
spec 487 315 500
spec 1304 631 1305
spec 1294 54 1306
spec 1285 315 1307
spec 1277 8 1308
mp 438 1309 506
+ 515 742
= 1311 515
imp 1043 1312
imp 438 1313
+ 55 357
+ 1315 749
= 1316 365
imp 1049 1317
imp 438 1318
all 1319
+ 55 376
+ 1321 757
= 1322 217
imp 1056 1323
imp 457 1324
all 1325
all 1326
+ 55 979
+ 1328 471
= 1329 217
imp 1064 1330
imp 457 1331
all 1332
all 1333
all 1334
spec 487 314 500
spec 1335 320 1336
spec 1327 54 1337
spec 1320 314 1338
spec 1314 20 1339
mp 438 1340 506
mp 1041 1341 1108
mp 1271 1310 1342
mp 1221 1269 1343
= 1 1218
= 302 317
+ 311 343
= 246 1347
= 1 0
+ 1347 0
= 309 1350
imp 1349 1351
imp 1348 1352
= 267 8
+ 267 1
= 1355 11
imp 1349 1356
imp 1354 1357
all 1358
= 288 8
+ 288 20
= 1361 11
imp 187 1362
imp 1360 1363
all 1364
all 1365
spec 194 302 232
spec 1366 1 1367
spec 1359 317 1368
spec 1353 1218 1369
= 246 0
+ 54 252
+ 54 245
= 1373 0
+ 55 322
+ 943 1375
+ 326 322
= 1377 316
+ 340 337
= 1379 343
+ 55 337
+ 952 1381
= 1382 348
imp 1380 1383
imp 332 1384
+ 359 356
= 1386 8
+ 55 356
+ 961 1388
= 1389 365
imp 1387 1390
imp 332 1391
all 1392
+ 378 375
= 1394 8
+ 55 375
+ 971 1396
= 1397 217
imp 1395 1398
imp 370 1399
all 1400
all 1401
spec 991 322 992
spec 1402 54 1403
spec 1393 316 1404
spec 1385 0 1405
mp 332 1406 433
+ 325 321
= 1408 315
+ 339 336
= 1410 342
+ 442 441
= 1412 444
imp 1411 1413
imp 332 1414
+ 358 355
= 1416 8
+ 451 450
= 1418 365
imp 1417 1419
imp 332 1420
all 1421
+ 377 374
= 1423 8
+ 461 460
= 1425 217
imp 1424 1426
imp 370 1427
all 1428
all 1429
+ 1026 398
= 1431 217
imp 1025 1432
imp 370 1433
all 1434
all 1435
all 1436
spec 414 325 427
spec 1437 321 1438
spec 1430 54 1439
spec 1422 315 1440
spec 1415 8 1441
mp 332 1442 433
+ 513 512
= 1444 515
imp 1043 1445
imp 332 1446
+ 522 521
= 1448 365
imp 1049 1449
imp 332 1450
all 1451
+ 531 530
= 1453 217
imp 1056 1454
imp 370 1455
all 1456
all 1457
+ 1065 398
= 1459 217
imp 1064 1460
imp 370 1461
all 1462
all 1463
all 1464
spec 414 314 427
spec 1465 320 1466
spec 1458 54 1467
spec 1452 314 1468
spec 1447 20 1469
mp 332 1470 433
mp 1041 1471 1108
mp 1409 1443 1472
mp 1378 1407 1473
= 252 1375
= 245 0
= 1373 1116
imp 1476 1477
imp 1115 1478
= 266 0
+ 54 266
= 1481 11
imp 1480 1482
imp 1120 1483
all 1484
spec 1126 252 1127
spec 1485 943 1486
spec 1479 1375 1487
mp 1113 1488 1174
+ 55 634
+ 1490 633
+ 634 632
= 1492 322
+ 641 640
= 1494 337
+ 55 641
+ 1496 644
= 1497 1381
imp 1495 1498
imp 438 1499
+ 652 651
= 1501 8
+ 55 652
+ 1503 655
= 1504 365
imp 1502 1505
imp 438 1506
all 1507
+ 664 663
= 1509 8
+ 55 664
+ 1511 667
= 1512 217
imp 1510 1513
imp 457 1514
all 1515
all 1516
+ 353 393
+ 1518 96
= 1519 8
+ 55 1518
+ 1521 471
= 1522 217
imp 1520 1523
imp 457 1524
all 1525
all 1526
all 1527
spec 487 634 500
spec 1528 632 1529
spec 1517 54 1530
spec 1508 322 1531
spec 1500 0 1532
mp 438 1533 506
+ 321 631
= 1535 321
+ 336 639
= 1537 336
+ 698 697
= 1539 441
imp 1538 1540
imp 332 1541
+ 355 650
= 1543 8
+ 706 705
= 1545 365
imp 1544 1546
imp 332 1547
all 1548
+ 374 662
= 1550 8
+ 715 714
= 1552 217
imp 1551 1553
imp 370 1554
all 1555
all 1556
+ 51 393
+ 1558 398
= 1559 217
imp 469 1560
imp 370 1561
all 1562
all 1563
all 1564
spec 414 321 427
spec 1565 631 1566
spec 1557 54 1567
spec 1549 321 1568
spec 1542 8 1569
mp 332 1570 433
+ 512 742
= 1572 512
imp 741 1573
imp 438 1574
+ 521 749
= 1576 365
imp 748 1577
imp 438 1578
all 1579
+ 530 757
= 1581 217
imp 756 1582
imp 457 1583
all 1584
all 1585
spec 547 320 548
spec 1586 54 1587
spec 1580 320 1588
spec 1575 20 1589
mp 438 1590 506
mp 739 1591 797
mp 1536 1571 1592
mp 1493 1534 1593
= 45 1490
+ 311 641
= 244 1596
+ 1596 0
= 245 1598
imp 187 1599
imp 1597 1600
= 265 8
= 266 11
imp 805 1603
imp 1602 1604
all 1605
= 286 8
+ 286 20
= 1608 11
imp 187 1609
imp 1607 1610
all 1611
all 1612
spec 194 45 232
spec 1613 8 1614
spec 1606 1490 1615
spec 1601 633 1616
= 244 0
+ 945 635
+ 944 634
= 1620 634
+ 949 641
= 1622 641
+ 953 645
= 1624 1496
imp 1623 1625
imp 438 1626
+ 958 652
= 1628 8
+ 962 656
= 1630 365
imp 1629 1631
imp 438 1632
all 1633
+ 968 664
= 1635 8
+ 972 668
= 1637 217
imp 1636 1638
imp 457 1639
all 1640
all 1641
+ 353 675
+ 1643 96
= 1644 8
+ 55 1643
+ 1646 471
= 1647 217
imp 1645 1648
imp 457 1649
all 1650
all 1651
all 1652
spec 487 944 500
spec 1653 634 1654
spec 1642 54 1655
spec 1634 634 1656
spec 1627 0 1657
mp 438 1658 506
+ 1002 698
= 1660 698
imp 696 1661
imp 555 1662
+ 1009 706
= 1664 563
imp 704 1665
imp 555 1666
all 1667
+ 1017 715
= 1669 217
imp 713 1670
imp 568 1671
all 1672
all 1673
+ 51 675
+ 1675 471
= 1676 217
imp 723 1677
imp 568 1678
all 1679
all 1680
all 1681
spec 590 631 591
spec 1682 321 1683
spec 1674 1 1684
spec 1668 321 1685
spec 1663 8 1686
mp 555 1687 597
mp 694 1688 798
mp 1621 1659 1689
= 8 1176
+ 1176 0
= 244 1692
imp 805 1693
imp 1691 1694
= 265 11
imp 810 1696
imp 40 1697
all 1698
spec 194 0 232
spec 193 20 1700
spec 1699 945 1701
spec 1695 635 1702
mp 1112 1703 1208
mp 801 1704 937
subst 1618 1619 1490 1690 1705
mp 1595 1617 1706
mp 802 1707 885
subst 1476 1491 1375 1594 1708
mp 1475 1489 1709
subst 1374 1376 317 1474 1710
spec 197 252 232
subst 1371 1372 317 1711 1712
mp 1346 1370 1713
= 1 944
= 1 1133
imp 1349 1716
spec 203 1 1136
spec 1717 944 1718
= 1 631
= 1 200
imp 1349 1721
spec 1145 1 1146
spec 1722 631 1723
= 1 320
= 1 1142
imp 1349 1726
spec 1155 1 1156
spec 1727 320 1728
= 1 1
= 1 1152
imp 1349 1731
spec 1165 1 1166
spec 1732 1 1733
refl 1
law 1735
mp 1730 1734 1736
mp 1725 1729 1737
mp 1720 1724 1738
mp 1715 1719 1739
mp 1345 1714 1740
subst 310 1219 317 1344 1741
subst 310 317 301 1217 1742
mp 307 308 1743
intro 1744
mp 264 305 1745
+ 254 0
= 1747 244
imp 1748 83
all 1749
imp 1750 83
+ 269 0
= 1752 265
imp 1753 83
all 1754
imp 1755 83
+ 265 8
= 275 1757
imp 1758 83
all 1759
imp 1760 83
imp 166 1761
imp 1756 1762
+ 618 0
= 1764 286
imp 1765 83
all 1766
imp 1767 83
+ 620 0
+ 286 8
= 1769 1770
imp 1771 83
all 1772
imp 1773 83
imp 92 1774
imp 1768 1775
all 1776
+ 207 206
+ 1778 0
= 1779 96
imp 1780 83
all 1781
imp 1782 83
+ 1778 20
+ 1784 0
= 1785 119
imp 1786 83
all 1787
imp 1788 83
imp 92 1789
imp 1783 1790
all 1791
all 1792
spec 128 228 232
spec 1793 45 1794
spec 1777 147 1795
spec 1763 8 1796
= 1752 8
imp 1798 83
all 1799
imp 1800 83
imp 630 1801
spec 94 228 232
spec 1802 45 1803
mp 229 1804 232
mp 1751 1797 1805
mp 178 1806 232
mp 260 1746 1807
mp 251 253 1808
intro 1809
mp 241 243 1810
mp 92 240 1811
s 96
+ 1813 0
= 1814 8
imp 1815 83
all 1816
imp 1817 83
imp 1818 83
imp 1819 236
spec 184 8 232
spec 1820 0 1821
+ 254 8
s 1823
+ 1824 0
= 1825 1823
imp 1826 83
all 1827
imp 1828 83
+ 228 0
spec 143 1830 232
+ 244 130
+ 1832 0
= 1833 1823
imp 1834 83
all 1835
imp 1836 83
= 1825 1832
imp 1838 83
all 1839
imp 1840 83
+ 269 20
s 1842
+ 1843 0
+ 265 1813
= 1844 1845
imp 1846 83
all 1847
imp 1848 83
+ 1845 0
= 1850 8
imp 1851 83
all 1852
imp 1853 83
= 1844 8
imp 1855 83
all 1856
imp 1857 83
imp 1854 1858
imp 1849 1859
+ 618 96
s 1861
+ 1862 0
= 1863 20
imp 1864 83
all 1865
imp 1866 83
= 1863 8
imp 1868 83
all 1869
imp 1870 83
imp 92 1871
imp 1867 1872
all 1873
+ 45 9
s 1830
spec 109 1876 232
spec 1874 1875 1877
spec 1860 1830 1878
+ 1876 1
= 1880 1875
spec 1839 1 232
+ 1824 1
= 1883 0
= 0 1832
= 1832 0
+ 311 325
+ 51 1887
+ 1490 1888
+ 634 1887
= 1890 316
+ 312 339
+ 641 1892
= 1893 343
+ 51 1892
+ 1496 1895
= 1896 348
imp 1894 1897
imp 438 1898
+ 333 358
+ 652 1900
= 1901 8
+ 51 1900
+ 1503 1903
= 1904 365
imp 1902 1905
imp 438 1906
all 1907
+ 352 377
+ 664 1909
= 1910 8
+ 51 1909
+ 1511 1912
= 1913 217
imp 1911 1914
imp 457 1915
all 1916
all 1917
spec 1528 1887 1529
spec 1918 54 1919
spec 1908 316 1920
spec 1899 0 1921
mp 438 1922 506
+ 55 339
+ 698 1924
= 1925 444
imp 440 1926
imp 332 1927
+ 55 358
+ 706 1929
= 1930 365
imp 449 1931
imp 332 1932
all 1933
+ 55 377
+ 715 1935
= 1936 217
imp 459 1937
imp 370 1938
all 1939
all 1940
spec 1565 325 1566
spec 1941 54 1942
spec 1934 315 1943
spec 1928 8 1944
mp 332 1945 433
mp 436 1946 600
mp 1891 1923 1947
= 9 1888
= 1832 1598
imp 613 1950
imp 1597 1951
= 1813 0
= 1845 11
imp 1953 1954
imp 1602 1955
all 1956
spec 1613 9 1614
spec 1957 1490 1958
spec 1952 1888 1959
mp 1595 1960 1706
= 1121 0
+ 943 633
+ 326 632
= 1964 1887
+ 340 640
= 1966 1892
+ 952 644
= 1968 1895
imp 1967 1969
imp 555 1970
+ 359 651
= 1972 8
+ 961 655
= 1974 563
imp 1973 1975
imp 555 1976
all 1977
+ 378 663
= 1979 8
+ 971 667
= 1981 217
imp 1980 1982
imp 568 1983
all 1984
all 1985
+ 984 471
= 1987 217
imp 983 1988
imp 568 1989
all 1990
all 1991
all 1992
spec 590 326 591
spec 1993 632 1994
spec 1986 1 1995
spec 1978 1887 1996
spec 1971 0 1997
mp 555 1998 597
+ 442 697
= 2000 1924
imp 1001 2001
imp 332 2002
+ 451 705
= 2004 365
imp 1008 2005
imp 332 2006
all 2007
+ 461 714
= 2009 217
imp 1016 2010
imp 370 2011
all 2012
all 2013
spec 1437 631 1438
spec 2014 54 2015
spec 2008 325 2016
spec 2003 8 2017
mp 332 2018 433
mp 999 2019 1109
mp 1965 1999 2020
= 1121 1116
imp 187 2022
imp 1115 2023
= 1093 11
imp 805 2025
imp 1120 2026
all 2027
spec 1126 8 1127
spec 2028 943 2029
spec 2024 633 2030
mp 1113 2031 1174
mp 802 2032 885
subst 1962 1963 1888 2021 2033
spec 197 8 232
subst 613 941 1888 2034 2035
mp 1949 1961 2036
subst 1886 1889 317 1948 2037
refl 1875
law 2039
subst 1885 1875 317 2038 2040
= 1876 317
= 1824 1347
= 1883 1350
imp 1349 2044
imp 2043 2045
= 1843 8
+ 1843 1
= 2048 11
imp 1349 2049
imp 2047 2050
all 2051
= 1862 8
+ 1862 20
= 2054 11
imp 187 2055
imp 2053 2056
all 2057
all 2058
spec 194 1876 232
spec 2059 1 2060
spec 2052 317 2061
spec 2046 1218 2062
= 1824 0
+ 54 1830
+ 54 1823
= 2066 0
= 1830 1375
= 1823 0
= 2066 1116
imp 2069 2070
imp 1115 2071
= 1842 0
+ 54 1842
= 2074 11
imp 2073 2075
imp 1120 2076
all 2077
spec 1126 1830 1127
spec 2078 943 2079
spec 2072 1375 2080
mp 1113 2081 1174
+ 323 945
+ 322 944
= 2084 322
+ 337 949
= 2086 337
+ 345 953
= 2088 1381
imp 2087 2089
imp 332 2090
+ 356 958
= 2092 8
+ 362 962
= 2094 365
imp 2093 2095
imp 332 2096
all 2097
+ 375 968
= 2099 8
+ 381 972
= 2101 217
imp 2100 2102
imp 370 2103
all 2104
all 2105
spec 405 944 428
spec 2106 54 2107
spec 2098 322 2108
spec 2091 0 2109
mp 332 2110 433
+ 441 1002
= 2112 441
imp 1538 2113
imp 438 2114
+ 450 1009
= 2116 365
imp 1544 2117
imp 438 2118
all 2119
+ 460 1017
= 2121 217
imp 1551 2122
imp 457 2123
all 2124
all 2125
spec 478 631 501
spec 2126 54 2127
spec 2120 321 2128
spec 2115 8 2129
mp 438 2130 506
mp 1536 2131 1592
mp 2085 2111 2132
= 1823 608
imp 88 2134
imp 606 2135
= 1842 11
imp 187 2137
imp 612 2138
all 2139
spec 625 0 626
spec 2140 323 2141
spec 2136 945 2142
mp 604 2143 939
mp 1112 2144 1208
subst 2069 2083 1375 2133 2145
mp 2068 2082 2146
subst 2067 1376 317 1474 2147
spec 197 1830 232
subst 2064 2065 317 2148 2149
mp 2042 2063 2150
mp 1345 2151 1740
subst 1884 1219 317 1344 2152
subst 1884 317 1875 2041 2153
mp 1881 1882 2154
intro 2155
mp 1841 1879 2156
+ 244 0
= 2158 254
imp 2159 83
all 2160
imp 2161 83
+ 265 0
= 2163 269
imp 2164 83
all 2165
imp 2166 83
+ 269 8
= 1850 2168
imp 2169 83
all 2170
imp 2171 83
imp 1818 2172
imp 2167 2173
+ 286 0
= 2175 618
imp 2176 83
all 2177
imp 2178 83
+ 1608 0
+ 618 8
= 2180 2181
imp 2182 83
all 2183
imp 2184 83
imp 92 2185
imp 2179 2186
all 2187
+ 111 206
+ 2189 0
= 2190 96
imp 2191 83
all 2192
imp 2193 83
+ 2189 20
+ 2195 0
= 2196 119
imp 2197 83
all 2198
imp 2199 83
imp 92 2200
imp 2194 2201
all 2202
all 2203
spec 128 45 232
spec 2204 228 2205
spec 2188 9 2206
spec 2174 0 2207
= 45 228
= 2163 8
imp 2210 83
all 2211
imp 2212 83
imp 1618 2213
spec 94 45 232
spec 2214 228 2215
= 0 254
refl 228
law 2218
subst 2217 228 45 232 2219
mp 2209 2216 2220
mp 2162 2208 2221
mp 166 2222 232
mp 1837 2157 2223
mp 1829 1831 2224
intro 2225
mp 182 1822 2226
mp 158 1812 2227
intro 2228
mp 231 232 2229
= 11 269
imp 2231 83
all 2232
imp 2233 83
imp 2234 630
imp 1801 2235
spec 173 228 232
spec 2236 45 2237
s 244
+ 2239 0
= 2240 254
imp 2241 83
all 2242
imp 2243 83
imp 2244 83
s 265
+ 2246 0
= 2247 8
imp 2248 83
all 2249
imp 2250 83
imp 2251 83
= 11 265
imp 2253 83
all 2254
imp 2255 83
imp 2252 2256
spec 184 45 232
spec 2257 228 2258
+ 8 254
s 2260
+ 2261 0
= 2262 2260
imp 2263 83
all 2264
imp 2265 83
+ 0 228
spec 143 2267 232
+ 20 2239
+ 2269 0
= 2270 2260
imp 2271 83
all 2272
imp 2273 83
= 2262 2269
imp 2275 83
all 2276
imp 2277 83
+ 20 269
s 2279
+ 2280 0
+ 96 2246
= 2281 2282
imp 2283 83
all 2284
imp 2285 83
+ 2282 0
= 2287 8
imp 2288 83
all 2289
imp 2290 83
= 2281 8
imp 2292 83
all 2293
imp 2294 83
imp 2291 2295
imp 2286 2296
+ 96 618
s 2298
+ 2299 0
= 2300 20
imp 2301 83
all 2302
imp 2303 83
= 2300 8
imp 2305 83
all 2306
imp 2307 83
imp 92 2308
imp 2304 2309
all 2310
s 45
+ 8 2312
s 2267
spec 109 2314 232
spec 2311 2313 2315
spec 2297 2267 2316
+ 2314 1
= 2318 2313
spec 2276 1 232
+ 2261 1
= 2321 0
= 0 2269
= 2269 0
+ 324 315
+ 55 2325
+ 633 2326
+ 632 2325
= 2328 316
+ 199 342
+ 640 2330
= 2331 343
+ 55 2330
+ 644 2333
= 2334 348
imp 2332 2335
imp 332 2336
+ 313 1229
+ 651 2338
= 2339 8
+ 55 2338
+ 655 2341
= 2342 365
imp 2340 2343
imp 332 2344
all 2345
+ 334 1240
+ 663 2347
= 2348 8
+ 55 2347
+ 667 2350
= 2351 217
imp 2349 2352
imp 370 2353
all 2354
all 2355
+ 679 398
= 2357 217
imp 678 2358
imp 370 2359
all 2360
all 2361
all 2362
spec 414 632 427
spec 2363 2325 2364
spec 2356 54 2365
spec 2346 316 2366
spec 2337 0 2367
mp 332 2368 433
+ 631 315
= 2370 315
+ 639 342
= 2372 342
+ 51 342
+ 697 2374
= 2375 444
imp 2373 2376
imp 438 2377
+ 650 1229
= 2379 8
+ 51 1229
+ 705 2381
= 2382 365
imp 2380 2383
imp 438 2384
all 2385
+ 662 1240
= 2387 8
+ 51 1240
+ 714 2389
= 2390 217
imp 2388 2391
imp 457 2392
all 2393
all 2394
spec 731 315 732
spec 2395 54 2396
spec 2386 315 2397
spec 2378 8 2398
mp 438 2399 506
+ 742 515
= 2401 515
imp 511 2402
imp 332 2403
+ 749 1315
= 2405 365
imp 520 2406
imp 332 2407
all 2408
+ 757 1321
= 2410 217
imp 529 2411
imp 370 2412
all 2413
all 2414
spec 771 314 772
spec 2415 54 2416
spec 2409 314 2417
spec 2404 20 2418
mp 332 2419 433
mp 509 2420 599
mp 2371 2400 2421
mp 2329 2369 2422
= 2312 2326
= 2239 0
= 2269 806
imp 2425 2426
imp 804 2427
= 2246 0
= 2282 11
imp 2429 2430
imp 186 2431
all 2432
spec 820 2312 821
spec 2433 633 2434
spec 2428 2326 2435
mp 802 2436 885
+ 54 45
+ 54 244
= 2439 0
+ 943 1490
+ 326 634
= 2442 2325
+ 340 641
= 2444 2330
+ 952 1496
= 2446 2333
imp 2445 2447
imp 332 2448
+ 359 652
= 2450 8
+ 961 1503
= 2452 365
imp 2451 2453
imp 332 2454
all 2455
+ 378 664
= 2457 8
+ 971 1511
= 2459 217
imp 2458 2460
imp 370 2461
all 2462
all 2463
spec 991 634 992
spec 2464 54 2465
spec 2456 2325 2466
spec 2449 0 2467
mp 332 2468 433
+ 442 698
= 2470 2374
imp 1411 2471
imp 555 2472
+ 451 706
= 2474 563
imp 1417 2475
imp 555 2476
all 2477
+ 461 715
= 2479 217
imp 1424 2480
imp 568 2481
all 2482
all 2483
spec 1033 321 1034
spec 2484 1 2485
spec 2478 315 2486
spec 2473 8 2487
mp 555 2488 597
mp 1409 2489 1472
mp 2443 2469 2490
= 2439 1116
imp 1618 2492
imp 1115 2493
= 265 0
+ 54 265
= 2496 11
imp 2495 2497
imp 1120 2498
all 2499
spec 1126 45 1127
spec 2500 943 2501
spec 2494 1490 2502
mp 1113 2503 1174
mp 1595 2504 1706
subst 2440 2441 2326 2491 2505
spec 197 45 232
subst 2425 2438 2326 2506 2507
mp 2424 2437 2508
subst 2324 2327 317 2423 2509
refl 2313
law 2511
subst 2323 2313 317 2510 2512
= 2314 317
= 2261 1347
= 2321 1350
imp 1349 2516
imp 2515 2517
= 2280 8
+ 2280 1
= 2520 11
imp 1349 2521
imp 2519 2522
all 2523
= 2299 8
+ 2299 20
= 2526 11
imp 187 2527
imp 2525 2528
all 2529
all 2530
spec 194 2314 232
spec 2531 1 2532
spec 2524 317 2533
spec 2518 1218 2534
= 2261 0
+ 54 2267
+ 54 2260
= 2538 0
= 2267 1375
= 2260 0
= 2538 1116
imp 2541 2542
imp 1115 2543
= 2279 0
+ 54 2279
= 2546 11
imp 2545 2547
imp 1120 2548
all 2549
spec 1126 2267 1127
spec 2550 943 2551
spec 2544 1375 2552
mp 1113 2553 1174
+ 945 323
+ 944 322
= 2556 322
+ 949 337
= 2558 337
+ 953 345
= 2560 1381
imp 2559 2561
imp 438 2562
+ 958 356
= 2564 8
+ 962 362
= 2566 365
imp 2565 2567
imp 438 2568
all 2569
+ 968 375
= 2571 8
+ 972 381
= 2573 217
imp 2572 2574
imp 457 2575
all 2576
all 2577
spec 1653 322 1654
spec 2578 54 2579
spec 2570 322 2580
spec 2563 0 2581
mp 438 2582 506
+ 1002 441
= 2584 441
imp 696 2585
imp 332 2586
+ 1009 450
= 2588 365
imp 704 2589
imp 332 2590
all 2591
+ 1017 460
= 2593 217
imp 713 2594
imp 370 2595
all 2596
all 2597
+ 1675 398
= 2599 217
imp 723 2600
imp 370 2601
all 2602
all 2603
all 2604
spec 414 631 427
spec 2605 321 2606
spec 2598 54 2607
spec 2592 321 2608
spec 2587 8 2609
mp 332 2610 433
mp 694 2611 798
mp 2557 2583 2612
= 2260 1692
imp 630 2614
imp 1691 2615
= 269 0
= 2279 11
imp 2617 2618
imp 40 2619
all 2620
spec 193 228 1700
spec 2621 945 2622
spec 2616 323 2623
mp 1112 2624 1208
mp 604 2625 939
subst 2541 2555 1375 2613 2626
mp 2540 2554 2627
subst 2539 1376 317 1474 2628
spec 197 2267 232
subst 2536 2537 317 2629 2630
mp 2514 2535 2631
mp 1345 2632 1740
subst 2322 1219 317 1344 2633
subst 2322 317 2313 2513 2634
mp 2319 2320 2635
intro 2636
mp 2278 2317 2637
= 2287 21
imp 2639 83
all 2640
imp 2641 83
imp 2251 2642
imp 101 2643
+ 207 0
= 2645 96
imp 2646 83
all 2647
imp 2648 83
+ 207 20
+ 2650 0
= 2651 119
imp 2652 83
all 2653
imp 2654 83
imp 92 2655
imp 2649 2656
all 2657
all 2658
spec 128 8 232
spec 2659 0 2660
spec 126 2312 2661
spec 2644 228 2662
imp 187 105
spec 94 8 232
spec 2664 0 2665
mp 88 2666 232
mp 92 2663 2667
mp 2244 2668 232
mp 2274 2638 2669
mp 2266 2268 2670
intro 2671
mp 2245 2259 2672
mp 1751 2238 2673
s 254
+ 2675 0
= 2676 244
imp 2677 83
all 2678
imp 2679 83
imp 2680 83
s 269
+ 2682 0
= 2683 8
imp 2684 83
all 2685
imp 2686 83
imp 2687 83
imp 2688 2234
spec 184 228 232
spec 2689 45 2690
+ 20 244
s 2692
+ 2693 0
= 2694 2692
imp 2695 83
all 2696
imp 2697 83
+ 8 45
spec 143 2699 232
+ 8 2675
+ 2701 0
= 2702 2692
imp 2703 83
all 2704
imp 2705 83
= 2694 2701
imp 2707 83
all 2708
imp 2709 83
+ 96 265
s 2711
+ 2712 0
+ 20 2682
= 2713 2714
imp 2715 83
all 2716
imp 2717 83
+ 2714 0
= 2719 8
imp 2720 83
all 2721
imp 2722 83
= 2713 8
imp 2724 83
all 2725
imp 2726 83
imp 2723 2727
imp 2718 2728
+ 111 286
s 2730
+ 2731 0
= 2732 20
imp 2733 83
all 2734
imp 2735 83
= 2732 8
imp 2737 83
all 2738
imp 2739 83
imp 92 2740
imp 2736 2741
all 2742
s 228
+ 0 2744
s 2699
spec 109 2746 232
spec 2743 2745 2747
spec 2729 2699 2748
+ 2746 1
= 2750 2745
spec 2708 1 232
+ 2693 1
= 2753 0
= 0 2701
= 2701 0
+ 51 316
+ 945 2757
+ 944 316
= 2759 316
+ 949 343
= 2761 343
+ 51 343
+ 953 2763
= 2764 348
imp 2762 2765
imp 438 2766
+ 958 1230
= 2768 8
+ 51 1230
+ 962 2770
= 2771 365
imp 2769 2772
imp 438 2773
all 2774
+ 968 1241
= 2776 8
+ 51 1241
+ 972 2778
= 2779 217
imp 2777 2780
imp 457 2781
all 2782
all 2783
spec 1653 316 1654
spec 2784 54 2785
spec 2775 316 2786
spec 2767 0 2787
mp 438 2788 506
+ 1002 444
= 2790 444
imp 2373 2791
imp 332 2792
+ 1009 1280
= 2794 365
imp 2380 2795
imp 332 2796
all 2797
+ 1017 1288
= 2799 217
imp 2388 2800
imp 370 2801
all 2802
all 2803
spec 2605 315 2606
spec 2804 54 2805
spec 2798 315 2806
spec 2793 8 2807
mp 332 2808 433
mp 2371 2809 2421
mp 2760 2789 2810
= 2744 2757
= 2675 0
= 2701 1692
imp 2813 2814
imp 1691 2815
= 2682 0
= 2714 11
imp 2817 2818
imp 40 2819
all 2820
spec 193 2744 1700
spec 2821 945 2822
spec 2816 2757 2823
mp 1112 2824 1208
+ 54 228
+ 54 254
= 2827 0
+ 943 323
+ 952 345
= 2830 2763
imp 1380 2831
imp 555 2832
+ 961 362
= 2834 563
imp 1387 2835
imp 555 2836
all 2837
+ 971 381
= 2839 217
imp 1395 2840
imp 568 2841
all 2842
all 2843
spec 1993 322 1994
spec 2844 1 2845
spec 2838 316 2846
spec 2833 0 2847
mp 555 2848 597
mp 1378 2849 1473
= 2827 1116
imp 630 2851
imp 1115 2852
+ 54 269
= 2854 11
imp 2617 2855
imp 1120 2856
all 2857
spec 1126 228 1127
spec 2858 943 2859
spec 2853 323 2860
mp 1113 2861 1174
mp 604 2862 939
subst 2828 2829 2757 2850 2863
spec 197 228 232
subst 2813 2826 2757 2864 2865
mp 2812 2825 2866
subst 2756 2758 317 2811 2867
refl 2745
law 2869
subst 2755 2745 317 2868 2870
= 2746 317
= 2693 1347
= 2753 1350
imp 1349 2874
imp 2873 2875
= 2712 8
+ 2712 1
= 2878 11
imp 1349 2879
imp 2877 2880
all 2881
= 2731 8
+ 2731 20
= 2884 11
imp 187 2885
imp 2883 2886
all 2887
all 2888
spec 194 2746 232
spec 2889 1 2890
spec 2882 317 2891
spec 2876 1218 2892
= 2693 0
+ 54 2699
+ 54 2692
= 2896 0
= 2699 1375
= 2692 0
= 2896 1116
imp 2899 2900
imp 1115 2901
= 2711 0
+ 54 2711
= 2904 11
imp 2903 2905
imp 1120 2906
all 2907
spec 1126 2699 1127
spec 2908 943 2909
spec 2902 1375 2910
mp 1113 2911 1174
+ 633 1490
+ 644 1496
= 2914 1381
imp 643 2915
imp 332 2916
+ 655 1503
= 2918 365
imp 654 2919
imp 332 2920
all 2921
+ 667 1511
= 2923 217
imp 666 2924
imp 370 2925
all 2926
all 2927
spec 2363 634 2364
spec 2928 54 2929
spec 2922 322 2930
spec 2917 0 2931
mp 332 2932 433
mp 638 2933 799
= 2692 806
imp 1618 2935
imp 804 2936
= 2711 11
imp 2495 2938
imp 186 2939
all 2940
spec 820 45 821
spec 2941 633 2942
spec 2937 1490 2943
mp 802 2944 885
mp 1595 2945 1706
subst 2899 2913 1375 2934 2946
mp 2898 2912 2947
subst 2897 1376 317 1474 2948
spec 197 2699 232
subst 2894 2895 317 2949 2950
mp 2872 2893 2951
mp 1345 2952 1740
subst 2754 1219 317 1344 2953
subst 2754 317 2745 2871 2954
mp 2751 2752 2955
intro 2956
mp 2710 2749 2957
= 28 96
imp 2959 83
all 2960
imp 2961 83
= 2719 119
imp 2963 83
all 2964
imp 2965 83
imp 2687 2966
imp 2962 2967
= 97 111
imp 2969 83
all 2970
imp 2971 83
+ 188 0
+ 111 8
= 2973 2974
imp 2975 83
all 2976
imp 2977 83
imp 92 2978
imp 2972 2979
all 2980
spec 128 0 232
spec 127 8 2982
spec 2981 2744 2983
spec 2968 45 2984
= 0 8
spec 94 0 232
spec 93 8 2987
= 0 20
refl 8
law 2990
subst 2989 8 0 232 2991
mp 2986 2988 2992
mp 158 2985 2993
mp 2680 2994 232
mp 2706 2958 2995
mp 2698 2700 2996
intro 2997
mp 2681 2691 2998
mp 2162 2674 2999
intro 3000
mp 230 2230 3001
intro 3002
intro 3003
intro 3004
gen 3005
gen 3006
gen 3007
gen 3008
intro 3009
* 390 8
+ 3011 207
* 206 8
+ 3013 111
+ 3012 3014
= 3015 0
* 208 0
+ 3017 210
+ 390 206
* 3019 8
+ 207 111
+ 3020 3021
= 3022 0
+ 70 210
* 96 8
+ 3025 3021
+ 3025 0
= 3026 3027
refl 3024
law 3029
subst 3028 210 8 232 3030
+ 64 3021
= 3022 3032
refl 3018
law 3034
subst 3033 208 20 232 3035
subst 3023 3024 217 3031 3036
* 0 207
* 0 206
+ 3039 269
+ 3038 3040
= 0 3022
+ 3038 3039
+ 3043 269
* 8 206
* 8 390
+ 3045 3046
+ 3047 0
+ 3046 0
+ 3045 3049
= 3048 3050
* 20 390
+ 3052 8
+ 3053 0
+ 3052 11
= 3054 3055
all 3056
spec 26 3038 232
spec 3057 3039 3058
spec 3051 269 3059
+ 3043 210
+ 3047 3021
= 3062 3048
+ 0 207
= 2645 3064
spec 18 111 232
spec 3065 96 3066
refl 3061
law 3068
subst 3063 210 269 3067 3069
+ 0 3021
= 3022 3071
= 3020 0
* 1778 0
+ 206 390
* 3075 8
= 3076 0
+ 214 212
+ 3013 3011
= 3079 0
+ 3038 212
+ 3045 3011
+ 3045 0
= 3082 3083
* 390 0
* 0 390
= 3085 3086
spec 66 206 232
spec 3087 0 3088
refl 3081
law 3090
subst 3084 212 3039 3089 3091
+ 0 3011
= 3079 3093
= 212 3039
spec 66 207 232
spec 3095 0 3096
refl 3078
law 3098
subst 3094 214 3038 3097 3099
subst 3080 3081 3043 3092 3100
* 3075 0
+ 212 3085
= 3102 3103
+ 390 8
* 3105 0
+ 3085 59
= 3106 3107
all 3108
spec 80 207 232
spec 3109 206 3110
spec 3104 0 3111
subst 3077 3078 3043 3101 3112
= 3020 64
+ 390 0
+ 0 390
= 3115 3116
spec 18 206 232
spec 3117 207 3118
refl 3017
law 3120
subst 3114 208 1778 3119 3121
subst 3073 3074 3043 3113 3122
subst 3072 3017 3043 3123 3035
subst 3023 3061 3044 3070 3124
subst 3023 3044 3041 3060 3125
subst 3042 3018 3041 3126 3035
+ 3039 111
+ 3038 96
+ 3128 3129
+ 3046 207
+ 3045 111
+ 3131 3132
= 3133 0
+ 3038 269
+ 3039 3135
+ 3046 3083
= 3137 3050
v n8
* 20 3139
+ 3140 11
+ 3140 0
+ 8 3142
= 3141 3143
all 3144
spec 37 3039 232
spec 3145 3038 3146
spec 3138 269 3147
+ 111 3129
+ 3039 3149
+ 207 3132
+ 3046 3151
= 3152 3049
= 3151 0
+ 3038 210
+ 3045 3021
= 3156 3083
refl 3155
law 3158
subst 3157 210 269 3067 3159
+ 207 3083
+ 3045 2645
= 3161 3162
+ 206 11
+ 206 0
+ 8 3165
= 3164 3166
all 3167
spec 37 111 232
spec 3168 3038 3169
spec 3163 96 3170
subst 3154 3155 3135 3160 3171
refl 3150
law 3173
subst 3153 3149 3135 3172 3174
+ 3131 0
+ 3046 2645
= 3176 3177
+ 3140 8
+ 3179 0
= 3180 3141
all 3181
spec 26 3039 232
spec 3182 111 3183
spec 3178 3129 3184
subst 3134 3150 3136 3175 3185
subst 3134 3136 3041 3148 3186
+ 3128 215
+ 3131 3014
= 3189 3176
+ 0 111
= 3014 3191
refl 215
law 3193
subst 3192 214 3038 3097 3194
refl 3188
law 3196
subst 3190 215 3129 3195 3197
+ 0 3014
= 3015 3199
= 3012 3064
refl 213
law 3202
subst 3201 212 3039 3089 3203
refl 216
law 3205
subst 3200 213 3128 3204 3206
subst 3016 3188 3130 3198 3207
subst 3016 3130 3041 3187 3208
subst 3016 3041 3018 3127 3209
subst 3016 3018 217 3037 3210
intro 3211
intro 3212
gen 3213
gen 3214
gen 3215
gen 3216
gen 3217
gen 3218
gen 3219
mp 227 3010 3220
intro 3221
+ 313 8
= 0 3223
= 3223 0
spec 6 0 232
= 3223 16
refl 200
law 3228
subst 3227 199 1 857 3229
subst 3225 5 0 3226 3230
subst 3224 200 0 3231 3229
subst 187 0 200 3232 232
intro 3233
gen 3234
gen 3235
gen 3236
mp 205 3222 3237
intro 3238
+ 0 54
spec 18 0 232
spec 17 54 3241
+ 8 54
= 0 3243
= 3243 0
s 2
s 833
= 3247 147
refl 3246
law 3249
subst 3248 2 0 1180 3250
addS 0 1
law 3252
subst 3245 3246 147 3251 3253
refl 3240
law 3255
subst 3244 3240 147 3254 3256
subst 607 3240 196 3242 3257
gen 3258
mp 198 3239 3259
intro 3260
= 210 0
= 254 28
subst 3263 20 0 232 2219
+ 0 96
= 210 3265
refl 188
law 3267
subst 3266 96 8 232 3268
subst 3262 228 11 3264 3269
intro 3270
intro 3271
gen 3272
gen 3273
gen 3274
gen 3275
mp 195 3261 3276
intro 3277
imp 158 83
spec 180 0 232
spec 179 8 3280
mp 3279 3281 232
mp 166 232 3282
intro 3283
dne 3284
intro 3285
gen 3286
gen 3287
mp 185 3278 3288
intro 3289
imp 2986 83
spec 169 0 232
spec 168 8 3292
imp 105 83
imp 3294 236
spec 160 8 232
spec 3295 0 3296
mp 154 3297 232
mp 158 3293 3298
refl 0
law 3300
subst 2986 0 8 232 3301
mp 88 2666 3302
mp 92 232 3303
intro 3304
mp 3291 3299 3305
intro 3306
gen 3307
gen 3308
mp 181 3290 3309
intro 3310
= 131 20
imp 3312 83
all 3313
imp 3314 83
spec 143 8 232
= 1814 20
imp 3317 83
all 3318
imp 3319 83
imp 92 1818
imp 3320 3321
s 111
+ 3323 0
= 3324 20
imp 3325 83
all 3326
imp 3327 83
= 3324 8
imp 3329 83
all 3330
imp 3331 83
imp 92 3332
imp 3328 3333
all 3334
spec 109 9 232
spec 3335 0 3336
spec 3322 8 3337
imp 187 83
imp 3339 1818
imp 105 3340
spec 169 8 232
spec 3341 0 3342
mp 92 3343 232
mp 162 3344 232
mp 166 3338 3345
mp 158 3346 232
mp 3315 3316 3347
intro 3348
dne 3349
intro 3350
intro 3351
gen 3352
gen 3353
mp 174 3311 3354
intro 3355
spec 152 0 232
mp 146 3357 232
= 3324 96
imp 3359 83
all 3360
imp 3361 83
spec 3360 0 232
+ 3323 8
= 3364 0
= 0 96
= 0 117
refl 119
law 3368
subst 3367 119 20 232 3369
refl 20
law 3371
subst 3366 20 119 3370 3372
= 3364 112
subst 2989 8 147 232 2991
+ 54 3265
+ 96 147
+ 111 9
= 0 3378
= 3378 0
+ 96 196
+ 111 941
= 3382 0
+ 54 97
+ 54 2974
= 3385 196
= 112 3191
spec 18 96 232
spec 3387 0 3388
refl 3384
law 3390
subst 3386 97 3265 3389 3391
+ 111 196
+ 54 112
= 3393 3394
+ 207 11
+ 8 2645
= 3396 3397
all 3398
spec 37 96 232
spec 3399 54 3400
spec 3395 0 3401
subst 3383 3384 3376 3392 3402
= 3378 112
refl 3377
law 3405
subst 3404 147 196 3258 3406
subst 3380 3381 3376 3403 3407
subst 3379 3377 3376 3408 3406
+ 1093 0
+ 54 111
+ 3411 8
= 3412 0
+ 3411 0
= 3414 3394
+ 941 0
+ 54 11
= 3416 3417
all 3418
spec 26 54 232
spec 3419 96 3420
spec 3415 0 3421
subst 3413 3384 3376 3392 3422
= 3364 16
= 3323 0
+ 96 54
spec 3387 54 3388
+ 111 54
= 0 3428
= 3428 0
+ 96 1
s 3431
+ 111 1
s 3433
= 3434 147
add0 96
law 3436
refl 3432
law 3438
subst 3435 3431 96 3437 3439
addS 96 1
law 3441
subst 3430 3432 1813 3440 3442
refl 3426
law 3444
subst 3429 3426 1813 3443 3445
subst 3425 3426 1093 3427 3446
refl 1814
law 3448
subst 3424 1813 1093 3447 3449
subst 3365 3410 3376 3423 3450
subst 3365 3376 3377 3409 3451
subst 3374 147 8 3375 3452
subst 3365 119 20 3373 3453
mp 3317 3363 3454
intro 3455
mp 3362 232 3456
intro 3457
gen 3458
mp 150 3358 3459
intro 3460
dne 3461
mp 3320 232 3462
intro 3463
= 96 97
subst 2986 0 1 232 3301
= 0 3431
refl 900
law 3468
subst 3467 900 20 902 3469
subst 3465 1 0 3466 3470
subst 805 28 8 232 3471
mp 40 232 3472
intro 3473
dne 3474
mp 3320 232 3475
intro 3476
mp 146 3464 3477
intro 3478
dne 3479
mp 3320 232 3480
intro 3481
gen 3482
mp 91 232 3483
intro 3484
dne 3485
intro 3486
intro 3487
gen 3488
gen 3489
mp 170 3356 3490
intro 3491
= 11 130
imp 3493 83
all 3494
imp 3495 83
imp 182 3496
all 3497
imp 160 3498
all 3499
imp 86 83
= 11 1
imp 3502 83
all 3503
imp 3504 83
imp 3501 3505
all 3506
ind 160
spec 86 0 232
mp 86 232 3509
intro 3510
dne 3511
intro 3512
gen 3513
mp 3507 3508 3514
= 28 1813
imp 3516 83
all 3517
imp 3518 83
= 11 3323
imp 3520 83
all 3521
imp 3522 83
spec 137 0 232
spec 136 20 3524
= 112 8
imp 3526 83
all 3527
imp 3528 83
imp 3529 83
= 11 111
imp 3531 83
all 3532
imp 3533 83
imp 3530 3534
spec 3535 0 232
= 3324 9
imp 3537 83
all 3538
imp 3539 83
imp 3529 3540
spec 137 20 232
spec 3541 0 3542
mp 105 3543 232
subst 3332 147 8 3375 3544
mp 3320 232 3545
intro 3546
mp 3294 3536 3547
mp 236 3525 3548
subst 3523 147 8 3375 3549
mp 3519 232 3550
intro 3551
gen 3552
mp 150 3358 3553
intro 3554
dne 3555
mp 3496 232 3556
intro 3557
= 11 1813
imp 3559 83
all 3560
imp 3561 83
spec 86 9 232
subst 3562 1 0 3466 3563
mp 3496 232 3564
intro 3565
mp 146 3558 3566
intro 3567
dne 3568
intro 3569
gen 3570
intro 3571
gen 3572
mp 3500 3515 3573
mp 161 3492 3574
intro 3575
= 147 1
imp 3577 83
= 9 147
imp 3579 83
all 3580
imp 3581 83
imp 3578 3582
imp 152 3583
all 3584
imp 1730 83
= 1 147
imp 3587 83
all 3588
imp 3589 83
imp 3586 3590
ind 152
mp 1730 232 1736
intro 3593
dne 3594
intro 3595
mp 3591 3592 3596
= 147 147
spec 3580 0 232
refl 147
law 3600
mp 3598 3599 3601
intro 3602
intro 3603
intro 3604
gen 3605
mp 3585 3597 3606
mp 153 3576 3607
intro 3608
nz 0
law 3610
+ 8 147
= 3612 833
+ 0 9
= 3614 2
= 9 1
imp 3615 3616
+ 0 130
= 3618 16
= 130 8
imp 3619 3620
all 3621
spec 49 147 232
spec 3622 1 3623
spec 3617 8 3624
+ 20 9
= 3626 0
+ 130 8
= 3628 0
= 0 900
refl 833
law 3631
subst 3630 833 8 835 3632
subst 3629 8 833 3633 232
+ 54 16
= 0 3628
+ 1121 8
= 3637 0
+ 54 21
= 3639 196
= 28 45
spec 18 8 232
spec 3641 0 3642
refl 3417
law 3644
subst 3640 11 16 3643 3645
+ 1121 0
+ 54 28
= 3647 3648
spec 3419 8 3420
spec 3649 0 3650
subst 3638 3417 3635 3646 3651
= 3628 16
spec 3641 54 3642
+ 20 54
= 0 3655
= 3655 0
s 900
= 3658 147
refl 3247
law 3660
subst 3659 833 8 835 3661
addS 8 1
law 3663
subst 3657 3247 9 3662 3664
refl 3243
law 3666
subst 3656 3243 9 3665 3667
subst 613 3243 941 3654 3668
refl 10
law 3670
subst 3653 9 941 3669 3671
subst 3629 3416 3635 3652 3672
subst 3636 10 3635 3673 3671
+ 8 196
+ 20 941
= 3676 0
+ 20 196
= 3678 3648
+ 96 11
+ 8 97
= 3680 3681
all 3682
spec 37 8 232
spec 3683 54 3684
spec 3679 0 3685
subst 3677 3417 3635 3646 3686
= 3626 28
refl 3612
law 3689
subst 3688 147 196 3258 3690
subst 3627 3675 3635 3687 3691
subst 3627 3635 10 3674 3692
subst 3627 10 833 3634 3693
mp 3613 3625 3694
mp 3577 3611 3695
mp 83 232 3696
intro 3697
gen 3698
mp 141 232 3699
intro 3700
dne 3701
intro 3702
gen 3703
mp 144 3609 3704
intro 3705
= 1814 130
imp 3707 83
all 3708
imp 3709 83
spec 3708 0 232
+ 1813 8
= 3712 147
= 0 119
refl 28
law 3715
subst 3714 28 8 232 3716
subst 2989 8 28 3717 2991
= 3712 0
s 28
s 119
= 0 3721
= 3721 0
+ 45 54
+ 244 54
= 3725 0
+ 0 1121
= 3675 3417
spec 37 0 232
spec 36 54 3729
spec 3728 20 3730
+ 0 3655
+ 8 3426
= 3733 11
= 97 3265
spec 18 20 232
spec 3735 54 3736
refl 3732
law 3738
subst 3734 3655 1121 3737 3739
= 2158 3681
spec 26 0 232
spec 25 20 3742
spec 3741 54 3743
subst 3726 3732 3727 3740 3744
subst 3726 3727 2438 3731 3745
= 0 3725
+ 45 1
s 3748
+ 244 1
s 3750
= 3751 147
add0 45
law 3753
refl 3749
law 3755
subst 3752 3748 45 3754 3756
addS 45 1
law 3758
subst 3726 3749 2312 3757 3759
refl 3724
law 3761
subst 3747 3724 2312 3760 3762
= 3721 147
spec 3735 0 3736
refl 3720
law 3766
subst 3764 28 45 3765 3767
subst 3723 2312 3724 3763 3768
subst 3723 3724 2438 3746 3769
subst 3722 3720 2438 3770 3767
+ 1093 8
= 3772 0
+ 54 119
= 3774 196
refl 3648
law 3776
subst 3775 28 45 3765 3777
= 3410 3384
spec 3419 20 3420
spec 3779 0 3780
subst 3773 3648 2438 3778 3781
= 3712 16
= 0 3426
= 3426 0
= 3432 147
refl 3658
law 3787
subst 3786 900 20 902 3788
addS 20 1
law 3790
subst 3785 3658 130 3789 3791
refl 3655
law 3793
subst 3784 3655 130 3792 3794
subst 1953 3655 1121 3737 3795
refl 131
law 3797
subst 3783 130 1121 3796 3798
subst 3719 3647 2438 3782 3799
subst 3719 2438 3720 3771 3800
subst 3713 28 8 3718 3801
mp 132 3711 3802
intro 3803
mp 3710 232 3804
intro 3805
gen 3806
mp 91 232 3807
intro 3808
dne 3809
intro 3810
gen 3811
gen 3812
mp 138 3706 3813
intro 3814
+ 207 96
+ 3816 0
= 3817 117
imp 3818 83
all 3819
imp 3820 83
+ 206 111
+ 3822 0
= 3823 3816
imp 3824 83
all 3825
imp 3826 83
+ 3816 11
= 3828 117
spec 3825 11 232
+ 3822 21
= 3831 3265
+ 207 8
= 0 207
+ 206 20
= 0 3835
refl 3833
law 3837
subst 3836 3833 111 232 3838
refl 111
law 3840
subst 3834 111 3833 3839 3841
+ 3835 0
= 3831 3843
= 0 2974
refl 97
law 3846
subst 3845 97 20 232 3847
subst 3366 20 97 3848 3372
= 3831 0
+ 8 286
+ 0 3851
+ 3833 97
+ 3835 2974
= 0 3854
= 3854 0
+ 8 207
+ 3857 3265
+ 20 206
+ 8 111
+ 3859 3860
= 3861 0
+ 0 286
+ 8 3863
spec 3683 0 3684
spec 35 286 3865
+ 207 3265
+ 8 3867
+ 206 3860
+ 20 3869
= 3870 28
= 3869 0
+ 0 3816
+ 8 3822
= 3874 11
+ 0 206
= 3165 3876
spec 18 207 232
spec 3877 96 3878
refl 3873
law 3880
subst 3875 3816 286 3879 3881
+ 390 11
+ 8 3115
= 3883 3884
all 3885
spec 37 207 232
spec 3886 0 3887
spec 3167 96 3888
subst 3872 3873 3863 3882 3889
refl 3868
law 3891
subst 3871 3867 3863 3890 3892
+ 3859 0
+ 20 3165
= 3894 3895
+ 119 0
= 3897 3680
all 3898
spec 26 8 232
spec 3899 207 3900
spec 3896 3265 3901
subst 3862 3868 3864 3893 3902
subst 3862 3864 3852 3866 3903
+ 3857 97
+ 3859 2974
= 3906 3894
refl 3905
law 3908
subst 3907 97 3265 3389 3909
+ 0 2974
= 3854 3911
spec 3877 8 3878
refl 3853
law 3914
subst 3912 3833 3857 3913 3915
subst 3856 3905 3858 3910 3916
subst 3856 3858 3852 3904 3917
subst 3855 3853 3852 3918 3915
+ 286 16
+ 2189 228
= 3921 0
+ 0 3857
+ 96 3923
+ 8 3859
+ 111 3925
= 3926 0
+ 96 3857
+ 0 3928
+ 111 3859
+ 8 3930
= 3931 11
+ 111 28
+ 20 112
= 3933 3934
spec 3399 8 3400
spec 3935 207 3936
refl 3929
law 3938
subst 3932 3928 3851 3937 3939
+ 111 11
+ 8 112
= 3941 3942
spec 3399 0 3400
spec 3943 3857 3944
subst 3927 3929 3852 3940 3945
+ 207 16
+ 96 3947
+ 206 228
+ 111 3949
= 3950 112
= 3949 0
+ 0 3833
+ 8 3835
= 3954 11
refl 3953
law 3956
subst 3955 3833 3857 3913 3957
spec 3167 8 3888
subst 3952 3953 3923 3958 3959
refl 3948
law 3961
subst 3951 3947 3923 3960 3962
+ 111 3165
= 2190 3964
+ 3833 0
= 3966 3396
all 3967
spec 26 96 232
spec 3968 207 3969
spec 3965 16 3970
subst 3922 3948 3924 3963 3971
subst 3922 3924 3852 3946 3972
+ 286 11
+ 2189 21
= 3975 2190
refl 3974
law 3977
subst 3976 11 16 3643 3978
+ 0 21
= 3831 3980
refl 3828
law 3982
subst 3981 3816 286 3879 3983
subst 3850 3974 3920 3979 3984
subst 3850 3920 3852 3973 3985
subst 3850 3852 3853 3919 3986
subst 3844 97 20 3849 3987
subst 3832 3833 111 3842 3988
mp 3829 3830 3989
intro 3990
mp 3827 232 3991
intro 3992
gen 3993
mp 100 232 3994
intro 3995
dne 3996
mp 3821 232 3997
intro 3998
gen 3999
mp 115 232 4000
intro 4001
dne 4002
intro 4003
intro 4004
gen 4005
gen 4006
gen 4007
gen 4008
mp 129 3815 4009
intro 4010
= 112 20
imp 4012 83
all 4013
imp 4014 83
= 3941 20
spec 2647 11 232
+ 207 21
= 4018 0
= 4018 16
= 0 111
= 0 2650
refl 2974
law 4023
subst 4022 2974 96 232 4024
refl 96
law 4026
subst 4021 96 2974 4025 4027
+ 0 3860
+ 2974 0
+ 2650 8
= 0 4031
= 4031 0
+ 3860 0
+ 20 207
+ 4035 8
= 4036 0
+ 8 3191
spec 35 111 3865
+ 20 3833
= 4040 28
spec 3065 0 3066
refl 3942
law 4043
subst 4041 112 3191 4042 4044
+ 4035 0
+ 20 2645
= 4046 4047
spec 3899 111 3900
spec 4048 0 4049
subst 4037 3942 4038 4045 4050
subst 4037 4038 4029 4039 4051
= 4031 16
spec 3065 8 3066
refl 4030
law 4055
subst 4053 2974 3860 4054 4056
subst 4033 4034 4029 4052 4057
subst 4032 4030 4029 4058 4056
+ 111 16
+ 207 228
= 4061 0
+ 8 2650
= 4063 11
refl 3911
law 4065
subst 4064 2974 3860 4054 4066
spec 3168 0 3169
spec 3398 8 4068
subst 4062 3911 4029 4067 4069
= 4018 2645
refl 3941
law 4072
subst 4071 11 16 3643 4073
subst 4019 4060 4029 4070 4074
subst 4019 4029 4030 4059 4075
subst 4020 2974 96 4028 4076
subst 4019 97 20 3849 4077
mp 4016 4017 4078
intro 4079
mp 2649 232 4080
intro 4081
gen 4082
mp 100 232 4083
intro 4084
dne 4085
mp 4015 232 4086
intro 4087
gen 4088
mp 100 232 4089
intro 4090
dne 4091
intro 4092
intro 4093
gen 4094
gen 4095
gen 4096
mp 110 4011 4097
intro 4098
= 833 0
spec 90 1 232
= 900 0
subst 4102 8 0 232 835
mp 4100 4101 4103
intro 4104
intro 4105
gen 4106
gen 4107
mp 95 4099 4108
intro 4109
spec 84 0 232
mp 6 4111 3226
intro 4112
gen 4113
mp 87 4110 4114
intro 4115
* 188 8
= 4117 0
* 0 21
* 8 188
= 4120 0
* 0 20
+ 4122 64
* 8 96
* 8 20
+ 4124 4125
= 4126 0
+ 70 64
+ 3025 4125
= 4129 3027
spec 66 0 232
spec 65 8 4131
refl 4128
law 4133
subst 4130 64 59 4132 4134
+ 0 4125
= 4126 4136
spec 65 20 4131
refl 4123
law 4139
subst 4137 4122 70 4138 4140
subst 4127 4128 77 4135 4141
* 8 97
+ 4124 59
= 4143 4144
spec 74 0 232
spec 73 20 4146
spec 4145 8 4147
subst 4121 4123 77 4142 4148
* 188 0
* 0 188
= 4150 4151
spec 66 21 232
spec 4152 0 4153
subst 4118 4119 77 4149 4154
gen 4155
gen 4156
gen 4157
mp 81 4116 4158
intro 4159
* 20 3612
* 20 147
+ 69 4162
= 4161 4163
imp 72 4164
all 4165
* 8 2
* 8 1
+ 59 4168
= 4167 4169
ind 72
* 20 833
= 4172 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4176 4177
* 20 1
= 0 4179
mul0 8
law 4181
refl 4168
law 4183
subst 4180 4168 1 4182 4184
refl 4175
law 4186
subst 4178 1 4168 4185 4187
= 0 4176
add0 59
law 4190
subst 4189 4175 59 4191 4187
subst 4174 4175 4169 4188 4192
= 4172 70
refl 4167
law 4195
subst 4194 2 0 1180 4196
subst 4173 59 4169 4193 4197
mp 4170 4171 4198
* 96 3626
= 4200 0
* 20 12
s 21
* 96 4203
= 4204 0
+ 68 20
* 96 21
+ 4207 96
= 4208 0
+ 71 20
* 96 20
+ 4211 3025
+ 4212 96
= 4213 0
+ 70 20
+ 69 4215
+ 3025 96
+ 4211 4217
+ 4211 0
= 4218 4219
* 96 9
= 0 4221
mulS 20 0
law 4223
refl 4162
law 4225
subst 4222 4162 4215 4224 4226
refl 4216
law 4228
subst 4220 4215 4162 4227 4229
+ 4212 0
+ 4211 3027
= 4231 4232
* 111 96
+ 4234 8
+ 4235 0
+ 4234 11
= 4236 4237
all 4238
spec 26 69 232
spec 4239 70 4240
spec 4233 20 4241
subst 4214 4216 4163 4230 4242
= 4208 3265
refl 4206
law 4245
subst 4244 68 71 232 4246
subst 4209 4210 4163 4243 4247
mulS 20 11
law 4249
subst 4205 4206 4163 4248 4250
* 96 0
= 4200 4252
addS 8 0
law 4254
refl 4161
law 4256
subst 4253 3612 12 4255 4257
subst 4201 4202 4163 4251 4258
intro 4259
gen 4260
mp 4166 4199 4261
gen 4262
gen 4263
mp 75 4160 4264
intro 4265
* 8 147
* 147 8
= 4267 4268
imp 65 4269
all 4270
* 0 1
= 4272 51
ind 65
= 4168 0
= 0 324
refl 51
law 4277
subst 4276 51 1 879 4278
mul0 0
law 4280
subst 4275 1 51 4279 4281
mp 4273 4274 4282
* 20 9
= 4284 0
+ 59 8
+ 69 20
= 4287 0
+ 64 8
* 9 20
= 0 4290
spec 62 0 232
spec 61 8 4292
refl 4268
law 4294
subst 4291 4268 4289 4293 4295
= 4287 45
refl 4286
law 4298
subst 4297 59 64 232 4299
subst 4288 4289 4268 4296 4300
mulS 8 0
law 4302
subst 4285 4286 4268 4301 4303
intro 4304
gen 4305
mp 4271 4283 4306
gen 4307
mp 67 4266 4308
intro 4309
* 9 147
+ 4267 147
= 4311 4312
imp 61 4313
all 4314
* 147 1
+ 4272 1
= 4316 4317
ind 61
* 9 1
= 4320 0
+ 4168 1
= 0 4322
add0 4272
law 4324
refl 4317
law 4326
subst 4323 4317 4272 4325 4327
= 0 4168
refl 4272
law 4330
subst 4329 4272 1 4281 4331
subst 1349 4272 4317 4328 4332
mul0 147
law 4334
subst 4321 1 4317 4333 4335
mp 4318 4319 4336
* 130 9
= 4338 0
+ 58 9
* 130 8
+ 4341 130
= 4342 0
+ 60 9
+ 69 8
+ 4345 130
= 4346 0
+ 60 8
s 4348
+ 4345 20
s 4350
= 4351 0
+ 4286 0
s 4353
+ 4287 8
s 4355
= 4356 0
+ 4286 147
+ 4287 9
= 4359 3614
= 0 4284
refl 4267
law 4362
subst 4361 4267 4286 4303 4363
refl 4358
law 4365
subst 4360 4286 4267 4364 4366
= 0 4359
addS 4286 0
law 4369
subst 4368 4358 4354 4370 4366
subst 4357 4358 4312 4367 4371
= 4351 147
+ 4345 0
+ 4177 8
= 4374 4375
+ 4211 8
+ 4377 0
+ 4219 8
= 4378 4379
all 4380
spec 32 59 232
spec 4381 0 4382
spec 4376 8 4383
refl 4349
law 4385
subst 4373 4348 4353 4384 4386
subst 4352 4354 4312 4372 4387
addS 60 8
law 4389
subst 4347 4349 4312 4388 4390
= 4342 3618
refl 4340
law 4393
subst 4392 58 60 232 4394
subst 4343 4344 4312 4391 4395
mulS 9 0
law 4397
subst 4339 4340 4312 4396 4398
intro 4399
gen 4400
mp 4315 4337 4401
gen 4402
mp 63 4310 4403
intro 4404
* 54 147
= 4406 147
imp 56 4407
all 4408
* 54 1
= 4410 1
ind 56
mul0 54
law 4413
mp 4411 4412 4414
* 54 9
= 4416 0
+ 55 54
+ 311 54
= 4419 0
+ 55 1
s 4421
+ 311 1
s 4423
= 4424 0
s 55
s 311
= 4427 147
refl 4426
law 4429
subst 4428 55 0 232 4430
= 4424 147
add0 55
law 4433
refl 4422
law 4435
subst 4432 4421 55 4434 4436
subst 4425 4426 147 4431 4437
addS 55 1
law 4439
subst 4420 4422 147 4438 4440
mulS 54 0
law 4442
subst 4417 4418 147 4441 4443
intro 4444
gen 4445
mp 4409 4415 4446
mp 57 4405 4447
intro 4448
* 1 147
= 4450 1
imp 52 4451
all 4452
* 1 1
= 4454 1
ind 52
mul0 1
law 4457
mp 4455 4456 4458
* 1 9
= 4460 0
+ 324 1
= 4462 0
add0 51
law 4464
subst 4463 51 1 232 4465
mulS 1 0
law 4467
subst 4461 556 1 4466 4468
intro 4469
gen 4470
mp 4453 4459 4471
mp 53 4449 4472
intro 4473
= 97 28
= 96 20
imp 4475 4476
= 112 11
imp 4478 815
all 4479
spec 43 20 232
spec 4480 8 4481
spec 4477 0 4482
= 119 0
spec 17 8 3241
subst 1618 16 11 4485 232
subst 4484 45 11 4486 3765
mp 39 4483 4487
intro 4488
gen 4489
gen 4490
gen 4491
mp 50 4474 4492
intro 4493
+ 20 147
= 4495 3612
imp 4496 40
imp 41 4497
all 4498
= 833 2
imp 4500 88
ind 41
subst 4102 2 0 1180 232
subst 187 833 0 4503 3633
intro 4504
mp 4501 4502 4505
= 3720 12
inj 28 11
law 4508
+ 96 9
= 4510 0
subst 4511 3612 12 4255 232
= 0 4510
addS 20 0
law 4514
refl 4495
law 4516
subst 4513 4495 3720 4515 4517
subst 3723 4495 12 4512 4518
mp 4507 4509 4519
mp 39 232 4520
intro 4521
intro 4522
gen 4523
mp 4499 4506 4524
gen 4525
gen 4526
mp 44 4494 4527
intro 4528
+ 96 21
= 4530 0
+ 188 8
= 4532 0
+ 20 97
= 1747 4534
spec 3899 20 3900
spec 4535 0 4536
= 4532 16
spec 3735 8 3736
refl 22
law 4540
subst 4538 21 228 4539 4541
subst 4533 1830 34 4537 4542
= 0 4532
+ 96 28
= 2973 4545
= 4030 3941
all 4547
spec 26 20 232
spec 4548 8 4549
spec 4546 0 4550
subst 4544 22 23 4551 4541
subst 4531 22 34 4543 4552
gen 4553
gen 4554
gen 4555
mp 38 4529 4556
intro 4557
+ 20 16
+ 119 20
= 0 4560
spec 4548 0 4549
spec 3898 8 4562
refl 29
law 4564
subst 4561 29 4559 4563 4565
= 4530 97
refl 23
law 4568
subst 4567 11 16 3643 4569
subst 4531 4559 29 4566 4570
subst 4533 23 29 4571 4551
gen 4572
gen 4573
gen 4574
mp 33 4558 4575
intro 4576
+ 21 147
+ 20 3612
= 4578 4579
imp 24 4580
all 4581
+ 11 1
+ 8 2
= 4583 4584
ind 24
+ 21 1
= 4587 0
= 21 28
= 0 833
refl 2
law 4591
subst 4590 2 0 1180 4592
refl 11
law 4594
subst 4589 0 2 4593 4595
add0 11
law 4597
subst 4588 11 4584 4596 4598
mp 4585 4586 4599
+ 188 9
= 4601 0
s 22
s 4532
= 4604 0
s 23
s 4530
= 4607 0
+ 20 12
+ 96 4203
= 4610 97
= 0 3626
subst 4612 3612 12 4255 3690
refl 4609
law 4614
subst 4611 12 3612 4613 4615
= 0 4610
addS 20 11
law 4618
subst 4617 4609 4606 4619 4615
subst 4608 4609 4579 4616 4620
= 4604 147
refl 4603
law 4623
subst 4622 22 23 232 4624
subst 4605 4606 4579 4621 4625
addS 21 0
law 4627
subst 4602 4603 4579 4626 4628
intro 4629
gen 4630
mp 4582 4600 4631
gen 4632
gen 4633
mp 27 4577 4634
intro 4635
+ 147 8
= 3612 4637
imp 17 4638
all 4639
= 2 5
ind 17
= 0 827
refl 5
law 4644
subst 4643 5 0 3226 4645
subst 4100 0 5 4646 1180
mp 4641 4642 4647
= 4203 0
s 16
+ 9 20
= 0 4651
spec 14 0 232
spec 13 8 4653
refl 4637
law 4655
subst 4652 4637 4650 4654 4656
= 4203 147
refl 12
law 4659
subst 4658 11 16 232 4660
subst 4649 4650 4637 4657 4661
subst 3627 12 4637 4662 4255
intro 4663
gen 4664
mp 4640 4648 4665
gen 4666
mp 19 4636 4667
intro 4668
+ 9 147
s 3612
= 4670 4671
imp 13 4672
all 4673
+ 147 1
= 4675 3246
ind 13
+ 9 1
= 4678 0
subst 3579 0 2 4593 3601
add0 147
law 4681
subst 4679 147 3246 4680 4682
mp 4676 4677 4683
+ 130 9
= 4685 0
s 10
s 3628
= 4688 0
s 12
s 4203
= 4691 147
refl 4690
law 4693
subst 4692 12 3612 4613 4694
= 4688 147
refl 4687
law 4697
subst 4696 10 12 232 4698
subst 4689 4690 4671 4695 4699
addS 9 0
law 4701
subst 4686 4687 4671 4700 4702
intro 4703
gen 4704
mp 4674 4684 4705
gen 4706
mp 15 4669 4707
intro 4708
+ 1 147
= 4710 147
imp 6 4711
all 4712
ind 6
mp 555 4714 841
+ 1 9
= 4716 0
s 5
s 827
= 4719 147
refl 4718
law 4721
subst 4720 5 0 232 4722
addS 1 0
law 4724
subst 4717 4718 147 4723 4725
intro 4726
gen 4727
mp 4713 4715 4728
mp 7 4709 4729
intro 4730
gen 1180
mp 4 4731 4732"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((((n2 + n1) = (n3 + n1)) → (n2 = n3)) → (((n2 = n3) → ((n2 + n1) = (n3 + n1))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((((n2 + n1) = (n3 + n1)) → (n2 = n3)) ∧ ((n2 = n3) → ((n2 + n1) = (n3 + n1)))))))))) :=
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
