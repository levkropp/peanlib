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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
z
s 11
+ 10 12
= 13 0
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
= 10 0
imp 20 21
imp 22 6
imp 15 23
imp 24 6
v n1
v n3
= 26 27
imp 9 28
s 27
= 26 30
imp 20 31
imp 32 6
imp 29 33
imp 34 6
+ 30 2
= 36 10
imp 37 6
all 38
imp 39 6
= 2 10
imp 40 41
+ 10 2
= 43 27
imp 44 6
all 45
imp 46 6
s 10
= 2 48
imp 47 49
imp 50 6
imp 42 51
imp 52 6
= 2 0
imp 53 54
imp 35 55
imp 25 56
all 57
all 58
all 59
all 60
all 61"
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
s 111
+ 228 0
= 229 207
imp 230 83
all 231
imp 232 83
+ 20 54
= 234 111
imp 233 235
+ 207 0
= 237 111
imp 238 83
all 239
imp 240 83
= 20 111
imp 241 242
= 8 96
imp 233 244
s 96
= 8 246
imp 241 247
+ 246 0
= 249 20
imp 250 83
all 251
imp 252 83
= 0 20
imp 253 254
= 28 96
imp 256 83
all 257
imp 258 83
= 0 130
imp 259 260
imp 233 83
= 0 111
hyp
= 96 207
= 0 96
= 0 207
imp 266 267
imp 265 268
= 8 206
= 0 8
= 0 206
imp 271 272
imp 270 273
all 274
= 8 20
imp 271 254
imp 276 277
all 278
all 279
= 11 96
imp 281 83
all 282
imp 283 83
spec 173 0 264
spec 172 20 285
= 249 8
imp 287 83
all 288
imp 289 83
imp 290 83
= 229 8
imp 292 83
all 293
imp 294 83
imp 295 83
= 11 111
imp 297 83
all 298
imp 299 83
imp 296 300
spec 184 20 264
spec 301 0 302
+ 188 8
s 304
+ 305 0
= 306 304
imp 307 83
all 308
imp 309 83
spec 143 22 264
+ 21 246
+ 312 0
= 313 304
imp 314 83
all 315
imp 316 83
= 306 312
imp 318 83
all 319
imp 320 83
+ 210 20
s 322
+ 323 0
+ 188 228
= 324 325
imp 326 83
all 327
imp 328 83
+ 325 0
= 330 8
imp 331 83
all 332
imp 333 83
= 324 8
imp 335 83
all 336
imp 337 83
imp 334 338
imp 329 339
+ 207 111
+ 341 96
s 342
+ 343 0
= 344 20
imp 345 83
all 346
imp 347 83
= 344 8
imp 349 83
all 350
imp 351 83
imp 92 352
imp 348 353
all 354
+ 11 130
s 22
spec 109 357 264
spec 355 356 358
spec 340 22 359
+ 357 1
= 361 356
spec 319 1 264
+ 305 1
= 364 0
* 54 8
* 54 20
+ 367 54
+ 366 368
+ 55 369
= 0 312
= 312 0
+ 199 1
+ 366 373
+ 55 374
* 1 8
+ 376 368
+ 51 377
+ 375 378
+ 374 377
= 380 369
+ 54 1
= 382 54
* 1 96
+ 384 1
+ 367 385
* 54 96
+ 387 54
+ 199 388
+ 386 389
+ 367 388
= 390 391
+ 55 386
+ 51 389
+ 393 394
+ 55 391
= 395 396
imp 392 397
imp 383 398
* 1 111
+ 400 1
+ 387 401
* 54 111
+ 403 54
+ 384 404
+ 402 405
= 406 8
+ 55 402
+ 51 405
+ 408 409
+ 55 8
= 410 411
imp 407 412
imp 383 413
all 414
= 382 20
* 1 207
+ 417 1
+ 403 418
* 54 207
+ 420 54
+ 400 421
+ 419 422
= 423 8
+ 55 419
+ 51 422
+ 425 426
= 427 217
imp 424 428
imp 416 429
all 430
all 431
* 1 206
+ 433 1
+ 420 434
+ 435 96
= 436 8
+ 55 435
+ 51 96
+ 438 439
= 440 217
imp 437 441
imp 416 442
all 443
all 444
all 445
+ 55 111
+ 447 439
= 448 217
imp 211 449
imp 416 450
all 451
all 452
all 453
all 454
+ 54 207
= 456 20
+ 447 215
= 458 217
imp 211 459
imp 457 460
all 461
all 462
all 463
all 464
all 465
spec 226 54 264
spec 466 1 467
spec 455 374 468
spec 446 377 469
spec 432 54 470
spec 415 369 471
spec 399 0 472
spec 3 54 264
mp 383 473 474
+ 373 368
= 476 368
+ 385 388
= 478 388
+ 55 385
+ 51 388
+ 480 481
+ 55 388
= 482 483
imp 479 484
imp 383 485
+ 401 404
= 487 8
+ 55 401
+ 51 404
+ 489 490
= 491 411
imp 488 492
imp 383 493
all 494
+ 418 421
= 496 8
+ 55 418
+ 51 421
+ 498 499
= 500 217
imp 497 501
imp 416 502
all 503
all 504
+ 434 96
= 506 8
+ 55 434
+ 508 439
= 509 217
imp 507 510
imp 416 511
all 512
all 513
all 514
spec 455 373 468
spec 515 368 516
spec 505 54 517
spec 495 368 518
spec 486 8 519
mp 383 520 474
+ 1 54
= 522 54
+ 51 1
+ 55 54
+ 524 525
= 526 525
imp 523 527
imp 523 528
= 522 8
= 526 411
imp 530 531
imp 523 532
all 533
= 522 20
= 526 217
imp 530 536
imp 535 537
all 538
all 539
+ 1 96
= 541 8
+ 55 96
+ 524 543
= 544 217
imp 542 545
imp 535 546
all 547
all 548
all 549
+ 51 111
+ 551 543
= 552 217
imp 211 553
imp 535 554
all 555
all 556
all 557
all 558
+ 1 207
= 560 20
+ 551 215
= 562 217
imp 211 563
imp 561 564
all 565
all 566
all 567
all 568
all 569
spec 226 1 264
spec 570 54 571
spec 559 1 572
spec 550 54 573
spec 540 54 574
spec 534 54 575
spec 529 20 576
spec 6 54 264
mp 523 577 578
mp 523 579 578
mp 477 521 580
mp 381 475 581
= 130 378
= 11 375
+ 366 386
= 21 585
= 246 0
+ 585 0
= 312 588
imp 587 589
imp 586 590
= 188 8
= 228 0
= 325 11
imp 593 594
imp 592 595
all 596
= 322 11
imp 187 598
imp 211 599
all 600
all 601
spec 194 11 264
spec 602 130 603
spec 597 375 604
spec 591 378 605
= 21 0
+ 51 374
+ 376 373
+ 55 609
+ 608 610
+ 374 609
= 612 374
+ 199 385
+ 386 614
= 615 386
+ 51 386
+ 55 614
+ 617 618
= 619 393
imp 616 620
imp 523 621
+ 384 401
+ 402 623
= 624 8
+ 51 402
+ 55 623
+ 626 627
= 628 411
imp 625 629
imp 523 630
all 631
+ 400 418
+ 419 633
= 634 8
+ 51 419
+ 55 633
+ 636 637
= 638 217
imp 635 639
imp 535 640
all 641
all 642
+ 51 435
+ 644 543
= 645 217
imp 437 646
imp 535 647
all 648
all 649
all 650
spec 559 374 572
spec 651 609 652
spec 643 54 653
spec 632 374 654
spec 622 0 655
mp 523 656 578
+ 373 373
= 658 373
+ 385 385
= 660 385
+ 51 385
+ 480 662
= 663 480
imp 661 664
imp 383 665
+ 401 401
= 667 8
+ 51 401
+ 489 669
= 670 411
imp 668 671
imp 383 672
all 673
+ 418 418
= 675 8
+ 51 418
+ 498 677
= 678 217
imp 676 679
imp 416 680
all 681
all 682
spec 515 373 516
spec 683 54 684
spec 674 373 685
spec 666 8 686
mp 383 687 474
+ 1 1
= 689 1
+ 524 524
= 691 524
imp 690 692
imp 690 693
= 689 8
+ 51 8
= 691 696
imp 695 697
imp 690 698
all 699
= 689 20
= 691 217
imp 695 702
imp 701 703
all 704
all 705
+ 524 439
= 707 217
imp 542 708
imp 701 709
all 710
all 711
all 712
+ 551 439
= 714 217
imp 211 715
imp 701 716
all 717
all 718
all 719
all 720
spec 570 1 571
spec 721 1 722
spec 713 1 723
spec 706 1 724
spec 700 1 725
spec 694 20 726
spec 3 1 264
mp 690 727 728
mp 690 729 728
mp 659 688 730
mp 613 657 731
= 0 610
= 8 608
+ 376 386
= 20 735
+ 735 0
= 21 737
imp 88 738
imp 736 739
= 111 8
= 117 11
imp 187 742
imp 741 743
all 744
all 745
spec 194 8 264
spec 746 0 747
spec 192 608 748
spec 740 610 749
= 0 735
= 735 0
+ 1 8
spec 6 8 264
+ 1 374
+ 1 386
= 756 5
= 386 0
+ 8 1
add0 8
law 760
+ 8 373
+ 20 385
= 763 28
= 385 0
add0 1
law 766
= 385 2
spec 52 20 264
refl 373
law 770
subst 768 199 1 769 771
subst 765 689 1 767 772
refl 762
law 774
subst 764 373 1 773 775
+ 0 385
= 386 777
spec 56 8 264
refl 374
law 780
subst 778 366 8 779 781
subst 758 762 759 776 782
subst 758 759 8 761 783
refl 755
law 785
subst 757 374 8 784 786
+ 0 386
= 735 788
spec 52 0 264
refl 608
law 791
subst 789 51 1 790 792
subst 752 755 753 787 793
subst 752 753 8 754 794
subst 751 608 8 795 792
mp 734 750 796
+ 366 614
= 0 798
= 798 0
add0 0
law 801
+ 0 609
+ 8 614
= 804 11
= 614 0
+ 1 373
+ 1 385
= 808 5
refl 807
law 810
subst 809 373 1 773 811
= 614 777
spec 52 8 264
refl 609
law 815
subst 813 376 1 814 816
subst 806 807 689 812 817
subst 806 689 1 767 818
refl 803
law 820
subst 805 609 1 819 821
+ 0 614
= 798 823
spec 56 0 264
refl 610
law 826
subst 824 55 0 825 827
subst 800 803 2 822 828
subst 800 2 0 802 829
subst 799 610 0 830 827
mp 733 797 831
subst 607 611 375 732 832
mp 584 606 833
+ 54 20
+ 54 96
= 836 0
+ 199 54
+ 376 838
+ 51 839
+ 367 1
+ 376 841
+ 51 842
+ 840 843
+ 839 842
= 845 377
+ 384 54
+ 199 847
+ 387 1
+ 199 849
+ 848 850
= 851 389
+ 51 848
+ 51 850
+ 853 854
= 855 394
imp 852 856
imp 690 857
+ 400 54
+ 384 859
+ 403 1
+ 384 861
+ 860 862
= 863 8
+ 51 860
+ 51 862
+ 865 866
= 867 696
imp 864 868
imp 690 869
all 870
+ 417 54
+ 400 872
+ 420 1
+ 400 874
+ 873 875
= 876 8
+ 51 873
+ 51 875
+ 878 879
= 880 217
imp 877 881
imp 701 882
all 883
all 884
+ 433 54
+ 417 886
+ 887 96
= 888 8
+ 51 887
+ 890 439
= 891 217
imp 889 892
imp 701 893
all 894
all 895
all 896
spec 721 839 722
spec 897 842 898
spec 885 1 899
spec 871 377 900
spec 858 0 901
mp 690 902 728
+ 838 841
= 904 368
+ 847 849
= 906 388
+ 51 847
+ 51 849
+ 908 909
= 910 481
imp 907 911
imp 690 912
+ 859 861
= 914 8
+ 51 859
+ 51 861
+ 916 917
= 918 696
imp 915 919
imp 690 920
all 921
+ 872 874
= 923 8
+ 51 872
+ 51 874
+ 925 926
= 927 217
imp 924 928
imp 701 929
all 930
all 931
+ 886 96
= 933 8
+ 51 886
+ 935 439
= 936 217
imp 934 937
imp 701 938
all 939
all 940
all 941
spec 721 838 722
spec 942 841 943
spec 932 1 944
spec 922 368 945
spec 913 8 946
mp 690 947 728
+ 51 54
+ 55 1
+ 949 950
= 951 525
imp 383 952
imp 523 953
= 382 8
= 951 411
imp 955 956
imp 523 957
all 958
= 951 217
imp 955 960
imp 535 961
all 962
all 963
= 836 8
+ 949 543
= 966 217
imp 965 967
imp 535 968
all 969
all 970
all 971
spec 559 54 572
spec 972 1 973
spec 964 54 974
spec 959 54 975
spec 954 20 976
mp 523 977 578
mp 383 978 474
mp 905 948 979
mp 846 903 980
= 20 843
= 54 840
+ 376 848
= 54 984
= 96 0
+ 984 0
= 836 987
imp 986 988
imp 985 989
= 54 8
= 111 0
+ 54 111
= 993 11
imp 992 994
imp 991 995
all 996
= 835 11
imp 187 998
imp 991 999
all 1000
all 1001
spec 194 54 264
spec 1002 20 1003
spec 997 840 1004
spec 990 843 1005
= 54 839
= 54 0
+ 376 0
= 54 1009
imp 1008 1010
spec 204 0 264
spec 203 54 1012
spec 1011 839 1013
= 54 838
= 54 200
imp 1008 1016
+ 384 0
= 8 1018
imp 88 1019
all 1020
spec 204 8 264
spec 1021 54 1022
spec 1017 838 1023
= 54 54
= 54 1018
imp 1008 1026
+ 400 0
= 8 1028
imp 88 1029
all 1030
spec 204 20 264
spec 1031 54 1032
spec 1027 54 1033
refl 54
law 1035
mp 1025 1034 1036
mp 1015 1024 1037
mp 1007 1014 1038
mp 983 1006 1039
+ 376 850
= 0 1041
= 1041 0
+ 1 20
spec 6 20 264
+ 1 842
+ 1 850
= 1047 5
= 850 0
+ 1 841
+ 1 849
= 1051 5
= 849 0
+ 20 1
add0 20
law 1055
= 849 2
spec 56 20 264
refl 841
law 1059
subst 1057 367 20 1058 1060
subst 1053 1054 20 1056 1061
refl 1050
law 1063
subst 1052 841 20 1062 1064
+ 0 849
= 850 1066
refl 842
law 1068
subst 1067 376 1 814 1069
subst 1049 1050 1044 1065 1070
subst 1049 1044 20 1045 1071
refl 1046
law 1073
subst 1048 842 20 1072 1074
+ 0 850
= 1041 1076
refl 843
law 1078
subst 1077 51 1 790 1079
subst 1043 1046 1044 1075 1080
subst 1043 1044 20 1045 1081
subst 1042 843 20 1082 1079
mp 982 1040 1083
subst 837 844 378 981 1084
spec 197 20 264
subst 587 835 378 1085 1086
mp 583 834 1087
subst 372 379 370 582 1088
refl 356
law 1090
subst 371 356 370 1089 1091
+ 51 609
+ 370 1093
+ 369 609
= 1095 369
+ 391 614
= 1097 391
+ 51 614
+ 396 1099
= 1100 396
imp 1098 1101
imp 383 1102
+ 387 404
+ 1104 623
= 1105 8
+ 55 1104
+ 51 623
+ 1107 1108
= 1109 411
imp 1106 1110
imp 383 1111
all 1112
+ 403 421
+ 1114 633
= 1115 8
+ 55 1114
+ 51 633
+ 1117 1118
= 1119 217
imp 1116 1120
imp 416 1121
all 1122
all 1123
* 54 206
+ 1125 54
+ 420 1126
+ 1127 96
= 1128 8
+ 55 1127
+ 1130 439
= 1131 217
imp 1129 1132
imp 416 1133
all 1134
all 1135
all 1136
spec 455 369 468
spec 1137 609 1138
spec 1124 54 1139
spec 1113 369 1140
spec 1103 0 1141
mp 383 1142 474
+ 368 373
= 1144 368
+ 388 385
= 1146 388
+ 483 662
= 1148 483
imp 1147 1149
imp 383 1150
+ 404 401
= 1152 8
+ 55 404
+ 1154 669
= 1155 411
imp 1153 1156
imp 383 1157
all 1158
+ 421 418
= 1160 8
+ 55 421
+ 1162 677
= 1163 217
imp 1161 1164
imp 416 1165
all 1166
all 1167
+ 1126 96
= 1169 8
+ 55 1126
+ 1171 439
= 1172 217
imp 1170 1173
imp 416 1174
all 1175
all 1176
all 1177
spec 455 368 468
spec 1178 373 1179
spec 1168 54 1180
spec 1159 368 1181
spec 1151 8 1182
mp 383 1183 474
+ 525 524
= 1185 525
imp 383 1186
imp 383 1187
= 1185 411
imp 955 1189
imp 383 1190
all 1191
= 1185 217
imp 955 1193
imp 416 1194
all 1195
all 1196
+ 525 439
= 1198 217
imp 965 1199
imp 416 1200
all 1201
all 1202
all 1203
spec 455 54 468
spec 1204 1 1205
spec 1197 54 1206
spec 1192 54 1207
spec 1188 20 1208
mp 383 1209 474
mp 383 1210 474
mp 1145 1184 1211
mp 1096 1143 1212
= 1 1093
= 357 370
+ 366 391
= 305 1216
= 1 0
+ 1216 0
= 364 1219
imp 1218 1220
imp 1217 1221
= 323 8
+ 323 1
= 1224 11
imp 1218 1225
imp 1223 1226
all 1227
= 343 8
+ 343 20
= 1230 11
imp 187 1231
imp 1229 1232
all 1233
all 1234
spec 194 357 264
spec 1235 1 1236
spec 1228 370 1237
spec 1222 1093 1238
= 305 0
+ 54 22
+ 54 304
= 1242 0
+ 366 841
+ 55 1244
+ 840 1245
+ 839 1244
= 1247 369
+ 367 849
+ 848 1249
= 1250 391
+ 55 1249
+ 853 1252
= 1253 396
imp 1251 1254
imp 523 1255
+ 387 861
+ 860 1257
= 1258 8
+ 55 1257
+ 865 1260
= 1261 411
imp 1259 1262
imp 523 1263
all 1264
+ 403 874
+ 873 1266
= 1267 8
+ 55 1266
+ 878 1269
= 1270 217
imp 1268 1271
imp 535 1272
all 1273
all 1274
+ 890 543
= 1276 217
imp 889 1277
imp 535 1278
all 1279
all 1280
all 1281
spec 559 839 572
spec 1282 1244 1283
spec 1275 54 1284
spec 1265 369 1285
spec 1256 0 1286
mp 523 1287 578
+ 55 849
+ 908 1289
= 1290 483
imp 907 1291
imp 523 1292
+ 55 861
+ 916 1294
= 1295 411
imp 915 1296
imp 523 1297
all 1298
+ 55 874
+ 925 1300
= 1301 217
imp 924 1302
imp 535 1303
all 1304
all 1305
+ 935 543
= 1307 217
imp 934 1308
imp 535 1309
all 1310
all 1311
all 1312
spec 559 838 572
spec 1313 841 1314
spec 1306 54 1315
spec 1299 368 1316
spec 1293 8 1317
mp 523 1318 578
mp 905 1319 979
mp 1248 1288 1320
= 22 1245
= 304 0
= 1242 987
imp 1323 1324
imp 985 1325
= 322 0
+ 54 322
= 1328 11
imp 1327 1329
imp 991 1330
all 1331
spec 1002 22 1003
spec 1332 840 1333
spec 1326 1245 1334
mp 983 1335 1039
+ 51 1244
+ 1337 610
+ 1244 609
= 1339 1244
+ 1249 614
= 1341 1249
+ 51 1249
+ 1343 618
= 1344 1252
imp 1342 1345
imp 523 1346
+ 1257 623
= 1348 8
+ 51 1257
+ 1350 627
= 1351 411
imp 1349 1352
imp 523 1353
all 1354
+ 1266 633
= 1356 8
+ 51 1266
+ 1358 637
= 1359 217
imp 1357 1360
imp 535 1361
all 1362
all 1363
+ 1125 1
+ 420 1365
+ 1366 96
= 1367 8
+ 51 1366
+ 1369 543
= 1370 217
imp 1368 1371
imp 535 1372
all 1373
all 1374
all 1375
spec 559 1244 572
spec 1376 609 1377
spec 1364 54 1378
spec 1355 1244 1379
spec 1347 0 1380
mp 523 1381 578
+ 841 373
= 1383 841
+ 849 385
= 1385 849
+ 1289 662
= 1387 1289
imp 1386 1388
imp 383 1389
+ 861 401
= 1391 8
+ 1294 669
= 1393 411
imp 1392 1394
imp 383 1395
all 1396
+ 874 418
= 1398 8
+ 1300 677
= 1400 217
imp 1399 1401
imp 416 1402
all 1403
all 1404
+ 1365 96
= 1406 8
+ 55 1365
+ 1408 439
= 1409 217
imp 1407 1410
imp 416 1411
all 1412
all 1413
all 1414
spec 455 841 468
spec 1415 373 1416
spec 1405 54 1417
spec 1397 841 1418
spec 1390 8 1419
mp 383 1420 474
+ 950 524
= 1422 950
imp 690 1423
imp 383 1424
= 1422 411
imp 695 1426
imp 383 1427
all 1428
= 1422 217
imp 695 1430
imp 416 1431
all 1432
all 1433
+ 950 439
= 1435 217
imp 542 1436
imp 416 1437
all 1438
all 1439
all 1440
spec 455 1 468
spec 1441 1 1442
spec 1434 54 1443
spec 1429 1 1444
spec 1425 20 1445
mp 383 1446 474
mp 690 1447 728
mp 1384 1421 1448
mp 1340 1382 1449
= 21 1337
+ 376 1249
= 188 1452
+ 1452 0
= 304 1454
imp 88 1455
imp 1453 1456
= 341 8
+ 341 20
= 1459 11
imp 187 1460
imp 1458 1461
all 1462
all 1463
spec 194 21 264
spec 1464 0 1465
spec 601 1337 1466
spec 1457 610 1467
= 188 0
+ 843 608
+ 842 374
= 1471 1244
+ 850 386
= 1473 1249
+ 854 617
= 1475 1343
imp 1474 1476
imp 690 1477
+ 862 402
= 1479 8
+ 866 626
= 1481 696
imp 1480 1482
imp 690 1483
all 1484
+ 875 419
= 1486 8
+ 879 636
= 1488 217
imp 1487 1489
imp 701 1490
all 1491
all 1492
+ 417 1365
+ 1494 96
= 1495 8
+ 51 1494
+ 1497 439
= 1498 217
imp 1496 1499
imp 701 1500
all 1501
all 1502
all 1503
spec 721 842 722
spec 1504 374 1505
spec 1493 1 1506
spec 1485 1244 1507
spec 1478 0 1508
mp 690 1509 728
+ 909 480
= 1511 1289
imp 1386 1512
imp 523 1513
+ 917 489
= 1515 411
imp 1392 1516
imp 523 1517
all 1518
+ 926 498
= 1520 217
imp 1399 1521
imp 535 1522
all 1523
all 1524
+ 51 1365
+ 1526 543
= 1527 217
imp 1407 1528
imp 535 1529
all 1530
all 1531
all 1532
spec 559 841 572
spec 1533 373 1534
spec 1525 54 1535
spec 1519 841 1536
spec 1514 8 1537
mp 523 1538 578
mp 1384 1539 1448
mp 1472 1510 1540
= 96 1041
+ 1041 0
= 188 1543
imp 187 1544
imp 1542 1545
= 210 11
imp 986 1547
imp 741 1548
all 1549
= 207 8
+ 207 20
= 1552 11
imp 187 1553
imp 1551 1554
all 1555
all 1556
spec 194 20 264
spec 1557 8 1558
spec 1550 843 1559
spec 1546 608 1560
mp 982 1561 1083
mp 734 1562 796
subst 1469 1470 1337 1541 1563
mp 1451 1468 1564
mp 733 1565 831
subst 1323 1338 1245 1450 1566
mp 1322 1336 1567
subst 1243 1246 370 1321 1568
spec 197 22 264
subst 1240 1241 370 1569 1570
mp 1215 1239 1571
= 1 609
= 1 1009
imp 1218 1574
spec 203 1 1012
spec 1575 609 1576
= 1 373
= 1 200
imp 1218 1579
spec 1021 1 1022
spec 1580 373 1581
= 1 1
= 1 1018
imp 1218 1584
spec 1031 1 1032
spec 1585 1 1586
refl 1
law 1588
mp 1583 1587 1589
mp 1578 1582 1590
mp 1573 1577 1591
mp 1214 1572 1592
subst 365 1094 370 1213 1593
subst 365 370 356 1092 1594
mp 362 363 1595
intro 1596
mp 321 360 1597
= 22 188
imp 1599 83
all 1600
imp 1601 83
+ 188 0
= 1603 210
imp 1604 83
all 1605
imp 1606 83
+ 210 8
= 330 1608
imp 1609 83
all 1610
imp 1611 83
imp 295 1612
imp 1607 1613
+ 210 0
= 1615 341
imp 1616 83
all 1617
imp 1618 83
+ 322 0
+ 341 8
= 1620 1621
imp 1622 83
all 1623
imp 1624 83
imp 92 1625
imp 1619 1626
all 1627
+ 341 0
= 1629 96
imp 1630 83
all 1631
imp 1632 83
+ 1459 0
= 1634 119
imp 1635 83
all 1636
imp 1637 83
imp 92 1638
imp 1633 1639
all 1640
all 1641
spec 128 11 264
spec 1642 21 1643
spec 1628 130 1644
spec 1614 0 1645
= 97 111
imp 1647 83
all 1648
imp 1649 83
+ 111 8
= 1603 1651
imp 1652 83
all 1653
imp 1654 83
imp 92 1655
imp 1650 1656
= 112 207
imp 1658 83
all 1659
imp 1660 83
+ 207 8
= 118 1662
imp 1663 83
all 1664
imp 1665 83
imp 92 1666
imp 1661 1667
all 1668
= 237 96
imp 1670 83
all 1671
imp 1672 83
+ 1552 0
= 1674 119
imp 1675 83
all 1676
imp 1677 83
imp 92 1678
imp 1673 1679
all 1680
all 1681
spec 128 8 264
spec 1682 20 1683
spec 1669 0 1684
spec 1657 8 1685
imp 187 105
spec 94 8 264
spec 1687 20 1688
mp 276 1689 264
mp 259 1686 1690
spec 94 0 264
spec 93 8 1692
mp 271 1693 264
mp 158 1691 1694
mp 1602 1646 1695
mp 290 1696 264
mp 317 1598 1697
mp 310 311 1698
intro 1699
mp 291 303 1700
mp 284 286 1701
= 10 96
imp 1703 83
all 1704
imp 1705 83
imp 1706 83
spec 184 0 264
spec 183 20 1708
+ 21 96
s 1710
+ 1711 0
= 1712 1710
imp 1713 83
all 1714
imp 1715 83
+ 11 20
spec 143 1717 264
+ 188 9
+ 1719 0
= 1720 1710
imp 1721 83
all 1722
imp 1723 83
= 1712 1719
imp 1725 83
all 1726
imp 1727 83
+ 188 111
s 1729
+ 1730 0
+ 210 130
= 1731 1732
imp 1733 83
all 1734
imp 1735 83
+ 1732 0
= 1737 8
imp 1738 83
all 1739
imp 1740 83
= 1731 8
imp 1742 83
all 1743
imp 1744 83
imp 1741 1745
imp 1736 1746
+ 210 207
s 1748
+ 1749 0
= 1750 20
imp 1751 83
all 1752
imp 1753 83
= 1750 8
imp 1755 83
all 1756
imp 1757 83
imp 92 1758
imp 1754 1759
all 1760
+ 21 147
s 1717
spec 109 1763 264
spec 1761 1762 1764
spec 1747 1717 1765
+ 1763 1
= 1767 1762
spec 1726 1 264
+ 1711 1
= 1770 0
= 0 1719
= 1719 0
+ 55 839
+ 1337 1774
+ 1244 839
= 1776 369
+ 1249 848
= 1778 391
+ 55 848
+ 1343 1780
= 1781 396
imp 1779 1782
imp 523 1783
+ 1257 860
= 1785 8
+ 55 860
+ 1350 1787
= 1788 411
imp 1786 1789
imp 523 1790
all 1791
+ 1266 873
= 1793 8
+ 55 873
+ 1358 1795
= 1796 217
imp 1794 1797
imp 535 1798
all 1799
all 1800
spec 1376 839 1377
spec 1801 54 1802
spec 1792 369 1803
spec 1784 0 1804
mp 523 1805 578
+ 841 838
= 1807 368
+ 849 847
= 1809 388
+ 1289 908
= 1811 483
imp 1810 1812
imp 383 1813
+ 861 859
= 1815 8
+ 1294 916
= 1817 411
imp 1816 1818
imp 383 1819
all 1820
+ 874 872
= 1822 8
+ 1300 925
= 1824 217
imp 1823 1825
imp 416 1826
all 1827
all 1828
spec 1415 838 1416
spec 1829 54 1830
spec 1821 368 1831
spec 1814 8 1832
mp 383 1833 474
+ 950 949
= 1835 525
imp 523 1836
imp 383 1837
= 1835 411
imp 530 1839
imp 383 1840
all 1841
= 1835 217
imp 530 1843
imp 416 1844
all 1845
all 1846
spec 1441 54 1442
spec 1847 54 1848
spec 1842 54 1849
spec 1838 20 1850
mp 383 1851 474
mp 523 1852 578
mp 1808 1834 1853
mp 1777 1806 1854
= 147 1774
= 9 0
= 1719 1454
imp 1857 1858
imp 1453 1859
= 130 0
= 1732 11
imp 1861 1862
imp 211 1863
all 1864
spec 1464 147 1465
spec 1865 1337 1866
spec 1860 1774 1867
mp 1451 1868 1564
+ 54 8
= 1870 0
+ 840 610
+ 839 609
= 1873 839
+ 848 614
= 1875 848
+ 853 618
= 1877 1780
imp 1876 1878
imp 523 1879
+ 860 623
= 1881 8
+ 865 627
= 1883 411
imp 1882 1884
imp 523 1885
all 1886
+ 873 633
= 1888 8
+ 878 637
= 1890 217
imp 1889 1891
imp 535 1892
all 1893
all 1894
spec 1282 609 1283
spec 1895 54 1896
spec 1887 839 1897
spec 1880 0 1898
mp 523 1899 578
+ 838 373
= 1901 838
+ 847 385
= 1903 847
+ 908 662
= 1905 908
imp 1904 1906
imp 690 1907
+ 859 401
= 1909 8
+ 916 669
= 1911 696
imp 1910 1912
imp 690 1913
all 1914
+ 872 418
= 1916 8
+ 925 677
= 1918 217
imp 1917 1919
imp 701 1920
all 1921
all 1922
spec 942 373 943
spec 1923 1 1924
spec 1915 838 1925
spec 1908 8 1926
mp 690 1927 728
+ 949 524
= 1929 949
imp 383 1930
imp 690 1931
= 1929 696
imp 955 1933
imp 690 1934
all 1935
= 1929 217
imp 955 1937
imp 701 1938
all 1939
all 1940
+ 949 439
= 1942 217
imp 965 1943
imp 701 1944
all 1945
all 1946
all 1947
spec 721 54 722
spec 1948 1 1949
spec 1941 1 1950
spec 1936 54 1951
spec 1932 20 1952
mp 690 1953 728
mp 383 1954 474
mp 1902 1928 1955
mp 1874 1900 1956
= 1870 987
imp 88 1958
imp 985 1959
spec 1002 0 1003
spec 1001 840 1961
spec 1960 610 1962
mp 983 1963 1039
mp 733 1964 831
subst 1871 1872 1774 1957 1965
spec 197 0 264
subst 1857 196 1774 1966 1967
mp 1856 1869 1968
subst 1773 1775 370 1855 1969
refl 1762
law 1971
subst 1772 1762 370 1970 1972
= 1763 370
= 1711 1216
= 1770 1219
imp 1218 1976
imp 1975 1977
= 1730 8
+ 1730 1
= 1980 11
imp 1218 1981
imp 1979 1982
all 1983
= 1749 8
+ 1749 20
= 1986 11
imp 187 1987
imp 1985 1988
all 1989
all 1990
spec 194 1763 264
spec 1991 1 1992
spec 1984 370 1993
spec 1978 1093 1994
= 1711 0
+ 54 1717
+ 54 1710
= 1998 0
= 1717 1245
= 1710 0
= 1998 987
imp 2001 2002
imp 985 2003
= 1729 0
+ 54 1729
= 2006 11
imp 2005 2007
imp 991 2008
all 2009
spec 1002 1717 1003
spec 2010 840 2011
spec 2004 1245 2012
mp 983 2013 1039
+ 375 843
+ 374 842
= 2016 1244
+ 386 850
= 2018 1249
+ 393 854
= 2020 1252
imp 2019 2021
imp 383 2022
+ 402 862
= 2024 8
+ 408 866
= 2026 411
imp 2025 2027
imp 383 2028
all 2029
+ 419 875
= 2031 8
+ 425 879
= 2033 217
imp 2032 2034
imp 416 2035
all 2036
all 2037
spec 446 842 469
spec 2038 54 2039
spec 2030 1244 2040
spec 2023 0 2041
mp 383 2042 474
+ 373 841
= 2044 841
+ 385 849
= 2046 849
+ 480 909
= 2048 1289
imp 2047 2049
imp 383 2050
+ 401 861
= 2052 8
+ 489 917
= 2054 411
imp 2053 2055
imp 383 2056
all 2057
+ 418 874
= 2059 8
+ 498 926
= 2061 217
imp 2060 2062
imp 416 2063
all 2064
all 2065
spec 515 841 516
spec 2066 54 2067
spec 2058 841 2068
spec 2051 8 2069
mp 383 2070 474
+ 524 950
= 2072 950
imp 690 2073
imp 523 2074
= 2072 411
imp 695 2076
imp 523 2077
all 2078
= 2072 217
imp 695 2080
imp 535 2081
all 2082
all 2083
spec 550 1 573
spec 2084 54 2085
spec 2079 1 2086
spec 2075 20 2087
mp 523 2088 578
mp 690 2089 728
mp 2045 2071 2090
mp 2017 2043 2091
= 1710 588
imp 986 2093
imp 586 2094
= 1729 11
imp 992 2096
imp 592 2097
all 2098
spec 602 20 603
spec 2099 375 2100
spec 2095 843 2101
mp 584 2102 833
mp 982 2103 1083
subst 2001 2015 1245 2092 2104
mp 2000 2014 2105
subst 1999 1246 370 1321 2106
spec 197 1717 264
subst 1996 1997 370 2107 2108
mp 1974 1995 2109
mp 1214 2110 1592
subst 1771 1094 370 1213 2111
subst 1771 370 1762 1973 2112
mp 1768 1769 2113
intro 2114
mp 1728 1766 2115
= 1603 21
imp 2117 83
all 2118
imp 2119 83
= 1615 188
imp 2121 83
all 2122
imp 2123 83
= 1737 304
imp 2125 83
all 2126
imp 2127 83
imp 166 2128
imp 2124 2129
= 1629 210
imp 2131 83
all 2132
imp 2133 83
= 1634 1608
imp 2135 83
all 2136
imp 2137 83
imp 92 2138
imp 2134 2139
all 2140
+ 208 0
= 2142 96
imp 2143 83
all 2144
imp 2145 83
+ 208 20
+ 2147 0
= 2148 119
imp 2149 83
all 2150
imp 2151 83
imp 92 2152
imp 2146 2153
all 2154
all 2155
spec 128 21 264
spec 2156 11 2157
spec 2141 147 2158
spec 2130 20 2159
= 1615 119
imp 2161 83
all 2162
imp 2163 83
imp 105 2164
imp 116 2165
= 1674 1651
imp 2167 83
all 2168
imp 2169 83
imp 92 2170
imp 241 2171
all 2172
+ 206 0
= 2174 96
imp 2175 83
all 2176
imp 2177 83
+ 206 20
+ 2179 0
= 2180 119
imp 2181 83
all 2182
imp 2183 83
imp 92 2184
imp 2178 2185
all 2186
all 2187
spec 128 20 264
spec 2188 8 2189
spec 2173 8 2190
spec 2166 0 2191
= 112 8
imp 2193 83
all 2194
imp 2195 83
imp 986 2196
spec 94 20 264
spec 2197 8 2198
refl 8
law 2200
subst 254 8 20 264 2201
mp 40 2199 2202
mp 101 2192 2203
spec 1687 0 1688
refl 0
law 2206
subst 271 0 8 264 2207
mp 88 2205 2208
mp 92 2204 2209
mp 2120 2160 2210
mp 1706 2211 264
mp 1724 2116 2212
mp 1716 1718 2213
intro 2214
mp 1707 1709 2215
mp 105 1702 2216
intro 2217
intro 2218
gen 2219
gen 2220
gen 2221
spec 280 111 2222
spec 275 20 2223
spec 269 0 2224
mp 242 2225 264
mp 254 2226 264
intro 2227
= 2174 207
imp 2229 83
all 2230
imp 2231 83
= 0 228
imp 2233 295
imp 265 2234
imp 2232 2235
v n7
+ 2237 0
= 2238 206
imp 2239 83
all 2240
imp 2241 83
s 207
= 0 2243
imp 2244 166
imp 270 2245
imp 2242 2246
all 2247
v n8
+ 2249 0
= 2250 96
imp 2251 83
all 2252
imp 2253 83
= 8 2237
imp 260 166
imp 2255 2256
imp 2254 2257
all 2258
all 2259
imp 244 2256
imp 116 2261
all 2262
all 2263
all 2264
imp 158 83
spec 180 0 264
spec 179 8 2267
+ 96 111
+ 2269 8
+ 2270 20
s 2271
+ 2272 0
= 2273 2271
imp 2274 83
all 2275
imp 2276 83
+ 20 96
+ 2278 0
+ 2279 8
spec 143 2280 264
+ 117 246
+ 2282 8
+ 2283 0
= 2284 2271
imp 2285 83
all 2286
imp 2287 83
= 2273 2283
imp 2289 83
all 2290
imp 2291 83
+ 111 207
+ 2293 20
+ 2294 96
s 2295
+ 2296 0
+ 207 96
+ 2298 228
+ 2299 20
= 2297 2300
imp 2301 83
all 2302
imp 2303 83
+ 2300 0
= 2305 8
imp 2306 83
all 2307
imp 2308 83
= 2297 8
imp 2310 83
all 2311
imp 2312 83
imp 2309 2313
imp 2304 2314
+ 207 206
+ 2316 96
+ 2317 111
s 2318
+ 2319 0
= 2320 20
imp 2321 83
all 2322
imp 2323 83
= 2320 8
imp 2325 83
all 2326
imp 2327 83
imp 92 2328
imp 2324 2329
all 2330
+ 119 130
+ 2332 0
s 2280
spec 109 2334 264
spec 2331 2333 2335
spec 2315 2280 2336
+ 2334 1
= 2338 2333
spec 2290 1 264
+ 2272 1
= 2341 0
+ 55 1216
= 0 2283
= 2283 0
+ 51 1216
+ 376 614
+ 55 2347
+ 2346 2348
+ 1216 2347
= 2350 1216
+ 367 1104
+ 199 623
+ 2352 2353
= 2354 2352
+ 51 2352
+ 55 2353
+ 2356 2357
+ 55 2352
= 2358 2359
imp 2355 2360
imp 523 2361
+ 387 1114
+ 384 633
+ 2363 2364
= 2365 8
+ 51 2363
+ 55 2364
+ 2367 2368
= 2369 411
imp 2366 2370
imp 523 2371
all 2372
+ 403 1127
+ 417 434
+ 400 2375
+ 2374 2376
= 2377 8
+ 51 2374
+ 55 2376
+ 2379 2380
= 2381 217
imp 2378 2382
imp 535 2383
all 2384
all 2385
* 54 2237
+ 2387 54
+ 1125 2388
+ 420 2389
+ 2390 96
= 2391 8
+ 51 2390
+ 2393 543
= 2394 217
imp 2392 2395
imp 535 2396
all 2397
all 2398
all 2399
spec 559 1216 572
spec 2400 2347 2401
spec 2386 54 2402
spec 2373 1216 2403
spec 2362 0 2404
mp 523 2405 578
= 1105 1104
= 1109 1107
imp 2407 2408
imp 383 2409
= 1119 411
imp 1116 2411
imp 383 2412
all 2413
+ 1127 2375
= 2415 8
+ 51 2375
+ 1130 2417
= 2418 217
imp 2416 2419
imp 416 2420
all 2421
all 2422
+ 2389 96
= 2424 8
+ 55 2389
+ 2426 439
= 2427 217
imp 2425 2428
imp 416 2429
all 2430
all 2431
all 2432
spec 455 391 468
spec 2433 614 2434
spec 2423 54 2435
spec 2414 391 2436
spec 2410 8 2437
mp 383 2438 474
= 1152 404
= 1155 1154
imp 2440 2441
imp 383 2442
= 1163 411
imp 1161 2444
imp 383 2445
all 2446
+ 1126 434
= 2448 8
+ 51 434
+ 1171 2450
= 2451 217
imp 2449 2452
imp 416 2453
all 2454
all 2455
+ 2388 96
= 2457 8
+ 55 2388
+ 2459 439
= 2460 217
imp 2458 2461
imp 416 2462
all 2463
all 2464
all 2465
spec 455 388 468
spec 2466 385 2467
spec 2456 54 2468
spec 2447 388 2469
spec 2443 20 2470
mp 383 2471 474
spec 1188 96 1208
mp 383 2473 474
mp 383 2474 474
mp 1147 2472 2475
mp 1098 2439 2476
mp 2351 2406 2477
= 0 2348
= 2332 2346
+ 376 2352
= 2282 2481
+ 2481 0
= 2283 2483
imp 88 2484
imp 2482 2485
= 2299 8
= 2300 11
imp 187 2488
imp 2487 2489
all 2490
+ 206 111
+ 2492 2243
= 2493 8
+ 2493 20
= 2495 11
imp 187 2496
imp 2494 2497
all 2498
all 2499
spec 194 2332 264
spec 2500 0 2501
spec 2491 2346 2502
spec 2486 2348 2503
= 2282 0
+ 366 850
+ 51 2506
+ 367 847
+ 376 2508
+ 51 2509
+ 2507 2510
+ 2506 2509
= 2512 1216
+ 367 862
+ 387 859
+ 199 2515
+ 2514 2516
= 2517 2352
+ 51 2514
+ 51 2516
+ 2519 2520
= 2521 2356
imp 2518 2522
imp 690 2523
+ 387 875
+ 403 872
+ 384 2526
+ 2525 2527
= 2528 8
+ 51 2525
+ 51 2527
+ 2530 2531
= 2532 696
imp 2529 2533
imp 690 2534
all 2535
+ 403 1494
+ 420 886
+ 400 2538
+ 2537 2539
= 2540 8
+ 51 2537
+ 51 2539
+ 2542 2543
= 2544 217
imp 2541 2545
imp 701 2546
all 2547
all 2548
+ 2387 1
+ 433 2550
+ 420 2551
+ 2552 96
= 2553 8
+ 51 2552
+ 2555 439
= 2556 217
imp 2554 2557
imp 701 2558
all 2559
all 2560
all 2561
spec 721 2506 722
spec 2562 2509 2563
spec 2549 1 2564
spec 2536 1216 2565
spec 2524 0 2566
mp 690 2567 728
+ 850 2508
= 2569 391
+ 862 2515
= 2571 1104
+ 55 862
+ 51 2515
+ 2573 2574
= 2575 1107
imp 2572 2576
imp 383 2577
+ 875 2526
= 2579 8
+ 55 875
+ 51 2526
+ 2581 2582
= 2583 411
imp 2580 2584
imp 383 2585
all 2586
+ 1494 2538
= 2588 8
+ 55 1494
+ 51 2538
+ 2590 2591
= 2592 217
imp 2589 2593
imp 416 2594
all 2595
all 2596
+ 2551 96
= 2598 8
+ 55 2551
+ 2600 439
= 2601 217
imp 2599 2602
imp 416 2603
all 2604
all 2605
all 2606
spec 455 850 468
spec 2607 2508 2608
spec 2597 54 2609
spec 2587 391 2610
spec 2578 8 2611
mp 383 2612 474
= 1815 404
+ 55 859
+ 917 2615
= 2616 1154
imp 2614 2617
imp 523 2618
+ 55 872
+ 926 2620
= 2621 411
imp 1823 2622
imp 523 2623
all 2624
+ 1365 886
= 2626 8
+ 55 886
+ 1526 2628
= 2629 217
imp 2627 2630
imp 535 2631
all 2632
all 2633
+ 2550 96
= 2635 8
+ 51 2550
+ 2637 543
= 2638 217
imp 2636 2639
imp 535 2640
all 2641
all 2642
all 2643
spec 559 849 572
spec 2644 847 2645
spec 2634 54 2646
spec 2625 388 2647
spec 2619 20 2648
mp 523 2649 578
spec 1838 96 1850
mp 383 2651 474
mp 523 2652 578
mp 1810 2650 2653
mp 2570 2613 2654
mp 2513 2568 2655
= 130 2510
= 119 2507
+ 376 2514
= 117 2659
+ 2659 0
= 2282 2661
imp 587 2662
imp 2660 2663
= 2298 8
= 2299 11
imp 593 2666
imp 2665 2667
all 2668
= 2492 8
+ 2492 20
= 2671 11
imp 187 2672
imp 2670 2673
all 2674
all 2675
spec 194 119 264
spec 2676 130 2677
spec 2669 2507 2678
spec 2664 2510 2679
= 117 0
+ 51 1041
+ 51 798
+ 2682 2683
+ 1041 798
= 2685 2506
+ 199 862
+ 367 623
+ 2687 2688
= 2689 2514
+ 51 2687
+ 51 2688
+ 2691 2692
= 2693 2519
imp 2690 2694
imp 690 2695
+ 384 875
+ 387 633
+ 2697 2698
= 2699 8
+ 51 2697
+ 51 2698
+ 2701 2702
= 2703 696
imp 2700 2704
imp 690 2705
all 2706
+ 400 1494
+ 403 2375
+ 2708 2709
= 2710 8
+ 51 2708
+ 51 2709
+ 2712 2713
= 2714 217
imp 2711 2715
imp 701 2716
all 2717
all 2718
+ 417 2551
+ 2720 96
= 2721 8
+ 51 2720
+ 2723 439
= 2724 217
imp 2722 2725
imp 701 2726
all 2727
all 2728
all 2729
spec 721 1041 722
spec 2730 798 2731
spec 2719 1 2732
spec 2707 2506 2733
spec 2696 0 2734
mp 690 2735 728
+ 850 614
= 2737 850
+ 862 623
= 2739 862
+ 866 627
= 2741 2573
imp 2740 2742
imp 523 2743
+ 875 633
= 2745 8
+ 879 637
= 2747 411
imp 2746 2748
imp 523 2749
all 2750
+ 1494 2375
= 2752 8
+ 55 2375
+ 1497 2754
= 2755 217
imp 2753 2756
imp 535 2757
all 2758
all 2759
+ 51 2551
+ 2761 543
= 2762 217
imp 2599 2763
imp 535 2764
all 2765
all 2766
all 2767
spec 559 850 572
spec 2768 614 2769
spec 2760 54 2770
spec 2751 850 2771
spec 2744 8 2772
mp 523 2773 578
= 1391 861
+ 917 669
= 2776 917
imp 2775 2777
imp 690 2778
+ 926 677
= 2780 696
imp 1399 2781
imp 690 2782
all 2783
+ 1365 434
= 2785 8
+ 1526 2450
= 2787 217
imp 2786 2788
imp 701 2789
all 2790
all 2791
+ 2637 439
= 2793 217
imp 2636 2794
imp 701 2795
all 2796
all 2797
all 2798
spec 721 849 722
spec 2799 385 2800
spec 2792 1 2801
spec 2784 849 2802
spec 2779 20 2803
mp 690 2804 728
spec 1425 96 1445
mp 383 2806 474
mp 690 2807 728
mp 1386 2805 2808
mp 2738 2774 2809
mp 2686 2736 2810
= 8 2683
= 96 2682
+ 376 2687
= 111 2814
+ 2814 0
= 117 2816
imp 187 2817
imp 2815 2818
= 2298 11
imp 986 2820
imp 1551 2821
all 2822
= 206 8
= 2179 11
imp 187 2825
imp 2824 2826
all 2827
all 2828
spec 194 96 264
spec 2829 8 2830
spec 2823 2682 2831
spec 2819 2683 2832
= 0 2814
= 2814 0
spec 6 96 264
+ 1 1041
+ 1 2687
= 2838 5
= 2687 0
+ 1 862
= 2841 5
= 862 0
+ 1 861
= 2844 5
= 861 0
+ 96 1
add0 96
law 2848
= 861 2
spec 56 96 264
refl 849
law 2852
subst 2850 387 96 2851 2853
subst 2846 2847 96 2849 2854
refl 1051
law 2856
subst 2845 849 96 2855 2857
+ 0 861
= 862 2859
refl 850
law 2861
subst 2860 199 1 769 2862
subst 2843 1051 541 2858 2863
subst 2843 541 96 2836 2864
refl 1047
law 2866
subst 2842 850 96 2865 2867
+ 0 862
= 2687 2869
refl 1041
law 2871
subst 2870 376 1 814 2872
subst 2840 1047 541 2868 2873
subst 2840 541 96 2836 2874
refl 2837
law 2876
subst 2839 1041 96 2875 2877
+ 0 2687
= 2814 2879
refl 2682
law 2881
subst 2880 51 1 790 2882
subst 2835 2837 541 2878 2883
subst 2835 541 96 2836 2884
subst 2834 2682 96 2885 2882
mp 2813 2833 2886
+ 376 2688
= 0 2888
= 2888 0
+ 1 798
+ 1 2688
= 2892 5
= 2688 0
+ 20 623
= 2895 28
= 623 0
+ 1 401
= 2898 5
= 401 0
= 401 2
spec 52 96 264
refl 385
law 2903
subst 2901 384 1 2902 2904
subst 2900 689 1 767 2905
refl 808
law 2907
subst 2899 385 1 2906 2908
+ 0 401
= 623 2910
refl 614
law 2912
subst 2911 199 1 769 2913
subst 2897 808 689 2909 2914
subst 2897 689 1 767 2915
refl 804
law 2917
subst 2896 614 1 2916 2918
+ 0 623
= 2688 2920
refl 798
law 2922
subst 2921 366 8 779 2923
subst 2894 804 759 2919 2924
subst 2894 759 8 761 2925
refl 2891
law 2927
subst 2893 798 8 2926 2928
+ 0 2688
= 2888 2930
refl 2683
law 2932
subst 2931 51 1 790 2933
subst 2890 2891 753 2929 2934
subst 2890 753 8 754 2935
subst 2889 2683 8 2936 2933
mp 2812 2887 2937
subst 2681 2684 2507 2811 2938
mp 2658 2680 2939
+ 51 984
+ 51 735
+ 2941 2942
+ 984 735
= 2944 2509
+ 199 860
+ 199 402
+ 2946 2947
= 2948 2516
+ 51 2946
+ 51 2947
+ 2950 2951
= 2952 2520
imp 2949 2953
imp 690 2954
+ 384 873
+ 384 419
+ 2956 2957
= 2958 8
+ 51 2956
+ 51 2957
+ 2960 2961
= 2962 696
imp 2959 2963
imp 690 2964
all 2965
+ 400 887
+ 400 435
+ 2967 2968
= 2969 8
+ 51 2967
+ 51 2968
+ 2971 2972
= 2973 217
imp 2970 2974
imp 701 2975
all 2976
all 2977
* 1 2237
+ 2979 54
+ 433 2980
+ 417 2981
+ 2982 96
= 2983 8
+ 51 2982
+ 2985 439
= 2986 217
imp 2984 2987
imp 701 2988
all 2989
all 2990
all 2991
spec 721 984 722
spec 2992 735 2993
spec 2978 1 2994
spec 2966 2509 2995
spec 2955 0 2996
mp 690 2997 728
+ 848 386
= 2999 2508
+ 860 402
= 3001 2515
+ 865 626
= 3003 2574
imp 3002 3004
imp 690 3005
+ 873 419
= 3007 8
+ 878 636
= 3009 696
imp 3008 3010
imp 690 3011
all 3012
+ 887 435
= 3014 8
+ 890 644
= 3016 217
imp 3015 3017
imp 701 3018
all 3019
all 3020
+ 2981 96
= 3022 8
+ 51 2981
+ 3024 439
= 3025 217
imp 3023 3026
imp 701 3027
all 3028
all 3029
all 3030
spec 721 848 722
spec 3031 386 3032
spec 3021 1 3033
spec 3013 2508 3034
spec 3006 8 3035
mp 690 3036 728
= 1909 859
+ 916 489
= 3039 2615
imp 3038 3040
imp 523 3041
+ 925 498
= 3043 411
imp 1917 3044
imp 523 3045
all 3046
+ 886 434
= 3048 8
+ 935 508
= 3050 217
imp 3049 3051
imp 535 3052
all 3053
all 3054
+ 2980 96
= 3056 8
+ 51 2980
+ 3058 543
= 3059 217
imp 3057 3060
imp 535 3061
all 3062
all 3063
all 3064
spec 559 847 572
spec 3065 385 3066
spec 3055 54 3067
spec 3047 847 3068
spec 3042 20 3069
mp 523 3070 578
spec 1932 96 1952
mp 690 3072 728
mp 383 3073 474
mp 1904 3071 3074
mp 3000 3037 3075
mp 2945 2998 3076
= 20 2942
= 54 2941
+ 376 2946
= 54 3080
+ 3080 0
= 836 3082
imp 986 3083
imp 3081 3084
spec 997 2941 1004
spec 3085 2942 3086
spec 1011 984 1013
= 54 848
spec 1017 848 1023
= 54 847
spec 1027 847 1033
= 54 1028
imp 1008 3093
+ 417 0
= 8 3095
imp 88 3096
all 3097
spec 204 96 264
spec 3098 54 3099
spec 3094 54 3100
mp 1025 3101 1036
mp 3091 3092 3102
mp 3089 3090 3103
mp 985 3088 3104
mp 3079 3087 3105
+ 376 2947
= 0 3107
= 3107 0
+ 1 735
+ 1 2947
= 3111 5
= 2947 0
+ 1 402
= 3114 5
= 402 0
+ 96 401
= 3117 97
refl 763
law 3119
subst 3118 385 1 2906 3120
= 402 2910
refl 386
law 3123
subst 3122 367 20 1058 3124
subst 3116 763 1054 3121 3125
subst 3116 1054 20 1056 3126
refl 756
law 3128
subst 3115 386 20 3127 3129
+ 0 402
= 2947 3131
refl 735
law 3133
subst 3132 376 1 814 3134
subst 3113 756 1044 3130 3135
subst 3113 1044 20 1045 3136
refl 3110
law 3138
subst 3112 735 20 3137 3139
+ 0 2947
= 3107 3141
refl 2942
law 3143
subst 3142 51 1 790 3144
subst 3109 3110 1044 3140 3145
subst 3109 1044 20 1045 3146
subst 3108 2942 20 3147 3144
mp 3078 3106 3148
subst 837 2943 2510 3077 3149
subst 587 835 2510 3150 1086
mp 2657 2940 3151
subst 2505 2511 2346 2656 3152
mp 2480 2504 3153
+ 366 2353
= 0 3155
= 3155 0
+ 0 2347
+ 8 2353
= 3159 11
= 2353 0
+ 1 614
+ 1 623
= 3163 5
refl 3162
law 3165
subst 3164 614 1 2916 3166
= 2353 2920
refl 2347
law 3169
subst 3168 376 1 814 3170
subst 3161 3162 689 3167 3171
subst 3161 689 1 767 3172
refl 3158
law 3174
subst 3160 2347 1 3173 3175
+ 0 2353
= 3155 3177
refl 2348
law 3179
subst 3178 55 0 825 3180
subst 3157 3158 2 3176 3181
subst 3157 2 0 802 3182
subst 3156 2348 0 3183 3180
mp 2479 3154 3184
subst 2345 2349 2343 2478 3185
refl 2333
law 3187
subst 2344 2333 2343 3186 3188
+ 51 2347
+ 2343 3190
+ 51 2353
+ 2359 3192
= 3193 2359
imp 2355 3194
imp 383 3195
+ 55 2363
+ 51 2364
+ 3197 3198
= 3199 411
imp 2366 3200
imp 383 3201
all 3202
+ 55 2374
+ 51 2376
+ 3204 3205
= 3206 217
imp 2378 3207
imp 416 3208
all 3209
all 3210
+ 55 2390
+ 3212 439
= 3213 217
imp 2392 3214
imp 416 3215
all 3216
all 3217
all 3218
spec 455 1216 468
spec 3219 2347 3220
spec 3211 54 3221
spec 3203 1216 3222
spec 3196 0 3223
mp 383 3224 474
mp 2351 3225 2477
= 1 3190
= 2334 2343
+ 366 2352
= 2272 3229
+ 3229 0
= 2341 3231
imp 1218 3232
imp 3230 3233
= 2296 8
+ 2296 1
= 3236 11
imp 1218 3237
imp 3235 3238
all 3239
= 2319 8
+ 2319 20
= 3242 11
imp 187 3243
imp 3241 3244
all 3245
all 3246
spec 194 2334 264
spec 3247 1 3248
spec 3240 2343 3249
spec 3234 3190 3250
= 2272 0
+ 54 2280
+ 54 2271
= 3254 0
+ 366 1249
+ 55 3256
+ 2941 3257
+ 984 3256
= 3259 1216
+ 367 1257
+ 2946 3261
= 3262 2352
+ 55 3261
+ 2950 3264
= 3265 2359
imp 3263 3266
imp 523 3267
+ 387 1266
+ 2956 3269
= 3270 8
+ 55 3269
+ 2960 3272
= 3273 411
imp 3271 3274
imp 523 3275
all 3276
+ 403 1366
+ 2967 3278
= 3279 8
+ 55 3278
+ 2971 3281
= 3282 217
imp 3280 3283
imp 535 3284
all 3285
all 3286
+ 2985 543
= 3288 217
imp 2984 3289
imp 535 3290
all 3291
all 3292
all 3293
spec 559 984 572
spec 3294 3256 3295
spec 3287 54 3296
spec 3277 1216 3297
spec 3268 0 3298
mp 523 3299 578
= 1258 1104
= 1261 1107
imp 3301 3302
imp 523 3303
= 1270 411
imp 1268 3305
imp 523 3306
all 3307
+ 887 1366
= 3309 8
+ 55 1366
+ 890 3311
= 3312 217
imp 3310 3313
imp 535 3314
all 3315
all 3316
+ 3024 543
= 3318 217
imp 3023 3319
imp 535 3320
all 3321
all 3322
all 3323
spec 559 848 572
spec 3324 1249 3325
spec 3317 54 3326
spec 3308 391 3327
spec 3304 8 3328
mp 523 3329 578
= 914 404
= 1295 1154
imp 3331 3332
imp 523 3333
= 1301 411
imp 924 3335
imp 523 3336
all 3337
+ 886 1365
= 3339 8
+ 935 1408
= 3341 217
imp 3340 3342
imp 535 3343
all 3344
all 3345
spec 3065 849 3066
spec 3346 54 3347
spec 3338 388 3348
spec 3334 20 3349
mp 523 3350 578
spec 954 96 976
mp 523 3352 578
mp 383 3353 474
mp 907 3351 3354
mp 1251 3330 3355
mp 3260 3300 3356
= 2280 3257
= 2271 0
= 3254 3082
imp 3359 3360
imp 3081 3361
= 2295 0
+ 54 2295
= 3364 11
imp 3363 3365
imp 991 3366
all 3367
spec 1002 2280 1003
spec 3368 2941 3369
spec 3362 3257 3370
mp 3079 3371 3105
+ 55 1452
+ 3373 2683
+ 1452 798
= 3375 3256
+ 199 1257
+ 3377 2688
= 3378 3261
+ 55 3377
+ 3380 2692
= 3381 3264
imp 3379 3382
imp 383 3383
+ 384 1266
+ 3385 2698
= 3386 8
+ 55 3385
+ 3388 2702
= 3389 411
imp 3387 3390
imp 383 3391
all 3392
+ 400 1366
+ 3394 2709
= 3395 8
+ 55 3394
+ 3397 2713
= 3398 217
imp 3396 3399
imp 416 3400
all 3401
all 3402
+ 1125 2550
+ 417 3404
+ 3405 96
= 3406 8
+ 55 3405
+ 3408 439
= 3409 217
imp 3407 3410
imp 416 3411
all 3412
all 3413
all 3414
spec 455 1452 468
spec 3415 798 3416
spec 3403 54 3417
spec 3393 3256 3418
spec 3384 0 3419
mp 383 3420 474
= 1348 1257
= 1351 1260
imp 3422 3423
imp 523 3424
= 1359 411
imp 1357 3426
imp 523 3427
all 3428
+ 1366 2375
= 3430 8
+ 1369 2754
= 3432 217
imp 3431 3433
imp 535 3434
all 3435
all 3436
+ 3404 96
= 3438 8
+ 51 3404
+ 3440 543
= 3441 217
imp 3439 3442
imp 535 3443
all 3444
all 3445
all 3446
spec 559 1249 572
spec 3447 614 3448
spec 3437 54 3449
spec 3429 1249 3450
spec 3425 8 3451
mp 523 3452 578
= 1393 1294
imp 2775 3454
imp 383 3455
= 1400 411
imp 1399 3457
imp 383 3458
all 3459
+ 1408 2450
= 3461 217
imp 2786 3462
imp 416 3463
all 3464
all 3465
+ 55 2550
+ 3467 439
= 3468 217
imp 2636 3469
imp 416 3470
all 3471
all 3472
all 3473
spec 455 849 468
spec 3474 385 3475
spec 3466 54 3476
spec 3460 849 3477
spec 3456 20 3478
mp 383 3479 474
mp 1386 3480 2808
mp 1342 3453 3481
mp 3376 3421 3482
= 2279 3373
+ 366 3377
= 2270 3485
+ 3485 0
= 2271 3487
imp 187 3488
imp 3486 3489
= 2294 8
= 2295 11
imp 986 3492
imp 3491 3493
all 3494
= 2317 8
+ 2317 20
= 3497 11
imp 187 3498
imp 3496 3499
all 3500
all 3501
spec 194 2279 264
spec 3502 8 3503
spec 3495 3373 3504
spec 3490 2683 3505
= 2270 0
+ 51 1452
+ 3508 2348
+ 1452 2347
= 3510 1452
+ 3377 2353
= 3512 3377
+ 51 3377
+ 3514 2357
= 3515 3380
imp 3513 3516
imp 523 3517
+ 3385 2364
= 3519 8
+ 51 3385
+ 3521 2368
= 3522 411
imp 3520 3523
imp 523 3524
all 3525
+ 3394 2376
= 3527 8
+ 51 3394
+ 3529 2380
= 3530 217
imp 3528 3531
imp 535 3532
all 3533
all 3534
+ 51 3405
+ 3536 543
= 3537 217
imp 3407 3538
imp 535 3539
all 3540
all 3541
all 3542
spec 559 1452 572
spec 3543 2347 3544
spec 3535 54 3545
spec 3526 1452 3546
spec 3518 0 3547
mp 523 3548 578
+ 1350 1108
= 3550 1350
imp 3422 3551
imp 690 3552
+ 1358 1118
= 3554 696
imp 1357 3555
imp 690 3556
all 3557
+ 1369 2417
= 3559 217
imp 3431 3560
imp 701 3561
all 3562
all 3563
+ 3440 439
= 3565 217
imp 3439 3566
imp 701 3567
all 3568
all 3569
all 3570
spec 721 1249 722
spec 3571 614 3572
spec 3564 1 3573
spec 3558 1249 3574
spec 3553 8 3575
mp 690 3576 728
mp 1342 3577 3481
mp 3511 3549 3578
= 2278 3508
+ 376 3377
= 2269 3581
+ 3581 0
= 2270 3583
imp 88 3584
imp 3582 3585
= 2293 8
= 2294 11
imp 187 3588
imp 3587 3589
all 3590
= 2316 8
+ 2316 20
= 3593 11
imp 187 3594
imp 3592 3595
all 3596
all 3597
spec 194 2278 264
spec 3598 0 3599
spec 3591 3508 3600
spec 3586 2348 3601
= 2269 0
+ 2942 2682
+ 735 1041
= 3605 1452
+ 2947 2687
= 3607 3377
+ 2951 2691
= 3609 3514
imp 3608 3610
imp 690 3611
+ 2957 2697
= 3613 8
+ 2961 2701
= 3615 696
imp 3614 3616
imp 690 3617
all 3618
+ 2968 2708
= 3620 8
+ 2972 2712
= 3622 217
imp 3621 3623
imp 701 3624
all 3625
all 3626
+ 2979 1
+ 1125 3628
+ 417 3629
+ 3630 96
= 3631 8
+ 51 3630
+ 3633 439
= 3634 217
imp 3632 3635
imp 701 3636
all 3637
all 3638
all 3639
spec 721 735 722
spec 3640 1041 3641
spec 3627 1 3642
spec 3619 1452 3643
spec 3612 0 3644
mp 690 3645 728
= 2024 1257
+ 626 866
= 3648 1350
imp 3647 3649
imp 690 3650
+ 636 879
= 3652 696
imp 2032 3653
imp 690 3654
all 3655
+ 435 1494
= 3657 8
+ 644 1497
= 3659 217
imp 3658 3660
imp 701 3661
all 3662
all 3663
+ 3629 96
= 3665 8
+ 51 3629
+ 3667 439
= 3668 217
imp 3666 3669
imp 701 3670
all 3671
all 3672
all 3673
spec 721 386 722
spec 3674 850 3675
spec 3664 1 3676
spec 3656 1249 3677
spec 3651 8 3678
mp 690 3679 728
= 2052 861
= 2054 1294
imp 3681 3682
imp 383 3683
= 2061 411
imp 2060 3685
imp 383 3686
all 3687
+ 434 1365
= 3689 8
+ 508 1526
= 3691 217
imp 3690 3692
imp 416 3693
all 3694
all 3695
+ 3628 96
= 3697 8
+ 55 3628
+ 3699 439
= 3700 217
imp 3698 3701
imp 416 3702
all 3703
all 3704
all 3705
spec 455 385 468
spec 3706 849 3707
spec 3696 54 3708
spec 3688 849 3709
spec 3684 20 3710
mp 383 3711 474
spec 2075 96 2087
mp 523 3713 578
mp 690 3714 728
mp 2047 3712 3715
mp 2019 3680 3716
mp 3606 3646 3717
= 96 3107
+ 3107 0
= 2269 3720
imp 992 3721
imp 3719 3722
= 207 0
= 2293 11
imp 3724 3725
imp 741 3726
all 3727
spec 1557 96 1558
spec 3728 2942 3729
spec 3723 2682 3730
mp 3078 3731 3148
mp 2813 3732 2886
subst 3603 3604 3508 3718 3733
mp 3580 3602 3734
mp 2479 3735 3184
subst 3507 3509 3373 3579 3736
mp 3484 3506 3737
mp 2812 3738 2937
subst 3359 3374 3257 3483 3739
mp 3358 3372 3740
subst 3255 3258 2343 3357 3741
spec 197 2280 264
subst 3252 3253 2343 3742 3743
mp 3228 3251 3744
= 1 2347
spec 1575 2347 1576
= 1 614
spec 1580 614 1581
= 1 385
spec 1585 385 1586
= 1 1028
imp 1218 3752
spec 3098 1 3099
spec 3753 1 3754
mp 1583 3755 1589
mp 3750 3751 3756
mp 3748 3749 3757
mp 3746 3747 3758
mp 3227 3745 3759
subst 2342 3191 2343 3226 3760
subst 2342 2343 2333 3189 3761
mp 2339 2340 3762
intro 3763
mp 2292 2337 3764
+ 2282 0
= 3766 2270
imp 3767 83
all 3768
imp 3769 83
+ 2299 0
= 3771 2294
imp 3772 83
all 3773
imp 3774 83
+ 2294 8
= 2305 3776
imp 3777 83
all 3778
imp 3779 83
imp 92 3780
imp 3775 3781
+ 2493 0
= 3783 2317
imp 3784 83
all 3785
imp 3786 83
+ 2495 0
+ 2317 8
= 3788 3789
imp 3790 83
all 3791
imp 3792 83
imp 92 3793
imp 3787 3794
all 3795
+ 2237 207
s 206
+ 3797 3798
+ 3799 0
= 3800 96
imp 3801 83
all 3802
imp 3803 83
+ 3799 20
+ 3805 0
= 3806 119
imp 3807 83
all 3808
imp 3809 83
imp 92 3810
imp 3804 3811
all 3812
all 3813
spec 128 2332 264
spec 3814 2279 3815
spec 3796 0 3816
spec 3782 8 3817
= 118 2269
imp 3819 83
all 3820
imp 3821 83
+ 2298 0
= 3823 2293
imp 3824 83
all 3825
imp 3826 83
+ 2293 8
= 3771 3828
imp 3829 83
all 3830
imp 3831 83
imp 295 3832
imp 3827 3833
+ 2492 0
= 3835 2316
imp 3836 83
all 3837
imp 3838 83
+ 2671 0
+ 2316 8
= 3840 3841
imp 3842 83
all 3843
imp 3844 83
imp 92 3845
imp 3839 3846
all 3847
+ 3797 0
= 3849 96
imp 3850 83
all 3851
imp 3852 83
+ 3797 20
+ 3854 0
= 3855 119
imp 3856 83
all 3857
imp 3858 83
imp 92 3859
imp 3853 3860
all 3861
all 3862
spec 128 119 264
spec 3863 2278 3864
spec 3848 130 3865
spec 3834 0 3866
= 28 111
imp 3868 83
all 3869
imp 3870 83
= 3823 1651
imp 3872 83
all 3873
imp 3874 83
imp 105 3875
imp 241 3876
= 2180 1662
imp 3878 83
all 3879
imp 3880 83
imp 92 3881
imp 2232 3882
all 3883
= 2238 96
imp 3885 83
all 3886
imp 3887 83
+ 2237 20
+ 3889 0
= 3890 119
imp 3891 83
all 3892
imp 3893 83
imp 92 3894
imp 3888 3895
all 3896
all 3897
spec 128 96 264
spec 3898 20 3899
spec 3884 8 3900
spec 3877 96 3901
mp 116 3902 264
spec 1687 96 1688
mp 244 3904 264
mp 3871 3903 3905
mp 3822 3867 3906
imp 587 295
spec 94 130 264
spec 3908 0 3909
subst 271 0 130 264 2207
mp 1861 3910 3911
mp 290 3907 3912
mp 3770 3818 3913
mp 158 3914 264
mp 2288 3765 3915
mp 2277 2281 3916
intro 3917
mp 2266 2268 3918
intro 3919
intro 3920
intro 3921
gen 3922
gen 3923
gen 3924
gen 3925
spec 2265 111 3926
spec 2260 96 3927
spec 2248 20 3928
spec 2236 8 3929
mp 241 3930 264
mp 242 3931 264
mp 247 3932 264
mp 253 264 3933
mp 254 2228 3934
intro 3935
mp 241 264 264
mp 247 3936 3937
intro 3938
mp 242 3939 3937
intro 3940
+ 2243 0
= 3942 8
imp 3943 83
all 3944
imp 3945 83
imp 3946 83
= 11 207
imp 3948 83
all 3949
imp 3950 83
imp 3947 3951
spec 184 96 264
spec 3952 111 3953
mp 262 3954 264
mp 241 3941 3955
mp 263 264 3956
intro 3957
+ 96 54
= 3959 207
= 0 246
imp 3961 267
imp 3960 3962
+ 8 54
= 3964 206
= 0 9
imp 3966 272
imp 3965 3967
all 3968
= 3964 20
imp 3966 254
imp 3970 3971
all 3972
all 3973
+ 96 130
+ 3975 8
s 3976
+ 3977 0
= 3978 3976
imp 3979 83
all 3980
imp 3981 83
+ 20 9
+ 3983 0
spec 143 3984 264
+ 234 8
+ 3986 246
+ 3987 0
= 3988 3976
imp 3989 83
all 3990
imp 3991 83
= 3978 3987
imp 3993 83
all 3994
imp 3995 83
+ 111 246
+ 3997 20
s 3998
+ 3999 0
+ 3959 20
+ 4001 228
= 4000 4002
imp 4003 83
all 4004
imp 4005 83
+ 4002 0
= 4007 8
imp 4008 83
all 4009
imp 4010 83
= 4000 8
imp 4012 83
all 4013
imp 4014 83
imp 4011 4015
imp 4006 4016
+ 207 228
+ 4018 96
s 4019
+ 4020 0
= 4021 20
imp 4022 83
all 4023
imp 4024 83
= 4021 8
imp 4026 83
all 4027
imp 4028 83
imp 92 4029
imp 4025 4030
all 4031
+ 3964 0
+ 4033 130
s 3984
spec 109 4035 264
spec 4032 4034 4036
spec 4017 3984 4037
+ 4035 1
= 4039 4034
spec 3994 1 264
+ 3977 1
= 4042 0
s 54
+ 367 4044
+ 366 4045
+ 55 4046
= 0 3987
= 3987 0
+ 366 838
+ 55 4050
+ 4051 378
+ 4050 377
= 4053 4046
+ 2508 389
+ 387 4044
+ 367 4056
= 4055 4057
+ 55 2508
+ 4059 394
+ 55 4057
= 4060 4061
imp 4058 4062
imp 383 4063
+ 2515 405
= 4065 8
+ 55 2515
+ 4067 409
= 4068 411
imp 4066 4069
imp 383 4070
all 4071
+ 2526 422
= 4073 8
+ 55 2526
+ 4075 426
= 4076 217
imp 4074 4077
imp 416 4078
all 4079
all 4080
+ 2538 96
= 4082 8
+ 55 2538
+ 4084 439
= 4085 217
imp 4083 4086
imp 416 4087
all 4088
all 4089
all 4090
spec 455 4050 468
spec 4091 377 4092
spec 4081 54 4093
spec 4072 4046 4094
spec 4064 0 4095
mp 383 4096 474
+ 838 368
= 4098 4045
+ 847 388
= 4100 4056
+ 55 847
+ 4102 481
+ 55 4056
= 4103 4104
imp 4101 4105
imp 383 4106
+ 859 404
= 4108 8
+ 2615 490
= 4110 411
imp 4109 4111
imp 383 4112
all 4113
+ 872 421
= 4115 8
+ 2620 499
= 4117 217
imp 4116 4118
imp 416 4119
all 4120
all 4121
+ 2628 439
= 4123 217
imp 934 4124
imp 416 4125
all 4126
all 4127
all 4128
spec 455 838 468
spec 4129 368 4130
spec 4122 54 4131
spec 4114 4045 4132
spec 4107 8 4133
mp 383 4134 474
+ 54 54
= 4136 4044
+ 949 525
+ 55 4044
= 4138 4139
imp 4137 4140
imp 523 4141
= 4136 8
= 4138 411
imp 4143 4144
imp 523 4145
all 4146
= 4138 217
imp 4143 4148
imp 535 4149
all 4150
all 4151
spec 972 54 973
spec 4152 54 4153
spec 4147 4044 4154
spec 4142 20 4155
mp 523 4156 578
= 4136 0
s 382
= 4159 147
refl 4159
law 4161
subst 4160 382 54 474 4162
addS 54 1
law 4164
subst 4158 4159 4044 4163 4165
mp 4137 4157 4166
mp 4099 4135 4167
mp 4054 4097 4168
= 4033 4051
+ 366 2508
= 3986 4171
+ 4171 0
= 3987 4173
imp 587 4174
imp 4172 4175
= 4001 8
= 4002 11
imp 593 4178
imp 4177 4179
all 4180
+ 111 54
+ 4182 96
= 4183 8
+ 4183 20
= 4185 11
imp 187 4186
imp 4184 4187
all 4188
all 4189
spec 194 4033 264
spec 4190 130 4191
spec 4181 4051 4192
spec 4176 378 4193
= 3986 0
+ 51 4050
+ 4196 610
+ 4050 609
= 4198 4050
+ 2508 614
= 4200 2508
+ 51 2508
+ 4202 618
= 4203 4059
imp 4201 4204
imp 523 4205
+ 2515 623
= 4207 8
+ 2574 627
= 4209 411
imp 4208 4210
imp 523 4211
all 4212
+ 2526 633
= 4214 8
+ 2582 637
= 4216 217
imp 4215 4217
imp 535 4218
all 4219
all 4220
+ 2591 543
= 4222 217
imp 4083 4223
imp 535 4224
all 4225
all 4226
all 4227
spec 559 4050 572
spec 4228 609 4229
spec 4221 54 4230
spec 4213 4050 4231
spec 4206 0 4232
mp 523 4233 578
+ 4102 662
= 4235 4102
imp 1904 4236
imp 383 4237
+ 2615 669
= 4239 411
imp 1910 4240
imp 383 4241
all 4242
+ 2620 677
= 4244 217
imp 1917 4245
imp 416 4246
all 4247
all 4248
spec 4129 373 4130
spec 4249 54 4250
spec 4243 838 4251
spec 4238 8 4252
mp 383 4253 474
mp 1902 4254 1955
mp 4199 4234 4255
= 3964 4196
= 234 2509
+ 2509 0
= 3986 4259
imp 88 4260
imp 4258 4261
= 3959 8
= 4001 11
imp 187 4264
imp 4263 4265
all 4266
= 4182 8
+ 4182 20
= 4269 11
imp 187 4270
imp 4268 4271
all 4272
all 4273
spec 194 3964 264
spec 4274 0 4275
spec 4267 4196 4276
spec 4262 610 4277
= 234 0
+ 608 840
+ 374 839
= 4281 4050
+ 386 848
= 4283 2508
+ 617 853
= 4285 4202
imp 4284 4286
imp 690 4287
+ 402 860
= 4289 8
+ 626 865
= 4291 696
imp 4290 4292
imp 690 4293
all 4294
+ 419 873
= 4296 8
+ 636 878
= 4298 217
imp 4297 4299
imp 701 4300
all 4301
all 4302
+ 644 439
= 4304 217
imp 437 4305
imp 701 4306
all 4307
all 4308
all 4309
spec 721 374 722
spec 4310 839 4311
spec 4303 1 4312
spec 4295 4050 4313
spec 4288 0 4314
mp 690 4315 728
+ 373 838
= 4317 838
+ 385 847
= 4319 847
+ 480 908
= 4321 4102
imp 4320 4322
imp 383 4323
+ 401 859
= 4325 8
+ 489 916
= 4327 411
imp 4326 4328
imp 383 4329
all 4330
+ 418 872
= 4332 8
+ 498 925
= 4334 217
imp 4333 4335
imp 416 4336
all 4337
all 4338
spec 515 838 516
spec 4339 54 4340
spec 4331 838 4341
spec 4324 8 4342
mp 383 4343 474
+ 524 949
= 4345 949
imp 523 4346
imp 690 4347
= 4345 696
imp 530 4349
imp 690 4350
all 4351
= 4345 217
imp 530 4353
imp 701 4354
all 4355
all 4356
spec 713 54 723
spec 4357 1 4358
spec 4352 54 4359
spec 4348 20 4360
mp 690 4361 728
mp 523 4362 578
mp 4318 4344 4363
mp 4282 4316 4364
= 234 737
imp 1008 4366
imp 736 4367
= 3959 11
imp 1008 4369
imp 186 4370
all 4371
spec 746 54 747
spec 4372 608 4373
spec 4368 840 4374
mp 734 4375 796
mp 983 4376 1039
subst 4279 4280 4196 4365 4377
mp 4257 4278 4378
mp 733 4379 831
subst 4195 4197 4051 4256 4380
mp 4170 4194 4381
mp 583 4382 1087
subst 4049 4052 4047 4169 4383
refl 4034
law 4385
subst 4048 4034 4047 4384 4386
+ 4047 1093
+ 4046 609
= 4389 4046
+ 4057 614
= 4391 4057
+ 4061 1099
= 4393 4061
imp 4392 4394
imp 383 4395
+ 403 4044
+ 387 4397
+ 4398 623
= 4399 8
+ 55 4398
+ 4401 1108
= 4402 411
imp 4400 4403
imp 383 4404
all 4405
+ 420 4044
+ 403 4407
+ 4408 633
= 4409 8
+ 55 4408
+ 4411 1118
= 4412 217
imp 4410 4413
imp 416 4414
all 4415
all 4416
+ 1125 4044
+ 420 4418
+ 4419 96
= 4420 8
+ 55 4419
+ 4422 439
= 4423 217
imp 4421 4424
imp 416 4425
all 4426
all 4427
all 4428
spec 455 4046 468
spec 4429 609 4430
spec 4417 54 4431
spec 4406 4046 4432
spec 4396 0 4433
mp 383 4434 474
+ 4045 373
= 4436 4045
+ 4056 385
= 4438 4056
+ 4104 662
= 4440 4104
imp 4439 4441
imp 383 4442
+ 4397 401
= 4444 8
+ 55 4397
+ 4446 669
= 4447 411
imp 4445 4448
imp 383 4449
all 4450
+ 4407 418
= 4452 8
+ 55 4407
+ 4454 677
= 4455 217
imp 4453 4456
imp 416 4457
all 4458
all 4459
+ 4418 96
= 4461 8
+ 55 4418
+ 4463 439
= 4464 217
imp 4462 4465
imp 416 4466
all 4467
all 4468
all 4469
spec 455 4045 468
spec 4470 373 4471
spec 4460 54 4472
spec 4451 4045 4473
spec 4443 8 4474
mp 383 4475 474
+ 4044 1
= 4477 4044
+ 4139 524
= 4479 4139
imp 4478 4480
imp 383 4481
= 4477 8
= 4479 411
imp 4483 4484
imp 383 4485
all 4486
= 4479 217
imp 4483 4488
imp 416 4489
all 4490
all 4491
+ 4044 96
= 4493 8
+ 4139 439
= 4495 217
imp 4494 4496
imp 416 4497
all 4498
all 4499
all 4500
spec 455 4044 468
spec 4501 1 4502
spec 4492 54 4503
spec 4487 4044 4504
spec 4482 20 4505
mp 383 4506 474
spec 3 4044 264
mp 4478 4507 4508
mp 4437 4476 4509
mp 4390 4435 4510
= 4035 4047
+ 366 4057
= 3977 4513
+ 4513 0
= 4042 4515
imp 1218 4516
imp 4514 4517
= 3999 8
+ 3999 1
= 4520 11
imp 1218 4521
imp 4519 4522
all 4523
= 4020 8
+ 4020 20
= 4526 11
imp 187 4527
imp 4525 4528
all 4529
all 4530
spec 194 4035 264
spec 4531 1 4532
spec 4524 4047 4533
spec 4518 1093 4534
= 3977 0
+ 54 3984
+ 54 3976
= 4538 0
+ 840 370
+ 839 369
= 4541 4046
+ 848 391
= 4543 4057
+ 853 396
= 4545 4061
imp 4544 4546
imp 523 4547
+ 860 1104
= 4549 8
+ 865 1107
= 4551 411
imp 4550 4552
imp 523 4553
all 4554
+ 873 1114
= 4556 8
+ 878 1117
= 4558 217
imp 4557 4559
imp 535 4560
all 4561
all 4562
spec 1282 369 1283
spec 4563 54 4564
spec 4555 4046 4565
spec 4548 0 4566
mp 523 4567 578
+ 908 483
= 4569 4104
imp 4101 4570
imp 523 4571
+ 916 1154
= 4573 411
imp 4109 4574
imp 523 4575
all 4576
+ 925 1162
= 4578 217
imp 4116 4579
imp 535 4580
all 4581
all 4582
spec 1313 368 1314
spec 4583 54 4584
spec 4577 4045 4585
spec 4572 8 4586
mp 523 4587 578
mp 4099 4588 4167
mp 4542 4568 4589
= 3984 370
= 3976 0
= 4538 987
imp 4592 4593
imp 985 4594
= 3998 0
+ 54 3998
= 4597 11
imp 4596 4598
imp 991 4599
all 4600
spec 1002 3984 1003
spec 4601 840 4602
spec 4595 370 4603
mp 983 4604 1039
+ 51 369
+ 4606 610
+ 51 391
+ 4608 618
= 4609 396
imp 1098 4610
imp 523 4611
+ 51 1104
+ 4613 627
= 4614 411
imp 1106 4615
imp 523 4616
all 4617
+ 51 1114
+ 4619 637
= 4620 217
imp 1116 4621
imp 535 4622
all 4623
all 4624
+ 51 1127
+ 4626 543
= 4627 217
imp 1129 4628
imp 535 4629
all 4630
all 4631
all 4632
spec 559 369 572
spec 4633 609 4634
spec 4625 54 4635
spec 4618 369 4636
spec 4612 0 4637
mp 523 4638 578
mp 1096 4639 1212
= 3983 4606
+ 376 391
= 3975 4642
+ 4642 0
= 3976 4644
imp 88 4645
imp 4643 4646
= 3997 8
= 3998 11
imp 187 4649
imp 4648 4650
all 4651
= 4018 8
+ 4018 20
= 4654 11
imp 187 4655
imp 4653 4656
all 4657
all 4658
spec 194 3983 264
spec 4659 0 4660
spec 4652 4606 4661
spec 4647 610 4662
= 3975 0
+ 843 4196
+ 842 4050
= 4666 369
+ 854 4202
= 4668 4608
imp 2570 4669
imp 690 4670
= 2571 8
+ 866 2574
= 4673 696
imp 4672 4674
imp 690 4675
all 4676
+ 879 2582
= 4678 217
imp 2580 4679
imp 701 4680
all 4681
all 4682
spec 1504 4050 1505
spec 4683 1 4684
spec 4677 369 4685
spec 4671 0 4686
mp 690 4687 728
+ 909 4102
= 4689 483
imp 1810 4690
imp 523 4691
= 2616 411
imp 1816 4693
imp 523 4694
all 4695
= 2621 217
imp 1823 4697
imp 535 4698
all 4699
all 4700
spec 1533 838 1534
spec 4701 54 4702
spec 4696 368 4703
spec 4692 8 4704
mp 523 4705 578
mp 1808 4706 1853
mp 4667 4688 4707
= 9 4196
= 3975 1543
imp 1861 4710
imp 1542 4711
= 3997 11
imp 587 4713
imp 741 4714
all 4715
spec 1557 9 1558
spec 4716 843 4717
spec 4712 4196 4718
mp 982 4719 1083
= 835 0
+ 840 608
+ 839 374
= 4723 4050
+ 853 617
= 4725 4202
imp 3000 4726
imp 690 4727
= 3001 8
= 3003 696
imp 4729 4730
imp 690 4731
all 4732
= 3009 217
imp 3008 4734
imp 701 4735
all 4736
all 4737
spec 897 374 898
spec 4738 1 4739
spec 4733 4050 4740
spec 4728 0 4741
mp 690 4742 728
+ 908 480
= 4744 4102
imp 1904 4745
imp 523 4746
= 3039 411
imp 1910 4748
imp 523 4749
all 4750
= 3043 217
imp 1917 4752
imp 535 4753
all 4754
all 4755
spec 1313 373 1314
spec 4756 54 4757
spec 4751 838 4758
spec 4747 8 4759
mp 523 4760 578
mp 1902 4761 1955
mp 4724 4743 4762
= 835 987
imp 187 4764
imp 985 4765
= 836 11
imp 986 4767
imp 991 4768
all 4769
spec 1002 8 1003
spec 4770 840 4771
spec 4766 608 4772
mp 983 4773 1039
mp 734 4774 796
subst 4721 4722 4196 4763 4775
spec 197 8 264
subst 1861 1870 4196 4776 4777
mp 4709 4720 4778
subst 4664 4665 4606 4708 4779
mp 4641 4663 4780
mp 733 4781 831
subst 4592 4607 370 4640 4782
mp 4591 4605 4783
subst 4539 4540 4047 4590 4784
spec 197 3984 264
subst 4536 4537 4047 4785 4786
mp 4512 4535 4787
mp 1214 4788 1592
subst 4043 4388 4047 4511 4789
subst 4043 4047 4034 4387 4790
mp 4040 4041 4791
intro 4792
mp 3996 4038 4793
+ 3986 0
= 4795 3975
imp 4796 83
all 4797
imp 4798 83
+ 4001 0
= 4800 3997
imp 4801 83
all 4802
imp 4803 83
+ 3997 8
= 4007 4805
imp 4806 83
all 4807
imp 4808 83
imp 295 4809
imp 4804 4810
+ 4183 0
= 4812 4018
imp 4813 83
all 4814
imp 4815 83
+ 4185 0
+ 4018 8
= 4817 4818
imp 4819 83
all 4820
imp 4821 83
imp 92 4822
imp 4816 4823
all 4824
+ 207 54
+ 4826 111
+ 4827 0
= 4828 96
imp 4829 83
all 4830
imp 4831 83
+ 4827 20
+ 4833 0
= 4834 119
imp 4835 83
all 4836
imp 4837 83
imp 92 4838
imp 4832 4839
all 4840
all 4841
spec 128 4033 264
spec 4842 3983 4843
spec 4825 130 4844
spec 4811 0 4845
= 11 130
imp 4847 83
all 4848
imp 4849 83
+ 234 0
= 4851 96
imp 4852 83
all 4853
imp 4854 83
+ 3959 0
= 4856 111
imp 4857 83
all 4858
imp 4859 83
= 4800 1651
imp 4861 83
all 4862
imp 4863 83
imp 92 4864
imp 4860 4865
+ 4182 0
= 4867 207
imp 4868 83
all 4869
imp 4870 83
+ 4269 0
= 4872 1662
imp 4873 83
all 4874
imp 4875 83
imp 92 4876
imp 4871 4877
all 4878
+ 4826 0
= 4880 96
imp 4881 83
all 4882
imp 4883 83
+ 4826 20
+ 4885 0
= 4886 119
imp 4887 83
all 4888
imp 4889 83
imp 92 4890
imp 4884 4891
all 4892
all 4893
spec 128 3964 264
spec 4894 20 4895
spec 4879 0 4896
spec 4866 9 4897
= 4856 8
imp 4899 83
all 4900
imp 4901 83
imp 4279 4902
spec 94 3964 264
spec 4903 20 4904
mp 3970 4905 264
mp 4855 4898 4906
spec 93 9 1692
mp 3966 4908 264
mp 4850 4907 4909
mp 4799 4846 4910
mp 290 4911 264
mp 3992 4794 4912
mp 3982 3985 4913
intro 4914
mp 291 303 4915
mp 284 286 4916
+ 3986 96
s 4918
+ 4919 0
= 4920 4918
imp 4921 83
all 4922
imp 4923 83
+ 4033 20
spec 143 4925 264
+ 3975 9
+ 4927 0
= 4928 4918
imp 4929 83
all 4930
imp 4931 83
= 4920 4927
imp 4933 83
all 4934
imp 4935 83
+ 4001 111
s 4937
+ 4938 0
+ 3997 130
= 4939 4940
imp 4941 83
all 4942
imp 4943 83
+ 4940 0
= 4945 8
imp 4946 83
all 4947
imp 4948 83
= 4939 8
imp 4950 83
all 4951
imp 4952 83
imp 4949 4953
imp 4944 4954
+ 4183 207
s 4956
+ 4957 0
= 4958 20
imp 4959 83
all 4960
imp 4961 83
= 4958 8
imp 4963 83
all 4964
imp 4965 83
imp 92 4966
imp 4962 4967
all 4968
+ 3983 147
s 4925
spec 109 4971 264
spec 4969 4970 4972
spec 4955 4925 4973
+ 4971 1
= 4975 4970
spec 4934 1 264
+ 4919 1
= 4978 0
= 0 4927
= 4927 0
+ 4606 1774
+ 369 839
= 4983 4046
+ 391 848
= 4985 4057
+ 4608 1780
= 4987 4061
imp 4986 4988
imp 523 4989
+ 1104 860
= 4991 8
+ 4613 1787
= 4993 411
imp 4992 4994
imp 523 4995
all 4996
+ 1114 873
= 4998 8
+ 4619 1795
= 5000 217
imp 4999 5001
imp 535 5002
all 5003
all 5004
spec 4633 839 4634
spec 5005 54 5006
spec 4997 4046 5007
spec 4990 0 5008
mp 523 5009 578
+ 368 838
= 5011 4045
+ 388 847
= 5013 4056
+ 483 908
= 5015 4104
imp 5014 5016
imp 383 5017
+ 404 859
= 5019 8
+ 1154 916
= 5021 411
imp 5020 5022
imp 383 5023
all 5024
+ 421 872
= 5026 8
+ 1162 925
= 5028 217
imp 5027 5029
imp 416 5030
all 5031
all 5032
spec 1178 838 1179
spec 5033 54 5034
spec 5025 4045 5035
spec 5018 8 5036
mp 383 5037 474
+ 525 949
= 5039 4139
imp 4137 5040
imp 383 5041
= 5039 411
imp 4143 5043
imp 383 5044
all 5045
= 5039 217
imp 4143 5047
imp 416 5048
all 5049
all 5050
spec 1204 54 1205
spec 5051 54 5052
spec 5046 4044 5053
spec 5042 20 5054
mp 383 5055 474
mp 4137 5056 4166
mp 5012 5038 5057
mp 4984 5010 5058
= 4927 4644
imp 1857 5060
imp 4643 5061
= 4940 11
imp 1861 5063
imp 4648 5064
all 5065
spec 4659 147 4660
spec 5066 4606 5067
spec 5062 1774 5068
mp 4641 5069 4780
mp 1856 5070 1968
subst 4981 4982 4047 5059 5071
refl 4970
law 5073
subst 4980 4970 4047 5072 5074
= 4971 4047
= 4919 4513
= 4978 4515
imp 1218 5078
imp 5077 5079
= 4938 8
+ 4938 1
= 5082 11
imp 1218 5083
imp 5081 5084
all 5085
= 4957 8
+ 4957 20
= 5088 11
imp 187 5089
imp 5087 5090
all 5091
all 5092
spec 194 4971 264
spec 5093 1 5094
spec 5086 4047 5095
spec 5080 1093 5096
= 4919 0
+ 54 4925
+ 54 4918
= 5100 0
= 4925 370
= 4918 0
= 5100 987
imp 5103 5104
imp 985 5105
= 4937 0
+ 54 4937
= 5108 11
imp 5107 5109
imp 991 5110
all 5111
spec 1002 4925 1003
spec 5112 840 5113
spec 5106 370 5114
mp 983 5115 1039
+ 4051 843
+ 4050 842
= 5118 369
+ 2508 850
= 5120 391
+ 4059 854
= 5122 396
imp 5121 5123
imp 383 5124
+ 2515 862
= 5126 8
+ 4067 866
= 5128 411
imp 5127 5129
imp 383 5130
all 5131
+ 2526 875
= 5133 8
+ 4075 879
= 5135 217
imp 5134 5136
imp 416 5137
all 5138
all 5139
spec 4091 842 4092
spec 5140 54 5141
spec 5132 369 5142
spec 5125 0 5143
mp 383 5144 474
+ 4102 909
= 5146 483
imp 907 5147
imp 383 5148
+ 2615 917
= 5150 411
imp 915 5151
imp 383 5152
all 5153
+ 2620 926
= 5155 217
imp 924 5156
imp 416 5157
all 5158
all 5159
spec 4129 841 4130
spec 5160 54 5161
spec 5154 368 5162
spec 5149 8 5163
mp 383 5164 474
mp 905 5165 979
mp 5119 5145 5166
= 4918 4173
imp 986 5168
imp 4172 5169
= 4937 11
imp 992 5171
imp 4177 5172
all 5173
spec 4190 20 4191
spec 5174 4051 5175
spec 5170 843 5176
mp 4170 5177 4381
mp 982 5178 1083
subst 5103 5117 370 5167 5179
mp 5102 5116 5180
subst 5101 4540 4047 4590 5181
spec 197 4925 264
subst 5098 5099 4047 5182 5183
mp 5076 5097 5184
mp 1214 5185 1592
subst 4979 4388 4047 4511 5186
subst 4979 4047 4970 5075 5187
mp 4976 4977 5188
intro 5189
mp 4936 4974 5190
+ 3975 0
= 5192 3986
imp 5193 83
all 5194
imp 5195 83
+ 3997 0
= 5197 4001
imp 5198 83
all 5199
imp 5200 83
+ 4001 8
= 4945 5202
imp 5203 83
all 5204
imp 5205 83
imp 166 5206
imp 5201 5207
+ 4018 0
= 5209 4183
imp 5210 83
all 5211
imp 5212 83
+ 4654 0
+ 4183 8
= 5214 5215
imp 5216 83
all 5217
imp 5218 83
imp 92 5219
imp 5213 5220
all 5221
+ 206 2243
+ 5223 0
= 5224 96
imp 5225 83
all 5226
imp 5227 83
+ 5223 20
+ 5229 0
= 5230 119
imp 5231 83
all 5232
imp 5233 83
imp 92 5234
imp 5228 5235
all 5236
all 5237
spec 128 3983 264
spec 5238 4033 5239
spec 5222 147 5240
spec 5208 20 5241
= 97 234
imp 5243 83
all 5244
imp 5245 83
= 112 3959
imp 5247 83
all 5248
imp 5249 83
+ 3959 8
= 5197 5251
imp 5252 83
all 5253
imp 5254 83
imp 290 5255
imp 5250 5256
= 237 4182
imp 5258 83
all 5259
imp 5260 83
+ 4182 8
= 1674 5262
imp 5263 83
all 5264
imp 5265 83
imp 92 5266
imp 5261 5267
all 5268
spec 2188 3964 2189
spec 5269 9 5270
spec 5257 0 5271
= 20 3964
spec 2197 3964 2198
= 0 234
refl 3964
law 5276
subst 5275 3964 20 264 5277
mp 5273 5274 5278
mp 5246 5272 5279
imp 1861 290
spec 94 9 264
spec 5281 0 5282
subst 271 0 9 264 2207
mp 1857 5283 5284
mp 166 5280 5285
mp 5196 5242 5286
mp 1706 5287 264
mp 4932 5191 5288
mp 4924 4926 5289
intro 5290
mp 1707 1709 5291
mp 105 4917 5292
intro 5293
intro 5294
gen 5295
gen 5296
gen 5297
spec 3974 111 5298
spec 3969 20 5299
spec 3963 0 5300
mp 235 5301 264
mp 260 5302 264
intro 5303
= 3942 206
imp 5305 83
all 5306
imp 5307 83
imp 263 300
imp 3960 5309
imp 5308 5310
+ 3798 0
= 5312 2237
imp 5313 83
all 5314
imp 5315 83
imp 267 158
imp 3965 5317
imp 5316 5318
all 5319
= 249 2249
imp 5321 83
all 5322
imp 5323 83
= 3964 2237
imp 254 158
imp 5325 5326
imp 5324 5327
all 5328
all 5329
= 249 111
imp 5331 83
all 5332
imp 5333 83
= 3964 96
imp 5335 5326
imp 5334 5336
all 5337
all 5338
all 5339
imp 291 284
spec 184 8 264
spec 5341 0 5342
+ 111 234
+ 5344 96
+ 5345 8
s 5346
+ 5347 0
= 5348 5346
imp 5349 83
all 5350
imp 5351 83
+ 96 3964
+ 5353 20
+ 5354 0
spec 143 5355 264
+ 246 111
+ 5357 8
+ 5358 130
+ 5359 0
= 5360 5346
imp 5361 83
all 5362
imp 5363 83
= 5348 5359
imp 5365 83
all 5366
imp 5367 83
+ 207 3959
+ 5369 111
+ 5370 20
s 5371
+ 5372 0
+ 228 207
+ 5374 20
+ 5375 246
= 5373 5376
imp 5377 83
all 5378
imp 5379 83
+ 5376 0
= 5381 8
imp 5382 83
all 5383
imp 5384 83
= 5373 8
imp 5386 83
all 5387
imp 5388 83
imp 5385 5389
imp 5380 5390
+ 206 4182
+ 5392 207
+ 5393 96
s 5394
+ 5395 0
= 5396 20
imp 5397 83
all 5398
imp 5399 83
= 5396 8
imp 5401 83
all 5402
imp 5403 83
imp 92 5404
imp 5400 5405
all 5406
+ 130 96
+ 5408 0
+ 5409 9
s 5355
spec 109 5411 264
spec 5407 5410 5412
spec 5391 5355 5413
+ 5411 1
= 5415 5410
spec 5366 1 264
+ 5347 1
= 5418 0
+ 55 4513
= 0 5359
= 5359 0
+ 55 4642
+ 366 848
+ 51 5424
+ 5423 5425
+ 4642 5424
= 5427 4513
+ 199 1104
+ 367 860
+ 5429 5430
+ 367 4398
= 5431 5432
+ 55 5429
+ 51 5430
+ 5434 5435
+ 55 5432
= 5436 5437
imp 5433 5438
imp 383 5439
+ 384 1114
+ 387 873
+ 5441 5442
= 5443 8
+ 55 5441
+ 51 5442
+ 5445 5446
= 5447 411
imp 5444 5448
imp 383 5449
all 5450
+ 400 1127
+ 403 887
+ 5452 5453
= 5454 8
+ 55 5452
+ 51 5453
+ 5456 5457
= 5458 217
imp 5455 5459
imp 416 5460
all 5461
all 5462
+ 417 2389
+ 5464 96
= 5465 8
+ 55 5464
+ 5467 439
= 5468 217
imp 5466 5469
imp 416 5470
all 5471
all 5472
all 5473
spec 455 4642 468
spec 5474 5424 5475
spec 5463 54 5476
spec 5451 4513 5477
spec 5440 0 5478
mp 383 5479 474
= 4991 4398
= 4993 4401
imp 5481 5482
imp 523 5483
= 5000 411
imp 4999 5485
imp 523 5486
all 5487
+ 1127 887
= 5489 8
+ 55 887
+ 4626 5491
= 5492 217
imp 5490 5493
imp 535 5494
all 5495
all 5496
+ 51 2389
+ 5498 543
= 5499 217
imp 2425 5500
imp 535 5501
all 5502
all 5503
all 5504
spec 559 391 572
spec 5505 848 5506
spec 5497 54 5507
spec 5488 4057 5508
spec 5484 8 5509
mp 523 5510 578
= 5019 4397
= 5021 4446
imp 5512 5513
imp 383 5514
= 5028 411
imp 5027 5516
imp 383 5517
all 5518
+ 1126 886
= 5520 8
+ 1171 935
= 5522 217
imp 5521 5523
imp 416 5524
all 5525
all 5526
spec 2466 847 2467
spec 5527 54 5528
spec 5519 4056 5529
spec 5515 20 5530
mp 383 5531 474
spec 5042 96 5054
mp 383 5533 474
mp 4137 5534 4166
mp 5014 5532 5535
mp 4986 5511 5536
mp 5428 5480 5537
= 9 5425
= 5409 5423
+ 366 5429
= 5358 5541
+ 5541 0
= 5359 5543
imp 1861 5544
imp 5542 5545
= 5375 8
= 5376 11
imp 587 5548
imp 5547 5549
all 5550
+ 2243 206
+ 5552 96
= 5553 8
+ 5553 20
= 5555 11
imp 187 5556
imp 5554 5557
all 5558
all 5559
spec 194 5409 264
spec 5560 9 5561
spec 5551 5423 5562
spec 5546 5425 5563
= 5358 0
+ 51 4642
+ 5566 2348
+ 4642 2347
= 5568 4642
+ 5429 2353
= 5570 5429
+ 51 5429
+ 5572 2357
= 5573 5434
imp 5571 5574
imp 523 5575
+ 5441 2364
= 5577 8
+ 51 5441
+ 5579 2368
= 5580 411
imp 5578 5581
imp 523 5582
all 5583
+ 5452 2376
= 5585 8
+ 51 5452
+ 5587 2380
= 5588 217
imp 5586 5589
imp 535 5590
all 5591
all 5592
+ 51 5464
+ 5594 543
= 5595 217
imp 5466 5596
imp 535 5597
all 5598
all 5599
all 5600
spec 559 4642 572
spec 5601 2347 5602
spec 5593 54 5603
spec 5584 4642 5604
spec 5576 0 5605
mp 523 5606 578
+ 4613 1108
= 5608 4613
imp 2407 5609
imp 690 5610
+ 4619 1118
= 5612 696
imp 1116 5613
imp 690 5614
all 5615
+ 4626 2417
= 5617 217
imp 2416 5618
imp 701 5619
all 5620
all 5621
+ 5498 439
= 5623 217
imp 2425 5624
imp 701 5625
all 5626
all 5627
all 5628
spec 721 391 722
spec 5629 614 5630
spec 5622 1 5631
spec 5616 391 5632
spec 5611 8 5633
mp 690 5634 728
mp 1098 5635 2476
mp 5569 5607 5636
= 5408 5566
+ 376 5429
= 5357 5639
+ 5639 0
= 5358 5641
imp 88 5642
imp 5640 5643
= 5374 8
= 5375 11
imp 187 5646
imp 5645 5647
all 5648
= 5552 8
+ 5552 20
= 5651 11
imp 187 5652
imp 5650 5653
all 5654
all 5655
spec 194 5408 264
spec 5656 0 5657
spec 5649 5566 5658
spec 5644 2348 5659
= 5357 0
+ 2510 2682
+ 2509 1041
= 5663 4642
+ 2516 2687
= 5665 5429
+ 2520 2691
= 5667 5572
imp 5666 5668
imp 690 5669
+ 2527 2697
= 5671 8
+ 2531 2701
= 5673 696
imp 5672 5674
imp 690 5675
all 5676
+ 2539 2708
= 5678 8
+ 2543 2712
= 5680 217
imp 5679 5681
imp 701 5682
all 5683
all 5684
+ 1125 2980
+ 417 5686
+ 5687 96
= 5688 8
+ 51 5687
+ 5690 439
= 5691 217
imp 5689 5692
imp 701 5693
all 5694
all 5695
all 5696
spec 721 2509 722
spec 5697 1041 5698
spec 5685 1 5699
spec 5677 4642 5700
spec 5670 0 5701
mp 690 5702 728
= 5126 1104
+ 2574 866
= 5705 4613
imp 5704 5706
imp 690 5707
+ 2582 879
= 5709 696
imp 5134 5710
imp 690 5711
all 5712
+ 2538 1494
= 5714 8
+ 2591 1497
= 5716 217
imp 5715 5717
imp 701 5718
all 5719
all 5720
+ 5686 96
= 5722 8
+ 51 5686
+ 5724 439
= 5725 217
imp 5723 5726
imp 701 5727
all 5728
all 5729
all 5730
spec 721 2508 722
spec 5731 850 5732
spec 5721 1 5733
spec 5713 391 5734
spec 5708 8 5735
mp 690 5736 728
= 5150 1154
imp 3331 5738
imp 383 5739
= 5155 411
imp 924 5741
imp 383 5742
all 5743
+ 2628 1526
= 5745 217
imp 3340 5746
imp 416 5747
all 5748
all 5749
+ 55 2980
+ 5751 439
= 5752 217
imp 3057 5753
imp 416 5754
all 5755
all 5756
all 5757
spec 455 847 468
spec 5758 849 5759
spec 5750 54 5760
spec 5744 388 5761
spec 5740 20 5762
mp 383 5763 474
mp 907 5764 3354
mp 5121 5737 5765
mp 5664 5703 5766
+ 376 2516
= 246 5768
+ 5768 0
= 5357 5770
imp 992 5771
imp 5769 5772
= 228 8
= 5374 11
imp 3724 5775
imp 5774 5776
all 5777
= 2243 8
+ 2243 20
= 5780 11
imp 187 5781
imp 5779 5782
all 5783
all 5784
spec 194 130 264
spec 5785 96 5786
spec 5778 2510 5787
spec 5773 2682 5788
mp 2657 5789 3151
mp 2813 5790 2886
subst 5661 5662 5566 5767 5791
mp 5638 5660 5792
mp 2479 5793 3184
subst 5565 5567 5423 5637 5794
mp 5540 5564 5795
+ 2941 2683
+ 984 798
= 5798 5424
+ 2946 2688
= 5800 5430
+ 2950 2692
= 5802 5435
imp 5801 5803
imp 690 5804
+ 2956 2698
= 5806 8
+ 2960 2702
= 5808 696
imp 5807 5809
imp 690 5810
all 5811
+ 2967 2709
= 5813 8
+ 2971 2713
= 5815 217
imp 5814 5816
imp 701 5817
all 5818
all 5819
spec 2992 798 2993
spec 5820 1 5821
spec 5812 5424 5822
spec 5805 0 5823
mp 690 5824 728
= 1881 860
= 1883 1787
imp 5826 5827
imp 523 5828
= 1890 411
imp 1889 5830
imp 523 5831
all 5832
+ 887 2375
= 5834 8
+ 890 2754
= 5836 217
imp 5835 5837
imp 535 5838
all 5839
all 5840
spec 3324 614 3325
spec 5841 54 5842
spec 5833 848 5843
spec 5829 8 5844
mp 523 5845 578
= 1911 916
imp 3038 5847
imp 690 5848
= 1918 696
imp 1917 5850
imp 690 5851
all 5852
+ 935 2450
= 5854 217
imp 3049 5855
imp 701 5856
all 5857
all 5858
+ 3058 439
= 5860 217
imp 3057 5861
imp 701 5862
all 5863
all 5864
all 5865
spec 721 847 722
spec 5866 385 5867
spec 5859 1 5868
spec 5853 847 5869
spec 5849 20 5870
mp 690 5871 728
mp 1904 5872 3074
mp 1876 5846 5873
mp 5799 5825 5874
= 835 3082
imp 187 5876
imp 3081 5877
spec 4770 2941 4771
spec 5878 2683 5879
mp 3079 5880 3105
mp 2812 5881 2937
subst 4721 5797 5425 5875 5882
subst 1861 1870 5425 5883 4777
mp 5539 5796 5884
subst 5422 5426 5420 5538 5885
refl 5410
law 5887
subst 5421 5410 5420 5886 5888
+ 5420 3190
+ 4513 2347
= 5891 4513
+ 5432 2353
= 5893 5432
+ 5437 3192
= 5895 5437
imp 5894 5896
imp 383 5897
+ 387 4408
+ 5899 2364
= 5900 8
+ 55 5899
+ 5902 3198
= 5903 411
imp 5901 5904
imp 383 5905
all 5906
+ 403 4419
+ 5908 2376
= 5909 8
+ 55 5908
+ 5911 3205
= 5912 217
imp 5910 5913
imp 416 5914
all 5915
all 5916
+ 2387 4044
+ 1125 5918
+ 420 5919
+ 5920 96
= 5921 8
+ 55 5920
+ 5923 439
= 5924 217
imp 5922 5925
imp 416 5926
all 5927
all 5928
all 5929
spec 455 4513 468
spec 5930 2347 5931
spec 5917 54 5932
spec 5907 4513 5933
spec 5898 0 5934
mp 383 5935 474
= 4399 4398
= 4402 4401
imp 5937 5938
imp 383 5939
= 4412 411
imp 4410 5941
imp 383 5942
all 5943
+ 4419 2375
= 5945 8
+ 4422 2417
= 5947 217
imp 5946 5948
imp 416 5949
all 5950
all 5951
+ 5919 96
= 5953 8
+ 55 5919
+ 5955 439
= 5956 217
imp 5954 5957
imp 416 5958
all 5959
all 5960
all 5961
spec 455 4057 468
spec 5962 614 5963
spec 5952 54 5964
spec 5944 4057 5965
spec 5940 8 5966
mp 383 5967 474
= 4444 4397
= 4447 4446
imp 5969 5970
imp 383 5971
= 4455 411
imp 4453 5973
imp 383 5974
all 5975
+ 4418 434
= 5977 8
+ 4463 2450
= 5979 217
imp 5978 5980
imp 416 5981
all 5982
all 5983
+ 5918 96
= 5985 8
+ 55 5918
+ 5987 439
= 5988 217
imp 5986 5989
imp 416 5990
all 5991
all 5992
all 5993
spec 455 4056 468
spec 5994 385 5995
spec 5984 54 5996
spec 5976 4056 5997
spec 5972 20 5998
mp 383 5999 474
spec 4482 96 4505
mp 383 6001 474
mp 4478 6002 4508
mp 4439 6000 6003
mp 4392 5968 6004
mp 5892 5936 6005
= 5411 5420
+ 366 5432
= 5347 6008
+ 6008 0
= 5418 6010
imp 1218 6011
imp 6009 6012
= 5372 8
+ 5372 1
= 6015 11
imp 1218 6016
imp 6014 6017
all 6018
= 5395 8
+ 5395 20
= 6021 11
imp 187 6022
imp 6020 6023
all 6024
all 6025
spec 194 5411 264
spec 6026 1 6027
spec 6019 5420 6028
spec 6013 3190 6029
= 5347 0
+ 54 5355
+ 54 5346
= 6033 0
+ 2941 2343
+ 984 1216
= 6036 4513
+ 2946 2352
= 6038 5432
+ 2950 2359
= 6040 5437
imp 6039 6041
imp 523 6042
+ 2956 2363
= 6044 8
+ 2960 3197
= 6046 411
imp 6045 6047
imp 523 6048
all 6049
+ 2967 2374
= 6051 8
+ 2971 3204
= 6053 217
imp 6052 6054
imp 535 6055
all 6056
all 6057
spec 3294 1216 3295
spec 6058 54 6059
spec 6050 4513 6060
spec 6043 0 6061
mp 523 6062 578
= 4549 4398
= 4551 4401
imp 6064 6065
imp 523 6066
= 4558 411
imp 4557 6068
imp 523 6069
all 6070
+ 887 1127
= 6072 8
+ 890 1130
= 6074 217
imp 6073 6075
imp 535 6076
all 6077
all 6078
spec 3324 391 3325
spec 6079 54 6080
spec 6071 4057 6081
spec 6067 8 6082
mp 523 6083 578
= 4108 4397
= 4573 4446
imp 6085 6086
imp 523 6087
= 4578 411
imp 4116 6089
imp 523 6090
all 6091
+ 886 1126
= 6093 8
+ 935 1171
= 6095 217
imp 6094 6096
imp 535 6097
all 6098
all 6099
spec 3065 388 3066
spec 6100 54 6101
spec 6092 4056 6102
spec 6088 20 6103
mp 523 6104 578
spec 4142 96 4155
mp 523 6106 578
mp 4137 6107 4166
mp 4101 6105 6108
mp 4544 6084 6109
mp 6037 6063 6110
= 5355 2343
= 5346 0
= 6033 3082
imp 6113 6114
imp 3081 6115
= 5371 0
+ 54 5371
= 6118 11
imp 6117 6119
imp 991 6120
all 6121
spec 1002 5355 1003
spec 6122 2941 6123
spec 6116 2343 6124
mp 3079 6125 3105
= 5354 2346
= 5345 2481
= 5346 2483
imp 88 6129
imp 6128 6130
= 5370 8
= 5371 11
imp 187 6133
imp 6132 6134
all 6135
= 5393 8
+ 5393 20
= 6138 11
imp 187 6139
imp 6137 6140
all 6141
all 6142
spec 194 5354 264
spec 6143 0 6144
spec 6136 2346 6145
spec 6131 2348 6146
= 5345 0
+ 366 389
+ 51 6149
+ 6150 2942
+ 6149 735
= 6152 1216
+ 367 405
+ 6154 2947
= 6155 2352
+ 51 6154
+ 6157 2951
= 6158 2356
imp 6156 6159
imp 690 6160
+ 387 422
+ 6162 2957
= 6163 8
+ 51 6162
+ 6165 2961
= 6166 696
imp 6164 6167
imp 690 6168
all 6169
+ 417 1126
+ 403 6171
+ 6172 2968
= 6173 8
+ 51 6172
+ 6175 2972
= 6176 217
imp 6174 6177
imp 701 6178
all 6179
all 6180
+ 433 2388
+ 420 6182
+ 6183 96
= 6184 8
+ 51 6183
+ 6186 439
= 6187 217
imp 6185 6188
imp 701 6189
all 6190
all 6191
all 6192
spec 721 6149 722
spec 6193 735 6194
spec 6181 1 6195
spec 6170 1216 6196
spec 6161 0 6197
mp 690 6198 728
+ 389 386
= 6200 391
+ 405 402
= 6202 1104
+ 55 405
+ 6204 626
= 6205 1107
imp 6203 6206
imp 383 6207
+ 422 419
= 6209 8
+ 55 422
+ 6211 636
= 6212 411
imp 6210 6213
imp 383 6214
all 6215
+ 6171 435
= 6217 8
+ 55 6171
+ 6219 644
= 6220 217
imp 6218 6221
imp 416 6222
all 6223
all 6224
+ 6182 96
= 6226 8
+ 55 6182
+ 6228 439
= 6229 217
imp 6227 6230
imp 416 6231
all 6232
all 6233
all 6234
spec 455 389 468
spec 6235 386 6236
spec 6225 54 6237
spec 6216 391 6238
spec 6208 8 6239
mp 383 6240 474
+ 490 489
= 6242 1154
imp 2440 6243
imp 523 6244
+ 499 498
= 6246 411
imp 1161 6247
imp 523 6248
all 6249
+ 51 1126
+ 6251 508
= 6252 217
imp 2449 6253
imp 535 6254
all 6255
all 6256
+ 51 2388
+ 6258 543
= 6259 217
imp 2458 6260
imp 535 6261
all 6262
all 6263
all 6264
spec 559 388 572
spec 6265 385 6266
spec 6257 54 6267
spec 6250 388 6268
spec 6245 20 6269
mp 523 6270 578
mp 1147 6271 2475
mp 6201 6241 6272
mp 6153 6199 6273
= 5353 6150
+ 376 6154
= 5344 6276
+ 6276 0
= 5345 6278
imp 986 6279
imp 6277 6280
= 5369 8
= 5370 11
imp 992 6283
imp 6282 6284
all 6285
= 5392 8
+ 5392 20
= 6288 11
imp 187 6289
imp 6287 6290
all 6291
all 6292
spec 194 5353 264
spec 6293 20 6294
spec 6286 6150 6295
spec 6281 2942 6296
= 5344 0
+ 2682 5425
+ 1041 5424
= 6300 6149
+ 2687 5430
= 6302 6154
+ 2691 5435
= 6304 6157
imp 6303 6305
imp 690 6306
+ 2697 5442
= 6308 8
+ 2701 5446
= 6310 696
imp 6309 6311
imp 690 6312
all 6313
+ 2708 5453
= 6315 8
+ 2712 5457
= 6317 217
imp 6316 6318
imp 701 6319
all 6320
all 6321
spec 2730 5424 2731
spec 6322 1 6323
spec 6314 6149 6324
spec 6307 0 6325
mp 690 6326 728
+ 850 848
= 6328 389
+ 862 860
= 6330 405
+ 866 1787
= 6332 6204
imp 6331 6333
imp 523 6334
+ 875 873
= 6336 8
+ 879 1795
= 6338 411
imp 6337 6339
imp 523 6340
all 6341
+ 1494 887
= 6343 8
+ 1497 5491
= 6345 217
imp 6344 6346
imp 535 6347
all 6348
all 6349
spec 2768 848 2769
spec 6350 54 6351
spec 6342 389 6352
spec 6335 8 6353
mp 523 6354 578
+ 917 916
= 6356 490
imp 2614 6357
imp 690 6358
+ 926 925
= 6360 696
imp 1823 6361
imp 690 6362
all 6363
+ 1526 935
= 6365 217
imp 2627 6366
imp 701 6367
all 6368
all 6369
spec 2799 847 2800
spec 6370 1 6371
spec 6364 388 6372
spec 6359 20 6373
mp 690 6374 728
mp 1810 6375 2653
mp 6329 6355 6376
mp 6301 6327 6377
= 3964 5425
= 5344 2816
imp 4279 6380
imp 2815 6381
= 3959 0
= 5369 11
imp 6383 6384
imp 1551 6385
all 6386
spec 2829 3964 2830
spec 6387 2682 6388
spec 6382 5425 6389
mp 2813 6390 2886
+ 2683 2941
+ 798 984
= 6393 5424
+ 2688 2946
= 6395 5430
+ 2692 2950
= 6397 5435
imp 6396 6398
imp 690 6399
+ 2698 2956
= 6401 8
+ 2702 2960
= 6403 696
imp 6402 6404
imp 690 6405
all 6406
+ 2709 2967
= 6408 8
+ 2713 2971
= 6410 217
imp 6409 6411
imp 701 6412
all 6413
all 6414
+ 433 3628
+ 420 6416
+ 6417 96
= 6418 8
+ 51 6417
+ 6420 439
= 6421 217
imp 6419 6422
imp 701 6423
all 6424
all 6425
all 6426
spec 721 798 722
spec 6427 984 6428
spec 6415 1 6429
spec 6407 5424 6430
spec 6400 0 6431
mp 690 6432 728
+ 614 848
= 6434 848
+ 623 860
= 6436 860
+ 627 865
= 6438 1787
imp 6437 6439
imp 383 6440
+ 633 873
= 6442 8
+ 637 878
= 6444 411
imp 6443 6445
imp 383 6446
all 6447
+ 2375 887
= 6449 8
+ 2754 890
= 6451 217
imp 6450 6452
imp 416 6453
all 6454
all 6455
+ 6416 96
= 6457 8
+ 55 6416
+ 6459 439
= 6460 217
imp 6458 6461
imp 416 6462
all 6463
all 6464
all 6465
spec 455 614 468
spec 6466 848 6467
spec 6456 54 6468
spec 6448 848 6469
spec 6441 8 6470
mp 383 6471 474
= 4325 859
+ 669 916
= 6474 916
imp 6473 6475
imp 690 6476
+ 677 925
= 6478 696
imp 4333 6479
imp 690 6480
all 6481
+ 434 886
= 6483 8
+ 2450 935
= 6485 217
imp 6484 6486
imp 701 6487
all 6488
all 6489
+ 51 3628
+ 6491 439
= 6492 217
imp 3698 6493
imp 701 6494
all 6495
all 6496
all 6497
spec 721 385 722
spec 6498 847 6499
spec 6490 1 6500
spec 6482 847 6501
spec 6477 20 6502
mp 690 6503 728
spec 4348 96 4360
mp 690 6505 728
mp 523 6506 578
mp 4320 6504 6507
mp 6435 6472 6508
mp 6394 6433 6509
= 20 2888
+ 2888 0
= 234 6512
imp 1008 6513
imp 6511 6514
spec 4372 2683 4373
spec 6515 2941 6516
mp 2812 6517 2937
mp 3079 6518 3105
subst 4279 6392 5425 6510 6519
mp 6379 6391 6520
subst 6298 6299 6150 6378 6521
mp 6275 6297 6522
mp 3078 6523 3148
subst 6148 6151 2346 6274 6524
mp 6127 6147 6525
mp 2479 6526 3184
subst 6113 2349 2343 2478 6527
mp 6112 6126 6528
subst 6034 6035 5420 6111 6529
spec 197 5355 264
subst 6031 6032 5420 6530 6531
mp 6007 6030 6532
mp 3227 6533 3759
subst 5419 5890 5420 6006 6534
subst 5419 5420 5410 5889 6535
mp 5416 5417 6536
intro 6537
mp 5368 5414 6538
+ 5358 0
= 6540 5345
imp 6541 83
all 6542
imp 6543 83
+ 5375 0
= 6545 5370
imp 6546 83
all 6547
imp 6548 83
+ 5370 8
= 5381 6550
imp 6551 83
all 6552
imp 6553 83
imp 290 6554
imp 6549 6555
+ 5553 0
= 6557 5393
imp 6558 83
all 6559
imp 6560 83
+ 5555 0
+ 5393 8
= 6562 6563
imp 6564 83
all 6565
imp 6566 83
imp 92 6567
imp 6561 6568
all 6569
+ 3798 2237
+ 6571 111
+ 6572 0
= 6573 96
imp 6574 83
all 6575
imp 6576 83
+ 6572 20
+ 6578 0
= 6579 119
imp 6580 83
all 6581
imp 6582 83
imp 92 6583
imp 6577 6584
all 6585
all 6586
spec 128 5409 264
spec 6587 5354 6588
spec 6570 9 6589
spec 6556 0 6590
+ 5357 0
= 6592 5344
imp 6593 83
all 6594
imp 6595 83
+ 5374 0
= 6597 5369
imp 6598 83
all 6599
imp 6600 83
+ 5369 8
= 6545 6602
imp 6603 83
all 6604
imp 6605 83
imp 92 6606
imp 6601 6607
+ 5552 0
= 6609 5392
imp 6610 83
all 6611
imp 6612 83
+ 5651 0
+ 5392 8
= 6614 6615
imp 6616 83
all 6617
imp 6618 83
imp 92 6619
imp 6613 6620
all 6621
+ 6571 0
= 6623 96
imp 6624 83
all 6625
imp 6626 83
+ 6571 20
+ 6628 0
= 6629 119
imp 6630 83
all 6631
imp 6632 83
imp 92 6633
imp 6627 6634
all 6635
all 6636
spec 128 5408 264
spec 6637 5353 6638
spec 6622 0 6639
spec 6608 20 6640
= 112 234
imp 6642 83
all 6643
imp 6644 83
= 237 8
imp 6646 83
all 6647
imp 6648 83
= 6597 1662
imp 6650 83
all 6651
imp 6652 83
imp 6649 6653
imp 233 6654
+ 5780 0
+ 206 8
= 6656 6657
imp 6658 83
all 6659
imp 6660 83
imp 92 6661
imp 5308 6662
all 6663
= 5312 96
imp 6665 83
all 6666
imp 6667 83
+ 3798 20
+ 6669 0
= 6670 119
imp 6671 83
all 6672
imp 6673 83
imp 92 6674
imp 6668 6675
all 6676
all 6677
spec 128 130 264
spec 6678 96 6679
spec 6664 96 6680
spec 6655 3964 6681
mp 5334 6682 264
= 96 3964
imp 992 6649
spec 94 96 264
spec 6685 3964 6686
subst 5275 3964 96 264 5277
mp 6684 6687 6688
mp 6645 6683 6689
mp 6596 6641 6690
spec 93 20 1692
mp 254 6692 264
mp 284 6691 6693
mp 6544 6591 6694
mp 166 6695 264
mp 5364 6539 6696
mp 5352 5356 6697
intro 6698
mp 182 5343 6699
intro 6700
intro 6701
intro 6702
gen 6703
gen 6704
gen 6705
gen 6706
spec 5340 111 6707
spec 5330 96 6708
spec 5320 20 6709
spec 5311 8 6710
mp 233 6711 264
mp 235 6712 264
mp 244 6713 264
mp 259 264 6714
mp 260 5304 6715
intro 6716
mp 233 264 264
mp 244 6717 6718
intro 6719
mp 235 6720 6718
mp 263 264 6721
intro 6722
mp 262 3958 6723
intro 6724
dne 6725
intro 6726
imp 261 83
imp 255 6728
mp 261 264 264
intro 6730
intro 6731
mp 6729 264 6732
intro 6733
dne 6734
mp 261 6727 6735
intro 6736
mp 255 264 264
intro 6738
intro 6739
mp 6729 264 6740
intro 6741
dne 6742
mp 255 6737 6743
intro 6744
imp 248 83
imp 245 6746
mp 248 264 264
intro 6748
intro 6749
mp 6747 264 6750
intro 6751
dne 6752
mp 248 6745 6753
intro 6754
mp 245 264 264
intro 6756
intro 6757
mp 6747 264 6758
intro 6759
dne 6760
mp 245 6755 6761
intro 6762
imp 243 83
imp 236 6764
mp 243 264 264
intro 6766
intro 6767
mp 6765 264 6768
intro 6769
dne 6770
mp 243 6763 6771
intro 6772
mp 236 264 264
intro 6774
intro 6775
mp 6765 264 6776
intro 6777
dne 6778
mp 236 6773 6779
intro 6780
intro 6781
intro 6782
gen 6783
gen 6784
gen 6785
gen 6786
gen 6787
intro 6788
* 2237 8
+ 6790 207
* 206 8
+ 6792 111
+ 6791 6793
= 6794 0
* 208 0
+ 6796 210
+ 2237 206
* 6798 8
+ 6799 341
= 6800 0
+ 70 210
* 96 8
+ 6803 341
+ 6803 0
= 6804 6805
refl 6802
law 6807
subst 6806 210 8 264 6808
+ 64 341
= 6800 6810
refl 6797
law 6812
subst 6811 208 20 264 6813
subst 6801 6802 217 6809 6814
* 0 207
* 0 206
+ 6817 2269
+ 6816 6818
= 0 6800
+ 6816 6817
+ 6821 2269
* 8 206
* 8 2237
+ 6823 6824
+ 6825 0
+ 6824 0
+ 6823 6827
= 6826 6828
* 20 2237
+ 6830 8
+ 6831 0
+ 6830 11
= 6832 6833
all 6834
spec 26 6816 264
spec 6835 6817 6836
spec 6829 2269 6837
+ 6821 210
+ 6825 341
= 6840 6826
+ 0 207
= 237 6842
spec 18 111 264
spec 6843 96 6844
refl 6839
law 6846
subst 6841 210 2269 6845 6847
+ 0 341
= 6800 6849
= 6799 0
* 2316 0
+ 206 2237
* 6853 8
= 6854 0
+ 214 212
+ 6792 6790
= 6857 0
+ 6816 212
+ 6823 6790
+ 6823 0
= 6860 6861
* 2237 0
* 0 2237
= 6863 6864
spec 66 206 264
spec 6865 0 6866
refl 6859
law 6868
subst 6862 212 6817 6867 6869
+ 0 6790
= 6857 6871
= 212 6817
spec 66 207 264
spec 6873 0 6874
refl 6856
law 6876
subst 6872 214 6816 6875 6877
subst 6858 6859 6821 6870 6878
* 6853 0
+ 212 6863
= 6880 6881
+ 2237 8
* 6883 0
+ 6863 59
= 6884 6885
all 6886
spec 80 207 264
spec 6887 206 6888
spec 6882 0 6889
subst 6855 6856 6821 6879 6890
= 6799 64
+ 0 2237
= 2238 6893
spec 18 206 264
spec 6894 207 6895
refl 6796
law 6897
subst 6892 208 2316 6896 6898
subst 6851 6852 6821 6891 6899
subst 6850 6796 6821 6900 6813
subst 6801 6839 6822 6848 6901
subst 6801 6822 6819 6838 6902
subst 6820 6797 6819 6903 6813
+ 6817 111
+ 6816 96
+ 6905 6906
+ 6824 207
+ 6823 111
+ 6908 6909
= 6910 0
+ 6816 2269
+ 6817 6912
+ 6824 6861
= 6914 6828
* 20 2249
+ 6916 11
+ 6916 0
+ 8 6918
= 6917 6919
all 6920
spec 37 6817 264
spec 6921 6816 6922
spec 6915 2269 6923
+ 111 6906
+ 6817 6925
+ 207 6909
+ 6824 6927
= 6928 6827
= 6927 0
+ 6816 210
+ 6823 341
= 6932 6861
refl 6931
law 6934
subst 6933 210 2269 6845 6935
+ 207 6861
+ 6823 237
= 6937 6938
+ 206 11
+ 8 2174
= 6940 6941
all 6942
spec 37 111 264
spec 6943 6816 6944
spec 6939 96 6945
subst 6930 6931 6912 6936 6946
refl 6926
law 6948
subst 6929 6925 6912 6947 6949
+ 6908 0
+ 6824 237
= 6951 6952
+ 6916 8
+ 6954 0
= 6955 6917
all 6956
spec 26 6817 264
spec 6957 111 6958
spec 6953 6906 6959
subst 6911 6926 6913 6950 6960
subst 6911 6913 6819 6924 6961
+ 6905 215
+ 6908 6793
= 6964 6951
+ 0 111
= 6793 6966
refl 215
law 6968
subst 6967 214 6816 6875 6969
refl 6963
law 6971
subst 6965 215 6906 6970 6972
+ 0 6793
= 6794 6974
= 6791 6842
refl 213
law 6977
subst 6976 212 6817 6867 6978
refl 216
law 6980
subst 6975 213 6905 6979 6981
subst 6795 6963 6907 6973 6982
subst 6795 6907 6819 6962 6983
subst 6795 6819 6797 6904 6984
subst 6795 6797 217 6815 6985
intro 6986
intro 6987
gen 6988
gen 6989
gen 6990
gen 6991
gen 6992
gen 6993
gen 6994
mp 227 6789 6995
intro 6996
+ 384 8
= 0 6998
= 6998 0
spec 6 0 264
= 6998 16
refl 200
law 7003
subst 7002 199 1 769 7004
subst 7000 5 0 7001 7005
subst 6999 200 0 7006 7004
subst 187 0 200 7007 264
intro 7008
gen 7009
gen 7010
gen 7011
mp 205 6997 7012
intro 7013
+ 0 54
spec 18 0 264
spec 17 54 7016
= 0 3964
= 3964 0
s 2
s 759
= 7021 147
refl 7020
law 7023
subst 7022 2 0 802 7024
addS 0 1
law 7026
subst 7019 7020 147 7025 7027
refl 7015
law 7029
subst 7018 7015 147 7028 7030
subst 1857 7015 196 7017 7031
gen 7032
mp 198 7014 7033
intro 7034
= 210 0
+ 8 20
= 2278 28
refl 7037
law 7039
subst 7038 20 0 264 7040
+ 0 96
= 210 7042
refl 188
law 7044
subst 7043 96 8 264 7045
subst 7036 7037 11 7041 7046
intro 7047
intro 7048
gen 7049
gen 7050
gen 7051
gen 7052
mp 195 7035 7053
intro 7054
mp 2266 2268 264
mp 166 264 7056
intro 7057
dne 7058
intro 7059
gen 7060
gen 7061
mp 185 7055 7062
intro 7063
imp 271 83
spec 169 0 264
spec 168 8 7066
imp 105 83
imp 7068 284
spec 160 8 264
spec 7069 0 7070
mp 154 7071 264
mp 158 7067 7072
mp 92 264 2209
intro 7074
mp 7065 7073 7075
intro 7076
gen 7077
gen 7078
mp 181 7064 7079
intro 7080
= 131 20
imp 7082 83
all 7083
imp 7084 83
spec 143 8 264
imp 92 290
imp 253 7087
= 229 20
imp 7089 83
all 7090
imp 7091 83
imp 92 295
imp 7092 7093
all 7094
spec 109 9 264
spec 7095 0 7096
spec 7088 8 7097
imp 187 83
imp 7099 290
imp 105 7100
spec 169 8 264
spec 7101 0 7102
mp 92 7103 264
mp 162 7104 264
mp 166 7098 7105
mp 158 7106 264
mp 7085 7086 7107
intro 7108
dne 7109
intro 7110
intro 7111
gen 7112
gen 7113
mp 174 7081 7114
intro 7115
spec 152 0 264
mp 146 7117 264
= 229 96
imp 7119 83
all 7120
imp 7121 83
spec 7120 0 264
+ 228 8
= 7124 0
= 0 117
refl 119
law 7127
subst 7126 119 20 264 7128
refl 20
law 7130
subst 266 20 119 7129 7131
= 7124 112
subst 254 8 147 264 2201
+ 54 7042
+ 96 147
+ 111 9
= 0 7137
= 7137 0
+ 96 196
+ 111 1870
= 7141 0
+ 54 97
+ 54 1651
= 7144 196
= 112 6966
spec 18 96 264
spec 7146 0 7147
refl 7143
law 7149
subst 7145 97 7042 7148 7150
+ 111 196
+ 54 112
= 7152 7153
+ 207 11
+ 8 237
= 7155 7156
all 7157
spec 37 96 264
spec 7158 54 7159
spec 7154 0 7160
subst 7142 7143 7135 7151 7161
= 7137 112
refl 7136
law 7164
subst 7163 147 196 7032 7165
subst 7139 7140 7135 7162 7166
subst 7138 7136 7135 7167 7165
+ 836 0
+ 993 8
= 7170 0
+ 993 0
= 7172 7153
+ 1870 0
+ 54 11
= 7174 7175
all 7176
spec 26 54 264
spec 7177 96 7178
spec 7173 0 7179
subst 7171 7143 7135 7151 7180
= 7124 16
spec 7146 54 7147
= 0 4182
= 4182 0
s 2847
+ 111 1
s 7187
= 7188 147
refl 7186
law 7190
subst 7189 2847 96 2849 7191
addS 96 1
law 7193
subst 7185 7186 246 7192 7194
refl 3959
law 7196
subst 7184 3959 246 7195 7197
subst 593 3959 836 7183 7198
refl 249
law 7200
subst 7182 246 836 7199 7201
subst 7125 7169 7135 7181 7202
subst 7125 7135 7136 7168 7203
subst 7133 147 8 7134 7204
subst 7125 119 20 7132 7205
mp 250 7123 7206
intro 7207
mp 7122 264 7208
intro 7209
gen 7210
mp 150 7118 7211
intro 7212
dne 7213
mp 253 264 7214
intro 7215
= 96 97
subst 271 0 1 264 2207
= 0 2847
refl 1054
law 7220
subst 7219 1054 20 1056 7221
subst 7217 1 0 7218 7222
subst 986 28 8 264 7223
mp 40 264 7224
intro 7225
dne 7226
mp 253 264 7227
intro 7228
mp 146 7216 7229
intro 7230
dne 7231
mp 253 264 7232
intro 7233
gen 7234
mp 91 264 7235
intro 7236
dne 7237
intro 7238
intro 7239
gen 7240
gen 7241
mp 170 7116 7242
intro 7243
imp 182 4850
all 7245
imp 160 7246
all 7247
imp 86 83
= 11 1
imp 7250 83
all 7251
imp 7252 83
imp 7249 7253
all 7254
ind 160
spec 86 0 264
mp 86 264 7257
intro 7258
dne 7259
intro 7260
gen 7261
mp 7255 7256 7262
= 28 246
imp 7264 83
all 7265
imp 7266 83
= 11 228
imp 7268 83
all 7269
imp 7270 83
spec 137 0 264
spec 136 20 7272
imp 2196 83
imp 7274 300
spec 7275 0 264
= 229 9
imp 7277 83
all 7278
imp 7279 83
imp 2196 7280
spec 137 20 264
spec 7281 0 7282
mp 105 7283 264
subst 295 147 8 7134 7284
mp 253 264 7285
intro 7286
mp 7068 7276 7287
mp 284 7273 7288
subst 7271 147 8 7134 7289
mp 7267 264 7290
intro 7291
gen 7292
mp 150 7118 7293
intro 7294
dne 7295
mp 4850 264 7296
intro 7297
= 11 246
imp 7299 83
all 7300
imp 7301 83
spec 86 9 264
subst 7302 1 0 7218 7303
mp 4850 264 7304
intro 7305
mp 146 7298 7306
intro 7307
dne 7308
intro 7309
gen 7310
intro 7311
gen 7312
mp 7248 7263 7313
mp 161 7244 7314
intro 7315
= 147 1
imp 7317 83
= 9 147
imp 7319 83
all 7320
imp 7321 83
imp 7318 7322
imp 152 7323
all 7324
imp 1583 83
= 1 147
imp 7327 83
all 7328
imp 7329 83
imp 7326 7330
ind 152
mp 1583 264 1589
intro 7333
dne 7334
intro 7335
mp 7331 7332 7336
= 147 147
spec 7320 0 264
refl 147
law 7340
mp 7338 7339 7341
intro 7342
intro 7343
intro 7344
gen 7345
mp 7325 7337 7346
mp 153 7316 7347
intro 7348
nz 0
law 7350
+ 8 147
= 7352 759
+ 0 9
= 7354 2
= 9 1
imp 7355 7356
+ 0 130
= 7358 16
= 130 8
imp 7359 7360
all 7361
spec 49 147 264
spec 7362 1 7363
spec 7357 8 7364
= 3983 0
+ 130 8
= 7367 0
= 0 1054
refl 759
law 7370
subst 7369 759 8 761 7371
subst 7368 8 759 7372 264
+ 54 16
= 0 7367
+ 835 8
= 7376 0
+ 54 21
= 7378 196
= 28 45
spec 18 8 264
spec 7380 0 7381
refl 7175
law 7383
subst 7379 11 16 7382 7384
+ 835 0
+ 54 28
= 7386 7387
spec 7177 8 7178
spec 7388 0 7389
subst 7377 7175 7374 7385 7390
= 7367 16
spec 7380 54 7381
s 1054
= 7394 147
refl 7021
law 7396
subst 7395 759 8 761 7397
addS 8 1
law 7399
subst 4279 7021 9 7398 7400
subst 5275 3964 9 7401 5277
subst 1861 3964 1870 7393 7402
refl 10
law 7404
subst 7392 9 1870 7403 7405
subst 7368 7174 7374 7391 7406
subst 7375 10 7374 7407 7405
+ 8 196
+ 20 1870
= 7410 0
+ 20 196
= 7412 7387
+ 96 11
+ 8 97
= 7414 7415
all 7416
spec 37 8 264
spec 7417 54 7418
spec 7413 0 7419
subst 7411 7175 7374 7385 7420
= 3983 28
refl 7352
law 7423
subst 7422 147 196 7032 7424
subst 7366 7409 7374 7421 7425
subst 7366 7374 10 7408 7426
subst 7366 10 759 7373 7427
mp 7353 7365 7428
mp 7317 7351 7429
mp 83 264 7430
intro 7431
gen 7432
mp 141 264 7433
intro 7434
dne 7435
intro 7436
gen 7437
mp 144 7349 7438
intro 7439
= 249 130
imp 7441 83
all 7442
imp 7443 83
spec 7442 0 264
+ 246 8
= 7446 147
= 0 119
refl 28
law 7449
subst 7448 28 8 264 7450
subst 254 8 28 7451 2201
= 7446 0
+ 54 45
s 28
s 119
= 0 7456
= 7456 0
+ 45 54
+ 8 96
+ 7460 54
= 7461 0
+ 0 835
= 7409 7175
spec 37 0 264
spec 36 54 7465
spec 7464 20 7466
+ 0 234
+ 8 3959
= 7469 11
= 97 7042
spec 18 20 264
spec 7471 54 7472
refl 7468
law 7474
subst 7470 234 835 7473 7475
+ 7460 0
= 7477 7415
spec 26 0 264
spec 25 20 7479
spec 7478 54 7480
subst 7462 7468 7463 7476 7481
subst 7462 7463 7454 7467 7482
s 45
= 0 7461
+ 45 1
s 7486
+ 7460 1
s 7488
= 7489 147
add0 45
law 7491
refl 7487
law 7493
subst 7490 7486 45 7492 7494
addS 45 1
law 7496
subst 7462 7487 7484 7495 7497
refl 7459
law 7499
subst 7485 7459 7484 7498 7500
= 7456 147
spec 7471 0 7472
refl 7455
law 7504
subst 7502 28 45 7503 7505
subst 7458 7484 7459 7501 7506
subst 7458 7459 7454 7483 7507
subst 7457 7455 7454 7508 7505
+ 836 8
= 7510 0
+ 54 119
= 7512 196
refl 7387
law 7514
subst 7513 28 45 7503 7515
= 7169 7143
spec 7177 20 7178
spec 7517 0 7518
subst 7511 7387 7454 7516 7519
= 7446 16
= 0 3959
= 7186 147
refl 7394
law 7524
subst 7523 1054 20 1056 7525
addS 20 1
law 7527
subst 6383 7394 130 7526 7528
refl 234
law 7530
subst 7522 234 130 7529 7531
subst 587 234 835 7473 7532
refl 131
law 7534
subst 7521 130 835 7533 7535
subst 7453 7386 7454 7520 7536
subst 7453 7454 7455 7509 7537
subst 7447 28 8 7452 7538
mp 132 7445 7539
intro 7540
mp 7444 264 7541
intro 7542
gen 7543
mp 91 264 7544
intro 7545
dne 7546
intro 7547
gen 7548
gen 7549
mp 138 7440 7550
intro 7551
= 3823 117
imp 7553 83
all 7554
imp 7555 83
= 3835 2298
imp 7557 83
all 7558
imp 7559 83
+ 2298 11
= 7561 117
spec 7558 11 264
+ 2492 21
= 7564 7042
= 0 2179
refl 1662
law 7567
subst 7566 1662 111 264 7568
refl 111
law 7570
subst 267 111 1662 7569 7571
= 7564 2180
= 0 1651
refl 97
law 7575
subst 7574 97 20 264 7576
subst 266 20 97 7577 7131
= 7564 0
+ 96 207
+ 8 7580
+ 0 7581
+ 1662 97
+ 2179 1651
= 0 7584
= 7584 0
+ 8 207
+ 7587 7042
+ 20 206
+ 8 111
+ 7589 7590
= 7591 0
+ 0 7580
+ 8 7593
spec 7417 0 7418
spec 35 7580 7595
+ 207 7042
+ 8 7597
+ 206 7590
+ 20 7599
= 7600 28
= 7599 0
+ 0 2298
+ 8 2492
= 7604 11
+ 0 206
= 2174 7606
spec 18 207 264
spec 7607 96 7608
refl 7603
law 7610
subst 7605 2298 7580 7609 7611
+ 2237 11
+ 8 2238
= 7613 7614
all 7615
spec 37 207 264
spec 7616 0 7617
spec 6942 96 7618
subst 7602 7603 7593 7612 7619
refl 7598
law 7621
subst 7601 7597 7593 7620 7622
+ 7589 0
+ 20 2174
= 7624 7625
+ 119 0
= 7627 7414
all 7628
spec 26 8 264
spec 7629 207 7630
spec 7626 7042 7631
subst 7592 7598 7594 7623 7632
subst 7592 7594 7582 7596 7633
+ 7587 97
+ 7589 1651
= 7636 7624
refl 7635
law 7638
subst 7637 97 7042 7148 7639
+ 0 1651
= 7584 7641
spec 7607 8 7608
refl 7583
law 7644
subst 7642 1662 7587 7643 7645
subst 7586 7635 7588 7640 7646
subst 7586 7588 7582 7634 7647
subst 7585 7583 7582 7648 7645
+ 7580 16
+ 111 206
+ 7651 7037
= 7652 0
+ 0 7587
+ 96 7654
+ 8 7589
+ 111 7656
= 7657 0
+ 96 7587
+ 0 7659
+ 111 7589
+ 8 7661
= 7662 11
+ 111 28
+ 20 112
= 7664 7665
spec 7158 8 7159
spec 7666 207 7667
refl 7660
law 7669
subst 7663 7659 7581 7668 7670
+ 111 11
+ 8 112
= 7672 7673
spec 7158 0 7159
spec 7674 7587 7675
subst 7658 7660 7582 7671 7676
+ 207 16
+ 96 7678
+ 206 7037
+ 111 7680
= 7681 112
= 7680 0
+ 0 1662
+ 8 2179
= 7685 11
refl 7684
law 7687
subst 7686 1662 7587 7643 7688
spec 6942 8 7618
subst 7683 7684 7654 7689 7690
refl 7679
law 7692
subst 7682 7678 7654 7691 7693
+ 7651 0
+ 111 2174
= 7695 7696
+ 1662 0
= 7698 7155
all 7699
spec 26 96 264
spec 7700 207 7701
spec 7697 16 7702
subst 7653 7679 7655 7694 7703
subst 7653 7655 7582 7677 7704
+ 7580 11
+ 7651 21
= 7707 7695
refl 7706
law 7709
subst 7708 11 16 7382 7710
+ 0 21
= 7564 7712
refl 7561
law 7714
subst 7713 2298 7580 7609 7715
subst 7579 7706 7650 7711 7716
subst 7579 7650 7582 7705 7717
subst 7579 7582 7583 7649 7718
subst 7573 97 20 7578 7719
subst 7565 1662 111 7572 7720
mp 7562 7563 7721
intro 7722
mp 7560 264 7723
intro 7724
gen 7725
mp 100 264 7726
intro 7727
dne 7728
mp 7556 264 7729
intro 7730
gen 7731
mp 115 264 7732
intro 7733
dne 7734
intro 7735
intro 7736
gen 7737
gen 7738
gen 7739
gen 7740
mp 129 7552 7741
intro 7742
= 112 20
imp 7744 83
all 7745
imp 7746 83
= 7672 20
spec 1671 11 264
+ 207 21
= 7750 0
= 7750 16
= 0 1552
refl 1651
law 7754
subst 7753 1651 96 264 7755
refl 96
law 7757
subst 263 96 1651 7756 7758
+ 0 7590
+ 1651 0
+ 1552 8
= 0 7762
= 7762 0
+ 7590 0
+ 20 207
+ 7766 8
= 7767 0
+ 8 6966
spec 35 111 7595
+ 20 1662
= 7771 28
spec 6843 0 6844
refl 7673
law 7774
subst 7772 112 6966 7773 7775
+ 7766 0
+ 20 237
= 7777 7778
spec 7629 111 7630
spec 7779 0 7780
subst 7768 7673 7769 7776 7781
subst 7768 7769 7760 7770 7782
= 7762 16
spec 6843 8 6844
refl 7761
law 7786
subst 7784 1651 7590 7785 7787
subst 7764 7765 7760 7783 7788
subst 7763 7761 7760 7789 7787
+ 111 16
+ 207 7037
= 7792 0
+ 8 1552
= 7794 11
refl 7641
law 7796
subst 7795 1651 7590 7785 7797
spec 6943 0 6944
spec 7157 8 7799
subst 7793 7641 7760 7798 7800
= 7750 237
refl 7672
law 7803
subst 7802 11 16 7382 7804
subst 7751 7791 7760 7801 7805
subst 7751 7760 7761 7790 7806
subst 7752 1651 96 7759 7807
subst 7751 97 20 7578 7808
mp 7748 7749 7809
intro 7810
mp 1673 264 7811
intro 7812
gen 7813
mp 100 264 7814
intro 7815
dne 7816
mp 7747 264 7817
intro 7818
gen 7819
mp 100 264 7820
intro 7821
dne 7822
intro 7823
intro 7824
gen 7825
gen 7826
gen 7827
mp 110 7743 7828
intro 7829
= 759 0
spec 90 1 264
= 1054 0
subst 7833 8 0 264 761
mp 7831 7832 7834
intro 7835
intro 7836
gen 7837
gen 7838
mp 95 7830 7839
intro 7840
spec 84 0 264
mp 6 7842 7001
intro 7843
gen 7844
mp 87 7841 7845
intro 7846
* 188 8
= 7848 0
* 0 21
* 8 188
= 7851 0
* 0 20
+ 7853 64
* 8 96
* 8 20
+ 7855 7856
= 7857 0
+ 70 64
+ 6803 7856
= 7860 6805
spec 66 0 264
spec 65 8 7862
refl 7859
law 7864
subst 7861 64 59 7863 7865
+ 0 7856
= 7857 7867
spec 65 20 7862
refl 7854
law 7870
subst 7868 7853 70 7869 7871
subst 7858 7859 77 7866 7872
* 8 97
+ 7855 59
= 7874 7875
spec 74 0 264
spec 73 20 7877
spec 7876 8 7878
subst 7852 7854 77 7873 7879
* 188 0
* 0 188
= 7881 7882
spec 66 21 264
spec 7883 0 7884
subst 7849 7850 77 7880 7885
gen 7886
gen 7887
gen 7888
mp 81 7847 7889
intro 7890
* 20 7352
* 20 147
+ 69 7893
= 7892 7894
imp 72 7895
all 7896
* 8 2
* 8 1
+ 59 7899
= 7898 7900
ind 72
* 20 759
= 7903 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 7907 7908
* 20 1
= 0 7910
mul0 8
law 7912
refl 7899
law 7914
subst 7911 7899 1 7913 7915
refl 7906
law 7917
subst 7909 1 7899 7916 7918
= 0 7907
add0 59
law 7921
subst 7920 7906 59 7922 7918
subst 7905 7906 7900 7919 7923
= 7903 70
refl 7898
law 7926
subst 7925 2 0 802 7927
subst 7904 59 7900 7924 7928
mp 7901 7902 7929
* 96 3983
= 7931 0
* 20 12
s 21
* 96 7934
= 7935 0
+ 68 20
* 96 21
+ 7938 96
= 7939 0
+ 71 20
* 96 20
+ 7942 6803
+ 7943 96
= 7944 0
+ 70 20
+ 69 7946
+ 6803 96
+ 7942 7948
+ 7942 0
= 7949 7950
* 96 9
= 0 7952
mulS 20 0
law 7954
refl 7893
law 7956
subst 7953 7893 7946 7955 7957
refl 7947
law 7959
subst 7951 7946 7893 7958 7960
+ 7943 0
+ 7942 6805
= 7962 7963
* 111 96
+ 7965 8
+ 7966 0
+ 7965 11
= 7967 7968
all 7969
spec 26 69 264
spec 7970 70 7971
spec 7964 20 7972
subst 7945 7947 7894 7961 7973
= 7939 7042
refl 7937
law 7976
subst 7975 68 71 264 7977
subst 7940 7941 7894 7974 7978
mulS 20 11
law 7980
subst 7936 7937 7894 7979 7981
* 96 0
= 7931 7983
addS 8 0
law 7985
refl 7892
law 7987
subst 7984 7352 12 7986 7988
subst 7932 7933 7894 7982 7989
intro 7990
gen 7991
mp 7897 7930 7992
gen 7993
gen 7994
mp 75 7891 7995
intro 7996
* 8 147
* 147 8
= 7998 7999
imp 65 8000
all 8001
* 0 1
= 8003 51
ind 65
= 7899 0
= 0 376
refl 51
law 8008
subst 8007 51 1 790 8009
mul0 0
law 8011
subst 8006 1 51 8010 8012
mp 8004 8005 8013
* 20 9
= 8015 0
+ 59 8
+ 69 20
= 8018 0
+ 64 8
* 9 20
= 0 8021
spec 62 0 264
spec 61 8 8023
refl 7999
law 8025
subst 8022 7999 8020 8024 8026
= 8018 45
refl 8017
law 8029
subst 8028 59 64 264 8030
subst 8019 8020 7999 8027 8031
mulS 8 0
law 8033
subst 8016 8017 7999 8032 8034
intro 8035
gen 8036
mp 8002 8014 8037
gen 8038
mp 67 7997 8039
intro 8040
* 9 147
+ 7998 147
= 8042 8043
imp 61 8044
all 8045
* 147 1
+ 8003 1
= 8047 8048
ind 61
* 9 1
= 8051 0
+ 7899 1
= 0 8053
add0 8003
law 8055
refl 8048
law 8057
subst 8054 8048 8003 8056 8058
= 0 7899
refl 8003
law 8061
subst 8060 8003 1 8012 8062
subst 1218 8003 8048 8059 8063
mul0 147
law 8065
subst 8052 1 8048 8064 8066
mp 8049 8050 8067
* 130 9
= 8069 0
+ 58 9
* 130 8
+ 8072 130
= 8073 0
+ 60 9
+ 69 8
+ 8076 130
= 8077 0
+ 60 8
s 8079
+ 8076 20
s 8081
= 8082 0
+ 8017 0
s 8084
+ 8018 8
s 8086
= 8087 0
+ 8017 147
+ 8018 9
= 8090 7354
= 0 8015
refl 7998
law 8093
subst 8092 7998 8017 8034 8094
refl 8089
law 8096
subst 8091 8017 7998 8095 8097
= 0 8090
addS 8017 0
law 8100
subst 8099 8089 8085 8101 8097
subst 8088 8089 8043 8098 8102
= 8082 147
+ 8076 0
+ 7908 8
= 8105 8106
+ 7942 8
+ 8108 0
+ 7950 8
= 8109 8110
all 8111
spec 32 59 264
spec 8112 0 8113
spec 8107 8 8114
refl 8080
law 8116
subst 8104 8079 8084 8115 8117
subst 8083 8085 8043 8103 8118
addS 60 8
law 8120
subst 8078 8080 8043 8119 8121
= 8073 7358
refl 8071
law 8124
subst 8123 58 60 264 8125
subst 8074 8075 8043 8122 8126
mulS 9 0
law 8128
subst 8070 8071 8043 8127 8129
intro 8130
gen 8131
mp 8046 8068 8132
gen 8133
mp 63 8041 8134
intro 8135
* 54 147
= 8137 147
imp 56 8138
all 8139
* 54 1
= 8141 1
ind 56
mul0 54
law 8144
mp 8142 8143 8145
* 54 9
= 8147 0
+ 366 54
= 8149 0
s 950
+ 366 1
s 8152
= 8153 0
s 55
s 366
= 8156 147
refl 8155
law 8158
subst 8157 55 0 264 8159
= 8153 147
add0 55
law 8162
refl 8151
law 8164
subst 8161 950 55 8163 8165
subst 8154 8155 147 8160 8166
addS 55 1
law 8168
subst 8150 8151 147 8167 8169
mulS 54 0
law 8171
subst 8148 525 147 8170 8172
intro 8173
gen 8174
mp 8140 8146 8175
mp 57 8136 8176
intro 8177
* 1 147
= 8179 1
imp 52 8180
all 8181
* 1 1
= 8183 1
ind 52
mul0 1
law 8186
mp 8184 8185 8187
* 1 9
= 8189 0
+ 376 1
= 8191 0
add0 51
law 8193
subst 8192 51 1 264 8194
mulS 1 0
law 8196
subst 8190 524 1 8195 8197
intro 8198
gen 8199
mp 8182 8188 8200
mp 53 8178 8201
intro 8202
= 97 28
= 96 20
imp 8204 8205
= 112 11
imp 8207 741
all 8208
spec 43 20 264
spec 8209 8 8210
spec 8206 0 8211
= 119 0
= 7460 0
spec 17 8 7016
subst 8214 16 11 8215 264
subst 8213 45 11 8216 7503
mp 39 8212 8217
intro 8218
gen 8219
gen 8220
gen 8221
mp 50 8203 8222
intro 8223
+ 20 147
= 8225 7352
imp 8226 40
imp 41 8227
all 8228
= 759 2
imp 8230 88
ind 41
subst 7833 2 0 802 264
subst 187 759 0 8233 7372
intro 8234
mp 8231 8232 8235
= 7455 12
inj 28 11
law 8238
+ 96 9
= 8240 0
subst 8241 7352 12 7986 264
= 0 8240
addS 20 0
law 8244
refl 8225
law 8246
subst 8243 8225 7455 8245 8247
subst 7458 8225 12 8242 8248
mp 8237 8239 8249
mp 39 264 8250
intro 8251
intro 8252
gen 8253
mp 8229 8236 8254
gen 8255
gen 8256
mp 44 8224 8257
intro 8258
+ 96 21
= 8260 0
+ 7037 0
+ 20 97
= 2279 8263
spec 7629 20 7630
spec 8264 0 8265
= 304 16
spec 7471 8 7472
refl 22
law 8269
subst 8267 21 7037 8268 8270
subst 1323 8262 34 8266 8271
= 0 304
+ 96 28
= 1603 8274
= 7761 7672
all 8276
spec 26 20 264
spec 8277 8 8278
spec 8275 0 8279
subst 8273 22 23 8280 8270
subst 8261 22 34 8272 8281
gen 8282
gen 8283
gen 8284
mp 38 8259 8285
intro 8286
+ 20 16
+ 119 20
= 0 8289
spec 8277 0 8278
spec 7628 8 8291
refl 29
law 8293
subst 8290 29 8288 8292 8294
= 8260 97
refl 23
law 8297
subst 8296 11 16 7382 8298
subst 8261 8288 29 8295 8299
subst 1323 23 29 8300 8280
gen 8301
gen 8302
gen 8303
mp 33 8287 8304
intro 8305
+ 20 7352
= 1762 8307
imp 24 8308
all 8309
+ 11 1
+ 8 2
= 8311 8312
ind 24
+ 21 1
= 8315 0
= 21 28
= 0 759
refl 2
law 8319
subst 8318 2 0 802 8320
refl 11
law 8322
subst 8317 0 2 8321 8323
add0 11
law 8325
subst 8316 11 8312 8324 8326
mp 8313 8314 8327
s 23
s 8260
= 8330 0
+ 20 12
+ 96 7934
= 8333 97
= 0 3983
subst 8335 7352 12 7986 7424
refl 8332
law 8337
subst 8334 12 7352 8336 8338
= 0 8333
addS 20 11
law 8341
subst 8340 8332 8329 8342 8338
subst 8331 8332 8307 8339 8343
= 305 147
refl 357
law 8346
subst 8345 22 23 264 8347
subst 1240 8329 8307 8344 8348
addS 21 0
law 8350
subst 1773 357 8307 8349 8351
intro 8352
gen 8353
mp 8310 8328 8354
gen 8355
gen 8356
mp 27 8306 8357
intro 8358
+ 147 8
= 7352 8360
imp 17 8361
all 8362
= 2 5
ind 17
= 0 753
refl 5
law 8367
subst 8366 5 0 7001 8368
subst 7831 0 5 8369 802
mp 8364 8365 8370
= 7934 0
s 16
+ 9 20
= 0 8374
spec 14 0 264
spec 13 8 8376
refl 8360
law 8378
subst 8375 8360 8373 8377 8379
= 7934 147
refl 12
law 8382
subst 8381 11 16 264 8383
subst 8372 8373 8360 8380 8384
subst 7366 12 8360 8385 7986
intro 8386
gen 8387
mp 8363 8371 8388
gen 8389
mp 19 8359 8390
intro 8391
+ 9 147
s 7352
= 8393 8394
imp 13 8395
all 8396
+ 147 1
= 8398 7020
ind 13
+ 9 1
= 8401 0
subst 7319 0 2 8321 7341
add0 147
law 8404
subst 8402 147 7020 8403 8405
mp 8399 8400 8406
+ 130 9
= 8408 0
s 10
s 7367
= 8411 0
s 12
s 7934
= 8414 147
refl 8413
law 8416
subst 8415 12 7352 8336 8417
= 8411 147
refl 8410
law 8420
subst 8419 10 12 264 8421
subst 8412 8413 8394 8418 8422
addS 9 0
law 8424
subst 8409 8410 8394 8423 8425
intro 8426
gen 8427
mp 8397 8407 8428
gen 8429
mp 15 8392 8430
intro 8431
+ 1 147
= 8433 147
imp 6 8434
all 8435
ind 6
mp 690 8437 767
+ 1 9
= 8439 0
s 5
s 753
= 8442 147
refl 8441
law 8444
subst 8443 5 0 264 8445
addS 1 0
law 8447
subst 8440 8441 147 8446 8448
intro 8449
gen 8450
mp 8436 8438 8451
mp 7 8432 8452
intro 8453
gen 802
mp 4 8454 8455"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → ((n2 + (Nat.succ 0)) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n2 = n0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False) → (n4 = n2)) → ((((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (n4 = (Nat.succ n2))) → False)) → False) → (n4 = n0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((n2 + (Nat.succ 0)) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n2 = n0))) → ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n3 = n1)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = (Nat.succ n1)))) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n3)) → (n4 = n2)) ∧ ((∃ n5 : Nat, ((n3 + n5) = n2)) → (n4 = (Nat.succ n2)))) → (n4 = n0))))))))) :=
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
