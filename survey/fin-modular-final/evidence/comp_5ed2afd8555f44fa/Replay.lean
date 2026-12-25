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
  peanis_table% "v n6
s 0
v n4
+ 1 2
v n7
= 3 4
v n5
s 6
v n3
+ 7 8
s 4
= 9 10
v n0
+ 7 12
= 13 0
bot
imp 14 15
all 16
imp 17 15
v n2
z
s 20
+ 19 21
= 22 6
imp 18 23
+ 0 12
= 25 6
imp 26 15
all 27
imp 28 15
= 19 6
imp 29 30
imp 31 15
imp 24 32
imp 33 15
+ 10 12
= 35 2
imp 36 15
all 37
imp 38 15
v n1
+ 40 21
= 41 8
imp 39 42
+ 2 12
= 44 4
imp 45 15
all 46
imp 47 15
= 40 8
imp 48 49
imp 50 15
imp 43 51
imp 52 15
s 40
+ 54 12
= 55 4
= 19 12
imp 56 57
imp 53 58
imp 34 59
imp 11 60
imp 5 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69"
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
s 207
+ 228 0
= 229 206
imp 230 83
all 231
imp 232 83
+ 20 54
= 234 207
imp 233 235
+ 206 0
= 237 207
imp 238 83
all 239
imp 240 83
= 20 207
imp 241 242
v n7
s 244
+ 245 0
= 246 111
imp 247 83
all 248
imp 249 83
+ 8 54
= 251 96
imp 250 252
= 112 244
imp 254 83
all 255
imp 256 83
= 8 96
imp 257 258
imp 233 83
hyp
= 10 244
+ 228 96
= 263 245
s 206
+ 265 111
v n8
s 267
= 266 268
= 131 267
= 96 206
= 234 111
= 96 0
imp 272 273
imp 271 274
imp 270 275
imp 269 276
+ 245 207
v n9
s 279
= 278 280
= 10 279
= 111 244
= 251 207
= 111 0
imp 284 285
imp 283 286
imp 282 287
imp 281 288
all 289
+ 268 206
v n10
s 292
= 291 293
= 10 292
= 20 267
= 251 206
imp 297 187
imp 296 298
imp 295 299
imp 294 300
all 301
all 302
+ 280 96
v n11
s 305
= 304 306
= 10 305
= 20 279
imp 252 187
imp 309 310
imp 308 311
imp 307 312
all 313
all 314
all 315
s 111
+ 317 96
v n12
s 319
= 318 320
= 10 319
= 20 111
imp 323 310
imp 322 324
imp 321 325
all 326
all 327
all 328
all 329
= 318 228
= 10 207
imp 332 324
imp 331 333
all 334
all 335
all 336
all 337
all 338
= 11 96
imp 340 83
all 341
imp 342 83
= 112 8
imp 344 83
all 345
imp 346 83
= 11 111
imp 348 83
all 349
imp 350 83
imp 351 273
imp 347 352
spec 173 20 261
spec 353 0 354
= 10 96
imp 356 83
all 357
imp 358 83
imp 359 83
spec 184 0 261
spec 183 20 361
+ 130 8
+ 265 363
+ 364 207
+ 365 111
+ 366 96
s 367
+ 368 0
= 369 367
imp 370 83
all 371
imp 372 83
+ 228 10
+ 374 111
+ 375 96
+ 376 20
spec 143 377 261
+ 228 111
+ 379 206
+ 380 96
+ 381 234
+ 382 9
+ 383 0
= 384 367
imp 385 83
all 386
imp 387 83
= 369 383
imp 389 83
all 390
imp 391 83
s 96
+ 393 20
+ 245 394
+ 395 206
+ 396 207
+ 397 111
s 398
+ 399 0
+ 265 207
+ 401 244
+ 402 111
+ 96 54
+ 403 404
+ 405 130
= 400 406
imp 407 83
all 408
imp 409 83
+ 406 0
= 411 8
imp 412 83
all 413
imp 414 83
= 400 8
imp 416 83
all 417
imp 418 83
imp 415 419
imp 410 420
+ 268 318
+ 422 244
+ 423 206
+ 424 207
s 425
+ 426 0
= 427 20
imp 428 83
all 429
imp 430 83
= 427 8
imp 432 83
all 433
imp 434 83
imp 92 435
imp 431 436
all 437
+ 318 207
+ 439 20
+ 440 251
+ 441 147
s 377
spec 109 443 261
spec 438 442 444
spec 421 377 445
+ 443 1
= 447 442
spec 390 1 261
+ 368 1
= 450 0
* 54 8
* 54 20
* 54 96
* 54 111
* 54 207
s 54
s 457
+ 456 458
+ 455 459
+ 454 460
+ 453 461
+ 452 462
+ 55 463
= 0 383
= 383 0
+ 456 457
+ 455 467
+ 454 468
+ 453 469
+ 452 470
+ 51 471
* 1 8
* 1 96
* 1 111
* 1 207
+ 476 54
+ 475 477
+ 474 478
+ 199 479
+ 473 480
+ 55 481
+ 472 482
+ 471 481
= 484 463
+ 1 54
= 486 54
* 54 206
+ 488 457
+ 456 489
+ 455 490
+ 454 491
+ 453 492
* 1 206
+ 494 54
+ 476 495
+ 475 496
+ 474 497
+ 199 498
+ 493 499
+ 488 458
+ 456 501
+ 455 502
+ 454 503
+ 453 504
= 500 505
+ 51 493
+ 55 499
+ 507 508
+ 55 505
= 509 510
imp 506 511
imp 487 512
* 54 244
+ 514 457
+ 488 515
+ 456 516
+ 455 517
+ 454 518
* 1 244
+ 520 54
+ 494 521
+ 476 522
+ 475 523
+ 474 524
+ 519 525
= 526 8
+ 51 519
+ 55 525
+ 528 529
+ 55 8
= 530 531
imp 527 532
imp 487 533
all 534
= 486 20
* 54 267
+ 537 457
+ 514 538
+ 488 539
+ 456 540
+ 455 541
* 1 267
+ 543 54
+ 520 544
+ 494 545
+ 476 546
+ 475 547
+ 542 548
= 549 8
+ 51 542
+ 55 548
+ 551 552
= 553 217
imp 550 554
imp 536 555
all 556
all 557
* 54 279
+ 559 457
+ 537 560
+ 514 561
+ 488 562
+ 456 563
+ 564 96
= 565 8
+ 51 564
+ 55 96
+ 567 568
= 569 217
imp 566 570
imp 536 571
all 572
all 573
all 574
+ 51 111
+ 576 568
= 577 217
imp 211 578
imp 536 579
all 580
all 581
all 582
all 583
+ 1 207
= 585 20
+ 576 215
= 587 217
imp 211 588
imp 586 589
all 590
all 591
all 592
all 593
all 594
spec 226 1 261
spec 595 54 596
spec 584 471 597
spec 575 481 598
spec 558 54 599
spec 535 463 600
spec 513 0 601
spec 6 54 261
mp 487 602 603
+ 470 480
= 605 462
+ 54 1
= 607 54
+ 492 498
= 609 504
+ 55 492
+ 51 498
+ 611 612
+ 55 504
= 613 614
imp 610 615
imp 608 616
+ 518 524
= 618 8
+ 55 518
+ 51 524
+ 620 621
= 622 531
imp 619 623
imp 608 624
all 625
= 607 20
+ 541 547
= 628 8
+ 55 541
+ 51 547
+ 630 631
= 632 217
imp 629 633
imp 627 634
all 635
all 636
+ 563 96
= 638 8
+ 55 563
+ 51 96
+ 640 641
= 642 217
imp 639 643
imp 627 644
all 645
all 646
all 647
+ 55 111
+ 649 641
= 650 217
imp 211 651
imp 627 652
all 653
all 654
all 655
all 656
+ 54 207
= 658 20
+ 649 215
= 660 217
imp 211 661
imp 659 662
all 663
all 664
all 665
all 666
all 667
spec 226 54 261
spec 668 1 669
spec 657 470 670
spec 648 480 671
spec 637 54 672
spec 626 462 673
spec 617 8 674
spec 3 54 261
mp 608 675 676
+ 469 479
= 678 461
+ 491 497
= 680 503
+ 55 491
+ 51 497
+ 682 683
+ 55 503
= 684 685
imp 681 686
imp 608 687
+ 517 523
= 689 8
+ 55 517
+ 51 523
+ 691 692
= 693 531
imp 690 694
imp 608 695
all 696
+ 540 546
= 698 8
+ 55 540
+ 51 546
+ 700 701
= 702 217
imp 699 703
imp 627 704
all 705
all 706
+ 562 96
= 708 8
+ 55 562
+ 710 641
= 711 217
imp 709 712
imp 627 713
all 714
all 715
all 716
spec 657 469 670
spec 717 479 718
spec 707 54 719
spec 697 461 720
spec 688 20 721
mp 608 722 676
+ 468 478
= 724 460
+ 490 496
= 726 502
+ 55 490
+ 51 496
+ 728 729
+ 55 502
= 730 731
imp 727 732
imp 608 733
+ 516 522
= 735 8
+ 55 516
+ 51 522
+ 737 738
= 739 531
imp 736 740
imp 608 741
all 742
+ 539 545
= 744 8
+ 55 539
+ 51 545
+ 746 747
= 748 217
imp 745 749
imp 627 750
all 751
all 752
+ 561 96
= 754 8
+ 55 561
+ 756 641
= 757 217
imp 755 758
imp 627 759
all 760
all 761
all 762
spec 657 468 670
spec 763 478 764
spec 753 54 765
spec 743 460 766
spec 734 96 767
mp 608 768 676
+ 467 477
= 770 459
+ 489 495
= 772 501
+ 55 489
+ 51 495
+ 774 775
+ 55 501
= 776 777
imp 773 778
imp 608 779
+ 515 521
= 781 8
+ 55 515
+ 51 521
+ 783 784
= 785 531
imp 782 786
imp 608 787
all 788
+ 538 544
= 790 8
+ 55 538
+ 51 544
+ 792 793
= 794 217
imp 791 795
imp 627 796
all 797
all 798
+ 560 96
= 800 8
+ 55 560
+ 802 641
= 803 217
imp 801 804
imp 627 805
all 806
all 807
all 808
spec 657 467 670
spec 809 477 810
spec 799 54 811
spec 789 459 812
spec 780 111 813
mp 608 814 676
+ 457 54
= 816 458
+ 55 457
+ 51 54
+ 818 819
+ 55 458
= 820 821
imp 817 822
imp 608 823
= 816 8
= 820 531
imp 825 826
imp 608 827
all 828
= 820 217
imp 825 830
imp 627 831
all 832
all 833
+ 457 96
= 835 8
+ 818 641
= 837 217
imp 836 838
imp 627 839
all 840
all 841
all 842
spec 657 457 670
spec 843 54 844
spec 834 54 845
spec 829 458 846
spec 824 207 847
mp 608 848 676
= 816 0
+ 457 1
s 851
= 852 147
spec 3 457 261
refl 852
law 855
subst 853 851 457 854 856
addS 457 1
law 858
subst 850 852 458 857 859
mp 817 849 860
mp 771 815 861
mp 725 769 862
mp 679 723 863
mp 606 677 864
mp 485 604 865
= 147 482
= 441 472
+ 473 493
= 382 869
= 9 0
+ 869 0
= 383 872
imp 871 873
imp 870 874
= 405 8
= 130 0
= 406 11
imp 877 878
imp 876 879
all 880
+ 245 206
+ 882 267
+ 883 207
+ 111 54
+ 884 885
= 886 8
+ 886 20
= 888 11
imp 187 889
imp 887 890
all 891
all 892
spec 194 441 261
spec 893 147 894
spec 881 472 895
spec 875 482 896
= 382 0
+ 456 54
+ 455 899
+ 454 900
+ 453 901
+ 473 902
+ 51 903
+ 452 480
+ 51 905
+ 904 906
+ 903 905
= 908 471
+ 1 1
= 910 1
+ 488 54
+ 456 912
+ 455 913
+ 454 914
+ 199 915
+ 453 498
+ 916 917
= 918 493
+ 51 916
+ 51 917
+ 920 921
= 922 507
imp 919 923
imp 911 924
+ 514 54
+ 488 926
+ 456 927
+ 455 928
+ 474 929
+ 454 524
+ 930 931
= 932 8
+ 51 930
+ 51 931
+ 934 935
+ 51 8
= 936 937
imp 933 938
imp 911 939
all 940
= 910 20
+ 537 54
+ 514 943
+ 488 944
+ 456 945
+ 475 946
+ 455 547
+ 947 948
= 949 8
+ 51 947
+ 51 948
+ 951 952
= 953 217
imp 950 954
imp 942 955
all 956
all 957
+ 559 54
+ 537 959
+ 514 960
+ 488 961
+ 476 962
+ 963 96
= 964 8
+ 51 963
+ 966 641
= 967 217
imp 965 968
imp 942 969
all 970
all 971
all 972
+ 576 641
= 974 217
imp 211 975
imp 942 976
all 977
all 978
all 979
all 980
spec 595 1 596
spec 981 903 982
spec 973 905 983
spec 958 1 984
spec 941 471 985
spec 925 0 986
spec 3 1 261
mp 911 987 988
+ 902 480
= 990 470
+ 915 498
= 992 492
+ 51 915
+ 55 498
+ 994 995
= 996 611
imp 993 997
imp 487 998
+ 929 524
= 1000 8
+ 51 929
+ 55 524
+ 1002 1003
= 1004 531
imp 1001 1005
imp 487 1006
all 1007
+ 946 547
= 1009 8
+ 51 946
+ 55 547
+ 1011 1012
= 1013 217
imp 1010 1014
imp 536 1015
all 1016
all 1017
+ 962 96
= 1019 8
+ 51 962
+ 1021 568
= 1022 217
imp 1020 1023
imp 536 1024
all 1025
all 1026
all 1027
spec 584 902 597
spec 1028 480 1029
spec 1018 54 1030
spec 1008 470 1031
spec 999 8 1032
mp 487 1033 603
+ 901 479
= 1035 469
+ 914 497
= 1037 491
+ 55 914
+ 1039 683
= 1040 682
imp 1038 1041
imp 608 1042
+ 928 523
= 1044 8
+ 55 928
+ 1046 692
= 1047 531
imp 1045 1048
imp 608 1049
all 1050
+ 945 546
= 1052 8
+ 55 945
+ 1054 701
= 1055 217
imp 1053 1056
imp 627 1057
all 1058
all 1059
+ 961 96
= 1061 8
+ 55 961
+ 1063 641
= 1064 217
imp 1062 1065
imp 627 1066
all 1067
all 1068
all 1069
spec 657 901 670
spec 1070 479 1071
spec 1060 54 1072
spec 1051 469 1073
spec 1043 20 1074
mp 608 1075 676
+ 900 478
= 1077 468
+ 913 496
= 1079 490
+ 55 913
+ 1081 729
= 1082 728
imp 1080 1083
imp 608 1084
+ 927 522
= 1086 8
+ 55 927
+ 1088 738
= 1089 531
imp 1087 1090
imp 608 1091
all 1092
+ 944 545
= 1094 8
+ 55 944
+ 1096 747
= 1097 217
imp 1095 1098
imp 627 1099
all 1100
all 1101
+ 960 96
= 1103 8
+ 55 960
+ 1105 641
= 1106 217
imp 1104 1107
imp 627 1108
all 1109
all 1110
all 1111
spec 657 900 670
spec 1112 478 1113
spec 1102 54 1114
spec 1093 468 1115
spec 1085 96 1116
mp 608 1117 676
+ 899 477
= 1119 467
+ 912 495
= 1121 489
+ 55 912
+ 1123 775
= 1124 774
imp 1122 1125
imp 608 1126
+ 926 521
= 1128 8
+ 55 926
+ 1130 784
= 1131 531
imp 1129 1132
imp 608 1133
all 1134
+ 943 544
= 1136 8
+ 55 943
+ 1138 793
= 1139 217
imp 1137 1140
imp 627 1141
all 1142
all 1143
+ 959 96
= 1145 8
+ 55 959
+ 1147 641
= 1148 217
imp 1146 1149
imp 627 1150
all 1151
all 1152
all 1153
spec 657 899 670
spec 1154 477 1155
spec 1144 54 1156
spec 1135 467 1157
spec 1127 111 1158
mp 608 1159 676
+ 54 54
= 1161 457
+ 55 54
+ 1163 819
= 1164 818
imp 1162 1165
imp 608 1166
= 1161 8
= 1164 531
imp 1168 1169
imp 608 1170
all 1171
= 1164 217
imp 1168 1173
imp 627 1174
all 1175
all 1176
+ 54 96
= 1178 8
+ 1163 641
= 1180 217
imp 1179 1181
imp 627 1182
all 1183
all 1184
all 1185
spec 657 54 670
spec 1186 54 1187
spec 1177 54 1188
spec 1172 457 1189
spec 1167 207 1190
mp 608 1191 676
= 1161 0
s 607
= 1194 147
refl 1194
law 1196
subst 1195 607 54 676 1197
addS 54 1
law 1199
subst 1193 1194 457 1198 1200
mp 1162 1192 1201
mp 1120 1160 1202
mp 1078 1118 1203
mp 1036 1076 1204
mp 991 1034 1205
mp 909 989 1206
= 251 906
= 440 904
+ 473 916
= 381 1210
= 234 0
+ 1210 0
= 382 1213
imp 1212 1214
imp 1211 1215
= 403 8
= 404 0
= 405 11
imp 1218 1219
imp 1217 1220
all 1221
= 884 8
+ 884 20
= 1224 11
imp 187 1225
imp 1223 1226
all 1227
all 1228
spec 194 440 261
spec 1229 251 1230
spec 1222 904 1231
spec 1216 906 1232
= 381 0
+ 199 901
+ 473 1235
+ 51 1236
+ 476 1
+ 475 1238
+ 474 1239
+ 453 1240
+ 473 1241
+ 51 1242
+ 1237 1243
+ 1236 1242
= 1245 903
+ 474 914
+ 199 1247
+ 494 1
+ 476 1249
+ 475 1250
+ 454 1251
+ 199 1252
+ 1248 1253
= 1254 916
+ 51 1248
+ 51 1253
+ 1256 1257
= 1258 920
imp 1255 1259
imp 911 1260
+ 475 928
+ 474 1262
+ 520 1
+ 494 1264
+ 476 1265
+ 455 1266
+ 474 1267
+ 1263 1268
= 1269 8
+ 51 1263
+ 51 1268
+ 1271 1272
= 1273 937
imp 1270 1274
imp 911 1275
all 1276
+ 476 945
+ 475 1278
+ 543 1
+ 520 1280
+ 494 1281
+ 456 1282
+ 475 1283
+ 1279 1284
= 1285 8
+ 51 1279
+ 51 1284
+ 1287 1288
= 1289 217
imp 1286 1290
imp 942 1291
all 1292
all 1293
+ 494 961
+ 476 1295
+ 1296 96
= 1297 8
+ 51 1296
+ 1299 641
= 1300 217
imp 1298 1301
imp 942 1302
all 1303
all 1304
all 1305
spec 981 1236 982
spec 1306 1242 1307
spec 1294 1 1308
spec 1277 903 1309
spec 1261 0 1310
mp 911 1311 988
+ 1235 1241
= 1313 902
+ 1247 1252
= 1315 915
+ 51 1247
+ 51 1252
+ 1317 1318
= 1319 994
imp 1316 1320
imp 911 1321
+ 1262 1267
= 1323 8
+ 51 1262
+ 51 1267
+ 1325 1326
= 1327 937
imp 1324 1328
imp 911 1329
all 1330
+ 1278 1283
= 1332 8
+ 51 1278
+ 51 1283
+ 1334 1335
= 1336 217
imp 1333 1337
imp 942 1338
all 1339
all 1340
+ 1295 96
= 1342 8
+ 51 1295
+ 1344 641
= 1345 217
imp 1343 1346
imp 942 1347
all 1348
all 1349
all 1350
spec 981 1235 982
spec 1351 1241 1352
spec 1341 1 1353
spec 1331 902 1354
spec 1322 8 1355
mp 911 1356 988
+ 901 1240
= 1358 901
+ 914 1251
= 1360 914
+ 51 914
+ 55 1251
+ 1362 1363
= 1364 1039
imp 1361 1365
imp 487 1366
+ 928 1266
= 1368 8
+ 51 928
+ 55 1266
+ 1370 1371
= 1372 531
imp 1369 1373
imp 487 1374
all 1375
+ 945 1282
= 1377 8
+ 51 945
+ 55 1282
+ 1379 1380
= 1381 217
imp 1378 1382
imp 536 1383
all 1384
all 1385
+ 51 961
+ 1387 568
= 1388 217
imp 1062 1389
imp 536 1390
all 1391
all 1392
all 1393
spec 584 901 597
spec 1394 1240 1395
spec 1386 54 1396
spec 1376 901 1397
spec 1367 20 1398
mp 487 1399 603
+ 900 1239
= 1401 900
+ 913 1250
= 1403 913
+ 51 1250
+ 1081 1405
= 1406 1081
imp 1404 1407
imp 608 1408
+ 927 1265
= 1410 8
+ 51 1265
+ 1088 1412
= 1413 531
imp 1411 1414
imp 608 1415
all 1416
+ 944 1281
= 1418 8
+ 51 1281
+ 1096 1420
= 1421 217
imp 1419 1422
imp 627 1423
all 1424
all 1425
spec 1112 1239 1113
spec 1426 54 1427
spec 1417 900 1428
spec 1409 96 1429
mp 608 1430 676
+ 899 1238
= 1432 899
+ 912 1249
= 1434 912
+ 51 1249
+ 1123 1436
= 1437 1123
imp 1435 1438
imp 608 1439
+ 926 1264
= 1441 8
+ 51 1264
+ 1130 1443
= 1444 531
imp 1442 1445
imp 608 1446
all 1447
+ 943 1280
= 1449 8
+ 51 1280
+ 1138 1451
= 1452 217
imp 1450 1453
imp 627 1454
all 1455
all 1456
spec 1154 1238 1155
spec 1457 54 1458
spec 1448 899 1459
spec 1440 111 1460
mp 608 1461 676
+ 51 1
+ 1163 1463
= 1464 1163
imp 608 1465
imp 608 1466
= 607 8
= 1464 531
imp 1468 1469
imp 608 1470
all 1471
= 1464 217
imp 1468 1473
imp 627 1474
all 1475
all 1476
spec 1186 1 1187
spec 1477 54 1478
spec 1472 54 1479
spec 1467 207 1480
mp 608 1481 676
mp 608 1482 676
mp 1433 1462 1483
mp 1402 1431 1484
mp 1359 1400 1485
mp 1314 1357 1486
mp 1246 1312 1487
= 20 1243
= 439 1237
+ 473 1248
= 380 1491
+ 1491 0
= 381 1493
imp 273 1494
imp 1492 1495
= 402 8
= 403 11
imp 285 1498
imp 1497 1499
all 1500
= 883 8
+ 883 20
= 1503 11
imp 187 1504
imp 1502 1505
all 1506
all 1507
spec 194 439 261
spec 1508 20 1509
spec 1501 1237 1510
spec 1496 1243 1511
= 380 0
+ 455 477
+ 454 1514
+ 199 1515
+ 473 1516
+ 51 1517
+ 456 1
+ 475 1519
+ 474 1520
+ 199 1521
+ 473 1522
+ 51 1523
+ 1518 1524
+ 1517 1523
= 1526 1236
+ 456 495
+ 455 1528
+ 474 1529
+ 199 1530
+ 488 1
+ 476 1532
+ 475 1533
+ 474 1534
+ 199 1535
+ 1531 1536
= 1537 1248
+ 51 1531
+ 51 1536
+ 1539 1540
= 1541 1256
imp 1538 1542
imp 911 1543
+ 488 521
+ 456 1545
+ 475 1546
+ 474 1547
+ 514 1
+ 494 1549
+ 476 1550
+ 475 1551
+ 474 1552
+ 1548 1553
= 1554 8
+ 51 1548
+ 51 1553
+ 1556 1557
= 1558 937
imp 1555 1559
imp 911 1560
all 1561
+ 514 544
+ 488 1563
+ 476 1564
+ 475 1565
+ 537 1
+ 520 1567
+ 494 1568
+ 476 1569
+ 475 1570
+ 1566 1571
= 1572 8
+ 51 1566
+ 51 1571
+ 1574 1575
= 1576 217
imp 1573 1577
imp 942 1578
all 1579
all 1580
* 1 279
+ 1582 54
+ 537 1583
+ 514 1584
+ 494 1585
+ 476 1586
+ 1587 96
= 1588 8
+ 51 1587
+ 1590 641
= 1591 217
imp 1589 1592
imp 942 1593
all 1594
all 1595
all 1596
spec 981 1517 982
spec 1597 1523 1598
spec 1581 1 1599
spec 1562 1236 1600
spec 1544 0 1601
mp 911 1602 988
+ 1516 1522
= 1604 1235
+ 1530 1535
= 1606 1247
+ 51 1530
+ 51 1535
+ 1608 1609
= 1610 1317
imp 1607 1611
imp 911 1612
+ 1547 1552
= 1614 8
+ 51 1547
+ 51 1552
+ 1616 1617
= 1618 937
imp 1615 1619
imp 911 1620
all 1621
+ 1565 1570
= 1623 8
+ 51 1565
+ 51 1570
+ 1625 1626
= 1627 217
imp 1624 1628
imp 942 1629
all 1630
all 1631
+ 1586 96
= 1633 8
+ 51 1586
+ 1635 641
= 1636 217
imp 1634 1637
imp 942 1638
all 1639
all 1640
all 1641
spec 981 1516 982
spec 1642 1522 1643
spec 1632 1 1644
spec 1622 1235 1645
spec 1613 8 1646
mp 911 1647 988
+ 1515 1521
= 1649 901
+ 1529 1534
= 1651 914
+ 51 1529
+ 51 1534
+ 1653 1654
= 1655 1362
imp 1652 1656
imp 911 1657
+ 1546 1551
= 1659 8
+ 51 1546
+ 51 1551
+ 1661 1662
= 1663 937
imp 1660 1664
imp 911 1665
all 1666
+ 1564 1569
= 1668 8
+ 51 1564
+ 51 1569
+ 1670 1671
= 1672 217
imp 1669 1673
imp 942 1674
all 1675
all 1676
+ 1585 96
= 1678 8
+ 51 1585
+ 1680 641
= 1681 217
imp 1679 1682
imp 942 1683
all 1684
all 1685
all 1686
spec 981 1515 982
spec 1687 1521 1688
spec 1677 1 1689
spec 1667 901 1690
spec 1658 20 1691
mp 911 1692 988
+ 1514 1520
= 1694 900
+ 1528 1533
= 1696 913
+ 55 1528
+ 51 1533
+ 1698 1699
= 1700 1081
imp 1697 1701
imp 608 1702
+ 1545 1550
= 1704 8
+ 55 1545
+ 51 1550
+ 1706 1707
= 1708 531
imp 1705 1709
imp 608 1710
all 1711
+ 1563 1568
= 1713 8
+ 55 1563
+ 51 1568
+ 1715 1716
= 1717 217
imp 1714 1718
imp 627 1719
all 1720
all 1721
+ 1584 96
= 1723 8
+ 55 1584
+ 1725 641
= 1726 217
imp 1724 1727
imp 627 1728
all 1729
all 1730
all 1731
spec 657 1514 670
spec 1732 1520 1733
spec 1722 54 1734
spec 1712 900 1735
spec 1703 96 1736
mp 608 1737 676
+ 477 1519
= 1739 899
+ 495 1532
= 1741 912
+ 55 495
+ 51 1532
+ 1743 1744
= 1745 1123
imp 1742 1746
imp 608 1747
+ 521 1549
= 1749 8
+ 55 521
+ 51 1549
+ 1751 1752
= 1753 531
imp 1750 1754
imp 608 1755
all 1756
+ 544 1567
= 1758 8
+ 55 544
+ 51 1567
+ 1760 1761
= 1762 217
imp 1759 1763
imp 627 1764
all 1765
all 1766
+ 1583 96
= 1768 8
+ 55 1583
+ 1770 641
= 1771 217
imp 1769 1772
imp 627 1773
all 1774
all 1775
all 1776
spec 657 477 670
spec 1777 1519 1778
spec 1767 54 1779
spec 1757 899 1780
spec 1748 111 1781
mp 608 1782 676
+ 55 1
+ 819 1784
= 1785 1163
imp 608 1786
imp 487 1787
= 1785 531
imp 1468 1789
imp 487 1790
all 1791
= 1785 217
imp 1468 1793
imp 536 1794
all 1795
all 1796
+ 819 568
= 1798 217
imp 1179 1799
imp 536 1800
all 1801
all 1802
all 1803
spec 584 54 597
spec 1804 1 1805
spec 1797 54 1806
spec 1792 54 1807
spec 1788 207 1808
mp 487 1809 603
mp 608 1810 676
mp 1740 1783 1811
mp 1695 1738 1812
mp 1650 1693 1813
mp 1605 1648 1814
mp 1527 1603 1815
= 207 1524
= 318 1518
+ 473 1531
= 379 1819
= 206 0
+ 1819 0
= 380 1822
imp 1821 1823
imp 1820 1824
= 401 8
= 244 0
= 402 11
imp 1827 1828
imp 1826 1829
all 1830
= 882 8
+ 882 20
= 1833 11
imp 187 1834
imp 1832 1835
all 1836
all 1837
spec 194 318 261
spec 1838 207 1839
spec 1831 1518 1840
spec 1825 1524 1841
= 379 0
+ 474 1514
+ 199 1844
+ 473 1845
+ 51 1846
+ 454 1239
+ 199 1848
+ 473 1849
+ 51 1850
+ 1847 1851
+ 1846 1850
= 1853 1517
+ 475 1528
+ 474 1855
+ 199 1856
+ 455 1250
+ 474 1858
+ 199 1859
+ 1857 1860
= 1861 1531
+ 51 1857
+ 51 1860
+ 1863 1864
= 1865 1539
imp 1862 1866
imp 911 1867
+ 476 1545
+ 475 1869
+ 474 1870
+ 456 1265
+ 475 1872
+ 474 1873
+ 1871 1874
= 1875 8
+ 51 1871
+ 51 1874
+ 1877 1878
= 1879 937
imp 1876 1880
imp 911 1881
all 1882
+ 494 1563
+ 476 1884
+ 475 1885
+ 488 1281
+ 476 1887
+ 475 1888
+ 1886 1889
= 1890 8
+ 51 1886
+ 51 1889
+ 1892 1893
= 1894 217
imp 1891 1895
imp 942 1896
all 1897
all 1898
+ 520 1584
+ 494 1900
+ 476 1901
+ 1902 96
= 1903 8
+ 51 1902
+ 1905 641
= 1906 217
imp 1904 1907
imp 942 1908
all 1909
all 1910
all 1911
spec 981 1846 982
spec 1912 1850 1913
spec 1899 1 1914
spec 1883 1517 1915
spec 1868 0 1916
mp 911 1917 988
+ 1845 1849
= 1919 1516
+ 1856 1859
= 1921 1530
+ 51 1856
+ 51 1859
+ 1923 1924
= 1925 1608
imp 1922 1926
imp 911 1927
+ 1870 1873
= 1929 8
+ 51 1870
+ 51 1873
+ 1931 1932
= 1933 937
imp 1930 1934
imp 911 1935
all 1936
+ 1885 1888
= 1938 8
+ 51 1885
+ 51 1888
+ 1940 1941
= 1942 217
imp 1939 1943
imp 942 1944
all 1945
all 1946
+ 1901 96
= 1948 8
+ 51 1901
+ 1950 641
= 1951 217
imp 1949 1952
imp 942 1953
all 1954
all 1955
all 1956
spec 981 1845 982
spec 1957 1849 1958
spec 1947 1 1959
spec 1937 1516 1960
spec 1928 8 1961
mp 911 1962 988
+ 1844 1848
= 1964 1515
+ 1855 1858
= 1966 1529
+ 51 1855
+ 51 1858
+ 1968 1969
= 1970 1653
imp 1967 1971
imp 911 1972
+ 1869 1872
= 1974 8
+ 51 1869
+ 51 1872
+ 1976 1977
= 1978 937
imp 1975 1979
imp 911 1980
all 1981
+ 1884 1887
= 1983 8
+ 51 1884
+ 51 1887
+ 1985 1986
= 1987 217
imp 1984 1988
imp 942 1989
all 1990
all 1991
+ 1900 96
= 1993 8
+ 51 1900
+ 1995 641
= 1996 217
imp 1994 1997
imp 942 1998
all 1999
all 2000
all 2001
spec 981 1844 982
spec 2002 1848 2003
spec 1992 1 2004
spec 1982 1515 2005
spec 1973 20 2006
mp 911 2007 988
+ 1514 1239
= 2009 1514
+ 1528 1250
= 2011 1528
+ 51 1528
+ 55 1250
+ 2013 2014
= 2015 1698
imp 2012 2016
imp 487 2017
+ 1545 1265
= 2019 8
+ 51 1545
+ 55 1265
+ 2021 2022
= 2023 531
imp 2020 2024
imp 487 2025
all 2026
+ 1563 1281
= 2028 8
+ 51 1563
+ 55 1281
+ 2030 2031
= 2032 217
imp 2029 2033
imp 536 2034
all 2035
all 2036
+ 51 1584
+ 2038 568
= 2039 217
imp 1724 2040
imp 536 2041
all 2042
all 2043
all 2044
spec 584 1514 597
spec 2045 1239 2046
spec 2037 54 2047
spec 2027 1514 2048
spec 2018 96 2049
mp 487 2050 603
+ 477 1238
= 2052 477
+ 495 1249
= 2054 495
+ 1743 1436
= 2056 1743
imp 2055 2057
imp 608 2058
+ 521 1264
= 2060 8
+ 1751 1443
= 2062 531
imp 2061 2063
imp 608 2064
all 2065
+ 544 1280
= 2067 8
+ 1760 1451
= 2069 217
imp 2068 2070
imp 627 2071
all 2072
all 2073
spec 1777 1238 1778
spec 2074 54 2075
spec 2066 477 2076
spec 2059 111 2077
mp 608 2078 676
+ 819 1463
= 2080 819
imp 608 2081
imp 911 2082
= 2080 937
imp 1468 2084
imp 911 2085
all 2086
= 2080 217
imp 1468 2088
imp 942 2089
all 2090
all 2091
+ 819 641
= 2093 217
imp 1179 2094
imp 942 2095
all 2096
all 2097
all 2098
spec 981 54 982
spec 2099 1 2100
spec 2092 1 2101
spec 2087 54 2102
spec 2083 207 2103
mp 911 2104 988
mp 608 2105 676
mp 2053 2079 2106
mp 2010 2051 2107
mp 1965 2008 2108
mp 1920 1963 2109
mp 1854 1918 2110
= 96 1851
= 317 1847
+ 473 1857
= 228 2114
+ 2114 0
= 379 2116
imp 285 2117
imp 2115 2118
= 265 8
= 207 0
= 401 11
imp 2121 2122
imp 2120 2123
all 2124
= 245 8
+ 245 20
= 2127 11
imp 187 2128
imp 2126 2129
all 2130
all 2131
spec 194 317 261
spec 2132 96 2133
spec 2125 1847 2134
spec 2119 1851 2135
= 228 0
+ 54 111
= 658 0
+ 51 481
+ 455 1238
+ 474 2141
+ 199 2142
+ 473 2143
+ 51 2144
+ 2140 2145
+ 481 2144
= 2147 1846
+ 456 1249
+ 475 2149
+ 474 2150
+ 199 2151
+ 499 2152
= 2153 1857
+ 51 499
+ 51 2152
+ 2155 2156
= 2157 1863
imp 2154 2158
imp 911 2159
+ 488 1264
+ 476 2161
+ 475 2162
+ 474 2163
+ 525 2164
= 2165 8
+ 51 525
+ 51 2164
+ 2167 2168
= 2169 937
imp 2166 2170
imp 911 2171
all 2172
+ 514 1280
+ 494 2174
+ 476 2175
+ 475 2176
+ 548 2177
= 2178 8
+ 51 548
+ 51 2177
+ 2180 2181
= 2182 217
imp 2179 2183
imp 942 2184
all 2185
all 2186
+ 543 1583
+ 520 2188
+ 494 2189
+ 476 2190
+ 2191 96
= 2192 8
+ 51 2191
+ 2194 641
= 2195 217
imp 2193 2196
imp 942 2197
all 2198
all 2199
all 2200
spec 981 481 982
spec 2201 2144 2202
spec 2187 1 2203
spec 2173 1846 2204
spec 2160 0 2205
mp 911 2206 988
+ 480 2143
= 2208 1845
+ 498 2151
= 2210 1856
+ 51 2151
+ 612 2212
= 2213 1923
imp 2211 2214
imp 911 2215
+ 524 2163
= 2217 8
+ 51 2163
+ 621 2219
= 2220 937
imp 2218 2221
imp 911 2222
all 2223
+ 547 2176
= 2225 8
+ 51 2176
+ 631 2227
= 2228 217
imp 2226 2229
imp 942 2230
all 2231
all 2232
+ 2190 96
= 2234 8
+ 51 2190
+ 2236 641
= 2237 217
imp 2235 2238
imp 942 2239
all 2240
all 2241
all 2242
spec 981 480 982
spec 2243 2143 2244
spec 2233 1 2245
spec 2224 1845 2246
spec 2216 8 2247
mp 911 2248 988
+ 479 2142
= 2250 1844
+ 497 2150
= 2252 1855
+ 51 2150
+ 683 2254
= 2255 1968
imp 2253 2256
imp 911 2257
+ 523 2162
= 2259 8
+ 51 2162
+ 692 2261
= 2262 937
imp 2260 2263
imp 911 2264
all 2265
+ 546 2175
= 2267 8
+ 51 2175
+ 701 2269
= 2270 217
imp 2268 2271
imp 942 2272
all 2273
all 2274
+ 2189 96
= 2276 8
+ 51 2189
+ 2278 641
= 2279 217
imp 2277 2280
imp 942 2281
all 2282
all 2283
all 2284
spec 981 479 982
spec 2285 2142 2286
spec 2275 1 2287
spec 2266 1844 2288
spec 2258 20 2289
mp 911 2290 988
+ 478 2141
= 2292 1514
+ 496 2149
= 2294 1528
+ 51 2149
+ 729 2296
= 2297 2013
imp 2295 2298
imp 911 2299
+ 522 2161
= 2301 8
+ 51 2161
+ 738 2303
= 2304 937
imp 2302 2305
imp 911 2306
all 2307
+ 545 2174
= 2309 8
+ 51 2174
+ 747 2311
= 2312 217
imp 2310 2313
imp 942 2314
all 2315
all 2316
+ 2188 96
= 2318 8
+ 51 2188
+ 2320 641
= 2321 217
imp 2319 2322
imp 942 2323
all 2324
all 2325
all 2326
spec 981 478 982
spec 2327 2141 2328
spec 2317 1 2329
spec 2308 1514 2330
spec 2300 96 2331
mp 911 2332 988
+ 55 1249
+ 775 2334
= 2335 1743
imp 2055 2336
imp 487 2337
+ 55 1264
+ 784 2339
= 2340 531
imp 2061 2341
imp 487 2342
all 2343
+ 55 1280
+ 793 2345
= 2346 217
imp 2068 2347
imp 536 2348
all 2349
all 2350
+ 51 1583
+ 2352 568
= 2353 217
imp 1769 2354
imp 536 2355
all 2356
all 2357
all 2358
spec 584 477 597
spec 2359 1238 2360
spec 2351 54 2361
spec 2344 477 2362
spec 2338 111 2363
mp 487 2364 603
mp 2053 2365 2106
mp 2293 2333 2366
mp 2251 2291 2367
mp 2209 2249 2368
mp 2148 2207 2369
= 111 2145
= 54 2140
+ 473 499
= 54 2373
+ 2373 0
= 658 2375
imp 2121 2376
imp 2374 2377
= 54 8
+ 54 206
= 2380 11
imp 1821 2381
imp 2379 2382
all 2383
+ 54 20
= 2385 11
imp 187 2386
imp 2379 2387
all 2388
all 2389
spec 194 54 261
spec 2390 111 2391
spec 2384 2140 2392
spec 2378 2145 2393
= 54 481
= 54 0
+ 473 0
= 54 2397
imp 2396 2398
spec 204 0 261
spec 203 54 2400
spec 2399 481 2401
= 54 480
= 54 200
imp 2396 2404
+ 474 0
= 8 2406
imp 88 2407
all 2408
spec 204 8 261
spec 2409 54 2410
spec 2405 480 2411
= 54 479
= 54 2406
imp 2396 2414
+ 475 0
= 8 2416
imp 88 2417
all 2418
spec 204 20 261
spec 2419 54 2420
spec 2415 479 2421
= 54 478
= 54 2416
imp 2396 2424
+ 476 0
= 8 2426
imp 88 2427
all 2428
spec 204 96 261
spec 2429 54 2430
spec 2425 478 2431
= 54 477
= 54 2426
imp 2396 2434
+ 494 0
= 8 2436
imp 88 2437
all 2438
spec 204 111 261
spec 2439 54 2440
spec 2435 477 2441
= 54 54
= 54 2436
imp 2396 2444
+ 520 0
= 8 2446
imp 88 2447
all 2448
spec 204 207 261
spec 2449 54 2450
spec 2445 54 2451
refl 54
law 2453
mp 2443 2452 2454
mp 2433 2442 2455
mp 2423 2432 2456
mp 2413 2422 2457
mp 2403 2412 2458
mp 2395 2402 2459
mp 2372 2394 2460
+ 473 2152
= 0 2462
= 2462 0
+ 1 111
spec 6 111 261
+ 1 2144
+ 1 2152
= 2468 5
= 2152 0
+ 1 2143
+ 1 2151
= 2472 5
= 2151 0
+ 1 2142
+ 1 2150
= 2476 5
= 2150 0
+ 1 2141
+ 1 2149
= 2480 5
= 2149 0
+ 111 1
add0 111
law 2484
+ 111 1238
+ 207 1249
+ 207 0
= 2487 2488
= 1249 0
add0 1
law 2491
= 1249 2
spec 52 207 261
refl 1238
law 2495
subst 2493 476 1 2494 2496
subst 2490 910 1 2492 2497
refl 2486
law 2499
subst 2489 1238 1 2498 2500
+ 0 1249
= 2149 2502
spec 56 111 261
refl 2141
law 2505
subst 2503 455 111 2504 2506
subst 2482 2486 2483 2501 2507
subst 2482 2483 111 2485 2508
refl 2479
law 2510
subst 2481 2141 111 2509 2511
+ 0 2149
= 2150 2513
spec 52 96 261
refl 2142
law 2516
subst 2514 474 1 2515 2517
subst 2478 2479 2465 2512 2518
subst 2478 2465 111 2466 2519
refl 2475
law 2521
subst 2477 2142 111 2520 2522
+ 0 2150
= 2151 2524
spec 52 20 261
refl 2143
law 2527
subst 2525 199 1 2526 2528
subst 2474 2475 2465 2523 2529
subst 2474 2465 111 2466 2530
refl 2471
law 2532
subst 2473 2143 111 2531 2533
+ 0 2151
= 2152 2535
spec 52 8 261
refl 2144
law 2538
subst 2536 473 1 2537 2539
subst 2470 2471 2465 2534 2540
subst 2470 2465 111 2466 2541
refl 2467
law 2543
subst 2469 2144 111 2542 2544
+ 0 2152
= 2462 2546
spec 52 0 261
refl 2145
law 2549
subst 2547 51 1 2548 2550
subst 2464 2467 2465 2545 2551
subst 2464 2465 111 2466 2552
subst 2463 2145 111 2553 2550
mp 2371 2461 2554
subst 2139 2146 1847 2370 2555
spec 197 111 261
subst 2137 2138 1847 2556 2557
mp 2113 2136 2558
+ 473 1860
= 0 2560
= 2560 0
+ 1 96
spec 6 96 261
+ 1 1850
+ 1 1860
= 2566 5
= 1860 0
+ 1 1849
+ 1 1859
= 2570 5
= 1859 0
+ 1 1848
+ 1 1858
= 2574 5
= 1858 0
+ 96 1
add0 96
law 2578
+ 96 1239
+ 111 1250
= 2581 112
= 1250 0
+ 1 1238
+ 1 1249
= 2585 5
refl 2584
law 2587
subst 2586 1238 1 2498 2588
= 1250 2502
spec 52 111 261
refl 1239
law 2592
subst 2590 475 1 2591 2593
subst 2583 2584 910 2589 2594
subst 2583 910 1 2492 2595
refl 2580
law 2597
subst 2582 1239 1 2596 2598
+ 0 1250
= 1858 2600
spec 56 96 261
refl 1848
law 2603
subst 2601 454 96 2602 2604
subst 2576 2580 2577 2599 2605
subst 2576 2577 96 2579 2606
refl 2573
law 2608
subst 2575 1848 96 2607 2609
+ 0 1858
= 1859 2611
refl 1849
law 2613
subst 2612 199 1 2526 2614
subst 2572 2573 2563 2610 2615
subst 2572 2563 96 2564 2616
refl 2569
law 2618
subst 2571 1849 96 2617 2619
+ 0 1859
= 1860 2621
refl 1850
law 2623
subst 2622 473 1 2537 2624
subst 2568 2569 2563 2620 2625
subst 2568 2563 96 2564 2626
refl 2565
law 2628
subst 2567 1850 96 2627 2629
+ 0 1860
= 2560 2631
refl 1851
law 2633
subst 2632 51 1 2548 2634
subst 2562 2565 2563 2630 2635
subst 2562 2563 96 2564 2636
subst 2561 1851 96 2637 2634
mp 2112 2559 2638
subst 1843 1852 1518 2111 2639
mp 1818 1842 2640
+ 473 1536
= 0 2642
= 2642 0
spec 6 207 261
+ 1 1523
+ 1 1536
= 2647 5
= 1536 0
+ 1 1522
+ 1 1535
= 2651 5
= 1535 0
+ 1 1521
+ 1 1534
= 2655 5
= 1534 0
+ 1 1520
+ 1 1533
= 2659 5
= 1533 0
+ 1 1519
+ 1 1532
= 2663 5
= 1532 0
+ 207 1
add0 207
law 2667
= 1532 2
spec 56 207 261
refl 1519
law 2671
subst 2669 456 207 2670 2672
subst 2665 2666 207 2668 2673
refl 2662
law 2675
subst 2664 1519 207 2674 2676
+ 0 1532
= 1533 2678
refl 1520
law 2680
subst 2679 475 1 2591 2681
subst 2661 2662 585 2677 2682
subst 2661 585 207 2645 2683
refl 2658
law 2685
subst 2660 1520 207 2684 2686
+ 0 1533
= 1534 2688
refl 1521
law 2690
subst 2689 474 1 2515 2691
subst 2657 2658 585 2687 2692
subst 2657 585 207 2645 2693
refl 2654
law 2695
subst 2656 1521 207 2694 2696
+ 0 1534
= 1535 2698
refl 1522
law 2700
subst 2699 199 1 2526 2701
subst 2653 2654 585 2697 2702
subst 2653 585 207 2645 2703
refl 2650
law 2705
subst 2652 1522 207 2704 2706
+ 0 1535
= 1536 2708
refl 1523
law 2710
subst 2709 473 1 2537 2711
subst 2649 2650 585 2707 2712
subst 2649 585 207 2645 2713
refl 2646
law 2715
subst 2648 1523 207 2714 2716
+ 0 1536
= 2642 2718
refl 1524
law 2720
subst 2719 51 1 2548 2721
subst 2644 2646 585 2717 2722
subst 2644 585 207 2645 2723
subst 2643 1524 207 2724 2721
mp 1817 2641 2725
subst 1513 1525 1237 1816 2726
mp 1490 1512 2727
+ 473 1253
= 0 2729
= 2729 0
+ 1 20
spec 6 20 261
+ 1 1242
+ 1 1253
= 2735 5
= 1253 0
+ 1 1241
+ 1 1252
= 2739 5
= 1252 0
+ 20 1
add0 20
law 2743
+ 20 1240
+ 96 1251
= 2746 97
= 1251 0
+ 1 1239
+ 1 1250
= 2750 5
refl 2749
law 2752
subst 2751 1239 1 2596 2753
= 1251 2600
refl 1240
law 2756
subst 2755 474 1 2515 2757
subst 2748 2749 910 2754 2758
subst 2748 910 1 2492 2759
refl 2745
law 2761
subst 2747 1240 1 2760 2762
+ 0 1251
= 1252 2764
spec 56 20 261
refl 1241
law 2767
subst 2765 453 20 2766 2768
subst 2741 2745 2742 2763 2769
subst 2741 2742 20 2744 2770
refl 2738
law 2772
subst 2740 1241 20 2771 2773
+ 0 1252
= 1253 2775
refl 1242
law 2777
subst 2776 473 1 2537 2778
subst 2737 2738 2732 2774 2779
subst 2737 2732 20 2733 2780
refl 2734
law 2782
subst 2736 1242 20 2781 2783
+ 0 1253
= 2729 2785
refl 1243
law 2787
subst 2786 51 1 2548 2788
subst 2731 2734 2732 2784 2789
subst 2731 2732 20 2733 2790
subst 2730 1243 20 2791 2788
mp 1489 2728 2792
subst 1234 1244 904 1488 2793
mp 1209 1233 2794
+ 199 1240
+ 452 2796
+ 51 2797
+ 2798 2140
+ 2797 481
= 2800 905
+ 474 1251
+ 453 2802
+ 2803 499
= 2804 917
+ 51 2803
+ 2806 2155
= 2807 921
imp 2805 2808
imp 911 2809
+ 475 1266
+ 454 2811
+ 2812 525
= 2813 8
+ 51 2812
+ 2815 2167
= 2816 937
imp 2814 2817
imp 911 2818
all 2819
+ 476 1282
+ 455 2821
+ 2822 548
= 2823 8
+ 51 2822
+ 2825 2180
= 2826 217
imp 2824 2827
imp 942 2828
all 2829
all 2830
+ 1582 1
+ 543 2832
+ 520 2833
+ 494 2834
+ 456 2835
+ 2836 96
= 2837 8
+ 51 2836
+ 2839 641
= 2840 217
imp 2838 2841
imp 942 2842
all 2843
all 2844
all 2845
spec 981 2797 982
spec 2846 481 2847
spec 2831 1 2848
spec 2820 905 2849
spec 2810 0 2850
mp 911 2851 988
+ 2796 480
= 2853 480
+ 2802 498
= 2855 498
+ 55 2802
+ 2857 612
= 2858 995
imp 2856 2859
imp 608 2860
+ 2811 524
= 2862 8
+ 55 2811
+ 2864 621
= 2865 531
imp 2863 2866
imp 608 2867
all 2868
+ 2821 547
= 2870 8
+ 55 2821
+ 2872 631
= 2873 217
imp 2871 2874
imp 627 2875
all 2876
all 2877
+ 2835 96
= 2879 8
+ 55 2835
+ 2881 641
= 2882 217
imp 2880 2883
imp 627 2884
all 2885
all 2886
all 2887
spec 657 2796 670
spec 2888 480 2889
spec 2878 54 2890
spec 2869 480 2891
spec 2861 8 2892
mp 608 2893 676
+ 1240 479
= 2895 479
+ 1251 497
= 2897 497
+ 51 1251
+ 2899 683
= 2900 683
imp 2898 2901
imp 911 2902
+ 1266 523
= 2904 8
+ 51 1266
+ 2906 692
= 2907 937
imp 2905 2908
imp 911 2909
all 2910
+ 1282 546
= 2912 8
+ 51 1282
+ 2914 701
= 2915 217
imp 2913 2916
imp 942 2917
all 2918
all 2919
+ 2834 96
= 2921 8
+ 51 2834
+ 2923 641
= 2924 217
imp 2922 2925
imp 942 2926
all 2927
all 2928
all 2929
spec 981 1240 982
spec 2930 479 2931
spec 2920 1 2932
spec 2911 479 2933
spec 2903 20 2934
mp 911 2935 988
+ 1239 478
= 2937 478
+ 1250 496
= 2939 496
+ 1405 729
= 2941 729
imp 2940 2942
imp 911 2943
+ 1265 522
= 2945 8
+ 1412 738
= 2947 937
imp 2946 2948
imp 911 2949
all 2950
+ 1281 545
= 2952 8
+ 1420 747
= 2954 217
imp 2953 2955
imp 942 2956
all 2957
all 2958
+ 2833 96
= 2960 8
+ 51 2833
+ 2962 641
= 2963 217
imp 2961 2964
imp 942 2965
all 2966
all 2967
all 2968
spec 981 1239 982
spec 2969 478 2970
spec 2959 1 2971
spec 2951 478 2972
spec 2944 96 2973
mp 911 2974 988
+ 1238 477
= 2976 477
+ 1249 495
= 2978 495
+ 1436 775
= 2980 775
imp 2979 2981
imp 911 2982
+ 1264 521
= 2984 8
+ 1443 784
= 2986 937
imp 2985 2987
imp 911 2988
all 2989
+ 1280 544
= 2991 8
+ 1451 793
= 2993 217
imp 2992 2994
imp 942 2995
all 2996
all 2997
+ 2832 96
= 2999 8
+ 51 2832
+ 3001 641
= 3002 217
imp 3000 3003
imp 942 3004
all 3005
all 3006
all 3007
spec 981 1238 982
spec 3008 477 3009
spec 2998 1 3010
spec 2990 477 3011
spec 2983 111 3012
mp 911 3013 988
+ 1463 819
= 3015 819
imp 487 3016
imp 911 3017
= 486 8
= 3015 937
imp 3019 3020
imp 911 3021
all 3022
= 3015 217
imp 3019 3024
imp 942 3025
all 3026
all 3027
= 2563 8
+ 1463 641
= 3030 217
imp 3029 3031
imp 942 3032
all 3033
all 3034
all 3035
spec 981 1 982
spec 3036 54 3037
spec 3028 1 3038
spec 3023 54 3039
spec 3018 207 3040
mp 911 3041 988
mp 487 3042 603
mp 2977 3014 3043
mp 2938 2975 3044
mp 2896 2936 3045
mp 2854 2894 3046
mp 2801 2852 3047
= 8 2798
+ 473 2803
= 20 3050
+ 3050 0
= 234 3052
imp 2396 3053
imp 3051 3054
= 404 11
imp 2396 3056
imp 186 3057
all 3058
= 111 8
= 117 11
imp 187 3061
imp 3060 3062
all 3063
all 3064
spec 194 8 261
spec 3065 54 3066
spec 3059 2798 3067
spec 3055 2140 3068
= 0 3050
= 3050 0
+ 1 8
spec 6 8 261
+ 1 2797
+ 1 2803
= 3075 5
= 2803 0
+ 8 1
add0 8
law 3079
+ 8 2796
+ 20 2802
= 3082 28
= 2802 0
+ 1 1240
+ 1 1251
= 3086 5
refl 3085
law 3088
subst 3087 1240 1 2760 3089
= 2802 2764
refl 2796
law 3092
subst 3091 199 1 2526 3093
subst 3084 3085 910 3090 3094
subst 3084 910 1 2492 3095
refl 3081
law 3097
subst 3083 2796 1 3096 3098
+ 0 2802
= 2803 3100
spec 56 8 261
refl 2797
law 3103
subst 3101 452 8 3102 3104
subst 3077 3081 3078 3099 3105
subst 3077 3078 8 3080 3106
refl 3074
law 3108
subst 3076 2797 8 3107 3109
+ 0 2803
= 3050 3111
refl 2798
law 3113
subst 3112 51 1 2548 3114
subst 3071 3074 3072 3110 3115
subst 3071 3072 8 3073 3116
subst 3070 2798 8 3117 3114
mp 3049 3069 3118
mp 2372 3119 2460
subst 1212 2799 906 3048 3120
mp 1208 2795 3121
subst 898 907 472 1207 3122
mp 868 897 3123
+ 54 8
= 3125 0
+ 473 2796
+ 55 3127
+ 2140 3128
+ 481 3127
= 3130 481
+ 199 2802
+ 499 3132
= 3133 499
+ 55 3132
+ 2155 3135
= 3136 508
imp 3134 3137
imp 487 3138
+ 474 2811
+ 525 3140
= 3141 8
+ 55 3140
+ 2167 3143
= 3144 531
imp 3142 3145
imp 487 3146
all 3147
+ 475 2821
+ 548 3149
= 3150 8
+ 55 3149
+ 2180 3152
= 3153 217
imp 3151 3154
imp 536 3155
all 3156
all 3157
+ 2194 568
= 3159 217
imp 2193 3160
imp 536 3161
all 3162
all 3163
all 3164
spec 584 481 597
spec 3165 3127 3166
spec 3158 54 3167
spec 3148 481 3168
spec 3139 0 3169
mp 487 3170 603
+ 480 2796
= 3172 480
+ 498 2802
= 3174 498
+ 51 2802
+ 612 3176
= 3177 612
imp 3175 3178
imp 911 3179
+ 524 2811
= 3181 8
+ 51 2811
+ 621 3183
= 3184 937
imp 3182 3185
imp 911 3186
all 3187
+ 547 2821
= 3189 8
+ 51 2821
+ 631 3191
= 3192 217
imp 3190 3193
imp 942 3194
all 3195
all 3196
spec 2243 2796 2244
spec 3197 1 3198
spec 3188 480 3199
spec 3180 8 3200
mp 911 3201 988
+ 479 1240
= 3203 479
+ 497 1251
= 3205 497
+ 683 2899
= 3207 683
imp 3206 3208
imp 911 3209
+ 523 1266
= 3211 8
+ 692 2906
= 3213 937
imp 3212 3214
imp 911 3215
all 3216
+ 546 1282
= 3218 8
+ 701 2914
= 3220 217
imp 3219 3221
imp 942 3222
all 3223
all 3224
spec 2285 1240 2286
spec 3225 1 3226
spec 3217 479 3227
spec 3210 20 3228
mp 911 3229 988
+ 478 1239
= 3231 478
+ 496 1250
= 3233 496
+ 729 1405
= 3235 729
imp 3234 3236
imp 911 3237
+ 522 1265
= 3239 8
+ 738 1412
= 3241 937
imp 3240 3242
imp 911 3243
all 3244
+ 545 1281
= 3246 8
+ 747 1420
= 3248 217
imp 3247 3249
imp 942 3250
all 3251
all 3252
spec 2327 1239 2328
spec 3253 1 3254
spec 3245 478 3255
spec 3238 96 3256
mp 911 3257 988
+ 775 1436
= 3259 775
imp 2055 3260
imp 911 3261
+ 784 1443
= 3263 937
imp 2061 3264
imp 911 3265
all 3266
+ 793 1451
= 3268 217
imp 2068 3269
imp 942 3270
all 3271
all 3272
+ 2352 641
= 3274 217
imp 1769 3275
imp 942 3276
all 3277
all 3278
all 3279
spec 981 477 982
spec 3280 1238 3281
spec 3273 1 3282
spec 3267 477 3283
spec 3262 111 3284
mp 911 3285 988
mp 2053 3286 2106
mp 3232 3258 3287
mp 3204 3230 3288
mp 3173 3202 3289
mp 3131 3171 3290
= 0 3128
= 3125 2375
imp 88 3293
imp 2374 3294
spec 2390 0 2391
spec 2389 2140 3296
spec 3295 3128 3297
mp 2372 3298 2460
+ 452 3132
= 0 3300
= 3300 0
add0 0
law 3303
+ 0 3127
+ 8 3132
= 3306 11
= 3132 0
+ 1 2796
+ 1 2802
= 3310 5
refl 3309
law 3312
subst 3311 2796 1 3096 3313
= 3132 3100
refl 3127
law 3316
subst 3315 473 1 2537 3317
subst 3308 3309 910 3314 3318
subst 3308 910 1 2492 3319
refl 3305
law 3321
subst 3307 3127 1 3320 3322
+ 0 3132
= 3300 3324
spec 56 0 261
refl 3128
law 3327
subst 3325 55 0 3326 3328
subst 3302 3305 2 3323 3329
subst 3302 2 0 3304 3330
subst 3301 3128 0 3331 3328
mp 3292 3299 3332
subst 3126 3129 482 3291 3333
spec 197 0 261
subst 871 196 482 3334 3335
mp 867 3124 3336
subst 466 483 464 866 3337
refl 442
law 3339
subst 465 442 464 3338 3340
+ 51 3127
+ 464 3342
+ 463 3127
= 3344 463
+ 505 3132
= 3346 505
+ 51 3132
+ 510 3348
= 3349 510
imp 3347 3350
imp 608 3351
+ 514 458
+ 488 3353
+ 456 3354
+ 455 3355
+ 454 3356
+ 3357 3140
= 3358 8
+ 55 3357
+ 51 3140
+ 3360 3361
= 3362 531
imp 3359 3363
imp 608 3364
all 3365
+ 537 458
+ 514 3367
+ 488 3368
+ 456 3369
+ 455 3370
+ 3371 3149
= 3372 8
+ 55 3371
+ 51 3149
+ 3374 3375
= 3376 217
imp 3373 3377
imp 627 3378
all 3379
all 3380
+ 559 458
+ 537 3382
+ 514 3383
+ 488 3384
+ 456 3385
+ 3386 96
= 3387 8
+ 55 3386
+ 3389 641
= 3390 217
imp 3388 3391
imp 627 3392
all 3393
all 3394
all 3395
spec 657 463 670
spec 3396 3127 3397
spec 3381 54 3398
spec 3366 463 3399
spec 3352 0 3400
mp 608 3401 676
+ 462 2796
= 3403 462
+ 504 2802
= 3405 504
+ 614 3176
= 3407 614
imp 3406 3408
imp 608 3409
+ 3356 2811
= 3411 8
+ 55 3356
+ 3413 3183
= 3414 531
imp 3412 3415
imp 608 3416
all 3417
+ 3370 2821
= 3419 8
+ 55 3370
+ 3421 3191
= 3422 217
imp 3420 3423
imp 627 3424
all 3425
all 3426
+ 3385 96
= 3428 8
+ 55 3385
+ 3430 641
= 3431 217
imp 3429 3432
imp 627 3433
all 3434
all 3435
all 3436
spec 657 462 670
spec 3437 2796 3438
spec 3427 54 3439
spec 3418 462 3440
spec 3410 8 3441
mp 608 3442 676
+ 461 1240
= 3444 461
+ 503 1251
= 3446 503
+ 685 2899
= 3448 685
imp 3447 3449
imp 608 3450
+ 3355 1266
= 3452 8
+ 55 3355
+ 3454 2906
= 3455 531
imp 3453 3456
imp 608 3457
all 3458
+ 3369 1282
= 3460 8
+ 55 3369
+ 3462 2914
= 3463 217
imp 3461 3464
imp 627 3465
all 3466
all 3467
+ 3384 96
= 3469 8
+ 55 3384
+ 3471 641
= 3472 217
imp 3470 3473
imp 627 3474
all 3475
all 3476
all 3477
spec 657 461 670
spec 3478 1240 3479
spec 3468 54 3480
spec 3459 461 3481
spec 3451 20 3482
mp 608 3483 676
+ 460 1239
= 3485 460
+ 502 1250
= 3487 502
+ 731 1405
= 3489 731
imp 3488 3490
imp 608 3491
+ 3354 1265
= 3493 8
+ 55 3354
+ 3495 1412
= 3496 531
imp 3494 3497
imp 608 3498
all 3499
+ 3368 1281
= 3501 8
+ 55 3368
+ 3503 1420
= 3504 217
imp 3502 3505
imp 627 3506
all 3507
all 3508
+ 3383 96
= 3510 8
+ 55 3383
+ 3512 641
= 3513 217
imp 3511 3514
imp 627 3515
all 3516
all 3517
all 3518
spec 657 460 670
spec 3519 1239 3520
spec 3509 54 3521
spec 3500 460 3522
spec 3492 96 3523
mp 608 3524 676
+ 459 1238
= 3526 459
+ 501 1249
= 3528 501
+ 777 1436
= 3530 777
imp 3529 3531
imp 608 3532
+ 3353 1264
= 3534 8
+ 55 3353
+ 3536 1443
= 3537 531
imp 3535 3538
imp 608 3539
all 3540
+ 3367 1280
= 3542 8
+ 55 3367
+ 3544 1451
= 3545 217
imp 3543 3546
imp 627 3547
all 3548
all 3549
+ 3382 96
= 3551 8
+ 55 3382
+ 3553 641
= 3554 217
imp 3552 3555
imp 627 3556
all 3557
all 3558
all 3559
spec 657 459 670
spec 3560 1238 3561
spec 3550 54 3562
spec 3541 459 3563
spec 3533 111 3564
mp 608 3565 676
+ 458 1
= 3567 458
+ 821 1463
= 3569 821
imp 3568 3570
imp 608 3571
= 3567 8
= 3569 531
imp 3573 3574
imp 608 3575
all 3576
= 3569 217
imp 3573 3578
imp 627 3579
all 3580
all 3581
+ 458 96
= 3583 8
+ 821 641
= 3585 217
imp 3584 3586
imp 627 3587
all 3588
all 3589
all 3590
spec 657 458 670
spec 3591 1 3592
spec 3582 54 3593
spec 3577 458 3594
spec 3572 207 3595
mp 608 3596 676
spec 3 458 261
mp 3568 3597 3598
mp 3527 3566 3599
mp 3486 3525 3600
mp 3445 3484 3601
mp 3404 3443 3602
mp 3345 3402 3603
= 1 3342
= 443 464
+ 452 505
= 368 3607
= 1 0
+ 3607 0
= 450 3610
imp 3609 3611
imp 3608 3612
= 399 8
+ 399 1
= 3615 11
imp 3609 3616
imp 3614 3617
all 3618
= 426 8
+ 426 20
= 3621 11
imp 187 3622
imp 3620 3623
all 3624
all 3625
spec 194 443 261
spec 3626 1 3627
spec 3619 464 3628
spec 3613 3342 3629
= 368 0
+ 54 377
+ 54 367
= 3633 0
+ 55 471
+ 2140 3635
+ 481 471
= 3637 463
+ 499 493
= 3639 505
+ 55 493
+ 2155 3641
= 3642 510
imp 3640 3643
imp 487 3644
+ 525 519
= 3646 8
+ 55 519
+ 2167 3648
= 3649 531
imp 3647 3650
imp 487 3651
all 3652
+ 548 542
= 3654 8
+ 55 542
+ 2180 3656
= 3657 217
imp 3655 3658
imp 536 3659
all 3660
all 3661
spec 3165 471 3166
spec 3662 54 3663
spec 3653 463 3664
spec 3645 0 3665
mp 487 3666 603
+ 480 470
= 3668 462
+ 498 492
= 3670 504
+ 612 611
= 3672 614
imp 3671 3673
imp 487 3674
+ 524 518
= 3676 8
+ 621 620
= 3678 531
imp 3677 3679
imp 487 3680
all 3681
+ 547 541
= 3683 8
+ 631 630
= 3685 217
imp 3684 3686
imp 536 3687
all 3688
all 3689
+ 2236 568
= 3691 217
imp 2235 3692
imp 536 3693
all 3694
all 3695
all 3696
spec 584 480 597
spec 3697 470 3698
spec 3690 54 3699
spec 3682 462 3700
spec 3675 8 3701
mp 487 3702 603
+ 479 469
= 3704 461
+ 497 491
= 3706 503
+ 683 682
= 3708 685
imp 3707 3709
imp 487 3710
+ 523 517
= 3712 8
+ 692 691
= 3714 531
imp 3713 3715
imp 487 3716
all 3717
+ 546 540
= 3719 8
+ 701 700
= 3721 217
imp 3720 3722
imp 536 3723
all 3724
all 3725
+ 2278 568
= 3727 217
imp 2277 3728
imp 536 3729
all 3730
all 3731
all 3732
spec 584 479 597
spec 3733 469 3734
spec 3726 54 3735
spec 3718 461 3736
spec 3711 20 3737
mp 487 3738 603
+ 478 468
= 3740 460
+ 496 490
= 3742 502
+ 729 728
= 3744 731
imp 3743 3745
imp 487 3746
+ 522 516
= 3748 8
+ 738 737
= 3750 531
imp 3749 3751
imp 487 3752
all 3753
+ 545 539
= 3755 8
+ 747 746
= 3757 217
imp 3756 3758
imp 536 3759
all 3760
all 3761
+ 2320 568
= 3763 217
imp 2319 3764
imp 536 3765
all 3766
all 3767
all 3768
spec 584 478 597
spec 3769 468 3770
spec 3762 54 3771
spec 3754 460 3772
spec 3747 96 3773
mp 487 3774 603
+ 477 467
= 3776 459
+ 495 489
= 3778 501
+ 775 774
= 3780 777
imp 3779 3781
imp 487 3782
+ 521 515
= 3784 8
+ 784 783
= 3786 531
imp 3785 3787
imp 487 3788
all 3789
+ 544 538
= 3791 8
+ 793 792
= 3793 217
imp 3792 3794
imp 536 3795
all 3796
all 3797
spec 2359 467 2360
spec 3798 54 3799
spec 3790 459 3800
spec 3783 111 3801
mp 487 3802 603
+ 54 457
= 3804 458
+ 819 818
= 3806 821
imp 3805 3807
imp 487 3808
= 3804 8
= 3806 531
imp 3810 3811
imp 487 3812
all 3813
= 3806 217
imp 3810 3815
imp 536 3816
all 3817
all 3818
spec 1804 457 1805
spec 3819 54 3820
spec 3814 458 3821
spec 3809 207 3822
mp 487 3823 603
= 3804 0
+ 0 54
= 196 3826
spec 18 54 261
spec 3827 457 3828
subst 3825 816 458 860 3829
mp 3805 3824 3830
mp 3777 3803 3831
mp 3741 3775 3832
mp 3705 3739 3833
mp 3669 3703 3834
mp 3638 3667 3835
= 377 3635
= 367 0
= 3633 2375
imp 3838 3839
imp 2374 3840
= 398 0
+ 54 398
= 3843 11
imp 3842 3844
imp 2379 3845
all 3846
spec 2390 377 2391
spec 3847 2140 3848
spec 3841 3635 3849
mp 2372 3850 2460
+ 199 469
+ 452 3852
+ 55 3853
+ 3854 1243
+ 3853 1242
= 3856 471
+ 474 491
+ 453 3858
+ 3859 1253
= 3860 493
+ 55 3859
+ 3862 1257
= 3863 3641
imp 3861 3864
imp 608 3865
+ 475 517
+ 454 3867
+ 3868 1268
= 3869 8
+ 55 3868
+ 3871 1272
= 3872 531
imp 3870 3873
imp 608 3874
all 3875
+ 476 540
+ 455 3877
+ 3878 1284
= 3879 8
+ 55 3878
+ 3881 1288
= 3882 217
imp 3880 3883
imp 627 3884
all 3885
all 3886
+ 494 562
+ 456 3888
+ 3889 96
= 3890 8
+ 55 3889
+ 3892 641
= 3893 217
imp 3891 3894
imp 627 3895
all 3896
all 3897
all 3898
spec 657 3853 670
spec 3899 1242 3900
spec 3887 54 3901
spec 3876 471 3902
spec 3866 0 3903
mp 608 3904 676
+ 3852 1241
= 3906 470
+ 3858 1252
= 3908 492
+ 55 3858
+ 3910 1318
= 3911 611
imp 3909 3912
imp 608 3913
+ 3867 1267
= 3915 8
+ 55 3867
+ 3917 1326
= 3918 531
imp 3916 3919
imp 608 3920
all 3921
+ 3877 1283
= 3923 8
+ 55 3877
+ 3925 1335
= 3926 217
imp 3924 3927
imp 627 3928
all 3929
all 3930
+ 3888 96
= 3932 8
+ 55 3888
+ 3934 641
= 3935 217
imp 3933 3936
imp 627 3937
all 3938
all 3939
all 3940
spec 657 3852 670
spec 3941 1241 3942
spec 3931 54 3943
spec 3922 470 3944
spec 3914 8 3945
mp 608 3946 676
+ 469 1240
= 3948 469
+ 491 1251
= 3950 491
+ 51 491
+ 3952 1363
= 3953 682
imp 3951 3954
imp 487 3955
+ 517 1266
= 3957 8
+ 51 517
+ 3959 1371
= 3960 531
imp 3958 3961
imp 487 3962
all 3963
+ 540 1282
= 3965 8
+ 51 540
+ 3967 1380
= 3968 217
imp 3966 3969
imp 536 3970
all 3971
all 3972
+ 51 562
+ 3974 568
= 3975 217
imp 709 3976
imp 536 3977
all 3978
all 3979
all 3980
spec 584 469 597
spec 3981 1240 3982
spec 3973 54 3983
spec 3964 469 3984
spec 3956 20 3985
mp 487 3986 603
+ 468 1239
= 3988 468
+ 490 1250
= 3990 490
+ 728 1405
= 3992 728
imp 3991 3993
imp 608 3994
+ 516 1265
= 3996 8
+ 737 1412
= 3998 531
imp 3997 3999
imp 608 4000
all 4001
+ 539 1281
= 4003 8
+ 746 1420
= 4005 217
imp 4004 4006
imp 627 4007
all 4008
all 4009
spec 763 1239 764
spec 4010 54 4011
spec 4002 468 4012
spec 3995 96 4013
mp 608 4014 676
+ 467 1238
= 4016 467
+ 489 1249
= 4018 489
+ 774 1436
= 4020 774
imp 4019 4021
imp 608 4022
+ 515 1264
= 4024 8
+ 783 1443
= 4026 531
imp 4025 4027
imp 608 4028
all 4029
+ 538 1280
= 4031 8
+ 792 1451
= 4033 217
imp 4032 4034
imp 627 4035
all 4036
all 4037
spec 809 1238 810
spec 4038 54 4039
spec 4030 467 4040
spec 4023 111 4041
mp 608 4042 676
= 851 457
+ 818 1463
= 4045 818
imp 4044 4046
imp 608 4047
= 851 8
= 4045 531
imp 4049 4050
imp 608 4051
all 4052
= 4045 217
imp 4049 4054
imp 627 4055
all 4056
all 4057
spec 843 1 844
spec 4058 54 4059
spec 4053 457 4060
spec 4048 207 4061
mp 608 4062 676
mp 4044 4063 854
mp 4017 4043 4064
mp 3989 4015 4065
mp 3949 3987 4066
mp 3907 3947 4067
mp 3857 3905 4068
= 376 3854
+ 452 3859
= 366 4071
+ 4071 0
= 367 4073
imp 273 4074
imp 4072 4075
= 397 8
= 398 11
imp 285 4078
imp 4077 4079
all 4080
= 424 8
+ 424 20
= 4083 11
imp 187 4084
imp 4082 4085
all 4086
all 4087
spec 194 376 261
spec 4088 20 4089
spec 4081 3854 4090
spec 4076 1243 4091
= 366 0
+ 474 468
+ 199 4094
+ 452 4095
+ 55 4096
+ 4097 1851
+ 4096 1850
= 4099 3853
+ 475 490
+ 474 4101
+ 453 4102
+ 4103 1860
= 4104 3859
+ 55 4103
+ 4106 1864
= 4107 3862
imp 4105 4108
imp 608 4109
+ 476 516
+ 475 4111
+ 454 4112
+ 4113 1874
= 4114 8
+ 55 4113
+ 4116 1878
= 4117 531
imp 4115 4118
imp 608 4119
all 4120
+ 494 539
+ 476 4122
+ 455 4123
+ 4124 1889
= 4125 8
+ 55 4124
+ 4127 1893
= 4128 217
imp 4126 4129
imp 627 4130
all 4131
all 4132
+ 520 561
+ 494 4134
+ 456 4135
+ 4136 96
= 4137 8
+ 55 4136
+ 4139 641
= 4140 217
imp 4138 4141
imp 627 4142
all 4143
all 4144
all 4145
spec 657 4096 670
spec 4146 1850 4147
spec 4133 54 4148
spec 4121 3853 4149
spec 4110 0 4150
mp 608 4151 676
+ 4095 1849
= 4153 3852
+ 4102 1859
= 4155 3858
+ 55 4102
+ 4157 1924
= 4158 3910
imp 4156 4159
imp 608 4160
+ 4112 1873
= 4162 8
+ 55 4112
+ 4164 1932
= 4165 531
imp 4163 4166
imp 608 4167
all 4168
+ 4123 1888
= 4170 8
+ 55 4123
+ 4172 1941
= 4173 217
imp 4171 4174
imp 627 4175
all 4176
all 4177
+ 4135 96
= 4179 8
+ 55 4135
+ 4181 641
= 4182 217
imp 4180 4183
imp 627 4184
all 4185
all 4186
all 4187
spec 657 4095 670
spec 4188 1849 4189
spec 4178 54 4190
spec 4169 3852 4191
spec 4161 8 4192
mp 608 4193 676
+ 4094 1848
= 4195 469
+ 4101 1858
= 4197 491
+ 51 4101
+ 4199 1969
= 4200 3952
imp 4198 4201
imp 911 4202
+ 4111 1872
= 4204 8
+ 51 4111
+ 4206 1977
= 4207 937
imp 4205 4208
imp 911 4209
all 4210
+ 4122 1887
= 4212 8
+ 51 4122
+ 4214 1986
= 4215 217
imp 4213 4216
imp 942 4217
all 4218
all 4219
+ 4134 96
= 4221 8
+ 51 4134
+ 4223 641
= 4224 217
imp 4222 4225
imp 942 4226
all 4227
all 4228
all 4229
spec 981 4094 982
spec 4230 1848 4231
spec 4220 1 4232
spec 4211 469 4233
spec 4203 20 4234
mp 911 4235 988
+ 51 490
+ 4237 2014
= 4238 728
imp 3991 4239
imp 487 4240
+ 51 516
+ 4242 2022
= 4243 531
imp 3997 4244
imp 487 4245
all 4246
+ 51 539
+ 4248 2031
= 4249 217
imp 4004 4250
imp 536 4251
all 4252
all 4253
+ 51 561
+ 4255 568
= 4256 217
imp 755 4257
imp 536 4258
all 4259
all 4260
all 4261
spec 584 468 597
spec 4262 1239 4263
spec 4254 54 4264
spec 4247 468 4265
spec 4241 96 4266
mp 487 4267 603
mp 3989 4268 4065
mp 4196 4236 4269
mp 4154 4194 4270
mp 4100 4152 4271
= 375 4097
+ 452 4103
= 365 4274
+ 4274 0
= 366 4276
imp 285 4277
imp 4275 4278
= 396 8
= 397 11
imp 2121 4281
imp 4280 4282
all 4283
= 423 8
+ 423 20
= 4286 11
imp 187 4287
imp 4285 4288
all 4289
all 4290
spec 194 375 261
spec 4291 96 4292
spec 4284 4097 4293
spec 4279 1851 4294
= 365 0
+ 475 467
+ 474 4297
+ 199 4298
+ 452 4299
+ 55 4300
+ 4301 2145
+ 4300 2144
= 4303 4096
+ 476 489
+ 475 4305
+ 474 4306
+ 453 4307
+ 4308 2152
= 4309 4103
+ 55 4308
+ 4311 2156
= 4312 4106
imp 4310 4313
imp 608 4314
+ 494 515
+ 476 4316
+ 475 4317
+ 454 4318
+ 4319 2164
= 4320 8
+ 55 4319
+ 4322 2168
= 4323 531
imp 4321 4324
imp 608 4325
all 4326
+ 520 538
+ 494 4328
+ 476 4329
+ 455 4330
+ 4331 2177
= 4332 8
+ 55 4331
+ 4334 2181
= 4335 217
imp 4333 4336
imp 627 4337
all 4338
all 4339
+ 543 560
+ 520 4341
+ 494 4342
+ 456 4343
+ 4344 96
= 4345 8
+ 55 4344
+ 4347 641
= 4348 217
imp 4346 4349
imp 627 4350
all 4351
all 4352
all 4353
spec 657 4300 670
spec 4354 2144 4355
spec 4340 54 4356
spec 4327 4096 4357
spec 4315 0 4358
mp 608 4359 676
+ 4299 2143
= 4361 4095
+ 4307 2151
= 4363 4102
+ 55 4307
+ 4365 2212
= 4366 4157
imp 4364 4367
imp 608 4368
+ 4318 2163
= 4370 8
+ 55 4318
+ 4372 2219
= 4373 531
imp 4371 4374
imp 608 4375
all 4376
+ 4330 2176
= 4378 8
+ 55 4330
+ 4380 2227
= 4381 217
imp 4379 4382
imp 627 4383
all 4384
all 4385
+ 4343 96
= 4387 8
+ 55 4343
+ 4389 641
= 4390 217
imp 4388 4391
imp 627 4392
all 4393
all 4394
all 4395
spec 657 4299 670
spec 4396 2143 4397
spec 4386 54 4398
spec 4377 4095 4399
spec 4369 8 4400
mp 608 4401 676
+ 4298 2142
= 4403 4094
+ 4306 2150
= 4405 4101
+ 51 4306
+ 4407 2254
= 4408 4199
imp 4406 4409
imp 911 4410
+ 4317 2162
= 4412 8
+ 51 4317
+ 4414 2261
= 4415 937
imp 4413 4416
imp 911 4417
all 4418
+ 4329 2175
= 4420 8
+ 51 4329
+ 4422 2269
= 4423 217
imp 4421 4424
imp 942 4425
all 4426
all 4427
+ 4342 96
= 4429 8
+ 51 4342
+ 4431 641
= 4432 217
imp 4430 4433
imp 942 4434
all 4435
all 4436
all 4437
spec 981 4298 982
spec 4438 2142 4439
spec 4428 1 4440
spec 4419 4094 4441
spec 4411 20 4442
mp 911 4443 988
+ 4297 2141
= 4445 468
+ 4305 2149
= 4447 490
+ 51 4305
+ 4449 2296
= 4450 4237
imp 4448 4451
imp 911 4452
+ 4316 2161
= 4454 8
+ 51 4316
+ 4456 2303
= 4457 937
imp 4455 4458
imp 911 4459
all 4460
+ 4328 2174
= 4462 8
+ 51 4328
+ 4464 2311
= 4465 217
imp 4463 4466
imp 942 4467
all 4468
all 4469
+ 4341 96
= 4471 8
+ 51 4341
+ 4473 641
= 4474 217
imp 4472 4475
imp 942 4476
all 4477
all 4478
all 4479
spec 981 4297 982
spec 4480 2141 4481
spec 4470 1 4482
spec 4461 468 4483
spec 4453 96 4484
mp 911 4485 988
+ 51 489
+ 4487 2334
= 4488 774
imp 4019 4489
imp 487 4490
+ 51 515
+ 4492 2339
= 4493 531
imp 4025 4494
imp 487 4495
all 4496
+ 51 538
+ 4498 2345
= 4499 217
imp 4032 4500
imp 536 4501
all 4502
all 4503
+ 51 560
+ 4505 568
= 4506 217
imp 801 4507
imp 536 4508
all 4509
all 4510
all 4511
spec 584 467 597
spec 4512 1238 4513
spec 4504 54 4514
spec 4497 467 4515
spec 4491 111 4516
mp 487 4517 603
mp 4017 4518 4064
mp 4446 4486 4519
mp 4404 4444 4520
mp 4362 4402 4521
mp 4304 4360 4522
= 374 4301
+ 452 4308
= 364 4525
+ 4525 0
= 365 4527
imp 2121 4528
imp 4526 4529
= 395 8
= 396 11
imp 1821 4532
imp 4531 4533
all 4534
= 422 8
+ 422 20
= 4537 11
imp 187 4538
imp 4536 4539
all 4540
all 4541
spec 194 374 261
spec 4542 111 4543
spec 4535 4301 4544
spec 4530 2145 4545
= 364 0
+ 475 899
+ 474 4548
+ 199 4549
+ 473 4550
+ 51 4551
+ 55 905
+ 4552 4553
+ 4551 905
= 4555 4300
+ 476 912
+ 475 4557
+ 474 4558
+ 199 4559
+ 4560 917
= 4561 4308
+ 51 4560
+ 55 917
+ 4563 4564
= 4565 4311
imp 4562 4566
imp 487 4567
+ 494 926
+ 476 4569
+ 475 4570
+ 474 4571
+ 4572 931
= 4573 8
+ 51 4572
+ 55 931
+ 4575 4576
= 4577 531
imp 4574 4578
imp 487 4579
all 4580
+ 520 943
+ 494 4582
+ 476 4583
+ 475 4584
+ 4585 948
= 4586 8
+ 51 4585
+ 55 948
+ 4588 4589
= 4590 217
imp 4587 4591
imp 536 4592
all 4593
all 4594
+ 543 959
+ 520 4596
+ 494 4597
+ 476 4598
+ 4599 96
= 4600 8
+ 51 4599
+ 4602 568
= 4603 217
imp 4601 4604
imp 536 4605
all 4606
all 4607
all 4608
spec 584 4551 597
spec 4609 905 4610
spec 4595 54 4611
spec 4581 4300 4612
spec 4568 0 4613
mp 487 4614 603
+ 4550 480
= 4616 4299
+ 4559 498
= 4618 4307
+ 51 4559
+ 4620 995
= 4621 4365
imp 4619 4622
imp 487 4623
+ 4571 524
= 4625 8
+ 51 4571
+ 4627 1003
= 4628 531
imp 4626 4629
imp 487 4630
all 4631
+ 4584 547
= 4633 8
+ 51 4584
+ 4635 1012
= 4636 217
imp 4634 4637
imp 536 4638
all 4639
all 4640
+ 4598 96
= 4642 8
+ 51 4598
+ 4644 568
= 4645 217
imp 4643 4646
imp 536 4647
all 4648
all 4649
all 4650
spec 584 4550 597
spec 4651 480 4652
spec 4641 54 4653
spec 4632 4299 4654
spec 4624 8 4655
mp 487 4656 603
+ 4549 479
= 4658 4298
+ 4558 497
= 4660 4306
+ 51 4558
+ 4662 683
= 4663 4407
imp 4661 4664
imp 911 4665
+ 4570 523
= 4667 8
+ 51 4570
+ 4669 692
= 4670 937
imp 4668 4671
imp 911 4672
all 4673
+ 4583 546
= 4675 8
+ 51 4583
+ 4677 701
= 4678 217
imp 4676 4679
imp 942 4680
all 4681
all 4682
+ 4597 96
= 4684 8
+ 51 4597
+ 4686 641
= 4687 217
imp 4685 4688
imp 942 4689
all 4690
all 4691
all 4692
spec 981 4549 982
spec 4693 479 4694
spec 4683 1 4695
spec 4674 4298 4696
spec 4666 20 4697
mp 911 4698 988
+ 4548 478
= 4700 4297
+ 4557 496
= 4702 4305
+ 51 4557
+ 4704 729
= 4705 4449
imp 4703 4706
imp 911 4707
+ 4569 522
= 4709 8
+ 51 4569
+ 4711 738
= 4712 937
imp 4710 4713
imp 911 4714
all 4715
+ 4582 545
= 4717 8
+ 51 4582
+ 4719 747
= 4720 217
imp 4718 4721
imp 942 4722
all 4723
all 4724
+ 4596 96
= 4726 8
+ 51 4596
+ 4728 641
= 4729 217
imp 4727 4730
imp 942 4731
all 4732
all 4733
all 4734
spec 981 4548 982
spec 4735 478 4736
spec 4725 1 4737
spec 4716 4297 4738
spec 4708 96 4739
mp 911 4740 988
+ 51 912
+ 4742 775
= 4743 4487
imp 1122 4744
imp 911 4745
+ 51 926
+ 4747 784
= 4748 937
imp 1129 4749
imp 911 4750
all 4751
+ 51 943
+ 4753 793
= 4754 217
imp 1137 4755
imp 942 4756
all 4757
all 4758
+ 51 959
+ 4760 641
= 4761 217
imp 1146 4762
imp 942 4763
all 4764
all 4765
all 4766
spec 981 899 982
spec 4767 477 4768
spec 4759 1 4769
spec 4752 467 4770
spec 4746 111 4771
mp 911 4772 988
mp 1120 4773 1202
mp 4701 4741 4774
mp 4659 4699 4775
mp 4617 4657 4776
mp 4556 4615 4777
= 10 4553
= 228 4552
+ 473 4560
= 265 4781
= 363 0
+ 4781 0
= 364 4784
imp 4783 4785
imp 4782 4786
= 394 0
= 395 11
imp 4788 4789
imp 2126 4790
all 4791
= 268 8
+ 268 20
= 4794 11
imp 187 4795
imp 4793 4796
all 4797
all 4798
spec 194 228 261
spec 4799 10 4800
spec 4792 4552 4801
spec 4787 4553 4802
= 265 0
= 2380 0
+ 2140 1524
+ 481 1523
= 4807 4551
+ 499 1536
= 4809 4560
+ 2155 1540
= 4811 4563
imp 4810 4812
imp 911 4813
+ 525 1553
= 4815 8
+ 2167 1557
= 4817 937
imp 4816 4818
imp 911 4819
all 4820
+ 548 1571
= 4822 8
+ 2180 1575
= 4824 217
imp 4823 4825
imp 942 4826
all 4827
all 4828
spec 2201 1523 2202
spec 4829 1 4830
spec 4821 4551 4831
spec 4814 0 4832
mp 911 4833 988
+ 480 1522
= 4835 4550
+ 498 1535
= 4837 4559
+ 612 1609
= 4839 4620
imp 4838 4840
imp 911 4841
+ 524 1552
= 4843 8
+ 621 1617
= 4845 937
imp 4844 4846
imp 911 4847
all 4848
+ 547 1570
= 4850 8
+ 631 1626
= 4852 217
imp 4851 4853
imp 942 4854
all 4855
all 4856
spec 2243 1522 2244
spec 4857 1 4858
spec 4849 4550 4859
spec 4842 8 4860
mp 911 4861 988
+ 479 1521
= 4863 4549
+ 497 1534
= 4865 4558
+ 683 1654
= 4867 4662
imp 4866 4868
imp 911 4869
+ 523 1551
= 4871 8
+ 692 1662
= 4873 937
imp 4872 4874
imp 911 4875
all 4876
+ 546 1569
= 4878 8
+ 701 1671
= 4880 217
imp 4879 4881
imp 942 4882
all 4883
all 4884
spec 2285 1521 2286
spec 4885 1 4886
spec 4877 4549 4887
spec 4870 20 4888
mp 911 4889 988
+ 478 1520
= 4891 4548
+ 496 1533
= 4893 4557
+ 729 1699
= 4895 4704
imp 4894 4896
imp 911 4897
+ 522 1550
= 4899 8
+ 738 1707
= 4901 937
imp 4900 4902
imp 911 4903
all 4904
+ 545 1568
= 4906 8
+ 747 1716
= 4908 217
imp 4907 4909
imp 942 4910
all 4911
all 4912
spec 2327 1520 2328
spec 4913 1 4914
spec 4905 4548 4915
spec 4898 96 4916
mp 911 4917 988
+ 775 1744
= 4919 4742
imp 1742 4920
imp 911 4921
+ 784 1752
= 4923 937
imp 1750 4924
imp 911 4925
all 4926
+ 793 1761
= 4928 217
imp 1759 4929
imp 942 4930
all 4931
all 4932
spec 3280 1519 3281
spec 4933 1 4934
spec 4927 899 4935
spec 4922 111 4936
mp 911 4937 988
mp 1740 4938 1811
mp 4892 4918 4939
mp 4864 4890 4940
mp 4836 4862 4941
mp 4808 4834 4942
= 2380 2375
imp 1821 4944
imp 2374 4945
+ 54 244
= 4947 11
imp 1827 4948
imp 2379 4949
all 4950
spec 2390 207 2391
spec 4951 2140 4952
spec 4946 1524 4953
mp 2372 4954 2460
mp 1817 4955 2725
subst 4805 4806 4552 4943 4956
spec 197 207 261
subst 4804 658 4552 4957 4958
mp 4780 4803 4959
+ 906 3128
+ 905 3127
= 4962 905
+ 917 3132
= 4964 917
+ 921 3135
= 4966 4564
imp 4965 4967
imp 487 4968
+ 931 3140
= 4970 8
+ 935 3143
= 4972 531
imp 4971 4973
imp 487 4974
all 4975
+ 948 3149
= 4977 8
+ 952 3152
= 4979 217
imp 4978 4980
imp 536 4981
all 4982
all 4983
+ 456 2190
+ 4985 96
= 4986 8
+ 51 4985
+ 4988 568
= 4989 217
imp 4987 4990
imp 536 4991
all 4992
all 4993
all 4994
spec 584 905 597
spec 4995 3127 4996
spec 4984 54 4997
spec 4976 905 4998
spec 4969 0 4999
mp 487 5000 603
+ 995 3176
= 5002 995
imp 3175 5003
imp 608 5004
+ 1003 3183
= 5006 531
imp 3182 5007
imp 608 5008
all 5009
+ 1012 3191
= 5011 217
imp 3190 5012
imp 627 5013
all 5014
all 5015
+ 55 2190
+ 5017 641
= 5018 217
imp 2235 5019
imp 627 5020
all 5021
all 5022
all 5023
spec 657 480 670
spec 5024 2796 5025
spec 5016 54 5026
spec 5010 480 5027
spec 5005 8 5028
mp 608 5029 676
mp 3173 5030 3289
mp 4963 5001 5031
= 9 906
+ 473 917
= 130 5034
+ 5034 0
= 363 5036
imp 88 5037
imp 5035 5038
= 393 8
= 394 11
imp 187 5041
imp 5040 5042
all 5043
= 317 8
+ 317 20
= 5046 11
imp 187 5047
imp 5045 5048
all 5049
all 5050
spec 194 9 261
spec 5051 0 5052
spec 5044 906 5053
spec 5039 3128 5054
= 2385 0
+ 2140 2798
+ 481 2797
= 5058 905
+ 499 2803
= 5060 917
+ 2155 2806
= 5062 921
imp 5061 5063
imp 911 5064
+ 525 2812
= 5066 8
+ 2167 2815
= 5068 937
imp 5067 5069
imp 911 5070
all 5071
+ 548 2822
= 5073 8
+ 2180 2825
= 5075 217
imp 5074 5076
imp 942 5077
all 5078
all 5079
spec 2201 2797 2202
spec 5080 1 5081
spec 5072 905 5082
spec 5065 0 5083
mp 911 5084 988
+ 612 2857
= 5086 995
imp 3175 5087
imp 487 5088
+ 621 2864
= 5090 531
imp 3182 5091
imp 487 5092
all 5093
+ 631 2872
= 5095 217
imp 3190 5096
imp 536 5097
all 5098
all 5099
spec 3697 2796 3698
spec 5100 54 5101
spec 5094 480 5102
spec 5089 8 5103
mp 487 5104 603
mp 3173 5105 3289
mp 5059 5085 5106
= 2385 2375
imp 187 5108
imp 2374 5109
= 1178 11
imp 273 5111
imp 2379 5112
all 5113
spec 2390 8 2391
spec 5114 2140 5115
spec 5110 2798 5116
mp 2372 5117 2460
mp 3049 5118 3118
subst 5056 5057 906 5107 5119
spec 197 8 261
subst 877 3125 906 5120 5121
mp 5033 5055 5122
mp 3292 5123 3332
subst 4783 4961 4553 5032 5124
mp 4779 4960 5125
subst 4547 4554 4301 4778 5126
mp 4524 4546 5127
mp 2371 5128 2554
subst 4296 4302 4097 4523 5129
mp 4273 4295 5130
mp 2112 5131 2638
subst 4093 4098 3854 4272 5132
mp 4070 4092 5133
mp 1489 5134 2792
subst 3838 3855 3635 4069 5135
mp 3837 3851 5136
subst 3634 3636 464 3836 5137
spec 197 377 261
subst 3631 3632 464 5138 5139
mp 3606 3630 5140
= 1 3127
= 1 2397
imp 3609 5143
spec 203 1 2400
spec 5144 3127 5145
= 1 2796
= 1 200
imp 3609 5148
spec 2409 1 2410
spec 5149 2796 5150
= 1 1240
= 1 2406
imp 3609 5153
spec 2419 1 2420
spec 5154 1240 5155
= 1 1239
= 1 2416
imp 3609 5158
spec 2429 1 2430
spec 5159 1239 5160
= 1 1238
= 1 2426
imp 3609 5163
spec 2439 1 2440
spec 5164 1238 5165
= 1 1
= 1 2436
imp 3609 5168
spec 2449 1 2450
spec 5169 1 5170
refl 1
law 5172
mp 5167 5171 5173
mp 5162 5166 5174
mp 5157 5161 5175
mp 5152 5156 5176
mp 5147 5151 5177
mp 5142 5146 5178
mp 3605 5141 5179
subst 451 3343 464 3604 5180
subst 451 464 442 3341 5181
mp 448 449 5182
intro 5183
mp 392 446 5184
+ 382 0
= 5186 366
imp 5187 83
all 5188
imp 5189 83
+ 405 0
= 5191 397
imp 5192 83
all 5193
imp 5194 83
+ 397 8
= 411 5196
imp 5197 83
all 5198
imp 5199 83
imp 166 5200
imp 5195 5201
+ 886 0
= 5203 424
imp 5204 83
all 5205
imp 5206 83
+ 888 0
+ 424 8
= 5208 5209
imp 5210 83
all 5211
imp 5212 83
imp 92 5213
imp 5207 5214
all 5215
+ 268 244
+ 5217 279
+ 5218 206
+ 207 54
+ 5219 5220
+ 5221 0
= 5222 96
imp 5223 83
all 5224
imp 5225 83
+ 5221 20
+ 5227 0
= 5228 119
imp 5229 83
all 5230
imp 5231 83
imp 92 5232
imp 5226 5233
all 5234
all 5235
spec 128 441 261
spec 5236 376 5237
spec 5216 147 5238
spec 5202 20 5239
+ 234 0
= 5241 111
imp 5242 83
all 5243
imp 5244 83
+ 381 0
= 5246 365
imp 5247 83
all 5248
imp 5249 83
+ 403 0
= 5251 396
imp 5252 83
all 5253
imp 5254 83
+ 404 0
= 5256 8
imp 5257 83
all 5258
imp 5259 83
+ 396 8
= 5191 5261
imp 5262 83
all 5263
imp 5264 83
imp 5260 5265
imp 5255 5266
+ 884 0
= 5268 423
imp 5269 83
all 5270
imp 5271 83
+ 1224 0
+ 423 8
= 5273 5274
imp 5275 83
all 5276
imp 5277 83
imp 92 5278
imp 5272 5279
all 5280
+ 5219 0
= 5282 96
imp 5283 83
all 5284
imp 5285 83
+ 5219 20
+ 5287 0
= 5288 119
imp 5289 83
all 5290
imp 5291 83
imp 92 5292
imp 5286 5293
all 5294
all 5295
spec 128 440 261
spec 5296 375 5297
spec 5281 251 5298
spec 5267 96 5299
= 97 207
imp 5301 83
all 5302
imp 5303 83
+ 380 0
= 5305 364
imp 5306 83
all 5307
imp 5308 83
+ 402 0
= 5310 395
imp 5311 83
all 5312
imp 5313 83
+ 395 8
= 5251 5315
imp 5316 83
all 5317
imp 5318 83
imp 347 5319
imp 5314 5320
+ 883 0
= 5322 422
imp 5323 83
all 5324
imp 5325 83
+ 1503 0
+ 422 8
= 5327 5328
imp 5329 83
all 5330
imp 5331 83
imp 92 5332
imp 5326 5333
all 5334
+ 5218 0
= 5336 96
imp 5337 83
all 5338
imp 5339 83
+ 5218 20
+ 5341 0
= 5342 119
imp 5343 83
all 5344
imp 5345 83
imp 92 5346
imp 5340 5347
all 5348
all 5349
spec 128 439 261
spec 5350 374 5351
spec 5335 20 5352
spec 5321 111 5353
= 237 363
imp 5355 83
all 5356
imp 5357 83
+ 379 0
= 5359 265
imp 5360 83
all 5361
imp 5362 83
+ 401 0
= 5364 245
imp 5365 83
all 5366
imp 5367 83
+ 244 0
= 5369 8
imp 5370 83
all 5371
imp 5372 83
+ 245 8
= 5310 5374
imp 5375 83
all 5376
imp 5377 83
imp 5373 5378
imp 5368 5379
+ 882 0
= 5381 268
imp 5382 83
all 5383
imp 5384 83
+ 1833 0
+ 268 8
= 5386 5387
imp 5388 83
all 5389
imp 5390 83
imp 92 5391
imp 5385 5392
all 5393
+ 5217 0
= 5395 96
imp 5396 83
all 5397
imp 5398 83
+ 5217 20
+ 5400 0
= 5401 119
imp 5402 83
all 5403
imp 5404 83
imp 92 5405
imp 5399 5406
all 5407
all 5408
spec 128 318 261
spec 5409 228 5410
spec 5394 207 5411
spec 5380 10 5412
= 5364 8
imp 5414 83
all 5415
imp 5416 83
imp 1843 5417
spec 94 318 261
spec 5418 228 5419
mp 331 5420 261
mp 5363 5413 5421
= 207 10
imp 1821 5373
spec 94 207 261
spec 5424 10 5425
= 0 363
refl 10
law 5428
subst 5427 10 207 261 5429
mp 5423 5426 5430
mp 5358 5422 5431
mp 5309 5354 5432
imp 273 347
spec 94 20 261
spec 5434 111 5435
mp 323 5436 261
mp 5304 5433 5437
mp 5250 5300 5438
imp 1212 5260
spec 94 251 261
spec 5440 96 5441
mp 252 5442 261
mp 5245 5439 5443
mp 5190 5240 5444
mp 359 5445 261
mp 388 5185 5446
mp 373 378 5447
intro 5448
mp 360 362 5449
mp 105 355 5450
+ 393 0
= 5452 8
imp 5453 83
all 5454
imp 5455 83
imp 5456 83
+ 317 0
= 5458 8
imp 5459 83
all 5460
imp 5461 83
imp 5462 83
imp 5463 351
spec 184 20 261
spec 5464 0 5465
+ 382 8
s 5467
+ 5468 0
= 5469 5467
imp 5470 83
all 5471
imp 5472 83
+ 441 0
spec 143 5474 261
+ 366 393
+ 5476 0
= 5477 5467
imp 5478 83
all 5479
imp 5480 83
= 5469 5476
imp 5482 83
all 5483
imp 5484 83
+ 405 20
s 5486
+ 5487 0
+ 397 317
= 5488 5489
imp 5490 83
all 5491
imp 5492 83
+ 5489 0
= 5494 8
imp 5495 83
all 5496
imp 5497 83
= 5488 8
imp 5499 83
all 5500
imp 5501 83
imp 5498 5502
imp 5493 5503
+ 886 96
s 5505
+ 5506 0
= 5507 20
imp 5508 83
all 5509
imp 5510 83
= 5507 8
imp 5512 83
all 5513
imp 5514 83
imp 92 5515
imp 5511 5516
all 5517
+ 376 130
s 5474
spec 109 5520 261
spec 5518 5519 5521
spec 5504 5474 5522
+ 5520 1
= 5524 5519
spec 5483 1 261
+ 5468 1
= 5527 0
= 0 5476
= 5476 0
+ 453 479
+ 473 5531
+ 51 5532
+ 3854 5533
+ 3853 5532
= 5535 463
+ 454 497
+ 199 5537
+ 3859 5538
= 5539 505
+ 51 5538
+ 3862 5541
= 5542 510
imp 5540 5543
imp 608 5544
+ 455 523
+ 474 5546
+ 3868 5547
= 5548 8
+ 51 5547
+ 3871 5550
= 5551 531
imp 5549 5552
imp 608 5553
all 5554
+ 456 546
+ 475 5556
+ 3878 5557
= 5558 8
+ 51 5557
+ 3881 5560
= 5561 217
imp 5559 5562
imp 627 5563
all 5564
all 5565
spec 3899 5532 3900
spec 5566 54 5567
spec 5555 463 5568
spec 5545 0 5569
mp 608 5570 676
+ 3852 5531
= 5572 462
+ 3858 5537
= 5574 504
+ 51 5537
+ 3910 5576
= 5577 614
imp 5575 5578
imp 608 5579
+ 3867 5546
= 5581 8
+ 51 5546
+ 3917 5583
= 5584 531
imp 5582 5585
imp 608 5586
all 5587
+ 3877 5556
= 5589 8
+ 51 5556
+ 3925 5591
= 5592 217
imp 5590 5593
imp 627 5594
all 5595
all 5596
spec 3941 5531 3942
spec 5597 54 5598
spec 5588 462 5599
spec 5580 8 5600
mp 608 5601 676
+ 55 497
+ 3952 5603
= 5604 685
imp 681 5605
imp 487 5606
+ 55 523
+ 3959 5608
= 5609 531
imp 690 5610
imp 487 5611
all 5612
+ 55 546
+ 3967 5614
= 5615 217
imp 699 5616
imp 536 5617
all 5618
all 5619
spec 3981 479 3982
spec 5620 54 5621
spec 5613 461 5622
spec 5607 20 5623
mp 487 5624 603
mp 679 5625 863
mp 5573 5602 5626
mp 5536 5571 5627
= 130 5533
= 393 0
= 5476 4073
imp 5630 5631
imp 4072 5632
= 317 0
= 5489 11
imp 5634 5635
imp 4077 5636
all 5637
spec 4088 130 4089
spec 5638 3854 5639
spec 5633 5533 5640
mp 4070 5641 5133
= 1178 0
+ 2140 1243
+ 481 1242
= 5645 5532
+ 499 1253
= 5647 5538
+ 2155 1257
= 5649 5541
imp 5648 5650
imp 911 5651
+ 525 1268
= 5653 8
+ 2167 1272
= 5655 937
imp 5654 5656
imp 911 5657
all 5658
+ 548 1284
= 5660 8
+ 2180 1288
= 5662 217
imp 5661 5663
imp 942 5664
all 5665
all 5666
spec 2201 1242 2202
spec 5667 1 5668
spec 5659 5532 5669
spec 5652 0 5670
mp 911 5671 988
+ 480 1241
= 5673 5531
+ 498 1252
= 5675 5537
+ 612 1318
= 5677 5576
imp 5676 5678
imp 911 5679
+ 524 1267
= 5681 8
+ 621 1326
= 5683 937
imp 5682 5684
imp 911 5685
all 5686
+ 547 1283
= 5688 8
+ 631 1335
= 5690 217
imp 5689 5691
imp 942 5692
all 5693
all 5694
spec 2243 1241 2244
spec 5695 1 5696
spec 5687 5531 5697
spec 5680 8 5698
mp 911 5699 988
+ 683 1363
= 5701 5603
imp 3206 5702
imp 487 5703
+ 692 1371
= 5705 531
imp 3212 5706
imp 487 5707
all 5708
+ 701 1380
= 5710 217
imp 3219 5711
imp 536 5712
all 5713
all 5714
spec 3733 1240 3734
spec 5715 54 5716
spec 5709 479 5717
spec 5704 20 5718
mp 487 5719 603
mp 3204 5720 3288
mp 5674 5700 5721
mp 5646 5672 5722
= 1178 2375
imp 273 5724
imp 2374 5725
= 2138 11
imp 285 5727
imp 2379 5728
all 5729
spec 2390 20 2391
spec 5730 2140 5731
spec 5726 1243 5732
mp 2372 5733 2460
mp 1489 5734 2792
subst 5643 5644 5533 5723 5735
spec 197 20 261
subst 5630 2385 5533 5736 5737
mp 5629 5642 5738
subst 5530 5534 464 5628 5739
refl 5519
law 5741
subst 5529 5519 464 5740 5742
= 5520 464
= 5468 3607
= 5527 3610
imp 3609 5746
imp 5745 5747
= 5487 8
+ 5487 1
= 5750 11
imp 3609 5751
imp 5749 5752
all 5753
= 5506 8
+ 5506 20
= 5756 11
imp 187 5757
imp 5755 5758
all 5759
all 5760
spec 194 5520 261
spec 5761 1 5762
spec 5754 464 5763
spec 5748 3342 5764
= 5468 0
+ 54 5474
+ 54 5467
= 5768 0
= 5474 3635
= 5467 0
= 5768 2375
imp 5771 5772
imp 2374 5773
= 5486 0
+ 54 5486
= 5776 11
imp 5775 5777
imp 2379 5778
all 5779
spec 2390 5474 2391
spec 5780 2140 5781
spec 5774 3635 5782
mp 2372 5783 2460
+ 472 3128
+ 471 3127
= 5786 471
+ 493 3132
= 5788 493
+ 507 3135
= 5790 3641
imp 5789 5791
imp 487 5792
+ 519 3140
= 5794 8
+ 528 3143
= 5796 531
imp 5795 5797
imp 487 5798
all 5799
+ 542 3149
= 5801 8
+ 551 3152
= 5803 217
imp 5802 5804
imp 536 5805
all 5806
all 5807
spec 575 3127 598
spec 5808 54 5809
spec 5800 471 5810
spec 5793 0 5811
mp 487 5812 603
+ 470 2796
= 5814 470
+ 492 2802
= 5816 492
+ 611 3176
= 5818 611
imp 5817 5819
imp 608 5820
+ 518 2811
= 5822 8
+ 620 3183
= 5824 531
imp 5823 5825
imp 608 5826
all 5827
+ 541 2821
= 5829 8
+ 630 3191
= 5831 217
imp 5830 5832
imp 627 5833
all 5834
all 5835
spec 648 2796 671
spec 5836 54 5837
spec 5828 470 5838
spec 5821 8 5839
mp 608 5840 676
+ 682 2899
= 5842 682
imp 3951 5843
imp 608 5844
+ 691 2906
= 5846 531
imp 3958 5847
imp 608 5848
all 5849
+ 700 2914
= 5851 217
imp 3966 5852
imp 627 5853
all 5854
all 5855
spec 717 1240 718
spec 5856 54 5857
spec 5850 469 5858
spec 5845 20 5859
mp 608 5860 676
mp 3949 5861 4066
mp 5815 5841 5862
mp 5787 5813 5863
= 5467 872
imp 88 5865
imp 870 5866
= 5486 11
imp 187 5868
imp 876 5869
all 5870
spec 893 0 894
spec 5871 472 5872
spec 5867 3128 5873
mp 868 5874 3123
mp 3292 5875 3332
subst 5771 5785 3635 5864 5876
mp 5770 5784 5877
subst 5769 3636 464 3836 5878
spec 197 5474 261
subst 5766 5767 464 5879 5880
mp 5744 5765 5881
mp 3605 5882 5179
subst 5528 3343 464 3604 5883
subst 5528 464 5519 5743 5884
mp 5525 5526 5885
intro 5886
mp 5485 5523 5887
+ 366 0
= 5889 382
imp 5890 83
all 5891
imp 5892 83
+ 397 0
= 5894 405
imp 5895 83
all 5896
imp 5897 83
+ 405 8
= 5494 5899
imp 5900 83
all 5901
imp 5902 83
imp 5462 5903
imp 5898 5904
+ 424 0
= 5906 886
imp 5907 83
all 5908
imp 5909 83
+ 4083 0
+ 886 8
= 5911 5912
imp 5913 83
all 5914
imp 5915 83
imp 92 5916
imp 5910 5917
all 5918
+ 280 379
+ 5920 267
+ 5921 244
+ 5922 0
= 5923 96
imp 5924 83
all 5925
imp 5926 83
+ 5922 20
+ 5928 0
= 5929 119
imp 5930 83
all 5931
imp 5932 83
imp 92 5933
imp 5927 5934
all 5935
all 5936
spec 128 376 261
spec 5937 441 5938
spec 5919 130 5939
spec 5905 0 5940
= 112 234
imp 5942 83
all 5943
imp 5944 83
+ 365 0
= 5946 381
imp 5947 83
all 5948
imp 5949 83
+ 396 0
= 5951 403
imp 5952 83
all 5953
imp 5954 83
= 2488 8
imp 5956 83
all 5957
imp 5958 83
+ 403 8
= 5894 5960
imp 5961 83
all 5962
imp 5963 83
imp 5959 5964
imp 5955 5965
+ 423 0
= 5967 884
imp 5968 83
all 5969
imp 5970 83
+ 4286 0
+ 884 8
= 5972 5973
imp 5974 83
all 5975
imp 5976 83
imp 92 5977
imp 5971 5978
all 5979
+ 5921 0
= 5981 96
imp 5982 83
all 5983
imp 5984 83
+ 5921 20
+ 5986 0
= 5987 119
imp 5988 83
all 5989
imp 5990 83
imp 92 5991
imp 5985 5992
all 5993
all 5994
spec 128 375 261
spec 5995 440 5996
spec 5980 96 5997
spec 5966 251 5998
= 2488 96
imp 6000 83
all 6001
imp 6002 83
+ 364 0
= 6004 380
imp 6005 83
all 6006
imp 6007 83
+ 395 0
= 6009 402
imp 6010 83
all 6011
imp 6012 83
= 237 8
imp 6014 83
all 6015
imp 6016 83
+ 402 8
= 5951 6018
imp 6019 83
all 6020
imp 6021 83
imp 6017 6022
imp 6013 6023
+ 422 0
= 6025 883
imp 6026 83
all 6027
imp 6028 83
+ 4537 0
+ 883 8
= 6030 6031
imp 6032 83
all 6033
imp 6034 83
imp 92 6035
imp 6029 6036
all 6037
+ 5920 0
= 6039 96
imp 6040 83
all 6041
imp 6042 83
+ 5920 20
+ 6044 0
= 6045 119
imp 6046 83
all 6047
imp 6048 83
imp 92 6049
imp 6043 6050
all 6051
all 6052
spec 128 374 261
spec 6053 439 6054
spec 6038 111 6055
spec 6024 20 6056
+ 363 0
= 6058 206
imp 6059 83
all 6060
imp 6061 83
+ 265 0
= 6063 379
imp 6064 83
all 6065
imp 6066 83
= 246 401
imp 6068 83
all 6069
imp 6070 83
+ 394 0
= 6072 8
imp 6073 83
all 6074
imp 6075 83
+ 401 8
= 6009 6077
imp 6078 83
all 6079
imp 6080 83
imp 6076 6081
imp 6071 6082
+ 268 0
= 6084 882
imp 6085 83
all 6086
imp 6087 83
+ 4794 0
+ 882 8
= 6089 6090
imp 6091 83
all 6092
imp 6093 83
imp 92 6094
imp 6088 6095
all 6096
+ 280 0
= 6098 96
imp 6099 83
all 6100
imp 6101 83
+ 280 20
+ 6103 0
= 6104 119
imp 6105 83
all 6106
imp 6107 83
imp 92 6108
imp 6102 6109
all 6110
all 6111
spec 128 228 261
spec 6112 318 6113
spec 6097 10 6114
spec 6083 207 6115
= 228 318
= 246 8
imp 6118 83
all 6119
imp 6120 83
imp 4804 6121
spec 94 228 261
spec 6122 318 6123
= 0 379
refl 318
law 6126
subst 6125 318 228 261 6127
mp 6117 6124 6128
mp 6067 6116 6129
imp 4783 6076
spec 94 10 261
spec 6131 207 6132
mp 332 6133 261
mp 6062 6130 6134
mp 6008 6057 6135
= 111 20
imp 2121 6017
spec 94 111 261
spec 6138 20 6139
= 0 96
refl 20
law 6142
subst 6141 20 111 261 6143
mp 6137 6140 6144
mp 6003 6136 6145
mp 5950 5999 6146
= 96 251
imp 285 5959
spec 94 96 261
spec 6149 251 6150
= 0 234
refl 251
law 6153
subst 6152 251 96 261 6154
mp 6148 6151 6155
mp 5945 6147 6156
mp 5893 5941 6157
mp 5456 6158 261
mp 5481 5888 6159
mp 5473 5475 6160
intro 6161
mp 5457 5466 6162
mp 343 5451 6163
intro 6164
intro 6165
intro 6166
intro 6167
gen 6168
gen 6169
gen 6170
gen 6171
gen 6172
gen 6173
spec 339 244 6174
spec 330 207 6175
spec 316 96 6176
spec 303 20 6177
spec 290 8 6178
spec 277 0 6179
mp 264 6180 261
mp 262 6181 261
mp 242 6182 261
mp 252 6183 261
intro 6184
= 266 244
= 278 267
= 6063 268
= 5369 206
imp 6189 83
all 6190
imp 6191 83
= 6084 8
imp 6193 83
all 6194
imp 6195 83
imp 6192 6196
imp 6188 6197
imp 6187 6198
= 5387 279
= 246 280
+ 267 0
= 6202 20
imp 6203 83
all 6204
imp 6205 83
= 6098 8
imp 6207 83
all 6208
imp 6209 83
imp 6206 6210
imp 6201 6211
imp 6200 6212
all 6213
+ 280 8
= 6215 292
= 131 293
+ 293 0
= 6218 8
imp 6219 83
all 6220
imp 6221 83
imp 101 6222
imp 6217 6223
imp 6216 6224
all 6225
all 6226
+ 393 8
= 6228 305
= 131 306
imp 101 5462
imp 6230 6231
imp 6229 6232
all 6233
all 6234
all 6235
= 6228 111
= 131 317
imp 6238 6231
imp 6237 6239
all 6240
all 6241
all 6242
all 6243
imp 351 83
spec 180 0 261
spec 179 96 6246
+ 207 6228
+ 6248 20
+ 6249 111
s 6250
+ 6251 0
= 6252 6250
imp 6253 83
all 6254
imp 6255 83
+ 111 131
+ 6257 8
+ 6258 96
spec 143 6259 261
+ 5046 228
+ 6261 96
+ 6262 8
+ 6263 0
= 6264 6250
imp 6265 83
all 6266
imp 6267 83
= 6252 6263
imp 6269 83
all 6270
imp 6271 83
+ 206 5046
+ 6273 96
+ 6274 207
s 6275
+ 6276 0
+ 263 265
+ 6278 111
+ 6279 20
= 6277 6280
imp 6281 83
all 6282
imp 6283 83
+ 6280 0
= 6285 8
imp 6286 83
all 6287
imp 6288 83
= 6277 8
imp 6290 83
all 6291
imp 6292 83
imp 6289 6293
imp 6284 6294
+ 244 263
+ 6296 111
+ 6297 206
s 6298
+ 6299 0
= 6300 20
imp 6301 83
all 6302
imp 6303 83
= 6300 8
imp 6305 83
all 6306
imp 6307 83
imp 92 6308
imp 6304 6309
all 6310
+ 6228 317
+ 6312 20
+ 6313 0
s 6259
spec 109 6315 261
spec 6311 6314 6316
spec 6295 6259 6317
+ 6315 1
= 6319 6314
spec 6270 1 261
+ 6251 1
= 6322 0
+ 455 457
+ 454 6324
+ 453 6325
+ 452 6326
+ 55 6327
= 0 6263
= 6263 0
+ 51 6327
+ 475 1
+ 474 6332
+ 199 6333
+ 473 6334
+ 55 6335
+ 6331 6336
+ 6327 6335
= 6338 6327
+ 51 470
+ 55 2796
+ 6340 6341
+ 55 470
= 6342 6343
imp 5815 6344
imp 487 6345
= 5816 8
+ 51 492
+ 6348 2857
= 6349 531
imp 6347 6350
imp 487 6351
all 6352
+ 51 518
+ 6354 2864
= 6355 217
imp 5823 6356
imp 536 6357
all 6358
all 6359
+ 541 96
= 6361 8
+ 51 541
+ 6363 568
= 6364 217
imp 6362 6365
imp 536 6366
all 6367
all 6368
all 6369
spec 584 6327 597
spec 6370 6335 6371
spec 6360 54 6372
spec 6353 6327 6373
spec 6346 0 6374
mp 487 6375 603
+ 6326 6334
= 6377 6326
+ 55 469
+ 51 1240
+ 6379 6380
= 6381 6379
imp 3949 6382
imp 608 6383
= 3950 8
= 5842 531
imp 6385 6386
imp 608 6387
all 6388
= 5846 217
imp 3958 6390
imp 627 6391
all 6392
all 6393
+ 540 96
= 6395 8
+ 700 641
= 6397 217
imp 6396 6398
imp 627 6399
all 6400
all 6401
all 6402
spec 657 6326 670
spec 6403 6334 6404
spec 6394 54 6405
spec 6389 6326 6406
spec 6384 8 6407
mp 608 6408 676
+ 6325 6333
= 6410 6325
+ 55 468
+ 51 1239
+ 6412 6413
= 6414 6412
imp 3989 6415
imp 608 6416
= 3990 8
= 3992 531
imp 6418 6419
imp 608 6420
all 6421
= 3998 217
imp 3997 6423
imp 627 6424
all 6425
all 6426
+ 539 96
= 6428 8
+ 746 641
= 6430 217
imp 6429 6431
imp 627 6432
all 6433
all 6434
all 6435
spec 657 6325 670
spec 6436 6333 6437
spec 6427 54 6438
spec 6422 6325 6439
spec 6417 20 6440
mp 608 6441 676
+ 6324 6332
= 6443 6324
+ 55 467
+ 51 1238
+ 6445 6446
= 6447 6445
imp 4017 6448
imp 608 6449
= 4018 8
= 4020 531
imp 6451 6452
imp 608 6453
all 6454
= 4026 217
imp 4025 6456
imp 627 6457
all 6458
all 6459
+ 538 96
= 6461 8
+ 792 641
= 6463 217
imp 6462 6464
imp 627 6465
all 6466
all 6467
all 6468
spec 657 6324 670
spec 6469 6332 6470
spec 6460 54 6471
spec 6455 6324 6472
spec 6450 96 6473
mp 608 6474 676
spec 4048 111 4061
mp 608 6476 676
mp 4044 6477 854
mp 6444 6475 6478
mp 6411 6442 6479
mp 6378 6409 6480
mp 6339 6376 6481
= 0 6336
= 6313 6331
+ 473 470
= 6262 6485
+ 6485 0
= 6263 6487
imp 88 6488
imp 6486 6489
= 6279 8
= 6280 11
imp 187 6492
imp 6491 6493
all 6494
+ 266 245
+ 6496 207
= 6497 8
+ 6497 20
= 6499 11
imp 187 6500
imp 6498 6501
all 6502
all 6503
spec 194 6313 261
spec 6504 0 6505
spec 6495 6331 6506
spec 6490 6336 6507
= 6262 0
+ 199 6325
+ 452 6510
+ 51 6511
+ 453 6333
+ 473 6513
+ 51 6514
+ 6512 6515
+ 6511 6514
= 6517 6327
+ 453 4094
+ 6519 1849
= 6520 470
+ 51 6519
+ 51 1849
+ 6522 6523
= 6524 6340
imp 6521 6525
imp 911 6526
+ 454 4101
+ 6528 1859
= 6529 8
+ 51 6528
+ 6531 1924
= 6532 937
imp 6530 6533
imp 911 6534
all 6535
+ 455 4111
+ 6537 1873
= 6538 8
+ 51 6537
+ 6540 1932
= 6541 217
imp 6539 6542
imp 942 6543
all 6544
all 6545
+ 456 4122
+ 6547 96
= 6548 8
+ 51 6547
+ 6550 641
= 6551 217
imp 6549 6552
imp 942 6553
all 6554
all 6555
all 6556
spec 981 6511 982
spec 6557 6514 6558
spec 6546 1 6559
spec 6536 6327 6560
spec 6527 0 6561
mp 911 6562 988
+ 6510 6513
= 6564 6326
+ 55 4094
+ 51 1848
+ 6566 6567
= 6568 6379
imp 4196 6569
imp 608 6570
= 4197 8
+ 55 4101
+ 6573 1969
= 6574 531
imp 6572 6575
imp 608 6576
all 6577
+ 55 4111
+ 6579 1977
= 6580 217
imp 4205 6581
imp 627 6582
all 6583
all 6584
+ 4122 96
= 6586 8
+ 55 4122
+ 6588 641
= 6589 217
imp 6587 6590
imp 627 6591
all 6592
all 6593
all 6594
spec 657 6510 670
spec 6595 6513 6596
spec 6585 54 6597
spec 6578 6326 6598
spec 6571 8 6599
mp 608 6600 676
+ 51 468
+ 55 1239
+ 6602 6603
= 6604 6412
imp 3989 6605
imp 487 6606
= 4238 531
imp 6418 6608
imp 487 6609
all 6610
= 4243 217
imp 3997 6612
imp 536 6613
all 6614
all 6615
+ 4248 568
= 6617 217
imp 6429 6618
imp 536 6619
all 6620
all 6621
all 6622
spec 584 6325 597
spec 6623 6333 6624
spec 6616 54 6625
spec 6611 6325 6626
spec 6607 20 6627
mp 487 6628 603
mp 6411 6629 6479
mp 6565 6601 6630
mp 6518 6563 6631
= 20 6515
= 6312 6512
+ 473 6519
= 6261 6635
+ 6635 0
= 6262 6637
imp 273 6638
imp 6636 6639
= 6278 8
= 6279 11
imp 285 6642
imp 6641 6643
all 6644
= 6496 8
+ 6496 20
= 6647 11
imp 187 6648
imp 6646 6649
all 6650
all 6651
spec 194 6312 261
spec 6652 20 6653
spec 6645 6512 6654
spec 6640 6515 6655
= 6261 0
+ 475 54
+ 454 6658
+ 199 6659
+ 452 6660
+ 51 6661
+ 455 54
+ 474 6663
+ 199 6664
+ 473 6665
+ 51 6666
+ 6662 6667
+ 6661 6666
= 6669 6511
+ 453 1844
+ 6671 4550
= 6672 6519
+ 51 6671
+ 51 4550
+ 6674 6675
= 6676 6522
imp 6673 6677
imp 911 6678
+ 454 1855
+ 6680 4559
= 6681 8
+ 51 6680
+ 6683 4620
= 6684 937
imp 6682 6685
imp 911 6686
all 6687
+ 455 1869
+ 6689 4571
= 6690 8
+ 51 6689
+ 6692 4627
= 6693 217
imp 6691 6694
imp 942 6695
all 6696
all 6697
+ 456 1884
+ 6699 96
= 6700 8
+ 51 6699
+ 6702 641
= 6703 217
imp 6701 6704
imp 942 6705
all 6706
all 6707
all 6708
spec 981 6661 982
spec 6709 6666 6710
spec 6698 1 6711
spec 6688 6511 6712
spec 6679 0 6713
mp 911 6714 988
+ 6660 6665
= 6716 6510
+ 1844 4549
= 6718 4094
+ 55 1844
+ 51 4549
+ 6720 6721
= 6722 6566
imp 6719 6723
imp 608 6724
+ 1855 4558
= 6726 8
+ 55 1855
+ 6728 4662
= 6729 531
imp 6727 6730
imp 608 6731
all 6732
+ 1869 4570
= 6734 8
+ 55 1869
+ 6736 4669
= 6737 217
imp 6735 6738
imp 627 6739
all 6740
all 6741
+ 1884 96
= 6743 8
+ 55 1884
+ 6745 641
= 6746 217
imp 6744 6747
imp 627 6748
all 6749
all 6750
all 6751
spec 657 6660 670
spec 6752 6665 6753
spec 6742 54 6754
spec 6733 6510 6755
spec 6725 8 6756
mp 608 6757 676
+ 6659 6664
= 6759 6325
+ 1514 4548
= 6761 468
+ 51 1514
+ 51 4548
+ 6763 6764
= 6765 6602
imp 6762 6766
imp 911 6767
+ 1528 4557
= 6769 8
+ 2013 4704
= 6771 937
imp 6770 6772
imp 911 6773
all 6774
+ 1545 4569
= 6776 8
+ 2021 4711
= 6778 217
imp 6777 6779
imp 942 6780
all 6781
all 6782
+ 1563 96
= 6784 8
+ 2030 641
= 6786 217
imp 6785 6787
imp 942 6788
all 6789
all 6790
all 6791
spec 981 6659 982
spec 6792 6664 6793
spec 6783 1 6794
spec 6775 6325 6795
spec 6768 20 6796
mp 911 6797 988
+ 6658 6663
= 6799 6324
+ 477 899
= 6801 467
+ 55 477
+ 51 899
+ 6803 6804
= 6805 6445
imp 6802 6806
imp 608 6807
+ 495 912
= 6809 8
+ 1743 4742
= 6811 531
imp 6810 6812
imp 608 6813
all 6814
+ 521 926
= 6816 8
+ 1751 4747
= 6818 217
imp 6817 6819
imp 627 6820
all 6821
all 6822
+ 544 96
= 6824 8
+ 1760 641
= 6826 217
imp 6825 6827
imp 627 6828
all 6829
all 6830
all 6831
spec 657 6658 670
spec 6832 6663 6833
spec 6823 54 6834
spec 6815 6324 6835
spec 6808 96 6836
mp 608 6837 676
+ 819 1163
= 6839 818
imp 1162 6840
imp 487 6841
= 6839 531
imp 1168 6843
imp 487 6844
all 6845
= 6839 217
imp 1168 6847
imp 536 6848
all 6849
all 6850
spec 1804 54 1805
spec 6851 54 6852
spec 6846 457 6853
spec 6842 111 6854
mp 487 6855 603
mp 1162 6856 1201
mp 6800 6838 6857
mp 6760 6798 6858
mp 6717 6758 6859
mp 6670 6715 6860
= 317 6667
= 6228 6662
+ 473 6671
= 5046 6864
+ 6864 0
= 6261 6866
imp 2137 6867
imp 6865 6868
= 263 8
= 6278 11
imp 4804 6871
imp 6870 6872
all 6873
= 266 8
+ 266 20
= 6876 11
imp 187 6877
imp 6875 6878
all 6879
all 6880
spec 194 6228 261
spec 6881 317 6882
spec 6874 6662 6883
spec 6869 6667 6884
= 5046 0
+ 473 6660
+ 51 6887
+ 452 6334
+ 51 6889
+ 6888 6890
+ 6887 6889
= 6892 6661
+ 1845 1241
= 6894 6671
+ 51 1845
+ 51 1241
+ 6896 6897
= 6898 6674
imp 6895 6899
imp 911 6900
+ 1856 1252
= 6902 8
+ 1923 1318
= 6904 937
imp 6903 6905
imp 911 6906
all 6907
+ 1870 1267
= 6909 8
+ 1931 1326
= 6911 217
imp 6910 6912
imp 942 6913
all 6914
all 6915
+ 1885 96
= 6917 8
+ 1940 641
= 6919 217
imp 6918 6920
imp 942 6921
all 6922
all 6923
all 6924
spec 981 6887 982
spec 6925 6889 6926
spec 6916 1 6927
spec 6908 6661 6928
spec 6901 0 6929
mp 911 6930 988
+ 6660 6334
= 6932 6660
+ 1844 1240
= 6934 1844
+ 51 1844
+ 55 1240
+ 6936 6937
= 6938 6720
imp 6935 6939
imp 487 6940
+ 1855 1251
= 6942 8
+ 1968 1363
= 6944 531
imp 6943 6945
imp 487 6946
all 6947
+ 1869 1266
= 6949 8
+ 1976 1371
= 6951 217
imp 6950 6952
imp 536 6953
all 6954
all 6955
+ 1985 568
= 6957 217
imp 6744 6958
imp 536 6959
all 6960
all 6961
all 6962
spec 584 6660 597
spec 6963 6334 6964
spec 6956 54 6965
spec 6948 6660 6966
spec 6941 8 6967
mp 487 6968 603
+ 6659 6333
= 6970 6659
+ 6763 6413
= 6972 6763
imp 2010 6973
imp 911 6974
= 2011 8
+ 2013 1405
= 6977 937
imp 6976 6978
imp 911 6979
all 6980
+ 2021 1412
= 6982 217
imp 2020 6983
imp 942 6984
all 6985
all 6986
spec 6792 6333 6793
spec 6987 1 6988
spec 6981 6659 6989
spec 6975 20 6990
mp 911 6991 988
+ 6658 6332
= 6993 6658
+ 6803 6446
= 6995 6803
imp 2053 6996
imp 608 6997
= 2054 8
= 2056 531
imp 6999 7000
imp 608 7001
all 7002
= 2062 217
imp 2061 7004
imp 627 7005
all 7006
all 7007
spec 6832 6332 6833
spec 7008 54 7009
spec 7003 6658 7010
spec 6998 96 7011
mp 608 7012 676
spec 2083 111 2103
mp 911 7014 988
mp 608 7015 676
mp 6994 7013 7016
mp 6971 6992 7017
mp 6933 6969 7018
mp 6893 6931 7019
= 8 6890
= 393 6888
= 317 1846
+ 1846 0
= 5046 7024
imp 187 7025
imp 7023 7026
= 228 8
= 263 11
imp 273 7029
imp 7028 7030
all 7031
+ 265 20
= 7033 11
imp 187 7034
imp 2120 7035
all 7036
all 7037
spec 194 393 261
spec 7038 8 7039
spec 7032 6888 7040
spec 7027 6890 7041
= 2138 0
+ 474 6658
+ 199 7044
+ 473 7045
+ 51 7046
+ 454 6332
+ 199 7048
+ 473 7049
+ 51 7050
+ 7047 7051
+ 7046 7050
= 7053 6887
+ 51 480
+ 51 2143
+ 7055 7056
= 7057 6896
imp 2209 7058
imp 911 7059
= 2210 8
= 2213 937
imp 7061 7062
imp 911 7063
all 7064
= 2220 217
imp 2218 7066
imp 942 7067
all 7068
all 7069
+ 547 96
= 7071 8
+ 631 641
= 7073 217
imp 7072 7074
imp 942 7075
all 7076
all 7077
all 7078
spec 981 7046 982
spec 7079 7050 7080
spec 7070 1 7081
spec 7065 6887 7082
spec 7060 0 7083
mp 911 7084 988
+ 7045 7049
= 7086 6660
+ 51 479
+ 51 2142
+ 7088 7089
= 7090 6936
imp 2251 7091
imp 911 7092
= 2252 8
= 2255 937
imp 7094 7095
imp 911 7096
all 7097
= 2262 217
imp 2260 7099
imp 942 7100
all 7101
all 7102
+ 546 96
= 7104 8
+ 701 641
= 7106 217
imp 7105 7107
imp 942 7108
all 7109
all 7110
all 7111
spec 981 7045 982
spec 7112 7049 7113
spec 7103 1 7114
spec 7098 6660 7115
spec 7093 8 7116
mp 911 7117 988
+ 7044 7048
= 7119 6659
+ 51 478
+ 51 2141
+ 7121 7122
= 7123 6763
imp 2293 7124
imp 911 7125
= 2294 8
= 2297 937
imp 7127 7128
imp 911 7129
all 7130
= 2304 217
imp 2302 7132
imp 942 7133
all 7134
all 7135
+ 545 96
= 7137 8
+ 747 641
= 7139 217
imp 7138 7140
imp 942 7141
all 7142
all 7143
all 7144
spec 981 7044 982
spec 7145 7048 7146
spec 7136 1 7147
spec 7131 6659 7148
spec 7126 20 7149
mp 911 7150 988
+ 51 477
+ 55 1238
+ 7152 7153
= 7154 6803
imp 2053 7155
imp 487 7156
= 2335 531
imp 6999 7158
imp 487 7159
all 7160
= 2340 217
imp 2061 7162
imp 536 7163
all 7164
all 7165
+ 793 568
= 7167 217
imp 6825 7168
imp 536 7169
all 7170
all 7171
all 7172
spec 584 6658 597
spec 7173 6332 7174
spec 7166 54 7175
spec 7161 6658 7176
spec 7157 96 7177
mp 487 7178 603
mp 6994 7179 7016
mp 7120 7151 7180
mp 7087 7118 7181
mp 7054 7085 7182
= 96 7051
= 54 7047
+ 481 0
= 2138 7186
imp 285 7187
imp 2395 7188
= 658 11
imp 2121 7190
imp 2379 7191
all 7192
spec 2390 96 2391
spec 7193 7047 7194
spec 7189 7051 7195
= 54 7046
spec 2399 7046 2401
= 54 7045
spec 2405 7045 2411
= 54 7044
spec 2415 7044 2421
= 54 6658
spec 2425 6658 2431
spec 2435 54 2441
mp 2443 7205 2454
mp 7203 7204 7206
mp 7201 7202 7207
mp 7199 7200 7208
mp 7197 7198 7209
mp 7185 7196 7210
= 0 2144
= 2144 0
+ 1 7050
= 2471 5
= 2143 0
+ 1 7049
= 2475 5
= 2142 0
+ 1 7048
= 2479 5
= 2141 0
+ 96 6332
= 2486 112
= 1238 0
= 1238 2
refl 6332
law 7227
subst 7226 475 1 2591 7228
subst 7225 910 1 2492 7229
refl 7223
law 7231
subst 7224 6332 1 7230 7232
+ 0 1238
= 2141 7234
refl 7048
law 7236
subst 7235 454 96 2602 7237
subst 7222 7223 2577 7233 7238
subst 7222 2577 96 2579 7239
refl 7220
law 7241
subst 7221 7048 96 7240 7242
+ 0 2141
= 2142 7244
refl 7049
law 7246
subst 7245 199 1 2526 7247
subst 7219 7220 2563 7243 7248
subst 7219 2563 96 2564 7249
refl 7217
law 7251
subst 7218 7049 96 7250 7252
+ 0 2142
= 2143 7254
refl 7050
law 7256
subst 7255 473 1 2537 7257
subst 7216 7217 2563 7253 7258
subst 7216 2563 96 2564 7259
refl 7214
law 7261
subst 7215 7050 96 7260 7262
+ 0 2143
= 2144 7264
refl 7051
law 7266
subst 7265 51 1 2548 7267
subst 7213 7214 2563 7263 7268
subst 7213 2563 96 2564 7269
subst 7212 7051 96 7270 7267
mp 7184 7211 7271
subst 7043 7052 6888 7183 7272
spec 197 96 261
subst 5634 1178 6888 7273 7274
mp 7022 7042 7275
= 0 1242
= 1242 0
+ 1 6889
= 2738 5
= 1241 0
+ 8 6334
= 2745 28
= 1240 0
+ 1 6333
= 2749 5
= 1239 0
+ 1 6332
= 2584 5
refl 7288
law 7290
subst 7289 6332 1 7230 7291
= 1239 7234
refl 6333
law 7294
subst 7293 474 1 2515 7295
subst 7287 7288 910 7292 7296
subst 7287 910 1 2492 7297
refl 7285
law 7299
subst 7286 6333 1 7298 7300
+ 0 1239
= 1240 7302
refl 6334
law 7304
subst 7303 199 1 2526 7305
subst 7284 7285 910 7301 7306
subst 7284 910 1 2492 7307
refl 7282
law 7309
subst 7283 6334 1 7308 7310
+ 0 1240
= 1241 7312
refl 6889
law 7314
subst 7313 452 8 3102 7315
subst 7281 7282 3078 7311 7316
subst 7281 3078 8 3080 7317
refl 7279
law 7319
subst 7280 6889 8 7318 7320
+ 0 1241
= 1242 7322
refl 6890
law 7324
subst 7323 51 1 2548 7325
subst 7278 7279 3072 7321 7326
subst 7278 3072 8 3073 7327
subst 7277 6890 8 7328 7325
mp 7021 7276 7329
subst 6886 6891 6662 7020 7330
mp 6863 6885 7331
+ 455 1
+ 474 7333
+ 199 7334
+ 473 7335
+ 51 7336
+ 7047 7337
+ 7046 7336
= 7339 6666
+ 51 1522
+ 7055 7341
= 7342 6675
imp 4836 7343
imp 911 7344
= 4837 8
= 4839 937
imp 7346 7347
imp 911 7348
all 7349
= 4845 217
imp 4844 7351
imp 942 7352
all 7353
all 7354
spec 7079 7336 7080
spec 7355 1 7356
spec 7350 6666 7357
spec 7345 0 7358
mp 911 7359 988
+ 7045 7335
= 7361 6665
+ 51 1521
+ 7088 7363
= 7364 6721
imp 4864 7365
imp 911 7366
= 4865 8
= 4867 937
imp 7368 7369
imp 911 7370
all 7371
= 4873 217
imp 4872 7373
imp 942 7374
all 7375
all 7376
spec 7112 7335 7113
spec 7377 1 7378
spec 7372 6665 7379
spec 7367 8 7380
mp 911 7381 988
+ 7044 7334
= 7383 6664
+ 51 1520
+ 7121 7385
= 7386 6764
imp 4892 7387
imp 911 7388
= 4893 8
= 4895 937
imp 7390 7391
imp 911 7392
all 7393
= 4901 217
imp 4900 7395
imp 942 7396
all 7397
all 7398
spec 7145 7334 7146
spec 7399 1 7400
spec 7394 6664 7401
spec 7389 20 7402
mp 911 7403 988
+ 6658 7333
= 7405 6663
+ 51 1519
+ 7152 7407
= 7408 6804
imp 1740 7409
imp 911 7410
= 1741 8
= 4919 937
imp 7412 7413
imp 911 7414
all 7415
= 4923 217
imp 1750 7417
imp 942 7418
all 7419
all 7420
+ 793 641
= 7422 217
imp 6825 7423
imp 942 7424
all 7425
all 7426
all 7427
spec 981 6658 982
spec 7428 7333 7429
spec 7421 1 7430
spec 7416 6663 7431
spec 7411 96 7432
mp 911 7433 988
spec 1788 111 1808
mp 487 7435 603
mp 608 7436 676
mp 7406 7434 7437
mp 7384 7404 7438
mp 7362 7382 7439
mp 7340 7360 7440
= 111 7337
= 658 7186
imp 2121 7443
imp 2395 7444
spec 2384 7047 2392
spec 7445 7337 7446
mp 7185 7447 7210
= 0 1523
= 1523 0
+ 1 7336
= 2650 5
= 1522 0
+ 1 7335
= 2654 5
= 1521 0
+ 1 7334
= 2658 5
= 1520 0
+ 1 7333
= 2662 5
= 1519 0
= 1519 2
refl 7333
law 7464
subst 7463 455 111 2504 7465
subst 7462 2483 111 2485 7466
refl 7460
law 7468
subst 7461 7333 111 7467 7469
+ 0 1519
= 1520 7471
refl 7334
law 7473
subst 7472 474 1 2515 7474
subst 7459 7460 2465 7470 7475
subst 7459 2465 111 2466 7476
refl 7457
law 7478
subst 7458 7334 111 7477 7479
+ 0 1520
= 1521 7481
refl 7335
law 7483
subst 7482 199 1 2526 7484
subst 7456 7457 2465 7480 7485
subst 7456 2465 111 2466 7486
refl 7454
law 7488
subst 7455 7335 111 7487 7489
+ 0 1521
= 1522 7491
refl 7336
law 7493
subst 7492 473 1 2537 7494
subst 7453 7454 2465 7490 7495
subst 7453 2465 111 2466 7496
refl 7451
law 7498
subst 7452 7336 111 7497 7499
+ 0 1522
= 1523 7501
refl 7337
law 7503
subst 7502 51 1 2548 7504
subst 7450 7451 2465 7500 7505
subst 7450 2465 111 2466 7506
subst 7449 7337 111 7507 7504
mp 7442 7448 7508
subst 2139 7338 6667 7441 7509
subst 2137 2138 6667 7510 2557
mp 6862 7332 7511
subst 6657 6668 6512 6861 7512
mp 6634 6656 7513
= 0 1850
= 1850 0
+ 1 6514
= 2569 5
= 1849 0
+ 1 6513
= 2573 5
= 1848 0
+ 20 6333
= 2580 97
refl 7523
law 7525
subst 7524 6333 1 7298 7526
= 1848 7302
refl 6513
law 7529
subst 7528 453 20 2766 7530
subst 7522 7523 2742 7527 7531
subst 7522 2742 20 2744 7532
refl 7520
law 7534
subst 7521 6513 20 7533 7535
+ 0 1848
= 1849 7537
refl 6514
law 7539
subst 7538 473 1 2537 7540
subst 7519 7520 2732 7536 7541
subst 7519 2732 20 2733 7542
refl 7517
law 7544
subst 7518 6514 20 7543 7545
+ 0 1849
= 1850 7547
refl 6515
law 7549
subst 7548 51 1 2548 7550
subst 7516 7517 2732 7546 7551
subst 7516 2732 20 2733 7552
subst 7515 6515 20 7553 7550
mp 6633 7514 7554
subst 6509 6516 6331 6632 7555
mp 6484 6508 7556
= 0 2797
= 2797 0
+ 0 6335
= 3081 11
= 2796 0
+ 1 6334
= 3085 5
refl 7563
law 7565
subst 7564 6334 1 7308 7566
= 2796 7312
refl 6335
law 7569
subst 7568 473 1 2537 7570
subst 7562 7563 910 7567 7571
subst 7562 910 1 2492 7572
refl 7560
law 7574
subst 7561 6335 1 7573 7575
+ 0 2796
= 2797 7577
refl 6336
law 7579
subst 7578 55 0 3326 7580
subst 7559 7560 2 7576 7581
subst 7559 2 0 3304 7582
subst 7558 6336 0 7583 7580
mp 6483 7557 7584
subst 6330 6337 6328 6482 7585
refl 6314
law 7587
subst 6329 6314 6328 7586 7588
+ 51 6335
+ 6328 7590
+ 51 2796
+ 6343 7592
= 7593 6343
imp 5815 7594
imp 608 7595
= 5818 531
imp 6347 7597
imp 608 7598
all 7599
= 5824 217
imp 5823 7601
imp 627 7602
all 7603
all 7604
+ 630 641
= 7606 217
imp 6362 7607
imp 627 7608
all 7609
all 7610
all 7611
spec 657 6327 670
spec 7612 6335 7613
spec 7605 54 7614
spec 7600 6327 7615
spec 7596 0 7616
mp 608 7617 676
mp 6339 7618 6481
= 1 7590
= 6315 6328
= 6251 471
+ 471 0
= 6322 7623
imp 3609 7624
imp 7622 7625
= 6276 8
+ 6276 1
= 7628 11
imp 3609 7629
imp 7627 7630
all 7631
= 6299 8
+ 6299 20
= 7634 11
imp 187 7635
imp 7633 7636
all 7637
all 7638
spec 194 6315 261
spec 7639 1 7640
spec 7632 6328 7641
spec 7626 7590 7642
= 6251 0
+ 54 6259
+ 54 6250
= 7646 0
+ 454 6663
+ 453 7648
+ 452 7649
+ 55 7650
+ 7047 7651
+ 7046 7650
= 7653 6327
+ 480 902
= 7655 470
+ 55 902
+ 7055 7657
= 7658 6343
imp 7656 7659
imp 487 7660
+ 498 915
= 7662 8
+ 55 915
+ 612 7664
= 7665 531
imp 7663 7666
imp 487 7667
all 7668
+ 524 929
= 7670 8
+ 55 929
+ 621 7672
= 7673 217
imp 7671 7674
imp 536 7675
all 7676
all 7677
+ 631 568
= 7679 217
imp 7072 7680
imp 536 7681
all 7682
all 7683
all 7684
spec 584 7046 597
spec 7685 7650 7686
spec 7678 54 7687
spec 7669 6327 7688
spec 7661 0 7689
mp 487 7690 603
+ 7045 7649
= 7692 6326
+ 479 901
= 7694 469
+ 55 901
+ 7088 7696
= 7697 6379
imp 7695 7698
imp 487 7699
+ 497 914
= 7701 8
+ 683 1039
= 7703 531
imp 7702 7704
imp 487 7705
all 7706
+ 523 928
= 7708 8
+ 692 1046
= 7710 217
imp 7709 7711
imp 536 7712
all 7713
all 7714
+ 701 568
= 7716 217
imp 7105 7717
imp 536 7718
all 7719
all 7720
all 7721
spec 584 7045 597
spec 7722 7649 7723
spec 7715 54 7724
spec 7707 6326 7725
spec 7700 8 7726
mp 487 7727 603
+ 7044 7648
= 7729 6325
+ 478 900
= 7731 468
+ 55 900
+ 7121 7733
= 7734 6412
imp 7732 7735
imp 487 7736
+ 496 913
= 7738 8
+ 729 1081
= 7740 531
imp 7739 7741
imp 487 7742
all 7743
+ 522 927
= 7745 8
+ 738 1088
= 7747 217
imp 7746 7748
imp 536 7749
all 7750
all 7751
+ 747 568
= 7753 217
imp 7138 7754
imp 536 7755
all 7756
all 7757
all 7758
spec 584 7044 597
spec 7759 7648 7760
spec 7752 54 7761
spec 7744 6325 7762
spec 7737 20 7763
mp 487 7764 603
+ 55 899
+ 7152 7766
= 7767 6445
imp 6802 7768
imp 487 7769
+ 775 1123
= 7771 531
imp 6810 7772
imp 487 7773
all 7774
+ 784 1130
= 7776 217
imp 6817 7777
imp 536 7778
all 7779
all 7780
spec 7173 6663 7174
spec 7781 54 7782
spec 7775 6324 7783
spec 7770 96 7784
mp 487 7785 603
mp 6800 7786 6857
mp 7730 7765 7787
mp 7693 7728 7788
mp 7654 7691 7789
= 6259 7651
= 6250 0
= 7646 7186
imp 7792 7793
imp 2395 7794
= 6275 0
+ 54 6275
= 7797 11
imp 7796 7798
imp 2379 7799
all 7800
spec 2390 6259 2391
spec 7801 7047 7802
spec 7795 7651 7803
mp 7185 7804 7210
+ 453 6664
+ 452 7806
+ 55 7807
+ 7808 7051
+ 7807 7050
= 7810 7650
+ 454 4548
+ 453 7812
+ 7813 2143
= 7814 902
+ 55 7813
+ 7816 7056
= 7817 7657
imp 7815 7818
imp 608 7819
+ 455 4557
+ 454 7821
+ 7822 2151
= 7823 8
+ 55 7822
+ 7825 2212
= 7826 531
imp 7824 7827
imp 608 7828
all 7829
+ 456 4569
+ 455 7831
+ 7832 2163
= 7833 8
+ 55 7832
+ 7835 2219
= 7836 217
imp 7834 7837
imp 627 7838
all 7839
all 7840
+ 488 4582
+ 456 7842
+ 7843 96
= 7844 8
+ 55 7843
+ 7846 641
= 7847 217
imp 7845 7848
imp 627 7849
all 7850
all 7851
all 7852
spec 657 7807 670
spec 7853 7050 7854
spec 7841 54 7855
spec 7830 7650 7856
spec 7820 0 7857
mp 608 7858 676
+ 7806 7049
= 7860 7649
+ 7812 2142
= 7862 901
+ 55 7812
+ 7864 7089
= 7865 7696
imp 7863 7866
imp 608 7867
+ 7821 2150
= 7869 8
+ 55 7821
+ 7871 2254
= 7872 531
imp 7870 7873
imp 608 7874
all 7875
+ 7831 2162
= 7877 8
+ 55 7831
+ 7879 2261
= 7880 217
imp 7878 7881
imp 627 7882
all 7883
all 7884
+ 7842 96
= 7886 8
+ 55 7842
+ 7888 641
= 7889 217
imp 7887 7890
imp 627 7891
all 7892
all 7893
all 7894
spec 657 7806 670
spec 7895 7049 7896
spec 7885 54 7897
spec 7876 7649 7898
spec 7868 8 7899
mp 608 7900 676
+ 6664 7048
= 7902 7648
+ 4548 2141
= 7904 900
+ 55 4548
+ 7906 7122
= 7907 7733
imp 7905 7908
imp 608 7909
+ 4557 2149
= 7911 8
+ 55 4557
+ 7913 2296
= 7914 531
imp 7912 7915
imp 608 7916
all 7917
+ 4569 2161
= 7919 8
+ 55 4569
+ 7921 2303
= 7922 217
imp 7920 7923
imp 627 7924
all 7925
all 7926
+ 4582 96
= 7928 8
+ 55 4582
+ 7930 641
= 7931 217
imp 7929 7932
imp 627 7933
all 7934
all 7935
all 7936
spec 657 6664 670
spec 7937 7048 7938
spec 7927 54 7939
spec 7918 7648 7940
spec 7910 20 7941
mp 608 7942 676
+ 6663 6332
= 7944 6663
+ 6804 7153
= 7946 7766
imp 1433 7947
imp 487 7948
= 1434 8
+ 4742 2334
= 7951 531
imp 7950 7952
imp 487 7953
all 7954
+ 4747 2339
= 7956 217
imp 1442 7957
imp 536 7958
all 7959
all 7960
+ 943 96
= 7962 8
+ 4753 568
= 7964 217
imp 7963 7965
imp 536 7966
all 7967
all 7968
all 7969
spec 584 6663 597
spec 7970 6332 7971
spec 7961 54 7972
spec 7955 6663 7973
spec 7949 96 7974
mp 487 7975 603
spec 1467 111 1480
mp 608 7977 676
mp 608 7978 676
mp 7945 7976 7979
mp 7903 7943 7980
mp 7861 7901 7981
mp 7811 7859 7982
= 6258 7808
+ 452 7813
= 6249 7985
+ 7985 0
= 6250 7987
imp 285 7988
imp 7986 7989
= 6274 8
= 6275 11
imp 2121 7992
imp 7991 7993
all 7994
= 6297 8
+ 6297 20
= 7997 11
imp 187 7998
imp 7996 7999
all 8000
all 8001
spec 194 6258 261
spec 8002 96 8003
spec 7995 7808 8004
spec 7990 7051 8005
= 6249 0
+ 473 7806
+ 55 8008
+ 8009 6890
+ 8008 6889
= 8011 7807
+ 199 7812
+ 8013 1241
= 8014 7813
+ 55 8013
+ 8016 6897
= 8017 7816
imp 8015 8018
imp 608 8019
+ 474 7821
+ 8021 1252
= 8022 8
+ 55 8021
+ 8024 1318
= 8025 531
imp 8023 8026
imp 608 8027
all 8028
+ 475 7831
+ 8030 1267
= 8031 8
+ 55 8030
+ 8033 1326
= 8034 217
imp 8032 8035
imp 627 8036
all 8037
all 8038
+ 476 7842
+ 8040 96
= 8041 8
+ 55 8040
+ 8043 641
= 8044 217
imp 8042 8045
imp 627 8046
all 8047
all 8048
all 8049
spec 657 8008 670
spec 8050 6889 8051
spec 8039 54 8052
spec 8029 7807 8053
spec 8020 0 8054
mp 608 8055 676
+ 7806 6334
= 8057 7806
+ 7812 1240
= 8059 7812
+ 51 7812
+ 8061 6937
= 8062 7864
imp 8060 8063
imp 487 8064
+ 7821 1251
= 8066 8
+ 51 7821
+ 8068 1363
= 8069 531
imp 8067 8070
imp 487 8071
all 8072
+ 7831 1266
= 8074 8
+ 51 7831
+ 8076 1371
= 8077 217
imp 8075 8078
imp 536 8079
all 8080
all 8081
+ 51 7842
+ 8083 568
= 8084 217
imp 7887 8085
imp 536 8086
all 8087
all 8088
all 8089
spec 584 7806 597
spec 8090 6334 8091
spec 8082 54 8092
spec 8073 7806 8093
spec 8065 8 8094
mp 487 8095 603
+ 6664 6333
= 8097 6664
+ 4548 1239
= 8099 4548
+ 7906 6413
= 8101 7906
imp 8100 8102
imp 608 8103
+ 4557 1250
= 8105 8
+ 7913 1405
= 8107 531
imp 8106 8108
imp 608 8109
all 8110
+ 4569 1265
= 8112 8
+ 7921 1412
= 8114 217
imp 8113 8115
imp 627 8116
all 8117
all 8118
spec 7937 6333 7938
spec 8119 54 8120
spec 8111 6664 8121
spec 8104 20 8122
mp 608 8123 676
+ 6804 6446
= 8125 6804
imp 1433 8126
imp 911 8127
+ 4742 1436
= 8129 937
imp 7950 8130
imp 911 8131
all 8132
+ 4747 1443
= 8134 217
imp 1442 8135
imp 942 8136
all 8137
all 8138
+ 4753 641
= 8140 217
imp 7963 8141
imp 942 8142
all 8143
all 8144
all 8145
spec 981 6663 982
spec 8146 6332 8147
spec 8139 1 8148
spec 8133 6663 8149
spec 8128 96 8150
mp 911 8151 988
mp 7945 8152 7979
mp 8098 8124 8153
mp 8058 8096 8154
mp 8012 8056 8155
= 6257 8009
+ 452 8013
= 6248 8158
+ 8158 0
= 6249 8160
imp 187 8161
imp 8159 8162
= 6273 8
= 6274 11
imp 273 8165
imp 8164 8166
all 8167
= 6296 8
+ 6296 20
= 8170 11
imp 187 8171
imp 8169 8172
all 8173
all 8174
spec 194 6257 261
spec 8175 8 8176
spec 8168 8009 8177
spec 8163 6890 8178
= 6248 0
+ 453 7044
+ 473 8181
+ 55 8182
+ 7337 8183
+ 7336 8182
= 8185 8008
+ 454 478
+ 199 8187
+ 1522 8188
= 8189 8013
+ 55 8188
+ 7341 8191
= 8192 8016
imp 8190 8193
imp 487 8194
+ 455 496
+ 474 8196
+ 1535 8197
= 8198 8
+ 55 8197
+ 1609 8200
= 8201 531
imp 8199 8202
imp 487 8203
all 8204
+ 456 522
+ 475 8206
+ 1552 8207
= 8208 8
+ 55 8207
+ 1617 8210
= 8211 217
imp 8209 8212
imp 536 8213
all 8214
all 8215
+ 1570 96
= 8217 8
+ 1626 568
= 8219 217
imp 8218 8220
imp 536 8221
all 8222
all 8223
all 8224
spec 584 7336 597
spec 8225 8182 8226
spec 8216 54 8227
spec 8205 8008 8228
spec 8195 0 8229
mp 487 8230 603
+ 7335 8181
= 8232 7806
+ 1521 8187
= 8234 7812
+ 51 8187
+ 7363 8236
= 8237 8061
imp 8235 8238
imp 911 8239
+ 1534 8196
= 8241 8
+ 51 8196
+ 1654 8243
= 8244 937
imp 8242 8245
imp 911 8246
all 8247
+ 1551 8206
= 8249 8
+ 51 8206
+ 1662 8251
= 8252 217
imp 8250 8253
imp 942 8254
all 8255
all 8256
+ 1569 96
= 8258 8
+ 1671 641
= 8260 217
imp 8259 8261
imp 942 8262
all 8263
all 8264
all 8265
spec 981 7335 982
spec 8266 8181 8267
spec 8257 1 8268
spec 8248 7806 8269
spec 8240 8 8270
mp 911 8271 988
+ 7334 7044
= 8273 6664
+ 1520 478
= 8275 4548
+ 55 478
+ 7385 8277
= 8278 7906
imp 8276 8279
imp 487 8280
+ 1533 496
= 8282 8
+ 55 496
+ 1699 8284
= 8285 531
imp 8283 8286
imp 487 8287
all 8288
+ 1550 522
= 8290 8
+ 55 522
+ 1707 8292
= 8293 217
imp 8291 8294
imp 536 8295
all 8296
all 8297
+ 1568 96
= 8299 8
+ 1716 568
= 8301 217
imp 8300 8302
imp 536 8303
all 8304
all 8305
all 8306
spec 584 7334 597
spec 8307 7044 8308
spec 8298 54 8309
spec 8289 6664 8310
spec 8281 20 8311
mp 487 8312 603
+ 7333 6658
= 8314 6663
+ 1519 477
= 8316 899
+ 7407 7152
= 8318 6804
imp 8317 8319
imp 911 8320
+ 1532 495
= 8322 8
+ 1744 775
= 8324 937
imp 8323 8325
imp 911 8326
all 8327
+ 1549 521
= 8329 8
+ 1752 784
= 8331 217
imp 8330 8332
imp 942 8333
all 8334
all 8335
+ 1567 96
= 8337 8
+ 1761 641
= 8339 217
imp 8338 8340
imp 942 8341
all 8342
all 8343
all 8344
spec 981 7333 982
spec 8345 6658 8346
spec 8336 1 8347
spec 8328 6663 8348
spec 8321 96 8349
mp 911 8350 988
+ 1784 819
= 8352 1163
imp 487 8353
imp 608 8354
= 8352 531
imp 3019 8356
imp 608 8357
all 8358
= 8352 217
imp 3019 8360
imp 627 8361
all 8362
all 8363
+ 1784 641
= 8365 217
imp 3029 8366
imp 627 8367
all 8368
all 8369
all 8370
spec 657 1 670
spec 8371 54 8372
spec 8364 54 8373
spec 8359 54 8374
spec 8355 111 8375
mp 608 8376 676
mp 487 8377 603
mp 8315 8351 8378
mp 8274 8313 8379
mp 8233 8272 8380
mp 8186 8231 8381
= 131 8183
= 207 1523
= 6228 0
+ 1523 0
= 6248 8386
imp 8385 8387
imp 8384 8388
= 206 8
= 6273 11
imp 6886 8391
imp 8390 8392
all 8393
= 244 8
+ 244 20
= 8396 11
imp 187 8397
imp 8395 8398
all 8399
all 8400
spec 194 111 261
spec 8401 131 8402
spec 8394 7337 8403
spec 8389 8183 8404
mp 7442 8405 7508
+ 51 8182
+ 8407 6336
+ 8182 6335
= 8409 8182
+ 8188 2796
= 8411 8188
+ 51 8188
+ 8413 6341
= 8414 8191
imp 8412 8415
imp 487 8416
+ 8197 2802
= 8418 8
+ 51 8197
+ 8420 2857
= 8421 531
imp 8419 8422
imp 487 8423
all 8424
+ 8207 2811
= 8426 8
+ 51 8207
+ 8428 2864
= 8429 217
imp 8427 8430
imp 536 8431
all 8432
all 8433
+ 488 545
+ 476 8435
+ 8436 96
= 8437 8
+ 51 8436
+ 8439 568
= 8440 217
imp 8438 8441
imp 536 8442
all 8443
all 8444
all 8445
spec 584 8182 597
spec 8446 6335 8447
spec 8434 54 8448
spec 8425 8182 8449
spec 8417 0 8450
mp 487 8451 603
+ 8181 6334
= 8453 8181
+ 8187 1240
= 8455 8187
+ 8236 6380
= 8457 8236
imp 8456 8458
imp 911 8459
+ 8196 1251
= 8461 8
+ 8243 2899
= 8463 937
imp 8462 8464
imp 911 8465
all 8466
+ 8206 1266
= 8468 8
+ 8251 2906
= 8470 217
imp 8469 8471
imp 942 8472
all 8473
all 8474
+ 8435 96
= 8476 8
+ 51 8435
+ 8478 641
= 8479 217
imp 8477 8480
imp 942 8481
all 8482
all 8483
all 8484
spec 981 8181 982
spec 8485 6334 8486
spec 8475 1 8487
spec 8467 8181 8488
spec 8460 8 8489
mp 911 8490 988
+ 7044 6333
= 8492 7044
+ 8277 6413
= 8494 8277
imp 3232 8495
imp 608 8496
= 3233 8
+ 8284 1405
= 8499 531
imp 8498 8500
imp 608 8501
all 8502
+ 8292 1412
= 8504 217
imp 3240 8505
imp 627 8506
all 8507
all 8508
+ 55 545
+ 8510 641
= 8511 217
imp 7138 8512
imp 627 8513
all 8514
all 8515
all 8516
spec 657 7044 670
spec 8517 6333 8518
spec 8509 54 8519
spec 8503 7044 8520
spec 8497 20 8521
mp 608 8522 676
+ 7152 6446
= 8524 7152
imp 2053 8525
imp 911 8526
= 3259 937
imp 6999 8528
imp 911 8529
all 8530
= 3263 217
imp 2061 8532
imp 942 8533
all 8534
all 8535
spec 7428 6332 7429
spec 8536 1 8537
spec 8531 6658 8538
spec 8527 96 8539
mp 911 8540 988
mp 6994 8541 7016
mp 8493 8523 8542
mp 8454 8491 8543
mp 8410 8452 8544
= 130 8407
+ 473 8188
= 393 8547
+ 8547 0
= 6228 8549
imp 88 8550
imp 8548 8551
+ 228 20
= 8553 11
imp 187 8554
imp 7028 8555
all 8556
all 8557
spec 194 130 261
spec 8558 0 8559
spec 5050 8407 8560
spec 8552 6336 8561
+ 7047 6515
+ 7046 6514
= 8564 8182
+ 480 1849
= 8566 8188
+ 7055 6523
= 8568 8413
imp 8567 8569
imp 911 8570
+ 498 1859
= 8572 8
+ 612 1924
= 8574 937
imp 8573 8575
imp 911 8576
all 8577
+ 524 1873
= 8579 8
+ 621 1932
= 8581 217
imp 8580 8582
imp 942 8583
all 8584
all 8585
spec 7079 6514 7080
spec 8586 1 8587
spec 8578 8182 8588
spec 8571 0 8589
mp 911 8590 988
+ 7045 6513
= 8592 8181
+ 479 1848
= 8594 8187
+ 7088 6567
= 8596 8236
imp 8595 8597
imp 911 8598
+ 497 1858
= 8600 8
+ 683 1969
= 8602 937
imp 8601 8603
imp 911 8604
all 8605
+ 523 1872
= 8607 8
+ 692 1977
= 8609 217
imp 8608 8610
imp 942 8611
all 8612
all 8613
spec 7112 6513 7113
spec 8614 1 8615
spec 8606 8181 8616
spec 8599 8 8617
mp 911 8618 988
+ 7121 6603
= 8620 8277
imp 3232 8621
imp 487 8622
+ 729 2014
= 8624 531
imp 8498 8625
imp 487 8626
all 8627
+ 738 2022
= 8629 217
imp 3240 8630
imp 536 8631
all 8632
all 8633
spec 7759 6333 7760
spec 8634 54 8635
spec 8628 7044 8636
spec 8623 20 8637
mp 487 8638 603
mp 8493 8639 8542
mp 8593 8619 8640
mp 8565 8591 8641
= 1178 7186
imp 273 8643
imp 2395 8644
spec 5730 7047 5731
spec 8645 6515 8646
mp 7185 8647 7210
mp 6633 8648 7554
subst 5643 8563 8407 8642 8649
subst 5630 2385 8407 8650 5737
mp 8546 8562 8651
mp 6483 8652 7584
subst 8385 8408 8183 8545 8653
mp 8383 8406 8654
subst 8180 8184 8009 8382 8655
mp 8157 8179 8656
mp 7021 8657 7329
subst 8007 8010 7808 8156 8658
mp 7984 8006 8659
mp 7184 8660 7271
subst 7792 7809 7651 7983 8661
mp 7791 7805 8662
subst 7647 7652 6328 7790 8663
spec 197 6259 261
subst 7644 7645 6328 8664 8665
mp 7621 7643 8666
= 1 6335
spec 5144 6335 5145
= 1 6334
spec 5149 6334 5150
= 1 6333
spec 5154 6333 5155
= 1 6332
spec 5159 6332 5160
spec 5164 1 5165
mp 5167 8676 5173
mp 8674 8675 8677
mp 8672 8673 8678
mp 8670 8671 8679
mp 8668 8669 8680
mp 7620 8667 8681
subst 6323 7591 6328 7619 8682
subst 6323 6328 6314 7589 8683
mp 6320 6321 8684
intro 8685
mp 6272 6318 8686
+ 6262 0
= 8688 6249
imp 8689 83
all 8690
imp 8691 83
+ 6279 0
= 8693 6274
imp 8694 83
all 8695
imp 8696 83
+ 6274 8
= 6285 8698
imp 8699 83
all 8700
imp 8701 83
imp 92 8702
imp 8697 8703
+ 6497 0
= 8705 6297
imp 8706 83
all 8707
imp 8708 83
+ 6499 0
+ 6297 8
= 8710 8711
imp 8712 83
all 8713
imp 8714 83
imp 92 8715
imp 8709 8716
all 8717
+ 278 268
+ 8719 206
+ 8720 0
= 8721 96
imp 8722 83
all 8723
imp 8724 83
+ 8720 20
+ 8726 0
= 8727 119
imp 8728 83
all 8729
imp 8730 83
imp 92 8731
imp 8725 8732
all 8733
all 8734
spec 128 6313 261
spec 8735 6258 8736
spec 8718 0 8737
spec 8704 96 8738
+ 6261 0
= 8740 6248
imp 8741 83
all 8742
imp 8743 83
+ 6278 0
= 8745 6273
imp 8746 83
all 8747
imp 8748 83
+ 6273 8
= 8693 8750
imp 8751 83
all 8752
imp 8753 83
imp 347 8754
imp 8749 8755
+ 6496 0
= 8757 6296
imp 8758 83
all 8759
imp 8760 83
+ 6647 0
+ 6296 8
= 8762 8763
imp 8764 83
all 8765
imp 8766 83
imp 92 8767
imp 8761 8768
all 8769
+ 8719 0
= 8771 96
imp 8772 83
all 8773
imp 8774 83
+ 8719 20
+ 8776 0
= 8777 119
imp 8778 83
all 8779
imp 8780 83
imp 92 8781
imp 8775 8782
all 8783
all 8784
spec 128 6312 261
spec 8785 6257 8786
spec 8770 20 8787
spec 8756 8 8788
= 229 6228
imp 8790 83
all 8791
imp 8792 83
+ 5046 0
= 8794 207
imp 8795 83
all 8796
imp 8797 83
+ 263 0
= 8799 206
imp 8800 83
all 8801
imp 8802 83
= 6063 8
imp 8804 83
all 8805
imp 8806 83
+ 206 8
= 8745 8808
imp 8809 83
all 8810
imp 8811 83
imp 8807 8812
imp 8803 8813
+ 266 0
= 8815 244
imp 8816 83
all 8817
imp 8818 83
+ 6876 0
+ 244 8
= 8820 8821
imp 8822 83
all 8823
imp 8824 83
imp 92 8825
imp 8819 8826
all 8827
+ 278 0
= 8829 96
imp 8830 83
all 8831
imp 8832 83
+ 278 20
+ 8834 0
= 8835 119
imp 8836 83
all 8837
imp 8838 83
imp 92 8839
imp 8833 8840
all 8841
all 8842
spec 128 6228 261
spec 8843 111 8844
spec 8828 317 8845
spec 8814 131 8846
= 8799 8
imp 8848 83
all 8849
imp 8850 83
imp 6886 8851
spec 94 6228 261
spec 8852 111 8853
mp 6237 8854 261
mp 8798 8847 8855
= 317 131
imp 2137 8807
spec 94 317 261
spec 8858 131 8859
= 0 6228
refl 131
law 8862
subst 8861 131 317 261 8863
mp 8857 8860 8864
mp 8793 8856 8865
mp 8744 8789 8866
mp 101 8867 261
mp 8692 8739 8868
mp 351 8869 261
mp 6268 8687 8870
mp 6256 6260 8871
intro 8872
mp 6245 6247 8873
intro 8874
intro 8875
intro 8876
gen 8877
gen 8878
gen 8879
gen 8880
gen 8881
spec 6244 244 8882
spec 6236 206 8883
spec 6227 207 8884
spec 6214 111 8885
spec 6199 96 8886
mp 6186 8887 261
mp 264 8888 261
mp 241 8889 261
mp 250 261 8890
mp 252 6185 8891
intro 8892
mp 241 261 261
mp 242 8893 8894
intro 8895
imp 8807 83
= 11 206
imp 8898 83
all 8899
imp 8900 83
imp 8897 8901
spec 184 111 261
spec 8902 207 8903
mp 260 8904 261
mp 241 8896 8905
mp 187 261 8906
intro 8907
= 404 206
imp 323 273
imp 8909 8910
imp 270 8911
imp 269 8912
= 885 244
= 8 207
imp 8915 285
imp 8914 8916
imp 282 8917
imp 281 8918
all 8919
= 234 267
= 8 206
imp 8922 187
imp 8921 8923
imp 295 8924
imp 294 8925
all 8926
all 8927
= 234 279
imp 258 187
imp 8929 8930
imp 308 8931
imp 307 8932
all 8933
all 8934
all 8935
imp 272 8930
imp 322 8937
imp 321 8938
all 8939
all 8940
all 8941
all 8942
imp 332 8937
imp 331 8944
all 8945
all 8946
all 8947
all 8948
all 8949
+ 380 404
+ 8951 20
+ 8952 9
+ 8953 0
= 8954 367
imp 8955 83
all 8956
imp 8957 83
= 369 8953
imp 8959 83
all 8960
imp 8961 83
+ 402 885
+ 8963 96
+ 8964 130
= 400 8965
imp 8966 83
all 8967
imp 8968 83
+ 8965 0
= 8970 8
imp 8971 83
all 8972
imp 8973 83
imp 8974 419
imp 8969 8975
+ 439 234
+ 8977 8
+ 8978 147
spec 438 8979 444
spec 8976 377 8980
= 447 8979
spec 8960 1 261
= 0 8953
= 8953 0
= 8978 472
= 8952 869
= 8953 872
imp 871 8988
imp 8987 8989
= 8964 8
= 8965 11
imp 877 8992
imp 8991 8993
all 8994
+ 883 5220
+ 8996 111
= 8997 8
+ 8997 20
= 8999 11
imp 187 9000
imp 8998 9001
all 9002
all 9003
spec 194 8978 261
spec 9004 147 9005
spec 8995 472 9006
spec 8990 482 9007
= 8952 0
+ 51 6485
+ 9010 2798
+ 6485 2797
= 9012 471
+ 199 492
+ 9014 2803
= 9015 493
+ 51 9014
+ 9017 2806
= 9018 507
imp 9016 9019
imp 911 9020
+ 474 518
+ 9022 2812
= 9023 8
+ 51 9022
+ 9025 2815
= 9026 937
imp 9024 9027
imp 911 9028
all 9029
+ 475 541
+ 9031 2822
= 9032 8
+ 51 9031
+ 9034 2825
= 9035 217
imp 9033 9036
imp 942 9037
all 9038
all 9039
+ 476 563
+ 9041 96
= 9042 8
+ 51 9041
+ 9044 641
= 9045 217
imp 9043 9046
imp 942 9047
all 9048
all 9049
all 9050
spec 981 6485 982
spec 9051 2797 9052
spec 9040 1 9053
spec 9030 471 9054
spec 9021 0 9055
mp 911 9056 988
= 6349 611
imp 5817 9058
imp 487 9059
= 6355 531
imp 5823 9061
imp 487 9062
all 9063
+ 6363 2872
= 9065 217
imp 5830 9066
imp 536 9067
all 9068
all 9069
+ 51 563
+ 9071 568
= 9072 217
imp 639 9073
imp 536 9074
all 9075
all 9076
all 9077
spec 584 470 597
spec 9078 2796 9079
spec 9070 54 9080
spec 9064 470 9081
spec 9060 8 9082
mp 487 9083 603
mp 5815 9084 5862
mp 9013 9057 9085
= 8977 9010
+ 473 9014
= 8951 9088
+ 9088 0
= 8952 9090
imp 187 9091
imp 9089 9092
= 8963 8
= 8964 11
imp 273 9095
imp 9094 9096
all 9097
= 8996 8
+ 8996 20
= 9100 11
imp 187 9101
imp 9099 9102
all 9103
all 9104
spec 194 8977 261
spec 9105 8 9106
spec 9098 9010 9107
spec 9093 2798 9108
= 8951 0
+ 1237 5533
+ 1236 5532
= 9112 6485
+ 1248 5538
= 9114 9014
+ 1256 5541
= 9116 9017
imp 9115 9117
imp 911 9118
+ 1263 5547
= 9120 8
+ 1271 5550
= 9122 937
imp 9121 9123
imp 911 9124
all 9125
+ 1279 5557
= 9127 8
+ 1287 5560
= 9129 217
imp 9128 9130
imp 942 9131
all 9132
all 9133
spec 1306 5532 1307
spec 9134 1 9135
spec 9126 6485 9136
spec 9119 0 9137
mp 911 9138 988
+ 1235 5531
= 9140 470
+ 1247 5537
= 9142 492
+ 1317 5576
= 9144 6348
imp 9143 9145
imp 911 9146
+ 1262 5546
= 9148 8
+ 1325 5583
= 9150 937
imp 9149 9151
imp 911 9152
all 9153
+ 1278 5556
= 9155 8
+ 1334 5591
= 9157 217
imp 9156 9158
imp 942 9159
all 9160
all 9161
spec 1351 5531 1352
spec 9162 1 9163
spec 9154 470 9164
spec 9147 8 9165
mp 911 9166 988
+ 1362 5603
= 9168 682
imp 1038 9169
imp 487 9170
+ 1370 5608
= 9172 531
imp 1045 9173
imp 487 9174
all 9175
+ 1379 5614
= 9177 217
imp 1053 9178
imp 536 9179
all 9180
all 9181
spec 1394 479 1395
spec 9182 54 9183
spec 9176 469 9184
spec 9171 20 9185
mp 487 9186 603
mp 1036 9187 1204
mp 9141 9167 9188
mp 9113 9139 9189
= 234 5533
= 8951 1493
imp 1218 9192
imp 1492 9193
= 885 0
= 8963 11
imp 9195 9196
imp 1497 9197
all 9198
spec 1508 234 1509
spec 9199 1237 9200
spec 9194 5533 9201
mp 1490 9202 2727
+ 1243 2140
+ 1242 481
= 9205 5532
+ 1253 499
= 9207 5538
+ 1257 2155
= 9209 5541
imp 9208 9210
imp 911 9211
+ 1268 525
= 9213 8
+ 1272 2167
= 9215 937
imp 9214 9216
imp 911 9217
all 9218
+ 1284 548
= 9220 8
+ 1288 2180
= 9222 217
imp 9221 9223
imp 942 9224
all 9225
all 9226
+ 488 2834
+ 476 9228
+ 9229 96
= 9230 8
+ 51 9229
+ 9232 641
= 9233 217
imp 9231 9234
imp 942 9235
all 9236
all 9237
all 9238
spec 981 1242 982
spec 9239 481 9240
spec 9227 1 9241
spec 9219 5532 9242
spec 9212 0 9243
mp 911 9244 988
+ 1241 480
= 9246 5531
+ 1252 498
= 9248 5537
+ 1318 612
= 9250 5576
imp 9249 9251
imp 911 9252
+ 1267 524
= 9254 8
+ 1326 621
= 9256 937
imp 9255 9257
imp 911 9258
all 9259
+ 1283 547
= 9261 8
+ 1335 631
= 9263 217
imp 9262 9264
imp 942 9265
all 9266
all 9267
+ 9228 96
= 9269 8
+ 51 9228
+ 9271 641
= 9272 217
imp 9270 9273
imp 942 9274
all 9275
all 9276
all 9277
spec 981 1241 982
spec 9278 480 9279
spec 9268 1 9280
spec 9260 5531 9281
spec 9253 8 9282
mp 911 9283 988
+ 1363 683
= 9285 5603
imp 2898 9286
imp 608 9287
+ 1371 692
= 9289 531
imp 2905 9290
imp 608 9291
all 9292
+ 1380 701
= 9294 217
imp 2913 9295
imp 627 9296
all 9297
all 9298
+ 55 2834
+ 9300 641
= 9301 217
imp 2922 9302
imp 627 9303
all 9304
all 9305
all 9306
spec 657 1240 670
spec 9307 479 9308
spec 9299 54 9309
spec 9293 479 9310
spec 9288 20 9311
mp 608 9312 676
mp 2896 9313 3045
mp 9247 9284 9314
mp 9206 9245 9315
= 96 2729
+ 2729 0
= 404 9318
imp 2396 9319
imp 9317 9320
= 885 11
imp 2396 9322
imp 3060 9323
all 9324
= 207 8
+ 207 20
= 9327 11
imp 187 9328
imp 9326 9329
all 9330
all 9331
spec 194 20 261
spec 9332 54 9333
spec 9325 1243 9334
spec 9321 2140 9335
mp 1489 9336 2792
mp 2372 9337 2460
subst 1218 9204 5533 9316 9338
mp 9191 9203 9339
subst 9110 9111 9010 9190 9340
mp 9087 9109 9341
mp 3049 9342 3118
subst 9009 9011 472 9086 9343
mp 8986 9008 9344
mp 867 9345 3336
subst 8985 483 464 866 9346
refl 8979
law 9348
subst 8984 8979 464 9347 9349
subst 451 464 8979 9350 5181
mp 8982 8983 9351
intro 9352
mp 8962 8981 9353
+ 8952 0
= 9355 366
imp 9356 83
all 9357
imp 9358 83
+ 8964 0
= 9360 397
imp 9361 83
all 9362
imp 9363 83
= 8970 5196
imp 9365 83
all 9366
imp 9367 83
imp 166 9368
imp 9364 9369
+ 8997 0
= 9371 424
imp 9372 83
all 9373
imp 9374 83
+ 8999 0
= 9376 5209
imp 9377 83
all 9378
imp 9379 83
imp 92 9380
imp 9375 9381
all 9382
+ 206 54
+ 5218 9384
+ 9385 207
+ 9386 0
= 9387 96
imp 9388 83
all 9389
imp 9390 83
+ 9386 20
+ 9392 0
= 9393 119
imp 9394 83
all 9395
imp 9396 83
imp 92 9397
imp 9391 9398
all 9399
all 9400
spec 128 8978 261
spec 9401 376 9402
spec 9383 147 9403
spec 9370 20 9404
= 28 111
imp 9406 83
all 9407
imp 9408 83
+ 8951 0
= 9410 365
imp 9411 83
all 9412
imp 9413 83
+ 8963 0
= 9415 396
imp 9416 83
all 9417
imp 9418 83
= 9360 5261
imp 9420 83
all 9421
imp 9422 83
imp 105 9423
imp 9419 9424
+ 8996 0
= 9426 423
imp 9427 83
all 9428
imp 9429 83
+ 9100 0
= 9431 5274
imp 9432 83
all 9433
imp 9434 83
imp 92 9435
imp 9430 9436
all 9437
+ 9385 0
= 9439 96
imp 9440 83
all 9441
imp 9442 83
+ 9385 20
+ 9444 0
= 9445 119
imp 9446 83
all 9447
imp 9448 83
imp 92 9449
imp 9443 9450
all 9451
all 9452
spec 128 8977 261
spec 9453 375 9454
spec 9438 8 9455
spec 9425 96 9456
= 5256 207
imp 9458 83
all 9459
imp 9460 83
+ 885 0
= 9462 8
imp 9463 83
all 9464
imp 9465 83
= 9415 5315
imp 9467 83
all 9468
imp 9469 83
imp 9466 9470
imp 5314 9471
spec 5335 234 5352
spec 9472 111 9473
mp 5309 9474 5432
imp 1218 9466
spec 94 234 261
spec 9476 111 9477
mp 272 9478 261
mp 9461 9475 9479
mp 9414 9457 9480
imp 187 105
spec 94 8 261
spec 9482 96 9483
mp 258 9484 261
mp 9409 9481 9485
mp 9359 9405 9486
mp 359 9487 261
mp 8958 9354 9488
mp 373 378 9489
intro 9490
mp 360 362 9491
mp 105 355 9492
+ 8952 8
s 9494
+ 9495 0
= 9496 9494
imp 9497 83
all 9498
imp 9499 83
+ 8978 0
spec 143 9501 261
= 5477 9494
imp 9503 83
all 9504
imp 9505 83
= 9496 5476
imp 9507 83
all 9508
imp 9509 83
+ 8964 20
s 9511
+ 9512 0
= 9513 5489
imp 9514 83
all 9515
imp 9516 83
= 9513 8
imp 9518 83
all 9519
imp 9520 83
imp 5498 9521
imp 9517 9522
+ 8997 96
s 9524
+ 9525 0
= 9526 20
imp 9527 83
all 9528
imp 9529 83
= 9526 8
imp 9531 83
all 9532
imp 9533 83
imp 92 9534
imp 9530 9535
all 9536
s 9501
spec 109 9538 261
spec 9537 5519 9539
spec 9523 9501 9540
+ 9538 1
= 9542 5519
spec 9508 1 261
+ 9495 1
= 9545 0
= 9538 464
= 9495 3607
= 9545 3610
imp 3609 9549
imp 9548 9550
= 9512 8
+ 9512 1
= 9553 11
imp 3609 9554
imp 9552 9555
all 9556
= 9525 8
+ 9525 20
= 9559 11
imp 187 9560
imp 9558 9561
all 9562
all 9563
spec 194 9538 261
spec 9564 1 9565
spec 9557 464 9566
spec 9551 3342 9567
= 9495 0
+ 54 9501
+ 54 9494
= 9571 0
= 9501 3635
= 9494 0
= 9571 2375
imp 9574 9575
imp 2374 9576
= 9511 0
+ 54 9511
= 9579 11
imp 9578 9580
imp 2379 9581
all 9582
spec 2390 9501 2391
spec 9583 2140 9584
spec 9577 3635 9585
mp 2372 9586 2460
= 9494 872
imp 88 9588
imp 8987 9589
= 9511 11
imp 187 9591
imp 8991 9592
all 9593
spec 9004 0 9005
spec 9594 472 9595
spec 9590 3128 9596
mp 8986 9597 9344
mp 3292 9598 3332
subst 9574 5785 3635 5864 9599
mp 9573 9587 9600
subst 9572 3636 464 3836 9601
spec 197 9501 261
subst 9569 9570 464 9602 9603
mp 9547 9568 9604
mp 3605 9605 5179
subst 9546 3343 464 3604 9606
subst 9546 464 5519 5743 9607
mp 9543 9544 9608
intro 9609
mp 9510 9541 9610
= 5889 8952
imp 9612 83
all 9613
imp 9614 83
= 5894 8964
imp 9616 83
all 9617
imp 9618 83
+ 8964 8
= 5494 9620
imp 9621 83
all 9622
imp 9623 83
imp 5462 9624
imp 9619 9625
= 5906 8997
imp 9627 83
all 9628
imp 9629 83
+ 8997 8
= 5911 9631
imp 9632 83
all 9633
imp 9634 83
imp 92 9635
imp 9630 9636
all 9637
spec 5937 8978 5938
spec 9638 130 9639
spec 9626 0 9640
= 112 20
imp 9642 83
all 9643
imp 9644 83
= 5946 8951
imp 9646 83
all 9647
imp 9648 83
= 5951 8963
imp 9650 83
all 9651
imp 9652 83
+ 8963 8
= 5894 9654
imp 9655 83
all 9656
imp 9657 83
imp 5959 9658
imp 9653 9659
= 5967 8996
imp 9661 83
all 9662
imp 9663 83
+ 8996 8
= 5972 9665
imp 9666 83
all 9667
imp 9668 83
imp 92 9669
imp 9664 9670
all 9671
spec 5995 8977 5996
spec 9672 96 9673
spec 9660 8 9674
= 2488 404
imp 9676 83
all 9677
imp 9678 83
spec 6024 234 6056
mp 6008 9680 6135
= 111 234
spec 6138 234 6139
= 0 404
refl 234
law 9685
subst 9684 234 111 261 9686
mp 9682 9683 9687
mp 9679 9681 9688
mp 9649 9675 9689
spec 6149 8 6150
= 0 20
refl 8
law 9693
subst 9692 8 96 261 9694
mp 186 9691 9695
mp 9645 9690 9696
mp 9615 9641 9697
mp 5456 9698 261
mp 9506 9611 9699
mp 9500 9502 9700
intro 9701
mp 5457 5466 9702
mp 343 9493 9703
intro 9704
intro 9705
intro 9706
intro 9707
gen 9708
gen 9709
gen 9710
gen 9711
gen 9712
gen 9713
spec 8950 244 9714
spec 8943 207 9715
spec 8936 96 9716
spec 8928 20 9717
spec 8920 8 9718
spec 8913 0 9719
mp 264 9720 261
mp 262 9721 261
mp 235 9722 261
mp 258 9723 261
intro 9724
= 6063 244
imp 9726 83
all 9727
imp 9728 83
= 11 267
imp 9730 83
all 9731
imp 9732 83
imp 9729 9733
imp 6188 9734
imp 6187 9735
imp 270 83
all 9737
imp 9738 83
= 11 279
imp 9740 83
all 9741
imp 9742 83
imp 9739 9743
imp 6201 9744
imp 6200 9745
all 9746
= 131 96
imp 9748 83
all 9749
imp 9750 83
= 11 292
imp 9752 83
all 9753
imp 9754 83
imp 9751 9755
imp 6217 9756
imp 6216 9757
all 9758
all 9759
imp 9751 351
imp 6230 9761
imp 6229 9762
all 9763
all 9764
all 9765
imp 6238 9761
imp 6237 9767
all 9768
all 9769
all 9770
all 9771
= 229 8
imp 9773 83
all 9774
imp 9775 83
imp 9776 83
= 11 207
imp 9778 83
all 9779
imp 9780 83
imp 9777 9781
spec 184 96 261
spec 9782 0 9783
s 6263
+ 9785 0
= 9786 6263
imp 9787 83
all 9788
imp 9789 83
spec 143 6314 261
+ 6248 130
+ 9792 317
+ 9793 0
= 9794 6263
imp 9795 83
all 9796
imp 9797 83
= 9786 9793
imp 9799 83
all 9800
imp 9801 83
s 6280
+ 9803 0
+ 6273 393
+ 9805 228
= 9804 9806
imp 9807 83
all 9808
imp 9809 83
+ 9806 0
= 9811 8
imp 9812 83
all 9813
imp 9814 83
= 9804 8
imp 9816 83
all 9817
imp 9818 83
imp 9815 9819
imp 9810 9820
+ 6497 96
s 9822
+ 9823 0
= 9824 20
imp 9825 83
all 9826
imp 9827 83
= 9824 8
imp 9829 83
all 9830
imp 9831 83
imp 92 9832
imp 9828 9833
all 9834
+ 6257 9
+ 9836 393
s 6314
spec 109 9838 261
spec 9835 9837 9839
spec 9821 6314 9840
+ 9838 1
= 9842 9837
spec 9800 1 261
+ 9785 1
= 9845 0
+ 455 458
+ 454 9847
+ 453 9848
+ 452 9849
+ 55 9850
= 0 9793
= 9793 0
+ 474 6324
+ 453 9854
+ 452 9855
+ 55 9856
+ 9857 6888
+ 9856 6887
= 9859 9850
+ 454 4297
+ 453 9861
+ 9862 1845
= 9863 462
+ 55 9862
+ 9865 6896
+ 55 462
= 9866 9867
imp 9864 9868
imp 608 9869
+ 455 4305
+ 454 9871
+ 9872 1856
= 9873 8
+ 55 9872
+ 9875 1923
= 9876 531
imp 9874 9877
imp 608 9878
all 9879
+ 456 4316
+ 455 9881
+ 9882 1870
= 9883 8
+ 55 9882
+ 9885 1931
= 9886 217
imp 9884 9887
imp 627 9888
all 9889
all 9890
+ 488 4328
+ 456 9892
+ 9893 96
= 9894 8
+ 55 9893
+ 9896 641
= 9897 217
imp 9895 9898
imp 627 9899
all 9900
all 9901
all 9902
spec 657 9856 670
spec 9903 6887 9904
spec 9891 54 9905
spec 9880 9850 9906
spec 9870 0 9907
mp 608 9908 676
+ 9855 6660
= 9910 9849
+ 9861 1844
= 9912 461
+ 55 9861
+ 9914 6936
+ 55 461
= 9915 9916
imp 9913 9917
imp 608 9918
+ 9871 1855
= 9920 8
+ 55 9871
+ 9922 1968
= 9923 531
imp 9921 9924
imp 608 9925
all 9926
+ 9881 1869
= 9928 8
+ 55 9881
+ 9930 1976
= 9931 217
imp 9929 9932
imp 627 9933
all 9934
all 9935
+ 9892 96
= 9937 8
+ 55 9892
+ 9939 641
= 9940 217
imp 9938 9941
imp 627 9942
all 9943
all 9944
all 9945
spec 657 9855 670
spec 9946 6660 9947
spec 9936 54 9948
spec 9927 9849 9949
spec 9919 8 9950
mp 608 9951 676
+ 9854 6659
= 9953 9848
+ 4297 1514
= 9955 460
+ 55 4297
+ 9957 6763
+ 55 460
= 9958 9959
imp 9956 9960
imp 608 9961
+ 4305 1528
= 9963 8
+ 55 4305
+ 9965 2013
= 9966 531
imp 9964 9967
imp 608 9968
all 9969
+ 4316 1545
= 9971 8
+ 55 4316
+ 9973 2021
= 9974 217
imp 9972 9975
imp 627 9976
all 9977
all 9978
+ 4328 96
= 9980 8
+ 55 4328
+ 9982 641
= 9983 217
imp 9981 9984
imp 627 9985
all 9986
all 9987
all 9988
spec 657 9854 670
spec 9989 6659 9990
spec 9979 54 9991
spec 9970 9848 9992
spec 9962 20 9993
mp 608 9994 676
+ 6324 6658
= 9996 9847
+ 51 467
+ 9998 6803
+ 55 459
= 9999 10000
imp 771 10001
imp 487 10002
= 772 8
+ 4487 1743
= 10005 531
imp 10004 10006
imp 487 10007
all 10008
+ 4492 1751
= 10010 217
imp 782 10011
imp 536 10012
all 10013
all 10014
+ 4498 568
= 10016 217
imp 6462 10017
imp 536 10018
all 10019
all 10020
all 10021
spec 584 6324 597
spec 10022 6658 10023
spec 10015 54 10024
spec 10009 9847 10025
spec 10003 96 10026
mp 487 10027 603
spec 824 111 847
mp 608 10029 676
mp 817 10030 860
mp 9997 10028 10031
mp 9954 9995 10032
mp 9911 9952 10033
mp 9860 9909 10034
= 9836 9857
+ 452 9862
= 9792 10037
+ 10037 0
= 9793 10039
imp 5634 10040
imp 10038 10041
= 9805 8
= 9806 11
imp 2137 10044
imp 10043 10045
all 10046
+ 6296 317
= 10048 8
+ 10048 20
= 10050 11
imp 187 10051
imp 10049 10052
all 10053
all 10054
spec 194 9836 261
spec 10055 393 10056
spec 10047 9857 10057
spec 10042 6888 10058
= 9792 0
+ 452 7045
+ 51 10061
+ 8009 10062
+ 8008 10061
= 10064 9856
+ 8013 5531
= 10066 9862
+ 51 5531
+ 8016 10068
= 10069 9865
imp 10067 10070
imp 608 10071
+ 8021 5537
= 10073 8
+ 8024 5576
= 10075 531
imp 10074 10076
imp 608 10077
all 10078
+ 8030 5546
= 10080 8
+ 8033 5583
= 10082 217
imp 10081 10083
imp 627 10084
all 10085
all 10086
spec 8050 10061 8051
spec 10087 54 10088
spec 10079 9856 10089
spec 10072 0 10090
mp 608 10091 676
+ 7806 7045
= 10093 9855
+ 7812 479
= 10095 9861
+ 55 479
+ 8061 10097
= 10098 9914
imp 10096 10099
imp 487 10100
+ 7821 497
= 10102 8
+ 8068 5603
= 10104 531
imp 10103 10105
imp 487 10106
all 10107
+ 7831 523
= 10109 8
+ 8076 5608
= 10111 217
imp 10110 10112
imp 536 10113
all 10114
all 10115
spec 8090 7045 8091
spec 10116 54 10117
spec 10108 9855 10118
spec 10101 8 10119
mp 487 10120 603
+ 6664 7044
= 10122 9854
+ 7906 7121
= 10124 9957
imp 4701 10125
imp 608 10126
= 4702 8
+ 7913 729
= 10129 531
imp 10128 10130
imp 608 10131
all 10132
+ 7921 738
= 10134 217
imp 4710 10135
imp 627 10136
all 10137
all 10138
spec 7937 7044 7938
spec 10139 54 10140
spec 10133 9854 10141
spec 10127 20 10142
mp 608 10143 676
+ 6663 6658
= 10145 6324
+ 6804 7152
= 10147 9998
imp 1120 10148
imp 911 10149
= 1121 8
= 4743 937
imp 10151 10152
imp 911 10153
all 10154
= 4748 217
imp 1129 10156
imp 942 10157
all 10158
all 10159
spec 8146 6658 8147
spec 10160 1 10161
spec 10155 6324 10162
spec 10150 96 10163
mp 911 10164 988
spec 1167 111 1190
mp 608 10166 676
mp 1162 10167 1201
mp 10146 10165 10168
mp 10123 10144 10169
mp 10094 10121 10170
mp 10065 10092 10171
= 9 10062
= 9792 8160
imp 877 10174
imp 8159 10175
= 9805 11
imp 5630 10177
imp 8164 10178
all 10179
spec 8175 9 8176
spec 10180 8009 10181
spec 10176 10062 10182
mp 8157 10183 8656
+ 7047 6890
+ 7046 6889
= 10186 10061
+ 7055 6897
= 10188 10068
imp 5674 10189
imp 911 10190
= 5675 8
= 5677 937
imp 10192 10193
imp 911 10194
all 10195
= 5683 217
imp 5682 10197
imp 942 10198
all 10199
all 10200
spec 7079 6889 7080
spec 10201 1 10202
spec 10196 10061 10203
spec 10191 0 10204
mp 911 10205 988
+ 7045 6334
= 10207 7045
+ 7088 6937
= 10209 10097
imp 3204 10210
imp 487 10211
= 3205 8
= 5701 531
imp 10213 10214
imp 487 10215
all 10216
= 5705 217
imp 3212 10218
imp 536 10219
all 10220
all 10221
spec 7722 6334 7723
spec 10222 54 10223
spec 10217 7045 10224
spec 10212 8 10225
mp 487 10226 603
+ 7121 6413
= 10228 7121
imp 3232 10229
imp 911 10230
= 3235 937
imp 8498 10232
imp 911 10233
all 10234
= 3241 217
imp 3240 10236
imp 942 10237
all 10238
all 10239
spec 7145 6333 7146
spec 10240 1 10241
spec 10235 7044 10242
spec 10231 20 10243
mp 911 10244 988
mp 8493 10245 8542
mp 10208 10227 10246
mp 10187 10206 10247
= 2385 7186
imp 187 10249
imp 2395 10250
spec 5114 7047 5115
spec 10251 6890 10252
mp 7185 10253 7210
mp 7021 10254 7329
subst 5056 10185 10062 10248 10255
subst 877 3125 10062 10256 5121
mp 10173 10184 10257
subst 10060 10063 9857 10172 10258
mp 10036 10059 10259
mp 7022 10260 7275
subst 9853 9858 9851 10035 10261
refl 9837
law 10263
subst 9852 9837 9851 10262 10264
+ 9851 7590
+ 9850 6335
= 10267 9850
+ 9867 7592
= 10269 9867
imp 3404 10270
imp 608 10271
= 3405 8
= 3407 531
imp 10273 10274
imp 608 10275
all 10276
= 3414 217
imp 3412 10278
imp 627 10279
all 10280
all 10281
+ 3370 96
= 10283 8
+ 3421 641
= 10285 217
imp 10284 10286
imp 627 10287
all 10288
all 10289
all 10290
spec 657 9850 670
spec 10291 6335 10292
spec 10282 54 10293
spec 10277 9850 10294
spec 10272 0 10295
mp 608 10296 676
+ 9849 6334
= 10298 9849
+ 9916 6380
= 10300 9916
imp 3445 10301
imp 608 10302
= 3446 8
= 3448 531
imp 10304 10305
imp 608 10306
all 10307
= 3455 217
imp 3453 10309
imp 627 10310
all 10311
all 10312
+ 3369 96
= 10314 8
+ 3462 641
= 10316 217
imp 10315 10317
imp 627 10318
all 10319
all 10320
all 10321
spec 657 9849 670
spec 10322 6334 10323
spec 10313 54 10324
spec 10308 9849 10325
spec 10303 8 10326
mp 608 10327 676
+ 9848 6333
= 10329 9848
+ 9959 6413
= 10331 9959
imp 3486 10332
imp 608 10333
= 3487 8
= 3489 531
imp 10335 10336
imp 608 10337
all 10338
= 3496 217
imp 3494 10340
imp 627 10341
all 10342
all 10343
+ 3368 96
= 10345 8
+ 3503 641
= 10347 217
imp 10346 10348
imp 627 10349
all 10350
all 10351
all 10352
spec 657 9848 670
spec 10353 6333 10354
spec 10344 54 10355
spec 10339 9848 10356
spec 10334 20 10357
mp 608 10358 676
+ 9847 6332
= 10360 9847
+ 10000 6446
= 10362 10000
imp 3527 10363
imp 608 10364
= 3528 8
= 3530 531
imp 10366 10367
imp 608 10368
all 10369
= 3537 217
imp 3535 10371
imp 627 10372
all 10373
all 10374
+ 3367 96
= 10376 8
+ 3544 641
= 10378 217
imp 10377 10379
imp 627 10380
all 10381
all 10382
all 10383
spec 657 9847 670
spec 10384 6332 10385
spec 10375 54 10386
spec 10370 9847 10387
spec 10365 96 10388
mp 608 10389 676
spec 3572 111 3595
mp 608 10391 676
mp 3568 10392 3598
mp 10361 10390 10393
mp 10330 10359 10394
mp 10299 10328 10395
mp 10268 10297 10396
= 9838 9851
= 9785 463
+ 463 0
= 9845 10400
imp 3609 10401
imp 10399 10402
= 9803 8
+ 9803 1
= 10405 11
imp 3609 10406
imp 10404 10407
all 10408
= 9823 8
+ 9823 20
= 10411 11
imp 187 10412
imp 10410 10413
all 10414
all 10415
spec 194 9838 261
spec 10416 1 10417
spec 10409 9851 10418
spec 10403 7590 10419
= 9785 0
+ 54 6314
+ 54 6263
= 10423 0
+ 7047 6328
+ 7046 6327
= 10426 9850
+ 7055 6343
= 10428 9867
imp 3669 10429
imp 487 10430
= 3670 8
= 3672 531
imp 10432 10433
imp 487 10434
all 10435
= 3678 217
imp 3677 10437
imp 536 10438
all 10439
all 10440
spec 7685 6327 7686
spec 10441 54 10442
spec 10436 9850 10443
spec 10431 0 10444
mp 487 10445 603
+ 7045 6326
= 10447 9849
+ 7088 6379
= 10449 9916
imp 3705 10450
imp 487 10451
= 3706 8
= 3708 531
imp 10453 10454
imp 487 10455
all 10456
= 3714 217
imp 3713 10458
imp 536 10459
all 10460
all 10461
spec 7722 6326 7723
spec 10462 54 10463
spec 10457 9849 10464
spec 10452 8 10465
mp 487 10466 603
+ 7044 6325
= 10468 9848
+ 7121 6412
= 10470 9959
imp 3741 10471
imp 487 10472
= 3742 8
= 3744 531
imp 10474 10475
imp 487 10476
all 10477
= 3750 217
imp 3749 10479
imp 536 10480
all 10481
all 10482
spec 7759 6325 7760
spec 10483 54 10484
spec 10478 9848 10485
spec 10473 20 10486
mp 487 10487 603
+ 6658 6324
= 10489 9847
+ 7152 6445
= 10491 10000
imp 3777 10492
imp 487 10493
= 3778 8
= 3780 531
imp 10495 10496
imp 487 10497
all 10498
= 3786 217
imp 3785 10500
imp 536 10501
all 10502
all 10503
spec 7173 6324 7174
spec 10504 54 10505
spec 10499 9847 10506
spec 10494 96 10507
mp 487 10508 603
spec 3809 111 3822
mp 487 10510 603
mp 3805 10511 3830
mp 10490 10509 10512
mp 10469 10488 10513
mp 10448 10467 10514
mp 10427 10446 10515
= 6314 6328
= 10423 7186
imp 6330 10518
imp 2395 10519
= 6280 0
+ 54 6280
= 10522 11
imp 10521 10523
imp 2379 10524
all 10525
spec 2390 6314 2391
spec 10526 7047 10527
spec 10520 6328 10528
mp 7185 10529 7210
mp 10517 10530 7586
subst 10424 10425 9851 10516 10531
spec 197 6314 261
subst 10421 10422 9851 10532 10533
mp 10398 10420 10534
mp 7620 10535 8681
subst 9846 10266 9851 10397 10536
subst 9846 9851 9837 10265 10537
mp 9843 9844 10538
intro 10539
mp 9802 9841 10540
+ 9792 0
= 10542 6262
imp 10543 83
all 10544
imp 10545 83
+ 9805 0
= 10547 6279
imp 10548 83
all 10549
imp 10550 83
+ 6279 8
= 9811 10552
imp 10553 83
all 10554
imp 10555 83
imp 9776 10556
imp 10551 10557
+ 10048 0
= 10559 6497
imp 10560 83
all 10561
imp 10562 83
+ 10050 0
+ 6497 8
= 10564 10565
imp 10566 83
all 10567
imp 10568 83
imp 92 10569
imp 10563 10570
all 10571
+ 267 266
+ 10573 228
+ 10574 0
= 10575 96
imp 10576 83
all 10577
imp 10578 83
+ 10574 20
+ 10580 0
= 10581 119
imp 10582 83
all 10583
imp 10584 83
imp 92 10585
imp 10579 10586
all 10587
all 10588
spec 128 9836 261
spec 10589 6313 10590
spec 10572 393 10591
spec 10558 0 10592
+ 6248 0
= 10594 6261
imp 10595 83
all 10596
imp 10597 83
+ 6273 0
= 10599 6278
imp 10600 83
all 10601
imp 10602 83
+ 6278 8
= 10547 10604
imp 10605 83
all 10606
imp 10607 83
imp 5456 10608
imp 10603 10609
+ 6296 0
= 10611 6496
imp 10612 83
all 10613
imp 10614 83
+ 8170 0
+ 6496 8
= 10616 10617
imp 10618 83
all 10619
imp 10620 83
imp 92 10621
imp 10615 10622
all 10623
+ 10573 0
= 10625 96
imp 10626 83
all 10627
imp 10628 83
+ 10573 20
+ 10630 0
= 10631 119
imp 10632 83
all 10633
imp 10634 83
imp 92 10635
imp 10629 10636
all 10637
all 10638
spec 128 6257 261
spec 10639 6312 10640
spec 10624 9 10641
spec 10610 20 10642
+ 6228 0
= 10644 228
imp 10645 83
all 10646
imp 10647 83
= 2488 5046
imp 10649 83
all 10650
imp 10651 83
= 237 263
imp 10653 83
all 10654
imp 10655 83
= 8794 8
imp 10657 83
all 10658
imp 10659 83
+ 263 8
= 10599 10661
imp 10662 83
all 10663
imp 10664 83
imp 10660 10665
imp 10656 10666
= 5369 266
imp 10668 83
all 10669
imp 10670 83
+ 8396 0
+ 266 8
= 10672 10673
imp 10674 83
all 10675
imp 10676 83
imp 92 10677
imp 10671 10678
all 10679
= 6202 96
imp 10681 83
all 10682
imp 10683 83
+ 267 20
+ 10685 0
= 10686 119
imp 10687 83
all 10688
imp 10689 83
imp 92 10690
imp 10684 10691
all 10692
all 10693
spec 128 111 261
spec 10694 6228 10695
spec 10680 131 10696
spec 10667 317 10697
= 111 6228
spec 6138 6228 6139
= 0 5046
refl 6228
law 10702
subst 10701 6228 111 261 10703
mp 10699 10700 10704
mp 10652 10698 10705
imp 8385 10660
spec 94 131 261
spec 10707 317 10708
mp 6238 10709 261
mp 10648 10706 10710
mp 10598 10643 10711
mp 9751 10712 261
mp 10546 10593 10713
mp 5462 10714 261
mp 9798 10541 10715
mp 9790 9791 10716
intro 10717
mp 5463 9784 10718
intro 10719
intro 10720
intro 10721
gen 10722
gen 10723
gen 10724
gen 10725
gen 10726
spec 9772 244 10727
spec 9766 206 10728
spec 9760 207 10729
spec 9747 111 10730
spec 9736 96 10731
mp 6186 10732 261
mp 264 10733 261
mp 233 10734 261
mp 257 261 10735
mp 258 9725 10736
intro 10737
mp 233 261 261
mp 235 10738 10739
mp 187 261 10740
intro 10741
mp 260 8908 10742
intro 10743
dne 10744
intro 10745
imp 259 83
imp 253 10747
mp 259 261 261
intro 10749
intro 10750
mp 10748 261 10751
intro 10752
dne 10753
mp 259 10746 10754
intro 10755
mp 253 261 261
intro 10757
intro 10758
mp 10748 261 10759
intro 10760
dne 10761
mp 253 10756 10762
intro 10763
imp 243 83
imp 236 10765
mp 243 261 261
intro 10767
intro 10768
mp 10766 261 10769
intro 10770
dne 10771
mp 243 10764 10772
intro 10773
mp 236 261 261
intro 10775
intro 10776
mp 10766 261 10777
intro 10778
dne 10779
mp 236 10774 10780
intro 10781
intro 10782
intro 10783
intro 10784
intro 10785
gen 10786
gen 10787
gen 10788
gen 10789
gen 10790
gen 10791
gen 10792
gen 10793
intro 10794
* 244 8
+ 10796 207
* 206 8
+ 10798 111
+ 10797 10799
= 10800 0
* 208 0
+ 10802 210
+ 244 206
* 10804 8
+ 207 111
+ 10805 10806
= 10807 0
+ 70 210
* 96 8
+ 10810 10806
+ 10810 0
= 10811 10812
refl 10809
law 10814
subst 10813 210 8 261 10815
+ 64 10806
= 10807 10817
refl 10803
law 10819
subst 10818 208 20 261 10820
subst 10808 10809 217 10816 10821
* 0 207
* 0 206
+ 96 111
+ 10824 10825
+ 10823 10826
= 0 10807
+ 10823 10824
+ 10829 10825
* 8 206
* 8 244
+ 10831 10832
+ 10833 0
+ 10832 0
+ 10831 10835
= 10834 10836
* 20 244
+ 10838 8
+ 10839 0
+ 10838 11
= 10840 10841
all 10842
spec 26 10823 261
spec 10843 10824 10844
spec 10837 10825 10845
+ 10829 210
+ 10833 10806
= 10848 10834
+ 0 207
= 2488 10850
spec 18 111 261
spec 10851 96 10852
refl 10847
law 10854
subst 10849 210 10825 10853 10855
+ 0 10806
= 10807 10857
= 10805 0
+ 207 206
* 10860 0
+ 206 244
* 10862 8
= 10863 0
+ 214 212
+ 10798 10796
= 10866 0
+ 10823 212
+ 10831 10796
+ 10831 0
= 10869 10870
* 244 0
* 0 244
= 10872 10873
spec 66 206 261
spec 10874 0 10875
refl 10868
law 10877
subst 10871 212 10824 10876 10878
+ 0 10796
= 10866 10880
= 212 10824
spec 66 207 261
spec 10882 0 10883
refl 10865
law 10885
subst 10881 214 10823 10884 10886
subst 10867 10868 10829 10879 10887
* 10862 0
+ 212 10872
= 10889 10890
* 8821 0
+ 10872 59
= 10892 10893
all 10894
spec 80 207 261
spec 10895 206 10896
spec 10891 0 10897
subst 10864 10865 10829 10888 10898
= 10805 64
+ 0 244
= 5369 10901
spec 18 206 261
spec 10902 207 10903
refl 10802
law 10905
subst 10900 208 10860 10904 10906
subst 10859 10861 10829 10899 10907
subst 10858 10802 10829 10908 10820
subst 10808 10847 10830 10856 10909
subst 10808 10830 10827 10846 10910
subst 10828 10803 10827 10911 10820
+ 10824 111
+ 10823 96
+ 10913 10914
+ 10832 207
+ 10831 111
+ 10916 10917
= 10918 0
+ 10823 10825
+ 10824 10920
+ 10832 10870
= 10922 10836
* 20 267
+ 10924 11
+ 10924 0
+ 8 10926
= 10925 10927
all 10928
spec 37 10824 261
spec 10929 10823 10930
spec 10923 10825 10931
+ 111 10914
+ 10824 10933
+ 207 10917
+ 10832 10935
= 10936 10835
= 10935 0
+ 10823 210
+ 10831 10806
= 10940 10870
refl 10939
law 10942
subst 10941 210 10825 10853 10943
+ 207 10870
+ 10831 2488
= 10945 10946
+ 206 11
+ 8 237
= 10948 10949
all 10950
spec 37 111 261
spec 10951 10823 10952
spec 10947 96 10953
subst 10938 10939 10920 10944 10954
refl 10934
law 10956
subst 10937 10933 10920 10955 10957
+ 10916 0
+ 10832 2488
= 10959 10960
+ 10924 8
+ 10962 0
= 10963 10925
all 10964
spec 26 10824 261
spec 10965 111 10966
spec 10961 10914 10967
subst 10919 10934 10921 10958 10968
subst 10919 10921 10827 10932 10969
+ 10913 215
+ 10916 10799
= 10972 10959
+ 0 111
= 10799 10974
refl 215
law 10976
subst 10975 214 10823 10884 10977
refl 10971
law 10979
subst 10973 215 10914 10978 10980
+ 0 10799
= 10800 10982
= 10797 10850
refl 213
law 10985
subst 10984 212 10824 10876 10986
refl 216
law 10988
subst 10983 213 10913 10987 10989
subst 10801 10971 10915 10981 10990
subst 10801 10915 10827 10970 10991
subst 10801 10827 10803 10912 10992
subst 10801 10803 217 10822 10993
intro 10994
intro 10995
gen 10996
gen 10997
gen 10998
gen 10999
gen 11000
gen 11001
gen 11002
mp 227 10795 11003
intro 11004
+ 474 8
= 0 11006
= 11006 0
spec 6 0 261
= 11006 16
refl 200
law 11011
subst 11010 199 1 2526 11012
subst 11008 5 0 11009 11013
subst 11007 200 0 11014 11012
subst 187 0 200 11015 261
intro 11016
gen 11017
gen 11018
gen 11019
mp 205 11005 11020
intro 11021
spec 18 0 261
spec 17 54 11023
= 0 251
= 251 0
s 2
s 3078
= 11028 147
refl 11027
law 11030
subst 11029 2 0 3304 11031
addS 0 1
law 11033
subst 11026 11027 147 11032 11034
refl 3826
law 11036
subst 11025 3826 147 11035 11037
subst 871 3826 196 11024 11038
gen 11039
mp 198 11022 11040
intro 11041
= 210 0
+ 8 20
+ 20 96
= 11045 28
refl 11044
law 11047
subst 11046 20 0 261 11048
+ 0 96
= 210 11050
refl 188
law 11052
subst 11051 96 8 261 11053
subst 11043 11044 11 11049 11054
intro 11055
intro 11056
gen 11057
gen 11058
gen 11059
gen 11060
mp 195 11042 11061
intro 11062
imp 158 83
spec 179 8 6246
mp 11064 11065 261
mp 166 261 11066
intro 11067
dne 11068
intro 11069
gen 11070
gen 11071
mp 185 11063 11072
intro 11073
= 0 8
imp 11075 83
spec 169 0 261
spec 168 8 11077
imp 105 83
imp 11079 343
spec 160 8 261
spec 11080 0 11081
mp 154 11082 261
mp 158 11078 11083
spec 9482 0 9483
refl 0
law 11086
subst 11075 0 8 261 11087
mp 88 11085 11088
mp 92 261 11089
intro 11090
mp 11076 11084 11091
intro 11092
gen 11093
gen 11094
mp 181 11074 11095
intro 11096
= 131 20
imp 11098 83
all 11099
imp 11100 83
spec 143 8 261
= 5452 20
imp 11103 83
all 11104
imp 11105 83
imp 92 5456
imp 11106 11107
= 5458 20
imp 11109 83
all 11110
imp 11111 83
imp 92 5462
imp 11112 11113
all 11114
spec 109 9 261
spec 11115 0 11116
spec 11108 8 11117
imp 187 83
imp 11119 5456
imp 105 11120
spec 169 8 261
spec 11121 0 11122
mp 92 11123 261
mp 162 11124 261
mp 166 11118 11125
mp 158 11126 261
mp 11101 11102 11127
intro 11128
dne 11129
intro 11130
intro 11131
gen 11132
gen 11133
mp 174 11097 11134
intro 11135
spec 152 0 261
mp 146 11137 261
= 5458 96
imp 11139 83
all 11140
imp 11141 83
spec 11140 0 261
+ 317 8
= 11144 0
= 0 117
refl 119
law 11147
subst 11146 119 20 261 11148
subst 6141 20 119 11149 6143
= 11144 112
subst 9692 8 147 261 9694
+ 54 11050
+ 96 147
+ 111 9
= 0 11155
= 11155 0
+ 96 196
+ 111 3125
= 11159 0
+ 54 97
+ 111 8
+ 54 11162
= 11163 196
= 112 10974
spec 18 96 261
spec 11165 0 11166
refl 11161
law 11168
subst 11164 97 11050 11167 11169
+ 111 196
+ 54 112
= 11171 11172
+ 207 11
+ 8 2488
= 11174 11175
all 11176
spec 37 96 261
spec 11177 54 11178
spec 11173 0 11179
subst 11160 11161 11153 11170 11180
= 11155 112
refl 11154
law 11183
subst 11182 147 196 11039 11184
subst 11157 11158 11153 11181 11185
subst 11156 11154 11153 11186 11184
+ 1178 0
+ 2138 8
= 11189 0
+ 2138 0
= 11191 11172
+ 3125 0
+ 54 11
= 11193 11194
all 11195
spec 26 54 261
spec 11196 96 11197
spec 11192 0 11198
subst 11190 11161 11153 11170 11199
= 11144 16
spec 11165 54 11166
= 0 885
s 2577
s 2483
= 11205 147
refl 11204
law 11207
subst 11206 2577 96 2579 11208
addS 96 1
law 11210
subst 9195 11204 393 11209 11211
refl 404
law 11213
subst 11203 404 393 11212 11214
subst 5634 404 1178 11202 11215
refl 5452
law 11217
subst 11201 393 1178 11216 11218
subst 11145 11188 11153 11200 11219
subst 11145 11153 11154 11187 11220
subst 11151 147 8 11152 11221
subst 11145 119 20 11150 11222
mp 11103 11143 11223
intro 11224
mp 11142 261 11225
intro 11226
gen 11227
mp 150 11138 11228
intro 11229
dne 11230
mp 11106 261 11231
intro 11232
= 96 97
subst 11075 0 1 261 11087
= 0 2577
refl 2742
law 11237
subst 11236 2742 20 2744 11238
subst 11234 1 0 11235 11239
subst 273 28 8 261 11240
mp 40 261 11241
intro 11242
dne 11243
mp 11106 261 11244
intro 11245
mp 146 11233 11246
intro 11247
dne 11248
mp 11106 261 11249
intro 11250
gen 11251
mp 91 261 11252
intro 11253
dne 11254
intro 11255
intro 11256
gen 11257
gen 11258
mp 170 11136 11259
intro 11260
= 11 130
imp 11262 83
all 11263
imp 11264 83
imp 182 11265
all 11266
imp 160 11267
all 11268
imp 86 83
= 11 1
imp 11271 83
all 11272
imp 11273 83
imp 11270 11274
all 11275
ind 160
spec 86 0 261
mp 86 261 11278
intro 11279
dne 11280
intro 11281
gen 11282
mp 11276 11277 11283
= 28 393
imp 11285 83
all 11286
imp 11287 83
= 11 317
imp 11289 83
all 11290
imp 11291 83
spec 137 0 261
spec 136 20 11293
imp 347 83
imp 11295 351
spec 11296 0 261
= 5458 9
imp 11298 83
all 11299
imp 11300 83
imp 347 11301
spec 137 20 261
spec 11302 0 11303
mp 105 11304 261
subst 5462 147 8 11152 11305
mp 11106 261 11306
intro 11307
mp 11079 11297 11308
mp 343 11294 11309
subst 11292 147 8 11152 11310
mp 11288 261 11311
intro 11312
gen 11313
mp 150 11138 11314
intro 11315
dne 11316
mp 11265 261 11317
intro 11318
= 11 393
imp 11320 83
all 11321
imp 11322 83
spec 86 9 261
subst 11323 1 0 11235 11324
mp 11265 261 11325
intro 11326
mp 146 11319 11327
intro 11328
dne 11329
intro 11330
gen 11331
intro 11332
gen 11333
mp 11269 11284 11334
mp 161 11261 11335
intro 11336
= 147 1
imp 11338 83
= 9 147
imp 11340 83
all 11341
imp 11342 83
imp 11339 11343
imp 152 11344
all 11345
imp 5167 83
= 1 147
imp 11348 83
all 11349
imp 11350 83
imp 11347 11351
ind 152
mp 5167 261 5173
intro 11354
dne 11355
intro 11356
mp 11352 11353 11357
= 147 147
spec 11341 0 261
refl 147
law 11361
mp 11359 11360 11362
intro 11363
intro 11364
intro 11365
gen 11366
mp 11346 11358 11367
mp 153 11337 11368
intro 11369
nz 0
law 11371
+ 8 147
= 11373 3078
+ 0 9
= 11375 2
= 9 1
imp 11376 11377
+ 0 130
= 11379 16
= 130 8
imp 11380 11381
all 11382
spec 49 147 261
spec 11383 1 11384
spec 11378 8 11385
+ 20 9
= 11387 0
= 0 2742
refl 3078
law 11390
subst 11389 3078 8 3080 11391
subst 4783 8 3078 11392 261
+ 54 16
+ 2385 8
= 11395 0
+ 54 21
= 11397 196
= 28 45
spec 18 8 261
spec 11399 0 11400
refl 11194
law 11402
subst 11398 11 16 11401 11403
+ 2385 0
+ 54 28
= 11405 11406
spec 11196 8 11197
spec 11407 0 11408
subst 11396 11194 11394 11404 11409
= 363 16
spec 11399 54 11400
s 2742
= 11413 147
refl 11028
law 11415
subst 11414 3078 8 3080 11416
addS 8 1
law 11418
subst 1212 11028 9 11417 11419
subst 6152 251 9 11420 6154
subst 877 251 3125 11412 11421
subst 11411 9 3125 11422 5429
subst 4783 11193 11394 11410 11423
subst 5427 10 11394 11424 5429
+ 8 196
+ 20 3125
= 11427 0
+ 20 196
= 11429 11406
+ 96 11
+ 8 97
= 11431 11432
all 11433
spec 37 8 261
spec 11434 54 11435
spec 11430 0 11436
subst 11428 11194 11394 11404 11437
= 11387 28
refl 11373
law 11440
subst 11439 147 196 11039 11441
subst 11388 11426 11394 11438 11442
subst 11388 11394 10 11425 11443
subst 11388 10 3078 11393 11444
mp 11374 11386 11445
mp 11338 11372 11446
mp 83 261 11447
intro 11448
gen 11449
mp 141 261 11450
intro 11451
dne 11452
intro 11453
gen 11454
mp 144 11370 11455
intro 11456
= 5452 130
imp 11458 83
all 11459
imp 11460 83
spec 11459 0 261
= 6228 147
= 0 119
refl 28
law 11465
subst 11464 28 8 261 11466
subst 9692 8 28 11467 9694
+ 54 45
s 28
s 119
= 0 11471
= 11471 0
+ 45 54
+ 8 96
+ 11475 54
= 11476 0
+ 0 2385
= 11426 11194
spec 37 0 261
spec 36 54 11480
spec 11479 20 11481
+ 0 234
+ 8 404
= 11484 11
= 97 11050
spec 18 20 261
spec 11486 54 11487
refl 11483
law 11489
subst 11485 234 2385 11488 11490
+ 11475 0
= 11492 11432
spec 26 0 261
spec 25 20 11494
spec 11493 54 11495
subst 11477 11483 11478 11491 11496
subst 11477 11478 11469 11482 11497
s 45
= 0 11476
+ 45 1
s 11501
+ 11475 1
s 11503
= 11504 147
add0 45
law 11506
refl 11502
law 11508
subst 11505 11501 45 11507 11509
addS 45 1
law 11511
subst 11477 11502 11499 11510 11512
refl 11474
law 11514
subst 11500 11474 11499 11513 11515
= 11471 147
spec 11486 0 11487
refl 11470
law 11519
subst 11517 28 45 11518 11520
subst 11473 11499 11474 11516 11521
subst 11473 11474 11469 11498 11522
subst 11472 11470 11469 11523 11520
+ 1178 8
= 11525 0
+ 54 119
= 11527 196
refl 11406
law 11529
subst 11528 28 45 11518 11530
= 11188 11161
spec 11196 20 11197
spec 11532 0 11533
subst 11526 11406 11469 11531 11534
= 6228 16
= 11204 147
refl 11413
law 11538
subst 11537 2742 20 2744 11539
addS 20 1
law 11541
subst 1218 11413 130 11540 11542
subst 9684 234 130 11543 9686
subst 5630 234 2385 11488 11544
subst 11536 130 2385 11545 8863
subst 8385 11405 11469 11535 11546
subst 8385 11469 11470 11524 11547
subst 11463 28 8 11468 11548
mp 132 11462 11549
intro 11550
mp 11461 261 11551
intro 11552
gen 11553
mp 91 261 11554
intro 11555
dne 11556
intro 11557
gen 11558
gen 11559
mp 138 11457 11560
intro 11561
+ 207 96
+ 11563 0
= 11564 117
imp 11565 83
all 11566
imp 11567 83
+ 206 111
+ 11569 0
= 11570 11563
imp 11571 83
all 11572
imp 11573 83
+ 11563 11
= 11575 117
spec 11572 11 261
+ 11569 21
= 11578 11050
+ 207 8
= 0 207
+ 206 20
= 0 11582
refl 11580
law 11584
subst 11583 11580 111 261 11585
refl 111
law 11587
subst 11581 111 11580 11586 11588
+ 11582 0
= 11578 11590
= 0 11162
refl 97
law 11593
subst 11592 97 20 261 11594
subst 6141 20 97 11595 6143
= 11578 0
+ 96 207
+ 8 11598
+ 0 11599
+ 11580 97
+ 11582 11162
= 0 11602
= 11602 0
+ 8 207
+ 11605 11050
+ 20 206
+ 8 111
+ 11607 11608
= 11609 0
+ 0 11598
+ 8 11611
spec 11434 0 11435
spec 35 11598 11613
+ 207 11050
+ 8 11615
+ 206 11608
+ 20 11617
= 11618 28
= 11617 0
+ 0 11563
+ 8 11569
= 11622 11
+ 0 206
= 237 11624
spec 18 207 261
spec 11625 96 11626
refl 11621
law 11628
subst 11623 11563 11598 11627 11629
+ 244 11
+ 8 5369
= 11631 11632
all 11633
spec 37 207 261
spec 11634 0 11635
spec 10950 96 11636
subst 11620 11621 11611 11630 11637
refl 11616
law 11639
subst 11619 11615 11611 11638 11640
+ 11607 0
+ 20 237
= 11642 11643
+ 119 0
= 11645 11431
all 11646
spec 26 8 261
spec 11647 207 11648
spec 11644 11050 11649
subst 11610 11616 11612 11641 11650
subst 11610 11612 11600 11614 11651
+ 11605 97
+ 11607 11162
= 11654 11642
refl 11653
law 11656
subst 11655 97 11050 11167 11657
+ 0 11162
= 11602 11659
spec 11625 8 11626
refl 11601
law 11662
subst 11660 11580 11605 11661 11663
subst 11604 11653 11606 11658 11664
subst 11604 11606 11600 11652 11665
subst 11603 11601 11600 11666 11663
+ 11598 16
+ 111 206
+ 11669 11044
= 11670 0
+ 0 11605
+ 96 11672
+ 8 11607
+ 111 11674
= 11675 0
+ 96 11605
+ 0 11677
+ 111 11607
+ 8 11679
= 11680 11
+ 111 28
+ 20 112
= 11682 11683
spec 11177 8 11178
spec 11684 207 11685
refl 11678
law 11687
subst 11681 11677 11599 11686 11688
+ 111 11
+ 8 112
= 11690 11691
spec 11177 0 11178
spec 11692 11605 11693
subst 11676 11678 11600 11689 11694
+ 207 16
+ 96 11696
+ 206 11044
+ 111 11698
= 11699 112
= 11698 0
+ 0 11580
+ 8 11582
= 11703 11
refl 11702
law 11705
subst 11704 11580 11605 11661 11706
spec 10950 8 11636
subst 11701 11702 11672 11707 11708
refl 11697
law 11710
subst 11700 11696 11672 11709 11711
+ 11669 0
+ 111 237
= 11713 11714
+ 11580 0
= 11716 11174
all 11717
spec 26 96 261
spec 11718 207 11719
spec 11715 16 11720
subst 11671 11697 11673 11712 11721
subst 11671 11673 11600 11695 11722
+ 11598 11
+ 11669 21
= 11725 11713
refl 11724
law 11727
subst 11726 11 16 11401 11728
+ 0 21
= 11578 11730
refl 11575
law 11732
subst 11731 11563 11598 11627 11733
subst 11597 11724 11668 11729 11734
subst 11597 11668 11600 11723 11735
subst 11597 11600 11601 11667 11736
subst 11591 97 20 11596 11737
subst 11579 11580 111 11589 11738
mp 11576 11577 11739
intro 11740
mp 11574 261 11741
intro 11742
gen 11743
mp 100 261 11744
intro 11745
dne 11746
mp 11568 261 11747
intro 11748
gen 11749
mp 115 261 11750
intro 11751
dne 11752
intro 11753
intro 11754
gen 11755
gen 11756
gen 11757
gen 11758
mp 129 11562 11759
intro 11760
= 11690 20
spec 6001 11 261
+ 207 21
= 11764 0
= 11764 16
= 0 111
= 0 9327
refl 11162
law 11769
subst 11768 11162 96 261 11770
refl 96
law 11772
subst 11767 96 11162 11771 11773
+ 0 11608
+ 11162 0
+ 9327 8
= 0 11777
= 11777 0
+ 11608 0
+ 20 207
+ 11781 8
= 11782 0
+ 8 10974
spec 35 111 11613
+ 20 11580
= 11786 28
spec 10851 0 10852
refl 11691
law 11789
subst 11787 112 10974 11788 11790
+ 11781 0
+ 20 2488
= 11792 11793
spec 11647 111 11648
spec 11794 0 11795
subst 11783 11691 11784 11791 11796
subst 11783 11784 11775 11785 11797
= 11777 16
spec 10851 8 10852
refl 11776
law 11801
subst 11799 11162 11608 11800 11802
subst 11779 11780 11775 11798 11803
subst 11778 11776 11775 11804 11802
+ 111 16
+ 207 11044
= 11807 0
+ 8 9327
= 11809 11
refl 11659
law 11811
subst 11810 11162 11608 11800 11812
spec 10951 0 10952
spec 11176 8 11814
subst 11808 11659 11775 11813 11815
= 11764 2488
refl 11690
law 11818
subst 11817 11 16 11401 11819
subst 11765 11806 11775 11816 11820
subst 11765 11775 11776 11805 11821
subst 11766 11162 96 11774 11822
subst 11765 97 20 11596 11823
mp 11762 11763 11824
intro 11825
mp 6003 261 11826
intro 11827
gen 11828
mp 100 261 11829
intro 11830
dne 11831
mp 9645 261 11832
intro 11833
gen 11834
mp 100 261 11835
intro 11836
dne 11837
intro 11838
intro 11839
gen 11840
gen 11841
gen 11842
mp 110 11761 11843
intro 11844
= 3078 0
spec 90 1 261
= 2742 0
subst 11848 8 0 261 3080
mp 11846 11847 11849
intro 11850
intro 11851
gen 11852
gen 11853
mp 95 11845 11854
intro 11855
spec 84 0 261
mp 6 11857 11009
intro 11858
gen 11859
mp 87 11856 11860
intro 11861
* 188 8
= 11863 0
* 0 21
* 8 188
= 11866 0
* 0 20
+ 11868 64
* 8 96
* 8 20
+ 11870 11871
= 11872 0
+ 70 64
+ 10810 11871
= 11875 10812
spec 66 0 261
spec 65 8 11877
refl 11874
law 11879
subst 11876 64 59 11878 11880
+ 0 11871
= 11872 11882
spec 65 20 11877
refl 11869
law 11885
subst 11883 11868 70 11884 11886
subst 11873 11874 77 11881 11887
* 8 97
+ 11870 59
= 11889 11890
spec 74 0 261
spec 73 20 11892
spec 11891 8 11893
subst 11867 11869 77 11888 11894
* 188 0
* 0 188
= 11896 11897
spec 66 21 261
spec 11898 0 11899
subst 11864 11865 77 11895 11900
gen 11901
gen 11902
gen 11903
mp 81 11862 11904
intro 11905
* 20 11373
* 20 147
+ 69 11908
= 11907 11909
imp 72 11910
all 11911
* 8 2
* 8 1
+ 59 11914
= 11913 11915
ind 72
* 20 3078
= 11918 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 11922 11923
* 20 1
= 0 11925
mul0 8
law 11927
refl 11914
law 11929
subst 11926 11914 1 11928 11930
refl 11921
law 11932
subst 11924 1 11914 11931 11933
= 0 11922
add0 59
law 11936
subst 11935 11921 59 11937 11933
subst 11920 11921 11915 11934 11938
= 11918 70
refl 11913
law 11941
subst 11940 2 0 3304 11942
subst 11919 59 11915 11939 11943
mp 11916 11917 11944
* 96 11387
= 11946 0
* 20 12
s 21
* 96 11949
= 11950 0
+ 68 20
* 96 21
+ 11953 96
= 11954 0
+ 71 20
* 96 20
+ 11957 10810
+ 11958 96
= 11959 0
+ 70 20
+ 69 11961
+ 10810 96
+ 11957 11963
+ 11957 0
= 11964 11965
* 96 9
= 0 11967
mulS 20 0
law 11969
refl 11908
law 11971
subst 11968 11908 11961 11970 11972
refl 11962
law 11974
subst 11966 11961 11908 11973 11975
+ 11958 0
+ 11957 10812
= 11977 11978
* 111 96
+ 11980 8
+ 11981 0
+ 11980 11
= 11982 11983
all 11984
spec 26 69 261
spec 11985 70 11986
spec 11979 20 11987
subst 11960 11962 11909 11976 11988
= 11954 11050
refl 11952
law 11991
subst 11990 68 71 261 11992
subst 11955 11956 11909 11989 11993
mulS 20 11
law 11995
subst 11951 11952 11909 11994 11996
* 96 0
= 11946 11998
addS 8 0
law 12000
refl 11907
law 12002
subst 11999 11373 12 12001 12003
subst 11947 11948 11909 11997 12004
intro 12005
gen 12006
mp 11912 11945 12007
gen 12008
gen 12009
mp 75 11906 12010
intro 12011
* 8 147
* 147 8
= 12013 12014
imp 65 12015
all 12016
* 0 1
= 12018 51
ind 65
= 11914 0
= 0 473
refl 51
law 12023
subst 12022 51 1 2548 12024
mul0 0
law 12026
subst 12021 1 51 12025 12027
mp 12019 12020 12028
* 20 9
= 12030 0
+ 59 8
+ 69 20
= 12033 0
+ 64 8
* 9 20
= 0 12036
spec 62 0 261
spec 61 8 12038
refl 12014
law 12040
subst 12037 12014 12035 12039 12041
= 12033 45
refl 12032
law 12044
subst 12043 59 64 261 12045
subst 12034 12035 12014 12042 12046
mulS 8 0
law 12048
subst 12031 12032 12014 12047 12049
intro 12050
gen 12051
mp 12017 12029 12052
gen 12053
mp 67 12012 12054
intro 12055
* 9 147
+ 12013 147
= 12057 12058
imp 61 12059
all 12060
* 147 1
+ 12018 1
= 12062 12063
ind 61
* 9 1
= 12066 0
+ 11914 1
= 0 12068
add0 12018
law 12070
refl 12063
law 12072
subst 12069 12063 12018 12071 12073
= 0 11914
refl 12018
law 12076
subst 12075 12018 1 12027 12077
subst 3609 12018 12063 12074 12078
mul0 147
law 12080
subst 12067 1 12063 12079 12081
mp 12064 12065 12082
* 130 9
= 12084 0
+ 58 9
* 130 8
+ 12087 130
= 12088 0
+ 60 9
+ 69 8
+ 12091 130
= 12092 0
+ 60 8
s 12094
+ 12091 20
s 12096
= 12097 0
+ 12032 0
s 12099
+ 12033 8
s 12101
= 12102 0
+ 12032 147
+ 12033 9
= 12105 11375
= 0 12030
refl 12013
law 12108
subst 12107 12013 12032 12049 12109
refl 12104
law 12111
subst 12106 12032 12013 12110 12112
= 0 12105
addS 12032 0
law 12115
subst 12114 12104 12100 12116 12112
subst 12103 12104 12058 12113 12117
= 12097 147
+ 12091 0
+ 11923 8
= 12120 12121
+ 11957 8
+ 12123 0
+ 11965 8
= 12124 12125
all 12126
spec 32 59 261
spec 12127 0 12128
spec 12122 8 12129
refl 12095
law 12131
subst 12119 12094 12099 12130 12132
subst 12098 12100 12058 12118 12133
addS 60 8
law 12135
subst 12093 12095 12058 12134 12136
= 12088 11379
refl 12086
law 12139
subst 12138 58 60 261 12140
subst 12089 12090 12058 12137 12141
mulS 9 0
law 12143
subst 12085 12086 12058 12142 12144
intro 12145
gen 12146
mp 12061 12083 12147
gen 12148
mp 63 12056 12149
intro 12150
* 54 147
= 12152 147
imp 56 12153
all 12154
* 54 1
= 12156 1
ind 56
mul0 54
law 12159
mp 12157 12158 12160
* 54 9
= 12162 0
+ 452 54
= 12164 0
s 1784
+ 452 1
s 12167
= 12168 0
s 55
s 452
= 12171 147
refl 12170
law 12173
subst 12172 55 0 261 12174
= 12168 147
add0 55
law 12177
refl 12166
law 12179
subst 12176 1784 55 12178 12180
subst 12169 12170 147 12175 12181
addS 55 1
law 12183
subst 12165 12166 147 12182 12184
mulS 54 0
law 12186
subst 12163 1163 147 12185 12187
intro 12188
gen 12189
mp 12155 12161 12190
mp 57 12151 12191
intro 12192
* 1 147
= 12194 1
imp 52 12195
all 12196
* 1 1
= 12198 1
ind 52
mul0 1
law 12201
mp 12199 12200 12202
* 1 9
= 12204 0
+ 473 1
= 12206 0
add0 51
law 12208
subst 12207 51 1 261 12209
mulS 1 0
law 12211
subst 12205 1463 1 12210 12212
intro 12213
gen 12214
mp 12197 12203 12215
mp 53 12193 12216
intro 12217
= 97 28
= 96 20
imp 12219 12220
= 112 11
imp 12222 3060
all 12223
spec 43 20 261
spec 12224 8 12225
spec 12221 0 12226
= 119 0
= 11475 0
spec 17 8 11023
subst 12229 16 11 12230 261
subst 12228 45 11 12231 11518
mp 39 12227 12232
intro 12233
gen 12234
gen 12235
gen 12236
mp 50 12218 12237
intro 12238
+ 20 147
= 12240 11373
imp 12241 40
imp 41 12242
all 12243
= 3078 2
imp 12245 88
ind 41
subst 11848 2 0 3304 261
subst 187 3078 0 12248 11392
intro 12249
mp 12246 12247 12250
= 11470 12
inj 28 11
law 12253
+ 96 9
= 12255 0
subst 12256 11373 12 12001 261
= 0 12255
addS 20 0
law 12259
refl 12240
law 12261
subst 12258 12240 11470 12260 12262
subst 11473 12240 12 12257 12263
mp 12252 12254 12264
mp 39 261 12265
intro 12266
intro 12267
gen 12268
mp 12244 12251 12269
gen 12270
gen 12271
mp 44 12239 12272
intro 12273
+ 96 21
= 12275 0
+ 188 8
= 12277 0
+ 11044 0
+ 11045 0
+ 20 97
= 12280 12281
spec 11647 20 11648
spec 12282 0 12283
= 12277 16
spec 11486 8 11487
refl 22
law 12287
subst 12285 21 11044 12286 12288
subst 12278 12279 34 12284 12289
= 0 12277
+ 188 0
+ 96 28
= 12292 12293
= 11776 11690
all 12295
spec 26 20 261
spec 12296 8 12297
spec 12294 0 12298
subst 12291 22 23 12299 12288
subst 12276 22 34 12290 12300
gen 12301
gen 12302
gen 12303
mp 38 12274 12304
intro 12305
+ 20 16
+ 119 20
= 0 12308
spec 12296 0 12297
spec 11646 8 12310
refl 29
law 12312
subst 12309 29 12307 12311 12313
= 12275 97
refl 23
law 12316
subst 12315 11 16 11401 12317
subst 12276 12307 29 12314 12318
subst 12278 23 29 12319 12299
gen 12320
gen 12321
gen 12322
mp 33 12306 12323
intro 12324
+ 21 147
+ 20 11373
= 12326 12327
imp 24 12328
all 12329
+ 11 1
+ 8 2
= 12331 12332
ind 24
+ 21 1
= 12335 0
= 21 28
= 0 3078
refl 2
law 12339
subst 12338 2 0 3304 12340
refl 11
law 12342
subst 12337 0 2 12341 12343
add0 11
law 12345
subst 12336 11 12332 12344 12346
mp 12333 12334 12347
+ 188 9
= 12349 0
s 22
s 12277
= 12352 0
s 23
s 12275
= 12355 0
+ 20 12
+ 96 11949
= 12358 97
= 0 11387
subst 12360 11373 12 12001 11441
refl 12357
law 12362
subst 12359 12 11373 12361 12363
= 0 12358
addS 20 11
law 12366
subst 12365 12357 12354 12367 12363
subst 12356 12357 12327 12364 12368
= 12352 147
refl 12351
law 12371
subst 12370 22 23 261 12372
subst 12353 12354 12327 12369 12373
addS 21 0
law 12375
subst 12350 12351 12327 12374 12376
intro 12377
gen 12378
mp 12330 12348 12379
gen 12380
gen 12381
mp 27 12325 12382
intro 12383
+ 147 8
= 11373 12385
imp 17 12386
all 12387
= 2 5
ind 17
= 0 3072
refl 5
law 12392
subst 12391 5 0 11009 12393
subst 11846 0 5 12394 3304
mp 12389 12390 12395
= 11949 0
s 16
+ 9 20
= 0 12399
spec 14 0 261
spec 13 8 12401
refl 12385
law 12403
subst 12400 12385 12398 12402 12404
= 11949 147
refl 12
law 12407
subst 12406 11 16 261 12408
subst 12397 12398 12385 12405 12409
subst 11388 12 12385 12410 12001
intro 12411
gen 12412
mp 12388 12396 12413
gen 12414
mp 19 12384 12415
intro 12416
+ 9 147
s 11373
= 12418 12419
imp 13 12420
all 12421
+ 147 1
= 12423 11027
ind 13
+ 9 1
= 12426 0
subst 11340 0 2 12341 11362
add0 147
law 12429
subst 12427 147 11027 12428 12430
mp 12424 12425 12431
+ 130 9
= 12433 0
s 10
s 363
= 12436 0
s 12
s 11949
= 12439 147
refl 12438
law 12441
subst 12440 12 11373 12361 12442
= 12436 147
refl 12435
law 12445
subst 12444 10 12 261 12446
subst 12437 12438 12419 12443 12447
addS 9 0
law 12449
subst 12434 12435 12419 12448 12450
intro 12451
gen 12452
mp 12422 12432 12453
gen 12454
mp 15 12417 12455
intro 12456
+ 1 147
= 12458 147
imp 6 12459
all 12460
ind 6
mp 911 12462 2492
+ 1 9
= 12464 0
s 5
s 3072
= 12467 147
refl 12466
law 12469
subst 12468 5 0 261 12470
addS 1 0
law 12472
subst 12465 12466 147 12471 12473
intro 12474
gen 12475
mp 12461 12463 12476
mp 7 12457 12477
intro 12478
gen 3304
mp 4 12479 12480"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = n0) → ((((Nat.succ n2) + n4) = (Nat.succ n0)) → ((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → ((n5 + (Nat.succ 0)) = n2)) → ((((∀ n8 : Nat, (((n2 + n8) = n3) → False)) → False) → (n5 = n2)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n4) → False)) → False) → ((n6 + (Nat.succ 0)) = n4)) → ((((∀ n8 : Nat, (((n4 + n8) = n1) → False)) → False) → (n6 = n4)) → False)) → False) → ((((Nat.succ n6) + n7) = n0) → (n5 = n7)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = n0) → ((((Nat.succ n2) + n4) = (Nat.succ n0)) → ((((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → ((n5 + (Nat.succ 0)) = n2)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n3)) → (n5 = n2))) → ((((∃ n8 : Nat, (((Nat.succ n1) + n8) = n4)) → ((n6 + (Nat.succ 0)) = n4)) ∧ ((∃ n8 : Nat, ((n4 + n8) = n1)) → (n6 = n4))) → ((((Nat.succ n6) + n7) = n0) → (n5 = n7)))))))))))))) :=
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
