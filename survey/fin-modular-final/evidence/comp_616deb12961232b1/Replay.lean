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
s 4
= 3 5
v n5
s 7
v n3
+ 8 9
= 10 4
v n0
+ 1 12
= 13 4
bot
imp 14 15
all 16
imp 17 15
v n2
= 19 7
imp 18 20
+ 4 12
= 22 0
imp 23 15
all 24
imp 25 15
= 19 8
imp 26 27
imp 28 15
imp 21 29
imp 30 15
s 19
v n1
+ 32 33
= 34 5
s 2
+ 36 12
= 37 7
imp 38 15
all 39
imp 40 15
= 12 9
imp 41 42
+ 7 12
= 44 2
imp 45 15
all 46
imp 47 15
s 9
= 12 49
imp 48 50
imp 51 15
imp 43 52
imp 53 15
= 33 12
imp 54 55
imp 35 56
imp 31 57
imp 11 58
imp 6 59
all 60
all 61
all 62
all 63
all 64
all 65
all 66
all 67"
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
s 206
+ 228 0
v n7
= 229 230
imp 231 83
all 232
imp 233 83
= 20 207
imp 234 235
+ 230 0
= 237 206
imp 238 83
all 239
imp 240 83
s 207
= 20 242
imp 241 243
s 111
+ 245 0
= 246 207
imp 247 83
all 248
imp 249 83
= 0 96
imp 250 251
+ 207 0
= 253 111
imp 254 83
all 255
imp 256 83
s 96
= 0 258
imp 257 259
imp 234 83
hyp
+ 130 8
s 230
= 263 264
+ 242 96
= 266 230
+ 228 111
v n8
= 268 269
+ 258 20
s 269
= 271 272
= 96 228
= 0 111
imp 275 187
imp 274 276
imp 273 277
imp 270 278
+ 264 207
v n9
= 280 281
+ 245 8
s 281
= 283 284
= 111 264
= 0 207
imp 287 88
imp 286 288
imp 285 289
imp 282 290
all 291
+ 272 206
v n10
= 293 294
s 294
= 263 296
= 20 272
= 0 206
imp 299 88
imp 298 300
imp 297 301
imp 295 302
all 303
all 304
+ 284 96
v n11
= 306 307
s 307
= 263 309
= 20 284
imp 251 88
imp 311 312
imp 310 313
imp 308 314
all 315
all 316
all 317
+ 245 96
v n12
= 319 320
s 320
= 263 322
= 20 245
imp 324 312
imp 323 325
imp 321 326
all 327
all 328
all 329
all 330
= 319 207
= 263 242
imp 333 325
imp 332 334
all 335
all 336
all 337
all 338
all 339
= 11 96
imp 341 83
all 342
imp 343 83
imp 344 187
imp 105 345
spec 173 8 262
spec 346 0 347
imp 178 83
spec 184 0 262
spec 183 8 350
+ 242 111
+ 352 228
+ 353 96
+ 354 8
+ 355 20
s 356
+ 357 0
= 358 356
imp 359 83
all 360
imp 361 83
+ 319 242
+ 363 20
+ 364 0
+ 365 8
spec 143 366 262
+ 206 271
+ 368 242
+ 369 111
+ 370 9
+ 371 0
= 372 356
imp 373 83
all 374
imp 375 83
= 358 371
imp 377 83
all 378
imp 379 83
+ 228 207
+ 381 264
+ 382 111
+ 383 20
+ 384 96
s 385
+ 386 0
+ 230 319
+ 388 228
+ 389 207
+ 390 130
= 387 391
imp 392 83
all 393
imp 394 83
+ 391 0
= 396 8
imp 397 83
all 398
imp 399 83
= 387 8
imp 401 83
all 402
imp 403 83
imp 400 404
imp 395 405
+ 264 206
+ 407 272
+ 408 207
+ 409 96
+ 410 111
s 411
+ 412 0
= 413 20
imp 414 83
all 415
imp 416 83
= 413 8
imp 418 83
all 419
imp 420 83
imp 92 421
imp 417 422
all 423
+ 207 263
+ 425 245
+ 426 96
+ 427 147
s 366
spec 109 429 262
spec 424 428 430
spec 406 366 431
+ 429 1
= 433 428
spec 378 1 262
+ 357 1
= 436 0
* 54 8
* 54 20
* 54 96
* 54 111
* 54 207
s 54
s 443
+ 442 444
+ 441 445
+ 440 446
+ 439 447
+ 438 448
+ 55 449
= 0 371
= 371 0
+ 442 443
+ 441 453
+ 440 454
+ 439 455
+ 438 456
+ 51 457
* 1 8
* 1 96
* 1 111
* 1 207
+ 462 54
+ 461 463
+ 460 464
+ 199 465
+ 459 466
+ 55 467
+ 458 468
+ 457 467
= 470 449
+ 1 54
= 472 54
* 54 206
+ 474 443
+ 442 475
+ 441 476
+ 440 477
+ 439 478
* 1 206
+ 480 54
+ 462 481
+ 461 482
+ 460 483
+ 199 484
+ 479 485
+ 474 444
+ 442 487
+ 441 488
+ 440 489
+ 439 490
= 486 491
+ 51 479
+ 55 485
+ 493 494
+ 55 491
= 495 496
imp 492 497
imp 473 498
* 54 230
+ 500 443
+ 474 501
+ 442 502
+ 441 503
+ 440 504
* 1 230
+ 506 54
+ 480 507
+ 462 508
+ 461 509
+ 460 510
+ 505 511
= 512 8
+ 51 505
+ 55 511
+ 514 515
+ 55 8
= 516 517
imp 513 518
imp 473 519
all 520
= 472 20
* 54 269
+ 523 443
+ 500 524
+ 474 525
+ 442 526
+ 441 527
* 1 269
+ 529 54
+ 506 530
+ 480 531
+ 462 532
+ 461 533
+ 528 534
= 535 8
+ 51 528
+ 55 534
+ 537 538
= 539 217
imp 536 540
imp 522 541
all 542
all 543
* 54 281
+ 545 443
+ 523 546
+ 500 547
+ 474 548
+ 442 549
+ 550 96
= 551 8
+ 51 550
+ 55 96
+ 553 554
= 555 217
imp 552 556
imp 522 557
all 558
all 559
all 560
+ 51 111
+ 562 554
= 563 217
imp 211 564
imp 522 565
all 566
all 567
all 568
all 569
+ 1 207
= 571 20
+ 562 215
= 573 217
imp 211 574
imp 572 575
all 576
all 577
all 578
all 579
all 580
spec 226 1 262
spec 581 54 582
spec 570 457 583
spec 561 467 584
spec 544 54 585
spec 521 449 586
spec 499 0 587
spec 6 54 262
mp 473 588 589
+ 456 466
= 591 448
+ 54 1
= 593 54
+ 478 484
= 595 490
+ 55 478
+ 51 484
+ 597 598
+ 55 490
= 599 600
imp 596 601
imp 594 602
+ 504 510
= 604 8
+ 55 504
+ 51 510
+ 606 607
= 608 517
imp 605 609
imp 594 610
all 611
= 593 20
+ 527 533
= 614 8
+ 55 527
+ 51 533
+ 616 617
= 618 217
imp 615 619
imp 613 620
all 621
all 622
+ 549 96
= 624 8
+ 55 549
+ 51 96
+ 626 627
= 628 217
imp 625 629
imp 613 630
all 631
all 632
all 633
+ 55 111
+ 635 627
= 636 217
imp 211 637
imp 613 638
all 639
all 640
all 641
all 642
+ 54 207
= 644 20
+ 635 215
= 646 217
imp 211 647
imp 645 648
all 649
all 650
all 651
all 652
all 653
spec 226 54 262
spec 654 1 655
spec 643 456 656
spec 634 466 657
spec 623 54 658
spec 612 448 659
spec 603 8 660
spec 3 54 262
mp 594 661 662
+ 455 465
= 664 447
+ 477 483
= 666 489
+ 55 477
+ 51 483
+ 668 669
+ 55 489
= 670 671
imp 667 672
imp 594 673
+ 503 509
= 675 8
+ 55 503
+ 51 509
+ 677 678
= 679 517
imp 676 680
imp 594 681
all 682
+ 526 532
= 684 8
+ 55 526
+ 51 532
+ 686 687
= 688 217
imp 685 689
imp 613 690
all 691
all 692
+ 548 96
= 694 8
+ 55 548
+ 696 627
= 697 217
imp 695 698
imp 613 699
all 700
all 701
all 702
spec 643 455 656
spec 703 465 704
spec 693 54 705
spec 683 447 706
spec 674 20 707
mp 594 708 662
+ 454 464
= 710 446
+ 476 482
= 712 488
+ 55 476
+ 51 482
+ 714 715
+ 55 488
= 716 717
imp 713 718
imp 594 719
+ 502 508
= 721 8
+ 55 502
+ 51 508
+ 723 724
= 725 517
imp 722 726
imp 594 727
all 728
+ 525 531
= 730 8
+ 55 525
+ 51 531
+ 732 733
= 734 217
imp 731 735
imp 613 736
all 737
all 738
+ 547 96
= 740 8
+ 55 547
+ 742 627
= 743 217
imp 741 744
imp 613 745
all 746
all 747
all 748
spec 643 454 656
spec 749 464 750
spec 739 54 751
spec 729 446 752
spec 720 96 753
mp 594 754 662
+ 453 463
= 756 445
+ 475 481
= 758 487
+ 55 475
+ 51 481
+ 760 761
+ 55 487
= 762 763
imp 759 764
imp 594 765
+ 501 507
= 767 8
+ 55 501
+ 51 507
+ 769 770
= 771 517
imp 768 772
imp 594 773
all 774
+ 524 530
= 776 8
+ 55 524
+ 51 530
+ 778 779
= 780 217
imp 777 781
imp 613 782
all 783
all 784
+ 546 96
= 786 8
+ 55 546
+ 788 627
= 789 217
imp 787 790
imp 613 791
all 792
all 793
all 794
spec 643 453 656
spec 795 463 796
spec 785 54 797
spec 775 445 798
spec 766 111 799
mp 594 800 662
+ 443 54
= 802 444
+ 55 443
+ 51 54
+ 804 805
+ 55 444
= 806 807
imp 803 808
imp 594 809
= 802 8
= 806 517
imp 811 812
imp 594 813
all 814
= 806 217
imp 811 816
imp 613 817
all 818
all 819
+ 443 96
= 821 8
+ 804 627
= 823 217
imp 822 824
imp 613 825
all 826
all 827
all 828
spec 643 443 656
spec 829 54 830
spec 820 54 831
spec 815 444 832
spec 810 207 833
mp 594 834 662
= 802 0
+ 443 1
s 837
= 838 147
spec 3 443 262
refl 838
law 841
subst 839 837 443 840 842
addS 443 1
law 844
subst 836 838 444 843 845
mp 803 835 846
mp 757 801 847
mp 711 755 848
mp 665 709 849
mp 592 663 850
mp 471 590 851
= 147 468
= 427 458
+ 459 479
= 370 855
= 9 0
+ 855 0
= 371 858
imp 857 859
imp 856 860
= 390 8
= 130 0
= 391 11
imp 863 864
imp 862 865
all 866
+ 269 352
+ 868 264
+ 869 206
= 870 8
+ 870 20
= 872 11
imp 187 873
imp 871 874
all 875
all 876
spec 194 427 262
spec 877 147 878
spec 867 458 879
spec 861 468 880
= 370 0
+ 460 454
+ 439 883
+ 438 884
+ 51 885
+ 462 1
+ 461 887
+ 440 888
+ 199 889
+ 459 890
+ 51 891
+ 886 892
+ 885 891
= 894 457
+ 1 1
= 896 1
+ 461 476
+ 440 898
+ 439 899
+ 480 1
+ 462 901
+ 441 902
+ 460 903
+ 199 904
+ 900 905
= 906 479
+ 51 900
+ 51 905
+ 908 909
= 910 493
imp 907 911
imp 897 912
+ 462 502
+ 441 914
+ 440 915
+ 506 1
+ 480 917
+ 442 918
+ 461 919
+ 460 920
+ 916 921
= 922 8
+ 51 916
+ 51 921
+ 924 925
+ 51 8
= 926 927
imp 923 928
imp 897 929
all 930
= 896 20
+ 480 525
+ 442 933
+ 441 934
+ 529 1
+ 506 936
+ 474 937
+ 462 938
+ 461 939
+ 935 940
= 941 8
+ 51 935
+ 51 940
+ 943 944
= 945 217
imp 942 946
imp 932 947
all 948
all 949
+ 506 547
+ 474 951
+ 442 952
+ 953 96
= 954 8
+ 51 953
+ 956 627
= 957 217
imp 955 958
imp 932 959
all 960
all 961
all 962
+ 562 627
= 964 217
imp 211 965
imp 932 966
all 967
all 968
all 969
all 970
spec 581 1 582
spec 971 885 972
spec 963 891 973
spec 950 1 974
spec 931 457 975
spec 913 0 976
spec 3 1 262
mp 897 977 978
+ 884 890
= 980 456
+ 899 904
= 982 478
+ 55 899
+ 51 904
+ 984 985
= 986 597
imp 983 987
imp 594 988
+ 915 920
= 990 8
+ 55 915
+ 51 920
+ 992 993
= 994 517
imp 991 995
imp 594 996
all 997
+ 934 939
= 999 8
+ 55 934
+ 51 939
+ 1001 1002
= 1003 217
imp 1000 1004
imp 613 1005
all 1006
all 1007
+ 952 96
= 1009 8
+ 55 952
+ 1011 627
= 1012 217
imp 1010 1013
imp 613 1014
all 1015
all 1016
all 1017
spec 643 884 656
spec 1018 890 1019
spec 1008 54 1020
spec 998 456 1021
spec 989 8 1022
mp 594 1023 662
+ 883 889
= 1025 455
+ 898 903
= 1027 477
+ 55 898
+ 51 903
+ 1029 1030
= 1031 668
imp 1028 1032
imp 594 1033
+ 914 919
= 1035 8
+ 55 914
+ 51 919
+ 1037 1038
= 1039 517
imp 1036 1040
imp 594 1041
all 1042
+ 933 938
= 1044 8
+ 55 933
+ 51 938
+ 1046 1047
= 1048 217
imp 1045 1049
imp 613 1050
all 1051
all 1052
+ 951 96
= 1054 8
+ 55 951
+ 1056 627
= 1057 217
imp 1055 1058
imp 613 1059
all 1060
all 1061
all 1062
spec 643 883 656
spec 1063 889 1064
spec 1053 54 1065
spec 1043 455 1066
spec 1034 20 1067
mp 594 1068 662
+ 454 888
= 1070 454
+ 476 902
= 1072 476
+ 51 476
+ 55 902
+ 1074 1075
= 1076 714
imp 1073 1077
imp 473 1078
+ 502 918
= 1080 8
+ 51 502
+ 55 918
+ 1082 1083
= 1084 517
imp 1081 1085
imp 473 1086
all 1087
+ 525 937
= 1089 8
+ 51 525
+ 55 937
+ 1091 1092
= 1093 217
imp 1090 1094
imp 522 1095
all 1096
all 1097
+ 51 547
+ 1099 554
= 1100 217
imp 741 1101
imp 522 1102
all 1103
all 1104
all 1105
spec 570 454 583
spec 1106 888 1107
spec 1098 54 1108
spec 1088 454 1109
spec 1079 96 1110
mp 473 1111 589
+ 453 887
= 1113 453
+ 475 901
= 1115 475
+ 51 901
+ 760 1117
= 1118 760
imp 1116 1119
imp 594 1120
+ 501 917
= 1122 8
+ 51 917
+ 769 1124
= 1125 517
imp 1123 1126
imp 594 1127
all 1128
+ 524 936
= 1130 8
+ 51 936
+ 778 1132
= 1133 217
imp 1131 1134
imp 613 1135
all 1136
all 1137
spec 795 887 796
spec 1138 54 1139
spec 1129 453 1140
spec 1121 111 1141
mp 594 1142 662
= 837 443
+ 51 1
+ 804 1145
= 1146 804
imp 1144 1147
imp 594 1148
= 837 8
= 1146 517
imp 1150 1151
imp 594 1152
all 1153
= 1146 217
imp 1150 1155
imp 613 1156
all 1157
all 1158
spec 829 1 830
spec 1159 54 1160
spec 1154 443 1161
spec 1149 207 1162
mp 594 1163 662
mp 1144 1164 840
mp 1114 1143 1165
mp 1071 1112 1166
mp 1026 1069 1167
mp 981 1024 1168
mp 895 979 1169
= 96 892
= 426 886
+ 459 900
= 369 1173
= 111 0
+ 1173 0
= 370 1176
imp 1175 1177
imp 1174 1178
= 389 8
= 207 0
= 390 11
imp 1181 1182
imp 1180 1183
all 1184
= 869 8
+ 869 20
= 1187 11
imp 187 1188
imp 1186 1189
all 1190
all 1191
spec 194 426 262
spec 1192 96 1193
spec 1185 886 1194
spec 1179 892 1195
= 369 0
+ 442 54
+ 461 1198
+ 460 1199
+ 439 1200
+ 438 1201
+ 51 1202
+ 441 463
+ 460 1204
+ 199 1205
+ 459 1206
+ 51 1207
+ 1203 1208
+ 1202 1207
= 1210 885
+ 474 54
+ 462 1212
+ 461 1213
+ 440 1214
+ 439 1215
+ 442 481
+ 461 1217
+ 460 1218
+ 199 1219
+ 1216 1220
= 1221 900
+ 51 1216
+ 51 1220
+ 1223 1224
= 1225 908
imp 1222 1226
imp 897 1227
+ 500 54
+ 480 1229
+ 462 1230
+ 441 1231
+ 440 1232
+ 474 507
+ 462 1234
+ 461 1235
+ 460 1236
+ 1233 1237
= 1238 8
+ 51 1233
+ 51 1237
+ 1240 1241
= 1242 927
imp 1239 1243
imp 897 1244
all 1245
+ 523 54
+ 506 1247
+ 480 1248
+ 442 1249
+ 441 1250
+ 500 530
+ 480 1252
+ 462 1253
+ 461 1254
+ 1251 1255
= 1256 8
+ 51 1251
+ 51 1255
+ 1258 1259
= 1260 217
imp 1257 1261
imp 932 1262
all 1263
all 1264
+ 545 54
+ 529 1266
+ 506 1267
+ 474 1268
+ 442 1269
+ 1270 96
= 1271 8
+ 51 1270
+ 1273 627
= 1274 217
imp 1272 1275
imp 932 1276
all 1277
all 1278
all 1279
spec 971 1202 972
spec 1280 1207 1281
spec 1265 1 1282
spec 1246 885 1283
spec 1228 0 1284
mp 897 1285 978
+ 1201 1206
= 1287 884
+ 1215 1219
= 1289 899
+ 55 1215
+ 51 1219
+ 1291 1292
= 1293 984
imp 1290 1294
imp 594 1295
+ 1232 1236
= 1297 8
+ 55 1232
+ 51 1236
+ 1299 1300
= 1301 517
imp 1298 1302
imp 594 1303
all 1304
+ 1250 1254
= 1306 8
+ 55 1250
+ 51 1254
+ 1308 1309
= 1310 217
imp 1307 1311
imp 613 1312
all 1313
all 1314
+ 1269 96
= 1316 8
+ 55 1269
+ 1318 627
= 1319 217
imp 1317 1320
imp 613 1321
all 1322
all 1323
all 1324
spec 643 1201 656
spec 1325 1206 1326
spec 1315 54 1327
spec 1305 884 1328
spec 1296 8 1329
mp 594 1330 662
+ 1200 1205
= 1332 883
+ 1214 1218
= 1334 898
+ 55 1214
+ 51 1218
+ 1336 1337
= 1338 1029
imp 1335 1339
imp 594 1340
+ 1231 1235
= 1342 8
+ 55 1231
+ 51 1235
+ 1344 1345
= 1346 517
imp 1343 1347
imp 594 1348
all 1349
+ 1249 1253
= 1351 8
+ 55 1249
+ 51 1253
+ 1353 1354
= 1355 217
imp 1352 1356
imp 613 1357
all 1358
all 1359
+ 1268 96
= 1361 8
+ 55 1268
+ 1363 627
= 1364 217
imp 1362 1365
imp 613 1366
all 1367
all 1368
all 1369
spec 643 1200 656
spec 1370 1205 1371
spec 1360 54 1372
spec 1350 883 1373
spec 1341 20 1374
mp 594 1375 662
+ 1199 1204
= 1377 454
+ 1213 1217
= 1379 476
+ 51 1213
+ 51 1217
+ 1381 1382
= 1383 1074
imp 1380 1384
imp 897 1385
+ 1230 1234
= 1387 8
+ 51 1230
+ 51 1234
+ 1389 1390
= 1391 927
imp 1388 1392
imp 897 1393
all 1394
+ 1248 1252
= 1396 8
+ 51 1248
+ 51 1252
+ 1398 1399
= 1400 217
imp 1397 1401
imp 932 1402
all 1403
all 1404
+ 1267 96
= 1406 8
+ 51 1267
+ 1408 627
= 1409 217
imp 1407 1410
imp 932 1411
all 1412
all 1413
all 1414
spec 971 1199 972
spec 1415 1204 1416
spec 1405 1 1417
spec 1395 454 1418
spec 1386 96 1419
mp 897 1420 978
+ 1198 463
= 1422 453
+ 1212 481
= 1424 475
+ 51 1212
+ 55 481
+ 1426 1427
= 1428 760
imp 1425 1429
imp 473 1430
+ 1229 507
= 1432 8
+ 51 1229
+ 55 507
+ 1434 1435
= 1436 517
imp 1433 1437
imp 473 1438
all 1439
+ 1247 530
= 1441 8
+ 51 1247
+ 55 530
+ 1443 1444
= 1445 217
imp 1442 1446
imp 522 1447
all 1448
all 1449
+ 1266 96
= 1451 8
+ 51 1266
+ 1453 554
= 1454 217
imp 1452 1455
imp 522 1456
all 1457
all 1458
all 1459
spec 570 1198 583
spec 1460 463 1461
spec 1450 54 1462
spec 1440 453 1463
spec 1431 111 1464
mp 473 1465 589
+ 54 54
= 1467 443
+ 55 54
+ 1469 805
= 1470 804
imp 1468 1471
imp 594 1472
= 1467 8
= 1470 517
imp 1474 1475
imp 594 1476
all 1477
= 1470 217
imp 1474 1479
imp 613 1480
all 1481
all 1482
+ 54 96
= 1484 8
+ 1469 627
= 1486 217
imp 1485 1487
imp 613 1488
all 1489
all 1490
all 1491
spec 643 54 656
spec 1492 54 1493
spec 1483 54 1494
spec 1478 443 1495
spec 1473 207 1496
mp 594 1497 662
= 1467 0
s 593
= 1500 147
refl 1500
law 1502
subst 1501 593 54 662 1503
addS 54 1
law 1505
subst 1499 1500 443 1504 1506
mp 1468 1498 1507
mp 1423 1466 1508
mp 1378 1421 1509
mp 1333 1376 1510
mp 1288 1331 1511
mp 1211 1286 1512
= 245 1208
= 425 1203
+ 459 1216
= 368 1516
= 242 0
+ 1516 0
= 369 1519
imp 1518 1520
imp 1517 1521
= 388 8
= 228 0
= 389 11
imp 1524 1525
imp 1523 1526
all 1527
= 868 8
+ 868 20
= 1530 11
imp 187 1531
imp 1529 1532
all 1533
all 1534
spec 194 425 262
spec 1535 245 1536
spec 1528 1203 1537
spec 1522 1208 1538
= 368 0
+ 442 1
+ 461 1541
+ 460 1542
+ 199 1543
+ 459 1544
+ 51 1545
+ 439 465
+ 438 1547
+ 51 1548
+ 1546 1549
+ 1545 1548
= 1551 1202
+ 474 1
+ 462 1553
+ 461 1554
+ 460 1555
+ 199 1556
+ 440 483
+ 439 1558
+ 1557 1559
= 1560 1216
+ 51 1557
+ 51 1559
+ 1562 1563
= 1564 1223
imp 1561 1565
imp 897 1566
+ 500 1
+ 480 1568
+ 462 1569
+ 461 1570
+ 460 1571
+ 441 509
+ 440 1573
+ 1572 1574
= 1575 8
+ 51 1572
+ 51 1574
+ 1577 1578
= 1579 927
imp 1576 1580
imp 897 1581
all 1582
+ 523 1
+ 506 1584
+ 480 1585
+ 462 1586
+ 461 1587
+ 442 532
+ 441 1589
+ 1588 1590
= 1591 8
+ 51 1588
+ 51 1590
+ 1593 1594
= 1595 217
imp 1592 1596
imp 932 1597
all 1598
all 1599
+ 545 1
+ 529 1601
+ 506 1602
+ 480 1603
+ 462 1604
+ 1605 96
= 1606 8
+ 51 1605
+ 1608 627
= 1609 217
imp 1607 1610
imp 932 1611
all 1612
all 1613
all 1614
spec 971 1545 972
spec 1615 1548 1616
spec 1600 1 1617
spec 1583 1202 1618
spec 1567 0 1619
mp 897 1620 978
+ 1544 1547
= 1622 1201
+ 1556 1558
= 1624 1215
+ 51 1556
+ 55 1558
+ 1626 1627
= 1628 1291
imp 1625 1629
imp 473 1630
+ 1571 1573
= 1632 8
+ 51 1571
+ 55 1573
+ 1634 1635
= 1636 517
imp 1633 1637
imp 473 1638
all 1639
+ 1587 1589
= 1641 8
+ 51 1587
+ 55 1589
+ 1643 1644
= 1645 217
imp 1642 1646
imp 522 1647
all 1648
all 1649
+ 1604 96
= 1651 8
+ 51 1604
+ 1653 554
= 1654 217
imp 1652 1655
imp 522 1656
all 1657
all 1658
all 1659
spec 570 1544 583
spec 1660 1547 1661
spec 1650 54 1662
spec 1640 1201 1663
spec 1631 8 1664
mp 473 1665 589
+ 1543 465
= 1667 1200
+ 1555 483
= 1669 1214
+ 51 1555
+ 55 483
+ 1671 1672
= 1673 1336
imp 1670 1674
imp 473 1675
+ 1570 509
= 1677 8
+ 51 1570
+ 55 509
+ 1679 1680
= 1681 517
imp 1678 1682
imp 473 1683
all 1684
+ 1586 532
= 1686 8
+ 51 1586
+ 55 532
+ 1688 1689
= 1690 217
imp 1687 1691
imp 522 1692
all 1693
all 1694
+ 1603 96
= 1696 8
+ 51 1603
+ 1698 554
= 1699 217
imp 1697 1700
imp 522 1701
all 1702
all 1703
all 1704
spec 570 1543 583
spec 1705 465 1706
spec 1695 54 1707
spec 1685 1200 1708
spec 1676 20 1709
mp 473 1710 589
+ 1542 464
= 1712 1199
+ 1554 482
= 1714 1213
+ 51 1554
+ 1716 715
= 1717 1381
imp 1715 1718
imp 897 1719
+ 1569 508
= 1721 8
+ 51 1569
+ 1723 724
= 1724 927
imp 1722 1725
imp 897 1726
all 1727
+ 1585 531
= 1729 8
+ 51 1585
+ 1731 733
= 1732 217
imp 1730 1733
imp 932 1734
all 1735
all 1736
+ 1602 96
= 1738 8
+ 51 1602
+ 1740 627
= 1741 217
imp 1739 1742
imp 932 1743
all 1744
all 1745
all 1746
spec 971 1542 972
spec 1747 464 1748
spec 1737 1 1749
spec 1728 1199 1750
spec 1720 96 1751
mp 897 1752 978
+ 1541 463
= 1754 1198
+ 1553 481
= 1756 1212
+ 51 1553
+ 1758 761
= 1759 1426
imp 1757 1760
imp 897 1761
+ 1568 507
= 1763 8
+ 51 1568
+ 1765 770
= 1766 927
imp 1764 1767
imp 897 1768
all 1769
+ 1584 530
= 1771 8
+ 51 1584
+ 1773 779
= 1774 217
imp 1772 1775
imp 932 1776
all 1777
all 1778
+ 1601 96
= 1780 8
+ 51 1601
+ 1782 627
= 1783 217
imp 1781 1784
imp 932 1785
all 1786
all 1787
all 1788
spec 971 1541 972
spec 1789 463 1790
spec 1779 1 1791
spec 1770 1198 1792
spec 1762 111 1793
mp 897 1794 978
+ 55 1
+ 1796 805
= 1797 1469
imp 473 1798
imp 594 1799
= 472 8
= 1797 517
imp 1801 1802
imp 594 1803
all 1804
= 1797 217
imp 1801 1806
imp 613 1807
all 1808
all 1809
+ 1 96
= 1811 8
+ 1796 627
= 1813 217
imp 1812 1814
imp 613 1815
all 1816
all 1817
all 1818
spec 643 1 656
spec 1819 54 1820
spec 1810 54 1821
spec 1805 54 1822
spec 1800 207 1823
mp 594 1824 662
mp 473 1825 589
mp 1755 1795 1826
mp 1713 1753 1827
mp 1668 1711 1828
mp 1623 1666 1829
mp 1552 1621 1830
= 263 1549
= 207 1546
+ 459 1557
= 206 1834
= 271 0
+ 1834 0
= 368 1837
imp 1836 1838
imp 1835 1839
= 230 8
= 319 0
= 388 11
imp 1842 1843
imp 1841 1844
all 1845
= 269 8
+ 269 20
= 1848 11
imp 187 1849
imp 1847 1850
all 1851
all 1852
spec 194 207 262
spec 1853 263 1854
spec 1846 1546 1855
spec 1840 1549 1856
= 0 1834
= 1834 0
spec 6 207 262
+ 1 1545
+ 1 1557
= 1862 5
= 1557 0
+ 1 1544
+ 1 1556
= 1866 5
= 1556 0
+ 1 1543
+ 1 1555
= 1870 5
= 1555 0
+ 1 1542
+ 1 1554
= 1874 5
= 1554 0
+ 1 1541
+ 1 1553
= 1878 5
= 1553 0
+ 207 1
add0 207
law 1882
= 1553 2
spec 56 207 262
refl 1541
law 1886
subst 1884 442 207 1885 1887
subst 1880 1881 207 1883 1888
refl 1877
law 1890
subst 1879 1541 207 1889 1891
+ 0 1553
= 1554 1893
spec 52 111 262
refl 1542
law 1896
subst 1894 461 1 1895 1897
subst 1876 1877 571 1892 1898
subst 1876 571 207 1860 1899
refl 1873
law 1901
subst 1875 1542 207 1900 1902
+ 0 1554
= 1555 1904
spec 52 96 262
refl 1543
law 1907
subst 1905 460 1 1906 1908
subst 1872 1873 571 1903 1909
subst 1872 571 207 1860 1910
refl 1869
law 1912
subst 1871 1543 207 1911 1913
+ 0 1555
= 1556 1915
spec 52 20 262
refl 1544
law 1918
subst 1916 199 1 1917 1919
subst 1868 1869 571 1914 1920
subst 1868 571 207 1860 1921
refl 1865
law 1923
subst 1867 1544 207 1922 1924
+ 0 1556
= 1557 1926
spec 52 8 262
refl 1545
law 1929
subst 1927 459 1 1928 1930
subst 1864 1865 571 1925 1931
subst 1864 571 207 1860 1932
refl 1861
law 1934
subst 1863 1545 207 1933 1935
+ 0 1557
= 1834 1937
spec 52 0 262
refl 1546
law 1940
subst 1938 51 1 1939 1941
subst 1859 1861 571 1936 1942
subst 1859 571 207 1860 1943
subst 1858 1546 207 1944 1941
mp 1833 1857 1945
+ 459 1547
+ 51 1947
+ 460 888
+ 199 1949
+ 438 1950
+ 51 1951
+ 1948 1952
+ 1947 1951
= 1954 1548
+ 199 1558
+ 461 902
+ 460 1957
+ 439 1958
+ 1956 1959
= 1960 1559
+ 51 1956
+ 51 1959
+ 1962 1963
= 1964 1563
imp 1961 1965
imp 897 1966
+ 460 1573
+ 462 918
+ 461 1969
+ 440 1970
+ 1968 1971
= 1972 8
+ 51 1968
+ 51 1971
+ 1974 1975
= 1976 927
imp 1973 1977
imp 897 1978
all 1979
+ 461 1589
+ 480 937
+ 462 1982
+ 441 1983
+ 1981 1984
= 1985 8
+ 51 1981
+ 51 1984
+ 1987 1988
= 1989 217
imp 1986 1990
imp 932 1991
all 1992
all 1993
* 1 281
+ 1995 54
+ 529 1996
+ 506 1997
+ 474 1998
+ 462 1999
+ 2000 96
= 2001 8
+ 51 2000
+ 2003 627
= 2004 217
imp 2002 2005
imp 932 2006
all 2007
all 2008
all 2009
spec 971 1947 972
spec 2010 1951 2011
spec 1994 1 2012
spec 1980 1548 2013
spec 1967 0 2014
mp 897 2015 978
+ 1547 1950
= 2017 1547
+ 1558 1958
= 2019 1558
+ 51 1558
+ 55 1958
+ 2021 2022
= 2023 1627
imp 2020 2024
imp 473 2025
+ 1573 1970
= 2027 8
+ 51 1573
+ 55 1970
+ 2029 2030
= 2031 517
imp 2028 2032
imp 473 2033
all 2034
+ 1589 1983
= 2036 8
+ 51 1589
+ 55 1983
+ 2038 2039
= 2040 217
imp 2037 2041
imp 522 2042
all 2043
all 2044
+ 1999 96
= 2046 8
+ 51 1999
+ 2048 554
= 2049 217
imp 2047 2050
imp 522 2051
all 2052
all 2053
all 2054
spec 570 1547 583
spec 2055 1950 2056
spec 2045 54 2057
spec 2035 1547 2058
spec 2026 8 2059
mp 473 2060 589
+ 465 1949
= 2062 465
+ 483 1957
= 2064 483
+ 51 1957
+ 1672 2066
= 2067 1672
imp 2065 2068
imp 594 2069
+ 509 1969
= 2071 8
+ 51 1969
+ 1680 2073
= 2074 517
imp 2072 2075
imp 594 2076
all 2077
+ 532 1982
= 2079 8
+ 51 1982
+ 1689 2081
= 2082 217
imp 2080 2083
imp 613 2084
all 2085
all 2086
+ 1998 96
= 2088 8
+ 55 1998
+ 2090 627
= 2091 217
imp 2089 2092
imp 613 2093
all 2094
all 2095
all 2096
spec 643 465 656
spec 2097 1949 2098
spec 2087 54 2099
spec 2078 465 2100
spec 2070 20 2101
mp 594 2102 662
+ 464 888
= 2104 464
+ 482 902
= 2106 482
+ 51 902
+ 715 2108
= 2109 715
imp 2107 2110
imp 897 2111
+ 508 918
= 2113 8
+ 51 918
+ 724 2115
= 2116 927
imp 2114 2117
imp 897 2118
all 2119
+ 531 937
= 2121 8
+ 51 937
+ 733 2123
= 2124 217
imp 2122 2125
imp 932 2126
all 2127
all 2128
+ 1997 96
= 2130 8
+ 51 1997
+ 2132 627
= 2133 217
imp 2131 2134
imp 932 2135
all 2136
all 2137
all 2138
spec 971 464 972
spec 2139 888 2140
spec 2129 1 2141
spec 2120 464 2142
spec 2112 96 2143
mp 897 2144 978
+ 463 887
= 2146 463
+ 481 901
= 2148 481
+ 761 1117
= 2150 761
imp 2149 2151
imp 897 2152
+ 507 917
= 2154 8
+ 770 1124
= 2156 927
imp 2155 2157
imp 897 2158
all 2159
+ 530 936
= 2161 8
+ 779 1132
= 2163 217
imp 2162 2164
imp 932 2165
all 2166
all 2167
+ 1996 96
= 2169 8
+ 51 1996
+ 2171 627
= 2172 217
imp 2170 2173
imp 932 2174
all 2175
all 2176
all 2177
spec 971 463 972
spec 2178 887 2179
spec 2168 1 2180
spec 2160 463 2181
spec 2153 111 2182
mp 897 2183 978
+ 805 1145
= 2185 805
imp 594 2186
imp 897 2187
= 593 8
= 2185 927
imp 2189 2190
imp 897 2191
all 2192
= 2185 217
imp 2189 2194
imp 932 2195
all 2196
all 2197
+ 805 627
= 2199 217
imp 1485 2200
imp 932 2201
all 2202
all 2203
all 2204
spec 971 54 972
spec 2205 1 2206
spec 2198 1 2207
spec 2193 54 2208
spec 2188 207 2209
mp 897 2210 978
mp 594 2211 662
mp 2147 2184 2212
mp 2105 2145 2213
mp 2063 2103 2214
mp 2018 2061 2215
mp 1955 2016 2216
= 8 1952
= 130 1948
+ 459 1956
= 258 2220
+ 2220 0
= 271 2222
imp 187 2223
imp 2221 2224
= 245 8
= 96 0
= 319 11
imp 2227 2228
imp 2226 2229
all 2230
= 242 8
+ 242 20
= 2233 11
imp 187 2234
imp 2232 2235
all 2236
all 2237
spec 194 130 262
spec 2238 8 2239
spec 2231 1948 2240
spec 2225 1952 2241
= 258 0
+ 54 20
= 1484 0
+ 51 467
+ 439 1949
+ 459 2247
+ 51 2248
+ 2246 2249
+ 467 2248
= 2251 1947
+ 440 1957
+ 199 2253
+ 485 2254
= 2255 1956
+ 51 485
+ 51 2254
+ 2257 2258
= 2259 1962
imp 2256 2260
imp 897 2261
+ 441 1969
+ 460 2263
+ 511 2264
= 2265 8
+ 51 511
+ 51 2264
+ 2267 2268
= 2269 927
imp 2266 2270
imp 897 2271
all 2272
+ 442 1982
+ 461 2274
+ 534 2275
= 2276 8
+ 51 534
+ 51 2275
+ 2278 2279
= 2280 217
imp 2277 2281
imp 932 2282
all 2283
all 2284
+ 480 1998
+ 462 2286
+ 2287 96
= 2288 8
+ 51 2287
+ 2290 627
= 2291 217
imp 2289 2292
imp 932 2293
all 2294
all 2295
all 2296
spec 971 467 972
spec 2297 2248 2298
spec 2285 1 2299
spec 2273 1947 2300
spec 2262 0 2301
mp 897 2302 978
+ 466 2247
= 2304 1547
+ 484 2253
= 2306 1558
+ 51 2253
+ 598 2308
= 2309 2021
imp 2307 2310
imp 897 2311
+ 510 2263
= 2313 8
+ 51 2263
+ 607 2315
= 2316 927
imp 2314 2317
imp 897 2318
all 2319
+ 533 2274
= 2321 8
+ 51 2274
+ 617 2323
= 2324 217
imp 2322 2325
imp 932 2326
all 2327
all 2328
+ 2286 96
= 2330 8
+ 51 2286
+ 2332 627
= 2333 217
imp 2331 2334
imp 932 2335
all 2336
all 2337
all 2338
spec 971 466 972
spec 2339 2247 2340
spec 2329 1 2341
spec 2320 1547 2342
spec 2312 8 2343
mp 897 2344 978
+ 55 1957
+ 669 2346
= 2347 1672
imp 2065 2348
imp 473 2349
+ 55 1969
+ 678 2351
= 2352 517
imp 2072 2353
imp 473 2354
all 2355
+ 55 1982
+ 687 2357
= 2358 217
imp 2080 2359
imp 522 2360
all 2361
all 2362
+ 51 1998
+ 2364 554
= 2365 217
imp 2089 2366
imp 522 2367
all 2368
all 2369
all 2370
spec 570 465 583
spec 2371 1949 2372
spec 2363 54 2373
spec 2356 465 2374
spec 2350 20 2375
mp 473 2376 589
mp 2063 2377 2214
mp 2305 2345 2378
mp 2252 2303 2379
= 20 2249
= 54 2246
+ 459 485
= 54 2383
+ 2383 0
= 1484 2385
imp 2227 2386
imp 2384 2387
= 54 8
+ 54 111
= 2390 11
imp 1175 2391
imp 2389 2392
all 2393
= 2244 11
imp 187 2395
imp 2389 2396
all 2397
all 2398
spec 194 54 262
spec 2399 20 2400
spec 2394 2246 2401
spec 2388 2249 2402
= 54 467
= 54 0
+ 459 0
= 54 2406
imp 2405 2407
spec 204 0 262
spec 203 54 2409
spec 2408 467 2410
= 54 466
= 54 200
imp 2405 2413
+ 460 0
= 8 2415
imp 88 2416
all 2417
spec 204 8 262
spec 2418 54 2419
spec 2414 466 2420
= 54 465
= 54 2415
imp 2405 2423
+ 461 0
= 8 2425
imp 88 2426
all 2427
spec 204 20 262
spec 2428 54 2429
spec 2424 465 2430
= 54 464
= 54 2425
imp 2405 2433
+ 462 0
= 8 2435
imp 88 2436
all 2437
spec 204 96 262
spec 2438 54 2439
spec 2434 464 2440
= 54 463
= 54 2435
imp 2405 2443
+ 480 0
= 8 2445
imp 88 2446
all 2447
spec 204 111 262
spec 2448 54 2449
spec 2444 463 2450
= 54 54
= 54 2445
imp 2405 2453
+ 506 0
= 8 2455
imp 88 2456
all 2457
spec 204 207 262
spec 2458 54 2459
spec 2454 54 2460
refl 54
law 2462
mp 2452 2461 2463
mp 2442 2451 2464
mp 2432 2441 2465
mp 2422 2431 2466
mp 2412 2421 2467
mp 2404 2411 2468
mp 2382 2403 2469
+ 459 2254
= 0 2471
= 2471 0
+ 1 20
spec 6 20 262
+ 1 2248
+ 1 2254
= 2477 5
= 2254 0
+ 1 2247
+ 1 2253
= 2481 5
= 2253 0
+ 20 1
add0 20
law 2485
+ 20 1949
+ 96 1957
= 2488 97
= 1957 0
add0 1
law 2491
+ 1 888
+ 1 902
= 2494 5
= 902 0
+ 1 887
+ 1 901
= 2498 5
= 901 0
= 901 2
spec 52 207 262
refl 887
law 2503
subst 2501 462 1 2502 2504
subst 2500 896 1 2492 2505
refl 2497
law 2507
subst 2499 887 1 2506 2508
+ 0 901
= 902 2510
refl 888
law 2512
subst 2511 461 1 1895 2513
subst 2496 2497 896 2509 2514
subst 2496 896 1 2492 2515
refl 2493
law 2517
subst 2495 888 1 2516 2518
+ 0 902
= 1957 2520
refl 1949
law 2522
subst 2521 460 1 1906 2523
subst 2490 2493 896 2519 2524
subst 2490 896 1 2492 2525
refl 2487
law 2527
subst 2489 1949 1 2526 2528
+ 0 1957
= 2253 2530
spec 56 20 262
refl 2247
law 2533
subst 2531 439 20 2532 2534
subst 2483 2487 2484 2529 2535
subst 2483 2484 20 2486 2536
refl 2480
law 2538
subst 2482 2247 20 2537 2539
+ 0 2253
= 2254 2541
refl 2248
law 2543
subst 2542 459 1 1928 2544
subst 2479 2480 2474 2540 2545
subst 2479 2474 20 2475 2546
refl 2476
law 2548
subst 2478 2248 20 2547 2549
+ 0 2254
= 2471 2551
refl 2249
law 2553
subst 2552 51 1 1939 2554
subst 2473 2476 2474 2550 2555
subst 2473 2474 20 2475 2556
subst 2472 2249 20 2557 2554
mp 2381 2470 2558
subst 2245 2250 1948 2380 2559
spec 197 20 262
subst 2243 2244 1948 2560 2561
mp 2219 2242 2562
+ 459 1959
= 0 2564
= 2564 0
+ 1 8
spec 6 8 262
+ 1 1951
+ 1 1959
= 2570 5
= 1959 0
+ 8 1
add0 8
law 2574
+ 8 1950
+ 20 1958
= 2577 28
= 1958 0
+ 1 1949
+ 1 1957
= 2581 5
refl 2580
law 2583
subst 2582 1949 1 2526 2584
= 1958 2530
refl 1950
law 2587
subst 2586 199 1 1917 2588
subst 2579 2580 896 2585 2589
subst 2579 896 1 2492 2590
refl 2576
law 2592
subst 2578 1950 1 2591 2593
+ 0 1958
= 1959 2595
spec 56 8 262
refl 1951
law 2598
subst 2596 438 8 2597 2599
subst 2572 2576 2573 2594 2600
subst 2572 2573 8 2575 2601
refl 2569
law 2603
subst 2571 1951 8 2602 2604
+ 0 1959
= 2564 2606
refl 1952
law 2608
subst 2607 51 1 1939 2609
subst 2566 2569 2567 2605 2610
subst 2566 2567 8 2568 2611
subst 2565 1952 8 2612 2609
mp 2218 2563 2613
subst 1836 1953 1549 2217 2614
mp 1832 1946 2615
subst 1540 1550 1203 1831 2616
mp 1515 1539 2617
= 644 0
+ 441 887
+ 460 2620
+ 199 2621
+ 459 2622
+ 51 2623
+ 2246 2624
+ 467 2623
= 2626 1207
+ 442 901
+ 461 2628
+ 460 2629
+ 199 2630
+ 485 2631
= 2632 1220
+ 51 2631
+ 2257 2634
= 2635 1224
imp 2633 2636
imp 897 2637
+ 474 917
+ 462 2639
+ 461 2640
+ 460 2641
+ 511 2642
= 2643 8
+ 51 2642
+ 2267 2645
= 2646 927
imp 2644 2647
imp 897 2648
all 2649
+ 500 936
+ 480 2651
+ 462 2652
+ 461 2653
+ 534 2654
= 2655 8
+ 51 2654
+ 2278 2657
= 2658 217
imp 2656 2659
imp 932 2660
all 2661
all 2662
spec 2297 2623 2298
spec 2663 1 2664
spec 2650 1207 2665
spec 2638 0 2666
mp 897 2667 978
+ 466 2622
= 2669 1206
+ 484 2630
= 2671 1219
+ 51 2630
+ 598 2673
= 2674 1292
imp 2672 2675
imp 897 2676
+ 510 2641
= 2678 8
+ 51 2641
+ 607 2680
= 2681 927
imp 2679 2682
imp 897 2683
all 2684
+ 533 2653
= 2686 8
+ 51 2653
+ 617 2688
= 2689 217
imp 2687 2690
imp 932 2691
all 2692
all 2693
spec 2339 2622 2340
spec 2694 1 2695
spec 2685 1206 2696
spec 2677 8 2697
mp 897 2698 978
+ 465 2621
= 2700 1205
+ 483 2629
= 2702 1218
+ 51 2629
+ 669 2704
= 2705 1337
imp 2703 2706
imp 897 2707
+ 509 2640
= 2709 8
+ 51 2640
+ 678 2711
= 2712 927
imp 2710 2713
imp 897 2714
all 2715
+ 532 2652
= 2717 8
+ 51 2652
+ 687 2719
= 2720 217
imp 2718 2721
imp 932 2722
all 2723
all 2724
+ 2364 627
= 2726 217
imp 2089 2727
imp 932 2728
all 2729
all 2730
all 2731
spec 971 465 972
spec 2732 2621 2733
spec 2725 1 2734
spec 2716 1205 2735
spec 2708 20 2736
mp 897 2737 978
+ 464 2620
= 2739 1204
+ 482 2628
= 2741 1217
+ 51 2628
+ 715 2743
= 2744 1382
imp 2742 2745
imp 897 2746
+ 508 2639
= 2748 8
+ 51 2639
+ 724 2750
= 2751 927
imp 2749 2752
imp 897 2753
all 2754
+ 531 2651
= 2756 8
+ 51 2651
+ 733 2758
= 2759 217
imp 2757 2760
imp 932 2761
all 2762
all 2763
spec 2139 2620 2140
spec 2764 1 2765
spec 2755 1204 2766
spec 2747 96 2767
mp 897 2768 978
+ 55 901
+ 761 2770
= 2771 1427
imp 2149 2772
imp 473 2773
+ 55 917
+ 770 2775
= 2776 517
imp 2155 2777
imp 473 2778
all 2779
+ 55 936
+ 779 2781
= 2782 217
imp 2162 2783
imp 522 2784
all 2785
all 2786
+ 2171 554
= 2788 217
imp 2170 2789
imp 522 2790
all 2791
all 2792
all 2793
spec 570 463 583
spec 2794 887 2795
spec 2787 54 2796
spec 2780 463 2797
spec 2774 111 2798
mp 473 2799 589
mp 2147 2800 2212
mp 2740 2769 2801
mp 2701 2738 2802
mp 2670 2699 2803
mp 2627 2668 2804
= 111 2624
= 644 2385
imp 1181 2807
imp 2384 2808
= 206 0
+ 54 206
= 2811 11
imp 2810 2812
imp 2389 2813
all 2814
spec 2399 111 2400
spec 2815 2246 2816
spec 2809 2624 2817
mp 2382 2818 2469
+ 459 2631
= 0 2820
= 2820 0
+ 1 111
spec 6 111 262
+ 1 2623
+ 1 2631
= 2826 5
= 2631 0
+ 1 2622
+ 1 2630
= 2830 5
= 2630 0
+ 1 2621
+ 1 2629
= 2834 5
= 2629 0
+ 1 2620
+ 1 2628
= 2838 5
= 2628 0
+ 111 1
add0 111
law 2842
+ 111 887
+ 207 901
= 2845 253
refl 2844
law 2847
subst 2846 887 1 2506 2848
= 2628 2510
spec 56 111 262
refl 2620
law 2852
subst 2850 441 111 2851 2853
subst 2840 2844 2841 2849 2854
subst 2840 2841 111 2843 2855
refl 2837
law 2857
subst 2839 2620 111 2856 2858
+ 0 2628
= 2629 2860
refl 2621
law 2862
subst 2861 460 1 1906 2863
subst 2836 2837 2823 2859 2864
subst 2836 2823 111 2824 2865
refl 2833
law 2867
subst 2835 2621 111 2866 2868
+ 0 2629
= 2630 2870
refl 2622
law 2872
subst 2871 199 1 1917 2873
subst 2832 2833 2823 2869 2874
subst 2832 2823 111 2824 2875
refl 2829
law 2877
subst 2831 2622 111 2876 2878
+ 0 2630
= 2631 2880
refl 2623
law 2882
subst 2881 459 1 1928 2883
subst 2828 2829 2823 2879 2884
subst 2828 2823 111 2824 2885
refl 2825
law 2887
subst 2827 2623 111 2886 2888
+ 0 2631
= 2820 2890
refl 2624
law 2892
subst 2891 51 1 1939 2893
subst 2822 2825 2823 2889 2894
subst 2822 2823 111 2824 2895
subst 2821 2624 111 2896 2893
mp 2806 2819 2897
subst 2619 2625 1208 2805 2898
spec 197 111 262
subst 1518 2390 1208 2899 2900
mp 1514 2618 2901
subst 1197 1209 886 1513 2902
mp 1172 1196 2903
+ 459 905
= 0 2905
= 2905 0
spec 6 96 262
+ 1 891
+ 1 905
= 2910 5
= 905 0
+ 1 890
+ 1 904
= 2914 5
= 904 0
+ 1 889
+ 1 903
= 2918 5
= 903 0
+ 96 1
add0 96
law 2922
+ 96 888
+ 111 902
= 2925 112
refl 2924
law 2927
subst 2926 888 1 2516 2928
= 903 2520
spec 56 96 262
refl 889
law 2932
subst 2930 440 96 2931 2933
subst 2920 2924 2921 2929 2934
subst 2920 2921 96 2923 2935
refl 2917
law 2937
subst 2919 889 96 2936 2938
+ 0 903
= 904 2940
refl 890
law 2942
subst 2941 199 1 1917 2943
subst 2916 2917 1811 2939 2944
subst 2916 1811 96 2908 2945
refl 2913
law 2947
subst 2915 890 96 2946 2948
+ 0 904
= 905 2950
refl 891
law 2952
subst 2951 459 1 1928 2953
subst 2912 2913 1811 2949 2954
subst 2912 1811 96 2908 2955
refl 2909
law 2957
subst 2911 891 96 2956 2958
+ 0 905
= 2905 2960
refl 892
law 2962
subst 2961 51 1 1939 2963
subst 2907 2909 1811 2959 2964
subst 2907 1811 96 2908 2965
subst 2906 892 96 2966 2963
mp 1171 2904 2967
subst 882 893 458 1170 2968
mp 854 881 2969
+ 54 8
= 2971 0
+ 459 1950
+ 55 2973
+ 2246 2974
+ 467 2973
= 2976 467
+ 199 1958
+ 485 2978
= 2979 485
+ 55 2978
+ 2257 2981
= 2982 494
imp 2980 2983
imp 473 2984
+ 460 1970
+ 511 2986
= 2987 8
+ 55 2986
+ 2267 2989
= 2990 517
imp 2988 2991
imp 473 2992
all 2993
+ 461 1983
+ 534 2995
= 2996 8
+ 55 2995
+ 2278 2998
= 2999 217
imp 2997 3000
imp 522 3001
all 3002
all 3003
+ 2290 554
= 3005 217
imp 2289 3006
imp 522 3007
all 3008
all 3009
all 3010
spec 570 467 583
spec 3011 2973 3012
spec 3004 54 3013
spec 2994 467 3014
spec 2985 0 3015
mp 473 3016 589
+ 466 1950
= 3018 466
+ 484 1958
= 3020 484
+ 51 1958
+ 598 3022
= 3023 598
imp 3021 3024
imp 897 3025
+ 510 1970
= 3027 8
+ 51 1970
+ 607 3029
= 3030 927
imp 3028 3031
imp 897 3032
all 3033
+ 533 1983
= 3035 8
+ 51 1983
+ 617 3037
= 3038 217
imp 3036 3039
imp 932 3040
all 3041
all 3042
spec 2339 1950 2340
spec 3043 1 3044
spec 3034 466 3045
spec 3026 8 3046
mp 897 3047 978
+ 669 2066
= 3049 669
imp 2065 3050
imp 897 3051
+ 678 2073
= 3053 927
imp 2072 3054
imp 897 3055
all 3056
+ 687 2081
= 3058 217
imp 2080 3059
imp 932 3060
all 3061
all 3062
spec 2732 1949 2733
spec 3063 1 3064
spec 3057 465 3065
spec 3052 20 3066
mp 897 3067 978
mp 2063 3068 2214
mp 3019 3048 3069
mp 2977 3017 3070
= 0 2974
= 2971 2385
imp 88 3073
imp 2384 3074
spec 2399 0 2400
spec 2398 2246 3076
spec 3075 2974 3077
mp 2382 3078 2469
+ 438 2978
= 0 3080
= 3080 0
add0 0
law 3083
+ 0 2973
+ 8 2978
= 3086 11
= 2978 0
+ 1 1950
+ 1 1958
= 3090 5
refl 3089
law 3092
subst 3091 1950 1 2591 3093
= 2978 2595
refl 2973
law 3096
subst 3095 459 1 1928 3097
subst 3088 3089 896 3094 3098
subst 3088 896 1 2492 3099
refl 3085
law 3101
subst 3087 2973 1 3100 3102
+ 0 2978
= 3080 3104
spec 56 0 262
refl 2974
law 3107
subst 3105 55 0 3106 3108
subst 3082 3085 2 3103 3109
subst 3082 2 0 3084 3110
subst 3081 2974 0 3111 3108
mp 3072 3079 3112
subst 2972 2975 468 3071 3113
spec 197 0 262
subst 857 196 468 3114 3115
mp 853 2970 3116
subst 452 469 450 852 3117
refl 428
law 3119
subst 451 428 450 3118 3120
+ 51 2973
+ 450 3122
+ 449 2973
= 3124 449
+ 491 2978
= 3126 491
+ 51 2978
+ 496 3128
= 3129 496
imp 3127 3130
imp 594 3131
+ 500 444
+ 474 3133
+ 442 3134
+ 441 3135
+ 440 3136
+ 3137 2986
= 3138 8
+ 55 3137
+ 51 2986
+ 3140 3141
= 3142 517
imp 3139 3143
imp 594 3144
all 3145
+ 523 444
+ 500 3147
+ 474 3148
+ 442 3149
+ 441 3150
+ 3151 2995
= 3152 8
+ 55 3151
+ 51 2995
+ 3154 3155
= 3156 217
imp 3153 3157
imp 613 3158
all 3159
all 3160
+ 545 444
+ 523 3162
+ 500 3163
+ 474 3164
+ 442 3165
+ 3166 96
= 3167 8
+ 55 3166
+ 3169 627
= 3170 217
imp 3168 3171
imp 613 3172
all 3173
all 3174
all 3175
spec 643 449 656
spec 3176 2973 3177
spec 3161 54 3178
spec 3146 449 3179
spec 3132 0 3180
mp 594 3181 662
+ 448 1950
= 3183 448
+ 490 1958
= 3185 490
+ 600 3022
= 3187 600
imp 3186 3188
imp 594 3189
+ 3136 1970
= 3191 8
+ 55 3136
+ 3193 3029
= 3194 517
imp 3192 3195
imp 594 3196
all 3197
+ 3150 1983
= 3199 8
+ 55 3150
+ 3201 3037
= 3202 217
imp 3200 3203
imp 613 3204
all 3205
all 3206
+ 3165 96
= 3208 8
+ 55 3165
+ 3210 627
= 3211 217
imp 3209 3212
imp 613 3213
all 3214
all 3215
all 3216
spec 643 448 656
spec 3217 1950 3218
spec 3207 54 3219
spec 3198 448 3220
spec 3190 8 3221
mp 594 3222 662
+ 447 1949
= 3224 447
+ 489 1957
= 3226 489
+ 671 2066
= 3228 671
imp 3227 3229
imp 594 3230
+ 3135 1969
= 3232 8
+ 55 3135
+ 3234 2073
= 3235 517
imp 3233 3236
imp 594 3237
all 3238
+ 3149 1982
= 3240 8
+ 55 3149
+ 3242 2081
= 3243 217
imp 3241 3244
imp 613 3245
all 3246
all 3247
+ 3164 96
= 3249 8
+ 55 3164
+ 3251 627
= 3252 217
imp 3250 3253
imp 613 3254
all 3255
all 3256
all 3257
spec 643 447 656
spec 3258 1949 3259
spec 3248 54 3260
spec 3239 447 3261
spec 3231 20 3262
mp 594 3263 662
+ 446 888
= 3265 446
+ 488 902
= 3267 488
+ 717 2108
= 3269 717
imp 3268 3270
imp 594 3271
+ 3134 918
= 3273 8
+ 55 3134
+ 3275 2115
= 3276 517
imp 3274 3277
imp 594 3278
all 3279
+ 3148 937
= 3281 8
+ 55 3148
+ 3283 2123
= 3284 217
imp 3282 3285
imp 613 3286
all 3287
all 3288
+ 3163 96
= 3290 8
+ 55 3163
+ 3292 627
= 3293 217
imp 3291 3294
imp 613 3295
all 3296
all 3297
all 3298
spec 643 446 656
spec 3299 888 3300
spec 3289 54 3301
spec 3280 446 3302
spec 3272 96 3303
mp 594 3304 662
+ 445 887
= 3306 445
+ 487 901
= 3308 487
+ 763 1117
= 3310 763
imp 3309 3311
imp 594 3312
+ 3133 917
= 3314 8
+ 55 3133
+ 3316 1124
= 3317 517
imp 3315 3318
imp 594 3319
all 3320
+ 3147 936
= 3322 8
+ 55 3147
+ 3324 1132
= 3325 217
imp 3323 3326
imp 613 3327
all 3328
all 3329
+ 3162 96
= 3331 8
+ 55 3162
+ 3333 627
= 3334 217
imp 3332 3335
imp 613 3336
all 3337
all 3338
all 3339
spec 643 445 656
spec 3340 887 3341
spec 3330 54 3342
spec 3321 445 3343
spec 3313 111 3344
mp 594 3345 662
+ 444 1
= 3347 444
+ 807 1145
= 3349 807
imp 3348 3350
imp 594 3351
= 3347 8
= 3349 517
imp 3353 3354
imp 594 3355
all 3356
= 3349 217
imp 3353 3358
imp 613 3359
all 3360
all 3361
+ 444 96
= 3363 8
+ 807 627
= 3365 217
imp 3364 3366
imp 613 3367
all 3368
all 3369
all 3370
spec 643 444 656
spec 3371 1 3372
spec 3362 54 3373
spec 3357 444 3374
spec 3352 207 3375
mp 594 3376 662
spec 3 444 262
mp 3348 3377 3378
mp 3307 3346 3379
mp 3266 3305 3380
mp 3225 3264 3381
mp 3184 3223 3382
mp 3125 3182 3383
= 1 3122
= 429 450
+ 438 491
= 357 3387
= 1 0
+ 3387 0
= 436 3390
imp 3389 3391
imp 3388 3392
= 386 8
+ 386 1
= 3395 11
imp 3389 3396
imp 3394 3397
all 3398
= 412 8
+ 412 20
= 3401 11
imp 187 3402
imp 3400 3403
all 3404
all 3405
spec 194 429 262
spec 3406 1 3407
spec 3399 450 3408
spec 3393 3122 3409
= 357 0
+ 54 366
+ 54 356
= 3413 0
+ 55 457
+ 2246 3415
+ 467 457
= 3417 449
+ 485 479
= 3419 491
+ 55 479
+ 2257 3421
= 3422 496
imp 3420 3423
imp 473 3424
+ 511 505
= 3426 8
+ 55 505
+ 2267 3428
= 3429 517
imp 3427 3430
imp 473 3431
all 3432
+ 534 528
= 3434 8
+ 55 528
+ 2278 3436
= 3437 217
imp 3435 3438
imp 522 3439
all 3440
all 3441
spec 3011 457 3012
spec 3442 54 3443
spec 3433 449 3444
spec 3425 0 3445
mp 473 3446 589
+ 466 456
= 3448 448
+ 484 478
= 3450 490
+ 598 597
= 3452 600
imp 3451 3453
imp 473 3454
+ 510 504
= 3456 8
+ 607 606
= 3458 517
imp 3457 3459
imp 473 3460
all 3461
+ 533 527
= 3463 8
+ 617 616
= 3465 217
imp 3464 3466
imp 522 3467
all 3468
all 3469
+ 2332 554
= 3471 217
imp 2331 3472
imp 522 3473
all 3474
all 3475
all 3476
spec 570 466 583
spec 3477 456 3478
spec 3470 54 3479
spec 3462 448 3480
spec 3455 8 3481
mp 473 3482 589
+ 465 455
= 3484 447
+ 483 477
= 3486 489
+ 669 668
= 3488 671
imp 3487 3489
imp 473 3490
+ 509 503
= 3492 8
+ 678 677
= 3494 517
imp 3493 3495
imp 473 3496
all 3497
+ 532 526
= 3499 8
+ 687 686
= 3501 217
imp 3500 3502
imp 522 3503
all 3504
all 3505
spec 2371 455 2372
spec 3506 54 3507
spec 3498 447 3508
spec 3491 20 3509
mp 473 3510 589
+ 464 454
= 3512 446
+ 482 476
= 3514 488
+ 715 714
= 3516 717
imp 3515 3517
imp 473 3518
+ 508 502
= 3520 8
+ 724 723
= 3522 517
imp 3521 3523
imp 473 3524
all 3525
+ 531 525
= 3527 8
+ 733 732
= 3529 217
imp 3528 3530
imp 522 3531
all 3532
all 3533
+ 2132 554
= 3535 217
imp 2131 3536
imp 522 3537
all 3538
all 3539
all 3540
spec 570 464 583
spec 3541 454 3542
spec 3534 54 3543
spec 3526 446 3544
spec 3519 96 3545
mp 473 3546 589
+ 463 453
= 3548 445
+ 481 475
= 3550 487
+ 761 760
= 3552 763
imp 3551 3553
imp 473 3554
+ 507 501
= 3556 8
+ 770 769
= 3558 517
imp 3557 3559
imp 473 3560
all 3561
+ 530 524
= 3563 8
+ 779 778
= 3565 217
imp 3564 3566
imp 522 3567
all 3568
all 3569
spec 2794 453 2795
spec 3570 54 3571
spec 3562 445 3572
spec 3555 111 3573
mp 473 3574 589
+ 54 443
= 3576 444
+ 805 804
= 3578 807
imp 3577 3579
imp 473 3580
= 3576 8
= 3578 517
imp 3582 3583
imp 473 3584
all 3585
= 3578 217
imp 3582 3587
imp 522 3588
all 3589
all 3590
+ 805 554
= 3592 217
imp 1485 3593
imp 522 3594
all 3595
all 3596
all 3597
spec 570 54 583
spec 3598 443 3599
spec 3591 54 3600
spec 3586 444 3601
spec 3581 207 3602
mp 473 3603 589
= 3576 0
+ 0 54
= 196 3606
spec 18 54 262
spec 3607 443 3608
subst 3605 802 444 846 3609
mp 3577 3604 3610
mp 3549 3575 3611
mp 3513 3547 3612
mp 3485 3511 3613
mp 3449 3483 3614
mp 3418 3447 3615
= 366 3415
= 356 0
= 3413 2385
imp 3618 3619
imp 2384 3620
= 385 0
+ 54 385
= 3623 11
imp 3622 3624
imp 2389 3625
all 3626
spec 2399 366 2400
spec 3627 2246 3628
spec 3621 3415 3629
mp 2382 3630 2469
+ 459 456
+ 55 3632
+ 3633 1952
+ 3632 1951
= 3635 457
+ 199 478
+ 3637 1959
= 3638 479
+ 55 3637
+ 3640 1963
= 3641 3421
imp 3639 3642
imp 594 3643
+ 460 504
+ 3645 1971
= 3646 8
+ 55 3645
+ 3648 1975
= 3649 517
imp 3647 3650
imp 594 3651
all 3652
+ 461 527
+ 3654 1984
= 3655 8
+ 55 3654
+ 3657 1988
= 3658 217
imp 3656 3659
imp 613 3660
all 3661
all 3662
+ 462 549
+ 3664 96
= 3665 8
+ 55 3664
+ 3667 627
= 3668 217
imp 3666 3669
imp 613 3670
all 3671
all 3672
all 3673
spec 643 3632 656
spec 3674 1951 3675
spec 3663 54 3676
spec 3653 457 3677
spec 3644 0 3678
mp 594 3679 662
+ 456 1950
= 3681 456
+ 478 1958
= 3683 478
+ 51 478
+ 3685 2022
= 3686 597
imp 3684 3687
imp 473 3688
+ 504 1970
= 3690 8
+ 51 504
+ 3692 2030
= 3693 517
imp 3691 3694
imp 473 3695
all 3696
+ 527 1983
= 3698 8
+ 51 527
+ 3700 2039
= 3701 217
imp 3699 3702
imp 522 3703
all 3704
all 3705
+ 51 549
+ 3707 554
= 3708 217
imp 625 3709
imp 522 3710
all 3711
all 3712
all 3713
spec 570 456 583
spec 3714 1950 3715
spec 3706 54 3716
spec 3697 456 3717
spec 3689 8 3718
mp 473 3719 589
+ 455 1949
= 3721 455
+ 477 1957
= 3723 477
+ 668 2066
= 3725 668
imp 3724 3726
imp 594 3727
+ 503 1969
= 3729 8
+ 677 2073
= 3731 517
imp 3730 3732
imp 594 3733
all 3734
+ 526 1982
= 3736 8
+ 686 2081
= 3738 217
imp 3737 3739
imp 613 3740
all 3741
all 3742
spec 703 1949 704
spec 3743 54 3744
spec 3735 455 3745
spec 3728 20 3746
mp 594 3747 662
+ 714 2108
= 3749 714
imp 1073 3750
imp 594 3751
+ 723 2115
= 3753 517
imp 1081 3754
imp 594 3755
all 3756
+ 732 2123
= 3758 217
imp 1090 3759
imp 613 3760
all 3761
all 3762
spec 749 888 750
spec 3763 54 3764
spec 3757 454 3765
spec 3752 96 3766
mp 594 3767 662
mp 1071 3768 1166
mp 3722 3748 3769
mp 3682 3720 3770
mp 3636 3680 3771
= 365 3633
+ 438 3637
= 355 3774
+ 3774 0
= 356 3776
imp 187 3777
imp 3775 3778
= 384 8
= 385 11
imp 2227 3781
imp 3780 3782
all 3783
= 410 8
+ 410 20
= 3786 11
imp 187 3787
imp 3785 3788
all 3789
all 3790
spec 194 365 262
spec 3791 8 3792
spec 3784 3633 3793
spec 3779 1952 3794
= 355 0
+ 51 3632
+ 3797 2974
+ 3632 2973
= 3799 3632
+ 3637 2978
= 3801 3637
+ 51 3637
+ 3803 2981
= 3804 3640
imp 3802 3805
imp 473 3806
+ 3645 2986
= 3808 8
+ 51 3645
+ 3810 2989
= 3811 517
imp 3809 3812
imp 473 3813
all 3814
+ 3654 2995
= 3816 8
+ 51 3654
+ 3818 2998
= 3819 217
imp 3817 3820
imp 522 3821
all 3822
all 3823
+ 51 3664
+ 3825 554
= 3826 217
imp 3666 3827
imp 522 3828
all 3829
all 3830
all 3831
spec 570 3632 583
spec 3832 2973 3833
spec 3824 54 3834
spec 3815 3632 3835
spec 3807 0 3836
mp 473 3837 589
+ 3685 3022
= 3839 3685
imp 3684 3840
imp 897 3841
+ 3692 3029
= 3843 927
imp 3691 3844
imp 897 3845
all 3846
+ 3700 3037
= 3848 217
imp 3699 3849
imp 932 3850
all 3851
all 3852
+ 3707 627
= 3854 217
imp 625 3855
imp 932 3856
all 3857
all 3858
all 3859
spec 971 456 972
spec 3860 1950 3861
spec 3853 1 3862
spec 3847 456 3863
spec 3842 8 3864
mp 897 3865 978
mp 3682 3866 3770
mp 3800 3838 3867
= 364 3797
+ 459 3637
= 354 3870
+ 3870 0
= 355 3872
imp 88 3873
imp 3871 3874
= 383 8
= 384 11
imp 187 3877
imp 3876 3878
all 3879
= 409 8
+ 409 20
= 3882 11
imp 187 3883
imp 3881 3884
all 3885
all 3886
spec 194 364 262
spec 3887 0 3888
spec 3880 3797 3889
spec 3875 2974 3890
= 354 0
+ 199 455
+ 459 3893
+ 51 3894
+ 3895 2249
+ 3894 2248
= 3897 3632
+ 460 477
+ 199 3899
+ 3900 2254
= 3901 3637
+ 51 3900
+ 3903 2258
= 3904 3803
imp 3902 3905
imp 897 3906
+ 461 503
+ 460 3908
+ 3909 2264
= 3910 8
+ 51 3909
+ 3912 2268
= 3913 927
imp 3911 3914
imp 897 3915
all 3916
+ 462 526
+ 461 3918
+ 3919 2275
= 3920 8
+ 51 3919
+ 3922 2279
= 3923 217
imp 3921 3924
imp 932 3925
all 3926
all 3927
+ 480 548
+ 462 3929
+ 3930 96
= 3931 8
+ 51 3930
+ 3933 627
= 3934 217
imp 3932 3935
imp 932 3936
all 3937
all 3938
all 3939
spec 971 3894 972
spec 3940 2248 3941
spec 3928 1 3942
spec 3917 3632 3943
spec 3907 0 3944
mp 897 3945 978
+ 3893 2247
= 3947 456
+ 3899 2253
= 3949 478
+ 51 3899
+ 3951 2308
= 3952 3685
imp 3950 3953
imp 897 3954
+ 3908 2263
= 3956 8
+ 51 3908
+ 3958 2315
= 3959 927
imp 3957 3960
imp 897 3961
all 3962
+ 3918 2274
= 3964 8
+ 51 3918
+ 3966 2323
= 3967 217
imp 3965 3968
imp 932 3969
all 3970
all 3971
+ 3929 96
= 3973 8
+ 51 3929
+ 3975 627
= 3976 217
imp 3974 3977
imp 932 3978
all 3979
all 3980
all 3981
spec 971 3893 972
spec 3982 2247 3983
spec 3972 1 3984
spec 3963 456 3985
spec 3955 8 3986
mp 897 3987 978
+ 51 477
+ 3989 2346
= 3990 668
imp 3724 3991
imp 473 3992
+ 51 503
+ 3994 2351
= 3995 517
imp 3730 3996
imp 473 3997
all 3998
+ 51 526
+ 4000 2357
= 4001 217
imp 3737 4002
imp 522 4003
all 4004
all 4005
+ 51 548
+ 4007 554
= 4008 217
imp 695 4009
imp 522 4010
all 4011
all 4012
all 4013
spec 570 455 583
spec 4014 1949 4015
spec 4006 54 4016
spec 3999 455 4017
spec 3993 20 4018
mp 473 4019 589
mp 3722 4020 3769
mp 3948 3988 4021
mp 3898 3946 4022
= 363 3895
+ 459 3900
= 353 4025
+ 4025 0
= 354 4027
imp 2227 4028
imp 4026 4029
= 382 8
= 383 11
imp 1175 4032
imp 4031 4033
all 4034
= 408 8
+ 408 20
= 4037 11
imp 187 4038
imp 4036 4039
all 4040
all 4041
spec 194 363 262
spec 4042 20 4043
spec 4035 3895 4044
spec 4030 2249 4045
= 353 0
+ 440 1204
+ 199 4048
+ 459 4049
+ 51 4050
+ 199 1200
+ 459 4052
+ 51 4053
+ 4051 4054
+ 4050 4053
= 4056 3894
+ 441 1217
+ 460 4058
+ 199 4059
+ 460 1214
+ 199 4061
+ 4060 4062
= 4063 3900
+ 51 4060
+ 51 4062
+ 4065 4066
= 4067 3903
imp 4064 4068
imp 897 4069
+ 442 1234
+ 461 4071
+ 460 4072
+ 461 1231
+ 460 4074
+ 4073 4075
= 4076 8
+ 51 4073
+ 51 4075
+ 4078 4079
= 4080 927
imp 4077 4081
imp 897 4082
all 4083
+ 474 1252
+ 462 4085
+ 461 4086
+ 462 1249
+ 461 4088
+ 4087 4089
= 4090 8
+ 51 4087
+ 51 4089
+ 4092 4093
= 4094 217
imp 4091 4095
imp 932 4096
all 4097
all 4098
+ 523 1996
+ 500 4100
+ 480 4101
+ 462 4102
+ 4103 96
= 4104 8
+ 51 4103
+ 4106 627
= 4107 217
imp 4105 4108
imp 932 4109
all 4110
all 4111
all 4112
spec 971 4050 972
spec 4113 4053 4114
spec 4099 1 4115
spec 4084 3894 4116
spec 4070 0 4117
mp 897 4118 978
+ 4049 4052
= 4120 3893
+ 4059 4061
= 4122 3899
+ 51 4059
+ 51 4061
+ 4124 4125
= 4126 3951
imp 4123 4127
imp 897 4128
+ 4072 4074
= 4130 8
+ 51 4072
+ 51 4074
+ 4132 4133
= 4134 927
imp 4131 4135
imp 897 4136
all 4137
+ 4086 4088
= 4139 8
+ 51 4086
+ 51 4088
+ 4141 4142
= 4143 217
imp 4140 4144
imp 932 4145
all 4146
all 4147
+ 4102 96
= 4149 8
+ 51 4102
+ 4151 627
= 4152 217
imp 4150 4153
imp 932 4154
all 4155
all 4156
all 4157
spec 971 4049 972
spec 4158 4052 4159
spec 4148 1 4160
spec 4138 3893 4161
spec 4129 8 4162
mp 897 4163 978
+ 4048 1200
= 4165 455
+ 4058 1214
= 4167 477
+ 51 4058
+ 51 1214
+ 4169 4170
= 4171 3989
imp 4168 4172
imp 897 4173
+ 4071 1231
= 4175 8
+ 51 4071
+ 51 1231
+ 4177 4178
= 4179 927
imp 4176 4180
imp 897 4181
all 4182
+ 4085 1249
= 4184 8
+ 51 4085
+ 51 1249
+ 4186 4187
= 4188 217
imp 4185 4189
imp 932 4190
all 4191
all 4192
+ 4101 96
= 4194 8
+ 51 4101
+ 4196 627
= 4197 217
imp 4195 4198
imp 932 4199
all 4200
all 4201
all 4202
spec 971 4048 972
spec 4203 1200 4204
spec 4193 1 4205
spec 4183 455 4206
spec 4174 20 4207
mp 897 4208 978
+ 1204 1199
= 4210 454
+ 1217 1213
= 4212 476
+ 55 1217
+ 4214 1381
= 4215 714
imp 4213 4216
imp 594 4217
+ 1234 1230
= 4219 8
+ 55 1234
+ 4221 1389
= 4222 517
imp 4220 4223
imp 594 4224
all 4225
+ 1252 1248
= 4227 8
+ 55 1252
+ 4229 1398
= 4230 217
imp 4228 4231
imp 613 4232
all 4233
all 4234
+ 4100 96
= 4236 8
+ 55 4100
+ 4238 627
= 4239 217
imp 4237 4240
imp 613 4241
all 4242
all 4243
all 4244
spec 643 1204 656
spec 4245 1199 4246
spec 4235 54 4247
spec 4226 454 4248
spec 4218 96 4249
mp 594 4250 662
+ 463 1198
= 4252 453
+ 481 1212
= 4254 475
+ 1427 1426
= 4256 760
imp 4255 4257
imp 594 4258
+ 507 1229
= 4260 8
+ 1435 1434
= 4262 517
imp 4261 4263
imp 594 4264
all 4265
+ 530 1247
= 4267 8
+ 1444 1443
= 4269 217
imp 4268 4270
imp 613 4271
all 4272
all 4273
+ 55 1996
+ 4275 627
= 4276 217
imp 2170 4277
imp 613 4278
all 4279
all 4280
all 4281
spec 643 463 656
spec 4282 1198 4283
spec 4274 54 4284
spec 4266 453 4285
spec 4259 111 4286
mp 594 4287 662
+ 805 1469
= 4289 804
imp 1468 4290
imp 473 4291
= 4289 517
imp 1474 4293
imp 473 4294
all 4295
= 4289 217
imp 1474 4297
imp 522 4298
all 4299
all 4300
spec 3598 54 3599
spec 4301 54 4302
spec 4296 443 4303
spec 4292 207 4304
mp 473 4305 589
mp 1468 4306 1507
mp 4253 4288 4307
mp 4211 4251 4308
mp 4166 4209 4309
mp 4121 4164 4310
mp 4057 4119 4311
= 242 4054
= 319 4051
+ 459 4060
= 352 4315
+ 4315 0
= 353 4317
imp 1524 4318
imp 4316 4319
= 381 8
= 264 0
= 382 11
imp 4322 4323
imp 4321 4324
all 4325
= 407 8
+ 407 20
= 4328 11
imp 187 4329
imp 4327 4330
all 4331
all 4332
spec 194 319 262
spec 4333 242 4334
spec 4326 4051 4335
spec 4320 4054 4336
= 352 0
+ 1208 892
+ 1207 891
= 4340 4050
+ 1220 905
= 4342 4060
+ 1224 909
= 4344 4065
imp 4343 4345
imp 897 4346
+ 1237 921
= 4348 8
+ 1241 925
= 4350 927
imp 4349 4351
imp 897 4352
all 4353
+ 1255 940
= 4355 8
+ 1259 944
= 4357 217
imp 4356 4358
imp 932 4359
all 4360
all 4361
+ 506 4100
+ 480 4363
+ 462 4364
+ 4365 96
= 4366 8
+ 51 4365
+ 4368 627
= 4369 217
imp 4367 4370
imp 932 4371
all 4372
all 4373
all 4374
spec 971 1207 972
spec 4375 891 4376
spec 4362 1 4377
spec 4354 4050 4378
spec 4347 0 4379
mp 897 4380 978
+ 1206 890
= 4382 4049
+ 1219 904
= 4384 4059
+ 1292 985
= 4386 4124
imp 4385 4387
imp 897 4388
+ 1236 920
= 4390 8
+ 1300 993
= 4392 927
imp 4391 4393
imp 897 4394
all 4395
+ 1254 939
= 4397 8
+ 1309 1002
= 4399 217
imp 4398 4400
imp 932 4401
all 4402
all 4403
+ 4364 96
= 4405 8
+ 51 4364
+ 4407 627
= 4408 217
imp 4406 4409
imp 932 4410
all 4411
all 4412
all 4413
spec 971 1206 972
spec 4414 890 4415
spec 4404 1 4416
spec 4396 4049 4417
spec 4389 8 4418
mp 897 4419 978
+ 1205 889
= 4421 4048
+ 1218 903
= 4423 4058
+ 1337 1030
= 4425 4169
imp 4424 4426
imp 897 4427
+ 1235 919
= 4429 8
+ 1345 1038
= 4431 927
imp 4430 4432
imp 897 4433
all 4434
+ 1253 938
= 4436 8
+ 1354 1047
= 4438 217
imp 4437 4439
imp 932 4440
all 4441
all 4442
+ 4363 96
= 4444 8
+ 51 4363
+ 4446 627
= 4447 217
imp 4445 4448
imp 932 4449
all 4450
all 4451
all 4452
spec 971 1205 972
spec 4453 889 4454
spec 4443 1 4455
spec 4435 4048 4456
spec 4428 20 4457
mp 897 4458 978
+ 1204 888
= 4460 1204
+ 1217 902
= 4462 1217
+ 1382 1075
= 4464 4214
imp 4463 4465
imp 473 4466
+ 1234 918
= 4468 8
+ 1390 1083
= 4470 517
imp 4469 4471
imp 473 4472
all 4473
+ 1252 937
= 4475 8
+ 1399 1092
= 4477 217
imp 4476 4478
imp 522 4479
all 4480
all 4481
+ 51 4100
+ 4483 554
= 4484 217
imp 4237 4485
imp 522 4486
all 4487
all 4488
all 4489
spec 570 1204 583
spec 4490 888 4491
spec 4482 54 4492
spec 4474 1204 4493
spec 4467 96 4494
mp 473 4495 589
+ 1427 1117
= 4497 1427
imp 2149 4498
imp 594 4499
+ 1435 1124
= 4501 517
imp 2155 4502
imp 594 4503
all 4504
+ 1444 1132
= 4506 217
imp 2162 4507
imp 613 4508
all 4509
all 4510
spec 4282 887 4283
spec 4511 54 4512
spec 4505 463 4513
spec 4500 111 4514
mp 594 4515 662
mp 2147 4516 2212
mp 4461 4496 4517
mp 4422 4459 4518
mp 4383 4420 4519
mp 4341 4381 4520
+ 459 1220
= 242 4522
+ 4522 0
= 352 4524
imp 1175 4525
imp 4523 4526
= 228 8
= 381 11
imp 1181 4529
imp 4528 4530
all 4531
= 264 8
+ 264 20
= 4534 11
imp 187 4535
imp 4533 4536
all 4537
all 4538
spec 194 245 262
spec 4539 96 4540
spec 4532 1208 4541
spec 4527 892 4542
mp 1514 4543 2901
mp 1171 4544 2967
subst 4338 4339 4051 4521 4545
mp 4314 4337 4546
= 2811 0
+ 2246 1546
+ 467 1545
= 4550 4053
+ 485 1557
= 4552 4062
+ 2257 1562
= 4554 4066
imp 4553 4555
imp 897 4556
+ 511 1572
= 4558 8
+ 2267 1577
= 4560 927
imp 4559 4561
imp 897 4562
all 4563
+ 534 1588
= 4565 8
+ 2278 1593
= 4567 217
imp 4566 4568
imp 932 4569
all 4570
all 4571
spec 2297 1545 2298
spec 4572 1 4573
spec 4564 4053 4574
spec 4557 0 4575
mp 897 4576 978
+ 466 1544
= 4578 4052
+ 484 1556
= 4580 4061
+ 598 1626
= 4582 4125
imp 4581 4583
imp 897 4584
+ 510 1571
= 4586 8
+ 607 1634
= 4588 927
imp 4587 4589
imp 897 4590
all 4591
+ 533 1587
= 4593 8
+ 617 1643
= 4595 217
imp 4594 4596
imp 932 4597
all 4598
all 4599
spec 2339 1544 2340
spec 4600 1 4601
spec 4592 4052 4602
spec 4585 8 4603
mp 897 4604 978
+ 465 1543
= 4606 1200
+ 483 1555
= 4608 1214
+ 669 1671
= 4610 4170
imp 4609 4611
imp 897 4612
+ 509 1570
= 4614 8
+ 678 1679
= 4616 927
imp 4615 4617
imp 897 4618
all 4619
+ 532 1586
= 4621 8
+ 687 1688
= 4623 217
imp 4622 4624
imp 932 4625
all 4626
all 4627
spec 2732 1543 2733
spec 4628 1 4629
spec 4620 1200 4630
spec 4613 20 4631
mp 897 4632 978
+ 464 1542
= 4634 1199
+ 482 1554
= 4636 1213
+ 715 1716
= 4638 1381
imp 4637 4639
imp 897 4640
+ 508 1569
= 4642 8
+ 724 1723
= 4644 927
imp 4643 4645
imp 897 4646
all 4647
+ 531 1585
= 4649 8
+ 733 1731
= 4651 217
imp 4650 4652
imp 932 4653
all 4654
all 4655
spec 2139 1542 2140
spec 4656 1 4657
spec 4648 1199 4658
spec 4641 96 4659
mp 897 4660 978
+ 463 1541
= 4662 1198
+ 481 1553
= 4664 1212
+ 761 1758
= 4666 1426
imp 4665 4667
imp 897 4668
+ 507 1568
= 4670 8
+ 770 1765
= 4672 927
imp 4671 4673
imp 897 4674
all 4675
+ 530 1584
= 4677 8
+ 779 1773
= 4679 217
imp 4678 4680
imp 932 4681
all 4682
all 4683
spec 2178 1541 2179
spec 4684 1 4685
spec 4676 1198 4686
spec 4669 111 4687
mp 897 4688 978
+ 805 1796
= 4690 1469
imp 594 4691
imp 473 4692
= 4690 517
imp 2189 4694
imp 473 4695
all 4696
= 4690 217
imp 2189 4698
imp 522 4699
all 4700
all 4701
spec 3598 1 3599
spec 4702 54 4703
spec 4697 54 4704
spec 4693 207 4705
mp 473 4706 589
mp 594 4707 662
mp 4663 4689 4708
mp 4635 4661 4709
mp 4607 4633 4710
mp 4579 4605 4711
mp 4551 4577 4712
= 2811 2385
imp 2810 4714
imp 2384 4715
= 230 0
+ 54 230
= 4718 11
imp 4717 4719
imp 2389 4720
all 4721
spec 2399 207 2400
spec 4722 2246 4723
spec 4716 1546 4724
mp 2382 4725 2469
mp 1833 4726 1945
subst 4548 4549 4054 4713 4727
spec 197 207 262
subst 1524 644 4054 4728 4729
mp 4313 4547 4730
subst 4047 4055 3895 4312 4731
mp 4024 4046 4732
mp 2381 4733 2558
subst 3892 3896 3797 4023 4734
mp 3869 3891 4735
mp 3072 4736 3112
subst 3796 3798 3633 3868 4737
mp 3773 3795 4738
mp 2218 4739 2613
subst 3618 3634 3415 3772 4740
mp 3617 3631 4741
subst 3414 3416 450 3616 4742
spec 197 366 262
subst 3411 3412 450 4743 4744
mp 3386 3410 4745
= 1 2973
= 1 2406
imp 3389 4748
spec 203 1 2409
spec 4749 2973 4750
= 1 1950
= 1 200
imp 3389 4753
spec 2418 1 2419
spec 4754 1950 4755
= 1 1949
= 1 2415
imp 3389 4758
spec 2428 1 2429
spec 4759 1949 4760
= 1 888
= 1 2425
imp 3389 4763
spec 2438 1 2439
spec 4764 888 4765
= 1 887
= 1 2435
imp 3389 4768
spec 2448 1 2449
spec 4769 887 4770
= 1 1
= 1 2445
imp 3389 4773
spec 2458 1 2459
spec 4774 1 4775
refl 1
law 4777
mp 4772 4776 4778
mp 4767 4771 4779
mp 4762 4766 4780
mp 4757 4761 4781
mp 4752 4756 4782
mp 4747 4751 4783
mp 3385 4746 4784
subst 437 3123 450 3384 4785
subst 437 450 428 3121 4786
mp 434 435 4787
intro 4788
mp 380 432 4789
+ 370 0
= 4791 355
imp 4792 83
all 4793
imp 4794 83
+ 390 0
= 4796 384
imp 4797 83
all 4798
imp 4799 83
+ 384 8
= 396 4801
imp 4802 83
all 4803
imp 4804 83
imp 166 4805
imp 4800 4806
+ 870 0
= 4808 410
imp 4809 83
all 4810
imp 4811 83
+ 872 0
+ 410 8
= 4813 4814
imp 4815 83
all 4816
imp 4817 83
imp 92 4818
imp 4812 4819
all 4820
+ 281 381
+ 4822 272
+ 4823 230
+ 4824 0
= 4825 96
imp 4826 83
all 4827
imp 4828 83
+ 4824 20
+ 4830 0
= 4831 119
imp 4832 83
all 4833
imp 4834 83
imp 92 4835
imp 4829 4836
all 4837
all 4838
spec 128 427 262
spec 4839 365 4840
spec 4821 147 4841
spec 4807 8 4842
= 112 8
imp 4844 83
all 4845
imp 4846 83
+ 369 0
= 4848 354
imp 4849 83
all 4850
imp 4851 83
+ 389 0
= 4853 383
imp 4854 83
all 4855
imp 4856 83
= 253 8
imp 4858 83
all 4859
imp 4860 83
+ 383 8
= 4796 4862
imp 4863 83
all 4864
imp 4865 83
imp 4861 4866
imp 4857 4867
+ 869 0
= 4869 409
imp 4870 83
all 4871
imp 4872 83
+ 1187 0
+ 409 8
= 4874 4875
imp 4876 83
all 4877
imp 4878 83
imp 92 4879
imp 4873 4880
all 4881
+ 4823 0
= 4883 96
imp 4884 83
all 4885
imp 4886 83
+ 4823 20
+ 4888 0
= 4889 119
imp 4890 83
all 4891
imp 4892 83
imp 92 4893
imp 4887 4894
all 4895
all 4896
spec 128 426 262
spec 4897 364 4898
spec 4882 96 4899
spec 4868 0 4900
+ 242 0
= 4902 96
imp 4903 83
all 4904
imp 4905 83
+ 368 0
= 4907 353
imp 4908 83
all 4909
imp 4910 83
+ 388 0
= 4912 382
imp 4913 83
all 4914
imp 4915 83
= 229 8
imp 4917 83
all 4918
imp 4919 83
+ 382 8
= 4853 4921
imp 4922 83
all 4923
imp 4924 83
imp 4920 4925
imp 4916 4926
+ 868 0
= 4928 408
imp 4929 83
all 4930
imp 4931 83
+ 1530 0
+ 408 8
= 4933 4934
imp 4935 83
all 4936
imp 4937 83
imp 92 4938
imp 4932 4939
all 4940
+ 4822 0
= 4942 96
imp 4943 83
all 4944
imp 4945 83
+ 4822 20
+ 4947 0
= 4948 119
imp 4949 83
all 4950
imp 4951 83
imp 92 4952
imp 4946 4953
all 4954
all 4955
spec 128 425 262
spec 4956 363 4957
spec 4941 245 4958
spec 4927 20 4959
+ 271 0
= 4961 228
imp 4962 83
all 4963
imp 4964 83
+ 206 0
= 4966 352
imp 4967 83
all 4968
imp 4969 83
= 237 381
imp 4971 83
all 4972
imp 4973 83
+ 319 0
= 4975 8
imp 4976 83
all 4977
imp 4978 83
+ 381 8
= 4912 4980
imp 4981 83
all 4982
imp 4983 83
imp 4979 4984
imp 4974 4985
+ 269 0
= 4987 407
imp 4988 83
all 4989
imp 4990 83
+ 1848 0
+ 407 8
= 4992 4993
imp 4994 83
all 4995
imp 4996 83
imp 92 4997
imp 4991 4998
all 4999
+ 281 0
= 5001 96
imp 5002 83
all 5003
imp 5004 83
+ 281 20
+ 5006 0
= 5007 119
imp 5008 83
all 5009
imp 5010 83
imp 92 5011
imp 5005 5012
all 5013
all 5014
spec 128 207 262
spec 5015 319 5016
spec 5000 263 5017
spec 4986 242 5018
= 207 319
= 237 8
imp 5021 83
all 5022
imp 5023 83
imp 2810 5024
spec 94 207 262
spec 5025 319 5026
= 0 352
refl 319
law 5029
subst 5028 319 207 262 5030
mp 5020 5027 5031
mp 4970 5019 5032
imp 1836 4979
spec 94 263 262
spec 5034 242 5035
mp 333 5036 262
mp 4965 5033 5037
mp 4911 4960 5038
= 245 20
imp 1518 4920
spec 94 245 262
spec 5041 20 5042
refl 20
law 5044
subst 251 20 245 262 5045
mp 5040 5043 5046
mp 4906 5039 5047
mp 4852 4901 5048
imp 1175 4861
spec 94 96 262
spec 5050 0 5051
= 0 8
refl 0
law 5054
subst 5053 0 96 262 5055
mp 2227 5052 5056
mp 4847 5049 5057
mp 4795 4843 5058
mp 178 5059 262
mp 376 4790 5060
mp 362 367 5061
intro 5062
mp 349 351 5063
mp 92 348 5064
+ 258 0
= 5066 8
imp 5067 83
all 5068
imp 5069 83
imp 5070 83
imp 5071 344
spec 184 8 262
spec 5072 0 5073
+ 370 8
s 5075
+ 5076 0
= 5077 5075
imp 5078 83
all 5079
imp 5080 83
+ 427 0
spec 143 5082 262
+ 355 130
+ 5084 0
= 5085 5075
imp 5086 83
all 5087
imp 5088 83
= 5077 5084
imp 5090 83
all 5091
imp 5092 83
+ 390 20
s 5094
+ 5095 0
+ 384 258
= 5096 5097
imp 5098 83
all 5099
imp 5100 83
+ 5097 0
= 5102 8
imp 5103 83
all 5104
imp 5105 83
= 5096 8
imp 5107 83
all 5108
imp 5109 83
imp 5106 5110
imp 5101 5111
+ 870 96
s 5113
+ 5114 0
= 5115 20
imp 5116 83
all 5117
imp 5118 83
= 5115 8
imp 5120 83
all 5121
imp 5122 83
imp 92 5123
imp 5119 5124
all 5125
+ 365 9
s 5082
spec 109 5128 262
spec 5126 5127 5129
spec 5112 5082 5130
+ 5128 1
= 5132 5127
spec 5091 1 262
+ 5076 1
= 5135 0
= 0 5084
= 5084 0
+ 438 466
+ 51 5139
+ 3633 5140
+ 3632 5139
= 5142 449
+ 439 484
+ 3637 5144
= 5145 491
+ 51 5144
+ 3640 5147
= 5148 496
imp 5146 5149
imp 594 5150
+ 440 510
+ 3645 5152
= 5153 8
+ 51 5152
+ 3648 5155
= 5156 517
imp 5154 5157
imp 594 5158
all 5159
+ 441 533
+ 3654 5161
= 5162 8
+ 51 5161
+ 3657 5164
= 5165 217
imp 5163 5166
imp 613 5167
all 5168
all 5169
spec 3674 5139 3675
spec 5170 54 5171
spec 5160 449 5172
spec 5151 0 5173
mp 594 5174 662
+ 55 484
+ 3685 5176
= 5177 600
imp 596 5178
imp 473 5179
+ 55 510
+ 3692 5181
= 5182 517
imp 605 5183
imp 473 5184
all 5185
+ 55 533
+ 3700 5187
= 5188 217
imp 615 5189
imp 522 5190
all 5191
all 5192
spec 3714 466 3715
spec 5193 54 5194
spec 5186 448 5195
spec 5180 8 5196
mp 473 5197 589
mp 592 5198 850
mp 5143 5175 5199
= 9 5140
= 5084 3776
imp 863 5202
imp 3775 5203
= 5097 11
imp 2243 5205
imp 3780 5206
all 5207
spec 3791 9 3792
spec 5208 3633 5209
spec 5204 5140 5210
mp 3773 5211 4738
= 2244 0
+ 2246 1952
+ 467 1951
= 5215 5139
+ 485 1959
= 5217 5144
+ 2257 1963
= 5219 5147
imp 5218 5220
imp 897 5221
+ 511 1971
= 5223 8
+ 2267 1975
= 5225 927
imp 5224 5226
imp 897 5227
all 5228
+ 534 1984
= 5230 8
+ 2278 1988
= 5232 217
imp 5231 5233
imp 932 5234
all 5235
all 5236
spec 2297 1951 2298
spec 5237 1 5238
spec 5229 5139 5239
spec 5222 0 5240
mp 897 5241 978
+ 598 2022
= 5243 5176
imp 3021 5244
imp 473 5245
+ 607 2030
= 5247 517
imp 3028 5248
imp 473 5249
all 5250
+ 617 2039
= 5252 217
imp 3036 5253
imp 522 5254
all 5255
all 5256
spec 3477 1950 3478
spec 5257 54 5258
spec 5251 466 5259
spec 5246 8 5260
mp 473 5261 589
mp 3019 5262 3069
mp 5216 5242 5263
= 2244 2385
imp 187 5265
imp 2384 5266
= 1484 11
imp 2227 5268
imp 2389 5269
all 5270
spec 2399 8 2400
spec 5271 2246 5272
spec 5267 1952 5273
mp 2382 5274 2469
mp 2218 5275 2613
subst 5213 5214 5140 5264 5276
spec 197 8 262
subst 863 2971 5140 5277 5278
mp 5201 5212 5279
subst 5138 5141 450 5200 5280
refl 5127
law 5282
subst 5137 5127 450 5281 5283
= 5128 450
= 5076 3387
= 5135 3390
imp 3389 5287
imp 5286 5288
= 5095 8
+ 5095 1
= 5291 11
imp 3389 5292
imp 5290 5293
all 5294
= 5114 8
+ 5114 20
= 5297 11
imp 187 5298
imp 5296 5299
all 5300
all 5301
spec 194 5128 262
spec 5302 1 5303
spec 5295 450 5304
spec 5289 3122 5305
= 5076 0
+ 54 5082
+ 54 5075
= 5309 0
= 5082 3415
= 5075 0
= 5309 2385
imp 5312 5313
imp 2384 5314
= 5094 0
+ 54 5094
= 5317 11
imp 5316 5318
imp 2389 5319
all 5320
spec 2399 5082 2400
spec 5321 2246 5322
spec 5315 3415 5323
mp 2382 5324 2469
+ 458 2974
+ 457 2973
= 5327 457
+ 479 2978
= 5329 479
+ 493 2981
= 5331 3421
imp 5330 5332
imp 473 5333
+ 505 2986
= 5335 8
+ 514 2989
= 5337 517
imp 5336 5338
imp 473 5339
all 5340
+ 528 2995
= 5342 8
+ 537 2998
= 5344 217
imp 5343 5345
imp 522 5346
all 5347
all 5348
spec 561 2973 584
spec 5349 54 5350
spec 5341 457 5351
spec 5334 0 5352
mp 473 5353 589
+ 597 3022
= 5355 597
imp 3684 5356
imp 594 5357
+ 606 3029
= 5359 517
imp 3691 5360
imp 594 5361
all 5362
+ 616 3037
= 5364 217
imp 3699 5365
imp 613 5366
all 5367
all 5368
spec 634 1950 657
spec 5369 54 5370
spec 5363 456 5371
spec 5358 8 5372
mp 594 5373 662
mp 3682 5374 3770
mp 5328 5354 5375
= 5075 858
imp 88 5377
imp 856 5378
= 5094 11
imp 187 5380
imp 862 5381
all 5382
spec 877 0 878
spec 5383 458 5384
spec 5379 2974 5385
mp 854 5386 2969
mp 3072 5387 3112
subst 5312 5326 3415 5376 5388
mp 5311 5325 5389
subst 5310 3416 450 3616 5390
spec 197 5082 262
subst 5307 5308 450 5391 5392
mp 5285 5306 5393
mp 3385 5394 4784
subst 5136 3123 450 3384 5395
subst 5136 450 5127 5284 5396
mp 5133 5134 5397
intro 5398
mp 5093 5131 5399
+ 355 0
= 5401 370
imp 5402 83
all 5403
imp 5404 83
+ 384 0
= 5406 390
imp 5407 83
all 5408
imp 5409 83
+ 390 8
= 5102 5411
imp 5412 83
all 5413
imp 5414 83
imp 5070 5415
imp 5410 5416
+ 410 0
= 5418 870
imp 5419 83
all 5420
imp 5421 83
+ 3786 0
+ 870 8
= 5423 5424
imp 5425 83
all 5426
imp 5427 83
imp 92 5428
imp 5422 5429
all 5430
+ 272 230
+ 5432 284
+ 5433 206
+ 5434 111
+ 5435 0
= 5436 96
imp 5437 83
all 5438
imp 5439 83
+ 5435 20
+ 5441 0
= 5442 119
imp 5443 83
all 5444
imp 5445 83
imp 92 5446
imp 5440 5447
all 5448
all 5449
spec 128 365 262
spec 5450 427 5451
spec 5431 9 5452
spec 5417 0 5453
= 11 111
imp 5455 83
all 5456
imp 5457 83
+ 354 0
= 5459 369
imp 5460 83
all 5461
imp 5462 83
+ 383 0
= 5464 389
imp 5465 83
all 5466
imp 5467 83
+ 389 8
= 5406 5469
imp 5470 83
all 5471
imp 5472 83
imp 92 5473
imp 5468 5474
+ 409 0
= 5476 869
imp 5477 83
all 5478
imp 5479 83
+ 3882 0
+ 869 8
= 5481 5482
imp 5483 83
all 5484
imp 5485 83
imp 92 5486
imp 5480 5487
all 5488
+ 5434 0
= 5490 96
imp 5491 83
all 5492
imp 5493 83
+ 5434 20
+ 5495 0
= 5496 119
imp 5497 83
all 5498
imp 5499 83
imp 92 5500
imp 5494 5501
all 5502
all 5503
spec 128 364 262
spec 5504 426 5505
spec 5489 0 5506
spec 5475 96 5507
= 97 242
imp 5509 83
all 5510
imp 5511 83
+ 353 0
= 5513 368
imp 5514 83
all 5515
imp 5516 83
+ 382 0
= 5518 388
imp 5519 83
all 5520
imp 5521 83
+ 388 8
= 5464 5523
imp 5524 83
all 5525
imp 5526 83
imp 4847 5527
imp 5522 5528
+ 408 0
= 5530 868
imp 5531 83
all 5532
imp 5533 83
+ 4037 0
+ 868 8
= 5535 5536
imp 5537 83
all 5538
imp 5539 83
imp 92 5540
imp 5534 5541
all 5542
+ 5433 0
= 5544 96
imp 5545 83
all 5546
imp 5547 83
+ 5433 20
+ 5549 0
= 5550 119
imp 5551 83
all 5552
imp 5553 83
imp 92 5554
imp 5548 5555
all 5556
all 5557
spec 128 363 262
spec 5558 425 5559
spec 5543 20 5560
spec 5529 245 5561
= 229 271
imp 5563 83
all 5564
imp 5565 83
+ 352 0
= 5567 206
imp 5568 83
all 5569
imp 5570 83
+ 381 0
= 5572 230
imp 5573 83
all 5574
imp 5575 83
+ 264 0
= 5577 8
imp 5578 83
all 5579
imp 5580 83
+ 230 8
= 5518 5582
imp 5583 83
all 5584
imp 5585 83
imp 5581 5586
imp 5576 5587
+ 407 0
= 5589 269
imp 5590 83
all 5591
imp 5592 83
+ 4328 0
+ 269 8
= 5594 5595
imp 5596 83
all 5597
imp 5598 83
imp 92 5599
imp 5593 5600
all 5601
+ 5432 0
= 5603 96
imp 5604 83
all 5605
imp 5606 83
+ 5432 20
+ 5608 0
= 5609 119
imp 5610 83
all 5611
imp 5612 83
imp 92 5613
imp 5607 5614
all 5615
all 5616
spec 128 319 262
spec 5617 207 5618
spec 5602 242 5619
spec 5588 263 5620
= 5572 8
imp 5622 83
all 5623
imp 5624 83
imp 4338 5625
spec 94 319 262
spec 5626 207 5627
mp 332 5628 262
mp 5571 5621 5629
= 242 263
imp 1524 5581
spec 94 242 262
spec 5632 263 5633
= 0 271
refl 263
law 5636
subst 5635 263 242 262 5637
mp 5631 5634 5638
mp 5566 5630 5639
mp 5517 5562 5640
imp 2227 4847
spec 94 20 262
spec 5642 245 5643
mp 324 5644 262
mp 5512 5641 5645
mp 5463 5508 5646
spec 94 0 262
spec 93 96 5648
mp 251 5649 262
mp 5458 5647 5650
mp 5405 5454 5651
mp 166 5652 262
mp 5089 5400 5653
mp 5081 5083 5654
intro 5655
mp 182 5074 5656
mp 158 5065 5657
intro 5658
intro 5659
intro 5660
intro 5661
gen 5662
gen 5663
gen 5664
gen 5665
gen 5666
gen 5667
spec 340 230 5668
spec 331 207 5669
spec 318 96 5670
spec 305 20 5671
spec 292 8 5672
spec 279 0 5673
mp 267 5674 262
mp 265 5675 262
mp 243 5676 262
mp 251 5677 262
intro 5678
= 268 264
= 280 272
= 229 269
= 4987 230
imp 5683 83
all 5684
imp 5685 83
= 10 206
imp 5687 83
all 5688
imp 5689 83
imp 5686 5690
imp 5682 5691
imp 5681 5692
+ 272 8
= 5694 284
= 5577 281
= 5001 269
imp 5697 83
all 5698
imp 5699 83
imp 5700 178
imp 5696 5701
imp 5695 5702
all 5703
+ 284 8
= 5705 296
= 131 294
+ 294 0
= 5708 96
imp 5709 83
all 5710
imp 5711 83
imp 5712 178
imp 5707 5713
imp 5706 5714
all 5715
all 5716
+ 258 8
= 5718 309
= 131 307
imp 116 178
imp 5720 5721
imp 5719 5722
all 5723
all 5724
all 5725
= 5718 245
= 131 111
imp 5728 5721
imp 5727 5729
all 5730
all 5731
all 5732
all 5733
imp 105 83
= 10 96
imp 5736 83
all 5737
imp 5738 83
imp 5735 5739
spec 180 8 262
spec 5740 0 5741
+ 245 20
+ 5743 207
+ 5744 96
+ 5745 8
s 5746
+ 5747 0
= 5748 5746
imp 5749 83
all 5750
imp 5751 83
+ 5718 111
+ 5753 20
+ 5754 0
spec 143 5755 262
+ 242 5718
+ 5757 111
+ 5758 20
+ 5759 0
= 5760 5746
imp 5761 83
all 5762
imp 5763 83
= 5748 5759
imp 5765 83
all 5766
imp 5767 83
+ 266 206
+ 5769 111
+ 5770 20
s 5771
+ 5772 0
+ 228 5743
+ 5774 207
+ 5775 96
= 5773 5776
imp 5777 83
all 5778
imp 5779 83
+ 5776 0
= 5781 8
imp 5782 83
all 5783
imp 5784 83
= 5773 8
imp 5786 83
all 5787
imp 5788 83
imp 5785 5789
imp 5780 5790
+ 268 230
+ 5792 207
+ 5793 96
s 5794
+ 5795 0
= 5796 20
imp 5797 83
all 5798
imp 5799 83
= 5796 8
imp 5801 83
all 5802
imp 5803 83
imp 92 5804
imp 5800 5805
all 5806
+ 245 131
+ 5808 96
+ 5809 8
s 5755
spec 109 5811 262
spec 5807 5810 5812
spec 5791 5755 5813
+ 5811 1
= 5815 5810
spec 5766 1 262
+ 5747 1
= 5818 0
+ 441 443
+ 440 5820
+ 439 5821
+ 438 5822
+ 55 5823
= 0 5759
= 5759 0
+ 459 5822
+ 55 5827
+ 461 1
+ 460 5829
+ 199 5830
+ 438 5831
+ 51 5832
+ 5828 5833
+ 5827 5832
= 5835 5823
+ 55 3893
+ 51 2247
+ 5837 5838
+ 55 456
= 5839 5840
imp 3948 5841
imp 594 5842
= 3949 8
+ 55 3899
+ 5845 2308
= 5846 517
imp 5844 5847
imp 594 5848
all 5849
+ 55 3908
+ 5851 2315
= 5852 217
imp 3957 5853
imp 613 5854
all 5855
all 5856
+ 3918 96
= 5858 8
+ 55 3918
+ 5860 627
= 5861 217
imp 5859 5862
imp 613 5863
all 5864
all 5865
all 5866
spec 643 5827 656
spec 5867 5832 5868
spec 5857 54 5869
spec 5850 5823 5870
spec 5843 0 5871
mp 594 5872 662
+ 5822 5831
= 5874 5822
+ 51 455
+ 55 1949
+ 5876 5877
+ 55 455
= 5878 5879
imp 3722 5880
imp 473 5881
= 3723 8
= 3990 517
imp 5883 5884
imp 473 5885
all 5886
= 3995 217
imp 3730 5888
imp 522 5889
all 5890
all 5891
+ 526 96
= 5893 8
+ 4000 554
= 5895 217
imp 5894 5896
imp 522 5897
all 5898
all 5899
all 5900
spec 570 5822 583
spec 5901 5831 5902
spec 5892 54 5903
spec 5887 5822 5904
spec 5882 8 5905
mp 473 5906 589
+ 5821 5830
= 5908 5821
+ 55 454
+ 51 888
+ 5910 5911
= 5912 5910
imp 1071 5913
imp 594 5914
= 1072 8
= 3749 517
imp 5916 5917
imp 594 5918
all 5919
= 3753 217
imp 1081 5921
imp 613 5922
all 5923
all 5924
+ 525 96
= 5926 8
+ 732 627
= 5928 217
imp 5927 5929
imp 613 5930
all 5931
all 5932
all 5933
spec 643 5821 656
spec 5934 5830 5935
spec 5925 54 5936
spec 5920 5821 5937
spec 5915 20 5938
mp 594 5939 662
+ 5820 5829
= 5941 5820
+ 55 453
+ 51 887
+ 5943 5944
= 5945 5943
imp 1114 5946
imp 594 5947
= 1115 8
= 1118 517
imp 5949 5950
imp 594 5951
all 5952
= 1125 217
imp 1123 5954
imp 613 5955
all 5956
all 5957
+ 524 96
= 5959 8
+ 778 627
= 5961 217
imp 5960 5962
imp 613 5963
all 5964
all 5965
all 5966
spec 643 5820 656
spec 5967 5829 5968
spec 5958 54 5969
spec 5953 5820 5970
spec 5948 96 5971
mp 594 5972 662
spec 1149 111 1162
mp 594 5974 662
mp 1144 5975 840
mp 5942 5973 5976
mp 5909 5940 5977
mp 5875 5907 5978
mp 5836 5873 5979
= 8 5833
= 5809 5828
+ 438 3893
= 5758 5983
+ 5983 0
= 5759 5985
imp 187 5986
imp 5984 5987
= 5775 8
= 5776 11
imp 2227 5990
imp 5989 5991
all 5992
+ 264 266
+ 5994 206
= 5995 8
+ 5995 20
= 5997 11
imp 187 5998
imp 5996 5999
all 6000
all 6001
spec 194 5809 262
spec 6002 8 6003
spec 5993 5828 6004
spec 5988 5833 6005
= 5758 0
+ 460 5820
+ 439 6008
+ 459 6009
+ 55 6010
+ 440 5829
+ 199 6012
+ 459 6013
+ 51 6014
+ 6011 6015
+ 6010 6014
= 6017 5827
+ 461 453
+ 440 6019
+ 199 6020
+ 6021 2622
= 6022 3893
+ 55 6021
+ 51 2622
+ 6024 6025
= 6026 5837
imp 6023 6027
imp 594 6028
+ 462 475
+ 441 6030
+ 460 6031
+ 6032 2630
= 6033 8
+ 55 6032
+ 6035 2673
= 6036 517
imp 6034 6037
imp 594 6038
all 6039
+ 480 501
+ 442 6041
+ 461 6042
+ 6043 2641
= 6044 8
+ 55 6043
+ 6046 2680
= 6047 217
imp 6045 6048
imp 613 6049
all 6050
all 6051
+ 506 524
+ 474 6053
+ 462 6054
+ 6055 96
= 6056 8
+ 55 6055
+ 6058 627
= 6059 217
imp 6057 6060
imp 613 6061
all 6062
all 6063
all 6064
spec 643 6010 656
spec 6065 6014 6066
spec 6052 54 6067
spec 6040 5827 6068
spec 6029 0 6069
mp 594 6070 662
+ 6009 6013
= 6072 5822
+ 6020 2621
= 6074 455
+ 51 6020
+ 51 2621
+ 6076 6077
= 6078 5876
imp 6075 6079
imp 897 6080
+ 6031 2629
= 6082 8
+ 51 6031
+ 6084 2704
= 6085 927
imp 6083 6086
imp 897 6087
all 6088
+ 6042 2640
= 6090 8
+ 51 6042
+ 6092 2711
= 6093 217
imp 6091 6094
imp 932 6095
all 6096
all 6097
+ 6054 96
= 6099 8
+ 51 6054
+ 6101 627
= 6102 217
imp 6100 6103
imp 932 6104
all 6105
all 6106
all 6107
spec 971 6009 972
spec 6108 6013 6109
spec 6098 1 6110
spec 6089 5822 6111
spec 6081 8 6112
mp 897 6113 978
+ 6008 6012
= 6115 5821
+ 6019 2620
= 6117 454
+ 55 6019
+ 51 2620
+ 6119 6120
= 6121 5910
imp 6118 6122
imp 594 6123
+ 6030 2628
= 6125 8
+ 55 6030
+ 6127 2743
= 6128 517
imp 6126 6129
imp 594 6130
all 6131
+ 6041 2639
= 6133 8
+ 55 6041
+ 6135 2750
= 6136 217
imp 6134 6137
imp 613 6138
all 6139
all 6140
+ 6053 96
= 6142 8
+ 55 6053
+ 6144 627
= 6145 217
imp 6143 6146
imp 613 6147
all 6148
all 6149
all 6150
spec 643 6008 656
spec 6151 6012 6152
spec 6141 54 6153
spec 6132 5821 6154
spec 6124 20 6155
mp 594 6156 662
+ 51 453
+ 55 887
+ 6158 6159
= 6160 5943
imp 1114 6161
imp 473 6162
+ 51 475
+ 6164 2770
= 6165 517
imp 5949 6166
imp 473 6167
all 6168
+ 51 501
+ 6170 2775
= 6171 217
imp 1123 6172
imp 522 6173
all 6174
all 6175
+ 51 524
+ 6177 554
= 6178 217
imp 5960 6179
imp 522 6180
all 6181
all 6182
all 6183
spec 570 5820 583
spec 6184 5829 6185
spec 6176 54 6186
spec 6169 5820 6187
spec 6163 96 6188
mp 473 6189 589
mp 5942 6190 5976
mp 6116 6157 6191
mp 6073 6114 6192
mp 6018 6071 6193
= 96 6015
= 5808 6011
+ 438 6021
= 5757 6197
+ 6197 0
= 5758 6199
imp 1175 6200
imp 6198 6201
= 5774 8
= 5775 11
imp 1181 6204
imp 6203 6205
all 6206
= 5994 8
+ 5994 20
= 6209 11
imp 187 6210
imp 6208 6211
all 6212
all 6213
spec 194 5808 262
spec 6214 96 6215
spec 6207 6011 6216
spec 6202 6015 6217
= 5757 0
+ 441 54
+ 460 6220
+ 199 6221
+ 459 6222
+ 51 6223
+ 461 54
+ 460 6225
+ 439 6226
+ 459 6227
+ 55 6228
+ 6224 6229
+ 6223 6228
= 6231 6010
+ 440 464
+ 199 6233
+ 4052 6234
= 6235 6021
+ 51 4052
+ 55 6234
+ 6237 6238
= 6239 6024
imp 6236 6240
imp 473 6241
+ 441 482
+ 460 6243
+ 4061 6244
= 6245 8
+ 55 6244
+ 4125 6247
= 6248 517
imp 6246 6249
imp 473 6250
all 6251
+ 442 508
+ 461 6253
+ 4074 6254
= 6255 8
+ 55 6254
+ 4133 6257
= 6258 217
imp 6256 6259
imp 522 6260
all 6261
all 6262
+ 4088 96
= 6264 8
+ 4142 554
= 6266 217
imp 6265 6267
imp 522 6268
all 6269
all 6270
all 6271
spec 570 6223 583
spec 6272 6228 6273
spec 6263 54 6274
spec 6252 6010 6275
spec 6242 0 6276
mp 473 6277 589
+ 6222 6227
= 6279 6009
+ 1200 6233
= 6281 6020
+ 51 1200
+ 51 6233
+ 6283 6284
= 6285 6076
imp 6282 6286
imp 897 6287
+ 1214 6243
= 6289 8
+ 51 6243
+ 4170 6291
= 6292 927
imp 6290 6293
imp 897 6294
all 6295
+ 1231 6253
= 6297 8
+ 51 6253
+ 4178 6299
= 6300 217
imp 6298 6301
imp 932 6302
all 6303
all 6304
+ 1249 96
= 6306 8
+ 4187 627
= 6308 217
imp 6307 6309
imp 932 6310
all 6311
all 6312
all 6313
spec 971 6222 972
spec 6314 6227 6315
spec 6305 1 6316
spec 6296 6009 6317
spec 6288 8 6318
mp 897 6319 978
+ 6221 6226
= 6321 6008
+ 1199 464
= 6323 6019
+ 51 1199
+ 55 464
+ 6325 6326
= 6327 6119
imp 6324 6328
imp 473 6329
+ 1213 482
= 6331 8
+ 55 482
+ 1381 6333
= 6334 517
imp 6332 6335
imp 473 6336
all 6337
+ 1230 508
= 6339 8
+ 55 508
+ 1389 6341
= 6342 217
imp 6340 6343
imp 522 6344
all 6345
all 6346
+ 1248 96
= 6348 8
+ 1398 554
= 6350 217
imp 6349 6351
imp 522 6352
all 6353
all 6354
all 6355
spec 570 6221 583
spec 6356 6226 6357
spec 6347 54 6358
spec 6338 6008 6359
spec 6330 20 6360
mp 473 6361 589
+ 6220 6225
= 6363 5820
+ 51 1198
+ 51 463
+ 6365 6366
= 6367 6158
imp 1423 6368
imp 897 6369
= 1424 8
+ 1426 761
= 6372 927
imp 6371 6373
imp 897 6374
all 6375
+ 1434 770
= 6377 217
imp 1433 6378
imp 932 6379
all 6380
all 6381
+ 1247 96
= 6383 8
+ 1443 627
= 6385 217
imp 6384 6386
imp 932 6387
all 6388
all 6389
all 6390
spec 971 6220 972
spec 6391 6225 6392
spec 6382 1 6393
spec 6376 5820 6394
spec 6370 96 6395
mp 897 6396 978
spec 1473 111 1496
mp 594 6398 662
mp 1468 6399 1507
mp 6364 6397 6400
mp 6322 6362 6401
mp 6280 6320 6402
mp 6232 6278 6403
= 131 6229
= 245 6224
= 242 4053
= 5718 0
+ 4053 0
= 5757 6409
imp 6408 6410
imp 6407 6411
= 5743 0
= 5774 11
imp 6413 6414
imp 4528 6415
all 6416
spec 4539 131 4540
spec 6417 6224 6418
spec 6412 6229 6419
+ 199 6226
+ 459 6421
+ 51 6422
+ 441 1
+ 460 6424
+ 199 6425
+ 459 6426
+ 51 6427
+ 6423 6428
+ 6422 6427
= 6430 6223
+ 51 466
+ 51 1544
+ 6432 6433
= 6434 6237
imp 4579 6435
imp 897 6436
= 4580 8
= 4582 927
imp 6438 6439
imp 897 6440
all 6441
= 4588 217
imp 4587 6443
imp 932 6444
all 6445
all 6446
+ 533 96
= 6448 8
+ 617 627
= 6450 217
imp 6449 6451
imp 932 6452
all 6453
all 6454
all 6455
spec 971 6422 972
spec 6456 6427 6457
spec 6447 1 6458
spec 6442 6223 6459
spec 6437 0 6460
mp 897 6461 978
+ 6421 6426
= 6463 6222
+ 51 465
+ 51 1543
+ 6465 6466
= 6467 6283
imp 4607 6468
imp 897 6469
= 4608 8
= 4610 927
imp 6471 6472
imp 897 6473
all 6474
= 4616 217
imp 4615 6476
imp 932 6477
all 6478
all 6479
+ 532 96
= 6481 8
+ 687 627
= 6483 217
imp 6482 6484
imp 932 6485
all 6486
all 6487
all 6488
spec 971 6421 972
spec 6489 6426 6490
spec 6480 1 6491
spec 6475 6222 6492
spec 6470 8 6493
mp 897 6494 978
+ 6226 6425
= 6496 6221
+ 51 464
+ 51 1542
+ 6498 6499
= 6500 6325
imp 4635 6501
imp 897 6502
= 4636 8
= 4638 927
imp 6504 6505
imp 897 6506
all 6507
= 4644 217
imp 4643 6509
imp 932 6510
all 6511
all 6512
+ 531 96
= 6514 8
+ 733 627
= 6516 217
imp 6515 6517
imp 932 6518
all 6519
all 6520
all 6521
spec 971 6226 972
spec 6522 6425 6523
spec 6513 1 6524
spec 6508 6221 6525
spec 6503 20 6526
mp 897 6527 978
+ 6225 6424
= 6529 6220
+ 51 1541
+ 6366 6531
= 6532 6365
imp 4663 6533
imp 897 6534
= 4664 8
= 4666 927
imp 6536 6537
imp 897 6538
all 6539
= 4672 217
imp 4671 6541
imp 932 6542
all 6543
all 6544
+ 530 96
= 6546 8
+ 779 627
= 6548 217
imp 6547 6549
imp 932 6550
all 6551
all 6552
all 6553
spec 971 6225 972
spec 6554 6424 6555
spec 6545 1 6556
spec 6540 6220 6557
spec 6535 96 6558
mp 897 6559 978
spec 4693 111 4705
mp 473 6561 589
mp 594 6562 662
mp 6530 6560 6563
mp 6497 6528 6564
mp 6464 6495 6565
mp 6431 6462 6566
= 111 6428
= 54 6423
+ 467 0
= 644 6570
imp 1181 6571
imp 2404 6572
spec 2815 6423 2816
spec 6573 6428 6574
= 54 6422
spec 2408 6422 2410
= 54 6421
spec 2414 6421 2420
= 54 6226
spec 2424 6226 2430
= 54 6225
spec 2434 6225 2440
spec 2444 54 2450
mp 2452 6584 2463
mp 6582 6583 6585
mp 6580 6581 6586
mp 6578 6579 6587
mp 6576 6577 6588
mp 6569 6575 6589
= 0 1545
= 1545 0
+ 1 6427
= 1865 5
= 1544 0
+ 1 6426
= 1869 5
= 1543 0
+ 1 6425
= 1873 5
= 1542 0
+ 1 6424
= 1877 5
= 1541 0
= 1541 2
refl 6424
law 6606
subst 6605 441 111 2851 6607
subst 6604 2841 111 2843 6608
refl 6602
law 6610
subst 6603 6424 111 6609 6611
+ 0 1541
= 1542 6613
refl 6425
law 6615
subst 6614 460 1 1906 6616
subst 6601 6602 2823 6612 6617
subst 6601 2823 111 2824 6618
refl 6599
law 6620
subst 6600 6425 111 6619 6621
+ 0 1542
= 1543 6623
refl 6426
law 6625
subst 6624 199 1 1917 6626
subst 6598 6599 2823 6622 6627
subst 6598 2823 111 2824 6628
refl 6596
law 6630
subst 6597 6426 111 6629 6631
+ 0 1543
= 1544 6633
refl 6427
law 6635
subst 6634 459 1 1928 6636
subst 6595 6596 2823 6632 6637
subst 6595 2823 111 2824 6638
refl 6593
law 6640
subst 6594 6427 111 6639 6641
+ 0 1544
= 1545 6643
refl 6428
law 6645
subst 6644 51 1 1939 6646
subst 6592 6593 2823 6642 6647
subst 6592 2823 111 2824 6648
subst 6591 6428 111 6649 6646
mp 6568 6590 6650
subst 2619 6429 6224 6567 6651
subst 1518 2390 6224 6652 2900
mp 6406 6420 6653
+ 51 6228
+ 459 5831
+ 55 6656
+ 6655 6657
+ 6228 6656
= 6659 6228
+ 6234 1950
= 6661 6234
+ 51 6234
+ 55 1950
+ 6663 6664
= 6665 6238
imp 6662 6666
imp 473 6667
+ 6244 1958
= 6669 8
+ 51 6244
+ 6671 2022
= 6672 517
imp 6670 6673
imp 473 6674
all 6675
+ 6254 1970
= 6677 8
+ 51 6254
+ 6679 2030
= 6680 217
imp 6678 6681
imp 522 6682
all 6683
all 6684
+ 474 531
+ 462 6686
+ 6687 96
= 6688 8
+ 51 6687
+ 6690 554
= 6691 217
imp 6689 6692
imp 522 6693
all 6694
all 6695
all 6696
spec 570 6228 583
spec 6697 6656 6698
spec 6685 54 6699
spec 6676 6228 6700
spec 6668 0 6701
mp 473 6702 589
+ 6227 5831
= 6704 6227
+ 6233 1949
= 6706 6233
+ 51 1949
+ 6284 6708
= 6709 6284
imp 6707 6710
imp 897 6711
+ 6243 1957
= 6713 8
+ 6291 2066
= 6715 927
imp 6714 6716
imp 897 6717
all 6718
+ 6253 1969
= 6720 8
+ 6299 2073
= 6722 217
imp 6721 6723
imp 932 6724
all 6725
all 6726
+ 6686 96
= 6728 8
+ 51 6686
+ 6730 627
= 6731 217
imp 6729 6732
imp 932 6733
all 6734
all 6735
all 6736
spec 971 6227 972
spec 6737 5831 6738
spec 6727 1 6739
spec 6719 6227 6740
spec 6712 8 6741
mp 897 6742 978
+ 6226 5830
= 6744 6226
+ 6326 5911
= 6746 6326
imp 2105 6747
imp 594 6748
= 2106 8
+ 6333 2108
= 6751 517
imp 6750 6752
imp 594 6753
all 6754
+ 6341 2115
= 6756 217
imp 2114 6757
imp 613 6758
all 6759
all 6760
+ 55 531
+ 6762 627
= 6763 217
imp 6515 6764
imp 613 6765
all 6766
all 6767
all 6768
spec 643 6226 656
spec 6769 5830 6770
spec 6761 54 6771
spec 6755 6226 6772
spec 6749 20 6773
mp 594 6774 662
+ 6225 5829
= 6776 6225
+ 6366 5944
= 6778 6366
imp 2147 6779
imp 897 6780
= 2148 8
= 2150 927
imp 6782 6783
imp 897 6784
all 6785
= 2156 217
imp 2155 6787
imp 932 6788
all 6789
all 6790
spec 6554 5829 6555
spec 6791 1 6792
spec 6786 6225 6793
spec 6781 96 6794
mp 897 6795 978
spec 2188 111 2209
mp 897 6797 978
mp 594 6798 662
mp 6777 6796 6799
mp 6745 6775 6800
mp 6705 6743 6801
mp 6660 6703 6802
= 0 6657
= 130 6655
+ 459 6234
= 258 6806
+ 6806 0
= 5718 6808
imp 88 6809
imp 6807 6810
= 5743 11
imp 187 6812
imp 2226 6813
all 6814
spec 2238 0 2239
spec 6815 6655 6816
spec 6811 6657 6817
+ 439 5830
+ 459 6819
+ 51 6820
+ 6423 6821
+ 6422 6820
= 6823 6228
+ 466 890
= 6825 6234
+ 51 890
+ 6432 6827
= 6828 6663
imp 6826 6829
imp 897 6830
+ 484 904
= 6832 8
+ 598 985
= 6834 927
imp 6833 6835
imp 897 6836
all 6837
+ 510 920
= 6839 8
+ 607 993
= 6841 217
imp 6840 6842
imp 932 6843
all 6844
all 6845
spec 6456 6820 6457
spec 6846 1 6847
spec 6838 6228 6848
spec 6831 0 6849
mp 897 6850 978
+ 6421 6819
= 6852 6227
+ 465 889
= 6854 6233
+ 51 889
+ 6465 6856
= 6857 6284
imp 6855 6858
imp 897 6859
+ 483 903
= 6861 8
+ 669 1030
= 6863 927
imp 6862 6864
imp 897 6865
all 6866
+ 509 919
= 6868 8
+ 678 1038
= 6870 217
imp 6869 6871
imp 932 6872
all 6873
all 6874
spec 6489 6819 6490
spec 6875 1 6876
spec 6867 6227 6877
spec 6860 8 6878
mp 897 6879 978
+ 55 888
+ 6498 6881
= 6882 6326
imp 2105 6883
imp 473 6884
+ 715 1075
= 6886 517
imp 6750 6887
imp 473 6888
all 6889
+ 724 1083
= 6891 217
imp 2114 6892
imp 522 6893
all 6894
all 6895
+ 733 554
= 6897 217
imp 6515 6898
imp 522 6899
all 6900
all 6901
all 6902
spec 570 6226 583
spec 6903 5830 6904
spec 6896 54 6905
spec 6890 6226 6906
spec 6885 20 6907
mp 473 6908 589
mp 6745 6909 6800
mp 6853 6880 6910
mp 6824 6851 6911
= 20 6821
= 1484 6570
imp 2227 6914
imp 2404 6915
spec 2394 6423 2401
spec 6916 6821 6917
mp 6569 6918 6589
= 0 891
= 891 0
+ 1 6820
= 2913 5
= 890 0
+ 1 6819
= 2917 5
= 889 0
+ 20 5830
= 2924 97
= 888 0
+ 1 5829
= 2497 5
= 887 0
= 887 2
refl 5829
law 6935
subst 6934 461 1 1895 6936
subst 6933 896 1 2492 6937
refl 6931
law 6939
subst 6932 5829 1 6938 6940
+ 0 887
= 888 6942
refl 5830
law 6944
subst 6943 460 1 1906 6945
subst 6930 6931 896 6941 6946
subst 6930 896 1 2492 6947
refl 6928
law 6949
subst 6929 5830 1 6948 6950
+ 0 888
= 889 6952
refl 6819
law 6954
subst 6953 439 20 2532 6955
subst 6927 6928 2484 6951 6956
subst 6927 2484 20 2486 6957
refl 6925
law 6959
subst 6926 6819 20 6958 6960
+ 0 889
= 890 6962
refl 6820
law 6964
subst 6963 459 1 1928 6965
subst 6924 6925 2474 6961 6966
subst 6924 2474 20 2475 6967
refl 6922
law 6969
subst 6923 6820 20 6968 6970
+ 0 890
= 891 6972
refl 6821
law 6974
subst 6973 51 1 1939 6975
subst 6921 6922 2474 6971 6976
subst 6921 2474 20 2475 6977
subst 6920 6821 20 6978 6975
mp 6913 6919 6979
subst 2245 6822 6655 6912 6980
subst 2243 2244 6655 6981 2561
mp 6805 6818 6982
= 0 1951
= 1951 0
+ 0 6656
= 2576 11
= 1950 0
+ 1 5831
= 2580 5
= 1949 0
+ 1 5830
= 2493 5
refl 6992
law 6994
subst 6993 5830 1 6948 6995
= 1949 6952
refl 5831
law 6998
subst 6997 199 1 1917 6999
subst 6991 6992 896 6996 7000
subst 6991 896 1 2492 7001
refl 6989
law 7003
subst 6990 5831 1 7002 7004
+ 0 1949
= 1950 7006
refl 6656
law 7008
subst 7007 459 1 1928 7009
subst 6988 6989 896 7005 7010
subst 6988 896 1 2492 7011
refl 6986
law 7013
subst 6987 6656 1 7012 7014
+ 0 1950
= 1951 7016
refl 6657
law 7018
subst 7017 55 0 3106 7019
subst 6985 6986 2 7015 7020
subst 6985 2 0 3084 7021
subst 6984 6657 0 7022 7019
mp 6804 6983 7023
subst 6408 6658 6229 6803 7024
mp 6405 6654 7025
subst 6219 6230 6011 6404 7026
mp 6196 6218 7027
= 0 2623
= 2623 0
+ 1 6014
= 2829 5
= 2622 0
+ 1 6013
= 2833 5
= 2621 0
+ 1 6012
= 2837 5
= 2620 0
+ 96 5829
= 2844 112
refl 7040
law 7042
subst 7041 5829 1 6938 7043
= 2620 6942
refl 6012
law 7046
subst 7045 440 96 2931 7047
subst 7039 7040 2921 7044 7048
subst 7039 2921 96 2923 7049
refl 7037
law 7051
subst 7038 6012 96 7050 7052
+ 0 2620
= 2621 7054
refl 6013
law 7056
subst 7055 199 1 1917 7057
subst 7036 7037 1811 7053 7058
subst 7036 1811 96 2908 7059
refl 7034
law 7061
subst 7035 6013 96 7060 7062
+ 0 2621
= 2622 7064
refl 6014
law 7066
subst 7065 459 1 1928 7067
subst 7033 7034 1811 7063 7068
subst 7033 1811 96 2908 7069
refl 7031
law 7071
subst 7032 6014 96 7070 7072
+ 0 2622
= 2623 7074
refl 6015
law 7076
subst 7075 51 1 1939 7077
subst 7030 7031 1811 7073 7078
subst 7030 1811 96 2908 7079
subst 7029 6015 96 7080 7077
mp 6195 7028 7081
subst 6007 6016 5828 6194 7082
mp 5982 6006 7083
= 0 2248
= 2248 0
+ 1 5832
= 2480 5
= 2247 0
+ 8 5831
= 2487 28
refl 7090
law 7092
subst 7091 5831 1 7002 7093
= 2247 7006
refl 5832
law 7096
subst 7095 438 8 2597 7097
subst 7089 7090 2573 7094 7098
subst 7089 2573 8 2575 7099
refl 7087
law 7101
subst 7088 5832 8 7100 7102
+ 0 2247
= 2248 7104
refl 5833
law 7106
subst 7105 51 1 1939 7107
subst 7086 7087 2567 7103 7108
subst 7086 2567 8 2568 7109
subst 7085 5833 8 7110 7107
mp 5981 7084 7111
subst 5826 5834 5824 5980 7112
refl 5810
law 7114
subst 5825 5810 5824 7113 7115
+ 51 6656
+ 5824 7117
+ 5823 6656
= 7119 5823
+ 51 1950
+ 5840 7121
= 7122 5840
imp 3682 7123
imp 594 7124
= 3683 8
= 5355 517
imp 7126 7127
imp 594 7128
all 7129
= 5359 217
imp 3691 7131
imp 613 7132
all 7133
all 7134
+ 527 96
= 7136 8
+ 616 627
= 7138 217
imp 7137 7139
imp 613 7140
all 7141
all 7142
all 7143
spec 643 5823 656
spec 7144 6656 7145
spec 7135 54 7146
spec 7130 5823 7147
spec 7125 0 7148
mp 594 7149 662
+ 5879 6708
= 7151 5879
imp 3722 7152
imp 594 7153
= 3725 517
imp 5883 7155
imp 594 7156
all 7157
= 3731 217
imp 3730 7159
imp 613 7160
all 7161
all 7162
+ 686 627
= 7164 217
imp 5894 7165
imp 613 7166
all 7167
all 7168
all 7169
spec 643 5822 656
spec 7170 5831 7171
spec 7163 54 7172
spec 7158 5822 7173
spec 7154 8 7174
mp 594 7175 662
mp 5875 7176 5978
mp 7120 7150 7177
= 1 7117
= 5811 5824
= 5747 457
+ 457 0
= 5818 7182
imp 3389 7183
imp 7181 7184
= 5772 8
+ 5772 1
= 7187 11
imp 3389 7188
imp 7186 7189
all 7190
= 5795 8
+ 5795 20
= 7193 11
imp 187 7194
imp 7192 7195
all 7196
all 7197
spec 194 5811 262
spec 7198 1 7199
spec 7191 5824 7200
spec 7185 7117 7201
= 5747 0
+ 54 5755
+ 54 5746
= 7205 0
+ 440 6220
+ 439 7207
+ 438 7208
+ 55 7209
+ 6423 7210
+ 6422 7209
= 7212 5823
+ 441 1198
+ 440 7214
+ 439 7215
+ 466 7216
= 7217 456
+ 55 7216
+ 6432 7219
= 7220 5840
imp 7218 7221
imp 473 7222
+ 442 1212
+ 441 7224
+ 440 7225
+ 484 7226
= 7227 8
+ 55 7226
+ 598 7229
= 7230 517
imp 7228 7231
imp 473 7232
all 7233
+ 474 1229
+ 442 7235
+ 441 7236
+ 510 7237
= 7238 8
+ 55 7237
+ 607 7240
= 7241 217
imp 7239 7242
imp 522 7243
all 7244
all 7245
+ 617 554
= 7247 217
imp 6449 7248
imp 522 7249
all 7250
all 7251
all 7252
spec 570 6422 583
spec 7253 7209 7254
spec 7246 54 7255
spec 7234 5823 7256
spec 7223 0 7257
mp 473 7258 589
+ 6421 7208
= 7260 5822
+ 465 7215
= 7262 455
+ 55 7215
+ 6465 7264
= 7265 5879
imp 7263 7266
imp 473 7267
+ 483 7225
= 7269 8
+ 55 7225
+ 669 7271
= 7272 517
imp 7270 7273
imp 473 7274
all 7275
+ 509 7236
= 7277 8
+ 55 7236
+ 678 7279
= 7280 217
imp 7278 7281
imp 522 7282
all 7283
all 7284
+ 687 554
= 7286 217
imp 6482 7287
imp 522 7288
all 7289
all 7290
all 7291
spec 570 6421 583
spec 7292 7208 7293
spec 7285 54 7294
spec 7276 5822 7295
spec 7268 8 7296
mp 473 7297 589
+ 6226 7207
= 7299 5821
+ 464 7214
= 7301 454
+ 55 7214
+ 6498 7303
= 7304 5910
imp 7302 7305
imp 473 7306
+ 482 7224
= 7308 8
+ 55 7224
+ 715 7310
= 7311 517
imp 7309 7312
imp 473 7313
all 7314
+ 508 7235
= 7316 8
+ 55 7235
+ 724 7318
= 7319 217
imp 7317 7320
imp 522 7321
all 7322
all 7323
spec 6903 7207 6904
spec 7324 54 7325
spec 7315 5821 7326
spec 7307 20 7327
mp 473 7328 589
+ 6225 6220
= 7330 5820
+ 55 1198
+ 6366 7332
= 7333 5943
imp 4253 7334
imp 473 7335
= 4254 8
+ 55 1212
+ 761 7338
= 7339 517
imp 7337 7340
imp 473 7341
all 7342
+ 55 1229
+ 770 7344
= 7345 217
imp 4261 7346
imp 522 7347
all 7348
all 7349
+ 779 554
= 7351 217
imp 6547 7352
imp 522 7353
all 7354
all 7355
all 7356
spec 570 6225 583
spec 7357 6220 7358
spec 7350 54 7359
spec 7343 5820 7360
spec 7336 96 7361
mp 473 7362 589
spec 4292 111 4304
mp 473 7364 589
mp 1468 7365 1507
mp 7331 7363 7366
mp 7300 7329 7367
mp 7261 7298 7368
mp 7213 7259 7369
= 5755 7210
= 5746 0
= 7205 6570
imp 7372 7373
imp 2404 7374
= 5771 0
+ 54 5771
= 7377 11
imp 7376 7378
imp 2389 7379
all 7380
spec 2399 5755 2400
spec 7381 6423 7382
spec 7375 7210 7383
mp 6569 7384 6589
+ 51 7209
+ 7386 6657
+ 7209 6656
= 7388 7209
+ 7216 1950
= 7390 7216
+ 51 7216
+ 7392 6664
= 7393 7219
imp 7391 7394
imp 473 7395
+ 7226 1958
= 7397 8
+ 51 7226
+ 7399 2022
= 7400 517
imp 7398 7401
imp 473 7402
all 7403
+ 7237 1970
= 7405 8
+ 51 7237
+ 7407 2030
= 7408 217
imp 7406 7409
imp 522 7410
all 7411
all 7412
+ 500 1247
+ 474 7414
+ 442 7415
+ 7416 96
= 7417 8
+ 51 7416
+ 7419 554
= 7420 217
imp 7418 7421
imp 522 7422
all 7423
all 7424
all 7425
spec 570 7209 583
spec 7426 6656 7427
spec 7413 54 7428
spec 7404 7209 7429
spec 7396 0 7430
mp 473 7431 589
+ 7208 5831
= 7433 7208
+ 7215 1949
= 7435 7215
+ 7264 6708
= 7437 7264
imp 7436 7438
imp 594 7439
+ 7225 1957
= 7441 8
+ 7271 2066
= 7443 517
imp 7442 7444
imp 594 7445
all 7446
+ 7236 1969
= 7448 8
+ 7279 2073
= 7450 217
imp 7449 7451
imp 613 7452
all 7453
all 7454
+ 7415 96
= 7456 8
+ 55 7415
+ 7458 627
= 7459 217
imp 7457 7460
imp 613 7461
all 7462
all 7463
all 7464
spec 643 7208 656
spec 7465 5831 7466
spec 7455 54 7467
spec 7447 7208 7468
spec 7440 8 7469
mp 594 7470 662
+ 7207 5830
= 7472 7207
+ 7214 888
= 7474 7214
+ 7303 5911
= 7476 7303
imp 7475 7477
imp 594 7478
+ 7224 902
= 7480 8
+ 7310 2108
= 7482 517
imp 7481 7483
imp 594 7484
all 7485
+ 7235 918
= 7487 8
+ 7318 2115
= 7489 217
imp 7488 7490
imp 613 7491
all 7492
all 7493
+ 7414 96
= 7495 8
+ 55 7414
+ 7497 627
= 7498 217
imp 7496 7499
imp 613 7500
all 7501
all 7502
all 7503
spec 643 7207 656
spec 7504 5830 7505
spec 7494 54 7506
spec 7486 7207 7507
spec 7479 20 7508
mp 594 7509 662
+ 6220 5829
= 7511 6220
+ 1198 887
= 7513 1198
+ 7332 5944
= 7515 7332
imp 7514 7516
imp 594 7517
+ 1212 901
= 7519 8
+ 7338 1117
= 7521 517
imp 7520 7522
imp 594 7523
all 7524
+ 1229 917
= 7526 8
+ 7344 1124
= 7528 217
imp 7527 7529
imp 613 7530
all 7531
all 7532
+ 55 1247
+ 7534 627
= 7535 217
imp 6384 7536
imp 613 7537
all 7538
all 7539
all 7540
spec 643 6220 656
spec 7541 5829 7542
spec 7533 54 7543
spec 7525 6220 7544
spec 7518 96 7545
mp 594 7546 662
+ 1469 1145
= 7548 1469
imp 594 7549
imp 594 7550
= 7548 517
imp 2189 7552
imp 594 7553
all 7554
= 7548 217
imp 2189 7556
imp 613 7557
all 7558
all 7559
spec 1492 1 1493
spec 7560 54 7561
spec 7555 54 7562
spec 7551 111 7563
mp 594 7564 662
mp 594 7565 662
mp 7512 7547 7566
mp 7473 7510 7567
mp 7434 7471 7568
mp 7389 7432 7569
= 5754 7386
+ 459 7216
= 5745 7572
+ 7572 0
= 5746 7574
imp 88 7575
imp 7573 7576
= 5770 8
= 5771 11
imp 187 7579
imp 7578 7580
all 7581
= 5793 8
+ 5793 20
= 7584 11
imp 187 7585
imp 7583 7586
all 7587
all 7588
spec 194 5754 262
spec 7589 0 7590
spec 7582 7386 7591
spec 7577 6657 7592
= 5745 0
+ 199 7207
+ 438 7595
+ 51 7596
+ 7597 6821
+ 7596 6820
= 7599 7209
+ 460 7214
+ 439 7601
+ 7602 890
= 7603 7216
+ 51 7602
+ 7605 6827
= 7606 7392
imp 7604 7607
imp 897 7608
+ 461 7224
+ 440 7610
+ 7611 904
= 7612 8
+ 51 7611
+ 7614 985
= 7615 927
imp 7613 7616
imp 897 7617
all 7618
+ 462 7235
+ 441 7620
+ 7621 920
= 7622 8
+ 51 7621
+ 7624 993
= 7625 217
imp 7623 7626
imp 932 7627
all 7628
all 7629
+ 480 7414
+ 442 7631
+ 7632 96
= 7633 8
+ 51 7632
+ 7635 627
= 7636 217
imp 7634 7637
imp 932 7638
all 7639
all 7640
all 7641
spec 971 7596 972
spec 7642 6820 7643
spec 7630 1 7644
spec 7619 7209 7645
spec 7609 0 7646
mp 897 7647 978
+ 7595 6819
= 7649 7208
+ 7601 889
= 7651 7215
+ 55 7601
+ 7653 6856
= 7654 7264
imp 7652 7655
imp 594 7656
+ 7610 903
= 7658 8
+ 55 7610
+ 7660 1030
= 7661 517
imp 7659 7662
imp 594 7663
all 7664
+ 7620 919
= 7666 8
+ 55 7620
+ 7668 1038
= 7669 217
imp 7667 7670
imp 613 7671
all 7672
all 7673
+ 7631 96
= 7675 8
+ 55 7631
+ 7677 627
= 7678 217
imp 7676 7679
imp 613 7680
all 7681
all 7682
all 7683
spec 643 7595 656
spec 7684 6819 7685
spec 7674 54 7686
spec 7665 7208 7687
spec 7657 8 7688
mp 594 7689 662
+ 51 7214
+ 7691 6881
= 7692 7303
imp 7475 7693
imp 473 7694
+ 51 7224
+ 7696 1075
= 7697 517
imp 7481 7698
imp 473 7699
all 7700
+ 51 7235
+ 7702 1083
= 7703 217
imp 7488 7704
imp 522 7705
all 7706
all 7707
+ 51 7414
+ 7709 554
= 7710 217
imp 7496 7711
imp 522 7712
all 7713
all 7714
all 7715
spec 570 7207 583
spec 7716 5830 7717
spec 7708 54 7718
spec 7701 7207 7719
spec 7695 20 7720
mp 473 7721 589
mp 7473 7722 7567
mp 7650 7690 7723
mp 7600 7648 7724
= 5753 7597
+ 459 7602
= 5744 7727
+ 7727 0
= 5745 7729
imp 2227 7730
imp 7728 7731
= 5769 8
= 5770 11
imp 1175 7734
imp 7733 7735
all 7736
= 5792 8
+ 5792 20
= 7739 11
imp 187 7740
imp 7738 7741
all 7742
all 7743
spec 194 5753 262
spec 7744 20 7745
spec 7737 7597 7746
spec 7732 6821 7747
= 5744 0
+ 440 6225
+ 199 7750
+ 438 7751
+ 51 7752
+ 7753 6428
+ 7752 6427
= 7755 7596
+ 439 1205
+ 7757 1544
= 7758 7602
+ 51 7757
+ 7760 6433
= 7761 7605
imp 7759 7762
imp 897 7763
+ 440 1218
+ 7765 1556
= 7766 8
+ 51 7765
+ 7768 1626
= 7769 927
imp 7767 7770
imp 897 7771
all 7772
+ 441 1235
+ 7774 1571
= 7775 8
+ 51 7774
+ 7777 1634
= 7778 217
imp 7776 7779
imp 932 7780
all 7781
all 7782
+ 442 1253
+ 7784 96
= 7785 8
+ 51 7784
+ 7787 627
= 7788 217
imp 7786 7789
imp 932 7790
all 7791
all 7792
all 7793
spec 971 7752 972
spec 7794 6427 7795
spec 7783 1 7796
spec 7773 7596 7797
spec 7764 0 7798
mp 897 7799 978
+ 7751 6426
= 7801 7595
+ 1205 1543
= 7803 7601
+ 55 1205
+ 7805 6466
= 7806 7653
imp 7804 7807
imp 594 7808
+ 1218 1555
= 7810 8
+ 55 1218
+ 7812 1671
= 7813 517
imp 7811 7814
imp 594 7815
all 7816
+ 1235 1570
= 7818 8
+ 55 1235
+ 7820 1679
= 7821 217
imp 7819 7822
imp 613 7823
all 7824
all 7825
+ 1253 96
= 7827 8
+ 55 1253
+ 7829 627
= 7830 217
imp 7828 7831
imp 613 7832
all 7833
all 7834
all 7835
spec 643 7751 656
spec 7836 6426 7837
spec 7826 54 7838
spec 7817 7595 7839
spec 7809 8 7840
mp 594 7841 662
+ 7750 6425
= 7843 7207
+ 1204 1542
= 7845 7214
+ 51 1204
+ 7847 6499
= 7848 7691
imp 7846 7849
imp 897 7850
+ 1217 1554
= 7852 8
+ 1382 1716
= 7854 927
imp 7853 7855
imp 897 7856
all 7857
+ 1234 1569
= 7859 8
+ 1390 1723
= 7861 217
imp 7860 7862
imp 932 7863
all 7864
all 7865
+ 1252 96
= 7867 8
+ 1399 627
= 7869 217
imp 7868 7870
imp 932 7871
all 7872
all 7873
all 7874
spec 971 7750 972
spec 7875 6425 7876
spec 7866 1 7877
spec 7858 7207 7878
spec 7851 20 7879
mp 897 7880 978
+ 55 463
+ 7882 6531
= 7883 7332
imp 4663 7884
imp 594 7885
+ 1427 1758
= 7887 517
imp 6536 7888
imp 594 7889
all 7890
+ 1435 1765
= 7892 217
imp 4671 7893
imp 613 7894
all 7895
all 7896
+ 1444 627
= 7898 217
imp 6547 7899
imp 613 7900
all 7901
all 7902
all 7903
spec 643 6225 656
spec 7904 6424 7905
spec 7897 54 7906
spec 7891 6220 7907
spec 7886 96 7908
mp 594 7909 662
mp 6530 7910 6563
mp 7844 7881 7911
mp 7802 7842 7912
mp 7756 7800 7913
= 5718 7753
+ 459 7757
= 5743 7916
+ 7916 0
= 5744 7918
imp 1181 7919
imp 7917 7920
= 266 8
= 5769 11
imp 2810 7923
imp 7922 7924
all 7925
= 268 8
+ 268 20
= 7928 11
imp 187 7929
imp 7927 7930
all 7931
all 7932
spec 194 5718 262
spec 7933 111 7934
spec 7926 7753 7935
spec 7921 6428 7936
+ 459 7751
+ 51 7938
+ 7939 5833
+ 7938 5832
= 7941 7752
+ 1206 2247
= 7943 7757
+ 51 1206
+ 7945 5838
= 7946 7760
imp 7944 7947
imp 897 7948
+ 1219 2253
= 7950 8
+ 1292 2308
= 7952 927
imp 7951 7953
imp 897 7954
all 7955
+ 1236 2263
= 7957 8
+ 1300 2315
= 7959 217
imp 7958 7960
imp 932 7961
all 7962
all 7963
+ 1254 96
= 7965 8
+ 1309 627
= 7967 217
imp 7966 7968
imp 932 7969
all 7970
all 7971
all 7972
spec 971 7938 972
spec 7973 5832 7974
spec 7964 1 7975
spec 7956 7752 7976
spec 7949 0 7977
mp 897 7978 978
+ 7751 5831
= 7980 7751
+ 1205 1949
= 7982 1205
+ 51 1205
+ 7984 5877
= 7985 7805
imp 7983 7986
imp 473 7987
+ 1218 1957
= 7989 8
+ 1337 2346
= 7991 517
imp 7990 7992
imp 473 7993
all 7994
+ 1235 1969
= 7996 8
+ 1345 2351
= 7998 217
imp 7997 7999
imp 522 8000
all 8001
all 8002
+ 1354 554
= 8004 217
imp 7828 8005
imp 522 8006
all 8007
all 8008
all 8009
spec 570 7751 583
spec 8010 5831 8011
spec 8003 54 8012
spec 7995 7751 8013
spec 7988 8 8014
mp 473 8015 589
+ 7750 5830
= 8017 7750
+ 7847 5911
= 8019 7847
imp 4461 8020
imp 897 8021
= 4462 8
+ 1382 2108
= 8024 927
imp 8023 8025
imp 897 8026
all 8027
+ 1390 2115
= 8029 217
imp 4469 8030
imp 932 8031
all 8032
all 8033
spec 7875 5830 7876
spec 8034 1 8035
spec 8028 7750 8036
spec 8022 20 8037
mp 897 8038 978
+ 7882 5944
= 8040 7882
imp 2147 8041
imp 594 8042
= 4497 517
imp 6782 8044
imp 594 8045
all 8046
= 4501 217
imp 2155 8048
imp 613 8049
all 8050
all 8051
spec 7904 5829 7905
spec 8052 54 8053
spec 8047 6225 8054
spec 8043 96 8055
mp 594 8056 662
mp 6777 8057 6799
mp 8018 8039 8058
mp 7981 8016 8059
mp 7942 7979 8060
= 258 7939
= 245 1207
+ 1207 0
= 5743 8064
imp 187 8065
imp 8063 8066
= 266 11
imp 2227 8068
imp 2232 8069
all 8070
+ 228 20
= 8072 11
imp 187 8073
imp 4528 8074
all 8075
all 8076
spec 194 258 262
spec 8077 8 8078
spec 8071 7939 8079
spec 8067 5833 8080
= 245 0
= 2390 0
+ 6423 6015
+ 6422 6014
= 8085 7938
+ 6432 6025
= 8087 7945
imp 2670 8088
imp 897 8089
= 2671 8
= 2674 927
imp 8091 8092
imp 897 8093
all 8094
= 2681 217
imp 2679 8096
imp 932 8097
all 8098
all 8099
spec 6456 6014 6457
spec 8100 1 8101
spec 8095 7938 8102
spec 8090 0 8103
mp 897 8104 978
+ 6421 6013
= 8106 7751
+ 6465 6077
= 8108 7984
imp 2701 8109
imp 897 8110
= 2702 8
= 2705 927
imp 8112 8113
imp 897 8114
all 8115
= 2712 217
imp 2710 8117
imp 932 8118
all 8119
all 8120
spec 6489 6013 6490
spec 8121 1 8122
spec 8116 7751 8123
spec 8111 8 8124
mp 897 8125 978
+ 6226 6012
= 8127 7750
+ 6498 6120
= 8129 7847
imp 2740 8130
imp 897 8131
= 2741 8
= 2744 927
imp 8133 8134
imp 897 8135
all 8136
= 2751 217
imp 2749 8138
imp 932 8139
all 8140
all 8141
spec 6522 6012 6523
spec 8142 1 8143
spec 8137 7750 8144
spec 8132 20 8145
mp 897 8146 978
+ 6366 6159
= 8148 7882
imp 2147 8149
imp 473 8150
= 2771 517
imp 6782 8152
imp 473 8153
all 8154
= 2776 217
imp 2155 8156
imp 522 8157
all 8158
all 8159
spec 7357 5829 7358
spec 8160 54 8161
spec 8155 6225 8162
spec 8151 96 8163
mp 473 8164 589
mp 6777 8165 6799
mp 8128 8147 8166
mp 8107 8126 8167
mp 8086 8105 8168
= 2390 6570
imp 1175 8170
imp 2404 8171
= 644 11
imp 1181 8173
imp 2389 8174
all 8175
spec 2399 96 2400
spec 8176 6423 8177
spec 8172 6015 8178
mp 6569 8179 6589
mp 6195 8180 7081
subst 8083 8084 7939 8169 8181
spec 197 96 262
subst 8082 1484 7939 8182 8183
mp 8062 8081 8184
mp 5981 8185 7111
subst 6413 7940 7753 8061 8186
mp 7915 7937 8187
mp 6568 8188 6650
subst 7749 7754 7597 7914 8189
mp 7726 7748 8190
mp 6913 8191 6979
subst 7594 7598 7386 7725 8192
mp 7571 7593 8193
mp 6804 8194 7023
subst 7372 7387 7210 7570 8195
mp 7371 7385 8196
subst 7206 7211 5824 7370 8197
spec 197 5755 262
subst 7203 7204 5824 8198 8199
mp 7180 7202 8200
= 1 6656
spec 4749 6656 4750
= 1 5831
spec 4754 5831 4755
= 1 5830
spec 4759 5830 4760
= 1 5829
spec 4764 5829 4765
spec 4769 1 4770
mp 4772 8210 4778
mp 8208 8209 8211
mp 8206 8207 8212
mp 8204 8205 8213
mp 8202 8203 8214
mp 7179 8201 8215
subst 5819 7118 5824 7178 8216
subst 5819 5824 5810 7116 8217
mp 5816 5817 8218
intro 8219
mp 5768 5814 8220
+ 5758 0
= 8222 5745
imp 8223 83
all 8224
imp 8225 83
+ 5775 0
= 8227 5770
imp 8228 83
all 8229
imp 8230 83
+ 5770 8
= 5781 8232
imp 8233 83
all 8234
imp 8235 83
imp 105 8236
imp 8231 8237
+ 5995 0
= 8239 5793
imp 8240 83
all 8241
imp 8242 83
+ 5997 0
+ 5793 8
= 8244 8245
imp 8246 83
all 8247
imp 8248 83
imp 92 8249
imp 8243 8250
all 8251
+ 272 268
+ 8253 230
+ 8254 0
= 8255 96
imp 8256 83
all 8257
imp 8258 83
+ 8254 20
+ 8260 0
= 8261 119
imp 8262 83
all 8263
imp 8264 83
imp 92 8265
imp 8259 8266
all 8267
all 8268
spec 128 5809 262
spec 8269 5754 8270
spec 8252 8 8271
spec 8238 0 8272
+ 5757 0
= 8274 5744
imp 8275 83
all 8276
imp 8277 83
+ 5774 0
= 8279 5769
imp 8280 83
all 8281
imp 8282 83
+ 5769 8
= 8227 8284
imp 8285 83
all 8286
imp 8287 83
imp 4861 8288
imp 8283 8289
+ 5994 0
= 8291 5792
imp 8292 83
all 8293
imp 8294 83
+ 6209 0
+ 5792 8
= 8296 8297
imp 8298 83
all 8299
imp 8300 83
imp 92 8301
imp 8295 8302
all 8303
+ 8253 0
= 8305 96
imp 8306 83
all 8307
imp 8308 83
+ 8253 20
+ 8310 0
= 8311 119
imp 8312 83
all 8313
imp 8314 83
imp 92 8315
imp 8309 8316
all 8317
all 8318
spec 128 5808 262
spec 8319 5753 8320
spec 8304 96 8321
spec 8290 20 8322
+ 5718 0
= 8324 207
imp 8325 83
all 8326
imp 8327 83
= 4902 5743
imp 8329 83
all 8330
imp 8331 83
= 229 266
imp 8333 83
all 8334
imp 8335 83
+ 5743 0
= 8337 8
imp 8338 83
all 8339
imp 8340 83
+ 266 8
= 8279 8342
imp 8343 83
all 8344
imp 8345 83
imp 8341 8346
imp 8336 8347
= 5577 268
imp 8349 83
all 8350
imp 8351 83
+ 4534 0
+ 268 8
= 8353 8354
imp 8355 83
all 8356
imp 8357 83
imp 92 8358
imp 8352 8359
all 8360
+ 272 0
= 8362 96
imp 8363 83
all 8364
imp 8365 83
+ 272 20
+ 8367 0
= 8368 119
imp 8369 83
all 8370
imp 8371 83
imp 92 8372
imp 8366 8373
all 8374
all 8375
spec 128 245 262
spec 8376 5718 8377
spec 8361 131 8378
spec 8348 111 8379
= 245 5718
spec 5041 5718 5042
= 0 5743
refl 5718
law 8384
subst 8383 5718 245 262 8385
mp 8381 8382 8386
mp 8332 8380 8387
imp 6408 8341
spec 94 131 262
spec 8389 111 8390
mp 5728 8391 262
mp 8328 8388 8392
mp 8278 8323 8393
mp 116 8394 262
mp 8226 8273 8395
mp 92 8396 262
mp 5764 8221 8397
mp 5752 5756 8398
intro 8399
mp 154 5742 8400
intro 8401
intro 8402
intro 8403
gen 8404
gen 8405
gen 8406
gen 8407
gen 8408
spec 5734 230 8409
spec 5726 206 8410
spec 5717 207 8411
spec 5704 111 8412
spec 5693 96 8413
mp 5680 8414 262
mp 267 8415 262
mp 241 8416 262
mp 250 262 8417
mp 251 5679 8418
intro 8419
mp 241 262 262
mp 243 8420 8421
intro 8422
imp 5581 83
= 11 230
imp 8425 83
all 8426
imp 8427 83
imp 8424 8428
spec 184 207 262
spec 8429 206 8430
mp 261 8431 262
mp 241 8423 8432
mp 88 262 8433
intro 8434
= 96 206
= 0 245
imp 8437 187
imp 8436 8438
imp 273 8439
imp 270 8440
= 111 230
= 0 242
imp 8443 88
imp 8442 8444
imp 285 8445
imp 282 8446
all 8447
= 20 269
= 0 228
imp 8450 88
imp 8449 8451
imp 297 8452
imp 295 8453
all 8454
all 8455
= 20 281
imp 259 88
imp 8457 8458
imp 310 8459
imp 308 8460
all 8461
all 8462
all 8463
= 20 111
imp 8465 8458
imp 323 8466
imp 321 8467
all 8468
all 8469
all 8470
all 8471
imp 333 8466
imp 332 8473
all 8474
all 8475
all 8476
all 8477
all 8478
+ 368 207
+ 8480 245
+ 8481 9
+ 8482 0
= 8483 356
imp 8484 83
all 8485
imp 8486 83
= 358 8482
imp 8488 83
all 8489
imp 8490 83
+ 388 206
+ 8492 242
+ 8493 130
= 387 8494
imp 8495 83
all 8496
imp 8497 83
+ 8494 0
= 8499 8
imp 8500 83
all 8501
imp 8502 83
imp 8503 404
imp 8498 8504
+ 425 111
+ 8506 258
+ 8507 147
spec 424 8508 430
spec 8505 366 8509
= 433 8508
spec 8489 1 262
= 0 8482
= 8482 0
= 8507 458
= 8481 855
= 8482 858
imp 857 8517
imp 8516 8518
= 8493 8
= 8494 11
imp 863 8521
imp 8520 8522
all 8523
+ 868 230
+ 8525 228
= 8526 8
+ 8526 20
= 8528 11
imp 187 8529
imp 8527 8530
all 8531
all 8532
spec 194 8507 262
spec 8533 147 8534
spec 8524 458 8535
spec 8519 468 8536
= 8481 0
+ 438 7602
+ 51 8539
+ 51 6806
+ 8540 8541
+ 8539 6806
= 8543 457
+ 439 7611
+ 199 6244
+ 8545 8546
= 8547 479
+ 51 8545
+ 51 8546
+ 8549 8550
= 8551 493
imp 8548 8552
imp 897 8553
+ 440 7621
+ 460 6254
+ 8555 8556
= 8557 8
+ 51 8555
+ 51 8556
+ 8559 8560
= 8561 927
imp 8558 8562
imp 897 8563
all 8564
+ 441 7632
+ 461 6687
+ 8566 8567
= 8568 8
+ 51 8566
+ 51 8567
+ 8570 8571
= 8572 217
imp 8569 8573
imp 932 8574
all 8575
all 8576
+ 523 1266
+ 506 8578
+ 474 8579
+ 442 8580
+ 8581 96
= 8582 8
+ 51 8581
+ 8584 627
= 8585 217
imp 8583 8586
imp 932 8587
all 8588
all 8589
all 8590
spec 971 8539 972
spec 8591 6806 8592
spec 8577 1 8593
spec 8565 457 8594
spec 8554 0 8595
mp 897 8596 978
+ 7602 6234
= 8598 456
+ 7611 6244
= 8600 478
+ 55 7611
+ 8602 6671
= 8603 597
imp 8601 8604
imp 594 8605
+ 7621 6254
= 8607 8
+ 55 7621
+ 8609 6679
= 8610 517
imp 8608 8611
imp 594 8612
all 8613
+ 7632 6687
= 8615 8
+ 55 7632
+ 8617 6690
= 8618 217
imp 8616 8619
imp 613 8620
all 8621
all 8622
+ 8580 96
= 8624 8
+ 55 8580
+ 8626 627
= 8627 217
imp 8625 8628
imp 613 8629
all 8630
all 8631
all 8632
spec 643 7602 656
spec 8633 6234 8634
spec 8623 54 8635
spec 8614 456 8636
spec 8606 8 8637
mp 594 8638 662
+ 7601 6233
= 8640 455
+ 7610 6243
= 8642 477
+ 7660 6291
= 8644 668
imp 8643 8645
imp 594 8646
+ 7620 6253
= 8648 8
+ 7668 6299
= 8650 517
imp 8649 8651
imp 594 8652
all 8653
+ 7631 6686
= 8655 8
+ 7677 6730
= 8657 217
imp 8656 8658
imp 613 8659
all 8660
all 8661
+ 8579 96
= 8663 8
+ 55 8579
+ 8665 627
= 8666 217
imp 8664 8667
imp 613 8668
all 8669
all 8670
all 8671
spec 643 7601 656
spec 8672 6233 8673
spec 8662 54 8674
spec 8654 455 8675
spec 8647 20 8676
mp 594 8677 662
+ 7214 464
= 8679 454
+ 7224 482
= 8681 476
+ 7696 6333
= 8683 714
imp 8682 8684
imp 473 8685
+ 7235 508
= 8687 8
+ 7702 6341
= 8689 517
imp 8688 8690
imp 473 8691
all 8692
+ 7414 531
= 8694 8
+ 7709 6762
= 8696 217
imp 8695 8697
imp 522 8698
all 8699
all 8700
+ 8578 96
= 8702 8
+ 51 8578
+ 8704 554
= 8705 217
imp 8703 8706
imp 522 8707
all 8708
all 8709
all 8710
spec 570 7214 583
spec 8711 464 8712
spec 8701 54 8713
spec 8693 454 8714
spec 8686 96 8715
mp 473 8716 589
+ 7338 761
= 8718 760
imp 1425 8719
imp 594 8720
+ 7344 770
= 8722 517
imp 1433 8723
imp 594 8724
all 8725
+ 7534 779
= 8727 217
imp 1442 8728
imp 613 8729
all 8730
all 8731
+ 55 1266
+ 8733 627
= 8734 217
imp 1452 8735
imp 613 8736
all 8737
all 8738
all 8739
spec 643 1198 656
spec 8740 463 8741
spec 8732 54 8742
spec 8726 453 8743
spec 8721 111 8744
mp 594 8745 662
mp 1423 8746 1508
mp 8680 8717 8747
mp 8641 8678 8748
mp 8599 8639 8749
mp 8544 8597 8750
= 258 8541
= 8506 8540
+ 459 8545
= 8480 8754
+ 8754 0
= 8481 8756
imp 8082 8757
imp 8755 8758
= 8492 8
= 8493 11
imp 1518 8761
imp 8760 8762
all 8763
= 8525 8
+ 8525 20
= 8766 11
imp 187 8767
imp 8765 8768
all 8769
all 8770
spec 194 8506 262
spec 8771 258 8772
spec 8764 8540 8773
spec 8759 8541 8774
= 8480 0
+ 1203 2624
+ 1202 2623
= 8778 8539
+ 1216 2631
= 8780 8545
+ 1223 2634
= 8782 8549
imp 8781 8783
imp 897 8784
+ 1233 2642
= 8786 8
+ 1240 2645
= 8788 927
imp 8787 8789
imp 897 8790
all 8791
+ 1251 2654
= 8793 8
+ 1258 2657
= 8795 217
imp 8794 8796
imp 932 8797
all 8798
all 8799
spec 1280 2623 1281
spec 8800 1 8801
spec 8792 8539 8802
spec 8785 0 8803
mp 897 8804 978
+ 1201 2622
= 8806 7602
+ 1215 2630
= 8808 7611
+ 1291 2673
= 8810 8602
imp 8809 8811
imp 594 8812
+ 1232 2641
= 8814 8
+ 1299 2680
= 8816 517
imp 8815 8817
imp 594 8818
all 8819
+ 1250 2653
= 8821 8
+ 1308 2688
= 8823 217
imp 8822 8824
imp 613 8825
all 8826
all 8827
spec 1325 2622 1326
spec 8828 54 8829
spec 8820 7602 8830
spec 8813 8 8831
mp 594 8832 662
+ 1200 2621
= 8834 7601
+ 1214 2629
= 8836 7610
+ 1336 2704
= 8838 7660
imp 8837 8839
imp 594 8840
+ 1231 2640
= 8842 8
+ 1344 2711
= 8844 517
imp 8843 8845
imp 594 8846
all 8847
+ 1249 2652
= 8849 8
+ 1353 2719
= 8851 217
imp 8850 8852
imp 613 8853
all 8854
all 8855
spec 1370 2621 1371
spec 8856 54 8857
spec 8848 7601 8858
spec 8841 20 8859
mp 594 8860 662
+ 1199 2620
= 8862 7214
+ 1213 2628
= 8864 7224
+ 1381 2743
= 8866 7696
imp 8865 8867
imp 897 8868
+ 1230 2639
= 8870 8
+ 1389 2750
= 8872 927
imp 8871 8873
imp 897 8874
all 8875
+ 1248 2651
= 8877 8
+ 1398 2758
= 8879 217
imp 8878 8880
imp 932 8881
all 8882
all 8883
spec 1415 2620 1416
spec 8884 1 8885
spec 8876 7214 8886
spec 8869 96 8887
mp 897 8888 978
= 7519 1212
+ 1426 2770
= 8891 7338
imp 8890 8892
imp 473 8893
+ 1434 2775
= 8895 517
imp 7527 8896
imp 473 8897
all 8898
+ 1247 936
= 8900 8
+ 1443 2781
= 8902 217
imp 8901 8903
imp 522 8904
all 8905
all 8906
spec 1460 887 1461
spec 8907 54 8908
spec 8899 1198 8909
spec 8894 111 8910
mp 473 8911 589
spec 7551 207 7563
mp 594 8913 662
mp 594 8914 662
mp 7514 8912 8915
mp 8863 8889 8916
mp 8835 8861 8917
mp 8807 8833 8918
mp 8779 8805 8919
= 8480 1519
imp 1181 8921
imp 1517 8922
= 8492 11
imp 2810 8924
imp 1523 8925
all 8926
spec 1535 111 1536
spec 8927 1203 8928
spec 8923 2624 8929
mp 1515 8930 2617
mp 2806 8931 2897
subst 8776 8777 8540 8920 8932
mp 8753 8775 8933
+ 2246 892
+ 467 891
= 8936 6806
+ 485 905
= 8938 8546
+ 2257 909
= 8940 8550
imp 8939 8941
imp 897 8942
+ 511 921
= 8944 8
+ 2267 925
= 8946 927
imp 8945 8947
imp 897 8948
all 8949
+ 534 940
= 8951 8
+ 2278 944
= 8953 217
imp 8952 8954
imp 932 8955
all 8956
all 8957
spec 2297 891 2298
spec 8958 1 8959
spec 8950 6806 8960
spec 8943 0 8961
mp 897 8962 978
= 6832 6244
= 6834 6671
imp 8964 8965
imp 897 8966
= 6841 927
imp 6840 8968
imp 897 8969
all 8970
+ 533 939
= 8972 8
+ 617 1002
= 8974 217
imp 8973 8975
imp 932 8976
all 8977
all 8978
spec 2339 890 2340
spec 8979 1 8980
spec 8971 6234 8981
spec 8967 8 8982
mp 897 8983 978
= 6861 6243
= 6863 6291
imp 8985 8986
imp 897 8987
= 6870 927
imp 6869 8989
imp 897 8990
all 8991
+ 532 938
= 8993 8
+ 687 1047
= 8995 217
imp 8994 8996
imp 932 8997
all 8998
all 8999
spec 2732 889 2733
spec 9000 1 9001
spec 8992 6233 9002
spec 8988 20 9003
mp 897 9004 978
= 6886 6333
imp 2107 9006
imp 473 9007
= 6891 517
imp 2114 9009
imp 473 9010
all 9011
+ 733 1092
= 9013 217
imp 2122 9014
imp 522 9015
all 9016
all 9017
spec 3541 888 3542
spec 9018 54 9019
spec 9012 464 9020
spec 9008 96 9021
mp 473 9022 589
mp 2105 9023 2213
mp 6855 9005 9024
mp 6826 8984 9025
mp 8937 8963 9026
= 2390 2385
imp 1175 9028
imp 2384 9029
spec 8176 2246 8177
spec 9030 892 9031
mp 2382 9032 2469
mp 1171 9033 2967
subst 8083 8935 8541 9027 9034
subst 8082 1484 8541 9035 8183
mp 8752 8934 9036
subst 8538 8542 458 8751 9037
mp 8515 8537 9038
mp 853 9039 3116
subst 8514 469 450 852 9040
refl 8508
law 9042
subst 8513 8508 450 9041 9043
subst 437 450 8508 9044 4786
mp 8511 8512 9045
intro 9046
mp 8491 8510 9047
+ 8481 0
= 9049 355
imp 9050 83
all 9051
imp 9052 83
+ 8493 0
= 9054 384
imp 9055 83
all 9056
imp 9057 83
= 8499 4801
imp 9059 83
all 9060
imp 9061 83
imp 166 9062
imp 9058 9063
+ 8526 0
= 9065 410
imp 9066 83
all 9067
imp 9068 83
+ 8528 0
= 9070 4814
imp 9071 83
all 9072
imp 9073 83
imp 92 9074
imp 9069 9075
all 9076
+ 4822 269
+ 9078 264
+ 9079 0
= 9080 96
imp 9081 83
all 9082
imp 9083 83
+ 9079 20
+ 9085 0
= 9086 119
imp 9087 83
all 9088
imp 9089 83
imp 92 9090
imp 9084 9091
all 9092
all 9093
spec 128 8507 262
spec 9094 365 9095
spec 9077 147 9096
spec 9064 8 9097
= 246 8
imp 9099 83
all 9100
imp 9101 83
+ 8480 0
= 9103 354
imp 9104 83
all 9105
imp 9106 83
+ 8492 0
= 9108 383
imp 9109 83
all 9110
imp 9111 83
= 4902 8
imp 9113 83
all 9114
imp 9115 83
= 9054 4862
imp 9117 83
all 9118
imp 9119 83
imp 9116 9120
imp 9112 9121
+ 8525 0
= 9123 409
imp 9124 83
all 9125
imp 9126 83
+ 8766 0
= 9128 4875
imp 9129 83
all 9130
imp 9131 83
imp 92 9132
imp 9127 9133
all 9134
+ 9078 0
= 9136 96
imp 9137 83
all 9138
imp 9139 83
+ 9078 20
+ 9141 0
= 9142 119
imp 9143 83
all 9144
imp 9145 83
imp 92 9146
imp 9140 9147
all 9148
all 9149
spec 128 8506 262
spec 9150 364 9151
spec 9135 258 9152
spec 9122 0 9153
= 253 96
imp 9155 83
all 9156
imp 9157 83
= 4966 8
imp 9159 83
all 9160
imp 9161 83
= 9108 4921
imp 9163 83
all 9164
imp 9165 83
imp 9162 9166
imp 4916 9167
spec 4941 111 4958
spec 9168 20 9169
mp 4911 9170 5038
= 111 20
imp 1181 9162
spec 94 111 262
spec 9173 20 9174
subst 251 20 111 262 5045
mp 9172 9175 9176
mp 9158 9171 9177
mp 9107 9154 9178
imp 8082 9116
spec 94 258 262
spec 9180 0 9181
subst 5053 0 258 262 5055
mp 2243 9182 9183
mp 9102 9179 9184
mp 9053 9098 9185
mp 178 9186 262
mp 8487 9048 9187
mp 362 367 9188
intro 9189
mp 349 351 9190
mp 92 348 9191
+ 8481 8
s 9193
+ 9194 0
= 9195 9193
imp 9196 83
all 9197
imp 9198 83
+ 8507 0
spec 143 9200 262
= 5085 9193
imp 9202 83
all 9203
imp 9204 83
= 9195 5084
imp 9206 83
all 9207
imp 9208 83
+ 8493 20
s 9210
+ 9211 0
= 9212 5097
imp 9213 83
all 9214
imp 9215 83
= 9212 8
imp 9217 83
all 9218
imp 9219 83
imp 5106 9220
imp 9216 9221
+ 8526 96
s 9223
+ 9224 0
= 9225 20
imp 9226 83
all 9227
imp 9228 83
= 9225 8
imp 9230 83
all 9231
imp 9232 83
imp 92 9233
imp 9229 9234
all 9235
s 9200
spec 109 9237 262
spec 9236 5127 9238
spec 9222 9200 9239
+ 9237 1
= 9241 5127
spec 9207 1 262
+ 9194 1
= 9244 0
= 9237 450
= 9194 3387
= 9244 3390
imp 3389 9248
imp 9247 9249
= 9211 8
+ 9211 1
= 9252 11
imp 3389 9253
imp 9251 9254
all 9255
= 9224 8
+ 9224 20
= 9258 11
imp 187 9259
imp 9257 9260
all 9261
all 9262
spec 194 9237 262
spec 9263 1 9264
spec 9256 450 9265
spec 9250 3122 9266
= 9194 0
+ 54 9200
+ 54 9193
= 9270 0
= 9200 3415
= 9193 0
= 9270 2385
imp 9273 9274
imp 2384 9275
= 9210 0
+ 54 9210
= 9278 11
imp 9277 9279
imp 2389 9280
all 9281
spec 2399 9200 2400
spec 9282 2246 9283
spec 9276 3415 9284
mp 2382 9285 2469
= 9193 858
imp 88 9287
imp 8516 9288
= 9210 11
imp 187 9290
imp 8520 9291
all 9292
spec 8533 0 8534
spec 9293 458 9294
spec 9289 2974 9295
mp 8515 9296 9038
mp 3072 9297 3112
subst 9273 5326 3415 5376 9298
mp 9272 9286 9299
subst 9271 3416 450 3616 9300
spec 197 9200 262
subst 9268 9269 450 9301 9302
mp 9246 9267 9303
mp 3385 9304 4784
subst 9245 3123 450 3384 9305
subst 9245 450 5127 5284 9306
mp 9242 9243 9307
intro 9308
mp 9209 9240 9309
= 5401 8481
imp 9311 83
all 9312
imp 9313 83
= 5406 8493
imp 9315 83
all 9316
imp 9317 83
+ 8493 8
= 5102 9319
imp 9320 83
all 9321
imp 9322 83
imp 5070 9323
imp 9318 9324
= 5418 8526
imp 9326 83
all 9327
imp 9328 83
+ 8526 8
= 5423 9330
imp 9331 83
all 9332
imp 9333 83
imp 92 9334
imp 9329 9335
all 9336
spec 5450 8507 5451
spec 9337 9 9338
spec 9325 0 9339
= 11 245
imp 9341 83
all 9342
imp 9343 83
= 5459 8480
imp 9345 83
all 9346
imp 9347 83
= 5464 8492
imp 9349 83
all 9350
imp 9351 83
+ 8492 8
= 5406 9353
imp 9354 83
all 9355
imp 9356 83
imp 92 9357
imp 9352 9358
= 5476 8525
imp 9360 83
all 9361
imp 9362 83
+ 8525 8
= 5481 9364
imp 9365 83
all 9366
imp 9367 83
imp 92 9368
imp 9363 9369
all 9370
spec 5504 8506 5505
spec 9371 0 9372
spec 9359 258 9373
= 97 207
imp 9375 83
all 9376
imp 9377 83
spec 5529 111 5561
mp 5517 9379 5640
spec 5642 111 5643
mp 8465 9381 262
mp 9378 9380 9382
mp 9348 9374 9383
spec 93 258 5648
mp 259 9385 262
mp 9344 9384 9386
mp 9314 9340 9387
mp 166 9388 262
mp 9205 9310 9389
mp 9199 9201 9390
intro 9391
mp 182 5074 9392
mp 158 9192 9393
intro 9394
intro 9395
intro 9396
intro 9397
gen 9398
gen 9399
gen 9400
gen 9401
gen 9402
gen 9403
spec 8479 230 9404
spec 8472 207 9405
spec 8464 96 9406
spec 8456 20 9407
spec 8448 8 9408
spec 8441 0 9409
mp 267 9410 262
mp 265 9411 262
mp 235 9412 262
mp 259 9413 262
intro 9414
= 5577 269
imp 9416 83
all 9417
imp 9418 83
imp 9419 9162
imp 5682 9420
imp 5681 9421
= 8362 281
imp 9423 83
all 9424
imp 9425 83
imp 9426 92
imp 5696 9427
imp 5695 9428
all 9429
= 5066 294
imp 9431 83
all 9432
imp 9433 83
imp 9434 92
imp 5707 9435
imp 5706 9436
all 9437
all 9438
= 5066 111
imp 9440 83
all 9441
imp 9442 83
imp 9443 92
imp 5720 9444
imp 5719 9445
all 9446
all 9447
all 9448
imp 5728 9444
imp 5727 9450
all 9451
all 9452
all 9453
all 9454
s 5759
+ 9456 0
= 9457 5759
imp 9458 83
all 9459
imp 9460 83
spec 143 5810 262
+ 5744 258
+ 9463 9
+ 9464 0
= 9465 5759
imp 9466 83
all 9467
imp 9468 83
= 9457 9464
imp 9470 83
all 9471
imp 9472 83
s 5776
+ 9474 0
+ 5769 245
+ 9476 130
= 9475 9477
imp 9478 83
all 9479
imp 9480 83
+ 9477 0
= 9482 8
imp 9483 83
all 9484
imp 9485 83
= 9475 8
imp 9487 83
all 9488
imp 9489 83
imp 9486 9490
imp 9481 9491
+ 5995 111
s 9493
+ 9494 0
= 9495 20
imp 9496 83
all 9497
imp 9498 83
= 9495 8
imp 9500 83
all 9501
imp 9502 83
imp 92 9503
imp 9499 9504
all 9505
+ 5753 130
+ 9507 147
s 5810
spec 109 9509 262
spec 9506 9508 9510
spec 9492 5810 9511
+ 9509 1
= 9513 9508
spec 9471 1 262
+ 9456 1
= 9516 0
+ 441 444
+ 440 9518
+ 439 9519
+ 438 9520
+ 55 9521
= 0 9464
= 9464 0
+ 51 5823
+ 55 6422
+ 9525 9526
+ 5823 6422
= 9528 9521
+ 51 456
+ 55 466
+ 9530 9531
+ 55 448
= 9532 9533
imp 592 9534
imp 473 9535
= 595 8
= 5177 517
imp 9537 9538
imp 473 9539
all 9540
= 5182 217
imp 605 9542
imp 522 9543
all 9544
all 9545
+ 3700 554
= 9547 217
imp 7137 9548
imp 522 9549
all 9550
all 9551
all 9552
spec 570 5823 583
spec 9553 6422 9554
spec 9546 54 9555
spec 9541 9521 9556
spec 9536 0 9557
mp 473 9558 589
+ 5822 6421
= 9560 9520
+ 5879 6465
+ 55 447
= 9562 9563
imp 665 9564
imp 594 9565
= 666 8
= 670 517
imp 9567 9568
imp 594 9569
all 9570
= 679 217
imp 676 9572
imp 613 9573
all 9574
all 9575
spec 7170 6421 7171
spec 9576 54 9577
spec 9571 9520 9578
spec 9566 8 9579
mp 594 9580 662
+ 5821 6226
= 9582 9519
+ 5910 6498
+ 55 446
= 9584 9585
imp 711 9586
imp 594 9587
= 712 8
= 716 517
imp 9589 9590
imp 594 9591
all 9592
= 725 217
imp 722 9594
imp 613 9595
all 9596
all 9597
spec 5934 6226 5935
spec 9598 54 9599
spec 9593 9519 9600
spec 9588 20 9601
mp 594 9602 662
+ 5820 6225
= 9604 9518
+ 5943 6366
+ 55 445
= 9606 9607
imp 757 9608
imp 594 9609
= 758 8
= 762 517
imp 9611 9612
imp 594 9613
all 9614
= 771 217
imp 768 9616
imp 613 9617
all 9618
all 9619
spec 5967 6225 5968
spec 9620 54 9621
spec 9615 9518 9622
spec 9610 96 9623
mp 594 9624 662
spec 810 111 833
mp 594 9626 662
mp 803 9627 846
mp 9605 9625 9628
mp 9583 9603 9629
mp 9561 9581 9630
mp 9529 9559 9631
= 147 9526
= 9507 9525
= 9463 3632
+ 3632 0
= 9464 9636
imp 857 9637
imp 9635 9638
= 9476 8
= 9477 11
imp 863 9641
imp 9640 9642
all 9643
+ 5792 242
= 9645 8
+ 9645 20
= 9647 11
imp 187 9648
imp 9646 9649
all 9650
all 9651
spec 194 9507 262
spec 9652 147 9653
spec 9644 9525 9654
spec 9639 9526 9655
= 9463 0
+ 7597 6655
+ 7596 6228
= 9659 5823
+ 7605 6663
= 9661 9530
imp 8599 9662
imp 897 9663
= 8600 8
+ 7614 6671
= 9666 927
imp 9665 9667
imp 897 9668
all 9669
+ 7624 6679
= 9671 217
imp 8608 9672
imp 932 9673
all 9674
all 9675
spec 7642 6228 7643
spec 9676 1 9677
spec 9670 5823 9678
spec 9664 0 9679
mp 897 9680 978
+ 7595 6227
= 9682 5822
+ 7653 6284
= 9684 5879
imp 8641 9685
imp 594 9686
= 8642 8
= 8644 517
imp 9688 9689
imp 594 9690
all 9691
= 8650 217
imp 8649 9693
imp 613 9694
all 9695
all 9696
spec 7684 6227 7685
spec 9697 54 9698
spec 9692 5822 9699
spec 9687 8 9700
mp 594 9701 662
+ 7207 6226
= 9703 5821
+ 7691 6326
= 9705 5910
imp 8680 9706
imp 473 9707
= 8681 8
= 8683 517
imp 9709 9710
imp 473 9711
all 9712
= 8689 217
imp 8688 9714
imp 522 9715
all 9716
all 9717
spec 7716 6226 7717
spec 9718 54 9719
spec 9713 5821 9720
spec 9708 20 9721
mp 473 9722 589
+ 7332 6366
= 9724 5943
imp 1423 9725
imp 594 9726
= 8718 517
imp 6371 9728
imp 594 9729
all 9730
= 8722 217
imp 1433 9732
imp 613 9733
all 9734
all 9735
spec 7541 6225 7542
spec 9736 54 9737
spec 9731 5820 9738
spec 9727 96 9739
mp 594 9740 662
mp 6364 9741 6400
mp 9704 9723 9742
mp 9683 9702 9743
mp 9660 9681 9744
= 9463 7729
imp 2243 9746
imp 7728 9747
= 9476 11
imp 8082 9749
imp 7733 9750
all 9751
spec 7744 130 7745
spec 9752 7597 9753
spec 9748 6655 9754
mp 7726 9755 8190
mp 6805 9756 6982
subst 9657 9658 9525 9745 9757
mp 9634 9656 9758
+ 6423 6657
+ 6422 6656
= 9761 6422
+ 6432 6664
= 9763 9531
imp 3019 9764
imp 473 9765
= 3020 8
= 5243 517
imp 9767 9768
imp 473 9769
all 9770
= 5247 217
imp 3028 9772
imp 522 9773
all 9774
all 9775
spec 7253 6656 7254
spec 9776 54 9777
spec 9771 6422 9778
spec 9766 0 9779
mp 473 9780 589
+ 6421 5831
= 9782 6421
+ 6465 6708
= 9784 6465
imp 2063 9785
imp 897 9786
= 2064 8
= 3049 927
imp 9788 9789
imp 897 9790
all 9791
= 3053 217
imp 2072 9793
imp 932 9794
all 9795
all 9796
spec 6489 5831 6490
spec 9797 1 9798
spec 9792 6421 9799
spec 9787 8 9800
mp 897 9801 978
+ 6498 5911
= 9803 6498
imp 2105 9804
imp 897 9805
= 2109 927
imp 6750 9807
imp 897 9808
all 9809
= 2116 217
imp 2114 9811
imp 932 9812
all 9813
all 9814
spec 6522 5830 6523
spec 9815 1 9816
spec 9810 6226 9817
spec 9806 20 9818
mp 897 9819 978
mp 6745 9820 6800
mp 9783 9802 9821
mp 9762 9781 9822
= 2971 6570
imp 88 9824
imp 2404 9825
spec 2398 6423 3076
spec 9826 6657 9827
mp 6569 9828 6589
mp 6804 9829 7023
subst 2972 9760 9526 9823 9830
subst 857 196 9526 9831 3115
mp 9633 9759 9832
subst 9524 9527 9522 9632 9833
refl 9508
law 9835
subst 9523 9508 9522 9834 9836
+ 9522 7117
+ 9521 6656
= 9839 9521
+ 9533 7121
= 9841 9533
imp 3184 9842
imp 594 9843
= 3185 8
= 3187 517
imp 9845 9846
imp 594 9847
all 9848
= 3194 217
imp 3192 9850
imp 613 9851
all 9852
all 9853
+ 3150 96
= 9855 8
+ 3201 627
= 9857 217
imp 9856 9858
imp 613 9859
all 9860
all 9861
all 9862
spec 643 9521 656
spec 9863 6656 9864
spec 9854 54 9865
spec 9849 9521 9866
spec 9844 0 9867
mp 594 9868 662
+ 9520 5831
= 9870 9520
+ 9563 6708
= 9872 9563
imp 3225 9873
imp 594 9874
= 3226 8
= 3228 517
imp 9876 9877
imp 594 9878
all 9879
= 3235 217
imp 3233 9881
imp 613 9882
all 9883
all 9884
+ 3149 96
= 9886 8
+ 3242 627
= 9888 217
imp 9887 9889
imp 613 9890
all 9891
all 9892
all 9893
spec 643 9520 656
spec 9894 5831 9895
spec 9885 54 9896
spec 9880 9520 9897
spec 9875 8 9898
mp 594 9899 662
+ 9519 5830
= 9901 9519
+ 9585 5911
= 9903 9585
imp 3266 9904
imp 594 9905
= 3267 8
= 3269 517
imp 9907 9908
imp 594 9909
all 9910
= 3276 217
imp 3274 9912
imp 613 9913
all 9914
all 9915
+ 3148 96
= 9917 8
+ 3283 627
= 9919 217
imp 9918 9920
imp 613 9921
all 9922
all 9923
all 9924
spec 643 9519 656
spec 9925 5830 9926
spec 9916 54 9927
spec 9911 9519 9928
spec 9906 20 9929
mp 594 9930 662
+ 9518 5829
= 9932 9518
+ 9607 5944
= 9934 9607
imp 3307 9935
imp 594 9936
= 3308 8
= 3310 517
imp 9938 9939
imp 594 9940
all 9941
= 3317 217
imp 3315 9943
imp 613 9944
all 9945
all 9946
+ 3147 96
= 9948 8
+ 3324 627
= 9950 217
imp 9949 9951
imp 613 9952
all 9953
all 9954
all 9955
spec 643 9518 656
spec 9956 5829 9957
spec 9947 54 9958
spec 9942 9518 9959
spec 9937 96 9960
mp 594 9961 662
spec 3352 111 3375
mp 594 9963 662
mp 3348 9964 3378
mp 9933 9962 9965
mp 9902 9931 9966
mp 9871 9900 9967
mp 9840 9869 9968
= 9509 9522
= 9456 449
+ 449 0
= 9516 9972
imp 3389 9973
imp 9971 9974
= 9474 8
+ 9474 1
= 9977 11
imp 3389 9978
imp 9976 9979
all 9980
= 9494 8
+ 9494 20
= 9983 11
imp 187 9984
imp 9982 9985
all 9986
all 9987
spec 194 9509 262
spec 9988 1 9989
spec 9981 9522 9990
spec 9975 7117 9991
= 9456 0
+ 54 5810
+ 54 5759
= 9995 0
+ 6423 5824
+ 6422 5823
= 9998 9521
+ 6432 5840
= 10000 9533
imp 3449 10001
imp 473 10002
= 3450 8
= 3452 517
imp 10004 10005
imp 473 10006
all 10007
= 3458 217
imp 3457 10009
imp 522 10010
all 10011
all 10012
spec 7253 5823 7254
spec 10013 54 10014
spec 10008 9521 10015
spec 10003 0 10016
mp 473 10017 589
+ 6421 5822
= 10019 9520
+ 6465 5879
= 10021 9563
imp 3485 10022
imp 473 10023
= 3486 8
= 3488 517
imp 10025 10026
imp 473 10027
all 10028
= 3494 217
imp 3493 10030
imp 522 10031
all 10032
all 10033
spec 7292 5822 7293
spec 10034 54 10035
spec 10029 9520 10036
spec 10024 8 10037
mp 473 10038 589
+ 6226 5821
= 10040 9519
+ 6498 5910
= 10042 9585
imp 3513 10043
imp 473 10044
= 3514 8
= 3516 517
imp 10046 10047
imp 473 10048
all 10049
= 3522 217
imp 3521 10051
imp 522 10052
all 10053
all 10054
spec 6903 5821 6904
spec 10055 54 10056
spec 10050 9519 10057
spec 10045 20 10058
mp 473 10059 589
+ 6225 5820
= 10061 9518
+ 6366 5943
= 10063 9607
imp 3549 10064
imp 473 10065
= 3550 8
= 3552 517
imp 10067 10068
imp 473 10069
all 10070
= 3558 217
imp 3557 10072
imp 522 10073
all 10074
all 10075
spec 7357 5820 7358
spec 10076 54 10077
spec 10071 9518 10078
spec 10066 96 10079
mp 473 10080 589
spec 3581 111 3602
mp 473 10082 589
mp 3577 10083 3610
mp 10062 10081 10084
mp 10041 10060 10085
mp 10020 10039 10086
mp 9999 10018 10087
= 5810 5824
= 9995 6570
imp 5826 10090
imp 2404 10091
= 5776 0
+ 54 5776
= 10094 11
imp 10093 10095
imp 2389 10096
all 10097
spec 2399 5810 2400
spec 10098 6423 10099
spec 10092 5824 10100
mp 6569 10101 6589
mp 10089 10102 7113
subst 9996 9997 9522 10088 10103
spec 197 5810 262
subst 9993 9994 9522 10104 10105
mp 9970 9992 10106
mp 7179 10107 8215
subst 9517 9838 9522 9969 10108
subst 9517 9522 9508 9837 10109
mp 9514 9515 10110
intro 10111
mp 9473 9512 10112
+ 9463 0
= 10114 5758
imp 10115 83
all 10116
imp 10117 83
+ 9476 0
= 10119 5775
imp 10120 83
all 10121
imp 10122 83
+ 5775 8
= 9482 10124
imp 10125 83
all 10126
imp 10127 83
imp 166 10128
imp 10123 10129
+ 9645 0
= 10131 5995
imp 10132 83
all 10133
imp 10134 83
+ 9647 0
+ 5995 8
= 10136 10137
imp 10138 83
all 10139
imp 10140 83
imp 92 10141
imp 10135 10142
all 10143
+ 280 269
+ 10145 228
+ 10146 0
= 10147 96
imp 10148 83
all 10149
imp 10150 83
+ 10146 20
+ 10152 0
= 10153 119
imp 10154 83
all 10155
imp 10156 83
imp 92 10157
imp 10151 10158
all 10159
all 10160
spec 128 9507 262
spec 10161 5809 10162
spec 10144 147 10163
spec 10130 8 10164
+ 5744 0
= 10166 5757
imp 10167 83
all 10168
imp 10169 83
+ 5769 0
= 10171 5774
imp 10172 83
all 10173
imp 10174 83
+ 5774 8
= 10119 10176
imp 10177 83
all 10178
imp 10179 83
imp 9102 10180
imp 10175 10181
+ 5792 0
= 10183 5994
imp 10184 83
all 10185
imp 10186 83
+ 7739 0
+ 5994 8
= 10188 10189
imp 10190 83
all 10191
imp 10192 83
imp 92 10193
imp 10187 10194
all 10195
+ 10145 0
= 10197 96
imp 10198 83
all 10199
imp 10200 83
+ 10145 20
+ 10202 0
= 10203 119
imp 10204 83
all 10205
imp 10206 83
imp 92 10207
imp 10201 10208
all 10209
all 10210
spec 128 5753 262
spec 10211 5808 10212
spec 10196 130 10213
spec 10182 96 10214
= 253 5718
imp 10216 83
all 10217
imp 10218 83
= 8337 242
imp 10220 83
all 10221
imp 10222 83
+ 266 0
= 10224 228
imp 10225 83
all 10226
imp 10227 83
+ 228 8
= 10171 10229
imp 10230 83
all 10231
imp 10232 83
imp 9162 10233
imp 10228 10234
+ 268 0
= 10236 264
imp 10237 83
all 10238
imp 10239 83
+ 7928 0
+ 264 8
= 10241 10242
imp 10243 83
all 10244
imp 10245 83
imp 92 10246
imp 10240 10247
all 10248
+ 280 0
= 10250 96
imp 10251 83
all 10252
imp 10253 83
+ 280 20
+ 10255 0
= 10256 119
imp 10257 83
all 10258
imp 10259 83
imp 92 10260
imp 10254 10261
all 10262
all 10263
spec 128 5718 262
spec 10264 245 10265
spec 10249 111 10266
spec 10235 131 10267
= 10224 8
imp 10269 83
all 10270
imp 10271 83
imp 6413 10272
spec 94 5718 262
spec 10273 245 10274
mp 5727 10275 262
mp 10223 10268 10276
= 111 131
spec 9173 131 9174
= 0 5718
refl 131
law 10281
subst 10280 131 111 262 10282
mp 10278 10279 10283
mp 10219 10277 10284
mp 10170 10215 10285
mp 9443 10286 262
mp 10118 10165 10287
mp 178 10288 262
mp 9469 10113 10289
mp 9461 9462 10290
intro 10291
mp 349 351 10292
intro 10293
intro 10294
intro 10295
gen 10296
gen 10297
gen 10298
gen 10299
gen 10300
spec 9455 230 10301
spec 9449 206 10302
spec 9439 207 10303
spec 9430 111 10304
spec 9422 96 10305
mp 5680 10306 262
mp 267 10307 262
mp 234 10308 262
mp 257 262 10309
mp 259 9415 10310
intro 10311
mp 234 262 262
mp 235 10312 10313
mp 88 262 10314
intro 10315
mp 261 8435 10316
intro 10317
dne 10318
intro 10319
imp 260 83
imp 252 10321
mp 260 262 262
intro 10323
intro 10324
mp 10322 262 10325
intro 10326
dne 10327
mp 260 10320 10328
intro 10329
mp 252 262 262
intro 10331
intro 10332
mp 10322 262 10333
intro 10334
dne 10335
mp 252 10330 10336
intro 10337
imp 244 83
imp 236 10339
mp 244 262 262
intro 10341
intro 10342
mp 10340 262 10343
intro 10344
dne 10345
mp 244 10338 10346
intro 10347
mp 236 262 262
intro 10349
intro 10350
mp 10340 262 10351
intro 10352
dne 10353
mp 236 10348 10354
intro 10355
intro 10356
intro 10357
intro 10358
intro 10359
gen 10360
gen 10361
gen 10362
gen 10363
gen 10364
gen 10365
gen 10366
gen 10367
intro 10368
* 230 8
+ 10370 207
* 206 8
+ 10372 111
+ 10371 10373
= 10374 0
* 208 0
+ 10376 210
+ 230 206
* 10378 8
+ 207 111
+ 10379 10380
= 10381 0
+ 70 210
* 96 8
+ 10384 10380
+ 10384 0
= 10385 10386
refl 10383
law 10388
subst 10387 210 8 262 10389
+ 64 10380
= 10381 10391
refl 10377
law 10393
subst 10392 208 20 262 10394
subst 10382 10383 217 10390 10395
* 0 207
* 0 206
+ 96 111
+ 10398 10399
+ 10397 10400
= 0 10381
+ 10397 10398
+ 10403 10399
* 8 206
* 8 230
+ 10405 10406
+ 10407 0
+ 10406 0
+ 10405 10409
= 10408 10410
* 20 230
+ 10412 8
+ 10413 0
+ 10412 11
= 10414 10415
all 10416
spec 26 10397 262
spec 10417 10398 10418
spec 10411 10399 10419
+ 10403 210
+ 10407 10380
= 10422 10408
+ 0 207
= 253 10424
spec 18 111 262
spec 10425 96 10426
refl 10421
law 10428
subst 10423 210 10399 10427 10429
+ 0 10380
= 10381 10431
= 10379 0
+ 207 206
* 10434 0
+ 206 230
* 10436 8
= 10437 0
+ 214 212
+ 10372 10370
= 10440 0
+ 10397 212
+ 10405 10370
+ 10405 0
= 10443 10444
* 230 0
* 0 230
= 10446 10447
spec 66 206 262
spec 10448 0 10449
refl 10442
law 10451
subst 10445 212 10398 10450 10452
+ 0 10370
= 10440 10454
= 212 10398
spec 66 207 262
spec 10456 0 10457
refl 10439
law 10459
subst 10455 214 10397 10458 10460
subst 10441 10442 10403 10453 10461
* 10436 0
+ 212 10446
= 10463 10464
* 5582 0
+ 10446 59
= 10466 10467
all 10468
spec 80 207 262
spec 10469 206 10470
spec 10465 0 10471
subst 10438 10439 10403 10462 10472
= 10379 64
+ 0 230
= 237 10475
spec 18 206 262
spec 10476 207 10477
refl 10376
law 10479
subst 10474 208 10434 10478 10480
subst 10433 10435 10403 10473 10481
subst 10432 10376 10403 10482 10394
subst 10382 10421 10404 10430 10483
subst 10382 10404 10401 10420 10484
subst 10402 10377 10401 10485 10394
+ 10398 111
+ 10397 96
+ 10487 10488
+ 10406 207
+ 10405 111
+ 10490 10491
= 10492 0
+ 10397 10399
+ 10398 10494
+ 10406 10444
= 10496 10410
* 20 269
+ 10498 11
+ 10498 0
+ 8 10500
= 10499 10501
all 10502
spec 37 10398 262
spec 10503 10397 10504
spec 10497 10399 10505
+ 111 10488
+ 10398 10507
+ 207 10491
+ 10406 10509
= 10510 10409
= 10509 0
+ 10397 210
+ 10405 10380
= 10514 10444
refl 10513
law 10516
subst 10515 210 10399 10427 10517
+ 207 10444
+ 10405 253
= 10519 10520
+ 206 11
+ 8 4966
= 10522 10523
all 10524
spec 37 111 262
spec 10525 10397 10526
spec 10521 96 10527
subst 10512 10513 10494 10518 10528
refl 10508
law 10530
subst 10511 10507 10494 10529 10531
+ 10490 0
+ 10406 253
= 10533 10534
+ 10498 8
+ 10536 0
= 10537 10499
all 10538
spec 26 10398 262
spec 10539 111 10540
spec 10535 10488 10541
subst 10493 10508 10495 10532 10542
subst 10493 10495 10401 10506 10543
+ 10487 215
+ 10490 10373
= 10546 10533
+ 0 111
= 10373 10548
refl 215
law 10550
subst 10549 214 10397 10458 10551
refl 10545
law 10553
subst 10547 215 10488 10552 10554
+ 0 10373
= 10374 10556
= 10371 10424
refl 213
law 10559
subst 10558 212 10398 10450 10560
refl 216
law 10562
subst 10557 213 10487 10561 10563
subst 10375 10545 10489 10555 10564
subst 10375 10489 10401 10544 10565
subst 10375 10401 10377 10486 10566
subst 10375 10377 217 10396 10567
intro 10568
intro 10569
gen 10570
gen 10571
gen 10572
gen 10573
gen 10574
gen 10575
gen 10576
mp 227 10369 10577
intro 10578
+ 460 8
= 0 10580
= 10580 0
spec 6 0 262
= 10580 16
refl 200
law 10585
subst 10584 199 1 1917 10586
subst 10582 5 0 10583 10587
subst 10581 200 0 10588 10586
subst 187 0 200 10589 262
intro 10590
gen 10591
gen 10592
gen 10593
mp 205 10579 10594
intro 10595
spec 18 0 262
spec 17 54 10597
+ 8 54
= 0 10599
= 10599 0
s 2
s 2573
= 10603 147
refl 10602
law 10605
subst 10604 2 0 3084 10606
addS 0 1
law 10608
subst 10601 10602 147 10607 10609
refl 3606
law 10611
subst 10600 3606 147 10610 10612
subst 857 3606 196 10598 10613
gen 10614
mp 198 10596 10615
intro 10616
= 210 0
+ 8 20
+ 20 96
= 10620 28
refl 10619
law 10622
subst 10621 20 0 262 10623
+ 0 96
= 210 10625
refl 188
law 10627
subst 10626 96 8 262 10628
subst 10618 10619 11 10624 10629
intro 10630
intro 10631
gen 10632
gen 10633
gen 10634
gen 10635
mp 195 10617 10636
intro 10637
imp 158 83
spec 180 0 262
spec 179 8 10640
mp 10639 10641 262
mp 166 262 10642
intro 10643
dne 10644
intro 10645
gen 10646
gen 10647
mp 185 10638 10648
intro 10649
imp 5053 83
spec 169 0 262
spec 168 8 10652
imp 5735 344
spec 160 8 262
spec 10654 0 10655
mp 154 10656 262
mp 158 10653 10657
imp 187 105
spec 94 8 262
spec 10659 0 10660
subst 5053 0 8 262 5055
mp 88 10661 10662
mp 92 262 10663
intro 10664
mp 10651 10658 10665
intro 10666
gen 10667
gen 10668
mp 181 10650 10669
intro 10670
= 131 20
imp 10672 83
all 10673
imp 10674 83
spec 143 8 262
= 5066 20
imp 10677 83
all 10678
imp 10679 83
imp 92 5070
imp 10680 10681
= 246 20
imp 10683 83
all 10684
imp 10685 83
imp 92 9102
imp 10686 10687
all 10688
spec 109 9 262
spec 10689 0 10690
spec 10682 8 10691
imp 187 83
imp 10693 5070
imp 105 10694
spec 169 8 262
spec 10695 0 10696
mp 92 10697 262
mp 162 10698 262
mp 166 10692 10699
mp 158 10700 262
mp 10675 10676 10701
intro 10702
dne 10703
intro 10704
intro 10705
gen 10706
gen 10707
mp 174 10671 10708
intro 10709
spec 152 0 262
mp 146 10711 262
= 246 96
imp 10713 83
all 10714
imp 10715 83
spec 10714 0 262
= 283 0
= 0 117
refl 119
law 10720
subst 10719 119 20 262 10721
subst 251 20 119 10722 5045
= 283 112
= 0 20
refl 8
law 10726
subst 10725 8 147 262 10727
+ 54 10625
+ 96 147
+ 111 9
= 0 10731
= 10731 0
+ 96 196
+ 111 2971
= 10735 0
+ 54 97
+ 111 8
+ 54 10738
= 10739 196
= 112 10548
spec 18 96 262
spec 10741 0 10742
refl 10737
law 10744
subst 10740 97 10625 10743 10745
+ 111 196
+ 54 112
= 10747 10748
+ 207 11
+ 8 253
= 10750 10751
all 10752
spec 37 96 262
spec 10753 54 10754
spec 10749 0 10755
subst 10736 10737 10729 10746 10756
= 10731 112
refl 10730
law 10759
subst 10758 147 196 10614 10760
subst 10733 10734 10729 10757 10761
subst 10732 10730 10729 10762 10760
+ 1484 0
+ 2390 8
= 10765 0
+ 2390 0
= 10767 10748
+ 2971 0
+ 54 11
= 10769 10770
all 10771
spec 26 54 262
spec 10772 96 10773
spec 10768 0 10774
subst 10766 10737 10729 10746 10775
= 283 16
+ 96 54
spec 10741 54 10742
+ 111 54
= 0 10780
= 10780 0
s 2921
s 2841
= 10784 147
refl 10783
law 10786
subst 10785 2921 96 2923 10787
addS 96 1
law 10789
subst 10782 10783 258 10788 10790
refl 10778
law 10792
subst 10781 10778 258 10791 10793
subst 8082 10778 1484 10779 10794
refl 5066
law 10796
subst 10777 258 1484 10795 10797
subst 10718 10764 10729 10776 10798
subst 10718 10729 10730 10763 10799
subst 10724 147 8 10728 10800
subst 10718 119 20 10723 10801
mp 10677 10717 10802
intro 10803
mp 10716 262 10804
intro 10805
gen 10806
mp 150 10712 10807
intro 10808
dne 10809
mp 10680 262 10810
intro 10811
= 96 97
subst 5053 0 1 262 5055
= 0 2921
refl 2484
law 10816
subst 10815 2484 20 2486 10817
subst 10813 1 0 10814 10818
subst 2227 28 8 262 10819
mp 40 262 10820
intro 10821
dne 10822
mp 10680 262 10823
intro 10824
mp 146 10812 10825
intro 10826
dne 10827
mp 10680 262 10828
intro 10829
gen 10830
mp 91 262 10831
intro 10832
dne 10833
intro 10834
intro 10835
gen 10836
gen 10837
mp 170 10710 10838
intro 10839
= 11 130
imp 10841 83
all 10842
imp 10843 83
imp 182 10844
all 10845
imp 160 10846
all 10847
imp 86 83
= 11 1
imp 10850 83
all 10851
imp 10852 83
imp 10849 10853
all 10854
ind 160
spec 86 0 262
mp 86 262 10857
intro 10858
dne 10859
intro 10860
gen 10861
mp 10855 10856 10862
= 28 258
imp 10864 83
all 10865
imp 10866 83
spec 137 0 262
spec 136 20 10868
imp 4847 83
imp 10870 5458
spec 10871 0 262
= 246 9
imp 10873 83
all 10874
imp 10875 83
imp 4847 10876
spec 137 20 262
spec 10877 0 10878
mp 105 10879 262
subst 9102 147 8 10728 10880
mp 10680 262 10881
intro 10882
mp 5735 10872 10883
mp 344 10869 10884
subst 9344 147 8 10728 10885
mp 10867 262 10886
intro 10887
gen 10888
mp 150 10712 10889
intro 10890
dne 10891
mp 10844 262 10892
intro 10893
= 11 258
imp 10895 83
all 10896
imp 10897 83
spec 86 9 262
subst 10898 1 0 10814 10899
mp 10844 262 10900
intro 10901
mp 146 10894 10902
intro 10903
dne 10904
intro 10905
gen 10906
intro 10907
gen 10908
mp 10848 10863 10909
mp 161 10840 10910
intro 10911
= 147 1
imp 10913 83
= 9 147
imp 10915 83
all 10916
imp 10917 83
imp 10914 10918
imp 152 10919
all 10920
imp 4772 83
= 1 147
imp 10923 83
all 10924
imp 10925 83
imp 10922 10926
ind 152
mp 4772 262 4778
intro 10929
dne 10930
intro 10931
mp 10927 10928 10932
= 147 147
spec 10916 0 262
refl 147
law 10936
mp 10934 10935 10937
intro 10938
intro 10939
intro 10940
gen 10941
mp 10921 10933 10942
mp 153 10912 10943
intro 10944
nz 0
law 10946
+ 8 147
= 10948 2573
+ 0 9
= 10950 2
= 9 1
imp 10951 10952
+ 0 130
= 10954 16
= 130 8
imp 10955 10956
all 10957
spec 49 147 262
spec 10958 1 10959
spec 10953 8 10960
+ 20 9
= 10962 0
= 263 0
= 0 2484
refl 2573
law 10966
subst 10965 2573 8 2575 10967
subst 10964 8 2573 10968 262
+ 54 16
= 0 263
+ 2244 8
= 10972 0
+ 54 21
= 10974 196
= 28 45
spec 18 8 262
spec 10976 0 10977
refl 10770
law 10979
subst 10975 11 16 10978 10980
+ 2244 0
+ 54 28
= 10982 10983
spec 10772 8 10773
spec 10984 0 10985
subst 10973 10770 10970 10981 10986
= 263 16
spec 10976 54 10977
+ 20 54
= 0 10990
= 10990 0
s 2484
= 10993 147
refl 10603
law 10995
subst 10994 2573 8 2575 10996
addS 8 1
law 10998
subst 10992 10603 9 10997 10999
refl 10599
law 11001
subst 10991 10599 9 11000 11002
subst 863 10599 2971 10989 11003
refl 10
law 11005
subst 10988 9 2971 11004 11006
subst 10964 10769 10970 10987 11007
subst 10971 10 10970 11008 11006
+ 8 196
+ 20 2971
= 11011 0
+ 20 196
= 11013 10983
+ 96 11
+ 8 97
= 11015 11016
all 11017
spec 37 8 262
spec 11018 54 11019
spec 11014 0 11020
subst 11012 10770 10970 10981 11021
= 10962 28
refl 10948
law 11024
subst 11023 147 196 10614 11025
subst 10963 11010 10970 11022 11026
subst 10963 10970 10 11009 11027
subst 10963 10 2573 10969 11028
mp 10949 10961 11029
mp 10913 10947 11030
mp 83 262 11031
intro 11032
gen 11033
mp 141 262 11034
intro 11035
dne 11036
intro 11037
gen 11038
mp 144 10945 11039
intro 11040
= 5066 130
imp 11042 83
all 11043
imp 11044 83
spec 11043 0 262
= 5718 147
= 0 119
refl 28
law 11049
subst 11048 28 8 262 11050
subst 10725 8 28 11051 10727
+ 54 45
s 28
s 119
= 0 11055
= 11055 0
+ 45 54
+ 8 96
+ 11059 54
= 11060 0
+ 0 2244
= 11010 10770
spec 37 0 262
spec 36 54 11064
spec 11063 20 11065
+ 0 10990
+ 8 10778
= 11068 11
= 97 10625
spec 18 20 262
spec 11070 54 11071
refl 11067
law 11073
subst 11069 10990 2244 11072 11074
+ 11059 0
= 11076 11016
spec 26 0 262
spec 25 20 11078
spec 11077 54 11079
subst 11061 11067 11062 11075 11080
subst 11061 11062 11053 11066 11081
s 45
= 0 11060
+ 45 1
s 11085
+ 11059 1
s 11087
= 11088 147
add0 45
law 11090
refl 11086
law 11092
subst 11089 11085 45 11091 11093
addS 45 1
law 11095
subst 11061 11086 11083 11094 11096
refl 11058
law 11098
subst 11084 11058 11083 11097 11099
= 11055 147
spec 11070 0 11071
refl 11054
law 11103
subst 11101 28 45 11102 11104
subst 11057 11083 11058 11100 11105
subst 11057 11058 11053 11082 11106
subst 11056 11054 11053 11107 11104
+ 1484 8
= 11109 0
+ 54 119
= 11111 196
refl 10983
law 11113
subst 11112 28 45 11102 11114
= 10764 10737
spec 10772 20 10773
spec 11116 0 11117
subst 11110 10983 11053 11115 11118
= 5718 16
= 0 10778
= 10778 0
= 10783 147
refl 10993
law 11124
subst 11123 2484 20 2486 11125
addS 20 1
law 11127
subst 11122 10993 130 11126 11128
refl 10990
law 11130
subst 11121 10990 130 11129 11131
subst 2243 10990 2244 11072 11132
subst 11120 130 2244 11133 10282
subst 6408 10982 11053 11119 11134
subst 6408 11053 11054 11108 11135
subst 11047 28 8 11052 11136
mp 132 11046 11137
intro 11138
mp 11045 262 11139
intro 11140
gen 11141
mp 91 262 11142
intro 11143
dne 11144
intro 11145
gen 11146
gen 11147
mp 138 11041 11148
intro 11149
+ 207 96
+ 11151 0
= 11152 117
imp 11153 83
all 11154
imp 11155 83
+ 206 111
+ 11157 0
= 11158 11151
imp 11159 83
all 11160
imp 11161 83
+ 11151 11
= 11163 117
spec 11160 11 262
+ 11157 21
= 11166 10625
+ 207 8
+ 206 20
= 0 11169
refl 11168
law 11171
subst 11170 11168 111 262 11172
refl 111
law 11174
subst 287 111 11168 11173 11175
+ 11169 0
= 11166 11177
= 0 10738
refl 97
law 11180
subst 11179 97 20 262 11181
subst 251 20 97 11182 5045
= 11166 0
+ 96 207
+ 8 11185
+ 0 11186
+ 11168 97
+ 11169 10738
= 0 11189
= 11189 0
+ 8 207
+ 11192 10625
+ 20 206
+ 8 111
+ 11194 11195
= 11196 0
+ 0 11185
+ 8 11198
spec 11018 0 11019
spec 35 11185 11200
+ 207 10625
+ 8 11202
+ 206 11195
+ 20 11204
= 11205 28
= 11204 0
+ 0 11151
+ 8 11157
= 11209 11
+ 0 206
= 4966 11211
spec 18 207 262
spec 11212 96 11213
refl 11208
law 11215
subst 11210 11151 11185 11214 11216
+ 230 11
+ 8 237
= 11218 11219
all 11220
spec 37 207 262
spec 11221 0 11222
spec 10524 96 11223
subst 11207 11208 11198 11217 11224
refl 11203
law 11226
subst 11206 11202 11198 11225 11227
+ 11194 0
+ 20 4966
= 11229 11230
+ 119 0
= 11232 11015
all 11233
spec 26 8 262
spec 11234 207 11235
spec 11231 10625 11236
subst 11197 11203 11199 11228 11237
subst 11197 11199 11187 11201 11238
+ 11192 97
+ 11194 10738
= 11241 11229
refl 11240
law 11243
subst 11242 97 10625 10743 11244
+ 0 10738
= 11189 11246
spec 11212 8 11213
refl 11188
law 11249
subst 11247 11168 11192 11248 11250
subst 11191 11240 11193 11245 11251
subst 11191 11193 11187 11239 11252
subst 11190 11188 11187 11253 11250
+ 11185 16
+ 111 206
+ 11256 10619
= 11257 0
+ 0 11192
+ 96 11259
+ 8 11194
+ 111 11261
= 11262 0
+ 96 11192
+ 0 11264
+ 111 11194
+ 8 11266
= 11267 11
+ 111 28
+ 20 112
= 11269 11270
spec 10753 8 10754
spec 11271 207 11272
refl 11265
law 11274
subst 11268 11264 11186 11273 11275
+ 111 11
+ 8 112
= 11277 11278
spec 10753 0 10754
spec 11279 11192 11280
subst 11263 11265 11187 11276 11281
+ 207 16
+ 96 11283
+ 206 10619
+ 111 11285
= 11286 112
= 11285 0
+ 0 11168
+ 8 11169
= 11290 11
refl 11289
law 11292
subst 11291 11168 11192 11248 11293
spec 10524 8 11223
subst 11288 11289 11259 11294 11295
refl 11284
law 11297
subst 11287 11283 11259 11296 11298
+ 11256 0
+ 111 4966
= 11300 11301
+ 11168 0
= 11303 10750
all 11304
spec 26 96 262
spec 11305 207 11306
spec 11302 16 11307
subst 11258 11284 11260 11299 11308
subst 11258 11260 11187 11282 11309
+ 11185 11
+ 11256 21
= 11312 11300
refl 11311
law 11314
subst 11313 11 16 10978 11315
+ 0 21
= 11166 11317
refl 11163
law 11319
subst 11318 11151 11185 11214 11320
subst 11184 11311 11255 11316 11321
subst 11184 11255 11187 11310 11322
subst 11184 11187 11188 11254 11323
subst 11178 97 20 11183 11324
subst 11167 11168 111 11176 11325
mp 11164 11165 11326
intro 11327
mp 11162 262 11328
intro 11329
gen 11330
mp 100 262 11331
intro 11332
dne 11333
mp 11156 262 11334
intro 11335
gen 11336
mp 115 262 11337
intro 11338
dne 11339
intro 11340
intro 11341
gen 11342
gen 11343
gen 11344
gen 11345
mp 129 11150 11346
intro 11347
= 112 20
imp 11349 83
all 11350
imp 11351 83
= 11277 20
spec 9156 11 262
+ 207 21
= 11355 0
= 11355 16
+ 207 20
= 0 11358
refl 10738
law 11360
subst 11359 10738 96 262 11361
refl 96
law 11363
subst 275 96 10738 11362 11364
+ 0 11195
+ 10738 0
+ 11358 8
= 0 11368
= 11368 0
+ 11195 0
+ 20 207
+ 11372 8
= 11373 0
+ 8 10548
spec 35 111 11200
+ 20 11168
= 11377 28
spec 10425 0 10426
refl 11278
law 11380
subst 11378 112 10548 11379 11381
+ 11372 0
+ 20 253
= 11383 11384
spec 11234 111 11235
spec 11385 0 11386
subst 11374 11278 11375 11382 11387
subst 11374 11375 11366 11376 11388
= 11368 16
spec 10425 8 10426
refl 11367
law 11392
subst 11390 10738 11195 11391 11393
subst 11370 11371 11366 11389 11394
subst 11369 11367 11366 11395 11393
+ 111 16
+ 207 10619
= 11398 0
+ 8 11358
= 11400 11
refl 11246
law 11402
subst 11401 10738 11195 11391 11403
spec 10525 0 10526
spec 10752 8 11405
subst 11399 11246 11366 11404 11406
= 11355 253
refl 11277
law 11409
subst 11408 11 16 10978 11410
subst 11356 11397 11366 11407 11411
subst 11356 11366 11367 11396 11412
subst 11357 10738 96 11365 11413
subst 11356 97 20 11183 11414
mp 11353 11354 11415
intro 11416
mp 9158 262 11417
intro 11418
gen 11419
mp 100 262 11420
intro 11421
dne 11422
mp 11352 262 11423
intro 11424
gen 11425
mp 100 262 11426
intro 11427
dne 11428
intro 11429
intro 11430
gen 11431
gen 11432
gen 11433
mp 110 11348 11434
intro 11435
= 2573 0
spec 90 1 262
= 2484 0
subst 11439 8 0 262 2575
mp 11437 11438 11440
intro 11441
intro 11442
gen 11443
gen 11444
mp 95 11436 11445
intro 11446
spec 84 0 262
mp 6 11448 10583
intro 11449
gen 11450
mp 87 11447 11451
intro 11452
* 188 8
= 11454 0
* 0 21
* 8 188
= 11457 0
* 0 20
+ 11459 64
* 8 96
* 8 20
+ 11461 11462
= 11463 0
+ 70 64
+ 10384 11462
= 11466 10386
spec 66 0 262
spec 65 8 11468
refl 11465
law 11470
subst 11467 64 59 11469 11471
+ 0 11462
= 11463 11473
spec 65 20 11468
refl 11460
law 11476
subst 11474 11459 70 11475 11477
subst 11464 11465 77 11472 11478
* 8 97
+ 11461 59
= 11480 11481
spec 74 0 262
spec 73 20 11483
spec 11482 8 11484
subst 11458 11460 77 11479 11485
* 188 0
* 0 188
= 11487 11488
spec 66 21 262
spec 11489 0 11490
subst 11455 11456 77 11486 11491
gen 11492
gen 11493
gen 11494
mp 81 11453 11495
intro 11496
* 20 10948
* 20 147
+ 69 11499
= 11498 11500
imp 72 11501
all 11502
* 8 2
* 8 1
+ 59 11505
= 11504 11506
ind 72
* 20 2573
= 11509 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 11513 11514
* 20 1
= 0 11516
mul0 8
law 11518
refl 11505
law 11520
subst 11517 11505 1 11519 11521
refl 11512
law 11523
subst 11515 1 11505 11522 11524
= 0 11513
add0 59
law 11527
subst 11526 11512 59 11528 11524
subst 11511 11512 11506 11525 11529
= 11509 70
refl 11504
law 11532
subst 11531 2 0 3084 11533
subst 11510 59 11506 11530 11534
mp 11507 11508 11535
* 96 10962
= 11537 0
* 20 12
s 21
* 96 11540
= 11541 0
+ 68 20
* 96 21
+ 11544 96
= 11545 0
+ 71 20
* 96 20
+ 11548 10384
+ 11549 96
= 11550 0
+ 70 20
+ 69 11552
+ 10384 96
+ 11548 11554
+ 11548 0
= 11555 11556
* 96 9
= 0 11558
mulS 20 0
law 11560
refl 11499
law 11562
subst 11559 11499 11552 11561 11563
refl 11553
law 11565
subst 11557 11552 11499 11564 11566
+ 11549 0
+ 11548 10386
= 11568 11569
* 111 96
+ 11571 8
+ 11572 0
+ 11571 11
= 11573 11574
all 11575
spec 26 69 262
spec 11576 70 11577
spec 11570 20 11578
subst 11551 11553 11500 11567 11579
= 11545 10625
refl 11543
law 11582
subst 11581 68 71 262 11583
subst 11546 11547 11500 11580 11584
mulS 20 11
law 11586
subst 11542 11543 11500 11585 11587
* 96 0
= 11537 11589
addS 8 0
law 11591
refl 11498
law 11593
subst 11590 10948 12 11592 11594
subst 11538 11539 11500 11588 11595
intro 11596
gen 11597
mp 11503 11536 11598
gen 11599
gen 11600
mp 75 11497 11601
intro 11602
* 8 147
* 147 8
= 11604 11605
imp 65 11606
all 11607
* 0 1
= 11609 51
ind 65
= 11505 0
= 0 459
refl 51
law 11614
subst 11613 51 1 1939 11615
mul0 0
law 11617
subst 11612 1 51 11616 11618
mp 11610 11611 11619
* 20 9
= 11621 0
+ 59 8
+ 69 20
= 11624 0
+ 64 8
* 9 20
= 0 11627
spec 62 0 262
spec 61 8 11629
refl 11605
law 11631
subst 11628 11605 11626 11630 11632
= 11624 45
refl 11623
law 11635
subst 11634 59 64 262 11636
subst 11625 11626 11605 11633 11637
mulS 8 0
law 11639
subst 11622 11623 11605 11638 11640
intro 11641
gen 11642
mp 11608 11620 11643
gen 11644
mp 67 11603 11645
intro 11646
* 9 147
+ 11604 147
= 11648 11649
imp 61 11650
all 11651
* 147 1
+ 11609 1
= 11653 11654
ind 61
* 9 1
= 11657 0
+ 11505 1
= 0 11659
add0 11609
law 11661
refl 11654
law 11663
subst 11660 11654 11609 11662 11664
= 0 11505
refl 11609
law 11667
subst 11666 11609 1 11618 11668
subst 3389 11609 11654 11665 11669
mul0 147
law 11671
subst 11658 1 11654 11670 11672
mp 11655 11656 11673
* 130 9
= 11675 0
+ 58 9
* 130 8
+ 11678 130
= 11679 0
+ 60 9
+ 69 8
+ 11682 130
= 11683 0
+ 60 8
s 11685
+ 11682 20
s 11687
= 11688 0
+ 11623 0
s 11690
+ 11624 8
s 11692
= 11693 0
+ 11623 147
+ 11624 9
= 11696 10950
= 0 11621
refl 11604
law 11699
subst 11698 11604 11623 11640 11700
refl 11695
law 11702
subst 11697 11623 11604 11701 11703
= 0 11696
addS 11623 0
law 11706
subst 11705 11695 11691 11707 11703
subst 11694 11695 11649 11704 11708
= 11688 147
+ 11682 0
+ 11514 8
= 11711 11712
+ 11548 8
+ 11714 0
+ 11556 8
= 11715 11716
all 11717
spec 32 59 262
spec 11718 0 11719
spec 11713 8 11720
refl 11686
law 11722
subst 11710 11685 11690 11721 11723
subst 11689 11691 11649 11709 11724
addS 60 8
law 11726
subst 11684 11686 11649 11725 11727
= 11679 10954
refl 11677
law 11730
subst 11729 58 60 262 11731
subst 11680 11681 11649 11728 11732
mulS 9 0
law 11734
subst 11676 11677 11649 11733 11735
intro 11736
gen 11737
mp 11652 11674 11738
gen 11739
mp 63 11647 11740
intro 11741
* 54 147
= 11743 147
imp 56 11744
all 11745
* 54 1
= 11747 1
ind 56
mul0 54
law 11750
mp 11748 11749 11751
* 54 9
= 11753 0
+ 438 54
= 11755 0
s 1796
+ 438 1
s 11758
= 11759 0
s 55
s 438
= 11762 147
refl 11761
law 11764
subst 11763 55 0 262 11765
= 11759 147
add0 55
law 11768
refl 11757
law 11770
subst 11767 1796 55 11769 11771
subst 11760 11761 147 11766 11772
addS 55 1
law 11774
subst 11756 11757 147 11773 11775
mulS 54 0
law 11777
subst 11754 1469 147 11776 11778
intro 11779
gen 11780
mp 11746 11752 11781
mp 57 11742 11782
intro 11783
* 1 147
= 11785 1
imp 52 11786
all 11787
* 1 1
= 11789 1
ind 52
mul0 1
law 11792
mp 11790 11791 11793
* 1 9
= 11795 0
+ 459 1
= 11797 0
add0 51
law 11799
subst 11798 51 1 262 11800
mulS 1 0
law 11802
subst 11796 1145 1 11801 11803
intro 11804
gen 11805
mp 11788 11794 11806
mp 53 11784 11807
intro 11808
= 97 28
= 96 20
imp 11810 11811
= 112 11
= 111 8
imp 11813 11814
all 11815
spec 43 20 262
spec 11816 8 11817
spec 11812 0 11818
= 119 0
= 11059 0
spec 17 8 10597
subst 11821 16 11 11822 262
subst 11820 45 11 11823 11102
mp 39 11819 11824
intro 11825
gen 11826
gen 11827
gen 11828
mp 50 11809 11829
intro 11830
+ 20 147
= 11832 10948
imp 11833 40
imp 41 11834
all 11835
= 2573 2
imp 11837 88
ind 41
subst 11439 2 0 3084 262
subst 187 2573 0 11840 10968
intro 11841
mp 11838 11839 11842
= 11054 12
inj 28 11
law 11845
+ 96 9
= 11847 0
subst 11848 10948 12 11592 262
= 0 11847
addS 20 0
law 11851
refl 11832
law 11853
subst 11850 11832 11054 11852 11854
subst 11057 11832 12 11849 11855
mp 11844 11846 11856
mp 39 262 11857
intro 11858
intro 11859
gen 11860
mp 11836 11843 11861
gen 11862
gen 11863
mp 44 11831 11864
intro 11865
+ 96 21
= 11867 0
+ 188 8
= 11869 0
+ 10619 0
+ 10620 0
+ 20 97
= 11872 11873
spec 11234 20 11235
spec 11874 0 11875
= 11869 16
spec 11070 8 11071
refl 22
law 11879
subst 11877 21 10619 11878 11880
subst 11870 11871 34 11876 11881
= 0 11869
+ 188 0
+ 96 28
= 11884 11885
= 11367 11277
all 11887
spec 26 20 262
spec 11888 8 11889
spec 11886 0 11890
subst 11883 22 23 11891 11880
subst 11868 22 34 11882 11892
gen 11893
gen 11894
gen 11895
mp 38 11866 11896
intro 11897
+ 20 16
+ 119 20
= 0 11900
spec 11888 0 11889
spec 11233 8 11902
refl 29
law 11904
subst 11901 29 11899 11903 11905
= 11867 97
refl 23
law 11908
subst 11907 11 16 10978 11909
subst 11868 11899 29 11906 11910
subst 11870 23 29 11911 11891
gen 11912
gen 11913
gen 11914
mp 33 11898 11915
intro 11916
+ 21 147
+ 20 10948
= 11918 11919
imp 24 11920
all 11921
+ 11 1
+ 8 2
= 11923 11924
ind 24
+ 21 1
= 11927 0
= 21 28
= 0 2573
refl 2
law 11931
subst 11930 2 0 3084 11932
refl 11
law 11934
subst 11929 0 2 11933 11935
add0 11
law 11937
subst 11928 11 11924 11936 11938
mp 11925 11926 11939
+ 188 9
= 11941 0
s 22
s 11869
= 11944 0
s 23
s 11867
= 11947 0
+ 20 12
+ 96 11540
= 11950 97
= 0 10962
subst 11952 10948 12 11592 11025
refl 11949
law 11954
subst 11951 12 10948 11953 11955
= 0 11950
addS 20 11
law 11958
subst 11957 11949 11946 11959 11955
subst 11948 11949 11919 11956 11960
= 11944 147
refl 11943
law 11963
subst 11962 22 23 262 11964
subst 11945 11946 11919 11961 11965
addS 21 0
law 11967
subst 11942 11943 11919 11966 11968
intro 11969
gen 11970
mp 11922 11940 11971
gen 11972
gen 11973
mp 27 11917 11974
intro 11975
+ 147 8
= 10948 11977
imp 17 11978
all 11979
= 2 5
ind 17
= 0 2567
refl 5
law 11984
subst 11983 5 0 10583 11985
subst 11437 0 5 11986 3084
mp 11981 11982 11987
= 11540 0
s 16
+ 9 20
= 0 11991
spec 14 0 262
spec 13 8 11993
refl 11977
law 11995
subst 11992 11977 11990 11994 11996
= 11540 147
refl 12
law 11999
subst 11998 11 16 262 12000
subst 11989 11990 11977 11997 12001
subst 10963 12 11977 12002 11592
intro 12003
gen 12004
mp 11980 11988 12005
gen 12006
mp 19 11976 12007
intro 12008
+ 9 147
s 10948
= 12010 12011
imp 13 12012
all 12013
+ 147 1
= 12015 10602
ind 13
+ 9 1
= 12018 0
subst 10915 0 2 11933 10937
add0 147
law 12021
subst 12019 147 10602 12020 12022
mp 12016 12017 12023
+ 130 9
= 12025 0
s 10
s 263
= 12028 0
s 12
s 11540
= 12031 147
refl 12030
law 12033
subst 12032 12 10948 11953 12034
= 12028 147
refl 12027
law 12037
subst 12036 10 12 262 12038
subst 12029 12030 12011 12035 12039
addS 9 0
law 12041
subst 12026 12027 12011 12040 12042
intro 12043
gen 12044
mp 12014 12024 12045
gen 12046
mp 15 12009 12047
intro 12048
+ 1 147
= 12050 147
imp 6 12051
all 12052
ind 6
mp 897 12054 2492
+ 1 9
= 12056 0
s 5
s 2567
= 12059 147
refl 12058
law 12061
subst 12060 5 0 262 12062
addS 1 0
law 12064
subst 12057 12058 147 12063 12065
intro 12066
gen 12067
mp 12053 12055 12068
mp 7 12049 12069
intro 12070
gen 3084
mp 4 12071 12072"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → ((((Nat.succ n2) + n4) = n0) → ((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n1) → False)) → False) → (n5 = n2)) → ((((∀ n8 : Nat, (((n1 + n8) = n2) → False)) → False) → (n5 = (Nat.succ n2))) → False)) → False) → ((((Nat.succ n5) + n6) = (Nat.succ n0)) → ((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n3) → False)) → False) → (n7 = n4)) → ((((∀ n8 : Nat, (((n3 + n8) = n4) → False)) → False) → (n7 = (Nat.succ n4))) → False)) → False) → (n6 = n7)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → ((((Nat.succ n2) + n4) = n0) → ((((∃ n8 : Nat, (((Nat.succ n2) + n8) = n1)) → (n5 = n2)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n2)) → (n5 = (Nat.succ n2)))) → ((((Nat.succ n5) + n6) = (Nat.succ n0)) → ((((∃ n8 : Nat, (((Nat.succ n4) + n8) = n3)) → (n7 = n4)) ∧ ((∃ n8 : Nat, ((n3 + n8) = n4)) → (n7 = (Nat.succ n4)))) → (n6 = n7)))))))))))))) :=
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
