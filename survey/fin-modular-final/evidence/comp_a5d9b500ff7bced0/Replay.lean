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
+ 10 12
= 13 2
bot
imp 14 15
all 16
imp 17 15
v n2
z
s 20
+ 19 21
= 22 8
imp 18 23
+ 2 12
= 25 4
imp 26 15
all 27
imp 28 15
= 19 8
imp 29 30
imp 31 15
imp 24 32
imp 33 15
+ 7 12
= 35 0
imp 36 15
all 37
imp 38 15
v n1
+ 40 21
= 41 6
imp 39 42
+ 0 12
= 44 6
imp 45 15
all 46
imp 47 15
= 40 6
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
v n7
s 228
+ 229 0
= 230 111
imp 231 83
all 232
imp 233 83
+ 20 54
= 235 96
imp 234 236
= 112 228
imp 238 83
all 239
imp 240 83
= 20 96
imp 241 242
s 207
+ 244 0
= 245 206
imp 246 83
all 247
imp 248 83
+ 8 54
= 250 207
imp 249 251
+ 206 0
= 253 207
imp 254 83
all 255
imp 256 83
= 8 207
imp 257 258
imp 234 83
hyp
= 10 228
+ 244 96
= 263 229
s 206
+ 265 111
v n8
s 267
= 266 268
= 131 267
= 96 111
= 235 206
= 96 0
imp 272 273
imp 271 274
imp 270 275
imp 269 276
+ 229 207
v n9
s 279
= 278 280
= 10 279
= 111 207
= 250 228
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
= 20 206
= 250 267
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
= 250 279
imp 309 187
imp 242 310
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
= 250 111
imp 323 187
imp 242 324
imp 322 325
imp 321 326
all 327
all 328
all 329
all 330
= 318 244
= 10 207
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
= 112 8
imp 345 83
all 346
imp 347 83
= 11 111
imp 349 83
all 350
imp 351 83
imp 352 273
imp 348 353
spec 173 20 261
spec 354 0 355
= 10 96
imp 357 83
all 358
imp 359 83
imp 360 83
spec 184 0 261
spec 183 20 362
+ 130 8
+ 265 364
+ 365 111
+ 366 207
+ 367 96
s 368
+ 369 0
= 370 368
imp 371 83
all 372
imp 373 83
+ 244 10
+ 375 96
+ 376 111
+ 377 20
spec 143 378 261
+ 244 111
+ 380 206
+ 381 96
+ 382 235
+ 383 9
+ 384 0
= 385 368
imp 386 83
all 387
imp 388 83
= 370 384
imp 390 83
all 391
imp 392 83
s 96
+ 394 20
+ 229 395
+ 396 207
+ 397 206
+ 398 111
s 399
+ 400 0
+ 265 207
+ 402 228
+ 403 111
+ 96 54
+ 404 405
+ 406 130
= 401 407
imp 408 83
all 409
imp 410 83
+ 407 0
= 412 8
imp 413 83
all 414
imp 415 83
= 401 8
imp 417 83
all 418
imp 419 83
imp 416 420
imp 411 421
+ 268 318
+ 423 206
+ 424 228
+ 425 207
s 426
+ 427 0
= 428 20
imp 429 83
all 430
imp 431 83
= 428 8
imp 433 83
all 434
imp 435 83
imp 92 436
imp 432 437
all 438
+ 318 207
+ 440 20
+ 441 250
+ 442 147
s 378
spec 109 444 261
spec 439 443 445
spec 422 378 446
+ 444 1
= 448 443
spec 391 1 261
+ 369 1
= 451 0
* 54 8
* 54 20
* 54 96
* 54 111
* 54 207
s 54
s 458
+ 457 459
+ 456 460
+ 455 461
+ 454 462
+ 453 463
+ 55 464
= 0 384
= 384 0
+ 457 458
+ 456 468
+ 455 469
+ 454 470
+ 453 471
+ 51 472
* 1 8
* 1 96
* 1 111
* 1 207
+ 477 54
+ 476 478
+ 475 479
+ 199 480
+ 474 481
+ 55 482
+ 473 483
+ 472 482
= 485 464
+ 1 54
= 487 54
* 54 206
+ 489 458
+ 457 490
+ 456 491
+ 455 492
+ 454 493
* 1 206
+ 495 54
+ 477 496
+ 476 497
+ 475 498
+ 199 499
+ 494 500
+ 489 459
+ 457 502
+ 456 503
+ 455 504
+ 454 505
= 501 506
+ 51 494
+ 55 500
+ 508 509
+ 55 506
= 510 511
imp 507 512
imp 488 513
* 54 228
+ 515 458
+ 489 516
+ 457 517
+ 456 518
+ 455 519
* 1 228
+ 521 54
+ 495 522
+ 477 523
+ 476 524
+ 475 525
+ 520 526
= 527 8
+ 51 520
+ 55 526
+ 529 530
+ 55 8
= 531 532
imp 528 533
imp 488 534
all 535
= 487 20
* 54 267
+ 538 458
+ 515 539
+ 489 540
+ 457 541
+ 456 542
* 1 267
+ 544 54
+ 521 545
+ 495 546
+ 477 547
+ 476 548
+ 543 549
= 550 8
+ 51 543
+ 55 549
+ 552 553
= 554 217
imp 551 555
imp 537 556
all 557
all 558
* 54 279
+ 560 458
+ 538 561
+ 515 562
+ 489 563
+ 457 564
+ 565 96
= 566 8
+ 51 565
+ 55 96
+ 568 569
= 570 217
imp 567 571
imp 537 572
all 573
all 574
all 575
+ 51 111
+ 577 569
= 578 217
imp 211 579
imp 537 580
all 581
all 582
all 583
all 584
+ 1 207
= 586 20
+ 577 215
= 588 217
imp 211 589
imp 587 590
all 591
all 592
all 593
all 594
all 595
spec 226 1 261
spec 596 54 597
spec 585 472 598
spec 576 482 599
spec 559 54 600
spec 536 464 601
spec 514 0 602
spec 6 54 261
mp 488 603 604
+ 471 481
= 606 463
+ 54 1
= 608 54
+ 493 499
= 610 505
+ 55 493
+ 51 499
+ 612 613
+ 55 505
= 614 615
imp 611 616
imp 609 617
+ 519 525
= 619 8
+ 55 519
+ 51 525
+ 621 622
= 623 532
imp 620 624
imp 609 625
all 626
= 608 20
+ 542 548
= 629 8
+ 55 542
+ 51 548
+ 631 632
= 633 217
imp 630 634
imp 628 635
all 636
all 637
+ 564 96
= 639 8
+ 55 564
+ 51 96
+ 641 642
= 643 217
imp 640 644
imp 628 645
all 646
all 647
all 648
+ 55 111
+ 650 642
= 651 217
imp 211 652
imp 628 653
all 654
all 655
all 656
all 657
+ 54 207
= 659 20
+ 650 215
= 661 217
imp 211 662
imp 660 663
all 664
all 665
all 666
all 667
all 668
spec 226 54 261
spec 669 1 670
spec 658 471 671
spec 649 481 672
spec 638 54 673
spec 627 463 674
spec 618 8 675
spec 3 54 261
mp 609 676 677
+ 470 480
= 679 462
+ 492 498
= 681 504
+ 55 492
+ 51 498
+ 683 684
+ 55 504
= 685 686
imp 682 687
imp 609 688
+ 518 524
= 690 8
+ 55 518
+ 51 524
+ 692 693
= 694 532
imp 691 695
imp 609 696
all 697
+ 541 547
= 699 8
+ 55 541
+ 51 547
+ 701 702
= 703 217
imp 700 704
imp 628 705
all 706
all 707
+ 563 96
= 709 8
+ 55 563
+ 711 642
= 712 217
imp 710 713
imp 628 714
all 715
all 716
all 717
spec 658 470 671
spec 718 480 719
spec 708 54 720
spec 698 462 721
spec 689 20 722
mp 609 723 677
+ 469 479
= 725 461
+ 491 497
= 727 503
+ 55 491
+ 51 497
+ 729 730
+ 55 503
= 731 732
imp 728 733
imp 609 734
+ 517 523
= 736 8
+ 55 517
+ 51 523
+ 738 739
= 740 532
imp 737 741
imp 609 742
all 743
+ 540 546
= 745 8
+ 55 540
+ 51 546
+ 747 748
= 749 217
imp 746 750
imp 628 751
all 752
all 753
+ 562 96
= 755 8
+ 55 562
+ 757 642
= 758 217
imp 756 759
imp 628 760
all 761
all 762
all 763
spec 658 469 671
spec 764 479 765
spec 754 54 766
spec 744 461 767
spec 735 96 768
mp 609 769 677
+ 468 478
= 771 460
+ 490 496
= 773 502
+ 55 490
+ 51 496
+ 775 776
+ 55 502
= 777 778
imp 774 779
imp 609 780
+ 516 522
= 782 8
+ 55 516
+ 51 522
+ 784 785
= 786 532
imp 783 787
imp 609 788
all 789
+ 539 545
= 791 8
+ 55 539
+ 51 545
+ 793 794
= 795 217
imp 792 796
imp 628 797
all 798
all 799
+ 561 96
= 801 8
+ 55 561
+ 803 642
= 804 217
imp 802 805
imp 628 806
all 807
all 808
all 809
spec 658 468 671
spec 810 478 811
spec 800 54 812
spec 790 460 813
spec 781 111 814
mp 609 815 677
+ 458 54
= 817 459
+ 55 458
+ 51 54
+ 819 820
+ 55 459
= 821 822
imp 818 823
imp 609 824
= 817 8
= 821 532
imp 826 827
imp 609 828
all 829
= 821 217
imp 826 831
imp 628 832
all 833
all 834
+ 458 96
= 836 8
+ 819 642
= 838 217
imp 837 839
imp 628 840
all 841
all 842
all 843
spec 658 458 671
spec 844 54 845
spec 835 54 846
spec 830 459 847
spec 825 207 848
mp 609 849 677
= 817 0
+ 458 1
s 852
= 853 147
spec 3 458 261
refl 853
law 856
subst 854 852 458 855 857
addS 458 1
law 859
subst 851 853 459 858 860
mp 818 850 861
mp 772 816 862
mp 726 770 863
mp 680 724 864
mp 607 678 865
mp 486 605 866
= 147 483
= 442 473
+ 474 494
= 383 870
= 9 0
+ 870 0
= 384 873
imp 872 874
imp 871 875
= 406 8
= 130 0
= 407 11
imp 878 879
imp 877 880
all 881
+ 229 206
+ 883 267
+ 884 207
+ 111 54
+ 885 886
= 887 8
+ 887 20
= 889 11
imp 187 890
imp 888 891
all 892
all 893
spec 194 442 261
spec 894 147 895
spec 882 473 896
spec 876 483 897
= 383 0
+ 457 54
+ 456 900
+ 455 901
+ 454 902
+ 474 903
+ 51 904
+ 453 481
+ 51 906
+ 905 907
+ 904 906
= 909 472
+ 1 1
= 911 1
+ 489 54
+ 457 913
+ 456 914
+ 455 915
+ 199 916
+ 454 499
+ 917 918
= 919 494
+ 51 917
+ 51 918
+ 921 922
= 923 508
imp 920 924
imp 912 925
+ 515 54
+ 489 927
+ 457 928
+ 456 929
+ 475 930
+ 455 525
+ 931 932
= 933 8
+ 51 931
+ 51 932
+ 935 936
+ 51 8
= 937 938
imp 934 939
imp 912 940
all 941
= 911 20
+ 538 54
+ 515 944
+ 489 945
+ 457 946
+ 476 947
+ 456 548
+ 948 949
= 950 8
+ 51 948
+ 51 949
+ 952 953
= 954 217
imp 951 955
imp 943 956
all 957
all 958
+ 560 54
+ 538 960
+ 515 961
+ 489 962
+ 477 963
+ 964 96
= 965 8
+ 51 964
+ 967 642
= 968 217
imp 966 969
imp 943 970
all 971
all 972
all 973
+ 577 642
= 975 217
imp 211 976
imp 943 977
all 978
all 979
all 980
all 981
spec 596 1 597
spec 982 904 983
spec 974 906 984
spec 959 1 985
spec 942 472 986
spec 926 0 987
spec 3 1 261
mp 912 988 989
+ 903 481
= 991 471
+ 916 499
= 993 493
+ 51 916
+ 55 499
+ 995 996
= 997 612
imp 994 998
imp 488 999
+ 930 525
= 1001 8
+ 51 930
+ 55 525
+ 1003 1004
= 1005 532
imp 1002 1006
imp 488 1007
all 1008
+ 947 548
= 1010 8
+ 51 947
+ 55 548
+ 1012 1013
= 1014 217
imp 1011 1015
imp 537 1016
all 1017
all 1018
+ 963 96
= 1020 8
+ 51 963
+ 1022 569
= 1023 217
imp 1021 1024
imp 537 1025
all 1026
all 1027
all 1028
spec 585 903 598
spec 1029 481 1030
spec 1019 54 1031
spec 1009 471 1032
spec 1000 8 1033
mp 488 1034 604
+ 902 480
= 1036 470
+ 915 498
= 1038 492
+ 55 915
+ 1040 684
= 1041 683
imp 1039 1042
imp 609 1043
+ 929 524
= 1045 8
+ 55 929
+ 1047 693
= 1048 532
imp 1046 1049
imp 609 1050
all 1051
+ 946 547
= 1053 8
+ 55 946
+ 1055 702
= 1056 217
imp 1054 1057
imp 628 1058
all 1059
all 1060
+ 962 96
= 1062 8
+ 55 962
+ 1064 642
= 1065 217
imp 1063 1066
imp 628 1067
all 1068
all 1069
all 1070
spec 658 902 671
spec 1071 480 1072
spec 1061 54 1073
spec 1052 470 1074
spec 1044 20 1075
mp 609 1076 677
+ 901 479
= 1078 469
+ 914 497
= 1080 491
+ 55 914
+ 1082 730
= 1083 729
imp 1081 1084
imp 609 1085
+ 928 523
= 1087 8
+ 55 928
+ 1089 739
= 1090 532
imp 1088 1091
imp 609 1092
all 1093
+ 945 546
= 1095 8
+ 55 945
+ 1097 748
= 1098 217
imp 1096 1099
imp 628 1100
all 1101
all 1102
+ 961 96
= 1104 8
+ 55 961
+ 1106 642
= 1107 217
imp 1105 1108
imp 628 1109
all 1110
all 1111
all 1112
spec 658 901 671
spec 1113 479 1114
spec 1103 54 1115
spec 1094 469 1116
spec 1086 96 1117
mp 609 1118 677
+ 900 478
= 1120 468
+ 913 496
= 1122 490
+ 55 913
+ 1124 776
= 1125 775
imp 1123 1126
imp 609 1127
+ 927 522
= 1129 8
+ 55 927
+ 1131 785
= 1132 532
imp 1130 1133
imp 609 1134
all 1135
+ 944 545
= 1137 8
+ 55 944
+ 1139 794
= 1140 217
imp 1138 1141
imp 628 1142
all 1143
all 1144
+ 960 96
= 1146 8
+ 55 960
+ 1148 642
= 1149 217
imp 1147 1150
imp 628 1151
all 1152
all 1153
all 1154
spec 658 900 671
spec 1155 478 1156
spec 1145 54 1157
spec 1136 468 1158
spec 1128 111 1159
mp 609 1160 677
+ 54 54
= 1162 458
+ 55 54
+ 1164 820
= 1165 819
imp 1163 1166
imp 609 1167
= 1162 8
= 1165 532
imp 1169 1170
imp 609 1171
all 1172
= 1165 217
imp 1169 1174
imp 628 1175
all 1176
all 1177
+ 54 96
= 1179 8
+ 1164 642
= 1181 217
imp 1180 1182
imp 628 1183
all 1184
all 1185
all 1186
spec 658 54 671
spec 1187 54 1188
spec 1178 54 1189
spec 1173 458 1190
spec 1168 207 1191
mp 609 1192 677
= 1162 0
s 608
= 1195 147
refl 1195
law 1197
subst 1196 608 54 677 1198
addS 54 1
law 1200
subst 1194 1195 458 1199 1201
mp 1163 1193 1202
mp 1121 1161 1203
mp 1079 1119 1204
mp 1037 1077 1205
mp 992 1035 1206
mp 910 990 1207
= 250 907
= 441 905
+ 474 917
= 382 1211
= 235 0
+ 1211 0
= 383 1214
imp 1213 1215
imp 1212 1216
= 404 8
= 405 0
= 406 11
imp 1219 1220
imp 1218 1221
all 1222
= 885 8
+ 885 20
= 1225 11
imp 187 1226
imp 1224 1227
all 1228
all 1229
spec 194 441 261
spec 1230 250 1231
spec 1223 905 1232
spec 1217 907 1233
= 382 0
+ 199 902
+ 474 1236
+ 51 1237
+ 477 1
+ 476 1239
+ 475 1240
+ 454 1241
+ 474 1242
+ 51 1243
+ 1238 1244
+ 1237 1243
= 1246 904
+ 475 915
+ 199 1248
+ 495 1
+ 477 1250
+ 476 1251
+ 455 1252
+ 199 1253
+ 1249 1254
= 1255 917
+ 51 1249
+ 51 1254
+ 1257 1258
= 1259 921
imp 1256 1260
imp 912 1261
+ 476 929
+ 475 1263
+ 521 1
+ 495 1265
+ 477 1266
+ 456 1267
+ 475 1268
+ 1264 1269
= 1270 8
+ 51 1264
+ 51 1269
+ 1272 1273
= 1274 938
imp 1271 1275
imp 912 1276
all 1277
+ 477 946
+ 476 1279
+ 544 1
+ 521 1281
+ 495 1282
+ 457 1283
+ 476 1284
+ 1280 1285
= 1286 8
+ 51 1280
+ 51 1285
+ 1288 1289
= 1290 217
imp 1287 1291
imp 943 1292
all 1293
all 1294
+ 495 962
+ 477 1296
+ 1297 96
= 1298 8
+ 51 1297
+ 1300 642
= 1301 217
imp 1299 1302
imp 943 1303
all 1304
all 1305
all 1306
spec 982 1237 983
spec 1307 1243 1308
spec 1295 1 1309
spec 1278 904 1310
spec 1262 0 1311
mp 912 1312 989
+ 1236 1242
= 1314 903
+ 1248 1253
= 1316 916
+ 51 1248
+ 51 1253
+ 1318 1319
= 1320 995
imp 1317 1321
imp 912 1322
+ 1263 1268
= 1324 8
+ 51 1263
+ 51 1268
+ 1326 1327
= 1328 938
imp 1325 1329
imp 912 1330
all 1331
+ 1279 1284
= 1333 8
+ 51 1279
+ 51 1284
+ 1335 1336
= 1337 217
imp 1334 1338
imp 943 1339
all 1340
all 1341
+ 1296 96
= 1343 8
+ 51 1296
+ 1345 642
= 1346 217
imp 1344 1347
imp 943 1348
all 1349
all 1350
all 1351
spec 982 1236 983
spec 1352 1242 1353
spec 1342 1 1354
spec 1332 903 1355
spec 1323 8 1356
mp 912 1357 989
+ 902 1241
= 1359 902
+ 915 1252
= 1361 915
+ 51 915
+ 55 1252
+ 1363 1364
= 1365 1040
imp 1362 1366
imp 488 1367
+ 929 1267
= 1369 8
+ 51 929
+ 55 1267
+ 1371 1372
= 1373 532
imp 1370 1374
imp 488 1375
all 1376
+ 946 1283
= 1378 8
+ 51 946
+ 55 1283
+ 1380 1381
= 1382 217
imp 1379 1383
imp 537 1384
all 1385
all 1386
+ 51 962
+ 1388 569
= 1389 217
imp 1063 1390
imp 537 1391
all 1392
all 1393
all 1394
spec 585 902 598
spec 1395 1241 1396
spec 1387 54 1397
spec 1377 902 1398
spec 1368 20 1399
mp 488 1400 604
+ 901 1240
= 1402 901
+ 914 1251
= 1404 914
+ 51 1251
+ 1082 1406
= 1407 1082
imp 1405 1408
imp 609 1409
+ 928 1266
= 1411 8
+ 51 1266
+ 1089 1413
= 1414 532
imp 1412 1415
imp 609 1416
all 1417
+ 945 1282
= 1419 8
+ 51 1282
+ 1097 1421
= 1422 217
imp 1420 1423
imp 628 1424
all 1425
all 1426
spec 1113 1240 1114
spec 1427 54 1428
spec 1418 901 1429
spec 1410 96 1430
mp 609 1431 677
+ 900 1239
= 1433 900
+ 913 1250
= 1435 913
+ 51 1250
+ 1124 1437
= 1438 1124
imp 1436 1439
imp 609 1440
+ 927 1265
= 1442 8
+ 51 1265
+ 1131 1444
= 1445 532
imp 1443 1446
imp 609 1447
all 1448
+ 944 1281
= 1450 8
+ 51 1281
+ 1139 1452
= 1453 217
imp 1451 1454
imp 628 1455
all 1456
all 1457
spec 1155 1239 1156
spec 1458 54 1459
spec 1449 900 1460
spec 1441 111 1461
mp 609 1462 677
+ 51 1
+ 1164 1464
= 1465 1164
imp 609 1466
imp 609 1467
= 608 8
= 1465 532
imp 1469 1470
imp 609 1471
all 1472
= 1465 217
imp 1469 1474
imp 628 1475
all 1476
all 1477
spec 1187 1 1188
spec 1478 54 1479
spec 1473 54 1480
spec 1468 207 1481
mp 609 1482 677
mp 609 1483 677
mp 1434 1463 1484
mp 1403 1432 1485
mp 1360 1401 1486
mp 1315 1358 1487
mp 1247 1313 1488
= 20 1244
= 440 1238
+ 474 1249
= 381 1492
+ 1492 0
= 382 1494
imp 273 1495
imp 1493 1496
= 403 8
= 404 11
imp 285 1499
imp 1498 1500
all 1501
= 884 8
+ 884 20
= 1504 11
imp 187 1505
imp 1503 1506
all 1507
all 1508
spec 194 440 261
spec 1509 20 1510
spec 1502 1238 1511
spec 1497 1244 1512
= 381 0
+ 456 478
+ 455 1515
+ 199 1516
+ 474 1517
+ 51 1518
+ 457 1
+ 476 1520
+ 475 1521
+ 199 1522
+ 474 1523
+ 51 1524
+ 1519 1525
+ 1518 1524
= 1527 1237
+ 457 496
+ 456 1529
+ 475 1530
+ 199 1531
+ 489 1
+ 477 1533
+ 476 1534
+ 475 1535
+ 199 1536
+ 1532 1537
= 1538 1249
+ 51 1532
+ 51 1537
+ 1540 1541
= 1542 1257
imp 1539 1543
imp 912 1544
+ 489 522
+ 457 1546
+ 476 1547
+ 475 1548
+ 515 1
+ 495 1550
+ 477 1551
+ 476 1552
+ 475 1553
+ 1549 1554
= 1555 8
+ 51 1549
+ 51 1554
+ 1557 1558
= 1559 938
imp 1556 1560
imp 912 1561
all 1562
+ 515 545
+ 489 1564
+ 477 1565
+ 476 1566
+ 538 1
+ 521 1568
+ 495 1569
+ 477 1570
+ 476 1571
+ 1567 1572
= 1573 8
+ 51 1567
+ 51 1572
+ 1575 1576
= 1577 217
imp 1574 1578
imp 943 1579
all 1580
all 1581
* 1 279
+ 1583 54
+ 538 1584
+ 515 1585
+ 495 1586
+ 477 1587
+ 1588 96
= 1589 8
+ 51 1588
+ 1591 642
= 1592 217
imp 1590 1593
imp 943 1594
all 1595
all 1596
all 1597
spec 982 1518 983
spec 1598 1524 1599
spec 1582 1 1600
spec 1563 1237 1601
spec 1545 0 1602
mp 912 1603 989
+ 1517 1523
= 1605 1236
+ 1531 1536
= 1607 1248
+ 51 1531
+ 51 1536
+ 1609 1610
= 1611 1318
imp 1608 1612
imp 912 1613
+ 1548 1553
= 1615 8
+ 51 1548
+ 51 1553
+ 1617 1618
= 1619 938
imp 1616 1620
imp 912 1621
all 1622
+ 1566 1571
= 1624 8
+ 51 1566
+ 51 1571
+ 1626 1627
= 1628 217
imp 1625 1629
imp 943 1630
all 1631
all 1632
+ 1587 96
= 1634 8
+ 51 1587
+ 1636 642
= 1637 217
imp 1635 1638
imp 943 1639
all 1640
all 1641
all 1642
spec 982 1517 983
spec 1643 1523 1644
spec 1633 1 1645
spec 1623 1236 1646
spec 1614 8 1647
mp 912 1648 989
+ 1516 1522
= 1650 902
+ 1530 1535
= 1652 915
+ 51 1530
+ 51 1535
+ 1654 1655
= 1656 1363
imp 1653 1657
imp 912 1658
+ 1547 1552
= 1660 8
+ 51 1547
+ 51 1552
+ 1662 1663
= 1664 938
imp 1661 1665
imp 912 1666
all 1667
+ 1565 1570
= 1669 8
+ 51 1565
+ 51 1570
+ 1671 1672
= 1673 217
imp 1670 1674
imp 943 1675
all 1676
all 1677
+ 1586 96
= 1679 8
+ 51 1586
+ 1681 642
= 1682 217
imp 1680 1683
imp 943 1684
all 1685
all 1686
all 1687
spec 982 1516 983
spec 1688 1522 1689
spec 1678 1 1690
spec 1668 902 1691
spec 1659 20 1692
mp 912 1693 989
+ 1515 1521
= 1695 901
+ 1529 1534
= 1697 914
+ 55 1529
+ 51 1534
+ 1699 1700
= 1701 1082
imp 1698 1702
imp 609 1703
+ 1546 1551
= 1705 8
+ 55 1546
+ 51 1551
+ 1707 1708
= 1709 532
imp 1706 1710
imp 609 1711
all 1712
+ 1564 1569
= 1714 8
+ 55 1564
+ 51 1569
+ 1716 1717
= 1718 217
imp 1715 1719
imp 628 1720
all 1721
all 1722
+ 1585 96
= 1724 8
+ 55 1585
+ 1726 642
= 1727 217
imp 1725 1728
imp 628 1729
all 1730
all 1731
all 1732
spec 658 1515 671
spec 1733 1521 1734
spec 1723 54 1735
spec 1713 901 1736
spec 1704 96 1737
mp 609 1738 677
+ 478 1520
= 1740 900
+ 496 1533
= 1742 913
+ 55 496
+ 51 1533
+ 1744 1745
= 1746 1124
imp 1743 1747
imp 609 1748
+ 522 1550
= 1750 8
+ 55 522
+ 51 1550
+ 1752 1753
= 1754 532
imp 1751 1755
imp 609 1756
all 1757
+ 545 1568
= 1759 8
+ 55 545
+ 51 1568
+ 1761 1762
= 1763 217
imp 1760 1764
imp 628 1765
all 1766
all 1767
+ 1584 96
= 1769 8
+ 55 1584
+ 1771 642
= 1772 217
imp 1770 1773
imp 628 1774
all 1775
all 1776
all 1777
spec 658 478 671
spec 1778 1520 1779
spec 1768 54 1780
spec 1758 900 1781
spec 1749 111 1782
mp 609 1783 677
+ 55 1
+ 820 1785
= 1786 1164
imp 609 1787
imp 488 1788
= 1786 532
imp 1469 1790
imp 488 1791
all 1792
= 1786 217
imp 1469 1794
imp 537 1795
all 1796
all 1797
+ 820 569
= 1799 217
imp 1180 1800
imp 537 1801
all 1802
all 1803
all 1804
spec 585 54 598
spec 1805 1 1806
spec 1798 54 1807
spec 1793 54 1808
spec 1789 207 1809
mp 488 1810 604
mp 609 1811 677
mp 1741 1784 1812
mp 1696 1739 1813
mp 1651 1694 1814
mp 1606 1649 1815
mp 1528 1604 1816
= 207 1525
= 318 1519
+ 474 1532
= 380 1820
= 206 0
+ 1820 0
= 381 1823
imp 1822 1824
imp 1821 1825
= 402 8
= 228 0
= 403 11
imp 1828 1829
imp 1827 1830
all 1831
= 883 8
+ 883 20
= 1834 11
imp 187 1835
imp 1833 1836
all 1837
all 1838
spec 194 318 261
spec 1839 207 1840
spec 1832 1519 1841
spec 1826 1525 1842
= 380 0
+ 475 1515
+ 199 1845
+ 474 1846
+ 51 1847
+ 455 1240
+ 199 1849
+ 474 1850
+ 51 1851
+ 1848 1852
+ 1847 1851
= 1854 1518
+ 476 1529
+ 475 1856
+ 199 1857
+ 456 1251
+ 475 1859
+ 199 1860
+ 1858 1861
= 1862 1532
+ 51 1858
+ 51 1861
+ 1864 1865
= 1866 1540
imp 1863 1867
imp 912 1868
+ 477 1546
+ 476 1870
+ 475 1871
+ 457 1266
+ 476 1873
+ 475 1874
+ 1872 1875
= 1876 8
+ 51 1872
+ 51 1875
+ 1878 1879
= 1880 938
imp 1877 1881
imp 912 1882
all 1883
+ 495 1564
+ 477 1885
+ 476 1886
+ 489 1282
+ 477 1888
+ 476 1889
+ 1887 1890
= 1891 8
+ 51 1887
+ 51 1890
+ 1893 1894
= 1895 217
imp 1892 1896
imp 943 1897
all 1898
all 1899
+ 521 1585
+ 495 1901
+ 477 1902
+ 1903 96
= 1904 8
+ 51 1903
+ 1906 642
= 1907 217
imp 1905 1908
imp 943 1909
all 1910
all 1911
all 1912
spec 982 1847 983
spec 1913 1851 1914
spec 1900 1 1915
spec 1884 1518 1916
spec 1869 0 1917
mp 912 1918 989
+ 1846 1850
= 1920 1517
+ 1857 1860
= 1922 1531
+ 51 1857
+ 51 1860
+ 1924 1925
= 1926 1609
imp 1923 1927
imp 912 1928
+ 1871 1874
= 1930 8
+ 51 1871
+ 51 1874
+ 1932 1933
= 1934 938
imp 1931 1935
imp 912 1936
all 1937
+ 1886 1889
= 1939 8
+ 51 1886
+ 51 1889
+ 1941 1942
= 1943 217
imp 1940 1944
imp 943 1945
all 1946
all 1947
+ 1902 96
= 1949 8
+ 51 1902
+ 1951 642
= 1952 217
imp 1950 1953
imp 943 1954
all 1955
all 1956
all 1957
spec 982 1846 983
spec 1958 1850 1959
spec 1948 1 1960
spec 1938 1517 1961
spec 1929 8 1962
mp 912 1963 989
+ 1845 1849
= 1965 1516
+ 1856 1859
= 1967 1530
+ 51 1856
+ 51 1859
+ 1969 1970
= 1971 1654
imp 1968 1972
imp 912 1973
+ 1870 1873
= 1975 8
+ 51 1870
+ 51 1873
+ 1977 1978
= 1979 938
imp 1976 1980
imp 912 1981
all 1982
+ 1885 1888
= 1984 8
+ 51 1885
+ 51 1888
+ 1986 1987
= 1988 217
imp 1985 1989
imp 943 1990
all 1991
all 1992
+ 1901 96
= 1994 8
+ 51 1901
+ 1996 642
= 1997 217
imp 1995 1998
imp 943 1999
all 2000
all 2001
all 2002
spec 982 1845 983
spec 2003 1849 2004
spec 1993 1 2005
spec 1983 1516 2006
spec 1974 20 2007
mp 912 2008 989
+ 1515 1240
= 2010 1515
+ 1529 1251
= 2012 1529
+ 51 1529
+ 55 1251
+ 2014 2015
= 2016 1699
imp 2013 2017
imp 488 2018
+ 1546 1266
= 2020 8
+ 51 1546
+ 55 1266
+ 2022 2023
= 2024 532
imp 2021 2025
imp 488 2026
all 2027
+ 1564 1282
= 2029 8
+ 51 1564
+ 55 1282
+ 2031 2032
= 2033 217
imp 2030 2034
imp 537 2035
all 2036
all 2037
+ 51 1585
+ 2039 569
= 2040 217
imp 1725 2041
imp 537 2042
all 2043
all 2044
all 2045
spec 585 1515 598
spec 2046 1240 2047
spec 2038 54 2048
spec 2028 1515 2049
spec 2019 96 2050
mp 488 2051 604
+ 478 1239
= 2053 478
+ 496 1250
= 2055 496
+ 1744 1437
= 2057 1744
imp 2056 2058
imp 609 2059
+ 522 1265
= 2061 8
+ 1752 1444
= 2063 532
imp 2062 2064
imp 609 2065
all 2066
+ 545 1281
= 2068 8
+ 1761 1452
= 2070 217
imp 2069 2071
imp 628 2072
all 2073
all 2074
spec 1778 1239 1779
spec 2075 54 2076
spec 2067 478 2077
spec 2060 111 2078
mp 609 2079 677
+ 820 1464
= 2081 820
imp 609 2082
imp 912 2083
= 2081 938
imp 1469 2085
imp 912 2086
all 2087
= 2081 217
imp 1469 2089
imp 943 2090
all 2091
all 2092
+ 820 642
= 2094 217
imp 1180 2095
imp 943 2096
all 2097
all 2098
all 2099
spec 982 54 983
spec 2100 1 2101
spec 2093 1 2102
spec 2088 54 2103
spec 2084 207 2104
mp 912 2105 989
mp 609 2106 677
mp 2054 2080 2107
mp 2011 2052 2108
mp 1966 2009 2109
mp 1921 1964 2110
mp 1855 1919 2111
= 96 1852
= 317 1848
+ 474 1858
= 244 2115
+ 2115 0
= 380 2117
imp 285 2118
imp 2116 2119
= 265 8
= 207 0
= 402 11
imp 2122 2123
imp 2121 2124
all 2125
= 229 8
+ 229 20
= 2128 11
imp 187 2129
imp 2127 2130
all 2131
all 2132
spec 194 317 261
spec 2133 96 2134
spec 2126 1848 2135
spec 2120 1852 2136
= 244 0
+ 54 111
= 659 0
+ 51 482
+ 456 1239
+ 475 2142
+ 199 2143
+ 474 2144
+ 51 2145
+ 2141 2146
+ 482 2145
= 2148 1847
+ 457 1250
+ 476 2150
+ 475 2151
+ 199 2152
+ 500 2153
= 2154 1858
+ 51 500
+ 51 2153
+ 2156 2157
= 2158 1864
imp 2155 2159
imp 912 2160
+ 489 1265
+ 477 2162
+ 476 2163
+ 475 2164
+ 526 2165
= 2166 8
+ 51 526
+ 51 2165
+ 2168 2169
= 2170 938
imp 2167 2171
imp 912 2172
all 2173
+ 515 1281
+ 495 2175
+ 477 2176
+ 476 2177
+ 549 2178
= 2179 8
+ 51 549
+ 51 2178
+ 2181 2182
= 2183 217
imp 2180 2184
imp 943 2185
all 2186
all 2187
+ 544 1584
+ 521 2189
+ 495 2190
+ 477 2191
+ 2192 96
= 2193 8
+ 51 2192
+ 2195 642
= 2196 217
imp 2194 2197
imp 943 2198
all 2199
all 2200
all 2201
spec 982 482 983
spec 2202 2145 2203
spec 2188 1 2204
spec 2174 1847 2205
spec 2161 0 2206
mp 912 2207 989
+ 481 2144
= 2209 1846
+ 499 2152
= 2211 1857
+ 51 2152
+ 613 2213
= 2214 1924
imp 2212 2215
imp 912 2216
+ 525 2164
= 2218 8
+ 51 2164
+ 622 2220
= 2221 938
imp 2219 2222
imp 912 2223
all 2224
+ 548 2177
= 2226 8
+ 51 2177
+ 632 2228
= 2229 217
imp 2227 2230
imp 943 2231
all 2232
all 2233
+ 2191 96
= 2235 8
+ 51 2191
+ 2237 642
= 2238 217
imp 2236 2239
imp 943 2240
all 2241
all 2242
all 2243
spec 982 481 983
spec 2244 2144 2245
spec 2234 1 2246
spec 2225 1846 2247
spec 2217 8 2248
mp 912 2249 989
+ 480 2143
= 2251 1845
+ 498 2151
= 2253 1856
+ 51 2151
+ 684 2255
= 2256 1969
imp 2254 2257
imp 912 2258
+ 524 2163
= 2260 8
+ 51 2163
+ 693 2262
= 2263 938
imp 2261 2264
imp 912 2265
all 2266
+ 547 2176
= 2268 8
+ 51 2176
+ 702 2270
= 2271 217
imp 2269 2272
imp 943 2273
all 2274
all 2275
+ 2190 96
= 2277 8
+ 51 2190
+ 2279 642
= 2280 217
imp 2278 2281
imp 943 2282
all 2283
all 2284
all 2285
spec 982 480 983
spec 2286 2143 2287
spec 2276 1 2288
spec 2267 1845 2289
spec 2259 20 2290
mp 912 2291 989
+ 479 2142
= 2293 1515
+ 497 2150
= 2295 1529
+ 51 2150
+ 730 2297
= 2298 2014
imp 2296 2299
imp 912 2300
+ 523 2162
= 2302 8
+ 51 2162
+ 739 2304
= 2305 938
imp 2303 2306
imp 912 2307
all 2308
+ 546 2175
= 2310 8
+ 51 2175
+ 748 2312
= 2313 217
imp 2311 2314
imp 943 2315
all 2316
all 2317
+ 2189 96
= 2319 8
+ 51 2189
+ 2321 642
= 2322 217
imp 2320 2323
imp 943 2324
all 2325
all 2326
all 2327
spec 982 479 983
spec 2328 2142 2329
spec 2318 1 2330
spec 2309 1515 2331
spec 2301 96 2332
mp 912 2333 989
+ 55 1250
+ 776 2335
= 2336 1744
imp 2056 2337
imp 488 2338
+ 55 1265
+ 785 2340
= 2341 532
imp 2062 2342
imp 488 2343
all 2344
+ 55 1281
+ 794 2346
= 2347 217
imp 2069 2348
imp 537 2349
all 2350
all 2351
+ 51 1584
+ 2353 569
= 2354 217
imp 1770 2355
imp 537 2356
all 2357
all 2358
all 2359
spec 585 478 598
spec 2360 1239 2361
spec 2352 54 2362
spec 2345 478 2363
spec 2339 111 2364
mp 488 2365 604
mp 2054 2366 2107
mp 2294 2334 2367
mp 2252 2292 2368
mp 2210 2250 2369
mp 2149 2208 2370
= 111 2146
= 54 2141
+ 474 500
= 54 2374
+ 2374 0
= 659 2376
imp 2122 2377
imp 2375 2378
= 54 8
+ 54 206
= 2381 11
imp 1822 2382
imp 2380 2383
all 2384
+ 54 20
= 2386 11
imp 187 2387
imp 2380 2388
all 2389
all 2390
spec 194 54 261
spec 2391 111 2392
spec 2385 2141 2393
spec 2379 2146 2394
= 54 482
= 54 0
+ 474 0
= 54 2398
imp 2397 2399
spec 204 0 261
spec 203 54 2401
spec 2400 482 2402
= 54 481
= 54 200
imp 2397 2405
+ 475 0
= 8 2407
imp 88 2408
all 2409
spec 204 8 261
spec 2410 54 2411
spec 2406 481 2412
= 54 480
= 54 2407
imp 2397 2415
+ 476 0
= 8 2417
imp 88 2418
all 2419
spec 204 20 261
spec 2420 54 2421
spec 2416 480 2422
= 54 479
= 54 2417
imp 2397 2425
+ 477 0
= 8 2427
imp 88 2428
all 2429
spec 204 96 261
spec 2430 54 2431
spec 2426 479 2432
= 54 478
= 54 2427
imp 2397 2435
+ 495 0
= 8 2437
imp 88 2438
all 2439
spec 204 111 261
spec 2440 54 2441
spec 2436 478 2442
= 54 54
= 54 2437
imp 2397 2445
+ 521 0
= 8 2447
imp 88 2448
all 2449
spec 204 207 261
spec 2450 54 2451
spec 2446 54 2452
refl 54
law 2454
mp 2444 2453 2455
mp 2434 2443 2456
mp 2424 2433 2457
mp 2414 2423 2458
mp 2404 2413 2459
mp 2396 2403 2460
mp 2373 2395 2461
+ 474 2153
= 0 2463
= 2463 0
+ 1 111
spec 6 111 261
+ 1 2145
+ 1 2153
= 2469 5
= 2153 0
+ 1 2144
+ 1 2152
= 2473 5
= 2152 0
+ 1 2143
+ 1 2151
= 2477 5
= 2151 0
+ 1 2142
+ 1 2150
= 2481 5
= 2150 0
+ 111 1
add0 111
law 2485
+ 111 1239
+ 207 1250
+ 207 0
= 2488 2489
= 1250 0
add0 1
law 2492
= 1250 2
spec 52 207 261
refl 1239
law 2496
subst 2494 477 1 2495 2497
subst 2491 911 1 2493 2498
refl 2487
law 2500
subst 2490 1239 1 2499 2501
+ 0 1250
= 2150 2503
spec 56 111 261
refl 2142
law 2506
subst 2504 456 111 2505 2507
subst 2483 2487 2484 2502 2508
subst 2483 2484 111 2486 2509
refl 2480
law 2511
subst 2482 2142 111 2510 2512
+ 0 2150
= 2151 2514
spec 52 96 261
refl 2143
law 2517
subst 2515 475 1 2516 2518
subst 2479 2480 2466 2513 2519
subst 2479 2466 111 2467 2520
refl 2476
law 2522
subst 2478 2143 111 2521 2523
+ 0 2151
= 2152 2525
spec 52 20 261
refl 2144
law 2528
subst 2526 199 1 2527 2529
subst 2475 2476 2466 2524 2530
subst 2475 2466 111 2467 2531
refl 2472
law 2533
subst 2474 2144 111 2532 2534
+ 0 2152
= 2153 2536
spec 52 8 261
refl 2145
law 2539
subst 2537 474 1 2538 2540
subst 2471 2472 2466 2535 2541
subst 2471 2466 111 2467 2542
refl 2468
law 2544
subst 2470 2145 111 2543 2545
+ 0 2153
= 2463 2547
spec 52 0 261
refl 2146
law 2550
subst 2548 51 1 2549 2551
subst 2465 2468 2466 2546 2552
subst 2465 2466 111 2467 2553
subst 2464 2146 111 2554 2551
mp 2372 2462 2555
subst 2140 2147 1848 2371 2556
spec 197 111 261
subst 2138 2139 1848 2557 2558
mp 2114 2137 2559
+ 474 1861
= 0 2561
= 2561 0
+ 1 96
spec 6 96 261
+ 1 1851
+ 1 1861
= 2567 5
= 1861 0
+ 1 1850
+ 1 1860
= 2571 5
= 1860 0
+ 1 1849
+ 1 1859
= 2575 5
= 1859 0
+ 96 1
add0 96
law 2579
+ 96 1240
+ 111 1251
= 2582 112
= 1251 0
+ 1 1239
+ 1 1250
= 2586 5
refl 2585
law 2588
subst 2587 1239 1 2499 2589
= 1251 2503
spec 52 111 261
refl 1240
law 2593
subst 2591 476 1 2592 2594
subst 2584 2585 911 2590 2595
subst 2584 911 1 2493 2596
refl 2581
law 2598
subst 2583 1240 1 2597 2599
+ 0 1251
= 1859 2601
spec 56 96 261
refl 1849
law 2604
subst 2602 455 96 2603 2605
subst 2577 2581 2578 2600 2606
subst 2577 2578 96 2580 2607
refl 2574
law 2609
subst 2576 1849 96 2608 2610
+ 0 1859
= 1860 2612
refl 1850
law 2614
subst 2613 199 1 2527 2615
subst 2573 2574 2564 2611 2616
subst 2573 2564 96 2565 2617
refl 2570
law 2619
subst 2572 1850 96 2618 2620
+ 0 1860
= 1861 2622
refl 1851
law 2624
subst 2623 474 1 2538 2625
subst 2569 2570 2564 2621 2626
subst 2569 2564 96 2565 2627
refl 2566
law 2629
subst 2568 1851 96 2628 2630
+ 0 1861
= 2561 2632
refl 1852
law 2634
subst 2633 51 1 2549 2635
subst 2563 2566 2564 2631 2636
subst 2563 2564 96 2565 2637
subst 2562 1852 96 2638 2635
mp 2113 2560 2639
subst 1844 1853 1519 2112 2640
mp 1819 1843 2641
+ 474 1537
= 0 2643
= 2643 0
spec 6 207 261
+ 1 1524
+ 1 1537
= 2648 5
= 1537 0
+ 1 1523
+ 1 1536
= 2652 5
= 1536 0
+ 1 1522
+ 1 1535
= 2656 5
= 1535 0
+ 1 1521
+ 1 1534
= 2660 5
= 1534 0
+ 1 1520
+ 1 1533
= 2664 5
= 1533 0
+ 207 1
add0 207
law 2668
= 1533 2
spec 56 207 261
refl 1520
law 2672
subst 2670 457 207 2671 2673
subst 2666 2667 207 2669 2674
refl 2663
law 2676
subst 2665 1520 207 2675 2677
+ 0 1533
= 1534 2679
refl 1521
law 2681
subst 2680 476 1 2592 2682
subst 2662 2663 586 2678 2683
subst 2662 586 207 2646 2684
refl 2659
law 2686
subst 2661 1521 207 2685 2687
+ 0 1534
= 1535 2689
refl 1522
law 2691
subst 2690 475 1 2516 2692
subst 2658 2659 586 2688 2693
subst 2658 586 207 2646 2694
refl 2655
law 2696
subst 2657 1522 207 2695 2697
+ 0 1535
= 1536 2699
refl 1523
law 2701
subst 2700 199 1 2527 2702
subst 2654 2655 586 2698 2703
subst 2654 586 207 2646 2704
refl 2651
law 2706
subst 2653 1523 207 2705 2707
+ 0 1536
= 1537 2709
refl 1524
law 2711
subst 2710 474 1 2538 2712
subst 2650 2651 586 2708 2713
subst 2650 586 207 2646 2714
refl 2647
law 2716
subst 2649 1524 207 2715 2717
+ 0 1537
= 2643 2719
refl 1525
law 2721
subst 2720 51 1 2549 2722
subst 2645 2647 586 2718 2723
subst 2645 586 207 2646 2724
subst 2644 1525 207 2725 2722
mp 1818 2642 2726
subst 1514 1526 1238 1817 2727
mp 1491 1513 2728
+ 474 1254
= 0 2730
= 2730 0
+ 1 20
spec 6 20 261
+ 1 1243
+ 1 1254
= 2736 5
= 1254 0
+ 1 1242
+ 1 1253
= 2740 5
= 1253 0
+ 20 1
add0 20
law 2744
+ 20 1241
+ 96 1252
= 2747 97
= 1252 0
+ 1 1240
+ 1 1251
= 2751 5
refl 2750
law 2753
subst 2752 1240 1 2597 2754
= 1252 2601
refl 1241
law 2757
subst 2756 475 1 2516 2758
subst 2749 2750 911 2755 2759
subst 2749 911 1 2493 2760
refl 2746
law 2762
subst 2748 1241 1 2761 2763
+ 0 1252
= 1253 2765
spec 56 20 261
refl 1242
law 2768
subst 2766 454 20 2767 2769
subst 2742 2746 2743 2764 2770
subst 2742 2743 20 2745 2771
refl 2739
law 2773
subst 2741 1242 20 2772 2774
+ 0 1253
= 1254 2776
refl 1243
law 2778
subst 2777 474 1 2538 2779
subst 2738 2739 2733 2775 2780
subst 2738 2733 20 2734 2781
refl 2735
law 2783
subst 2737 1243 20 2782 2784
+ 0 1254
= 2730 2786
refl 1244
law 2788
subst 2787 51 1 2549 2789
subst 2732 2735 2733 2785 2790
subst 2732 2733 20 2734 2791
subst 2731 1244 20 2792 2789
mp 1490 2729 2793
subst 1235 1245 905 1489 2794
mp 1210 1234 2795
+ 199 1241
+ 453 2797
+ 51 2798
+ 2799 2141
+ 2798 482
= 2801 906
+ 475 1252
+ 454 2803
+ 2804 500
= 2805 918
+ 51 2804
+ 2807 2156
= 2808 922
imp 2806 2809
imp 912 2810
+ 476 1267
+ 455 2812
+ 2813 526
= 2814 8
+ 51 2813
+ 2816 2168
= 2817 938
imp 2815 2818
imp 912 2819
all 2820
+ 477 1283
+ 456 2822
+ 2823 549
= 2824 8
+ 51 2823
+ 2826 2181
= 2827 217
imp 2825 2828
imp 943 2829
all 2830
all 2831
+ 1583 1
+ 544 2833
+ 521 2834
+ 495 2835
+ 457 2836
+ 2837 96
= 2838 8
+ 51 2837
+ 2840 642
= 2841 217
imp 2839 2842
imp 943 2843
all 2844
all 2845
all 2846
spec 982 2798 983
spec 2847 482 2848
spec 2832 1 2849
spec 2821 906 2850
spec 2811 0 2851
mp 912 2852 989
+ 2797 481
= 2854 481
+ 2803 499
= 2856 499
+ 55 2803
+ 2858 613
= 2859 996
imp 2857 2860
imp 609 2861
+ 2812 525
= 2863 8
+ 55 2812
+ 2865 622
= 2866 532
imp 2864 2867
imp 609 2868
all 2869
+ 2822 548
= 2871 8
+ 55 2822
+ 2873 632
= 2874 217
imp 2872 2875
imp 628 2876
all 2877
all 2878
+ 2836 96
= 2880 8
+ 55 2836
+ 2882 642
= 2883 217
imp 2881 2884
imp 628 2885
all 2886
all 2887
all 2888
spec 658 2797 671
spec 2889 481 2890
spec 2879 54 2891
spec 2870 481 2892
spec 2862 8 2893
mp 609 2894 677
+ 1241 480
= 2896 480
+ 1252 498
= 2898 498
+ 51 1252
+ 2900 684
= 2901 684
imp 2899 2902
imp 912 2903
+ 1267 524
= 2905 8
+ 51 1267
+ 2907 693
= 2908 938
imp 2906 2909
imp 912 2910
all 2911
+ 1283 547
= 2913 8
+ 51 1283
+ 2915 702
= 2916 217
imp 2914 2917
imp 943 2918
all 2919
all 2920
+ 2835 96
= 2922 8
+ 51 2835
+ 2924 642
= 2925 217
imp 2923 2926
imp 943 2927
all 2928
all 2929
all 2930
spec 982 1241 983
spec 2931 480 2932
spec 2921 1 2933
spec 2912 480 2934
spec 2904 20 2935
mp 912 2936 989
+ 1240 479
= 2938 479
+ 1251 497
= 2940 497
+ 1406 730
= 2942 730
imp 2941 2943
imp 912 2944
+ 1266 523
= 2946 8
+ 1413 739
= 2948 938
imp 2947 2949
imp 912 2950
all 2951
+ 1282 546
= 2953 8
+ 1421 748
= 2955 217
imp 2954 2956
imp 943 2957
all 2958
all 2959
+ 2834 96
= 2961 8
+ 51 2834
+ 2963 642
= 2964 217
imp 2962 2965
imp 943 2966
all 2967
all 2968
all 2969
spec 982 1240 983
spec 2970 479 2971
spec 2960 1 2972
spec 2952 479 2973
spec 2945 96 2974
mp 912 2975 989
+ 1239 478
= 2977 478
+ 1250 496
= 2979 496
+ 1437 776
= 2981 776
imp 2980 2982
imp 912 2983
+ 1265 522
= 2985 8
+ 1444 785
= 2987 938
imp 2986 2988
imp 912 2989
all 2990
+ 1281 545
= 2992 8
+ 1452 794
= 2994 217
imp 2993 2995
imp 943 2996
all 2997
all 2998
+ 2833 96
= 3000 8
+ 51 2833
+ 3002 642
= 3003 217
imp 3001 3004
imp 943 3005
all 3006
all 3007
all 3008
spec 982 1239 983
spec 3009 478 3010
spec 2999 1 3011
spec 2991 478 3012
spec 2984 111 3013
mp 912 3014 989
+ 1464 820
= 3016 820
imp 488 3017
imp 912 3018
= 487 8
= 3016 938
imp 3020 3021
imp 912 3022
all 3023
= 3016 217
imp 3020 3025
imp 943 3026
all 3027
all 3028
= 2564 8
+ 1464 642
= 3031 217
imp 3030 3032
imp 943 3033
all 3034
all 3035
all 3036
spec 982 1 983
spec 3037 54 3038
spec 3029 1 3039
spec 3024 54 3040
spec 3019 207 3041
mp 912 3042 989
mp 488 3043 604
mp 2978 3015 3044
mp 2939 2976 3045
mp 2897 2937 3046
mp 2855 2895 3047
mp 2802 2853 3048
= 8 2799
+ 474 2804
= 20 3051
+ 3051 0
= 235 3053
imp 2397 3054
imp 3052 3055
= 405 11
imp 2397 3057
imp 186 3058
all 3059
= 111 8
= 117 11
imp 187 3062
imp 3061 3063
all 3064
all 3065
spec 194 8 261
spec 3066 54 3067
spec 3060 2799 3068
spec 3056 2141 3069
= 0 3051
= 3051 0
+ 1 8
spec 6 8 261
+ 1 2798
+ 1 2804
= 3076 5
= 2804 0
+ 8 1
add0 8
law 3080
+ 8 2797
+ 20 2803
= 3083 28
= 2803 0
+ 1 1241
+ 1 1252
= 3087 5
refl 3086
law 3089
subst 3088 1241 1 2761 3090
= 2803 2765
refl 2797
law 3093
subst 3092 199 1 2527 3094
subst 3085 3086 911 3091 3095
subst 3085 911 1 2493 3096
refl 3082
law 3098
subst 3084 2797 1 3097 3099
+ 0 2803
= 2804 3101
spec 56 8 261
refl 2798
law 3104
subst 3102 453 8 3103 3105
subst 3078 3082 3079 3100 3106
subst 3078 3079 8 3081 3107
refl 3075
law 3109
subst 3077 2798 8 3108 3110
+ 0 2804
= 3051 3112
refl 2799
law 3114
subst 3113 51 1 2549 3115
subst 3072 3075 3073 3111 3116
subst 3072 3073 8 3074 3117
subst 3071 2799 8 3118 3115
mp 3050 3070 3119
mp 2373 3120 2461
subst 1213 2800 907 3049 3121
mp 1209 2796 3122
subst 899 908 473 1208 3123
mp 869 898 3124
+ 54 8
= 3126 0
+ 474 2797
+ 55 3128
+ 2141 3129
+ 482 3128
= 3131 482
+ 199 2803
+ 500 3133
= 3134 500
+ 55 3133
+ 2156 3136
= 3137 509
imp 3135 3138
imp 488 3139
+ 475 2812
+ 526 3141
= 3142 8
+ 55 3141
+ 2168 3144
= 3145 532
imp 3143 3146
imp 488 3147
all 3148
+ 476 2822
+ 549 3150
= 3151 8
+ 55 3150
+ 2181 3153
= 3154 217
imp 3152 3155
imp 537 3156
all 3157
all 3158
+ 2195 569
= 3160 217
imp 2194 3161
imp 537 3162
all 3163
all 3164
all 3165
spec 585 482 598
spec 3166 3128 3167
spec 3159 54 3168
spec 3149 482 3169
spec 3140 0 3170
mp 488 3171 604
+ 481 2797
= 3173 481
+ 499 2803
= 3175 499
+ 51 2803
+ 613 3177
= 3178 613
imp 3176 3179
imp 912 3180
+ 525 2812
= 3182 8
+ 51 2812
+ 622 3184
= 3185 938
imp 3183 3186
imp 912 3187
all 3188
+ 548 2822
= 3190 8
+ 51 2822
+ 632 3192
= 3193 217
imp 3191 3194
imp 943 3195
all 3196
all 3197
spec 2244 2797 2245
spec 3198 1 3199
spec 3189 481 3200
spec 3181 8 3201
mp 912 3202 989
+ 480 1241
= 3204 480
+ 498 1252
= 3206 498
+ 684 2900
= 3208 684
imp 3207 3209
imp 912 3210
+ 524 1267
= 3212 8
+ 693 2907
= 3214 938
imp 3213 3215
imp 912 3216
all 3217
+ 547 1283
= 3219 8
+ 702 2915
= 3221 217
imp 3220 3222
imp 943 3223
all 3224
all 3225
spec 2286 1241 2287
spec 3226 1 3227
spec 3218 480 3228
spec 3211 20 3229
mp 912 3230 989
+ 479 1240
= 3232 479
+ 497 1251
= 3234 497
+ 730 1406
= 3236 730
imp 3235 3237
imp 912 3238
+ 523 1266
= 3240 8
+ 739 1413
= 3242 938
imp 3241 3243
imp 912 3244
all 3245
+ 546 1282
= 3247 8
+ 748 1421
= 3249 217
imp 3248 3250
imp 943 3251
all 3252
all 3253
spec 2328 1240 2329
spec 3254 1 3255
spec 3246 479 3256
spec 3239 96 3257
mp 912 3258 989
+ 776 1437
= 3260 776
imp 2056 3261
imp 912 3262
+ 785 1444
= 3264 938
imp 2062 3265
imp 912 3266
all 3267
+ 794 1452
= 3269 217
imp 2069 3270
imp 943 3271
all 3272
all 3273
+ 2353 642
= 3275 217
imp 1770 3276
imp 943 3277
all 3278
all 3279
all 3280
spec 982 478 983
spec 3281 1239 3282
spec 3274 1 3283
spec 3268 478 3284
spec 3263 111 3285
mp 912 3286 989
mp 2054 3287 2107
mp 3233 3259 3288
mp 3205 3231 3289
mp 3174 3203 3290
mp 3132 3172 3291
= 0 3129
= 3126 2376
imp 88 3294
imp 2375 3295
spec 2391 0 2392
spec 2390 2141 3297
spec 3296 3129 3298
mp 2373 3299 2461
+ 453 3133
= 0 3301
= 3301 0
add0 0
law 3304
+ 0 3128
+ 8 3133
= 3307 11
= 3133 0
+ 1 2797
+ 1 2803
= 3311 5
refl 3310
law 3313
subst 3312 2797 1 3097 3314
= 3133 3101
refl 3128
law 3317
subst 3316 474 1 2538 3318
subst 3309 3310 911 3315 3319
subst 3309 911 1 2493 3320
refl 3306
law 3322
subst 3308 3128 1 3321 3323
+ 0 3133
= 3301 3325
spec 56 0 261
refl 3129
law 3328
subst 3326 55 0 3327 3329
subst 3303 3306 2 3324 3330
subst 3303 2 0 3305 3331
subst 3302 3129 0 3332 3329
mp 3293 3300 3333
subst 3127 3130 483 3292 3334
spec 197 0 261
subst 872 196 483 3335 3336
mp 868 3125 3337
subst 467 484 465 867 3338
refl 443
law 3340
subst 466 443 465 3339 3341
+ 51 3128
+ 465 3343
+ 464 3128
= 3345 464
+ 506 3133
= 3347 506
+ 51 3133
+ 511 3349
= 3350 511
imp 3348 3351
imp 609 3352
+ 515 459
+ 489 3354
+ 457 3355
+ 456 3356
+ 455 3357
+ 3358 3141
= 3359 8
+ 55 3358
+ 51 3141
+ 3361 3362
= 3363 532
imp 3360 3364
imp 609 3365
all 3366
+ 538 459
+ 515 3368
+ 489 3369
+ 457 3370
+ 456 3371
+ 3372 3150
= 3373 8
+ 55 3372
+ 51 3150
+ 3375 3376
= 3377 217
imp 3374 3378
imp 628 3379
all 3380
all 3381
+ 560 459
+ 538 3383
+ 515 3384
+ 489 3385
+ 457 3386
+ 3387 96
= 3388 8
+ 55 3387
+ 3390 642
= 3391 217
imp 3389 3392
imp 628 3393
all 3394
all 3395
all 3396
spec 658 464 671
spec 3397 3128 3398
spec 3382 54 3399
spec 3367 464 3400
spec 3353 0 3401
mp 609 3402 677
+ 463 2797
= 3404 463
+ 505 2803
= 3406 505
+ 615 3177
= 3408 615
imp 3407 3409
imp 609 3410
+ 3357 2812
= 3412 8
+ 55 3357
+ 3414 3184
= 3415 532
imp 3413 3416
imp 609 3417
all 3418
+ 3371 2822
= 3420 8
+ 55 3371
+ 3422 3192
= 3423 217
imp 3421 3424
imp 628 3425
all 3426
all 3427
+ 3386 96
= 3429 8
+ 55 3386
+ 3431 642
= 3432 217
imp 3430 3433
imp 628 3434
all 3435
all 3436
all 3437
spec 658 463 671
spec 3438 2797 3439
spec 3428 54 3440
spec 3419 463 3441
spec 3411 8 3442
mp 609 3443 677
+ 462 1241
= 3445 462
+ 504 1252
= 3447 504
+ 686 2900
= 3449 686
imp 3448 3450
imp 609 3451
+ 3356 1267
= 3453 8
+ 55 3356
+ 3455 2907
= 3456 532
imp 3454 3457
imp 609 3458
all 3459
+ 3370 1283
= 3461 8
+ 55 3370
+ 3463 2915
= 3464 217
imp 3462 3465
imp 628 3466
all 3467
all 3468
+ 3385 96
= 3470 8
+ 55 3385
+ 3472 642
= 3473 217
imp 3471 3474
imp 628 3475
all 3476
all 3477
all 3478
spec 658 462 671
spec 3479 1241 3480
spec 3469 54 3481
spec 3460 462 3482
spec 3452 20 3483
mp 609 3484 677
+ 461 1240
= 3486 461
+ 503 1251
= 3488 503
+ 732 1406
= 3490 732
imp 3489 3491
imp 609 3492
+ 3355 1266
= 3494 8
+ 55 3355
+ 3496 1413
= 3497 532
imp 3495 3498
imp 609 3499
all 3500
+ 3369 1282
= 3502 8
+ 55 3369
+ 3504 1421
= 3505 217
imp 3503 3506
imp 628 3507
all 3508
all 3509
+ 3384 96
= 3511 8
+ 55 3384
+ 3513 642
= 3514 217
imp 3512 3515
imp 628 3516
all 3517
all 3518
all 3519
spec 658 461 671
spec 3520 1240 3521
spec 3510 54 3522
spec 3501 461 3523
spec 3493 96 3524
mp 609 3525 677
+ 460 1239
= 3527 460
+ 502 1250
= 3529 502
+ 778 1437
= 3531 778
imp 3530 3532
imp 609 3533
+ 3354 1265
= 3535 8
+ 55 3354
+ 3537 1444
= 3538 532
imp 3536 3539
imp 609 3540
all 3541
+ 3368 1281
= 3543 8
+ 55 3368
+ 3545 1452
= 3546 217
imp 3544 3547
imp 628 3548
all 3549
all 3550
+ 3383 96
= 3552 8
+ 55 3383
+ 3554 642
= 3555 217
imp 3553 3556
imp 628 3557
all 3558
all 3559
all 3560
spec 658 460 671
spec 3561 1239 3562
spec 3551 54 3563
spec 3542 460 3564
spec 3534 111 3565
mp 609 3566 677
+ 459 1
= 3568 459
+ 822 1464
= 3570 822
imp 3569 3571
imp 609 3572
= 3568 8
= 3570 532
imp 3574 3575
imp 609 3576
all 3577
= 3570 217
imp 3574 3579
imp 628 3580
all 3581
all 3582
+ 459 96
= 3584 8
+ 822 642
= 3586 217
imp 3585 3587
imp 628 3588
all 3589
all 3590
all 3591
spec 658 459 671
spec 3592 1 3593
spec 3583 54 3594
spec 3578 459 3595
spec 3573 207 3596
mp 609 3597 677
spec 3 459 261
mp 3569 3598 3599
mp 3528 3567 3600
mp 3487 3526 3601
mp 3446 3485 3602
mp 3405 3444 3603
mp 3346 3403 3604
= 1 3343
= 444 465
+ 453 506
= 369 3608
= 1 0
+ 3608 0
= 451 3611
imp 3610 3612
imp 3609 3613
= 400 8
+ 400 1
= 3616 11
imp 3610 3617
imp 3615 3618
all 3619
= 427 8
+ 427 20
= 3622 11
imp 187 3623
imp 3621 3624
all 3625
all 3626
spec 194 444 261
spec 3627 1 3628
spec 3620 465 3629
spec 3614 3343 3630
= 369 0
+ 54 378
+ 54 368
= 3634 0
+ 55 472
+ 2141 3636
+ 482 472
= 3638 464
+ 500 494
= 3640 506
+ 55 494
+ 2156 3642
= 3643 511
imp 3641 3644
imp 488 3645
+ 526 520
= 3647 8
+ 55 520
+ 2168 3649
= 3650 532
imp 3648 3651
imp 488 3652
all 3653
+ 549 543
= 3655 8
+ 55 543
+ 2181 3657
= 3658 217
imp 3656 3659
imp 537 3660
all 3661
all 3662
spec 3166 472 3167
spec 3663 54 3664
spec 3654 464 3665
spec 3646 0 3666
mp 488 3667 604
+ 481 471
= 3669 463
+ 499 493
= 3671 505
+ 613 612
= 3673 615
imp 3672 3674
imp 488 3675
+ 525 519
= 3677 8
+ 622 621
= 3679 532
imp 3678 3680
imp 488 3681
all 3682
+ 548 542
= 3684 8
+ 632 631
= 3686 217
imp 3685 3687
imp 537 3688
all 3689
all 3690
+ 2237 569
= 3692 217
imp 2236 3693
imp 537 3694
all 3695
all 3696
all 3697
spec 585 481 598
spec 3698 471 3699
spec 3691 54 3700
spec 3683 463 3701
spec 3676 8 3702
mp 488 3703 604
+ 480 470
= 3705 462
+ 498 492
= 3707 504
+ 684 683
= 3709 686
imp 3708 3710
imp 488 3711
+ 524 518
= 3713 8
+ 693 692
= 3715 532
imp 3714 3716
imp 488 3717
all 3718
+ 547 541
= 3720 8
+ 702 701
= 3722 217
imp 3721 3723
imp 537 3724
all 3725
all 3726
+ 2279 569
= 3728 217
imp 2278 3729
imp 537 3730
all 3731
all 3732
all 3733
spec 585 480 598
spec 3734 470 3735
spec 3727 54 3736
spec 3719 462 3737
spec 3712 20 3738
mp 488 3739 604
+ 479 469
= 3741 461
+ 497 491
= 3743 503
+ 730 729
= 3745 732
imp 3744 3746
imp 488 3747
+ 523 517
= 3749 8
+ 739 738
= 3751 532
imp 3750 3752
imp 488 3753
all 3754
+ 546 540
= 3756 8
+ 748 747
= 3758 217
imp 3757 3759
imp 537 3760
all 3761
all 3762
+ 2321 569
= 3764 217
imp 2320 3765
imp 537 3766
all 3767
all 3768
all 3769
spec 585 479 598
spec 3770 469 3771
spec 3763 54 3772
spec 3755 461 3773
spec 3748 96 3774
mp 488 3775 604
+ 478 468
= 3777 460
+ 496 490
= 3779 502
+ 776 775
= 3781 778
imp 3780 3782
imp 488 3783
+ 522 516
= 3785 8
+ 785 784
= 3787 532
imp 3786 3788
imp 488 3789
all 3790
+ 545 539
= 3792 8
+ 794 793
= 3794 217
imp 3793 3795
imp 537 3796
all 3797
all 3798
spec 2360 468 2361
spec 3799 54 3800
spec 3791 460 3801
spec 3784 111 3802
mp 488 3803 604
+ 54 458
= 3805 459
+ 820 819
= 3807 822
imp 3806 3808
imp 488 3809
= 3805 8
= 3807 532
imp 3811 3812
imp 488 3813
all 3814
= 3807 217
imp 3811 3816
imp 537 3817
all 3818
all 3819
spec 1805 458 1806
spec 3820 54 3821
spec 3815 459 3822
spec 3810 207 3823
mp 488 3824 604
= 3805 0
+ 0 54
= 196 3827
spec 18 54 261
spec 3828 458 3829
subst 3826 817 459 861 3830
mp 3806 3825 3831
mp 3778 3804 3832
mp 3742 3776 3833
mp 3706 3740 3834
mp 3670 3704 3835
mp 3639 3668 3836
= 378 3636
= 368 0
= 3634 2376
imp 3839 3840
imp 2375 3841
= 399 0
+ 54 399
= 3844 11
imp 3843 3845
imp 2380 3846
all 3847
spec 2391 378 2392
spec 3848 2141 3849
spec 3842 3636 3850
mp 2373 3851 2461
+ 199 470
+ 453 3853
+ 55 3854
+ 3855 1244
+ 3854 1243
= 3857 472
+ 475 492
+ 454 3859
+ 3860 1254
= 3861 494
+ 55 3860
+ 3863 1258
= 3864 3642
imp 3862 3865
imp 609 3866
+ 476 518
+ 455 3868
+ 3869 1269
= 3870 8
+ 55 3869
+ 3872 1273
= 3873 532
imp 3871 3874
imp 609 3875
all 3876
+ 477 541
+ 456 3878
+ 3879 1285
= 3880 8
+ 55 3879
+ 3882 1289
= 3883 217
imp 3881 3884
imp 628 3885
all 3886
all 3887
+ 495 563
+ 457 3889
+ 3890 96
= 3891 8
+ 55 3890
+ 3893 642
= 3894 217
imp 3892 3895
imp 628 3896
all 3897
all 3898
all 3899
spec 658 3854 671
spec 3900 1243 3901
spec 3888 54 3902
spec 3877 472 3903
spec 3867 0 3904
mp 609 3905 677
+ 3853 1242
= 3907 471
+ 3859 1253
= 3909 493
+ 55 3859
+ 3911 1319
= 3912 612
imp 3910 3913
imp 609 3914
+ 3868 1268
= 3916 8
+ 55 3868
+ 3918 1327
= 3919 532
imp 3917 3920
imp 609 3921
all 3922
+ 3878 1284
= 3924 8
+ 55 3878
+ 3926 1336
= 3927 217
imp 3925 3928
imp 628 3929
all 3930
all 3931
+ 3889 96
= 3933 8
+ 55 3889
+ 3935 642
= 3936 217
imp 3934 3937
imp 628 3938
all 3939
all 3940
all 3941
spec 658 3853 671
spec 3942 1242 3943
spec 3932 54 3944
spec 3923 471 3945
spec 3915 8 3946
mp 609 3947 677
+ 470 1241
= 3949 470
+ 492 1252
= 3951 492
+ 51 492
+ 3953 1364
= 3954 683
imp 3952 3955
imp 488 3956
+ 518 1267
= 3958 8
+ 51 518
+ 3960 1372
= 3961 532
imp 3959 3962
imp 488 3963
all 3964
+ 541 1283
= 3966 8
+ 51 541
+ 3968 1381
= 3969 217
imp 3967 3970
imp 537 3971
all 3972
all 3973
+ 51 563
+ 3975 569
= 3976 217
imp 710 3977
imp 537 3978
all 3979
all 3980
all 3981
spec 585 470 598
spec 3982 1241 3983
spec 3974 54 3984
spec 3965 470 3985
spec 3957 20 3986
mp 488 3987 604
+ 469 1240
= 3989 469
+ 491 1251
= 3991 491
+ 729 1406
= 3993 729
imp 3992 3994
imp 609 3995
+ 517 1266
= 3997 8
+ 738 1413
= 3999 532
imp 3998 4000
imp 609 4001
all 4002
+ 540 1282
= 4004 8
+ 747 1421
= 4006 217
imp 4005 4007
imp 628 4008
all 4009
all 4010
spec 764 1240 765
spec 4011 54 4012
spec 4003 469 4013
spec 3996 96 4014
mp 609 4015 677
+ 468 1239
= 4017 468
+ 490 1250
= 4019 490
+ 775 1437
= 4021 775
imp 4020 4022
imp 609 4023
+ 516 1265
= 4025 8
+ 784 1444
= 4027 532
imp 4026 4028
imp 609 4029
all 4030
+ 539 1281
= 4032 8
+ 793 1452
= 4034 217
imp 4033 4035
imp 628 4036
all 4037
all 4038
spec 810 1239 811
spec 4039 54 4040
spec 4031 468 4041
spec 4024 111 4042
mp 609 4043 677
= 852 458
+ 819 1464
= 4046 819
imp 4045 4047
imp 609 4048
= 852 8
= 4046 532
imp 4050 4051
imp 609 4052
all 4053
= 4046 217
imp 4050 4055
imp 628 4056
all 4057
all 4058
spec 844 1 845
spec 4059 54 4060
spec 4054 458 4061
spec 4049 207 4062
mp 609 4063 677
mp 4045 4064 855
mp 4018 4044 4065
mp 3990 4016 4066
mp 3950 3988 4067
mp 3908 3948 4068
mp 3858 3906 4069
= 377 3855
+ 453 3860
= 367 4072
+ 4072 0
= 368 4074
imp 273 4075
imp 4073 4076
= 398 8
= 399 11
imp 285 4079
imp 4078 4080
all 4081
= 425 8
+ 425 20
= 4084 11
imp 187 4085
imp 4083 4086
all 4087
all 4088
spec 194 377 261
spec 4089 20 4090
spec 4082 3855 4091
spec 4077 1244 4092
= 367 0
+ 476 468
+ 455 4095
+ 199 4096
+ 453 4097
+ 55 4098
+ 4099 2146
+ 4098 2145
= 4101 3854
+ 477 490
+ 456 4103
+ 475 4104
+ 454 4105
+ 4106 2153
= 4107 3860
+ 55 4106
+ 4109 2157
= 4110 3863
imp 4108 4111
imp 609 4112
+ 495 516
+ 457 4114
+ 476 4115
+ 455 4116
+ 4117 2165
= 4118 8
+ 55 4117
+ 4120 2169
= 4121 532
imp 4119 4122
imp 609 4123
all 4124
+ 521 539
+ 489 4126
+ 477 4127
+ 456 4128
+ 4129 2178
= 4130 8
+ 55 4129
+ 4132 2182
= 4133 217
imp 4131 4134
imp 628 4135
all 4136
all 4137
+ 544 561
+ 515 4139
+ 495 4140
+ 457 4141
+ 4142 96
= 4143 8
+ 55 4142
+ 4145 642
= 4146 217
imp 4144 4147
imp 628 4148
all 4149
all 4150
all 4151
spec 658 4098 671
spec 4152 2145 4153
spec 4138 54 4154
spec 4125 3854 4155
spec 4113 0 4156
mp 609 4157 677
+ 4097 2144
= 4159 3853
+ 4105 2152
= 4161 3859
+ 55 4105
+ 4163 2213
= 4164 3911
imp 4162 4165
imp 609 4166
+ 4116 2164
= 4168 8
+ 55 4116
+ 4170 2220
= 4171 532
imp 4169 4172
imp 609 4173
all 4174
+ 4128 2177
= 4176 8
+ 55 4128
+ 4178 2228
= 4179 217
imp 4177 4180
imp 628 4181
all 4182
all 4183
+ 4141 96
= 4185 8
+ 55 4141
+ 4187 642
= 4188 217
imp 4186 4189
imp 628 4190
all 4191
all 4192
all 4193
spec 658 4097 671
spec 4194 2144 4195
spec 4184 54 4196
spec 4175 3853 4197
spec 4167 8 4198
mp 609 4199 677
+ 4096 2143
= 4201 470
+ 4104 2151
= 4203 492
+ 51 4104
+ 4205 2255
= 4206 3953
imp 4204 4207
imp 912 4208
+ 4115 2163
= 4210 8
+ 51 4115
+ 4212 2262
= 4213 938
imp 4211 4214
imp 912 4215
all 4216
+ 4127 2176
= 4218 8
+ 51 4127
+ 4220 2270
= 4221 217
imp 4219 4222
imp 943 4223
all 4224
all 4225
+ 4140 96
= 4227 8
+ 51 4140
+ 4229 642
= 4230 217
imp 4228 4231
imp 943 4232
all 4233
all 4234
all 4235
spec 982 4096 983
spec 4236 2143 4237
spec 4226 1 4238
spec 4217 470 4239
spec 4209 20 4240
mp 912 4241 989
+ 4095 2142
= 4243 469
+ 4103 2150
= 4245 491
+ 55 4103
+ 4247 2297
= 4248 729
imp 4246 4249
imp 609 4250
+ 4114 2162
= 4252 8
+ 55 4114
+ 4254 2304
= 4255 532
imp 4253 4256
imp 609 4257
all 4258
+ 4126 2175
= 4260 8
+ 55 4126
+ 4262 2312
= 4263 217
imp 4261 4264
imp 628 4265
all 4266
all 4267
+ 4139 96
= 4269 8
+ 55 4139
+ 4271 642
= 4272 217
imp 4270 4273
imp 628 4274
all 4275
all 4276
all 4277
spec 658 4095 671
spec 4278 2142 4279
spec 4268 54 4280
spec 4259 469 4281
spec 4251 96 4282
mp 609 4283 677
+ 51 490
+ 4285 2335
= 4286 775
imp 4020 4287
imp 488 4288
+ 51 516
+ 4290 2340
= 4291 532
imp 4026 4292
imp 488 4293
all 4294
+ 51 539
+ 4296 2346
= 4297 217
imp 4033 4298
imp 537 4299
all 4300
all 4301
+ 51 561
+ 4303 569
= 4304 217
imp 802 4305
imp 537 4306
all 4307
all 4308
all 4309
spec 585 468 598
spec 4310 1239 4311
spec 4302 54 4312
spec 4295 468 4313
spec 4289 111 4314
mp 488 4315 604
mp 4018 4316 4065
mp 4244 4284 4317
mp 4202 4242 4318
mp 4160 4200 4319
mp 4102 4158 4320
= 376 4099
+ 453 4106
= 366 4323
+ 4323 0
= 367 4325
imp 2122 4326
imp 4324 4327
= 397 8
= 398 11
imp 1822 4330
imp 4329 4331
all 4332
= 424 8
+ 424 20
= 4335 11
imp 187 4336
imp 4334 4337
all 4338
all 4339
spec 194 376 261
spec 4340 111 4341
spec 4333 4099 4342
spec 4328 2146 4343
= 366 0
+ 475 4095
+ 199 4346
+ 453 4347
+ 55 4348
+ 4349 1852
+ 4348 1851
= 4351 4098
+ 476 4103
+ 475 4353
+ 454 4354
+ 4355 1861
= 4356 4106
+ 55 4355
+ 4358 1865
= 4359 4109
imp 4357 4360
imp 609 4361
+ 477 4114
+ 476 4363
+ 455 4364
+ 4365 1875
= 4366 8
+ 55 4365
+ 4368 1879
= 4369 532
imp 4367 4370
imp 609 4371
all 4372
+ 495 4126
+ 477 4374
+ 456 4375
+ 4376 1890
= 4377 8
+ 55 4376
+ 4379 1894
= 4380 217
imp 4378 4381
imp 628 4382
all 4383
all 4384
+ 521 4139
+ 495 4386
+ 457 4387
+ 4388 96
= 4389 8
+ 55 4388
+ 4391 642
= 4392 217
imp 4390 4393
imp 628 4394
all 4395
all 4396
all 4397
spec 658 4348 671
spec 4398 1851 4399
spec 4385 54 4400
spec 4373 4098 4401
spec 4362 0 4402
mp 609 4403 677
+ 4347 1850
= 4405 4097
+ 4354 1860
= 4407 4105
+ 55 4354
+ 4409 1925
= 4410 4163
imp 4408 4411
imp 609 4412
+ 4364 1874
= 4414 8
+ 55 4364
+ 4416 1933
= 4417 532
imp 4415 4418
imp 609 4419
all 4420
+ 4375 1889
= 4422 8
+ 55 4375
+ 4424 1942
= 4425 217
imp 4423 4426
imp 628 4427
all 4428
all 4429
+ 4387 96
= 4431 8
+ 55 4387
+ 4433 642
= 4434 217
imp 4432 4435
imp 628 4436
all 4437
all 4438
all 4439
spec 658 4347 671
spec 4440 1850 4441
spec 4430 54 4442
spec 4421 4097 4443
spec 4413 8 4444
mp 609 4445 677
+ 4346 1849
= 4447 4096
+ 4353 1859
= 4449 4104
+ 51 4353
+ 4451 1970
= 4452 4205
imp 4450 4453
imp 912 4454
+ 4363 1873
= 4456 8
+ 51 4363
+ 4458 1978
= 4459 938
imp 4457 4460
imp 912 4461
all 4462
+ 4374 1888
= 4464 8
+ 51 4374
+ 4466 1987
= 4467 217
imp 4465 4468
imp 943 4469
all 4470
all 4471
+ 4386 96
= 4473 8
+ 51 4386
+ 4475 642
= 4476 217
imp 4474 4477
imp 943 4478
all 4479
all 4480
all 4481
spec 982 4346 983
spec 4482 1849 4483
spec 4472 1 4484
spec 4463 4096 4485
spec 4455 20 4486
mp 912 4487 989
+ 4095 1240
= 4489 4095
+ 4103 1251
= 4491 4103
+ 51 4103
+ 4493 2015
= 4494 4247
imp 4492 4495
imp 488 4496
+ 4114 1266
= 4498 8
+ 51 4114
+ 4500 2023
= 4501 532
imp 4499 4502
imp 488 4503
all 4504
+ 4126 1282
= 4506 8
+ 51 4126
+ 4508 2032
= 4509 217
imp 4507 4510
imp 537 4511
all 4512
all 4513
+ 51 4139
+ 4515 569
= 4516 217
imp 4270 4517
imp 537 4518
all 4519
all 4520
all 4521
spec 585 4095 598
spec 4522 1240 4523
spec 4514 54 4524
spec 4505 4095 4525
spec 4497 96 4526
mp 488 4527 604
+ 4285 1437
= 4529 4285
imp 4020 4530
imp 912 4531
+ 4290 1444
= 4533 938
imp 4026 4534
imp 912 4535
all 4536
+ 4296 1452
= 4538 217
imp 4033 4539
imp 943 4540
all 4541
all 4542
+ 4303 642
= 4544 217
imp 802 4545
imp 943 4546
all 4547
all 4548
all 4549
spec 982 468 983
spec 4550 1239 4551
spec 4543 1 4552
spec 4537 468 4553
spec 4532 111 4554
mp 912 4555 989
mp 4018 4556 4065
mp 4490 4528 4557
mp 4448 4488 4558
mp 4406 4446 4559
mp 4352 4404 4560
= 375 4349
+ 453 4355
= 365 4563
+ 4563 0
= 366 4565
imp 285 4566
imp 4564 4567
= 396 8
= 397 11
imp 2122 4570
imp 4569 4571
all 4572
= 423 8
+ 423 20
= 4575 11
imp 187 4576
imp 4574 4577
all 4578
all 4579
spec 194 375 261
spec 4580 96 4581
spec 4573 4349 4582
spec 4568 1852 4583
= 365 0
+ 476 900
+ 475 4586
+ 199 4587
+ 474 4588
+ 51 4589
+ 55 906
+ 4590 4591
+ 4589 906
= 4593 4348
+ 477 913
+ 476 4595
+ 475 4596
+ 199 4597
+ 4598 918
= 4599 4355
+ 51 4598
+ 55 918
+ 4601 4602
= 4603 4358
imp 4600 4604
imp 488 4605
+ 495 927
+ 477 4607
+ 476 4608
+ 475 4609
+ 4610 932
= 4611 8
+ 51 4610
+ 55 932
+ 4613 4614
= 4615 532
imp 4612 4616
imp 488 4617
all 4618
+ 521 944
+ 495 4620
+ 477 4621
+ 476 4622
+ 4623 949
= 4624 8
+ 51 4623
+ 55 949
+ 4626 4627
= 4628 217
imp 4625 4629
imp 537 4630
all 4631
all 4632
+ 544 960
+ 521 4634
+ 495 4635
+ 477 4636
+ 4637 96
= 4638 8
+ 51 4637
+ 4640 569
= 4641 217
imp 4639 4642
imp 537 4643
all 4644
all 4645
all 4646
spec 585 4589 598
spec 4647 906 4648
spec 4633 54 4649
spec 4619 4348 4650
spec 4606 0 4651
mp 488 4652 604
+ 4588 481
= 4654 4347
+ 4597 499
= 4656 4354
+ 51 4597
+ 4658 996
= 4659 4409
imp 4657 4660
imp 488 4661
+ 4609 525
= 4663 8
+ 51 4609
+ 4665 1004
= 4666 532
imp 4664 4667
imp 488 4668
all 4669
+ 4622 548
= 4671 8
+ 51 4622
+ 4673 1013
= 4674 217
imp 4672 4675
imp 537 4676
all 4677
all 4678
+ 4636 96
= 4680 8
+ 51 4636
+ 4682 569
= 4683 217
imp 4681 4684
imp 537 4685
all 4686
all 4687
all 4688
spec 585 4588 598
spec 4689 481 4690
spec 4679 54 4691
spec 4670 4347 4692
spec 4662 8 4693
mp 488 4694 604
+ 4587 480
= 4696 4346
+ 4596 498
= 4698 4353
+ 51 4596
+ 4700 684
= 4701 4451
imp 4699 4702
imp 912 4703
+ 4608 524
= 4705 8
+ 51 4608
+ 4707 693
= 4708 938
imp 4706 4709
imp 912 4710
all 4711
+ 4621 547
= 4713 8
+ 51 4621
+ 4715 702
= 4716 217
imp 4714 4717
imp 943 4718
all 4719
all 4720
+ 4635 96
= 4722 8
+ 51 4635
+ 4724 642
= 4725 217
imp 4723 4726
imp 943 4727
all 4728
all 4729
all 4730
spec 982 4587 983
spec 4731 480 4732
spec 4721 1 4733
spec 4712 4346 4734
spec 4704 20 4735
mp 912 4736 989
+ 4586 479
= 4738 4095
+ 4595 497
= 4740 4103
+ 51 4595
+ 4742 730
= 4743 4493
imp 4741 4744
imp 912 4745
+ 4607 523
= 4747 8
+ 51 4607
+ 4749 739
= 4750 938
imp 4748 4751
imp 912 4752
all 4753
+ 4620 546
= 4755 8
+ 51 4620
+ 4757 748
= 4758 217
imp 4756 4759
imp 943 4760
all 4761
all 4762
+ 4634 96
= 4764 8
+ 51 4634
+ 4766 642
= 4767 217
imp 4765 4768
imp 943 4769
all 4770
all 4771
all 4772
spec 982 4586 983
spec 4773 479 4774
spec 4763 1 4775
spec 4754 4095 4776
spec 4746 96 4777
mp 912 4778 989
+ 51 913
+ 4780 776
= 4781 4285
imp 1123 4782
imp 912 4783
+ 51 927
+ 4785 785
= 4786 938
imp 1130 4787
imp 912 4788
all 4789
+ 51 944
+ 4791 794
= 4792 217
imp 1138 4793
imp 943 4794
all 4795
all 4796
+ 51 960
+ 4798 642
= 4799 217
imp 1147 4800
imp 943 4801
all 4802
all 4803
all 4804
spec 982 900 983
spec 4805 478 4806
spec 4797 1 4807
spec 4790 468 4808
spec 4784 111 4809
mp 912 4810 989
mp 1121 4811 1203
mp 4739 4779 4812
mp 4697 4737 4813
mp 4655 4695 4814
mp 4594 4653 4815
= 10 4591
= 244 4590
+ 474 4598
= 265 4819
= 364 0
+ 4819 0
= 365 4822
imp 4821 4823
imp 4820 4824
= 395 0
= 396 11
imp 4826 4827
imp 2127 4828
all 4829
= 268 8
+ 268 20
= 4832 11
imp 187 4833
imp 4831 4834
all 4835
all 4836
spec 194 244 261
spec 4837 10 4838
spec 4830 4590 4839
spec 4825 4591 4840
= 265 0
= 2381 0
+ 2141 1525
+ 482 1524
= 4845 4589
+ 500 1537
= 4847 4598
+ 2156 1541
= 4849 4601
imp 4848 4850
imp 912 4851
+ 526 1554
= 4853 8
+ 2168 1558
= 4855 938
imp 4854 4856
imp 912 4857
all 4858
+ 549 1572
= 4860 8
+ 2181 1576
= 4862 217
imp 4861 4863
imp 943 4864
all 4865
all 4866
spec 2202 1524 2203
spec 4867 1 4868
spec 4859 4589 4869
spec 4852 0 4870
mp 912 4871 989
+ 481 1523
= 4873 4588
+ 499 1536
= 4875 4597
+ 613 1610
= 4877 4658
imp 4876 4878
imp 912 4879
+ 525 1553
= 4881 8
+ 622 1618
= 4883 938
imp 4882 4884
imp 912 4885
all 4886
+ 548 1571
= 4888 8
+ 632 1627
= 4890 217
imp 4889 4891
imp 943 4892
all 4893
all 4894
spec 2244 1523 2245
spec 4895 1 4896
spec 4887 4588 4897
spec 4880 8 4898
mp 912 4899 989
+ 480 1522
= 4901 4587
+ 498 1535
= 4903 4596
+ 684 1655
= 4905 4700
imp 4904 4906
imp 912 4907
+ 524 1552
= 4909 8
+ 693 1663
= 4911 938
imp 4910 4912
imp 912 4913
all 4914
+ 547 1570
= 4916 8
+ 702 1672
= 4918 217
imp 4917 4919
imp 943 4920
all 4921
all 4922
spec 2286 1522 2287
spec 4923 1 4924
spec 4915 4587 4925
spec 4908 20 4926
mp 912 4927 989
+ 479 1521
= 4929 4586
+ 497 1534
= 4931 4595
+ 730 1700
= 4933 4742
imp 4932 4934
imp 912 4935
+ 523 1551
= 4937 8
+ 739 1708
= 4939 938
imp 4938 4940
imp 912 4941
all 4942
+ 546 1569
= 4944 8
+ 748 1717
= 4946 217
imp 4945 4947
imp 943 4948
all 4949
all 4950
spec 2328 1521 2329
spec 4951 1 4952
spec 4943 4586 4953
spec 4936 96 4954
mp 912 4955 989
+ 776 1745
= 4957 4780
imp 1743 4958
imp 912 4959
+ 785 1753
= 4961 938
imp 1751 4962
imp 912 4963
all 4964
+ 794 1762
= 4966 217
imp 1760 4967
imp 943 4968
all 4969
all 4970
spec 3281 1520 3282
spec 4971 1 4972
spec 4965 900 4973
spec 4960 111 4974
mp 912 4975 989
mp 1741 4976 1812
mp 4930 4956 4977
mp 4902 4928 4978
mp 4874 4900 4979
mp 4846 4872 4980
= 2381 2376
imp 1822 4982
imp 2375 4983
+ 54 228
= 4985 11
imp 1828 4986
imp 2380 4987
all 4988
spec 2391 207 2392
spec 4989 2141 4990
spec 4984 1525 4991
mp 2373 4992 2461
mp 1818 4993 2726
subst 4843 4844 4590 4981 4994
spec 197 207 261
subst 4842 659 4590 4995 4996
mp 4818 4841 4997
+ 907 3129
+ 906 3128
= 5000 906
+ 918 3133
= 5002 918
+ 922 3136
= 5004 4602
imp 5003 5005
imp 488 5006
+ 932 3141
= 5008 8
+ 936 3144
= 5010 532
imp 5009 5011
imp 488 5012
all 5013
+ 949 3150
= 5015 8
+ 953 3153
= 5017 217
imp 5016 5018
imp 537 5019
all 5020
all 5021
+ 457 2191
+ 5023 96
= 5024 8
+ 51 5023
+ 5026 569
= 5027 217
imp 5025 5028
imp 537 5029
all 5030
all 5031
all 5032
spec 585 906 598
spec 5033 3128 5034
spec 5022 54 5035
spec 5014 906 5036
spec 5007 0 5037
mp 488 5038 604
+ 996 3177
= 5040 996
imp 3176 5041
imp 609 5042
+ 1004 3184
= 5044 532
imp 3183 5045
imp 609 5046
all 5047
+ 1013 3192
= 5049 217
imp 3191 5050
imp 628 5051
all 5052
all 5053
+ 55 2191
+ 5055 642
= 5056 217
imp 2236 5057
imp 628 5058
all 5059
all 5060
all 5061
spec 658 481 671
spec 5062 2797 5063
spec 5054 54 5064
spec 5048 481 5065
spec 5043 8 5066
mp 609 5067 677
mp 3174 5068 3290
mp 5001 5039 5069
= 9 907
+ 474 918
= 130 5072
+ 5072 0
= 364 5074
imp 88 5075
imp 5073 5076
= 394 8
= 395 11
imp 187 5079
imp 5078 5080
all 5081
= 317 8
+ 317 20
= 5084 11
imp 187 5085
imp 5083 5086
all 5087
all 5088
spec 194 9 261
spec 5089 0 5090
spec 5082 907 5091
spec 5077 3129 5092
= 2386 0
+ 2141 2799
+ 482 2798
= 5096 906
+ 500 2804
= 5098 918
+ 2156 2807
= 5100 922
imp 5099 5101
imp 912 5102
+ 526 2813
= 5104 8
+ 2168 2816
= 5106 938
imp 5105 5107
imp 912 5108
all 5109
+ 549 2823
= 5111 8
+ 2181 2826
= 5113 217
imp 5112 5114
imp 943 5115
all 5116
all 5117
spec 2202 2798 2203
spec 5118 1 5119
spec 5110 906 5120
spec 5103 0 5121
mp 912 5122 989
+ 613 2858
= 5124 996
imp 3176 5125
imp 488 5126
+ 622 2865
= 5128 532
imp 3183 5129
imp 488 5130
all 5131
+ 632 2873
= 5133 217
imp 3191 5134
imp 537 5135
all 5136
all 5137
spec 3698 2797 3699
spec 5138 54 5139
spec 5132 481 5140
spec 5127 8 5141
mp 488 5142 604
mp 3174 5143 3290
mp 5097 5123 5144
= 2386 2376
imp 187 5146
imp 2375 5147
= 1179 11
imp 273 5149
imp 2380 5150
all 5151
spec 2391 8 2392
spec 5152 2141 5153
spec 5148 2799 5154
mp 2373 5155 2461
mp 3050 5156 3119
subst 5094 5095 907 5145 5157
spec 197 8 261
subst 878 3126 907 5158 5159
mp 5071 5093 5160
mp 3293 5161 3333
subst 4821 4999 4591 5070 5162
mp 4817 4998 5163
subst 4585 4592 4349 4816 5164
mp 4562 4584 5165
mp 2113 5166 2639
subst 4345 4350 4099 4561 5167
mp 4322 4344 5168
mp 2372 5169 2555
subst 4094 4100 3855 4321 5170
mp 4071 4093 5171
mp 1490 5172 2793
subst 3839 3856 3636 4070 5173
mp 3838 3852 5174
subst 3635 3637 465 3837 5175
spec 197 378 261
subst 3632 3633 465 5176 5177
mp 3607 3631 5178
= 1 3128
= 1 2398
imp 3610 5181
spec 203 1 2401
spec 5182 3128 5183
= 1 2797
= 1 200
imp 3610 5186
spec 2410 1 2411
spec 5187 2797 5188
= 1 1241
= 1 2407
imp 3610 5191
spec 2420 1 2421
spec 5192 1241 5193
= 1 1240
= 1 2417
imp 3610 5196
spec 2430 1 2431
spec 5197 1240 5198
= 1 1239
= 1 2427
imp 3610 5201
spec 2440 1 2441
spec 5202 1239 5203
= 1 1
= 1 2437
imp 3610 5206
spec 2450 1 2451
spec 5207 1 5208
refl 1
law 5210
mp 5205 5209 5211
mp 5200 5204 5212
mp 5195 5199 5213
mp 5190 5194 5214
mp 5185 5189 5215
mp 5180 5184 5216
mp 3606 5179 5217
subst 452 3344 465 3605 5218
subst 452 465 443 3342 5219
mp 449 450 5220
intro 5221
mp 393 447 5222
+ 383 0
= 5224 367
imp 5225 83
all 5226
imp 5227 83
+ 406 0
= 5229 398
imp 5230 83
all 5231
imp 5232 83
+ 398 8
= 412 5234
imp 5235 83
all 5236
imp 5237 83
imp 166 5238
imp 5233 5239
+ 887 0
= 5241 425
imp 5242 83
all 5243
imp 5244 83
+ 889 0
+ 425 8
= 5246 5247
imp 5248 83
all 5249
imp 5250 83
imp 92 5251
imp 5245 5252
all 5253
+ 268 228
+ 5255 279
+ 5256 206
+ 207 54
+ 5257 5258
+ 5259 0
= 5260 96
imp 5261 83
all 5262
imp 5263 83
+ 5259 20
+ 5265 0
= 5266 119
imp 5267 83
all 5268
imp 5269 83
imp 92 5270
imp 5264 5271
all 5272
all 5273
spec 128 442 261
spec 5274 377 5275
spec 5254 147 5276
spec 5240 20 5277
+ 235 0
= 5279 207
imp 5280 83
all 5281
imp 5282 83
+ 382 0
= 5284 366
imp 5285 83
all 5286
imp 5287 83
+ 404 0
= 5289 397
imp 5290 83
all 5291
imp 5292 83
+ 405 0
= 5294 8
imp 5295 83
all 5296
imp 5297 83
+ 397 8
= 5229 5299
imp 5300 83
all 5301
imp 5302 83
imp 5298 5303
imp 5293 5304
+ 885 0
= 5306 424
imp 5307 83
all 5308
imp 5309 83
+ 1225 0
+ 424 8
= 5311 5312
imp 5313 83
all 5314
imp 5315 83
imp 92 5316
imp 5310 5317
all 5318
+ 5257 0
= 5320 96
imp 5321 83
all 5322
imp 5323 83
+ 5257 20
+ 5325 0
= 5326 119
imp 5327 83
all 5328
imp 5329 83
imp 92 5330
imp 5324 5331
all 5332
all 5333
spec 128 441 261
spec 5334 376 5335
spec 5319 250 5336
spec 5305 111 5337
= 97 111
imp 5339 83
all 5340
imp 5341 83
+ 381 0
= 5343 365
imp 5344 83
all 5345
imp 5346 83
+ 403 0
= 5348 396
imp 5349 83
all 5350
imp 5351 83
+ 396 8
= 5289 5353
imp 5354 83
all 5355
imp 5356 83
imp 348 5357
imp 5352 5358
+ 884 0
= 5360 423
imp 5361 83
all 5362
imp 5363 83
+ 1504 0
+ 423 8
= 5365 5366
imp 5367 83
all 5368
imp 5369 83
imp 92 5370
imp 5364 5371
all 5372
+ 5256 0
= 5374 96
imp 5375 83
all 5376
imp 5377 83
+ 5256 20
+ 5379 0
= 5380 119
imp 5381 83
all 5382
imp 5383 83
imp 92 5384
imp 5378 5385
all 5386
all 5387
spec 128 440 261
spec 5388 375 5389
spec 5373 20 5390
spec 5359 96 5391
= 253 364
imp 5393 83
all 5394
imp 5395 83
+ 380 0
= 5397 265
imp 5398 83
all 5399
imp 5400 83
+ 402 0
= 5402 229
imp 5403 83
all 5404
imp 5405 83
+ 228 0
= 5407 8
imp 5408 83
all 5409
imp 5410 83
+ 229 8
= 5348 5412
imp 5413 83
all 5414
imp 5415 83
imp 5411 5416
imp 5406 5417
+ 883 0
= 5419 268
imp 5420 83
all 5421
imp 5422 83
+ 1834 0
+ 268 8
= 5424 5425
imp 5426 83
all 5427
imp 5428 83
imp 92 5429
imp 5423 5430
all 5431
+ 5255 0
= 5433 96
imp 5434 83
all 5435
imp 5436 83
+ 5255 20
+ 5438 0
= 5439 119
imp 5440 83
all 5441
imp 5442 83
imp 92 5443
imp 5437 5444
all 5445
all 5446
spec 128 318 261
spec 5447 244 5448
spec 5432 207 5449
spec 5418 10 5450
= 5402 8
imp 5452 83
all 5453
imp 5454 83
imp 1844 5455
spec 94 318 261
spec 5456 244 5457
mp 332 5458 261
mp 5401 5451 5459
= 207 10
imp 1822 5411
spec 94 207 261
spec 5462 10 5463
= 0 364
refl 10
law 5466
subst 5465 10 207 261 5467
mp 5461 5464 5468
mp 5396 5460 5469
mp 5347 5392 5470
imp 273 348
spec 94 20 261
spec 5472 96 5473
mp 242 5474 261
mp 5342 5471 5475
mp 5288 5338 5476
imp 1213 5298
spec 94 250 261
spec 5478 111 5479
mp 323 5480 261
mp 5283 5477 5481
mp 5228 5278 5482
mp 360 5483 261
mp 389 5223 5484
mp 374 379 5485
intro 5486
mp 361 363 5487
mp 105 356 5488
+ 394 0
= 5490 8
imp 5491 83
all 5492
imp 5493 83
imp 5494 83
+ 317 0
= 5496 8
imp 5497 83
all 5498
imp 5499 83
imp 5500 83
imp 5501 352
spec 184 20 261
spec 5502 0 5503
+ 383 8
s 5505
+ 5506 0
= 5507 5505
imp 5508 83
all 5509
imp 5510 83
+ 442 0
spec 143 5512 261
+ 367 394
+ 5514 0
= 5515 5505
imp 5516 83
all 5517
imp 5518 83
= 5507 5514
imp 5520 83
all 5521
imp 5522 83
+ 406 20
s 5524
+ 5525 0
+ 398 317
= 5526 5527
imp 5528 83
all 5529
imp 5530 83
+ 5527 0
= 5532 8
imp 5533 83
all 5534
imp 5535 83
= 5526 8
imp 5537 83
all 5538
imp 5539 83
imp 5536 5540
imp 5531 5541
+ 887 96
s 5543
+ 5544 0
= 5545 20
imp 5546 83
all 5547
imp 5548 83
= 5545 8
imp 5550 83
all 5551
imp 5552 83
imp 92 5553
imp 5549 5554
all 5555
+ 377 130
s 5512
spec 109 5558 261
spec 5556 5557 5559
spec 5542 5512 5560
+ 5558 1
= 5562 5557
spec 5521 1 261
+ 5506 1
= 5565 0
= 0 5514
= 5514 0
+ 454 480
+ 474 5569
+ 51 5570
+ 3855 5571
+ 3854 5570
= 5573 464
+ 455 498
+ 199 5575
+ 3860 5576
= 5577 506
+ 51 5576
+ 3863 5579
= 5580 511
imp 5578 5581
imp 609 5582
+ 456 524
+ 475 5584
+ 3869 5585
= 5586 8
+ 51 5585
+ 3872 5588
= 5589 532
imp 5587 5590
imp 609 5591
all 5592
+ 457 547
+ 476 5594
+ 3879 5595
= 5596 8
+ 51 5595
+ 3882 5598
= 5599 217
imp 5597 5600
imp 628 5601
all 5602
all 5603
spec 3900 5570 3901
spec 5604 54 5605
spec 5593 464 5606
spec 5583 0 5607
mp 609 5608 677
+ 3853 5569
= 5610 463
+ 3859 5575
= 5612 505
+ 51 5575
+ 3911 5614
= 5615 615
imp 5613 5616
imp 609 5617
+ 3868 5584
= 5619 8
+ 51 5584
+ 3918 5621
= 5622 532
imp 5620 5623
imp 609 5624
all 5625
+ 3878 5594
= 5627 8
+ 51 5594
+ 3926 5629
= 5630 217
imp 5628 5631
imp 628 5632
all 5633
all 5634
spec 3942 5569 3943
spec 5635 54 5636
spec 5626 463 5637
spec 5618 8 5638
mp 609 5639 677
+ 55 498
+ 3953 5641
= 5642 686
imp 682 5643
imp 488 5644
+ 55 524
+ 3960 5646
= 5647 532
imp 691 5648
imp 488 5649
all 5650
+ 55 547
+ 3968 5652
= 5653 217
imp 700 5654
imp 537 5655
all 5656
all 5657
spec 3982 480 3983
spec 5658 54 5659
spec 5651 462 5660
spec 5645 20 5661
mp 488 5662 604
mp 680 5663 864
mp 5611 5640 5664
mp 5574 5609 5665
= 130 5571
= 394 0
= 5514 4074
imp 5668 5669
imp 4073 5670
= 317 0
= 5527 11
imp 5672 5673
imp 4078 5674
all 5675
spec 4089 130 4090
spec 5676 3855 5677
spec 5671 5571 5678
mp 4071 5679 5171
= 1179 0
+ 2141 1244
+ 482 1243
= 5683 5570
+ 500 1254
= 5685 5576
+ 2156 1258
= 5687 5579
imp 5686 5688
imp 912 5689
+ 526 1269
= 5691 8
+ 2168 1273
= 5693 938
imp 5692 5694
imp 912 5695
all 5696
+ 549 1285
= 5698 8
+ 2181 1289
= 5700 217
imp 5699 5701
imp 943 5702
all 5703
all 5704
spec 2202 1243 2203
spec 5705 1 5706
spec 5697 5570 5707
spec 5690 0 5708
mp 912 5709 989
+ 481 1242
= 5711 5569
+ 499 1253
= 5713 5575
+ 613 1319
= 5715 5614
imp 5714 5716
imp 912 5717
+ 525 1268
= 5719 8
+ 622 1327
= 5721 938
imp 5720 5722
imp 912 5723
all 5724
+ 548 1284
= 5726 8
+ 632 1336
= 5728 217
imp 5727 5729
imp 943 5730
all 5731
all 5732
spec 2244 1242 2245
spec 5733 1 5734
spec 5725 5569 5735
spec 5718 8 5736
mp 912 5737 989
+ 684 1364
= 5739 5641
imp 3207 5740
imp 488 5741
+ 693 1372
= 5743 532
imp 3213 5744
imp 488 5745
all 5746
+ 702 1381
= 5748 217
imp 3220 5749
imp 537 5750
all 5751
all 5752
spec 3734 1241 3735
spec 5753 54 5754
spec 5747 480 5755
spec 5742 20 5756
mp 488 5757 604
mp 3205 5758 3289
mp 5712 5738 5759
mp 5684 5710 5760
= 1179 2376
imp 273 5762
imp 2375 5763
= 2139 11
imp 285 5765
imp 2380 5766
all 5767
spec 2391 20 2392
spec 5768 2141 5769
spec 5764 1244 5770
mp 2373 5771 2461
mp 1490 5772 2793
subst 5681 5682 5571 5761 5773
spec 197 20 261
subst 5668 2386 5571 5774 5775
mp 5667 5680 5776
subst 5568 5572 465 5666 5777
refl 5557
law 5779
subst 5567 5557 465 5778 5780
= 5558 465
= 5506 3608
= 5565 3611
imp 3610 5784
imp 5783 5785
= 5525 8
+ 5525 1
= 5788 11
imp 3610 5789
imp 5787 5790
all 5791
= 5544 8
+ 5544 20
= 5794 11
imp 187 5795
imp 5793 5796
all 5797
all 5798
spec 194 5558 261
spec 5799 1 5800
spec 5792 465 5801
spec 5786 3343 5802
= 5506 0
+ 54 5512
+ 54 5505
= 5806 0
= 5512 3636
= 5505 0
= 5806 2376
imp 5809 5810
imp 2375 5811
= 5524 0
+ 54 5524
= 5814 11
imp 5813 5815
imp 2380 5816
all 5817
spec 2391 5512 2392
spec 5818 2141 5819
spec 5812 3636 5820
mp 2373 5821 2461
+ 473 3129
+ 472 3128
= 5824 472
+ 494 3133
= 5826 494
+ 508 3136
= 5828 3642
imp 5827 5829
imp 488 5830
+ 520 3141
= 5832 8
+ 529 3144
= 5834 532
imp 5833 5835
imp 488 5836
all 5837
+ 543 3150
= 5839 8
+ 552 3153
= 5841 217
imp 5840 5842
imp 537 5843
all 5844
all 5845
spec 576 3128 599
spec 5846 54 5847
spec 5838 472 5848
spec 5831 0 5849
mp 488 5850 604
+ 471 2797
= 5852 471
+ 493 2803
= 5854 493
+ 612 3177
= 5856 612
imp 5855 5857
imp 609 5858
+ 519 2812
= 5860 8
+ 621 3184
= 5862 532
imp 5861 5863
imp 609 5864
all 5865
+ 542 2822
= 5867 8
+ 631 3192
= 5869 217
imp 5868 5870
imp 628 5871
all 5872
all 5873
spec 649 2797 672
spec 5874 54 5875
spec 5866 471 5876
spec 5859 8 5877
mp 609 5878 677
+ 683 2900
= 5880 683
imp 3952 5881
imp 609 5882
+ 692 2907
= 5884 532
imp 3959 5885
imp 609 5886
all 5887
+ 701 2915
= 5889 217
imp 3967 5890
imp 628 5891
all 5892
all 5893
spec 718 1241 719
spec 5894 54 5895
spec 5888 470 5896
spec 5883 20 5897
mp 609 5898 677
mp 3950 5899 4067
mp 5853 5879 5900
mp 5825 5851 5901
= 5505 873
imp 88 5903
imp 871 5904
= 5524 11
imp 187 5906
imp 877 5907
all 5908
spec 894 0 895
spec 5909 473 5910
spec 5905 3129 5911
mp 869 5912 3124
mp 3293 5913 3333
subst 5809 5823 3636 5902 5914
mp 5808 5822 5915
subst 5807 3637 465 3837 5916
spec 197 5512 261
subst 5804 5805 465 5917 5918
mp 5782 5803 5919
mp 3606 5920 5217
subst 5566 3344 465 3605 5921
subst 5566 465 5557 5781 5922
mp 5563 5564 5923
intro 5924
mp 5523 5561 5925
+ 367 0
= 5927 383
imp 5928 83
all 5929
imp 5930 83
+ 398 0
= 5932 406
imp 5933 83
all 5934
imp 5935 83
+ 406 8
= 5532 5937
imp 5938 83
all 5939
imp 5940 83
imp 5500 5941
imp 5936 5942
+ 425 0
= 5944 887
imp 5945 83
all 5946
imp 5947 83
+ 4084 0
+ 887 8
= 5949 5950
imp 5951 83
all 5952
imp 5953 83
imp 92 5954
imp 5948 5955
all 5956
+ 280 380
+ 5958 228
+ 5959 267
+ 5960 0
= 5961 96
imp 5962 83
all 5963
imp 5964 83
+ 5960 20
+ 5966 0
= 5967 119
imp 5968 83
all 5969
imp 5970 83
imp 92 5971
imp 5965 5972
all 5973
all 5974
spec 128 377 261
spec 5975 442 5976
spec 5957 130 5977
spec 5943 0 5978
= 2489 235
imp 5980 83
all 5981
imp 5982 83
+ 366 0
= 5984 382
imp 5985 83
all 5986
imp 5987 83
+ 397 0
= 5989 404
imp 5990 83
all 5991
imp 5992 83
= 253 8
imp 5994 83
all 5995
imp 5996 83
+ 404 8
= 5932 5998
imp 5999 83
all 6000
imp 6001 83
imp 5997 6002
imp 5993 6003
+ 424 0
= 6005 885
imp 6006 83
all 6007
imp 6008 83
+ 4335 0
+ 885 8
= 6010 6011
imp 6012 83
all 6013
imp 6014 83
imp 92 6015
imp 6009 6016
all 6017
+ 5959 0
= 6019 96
imp 6020 83
all 6021
imp 6022 83
+ 5959 20
+ 6024 0
= 6025 119
imp 6026 83
all 6027
imp 6028 83
imp 92 6029
imp 6023 6030
all 6031
all 6032
spec 128 376 261
spec 6033 441 6034
spec 6018 111 6035
spec 6004 250 6036
+ 365 0
= 6038 381
imp 6039 83
all 6040
imp 6041 83
+ 396 0
= 6043 403
imp 6044 83
all 6045
imp 6046 83
= 2489 8
imp 6048 83
all 6049
imp 6050 83
+ 403 8
= 5989 6052
imp 6053 83
all 6054
imp 6055 83
imp 6051 6056
imp 6047 6057
+ 423 0
= 6059 884
imp 6060 83
all 6061
imp 6062 83
+ 4575 0
+ 884 8
= 6064 6065
imp 6066 83
all 6067
imp 6068 83
imp 92 6069
imp 6063 6070
all 6071
+ 5958 0
= 6073 96
imp 6074 83
all 6075
imp 6076 83
+ 5958 20
+ 6078 0
= 6079 119
imp 6080 83
all 6081
imp 6082 83
imp 92 6083
imp 6077 6084
all 6085
all 6086
spec 128 375 261
spec 6087 440 6088
spec 6072 96 6089
spec 6058 20 6090
+ 364 0
= 6092 206
imp 6093 83
all 6094
imp 6095 83
+ 265 0
= 6097 380
imp 6098 83
all 6099
imp 6100 83
= 230 402
imp 6102 83
all 6103
imp 6104 83
+ 395 0
= 6106 8
imp 6107 83
all 6108
imp 6109 83
+ 402 8
= 6043 6111
imp 6112 83
all 6113
imp 6114 83
imp 6110 6115
imp 6105 6116
+ 268 0
= 6118 883
imp 6119 83
all 6120
imp 6121 83
+ 4832 0
+ 883 8
= 6123 6124
imp 6125 83
all 6126
imp 6127 83
imp 92 6128
imp 6122 6129
all 6130
+ 280 0
= 6132 96
imp 6133 83
all 6134
imp 6135 83
+ 280 20
+ 6137 0
= 6138 119
imp 6139 83
all 6140
imp 6141 83
imp 92 6142
imp 6136 6143
all 6144
all 6145
spec 128 244 261
spec 6146 318 6147
spec 6131 10 6148
spec 6117 207 6149
= 244 318
= 230 8
imp 6152 83
all 6153
imp 6154 83
imp 4842 6155
spec 94 244 261
spec 6156 318 6157
= 0 380
refl 318
law 6160
subst 6159 318 244 261 6161
mp 6151 6158 6162
mp 6101 6150 6163
imp 4821 6110
spec 94 10 261
spec 6165 207 6166
mp 333 6167 261
mp 6096 6164 6168
mp 6042 6091 6169
= 96 20
imp 285 6051
spec 94 96 261
spec 6172 20 6173
= 0 96
refl 20
law 6176
subst 6175 20 96 261 6177
mp 6171 6174 6178
mp 116 6170 6179
mp 5988 6037 6180
= 111 250
imp 2122 5997
spec 94 111 261
spec 6183 250 6184
= 0 235
refl 250
law 6187
subst 6186 250 111 261 6188
mp 6182 6185 6189
mp 5983 6181 6190
mp 5931 5979 6191
mp 5494 6192 261
mp 5519 5926 6193
mp 5511 5513 6194
intro 6195
mp 5495 5504 6196
mp 344 5489 6197
intro 6198
intro 6199
intro 6200
intro 6201
gen 6202
gen 6203
gen 6204
gen 6205
gen 6206
gen 6207
spec 340 228 6208
spec 331 207 6209
spec 316 96 6210
spec 303 20 6211
spec 290 8 6212
spec 277 0 6213
mp 264 6214 261
mp 262 6215 261
mp 242 6216 261
mp 251 6217 261
intro 6218
= 266 228
= 278 267
= 6097 268
= 11 267
imp 6223 83
all 6224
imp 6225 83
= 6097 228
imp 6227 83
all 6228
imp 6229 83
imp 6226 6230
imp 6222 6231
imp 6221 6232
= 5425 279
= 230 280
= 11 279
imp 6236 83
all 6237
imp 6238 83
imp 270 83
all 6240
imp 6241 83
imp 6239 6242
imp 6235 6243
imp 6234 6244
all 6245
+ 280 8
= 6247 292
= 131 293
= 11 292
imp 6250 83
all 6251
imp 6252 83
= 131 96
imp 6254 83
all 6255
imp 6256 83
imp 6253 6257
imp 6249 6258
imp 6248 6259
all 6260
all 6261
+ 394 8
= 6263 305
= 131 306
imp 352 6257
imp 6265 6266
imp 6264 6267
all 6268
all 6269
all 6270
= 6263 111
= 131 317
imp 6273 6266
imp 6272 6274
all 6275
all 6276
all 6277
all 6278
imp 101 83
imp 348 83
= 10 111
imp 6282 83
all 6283
imp 6284 83
imp 6281 6285
spec 180 20 261
spec 6286 8 6287
+ 207 6263
+ 6289 111
+ 6290 20
s 6291
+ 6292 0
= 6293 6291
imp 6294 83
all 6295
imp 6296 83
+ 111 131
+ 6298 96
+ 6299 8
spec 143 6300 261
+ 5084 244
+ 6302 8
+ 6303 96
+ 6304 0
= 6305 6291
imp 6306 83
all 6307
imp 6308 83
= 6293 6304
imp 6310 83
all 6311
imp 6312 83
+ 206 5084
+ 6314 207
+ 6315 96
s 6316
+ 6317 0
+ 263 265
+ 6319 20
+ 6320 111
= 6318 6321
imp 6322 83
all 6323
imp 6324 83
+ 6321 0
= 6326 8
imp 6327 83
all 6328
imp 6329 83
= 6318 8
imp 6331 83
all 6332
imp 6333 83
imp 6330 6334
imp 6325 6335
+ 228 263
+ 6337 206
+ 6338 111
s 6339
+ 6340 0
= 6341 20
imp 6342 83
all 6343
imp 6344 83
= 6341 8
imp 6346 83
all 6347
imp 6348 83
imp 92 6349
imp 6345 6350
all 6351
+ 6263 317
+ 6353 0
+ 6354 20
s 6300
spec 109 6356 261
spec 6352 6355 6357
spec 6336 6300 6358
+ 6356 1
= 6360 6355
spec 6311 1 261
+ 6292 1
= 6363 0
+ 456 458
+ 455 6365
+ 454 6366
+ 453 6367
+ 55 6368
= 0 6304
= 6304 0
+ 199 6366
+ 453 6372
+ 55 6373
+ 476 1
+ 475 6375
+ 454 6376
+ 474 6377
+ 51 6378
+ 6374 6379
+ 6373 6378
= 6381 6368
+ 475 469
+ 454 6383
+ 6384 1850
= 6385 471
+ 55 6384
+ 51 1850
+ 6387 6388
+ 55 471
= 6389 6390
imp 6386 6391
imp 609 6392
+ 476 491
+ 455 6394
+ 6395 1860
= 6396 8
+ 55 6395
+ 6398 1925
= 6399 532
imp 6397 6400
imp 609 6401
all 6402
+ 477 517
+ 456 6404
+ 6405 1874
= 6406 8
+ 55 6405
+ 6408 1933
= 6409 217
imp 6407 6410
imp 628 6411
all 6412
all 6413
+ 495 540
+ 457 6415
+ 6416 96
= 6417 8
+ 55 6416
+ 6419 642
= 6420 217
imp 6418 6421
imp 628 6422
all 6423
all 6424
all 6425
spec 658 6373 671
spec 6426 6378 6427
spec 6414 54 6428
spec 6403 6368 6429
spec 6393 0 6430
mp 609 6431 677
+ 6372 6377
= 6433 6367
+ 6383 1849
= 6435 470
+ 55 6383
+ 51 1849
+ 6437 6438
+ 55 470
= 6439 6440
imp 6436 6441
imp 609 6442
+ 6394 1859
= 6444 8
+ 55 6394
+ 6446 1970
= 6447 532
imp 6445 6448
imp 609 6449
all 6450
+ 6404 1873
= 6452 8
+ 55 6404
+ 6454 1978
= 6455 217
imp 6453 6456
imp 628 6457
all 6458
all 6459
+ 6415 96
= 6461 8
+ 55 6415
+ 6463 642
= 6464 217
imp 6462 6465
imp 628 6466
all 6467
all 6468
all 6469
spec 658 6372 671
spec 6470 6377 6471
spec 6460 54 6472
spec 6451 6367 6473
spec 6443 8 6474
mp 609 6475 677
+ 6366 6376
= 6477 6366
+ 51 469
+ 55 1240
+ 6479 6480
+ 55 469
= 6481 6482
imp 3990 6483
imp 488 6484
= 3991 8
+ 51 491
+ 6487 2015
= 6488 532
imp 6486 6489
imp 488 6490
all 6491
+ 51 517
+ 6493 2023
= 6494 217
imp 3998 6495
imp 537 6496
all 6497
all 6498
+ 540 96
= 6500 8
+ 51 540
+ 6502 569
= 6503 217
imp 6501 6504
imp 537 6505
all 6506
all 6507
all 6508
spec 585 6366 598
spec 6509 6376 6510
spec 6499 54 6511
spec 6492 6366 6512
spec 6485 20 6513
mp 488 6514 604
+ 6365 6375
= 6516 6365
+ 55 468
+ 51 1239
+ 6518 6519
= 6520 6518
imp 4018 6521
imp 609 6522
= 4019 8
= 4021 532
imp 6524 6525
imp 609 6526
all 6527
= 4027 217
imp 4026 6529
imp 628 6530
all 6531
all 6532
+ 539 96
= 6534 8
+ 793 642
= 6536 217
imp 6535 6537
imp 628 6538
all 6539
all 6540
all 6541
spec 658 6365 671
spec 6542 6375 6543
spec 6533 54 6544
spec 6528 6365 6545
spec 6523 96 6546
mp 609 6547 677
spec 4049 111 4062
mp 609 6549 677
mp 4045 6550 855
mp 6517 6548 6551
mp 6478 6515 6552
mp 6434 6476 6553
mp 6382 6432 6554
= 20 6379
= 6354 6374
+ 453 6384
= 6303 6558
+ 6558 0
= 6304 6560
imp 273 6561
imp 6559 6562
= 6320 8
= 6321 11
imp 285 6565
imp 6564 6566
all 6567
+ 266 229
+ 6569 96
= 6570 8
+ 6570 20
= 6572 11
imp 187 6573
imp 6571 6574
all 6575
all 6576
spec 194 6354 261
spec 6577 20 6578
spec 6568 6374 6579
spec 6563 6379 6580
= 6303 0
+ 51 6373
+ 199 6376
+ 474 6584
+ 55 6585
+ 6583 6586
+ 6373 6585
= 6588 6373
+ 6384 2797
= 6590 6384
+ 51 6384
+ 55 2797
+ 6592 6593
= 6594 6387
imp 6591 6595
imp 488 6596
+ 6395 2803
= 6598 8
+ 51 6395
+ 6600 2858
= 6601 532
imp 6599 6602
imp 488 6603
all 6604
+ 6405 2812
= 6606 8
+ 51 6405
+ 6608 2865
= 6609 217
imp 6607 6610
imp 537 6611
all 6612
all 6613
+ 51 6416
+ 6615 569
= 6616 217
imp 6418 6617
imp 537 6618
all 6619
all 6620
all 6621
spec 585 6373 598
spec 6622 6585 6623
spec 6614 54 6624
spec 6605 6373 6625
spec 6597 0 6626
mp 488 6627 604
+ 6372 6584
= 6629 6372
+ 6383 1241
= 6631 6383
+ 51 1241
+ 6437 6633
= 6634 6437
imp 6632 6635
imp 609 6636
+ 6394 1252
= 6638 8
+ 6446 2900
= 6640 532
imp 6639 6641
imp 609 6642
all 6643
+ 6404 1267
= 6645 8
+ 6454 2907
= 6647 217
imp 6646 6648
imp 628 6649
all 6650
all 6651
spec 6470 6584 6471
spec 6652 54 6653
spec 6644 6372 6654
spec 6637 8 6655
mp 609 6656 677
+ 51 1240
+ 6479 6658
= 6659 6479
imp 3990 6660
imp 912 6661
+ 6487 1406
= 6663 938
imp 6486 6664
imp 912 6665
all 6666
+ 6493 1413
= 6668 217
imp 3998 6669
imp 943 6670
all 6671
all 6672
+ 6502 642
= 6674 217
imp 6501 6675
imp 943 6676
all 6677
all 6678
all 6679
spec 982 6366 983
spec 6680 6376 6681
spec 6673 1 6682
spec 6667 6366 6683
spec 6662 20 6684
mp 912 6685 989
mp 6478 6686 6552
mp 6630 6657 6687
mp 6589 6628 6688
= 0 6586
= 6353 6583
+ 474 6384
= 6302 6692
+ 6692 0
= 6303 6694
imp 88 6695
imp 6693 6696
= 6319 8
= 6320 11
imp 187 6699
imp 6698 6700
all 6701
= 6569 8
+ 6569 20
= 6704 11
imp 187 6705
imp 6703 6706
all 6707
all 6708
spec 194 6353 261
spec 6709 0 6710
spec 6702 6583 6711
spec 6697 6586 6712
= 6302 0
+ 476 54
+ 455 6715
+ 199 6716
+ 453 6717
+ 51 6718
+ 456 54
+ 475 6720
+ 199 6721
+ 474 6722
+ 51 6723
+ 6719 6724
+ 6718 6723
= 6726 6373
+ 454 1845
+ 6728 4588
= 6729 6384
+ 51 6728
+ 51 4588
+ 6731 6732
= 6733 6592
imp 6730 6734
imp 912 6735
+ 455 1856
+ 6737 4597
= 6738 8
+ 51 6737
+ 6740 4658
= 6741 938
imp 6739 6742
imp 912 6743
all 6744
+ 456 1870
+ 6746 4609
= 6747 8
+ 51 6746
+ 6749 4665
= 6750 217
imp 6748 6751
imp 943 6752
all 6753
all 6754
+ 457 1885
+ 6756 96
= 6757 8
+ 51 6756
+ 6759 642
= 6760 217
imp 6758 6761
imp 943 6762
all 6763
all 6764
all 6765
spec 982 6718 983
spec 6766 6723 6767
spec 6755 1 6768
spec 6745 6373 6769
spec 6736 0 6770
mp 912 6771 989
+ 6717 6722
= 6773 6372
+ 1845 4587
= 6775 6383
+ 55 1845
+ 51 4587
+ 6777 6778
= 6779 6437
imp 6776 6780
imp 609 6781
+ 1856 4596
= 6783 8
+ 55 1856
+ 6785 4700
= 6786 532
imp 6784 6787
imp 609 6788
all 6789
+ 1870 4608
= 6791 8
+ 55 1870
+ 6793 4707
= 6794 217
imp 6792 6795
imp 628 6796
all 6797
all 6798
+ 1885 96
= 6800 8
+ 55 1885
+ 6802 642
= 6803 217
imp 6801 6804
imp 628 6805
all 6806
all 6807
all 6808
spec 658 6717 671
spec 6809 6722 6810
spec 6799 54 6811
spec 6790 6372 6812
spec 6782 8 6813
mp 609 6814 677
+ 6716 6721
= 6816 6366
+ 1515 4586
= 6818 469
+ 51 1515
+ 51 4586
+ 6820 6821
= 6822 6479
imp 6819 6823
imp 912 6824
+ 1529 4595
= 6826 8
+ 2014 4742
= 6828 938
imp 6827 6829
imp 912 6830
all 6831
+ 1546 4607
= 6833 8
+ 2022 4749
= 6835 217
imp 6834 6836
imp 943 6837
all 6838
all 6839
+ 1564 96
= 6841 8
+ 2031 642
= 6843 217
imp 6842 6844
imp 943 6845
all 6846
all 6847
all 6848
spec 982 6716 983
spec 6849 6721 6850
spec 6840 1 6851
spec 6832 6366 6852
spec 6825 20 6853
mp 912 6854 989
+ 6715 6720
= 6856 6365
+ 478 900
= 6858 468
+ 55 478
+ 51 900
+ 6860 6861
= 6862 6518
imp 6859 6863
imp 609 6864
+ 496 913
= 6866 8
+ 1744 4780
= 6868 532
imp 6867 6869
imp 609 6870
all 6871
+ 522 927
= 6873 8
+ 1752 4785
= 6875 217
imp 6874 6876
imp 628 6877
all 6878
all 6879
+ 545 96
= 6881 8
+ 1761 642
= 6883 217
imp 6882 6884
imp 628 6885
all 6886
all 6887
all 6888
spec 658 6715 671
spec 6889 6720 6890
spec 6880 54 6891
spec 6872 6365 6892
spec 6865 96 6893
mp 609 6894 677
+ 820 1164
= 6896 819
imp 1163 6897
imp 488 6898
= 6896 532
imp 1169 6900
imp 488 6901
all 6902
= 6896 217
imp 1169 6904
imp 537 6905
all 6906
all 6907
spec 1805 54 1806
spec 6908 54 6909
spec 6903 458 6910
spec 6899 111 6911
mp 488 6912 604
mp 1163 6913 1202
mp 6857 6895 6914
mp 6817 6855 6915
mp 6774 6815 6916
mp 6727 6772 6917
= 317 6724
= 6263 6719
+ 474 6728
= 5084 6921
+ 6921 0
= 6302 6923
imp 2138 6924
imp 6922 6925
= 263 8
= 6319 11
imp 4842 6928
imp 6927 6929
all 6930
= 266 8
+ 266 20
= 6933 11
imp 187 6934
imp 6932 6935
all 6936
all 6937
spec 194 6263 261
spec 6938 317 6939
spec 6931 6719 6940
spec 6926 6724 6941
= 5084 0
+ 474 6717
+ 51 6944
+ 453 6584
+ 51 6946
+ 6945 6947
+ 6944 6946
= 6949 6718
+ 1846 1242
= 6951 6728
+ 51 1846
+ 51 1242
+ 6953 6954
= 6955 6731
imp 6952 6956
imp 912 6957
+ 1857 1253
= 6959 8
+ 1924 1319
= 6961 938
imp 6960 6962
imp 912 6963
all 6964
+ 1871 1268
= 6966 8
+ 1932 1327
= 6968 217
imp 6967 6969
imp 943 6970
all 6971
all 6972
+ 1886 96
= 6974 8
+ 1941 642
= 6976 217
imp 6975 6977
imp 943 6978
all 6979
all 6980
all 6981
spec 982 6944 983
spec 6982 6946 6983
spec 6973 1 6984
spec 6965 6718 6985
spec 6958 0 6986
mp 912 6987 989
+ 6717 6584
= 6989 6717
+ 1845 1241
= 6991 1845
+ 51 1845
+ 55 1241
+ 6993 6994
= 6995 6777
imp 6992 6996
imp 488 6997
+ 1856 1252
= 6999 8
+ 1969 1364
= 7001 532
imp 7000 7002
imp 488 7003
all 7004
+ 1870 1267
= 7006 8
+ 1977 1372
= 7008 217
imp 7007 7009
imp 537 7010
all 7011
all 7012
+ 1986 569
= 7014 217
imp 6801 7015
imp 537 7016
all 7017
all 7018
all 7019
spec 585 6717 598
spec 7020 6584 7021
spec 7013 54 7022
spec 7005 6717 7023
spec 6998 8 7024
mp 488 7025 604
+ 6716 6376
= 7027 6716
+ 6820 6658
= 7029 6820
imp 2011 7030
imp 912 7031
= 2012 8
+ 2014 1406
= 7034 938
imp 7033 7035
imp 912 7036
all 7037
+ 2022 1413
= 7039 217
imp 2021 7040
imp 943 7041
all 7042
all 7043
spec 6849 6376 6850
spec 7044 1 7045
spec 7038 6716 7046
spec 7032 20 7047
mp 912 7048 989
+ 6715 6375
= 7050 6715
+ 6860 6519
= 7052 6860
imp 2054 7053
imp 609 7054
= 2055 8
= 2057 532
imp 7056 7057
imp 609 7058
all 7059
= 2063 217
imp 2062 7061
imp 628 7062
all 7063
all 7064
spec 6889 6375 6890
spec 7065 54 7066
spec 7060 6715 7067
spec 7055 96 7068
mp 609 7069 677
spec 2084 111 2104
mp 912 7071 989
mp 609 7072 677
mp 7051 7070 7073
mp 7028 7049 7074
mp 6990 7026 7075
mp 6950 6988 7076
= 8 6947
= 394 6945
= 317 1847
+ 1847 0
= 5084 7081
imp 187 7082
imp 7080 7083
= 244 8
= 263 11
imp 273 7086
imp 7085 7087
all 7088
+ 265 20
= 7090 11
imp 187 7091
imp 2121 7092
all 7093
all 7094
spec 194 394 261
spec 7095 8 7096
spec 7089 6945 7097
spec 7084 6947 7098
= 2139 0
+ 475 6715
+ 199 7101
+ 474 7102
+ 51 7103
+ 455 6375
+ 199 7105
+ 474 7106
+ 51 7107
+ 7104 7108
+ 7103 7107
= 7110 6944
+ 51 481
+ 51 2144
+ 7112 7113
= 7114 6953
imp 2210 7115
imp 912 7116
= 2211 8
= 2214 938
imp 7118 7119
imp 912 7120
all 7121
= 2221 217
imp 2219 7123
imp 943 7124
all 7125
all 7126
+ 548 96
= 7128 8
+ 632 642
= 7130 217
imp 7129 7131
imp 943 7132
all 7133
all 7134
all 7135
spec 982 7103 983
spec 7136 7107 7137
spec 7127 1 7138
spec 7122 6944 7139
spec 7117 0 7140
mp 912 7141 989
+ 7102 7106
= 7143 6717
+ 51 480
+ 51 2143
+ 7145 7146
= 7147 6993
imp 2252 7148
imp 912 7149
= 2253 8
= 2256 938
imp 7151 7152
imp 912 7153
all 7154
= 2263 217
imp 2261 7156
imp 943 7157
all 7158
all 7159
+ 547 96
= 7161 8
+ 702 642
= 7163 217
imp 7162 7164
imp 943 7165
all 7166
all 7167
all 7168
spec 982 7102 983
spec 7169 7106 7170
spec 7160 1 7171
spec 7155 6717 7172
spec 7150 8 7173
mp 912 7174 989
+ 7101 7105
= 7176 6716
+ 51 479
+ 51 2142
+ 7178 7179
= 7180 6820
imp 2294 7181
imp 912 7182
= 2295 8
= 2298 938
imp 7184 7185
imp 912 7186
all 7187
= 2305 217
imp 2303 7189
imp 943 7190
all 7191
all 7192
+ 546 96
= 7194 8
+ 748 642
= 7196 217
imp 7195 7197
imp 943 7198
all 7199
all 7200
all 7201
spec 982 7101 983
spec 7202 7105 7203
spec 7193 1 7204
spec 7188 6716 7205
spec 7183 20 7206
mp 912 7207 989
+ 51 478
+ 55 1239
+ 7209 7210
= 7211 6860
imp 2054 7212
imp 488 7213
= 2336 532
imp 7056 7215
imp 488 7216
all 7217
= 2341 217
imp 2062 7219
imp 537 7220
all 7221
all 7222
+ 794 569
= 7224 217
imp 6882 7225
imp 537 7226
all 7227
all 7228
all 7229
spec 585 6715 598
spec 7230 6375 7231
spec 7223 54 7232
spec 7218 6715 7233
spec 7214 96 7234
mp 488 7235 604
mp 7051 7236 7073
mp 7177 7208 7237
mp 7144 7175 7238
mp 7111 7142 7239
= 96 7108
= 54 7104
+ 482 0
= 2139 7243
imp 285 7244
imp 2396 7245
= 659 11
imp 2122 7247
imp 2380 7248
all 7249
spec 2391 96 2392
spec 7250 7104 7251
spec 7246 7108 7252
= 54 7103
spec 2400 7103 2402
= 54 7102
spec 2406 7102 2412
= 54 7101
spec 2416 7101 2422
= 54 6715
spec 2426 6715 2432
spec 2436 54 2442
mp 2444 7262 2455
mp 7260 7261 7263
mp 7258 7259 7264
mp 7256 7257 7265
mp 7254 7255 7266
mp 7242 7253 7267
= 0 2145
= 2145 0
+ 1 7107
= 2472 5
= 2144 0
+ 1 7106
= 2476 5
= 2143 0
+ 1 7105
= 2480 5
= 2142 0
+ 96 6375
= 2487 112
= 1239 0
= 1239 2
refl 6375
law 7284
subst 7283 476 1 2592 7285
subst 7282 911 1 2493 7286
refl 7280
law 7288
subst 7281 6375 1 7287 7289
+ 0 1239
= 2142 7291
refl 7105
law 7293
subst 7292 455 96 2603 7294
subst 7279 7280 2578 7290 7295
subst 7279 2578 96 2580 7296
refl 7277
law 7298
subst 7278 7105 96 7297 7299
+ 0 2142
= 2143 7301
refl 7106
law 7303
subst 7302 199 1 2527 7304
subst 7276 7277 2564 7300 7305
subst 7276 2564 96 2565 7306
refl 7274
law 7308
subst 7275 7106 96 7307 7309
+ 0 2143
= 2144 7311
refl 7107
law 7313
subst 7312 474 1 2538 7314
subst 7273 7274 2564 7310 7315
subst 7273 2564 96 2565 7316
refl 7271
law 7318
subst 7272 7107 96 7317 7319
+ 0 2144
= 2145 7321
refl 7108
law 7323
subst 7322 51 1 2549 7324
subst 7270 7271 2564 7320 7325
subst 7270 2564 96 2565 7326
subst 7269 7108 96 7327 7324
mp 7241 7268 7328
subst 7100 7109 6945 7240 7329
spec 197 96 261
subst 5672 1179 6945 7330 7331
mp 7079 7099 7332
= 0 1243
= 1243 0
+ 1 6946
= 2739 5
= 1242 0
+ 8 6584
= 2746 28
= 1241 0
+ 1 6376
= 2750 5
= 1240 0
+ 1 6375
= 2585 5
refl 7345
law 7347
subst 7346 6375 1 7287 7348
= 1240 7291
refl 6376
law 7351
subst 7350 475 1 2516 7352
subst 7344 7345 911 7349 7353
subst 7344 911 1 2493 7354
refl 7342
law 7356
subst 7343 6376 1 7355 7357
+ 0 1240
= 1241 7359
refl 6584
law 7361
subst 7360 199 1 2527 7362
subst 7341 7342 911 7358 7363
subst 7341 911 1 2493 7364
refl 7339
law 7366
subst 7340 6584 1 7365 7367
+ 0 1241
= 1242 7369
refl 6946
law 7371
subst 7370 453 8 3103 7372
subst 7338 7339 3079 7368 7373
subst 7338 3079 8 3081 7374
refl 7336
law 7376
subst 7337 6946 8 7375 7377
+ 0 1242
= 1243 7379
refl 6947
law 7381
subst 7380 51 1 2549 7382
subst 7335 7336 3073 7378 7383
subst 7335 3073 8 3074 7384
subst 7334 6947 8 7385 7382
mp 7078 7333 7386
subst 6943 6948 6719 7077 7387
mp 6920 6942 7388
+ 456 1
+ 475 7390
+ 199 7391
+ 474 7392
+ 51 7393
+ 7104 7394
+ 7103 7393
= 7396 6723
+ 51 1523
+ 7112 7398
= 7399 6732
imp 4874 7400
imp 912 7401
= 4875 8
= 4877 938
imp 7403 7404
imp 912 7405
all 7406
= 4883 217
imp 4882 7408
imp 943 7409
all 7410
all 7411
spec 7136 7393 7137
spec 7412 1 7413
spec 7407 6723 7414
spec 7402 0 7415
mp 912 7416 989
+ 7102 7392
= 7418 6722
+ 51 1522
+ 7145 7420
= 7421 6778
imp 4902 7422
imp 912 7423
= 4903 8
= 4905 938
imp 7425 7426
imp 912 7427
all 7428
= 4911 217
imp 4910 7430
imp 943 7431
all 7432
all 7433
spec 7169 7392 7170
spec 7434 1 7435
spec 7429 6722 7436
spec 7424 8 7437
mp 912 7438 989
+ 7101 7391
= 7440 6721
+ 51 1521
+ 7178 7442
= 7443 6821
imp 4930 7444
imp 912 7445
= 4931 8
= 4933 938
imp 7447 7448
imp 912 7449
all 7450
= 4939 217
imp 4938 7452
imp 943 7453
all 7454
all 7455
spec 7202 7391 7203
spec 7456 1 7457
spec 7451 6721 7458
spec 7446 20 7459
mp 912 7460 989
+ 6715 7390
= 7462 6720
+ 51 1520
+ 7209 7464
= 7465 6861
imp 1741 7466
imp 912 7467
= 1742 8
= 4957 938
imp 7469 7470
imp 912 7471
all 7472
= 4961 217
imp 1751 7474
imp 943 7475
all 7476
all 7477
+ 794 642
= 7479 217
imp 6882 7480
imp 943 7481
all 7482
all 7483
all 7484
spec 982 6715 983
spec 7485 7390 7486
spec 7478 1 7487
spec 7473 6720 7488
spec 7468 96 7489
mp 912 7490 989
spec 1789 111 1809
mp 488 7492 604
mp 609 7493 677
mp 7463 7491 7494
mp 7441 7461 7495
mp 7419 7439 7496
mp 7397 7417 7497
= 111 7394
= 659 7243
imp 2122 7500
imp 2396 7501
spec 2385 7104 2393
spec 7502 7394 7503
mp 7242 7504 7267
= 0 1524
= 1524 0
+ 1 7393
= 2651 5
= 1523 0
+ 1 7392
= 2655 5
= 1522 0
+ 1 7391
= 2659 5
= 1521 0
+ 1 7390
= 2663 5
= 1520 0
= 1520 2
refl 7390
law 7521
subst 7520 456 111 2505 7522
subst 7519 2484 111 2486 7523
refl 7517
law 7525
subst 7518 7390 111 7524 7526
+ 0 1520
= 1521 7528
refl 7391
law 7530
subst 7529 475 1 2516 7531
subst 7516 7517 2466 7527 7532
subst 7516 2466 111 2467 7533
refl 7514
law 7535
subst 7515 7391 111 7534 7536
+ 0 1521
= 1522 7538
refl 7392
law 7540
subst 7539 199 1 2527 7541
subst 7513 7514 2466 7537 7542
subst 7513 2466 111 2467 7543
refl 7511
law 7545
subst 7512 7392 111 7544 7546
+ 0 1522
= 1523 7548
refl 7393
law 7550
subst 7549 474 1 2538 7551
subst 7510 7511 2466 7547 7552
subst 7510 2466 111 2467 7553
refl 7508
law 7555
subst 7509 7393 111 7554 7556
+ 0 1523
= 1524 7558
refl 7394
law 7560
subst 7559 51 1 2549 7561
subst 7507 7508 2466 7557 7562
subst 7507 2466 111 2467 7563
subst 7506 7394 111 7564 7561
mp 7499 7505 7565
subst 2140 7395 6724 7498 7566
subst 2138 2139 6724 7567 2558
mp 6919 7389 7568
subst 6714 6725 6583 6918 7569
mp 6691 6713 7570
= 0 2798
= 2798 0
+ 0 6585
= 3082 11
= 2797 0
+ 1 6584
= 3086 5
refl 7577
law 7579
subst 7578 6584 1 7365 7580
= 2797 7369
refl 6585
law 7583
subst 7582 474 1 2538 7584
subst 7576 7577 911 7581 7585
subst 7576 911 1 2493 7586
refl 7574
law 7588
subst 7575 6585 1 7587 7589
+ 0 2797
= 2798 7591
refl 6586
law 7593
subst 7592 55 0 3327 7594
subst 7573 7574 2 7590 7595
subst 7573 2 0 3305 7596
subst 7572 6586 0 7597 7594
mp 6690 7571 7598
subst 6582 6587 6374 6689 7599
mp 6557 6581 7600
= 0 1851
= 1851 0
+ 1 6378
= 2570 5
= 1850 0
+ 1 6377
= 2574 5
= 1849 0
+ 20 6376
= 2581 97
refl 7610
law 7612
subst 7611 6376 1 7355 7613
= 1849 7359
refl 6377
law 7616
subst 7615 454 20 2767 7617
subst 7609 7610 2743 7614 7618
subst 7609 2743 20 2745 7619
refl 7607
law 7621
subst 7608 6377 20 7620 7622
+ 0 1849
= 1850 7624
refl 6378
law 7626
subst 7625 474 1 2538 7627
subst 7606 7607 2733 7623 7628
subst 7606 2733 20 2734 7629
refl 7604
law 7631
subst 7605 6378 20 7630 7632
+ 0 1850
= 1851 7634
refl 6379
law 7636
subst 7635 51 1 2549 7637
subst 7603 7604 2733 7633 7638
subst 7603 2733 20 2734 7639
subst 7602 6379 20 7640 7637
mp 6556 7601 7641
subst 6371 6380 6369 6555 7642
refl 6355
law 7644
subst 6370 6355 6369 7643 7645
+ 51 6585
+ 6369 7647
+ 6368 6585
= 7649 6368
+ 51 2797
+ 6390 7651
= 7652 6390
imp 5853 7653
imp 609 7654
= 5854 8
= 5856 532
imp 7656 7657
imp 609 7658
all 7659
= 5862 217
imp 5861 7661
imp 628 7662
all 7663
all 7664
+ 542 96
= 7666 8
+ 631 642
= 7668 217
imp 7667 7669
imp 628 7670
all 7671
all 7672
all 7673
spec 658 6368 671
spec 7674 6585 7675
spec 7665 54 7676
spec 7660 6368 7677
spec 7655 0 7678
mp 609 7679 677
+ 6367 6584
= 7681 6367
+ 6440 6633
= 7683 6440
imp 3950 7684
imp 609 7685
= 3951 8
= 5880 532
imp 7687 7688
imp 609 7689
all 7690
= 5884 217
imp 3959 7692
imp 628 7693
all 7694
all 7695
+ 541 96
= 7697 8
+ 701 642
= 7699 217
imp 7698 7700
imp 628 7701
all 7702
all 7703
all 7704
spec 658 6367 671
spec 7705 6584 7706
spec 7696 54 7707
spec 7691 6367 7708
spec 7686 8 7709
mp 609 7710 677
+ 6482 6658
= 7712 6482
imp 3990 7713
imp 609 7714
= 3993 532
imp 6486 7716
imp 609 7717
all 7718
= 3999 217
imp 3998 7720
imp 628 7721
all 7722
all 7723
+ 747 642
= 7725 217
imp 6501 7726
imp 628 7727
all 7728
all 7729
all 7730
spec 658 6366 671
spec 7731 6376 7732
spec 7724 54 7733
spec 7719 6366 7734
spec 7715 20 7735
mp 609 7736 677
mp 6478 7737 6552
mp 7682 7711 7738
mp 7650 7680 7739
= 1 7647
= 6356 6369
= 6292 472
+ 472 0
= 6363 7744
imp 3610 7745
imp 7743 7746
= 6317 8
+ 6317 1
= 7749 11
imp 3610 7750
imp 7748 7751
all 7752
= 6340 8
+ 6340 20
= 7755 11
imp 187 7756
imp 7754 7757
all 7758
all 7759
spec 194 6356 261
spec 7760 1 7761
spec 7753 6369 7762
spec 7747 7647 7763
= 6292 0
+ 54 6300
+ 54 6291
= 7767 0
+ 455 6720
+ 454 7769
+ 453 7770
+ 55 7771
+ 7104 7772
+ 7103 7771
= 7774 6368
+ 481 903
= 7776 471
+ 55 903
+ 7112 7778
= 7779 6390
imp 7777 7780
imp 488 7781
+ 499 916
= 7783 8
+ 55 916
+ 613 7785
= 7786 532
imp 7784 7787
imp 488 7788
all 7789
+ 525 930
= 7791 8
+ 55 930
+ 622 7793
= 7794 217
imp 7792 7795
imp 537 7796
all 7797
all 7798
+ 632 569
= 7800 217
imp 7129 7801
imp 537 7802
all 7803
all 7804
all 7805
spec 585 7103 598
spec 7806 7771 7807
spec 7799 54 7808
spec 7790 6368 7809
spec 7782 0 7810
mp 488 7811 604
+ 7102 7770
= 7813 6367
+ 480 902
= 7815 470
+ 55 902
+ 7145 7817
= 7818 6440
imp 7816 7819
imp 488 7820
+ 498 915
= 7822 8
+ 684 1040
= 7824 532
imp 7823 7825
imp 488 7826
all 7827
+ 524 929
= 7829 8
+ 693 1047
= 7831 217
imp 7830 7832
imp 537 7833
all 7834
all 7835
+ 702 569
= 7837 217
imp 7162 7838
imp 537 7839
all 7840
all 7841
all 7842
spec 585 7102 598
spec 7843 7770 7844
spec 7836 54 7845
spec 7828 6367 7846
spec 7821 8 7847
mp 488 7848 604
+ 7101 7769
= 7850 6366
+ 479 901
= 7852 469
+ 55 901
+ 7178 7854
= 7855 6482
imp 7853 7856
imp 488 7857
+ 497 914
= 7859 8
+ 730 1082
= 7861 532
imp 7860 7862
imp 488 7863
all 7864
+ 523 928
= 7866 8
+ 739 1089
= 7868 217
imp 7867 7869
imp 537 7870
all 7871
all 7872
+ 748 569
= 7874 217
imp 7195 7875
imp 537 7876
all 7877
all 7878
all 7879
spec 585 7101 598
spec 7880 7769 7881
spec 7873 54 7882
spec 7865 6366 7883
spec 7858 20 7884
mp 488 7885 604
+ 55 900
+ 7209 7887
= 7888 6518
imp 6859 7889
imp 488 7890
+ 776 1124
= 7892 532
imp 6867 7893
imp 488 7894
all 7895
+ 785 1131
= 7897 217
imp 6874 7898
imp 537 7899
all 7900
all 7901
spec 7230 6720 7231
spec 7902 54 7903
spec 7896 6365 7904
spec 7891 96 7905
mp 488 7906 604
mp 6857 7907 6914
mp 7851 7886 7908
mp 7814 7849 7909
mp 7775 7812 7910
= 6300 7772
= 6291 0
= 7767 7243
imp 7913 7914
imp 2396 7915
= 6316 0
+ 54 6316
= 7918 11
imp 7917 7919
imp 2380 7920
all 7921
spec 2391 6300 2392
spec 7922 7104 7923
spec 7916 7772 7924
mp 7242 7925 7267
+ 474 7770
+ 55 7927
+ 7928 6947
+ 7927 6946
= 7930 7771
+ 55 1236
+ 7932 6954
= 7933 7778
imp 1315 7934
imp 609 7935
= 1316 8
+ 55 1248
+ 7938 1319
= 7939 532
imp 7937 7940
imp 609 7941
all 7942
+ 55 1263
+ 7944 1327
= 7945 217
imp 1325 7946
imp 628 7947
all 7948
all 7949
+ 1279 96
= 7951 8
+ 55 1279
+ 7953 642
= 7954 217
imp 7952 7955
imp 628 7956
all 7957
all 7958
all 7959
spec 658 7927 671
spec 7960 6946 7961
spec 7950 54 7962
spec 7943 7771 7963
spec 7936 0 7964
mp 609 7965 677
+ 7770 6584
= 7967 7770
+ 51 902
+ 7969 6994
= 7970 7817
imp 1360 7971
imp 488 7972
= 1361 8
= 1365 532
imp 7974 7975
imp 488 7976
all 7977
= 1373 217
imp 1370 7979
imp 537 7980
all 7981
all 7982
+ 946 96
= 7984 8
+ 1380 569
= 7986 217
imp 7985 7987
imp 537 7988
all 7989
all 7990
all 7991
spec 585 7770 598
spec 7992 6584 7993
spec 7983 54 7994
spec 7978 7770 7995
spec 7973 8 7996
mp 488 7997 604
+ 7769 6376
= 7999 7769
+ 7854 6658
= 8001 7854
imp 1403 8002
imp 609 8003
= 1404 8
= 1407 532
imp 8005 8006
imp 609 8007
all 8008
= 1414 217
imp 1412 8010
imp 628 8011
all 8012
all 8013
+ 945 96
= 8015 8
+ 1097 642
= 8017 217
imp 8016 8018
imp 628 8019
all 8020
all 8021
all 8022
spec 658 7769 671
spec 8023 6376 8024
spec 8014 54 8025
spec 8009 7769 8026
spec 8004 20 8027
mp 609 8028 677
+ 6720 6375
= 8030 6720
+ 7887 6519
= 8032 7887
imp 1434 8033
imp 609 8034
= 1435 8
= 1438 532
imp 8036 8037
imp 609 8038
all 8039
= 1445 217
imp 1443 8041
imp 628 8042
all 8043
all 8044
+ 944 96
= 8046 8
+ 1139 642
= 8048 217
imp 8047 8049
imp 628 8050
all 8051
all 8052
all 8053
spec 658 6720 671
spec 8054 6375 8055
spec 8045 54 8056
spec 8040 6720 8057
spec 8035 96 8058
mp 609 8059 677
spec 1468 111 1481
mp 609 8061 677
mp 609 8062 677
mp 8031 8060 8063
mp 8000 8029 8064
mp 7968 7998 8065
mp 7931 7966 8066
= 6299 7928
+ 453 1236
= 6290 8069
+ 8069 0
= 6291 8071
imp 187 8072
imp 8070 8073
= 6315 8
= 6316 11
imp 273 8076
imp 8075 8077
all 8078
= 6338 8
+ 6338 20
= 8081 11
imp 187 8082
imp 8080 8083
all 8084
all 8085
spec 194 6299 261
spec 8086 8 8087
spec 8079 7928 8088
spec 8074 6947 8089
= 6290 0
+ 454 6721
+ 474 8092
+ 55 8093
+ 8094 7108
+ 8093 7107
= 8096 7927
+ 455 4586
+ 199 8098
+ 8099 2144
= 8100 1236
+ 55 8099
+ 8102 7113
= 8103 7932
imp 8101 8104
imp 609 8105
+ 456 4595
+ 475 8107
+ 8108 2152
= 8109 8
+ 55 8108
+ 8111 2213
= 8112 532
imp 8110 8113
imp 609 8114
all 8115
+ 457 4607
+ 476 8117
+ 8118 2164
= 8119 8
+ 55 8118
+ 8121 2220
= 8122 217
imp 8120 8123
imp 628 8124
all 8125
all 8126
+ 489 4620
+ 477 8128
+ 8129 96
= 8130 8
+ 55 8129
+ 8132 642
= 8133 217
imp 8131 8134
imp 628 8135
all 8136
all 8137
all 8138
spec 658 8093 671
spec 8139 7107 8140
spec 8127 54 8141
spec 8116 7927 8142
spec 8106 0 8143
mp 609 8144 677
+ 8092 7106
= 8146 7770
+ 8098 2143
= 8148 902
+ 51 8098
+ 8150 7146
= 8151 7969
imp 8149 8152
imp 912 8153
+ 8107 2151
= 8155 8
+ 51 8107
+ 8157 2255
= 8158 938
imp 8156 8159
imp 912 8160
all 8161
+ 8117 2163
= 8163 8
+ 51 8117
+ 8165 2262
= 8166 217
imp 8164 8167
imp 943 8168
all 8169
all 8170
+ 8128 96
= 8172 8
+ 51 8128
+ 8174 642
= 8175 217
imp 8173 8176
imp 943 8177
all 8178
all 8179
all 8180
spec 982 8092 983
spec 8181 7106 8182
spec 8171 1 8183
spec 8162 7770 8184
spec 8154 8 8185
mp 912 8186 989
+ 6721 7105
= 8188 7769
+ 4586 2142
= 8190 901
+ 55 4586
+ 8192 7179
= 8193 7854
imp 8191 8194
imp 609 8195
+ 4595 2150
= 8197 8
+ 55 4595
+ 8199 2297
= 8200 532
imp 8198 8201
imp 609 8202
all 8203
+ 4607 2162
= 8205 8
+ 55 4607
+ 8207 2304
= 8208 217
imp 8206 8209
imp 628 8210
all 8211
all 8212
+ 4620 96
= 8214 8
+ 55 4620
+ 8216 642
= 8217 217
imp 8215 8218
imp 628 8219
all 8220
all 8221
all 8222
spec 658 6721 671
spec 8223 7105 8224
spec 8213 54 8225
spec 8204 7769 8226
spec 8196 20 8227
mp 609 8228 677
+ 6861 7210
= 8230 7887
imp 1434 8231
imp 488 8232
+ 4780 2335
= 8234 532
imp 8036 8235
imp 488 8236
all 8237
+ 4785 2340
= 8239 217
imp 1443 8240
imp 537 8241
all 8242
all 8243
+ 4791 569
= 8245 217
imp 8047 8246
imp 537 8247
all 8248
all 8249
all 8250
spec 585 6720 598
spec 8251 6375 8252
spec 8244 54 8253
spec 8238 6720 8254
spec 8233 96 8255
mp 488 8256 604
mp 8031 8257 8063
mp 8189 8229 8258
mp 8147 8187 8259
mp 8097 8145 8260
= 6298 8094
+ 453 8099
= 6289 8263
+ 8263 0
= 6290 8265
imp 285 8266
imp 8264 8267
= 6314 8
= 6315 11
imp 2122 8270
imp 8269 8271
all 8272
= 6337 8
+ 6337 20
= 8275 11
imp 187 8276
imp 8274 8277
all 8278
all 8279
spec 194 6298 261
spec 8280 96 8281
spec 8273 8094 8282
spec 8268 7108 8283
= 6289 0
+ 454 7101
+ 474 8286
+ 55 8287
+ 7394 8288
+ 7393 8287
= 8290 8093
+ 455 479
+ 199 8292
+ 1523 8293
= 8294 8099
+ 55 8293
+ 7398 8296
= 8297 8102
imp 8295 8298
imp 488 8299
+ 456 497
+ 475 8301
+ 1536 8302
= 8303 8
+ 55 8302
+ 1610 8305
= 8306 532
imp 8304 8307
imp 488 8308
all 8309
+ 457 523
+ 476 8311
+ 1553 8312
= 8313 8
+ 55 8312
+ 1618 8315
= 8316 217
imp 8314 8317
imp 537 8318
all 8319
all 8320
+ 1571 96
= 8322 8
+ 1627 569
= 8324 217
imp 8323 8325
imp 537 8326
all 8327
all 8328
all 8329
spec 585 7393 598
spec 8330 8287 8331
spec 8321 54 8332
spec 8310 8093 8333
spec 8300 0 8334
mp 488 8335 604
+ 7392 8286
= 8337 8092
+ 1522 8292
= 8339 8098
+ 51 8292
+ 7420 8341
= 8342 8150
imp 8340 8343
imp 912 8344
+ 1535 8301
= 8346 8
+ 51 8301
+ 1655 8348
= 8349 938
imp 8347 8350
imp 912 8351
all 8352
+ 1552 8311
= 8354 8
+ 51 8311
+ 1663 8356
= 8357 217
imp 8355 8358
imp 943 8359
all 8360
all 8361
+ 1570 96
= 8363 8
+ 1672 642
= 8365 217
imp 8364 8366
imp 943 8367
all 8368
all 8369
all 8370
spec 982 7392 983
spec 8371 8286 8372
spec 8362 1 8373
spec 8353 8092 8374
spec 8345 8 8375
mp 912 8376 989
+ 7391 7101
= 8378 6721
+ 1521 479
= 8380 4586
+ 55 479
+ 7442 8382
= 8383 8192
imp 8381 8384
imp 488 8385
+ 1534 497
= 8387 8
+ 55 497
+ 1700 8389
= 8390 532
imp 8388 8391
imp 488 8392
all 8393
+ 1551 523
= 8395 8
+ 55 523
+ 1708 8397
= 8398 217
imp 8396 8399
imp 537 8400
all 8401
all 8402
+ 1569 96
= 8404 8
+ 1717 569
= 8406 217
imp 8405 8407
imp 537 8408
all 8409
all 8410
all 8411
spec 585 7391 598
spec 8412 7101 8413
spec 8403 54 8414
spec 8394 6721 8415
spec 8386 20 8416
mp 488 8417 604
+ 7390 6715
= 8419 6720
+ 1520 478
= 8421 900
+ 7464 7209
= 8423 6861
imp 8422 8424
imp 912 8425
+ 1533 496
= 8427 8
+ 1745 776
= 8429 938
imp 8428 8430
imp 912 8431
all 8432
+ 1550 522
= 8434 8
+ 1753 785
= 8436 217
imp 8435 8437
imp 943 8438
all 8439
all 8440
+ 1568 96
= 8442 8
+ 1762 642
= 8444 217
imp 8443 8445
imp 943 8446
all 8447
all 8448
all 8449
spec 982 7390 983
spec 8450 6715 8451
spec 8441 1 8452
spec 8433 6720 8453
spec 8426 96 8454
mp 912 8455 989
+ 1785 820
= 8457 1164
imp 488 8458
imp 609 8459
= 8457 532
imp 3020 8461
imp 609 8462
all 8463
= 8457 217
imp 3020 8465
imp 628 8466
all 8467
all 8468
+ 1785 642
= 8470 217
imp 3030 8471
imp 628 8472
all 8473
all 8474
all 8475
spec 658 1 671
spec 8476 54 8477
spec 8469 54 8478
spec 8464 54 8479
spec 8460 111 8480
mp 609 8481 677
mp 488 8482 604
mp 8420 8456 8483
mp 8379 8418 8484
mp 8338 8377 8485
mp 8291 8336 8486
= 131 8288
= 207 1524
= 6263 0
+ 1524 0
= 6289 8491
imp 8490 8492
imp 8489 8493
= 206 8
= 6314 11
imp 6943 8496
imp 8495 8497
all 8498
= 228 8
+ 228 20
= 8501 11
imp 187 8502
imp 8500 8503
all 8504
all 8505
spec 194 111 261
spec 8506 131 8507
spec 8499 7394 8508
spec 8494 8288 8509
mp 7499 8510 7565
+ 51 8287
+ 8512 6586
+ 8287 6585
= 8514 8287
+ 8293 2797
= 8516 8293
+ 51 8293
+ 8518 6593
= 8519 8296
imp 8517 8520
imp 488 8521
+ 8302 2803
= 8523 8
+ 51 8302
+ 8525 2858
= 8526 532
imp 8524 8527
imp 488 8528
all 8529
+ 8312 2812
= 8531 8
+ 51 8312
+ 8533 2865
= 8534 217
imp 8532 8535
imp 537 8536
all 8537
all 8538
+ 489 546
+ 477 8540
+ 8541 96
= 8542 8
+ 51 8541
+ 8544 569
= 8545 217
imp 8543 8546
imp 537 8547
all 8548
all 8549
all 8550
spec 585 8287 598
spec 8551 6585 8552
spec 8539 54 8553
spec 8530 8287 8554
spec 8522 0 8555
mp 488 8556 604
+ 8286 6584
= 8558 8286
+ 8292 1241
= 8560 8292
+ 8341 6633
= 8562 8341
imp 8561 8563
imp 912 8564
+ 8301 1252
= 8566 8
+ 8348 2900
= 8568 938
imp 8567 8569
imp 912 8570
all 8571
+ 8311 1267
= 8573 8
+ 8356 2907
= 8575 217
imp 8574 8576
imp 943 8577
all 8578
all 8579
+ 8540 96
= 8581 8
+ 51 8540
+ 8583 642
= 8584 217
imp 8582 8585
imp 943 8586
all 8587
all 8588
all 8589
spec 982 8286 983
spec 8590 6584 8591
spec 8580 1 8592
spec 8572 8286 8593
spec 8565 8 8594
mp 912 8595 989
+ 7101 6376
= 8597 7101
+ 8382 6658
= 8599 8382
imp 3233 8600
imp 609 8601
= 3234 8
+ 8389 1406
= 8604 532
imp 8603 8605
imp 609 8606
all 8607
+ 8397 1413
= 8609 217
imp 3241 8610
imp 628 8611
all 8612
all 8613
+ 55 546
+ 8615 642
= 8616 217
imp 7195 8617
imp 628 8618
all 8619
all 8620
all 8621
spec 658 7101 671
spec 8622 6376 8623
spec 8614 54 8624
spec 8608 7101 8625
spec 8602 20 8626
mp 609 8627 677
+ 7209 6519
= 8629 7209
imp 2054 8630
imp 912 8631
= 3260 938
imp 7056 8633
imp 912 8634
all 8635
= 3264 217
imp 2062 8637
imp 943 8638
all 8639
all 8640
spec 7485 6375 7486
spec 8641 1 8642
spec 8636 6715 8643
spec 8632 96 8644
mp 912 8645 989
mp 7051 8646 7073
mp 8598 8628 8647
mp 8559 8596 8648
mp 8515 8557 8649
= 130 8512
+ 474 8293
= 394 8652
+ 8652 0
= 6263 8654
imp 88 8655
imp 8653 8656
+ 244 20
= 8658 11
imp 187 8659
imp 7085 8660
all 8661
all 8662
spec 194 130 261
spec 8663 0 8664
spec 5088 8512 8665
spec 8657 6586 8666
+ 7104 6379
+ 7103 6378
= 8669 8287
+ 481 1850
= 8671 8293
+ 7112 6388
= 8673 8518
imp 8672 8674
imp 912 8675
+ 499 1860
= 8677 8
+ 613 1925
= 8679 938
imp 8678 8680
imp 912 8681
all 8682
+ 525 1874
= 8684 8
+ 622 1933
= 8686 217
imp 8685 8687
imp 943 8688
all 8689
all 8690
spec 7136 6378 7137
spec 8691 1 8692
spec 8683 8287 8693
spec 8676 0 8694
mp 912 8695 989
+ 7102 6377
= 8697 8286
+ 480 1849
= 8699 8292
+ 7145 6438
= 8701 8341
imp 8700 8702
imp 912 8703
+ 498 1859
= 8705 8
+ 684 1970
= 8707 938
imp 8706 8708
imp 912 8709
all 8710
+ 524 1873
= 8712 8
+ 693 1978
= 8714 217
imp 8713 8715
imp 943 8716
all 8717
all 8718
spec 7169 6377 7170
spec 8719 1 8720
spec 8711 8286 8721
spec 8704 8 8722
mp 912 8723 989
+ 7178 6480
= 8725 8382
imp 3233 8726
imp 488 8727
+ 730 2015
= 8729 532
imp 8603 8730
imp 488 8731
all 8732
+ 739 2023
= 8734 217
imp 3241 8735
imp 537 8736
all 8737
all 8738
spec 7880 6376 7881
spec 8739 54 8740
spec 8733 7101 8741
spec 8728 20 8742
mp 488 8743 604
mp 8598 8744 8647
mp 8698 8724 8745
mp 8670 8696 8746
= 1179 7243
imp 273 8748
imp 2396 8749
spec 5768 7104 5769
spec 8750 6379 8751
mp 7242 8752 7267
mp 6556 8753 7641
subst 5681 8668 8512 8747 8754
subst 5668 2386 8512 8755 5775
mp 8651 8667 8756
mp 6690 8757 7598
subst 8490 8513 8288 8650 8758
mp 8488 8511 8759
subst 8285 8289 8094 8487 8760
mp 8262 8284 8761
mp 7241 8762 7328
subst 8091 8095 7928 8261 8763
mp 8068 8090 8764
mp 7078 8765 7386
subst 7913 7929 7772 8067 8766
mp 7912 7926 8767
subst 7768 7773 6369 7911 8768
spec 197 6300 261
subst 7765 7766 6369 8769 8770
mp 7742 7764 8771
= 1 6585
spec 5182 6585 5183
= 1 6584
spec 5187 6584 5188
= 1 6376
spec 5192 6376 5193
= 1 6375
spec 5197 6375 5198
spec 5202 1 5203
mp 5205 8781 5211
mp 8779 8780 8782
mp 8777 8778 8783
mp 8775 8776 8784
mp 8773 8774 8785
mp 7741 8772 8786
subst 6364 7648 6369 7740 8787
subst 6364 6369 6355 7646 8788
mp 6361 6362 8789
intro 8790
mp 6313 6359 8791
+ 6303 0
= 8793 6290
imp 8794 83
all 8795
imp 8796 83
+ 6320 0
= 8798 6315
imp 8799 83
all 8800
imp 8801 83
+ 6315 8
= 6326 8803
imp 8804 83
all 8805
imp 8806 83
imp 348 8807
imp 8802 8808
+ 6570 0
= 8810 6338
imp 8811 83
all 8812
imp 8813 83
+ 6572 0
+ 6338 8
= 8815 8816
imp 8817 83
all 8818
imp 8819 83
imp 92 8820
imp 8814 8821
all 8822
+ 278 268
+ 8824 111
+ 8825 0
= 8826 96
imp 8827 83
all 8828
imp 8829 83
+ 8825 20
+ 8831 0
= 8832 119
imp 8833 83
all 8834
imp 8835 83
imp 92 8836
imp 8830 8837
all 8838
all 8839
spec 128 6354 261
spec 8840 6299 8841
spec 8823 20 8842
spec 8809 8 8843
+ 6302 0
= 8845 6289
imp 8846 83
all 8847
imp 8848 83
+ 6319 0
= 8850 6314
imp 8851 83
all 8852
imp 8853 83
+ 6314 8
= 8798 8855
imp 8856 83
all 8857
imp 8858 83
imp 92 8859
imp 8854 8860
+ 6569 0
= 8862 6337
imp 8863 83
all 8864
imp 8865 83
+ 6704 0
+ 6337 8
= 8867 8868
imp 8869 83
all 8870
imp 8871 83
imp 92 8872
imp 8866 8873
all 8874
+ 8824 0
= 8876 96
imp 8877 83
all 8878
imp 8879 83
+ 8824 20
+ 8881 0
= 8882 119
imp 8883 83
all 8884
imp 8885 83
imp 92 8886
imp 8880 8887
all 8888
all 8889
spec 128 6353 261
spec 8890 6298 8891
spec 8875 0 8892
spec 8861 96 8893
= 245 6263
imp 8895 83
all 8896
imp 8897 83
+ 5084 0
= 8899 207
imp 8900 83
all 8901
imp 8902 83
+ 263 0
= 8904 206
imp 8905 83
all 8906
imp 8907 83
= 6097 8
imp 8909 83
all 8910
imp 8911 83
+ 206 8
= 8850 8913
imp 8914 83
all 8915
imp 8916 83
imp 8912 8917
imp 8908 8918
+ 266 0
= 8920 228
imp 8921 83
all 8922
imp 8923 83
+ 6933 0
+ 228 8
= 8925 8926
imp 8927 83
all 8928
imp 8929 83
imp 92 8930
imp 8924 8931
all 8932
+ 278 0
= 8934 96
imp 8935 83
all 8936
imp 8937 83
+ 278 20
+ 8939 0
= 8940 119
imp 8941 83
all 8942
imp 8943 83
imp 92 8944
imp 8938 8945
all 8946
all 8947
spec 128 6263 261
spec 8948 111 8949
spec 8933 317 8950
spec 8919 131 8951
= 8904 8
imp 8953 83
all 8954
imp 8955 83
imp 6943 8956
spec 94 6263 261
spec 8957 111 8958
mp 6272 8959 261
mp 8903 8952 8960
= 317 131
imp 2138 8912
spec 94 317 261
spec 8963 131 8964
= 0 6263
refl 131
law 8967
subst 8966 131 317 261 8968
mp 8962 8965 8969
mp 8898 8961 8970
mp 8849 8894 8971
mp 352 8972 261
mp 8797 8844 8973
mp 101 8974 261
mp 6309 8792 8975
mp 6297 6301 8976
intro 8977
mp 6280 6288 8978
intro 8979
intro 8980
intro 8981
gen 8982
gen 8983
gen 8984
gen 8985
gen 8986
spec 6279 228 8987
spec 6271 206 8988
spec 6262 207 8989
spec 6246 111 8990
spec 6233 96 8991
mp 6220 8992 261
mp 264 8993 261
mp 241 8994 261
mp 249 261 8995
mp 251 6219 8996
intro 8997
mp 241 261 261
mp 242 8998 8999
intro 9000
= 6118 8
imp 9002 83
all 9003
imp 9004 83
imp 9005 83
imp 9006 6226
spec 184 206 261
spec 9007 96 9008
mp 260 9009 261
mp 241 9001 9010
mp 187 261 9011
intro 9012
= 405 111
imp 296 273
imp 9014 9015
imp 270 9016
imp 269 9017
= 886 207
= 8 228
imp 9020 285
imp 9019 9021
imp 282 9022
imp 281 9023
all 9024
= 8 267
imp 9026 187
imp 272 9027
imp 295 9028
imp 294 9029
all 9030
all 9031
= 8 279
imp 9033 187
imp 236 9034
imp 308 9035
imp 307 9036
all 9037
all 9038
all 9039
= 8 111
imp 9041 187
imp 236 9042
imp 322 9043
imp 321 9044
all 9045
all 9046
all 9047
all 9048
imp 333 9043
imp 332 9050
all 9051
all 9052
all 9053
all 9054
all 9055
+ 381 405
+ 9057 20
+ 9058 9
+ 9059 0
= 9060 368
imp 9061 83
all 9062
imp 9063 83
= 370 9059
imp 9065 83
all 9066
imp 9067 83
+ 403 886
+ 9069 96
+ 9070 130
= 401 9071
imp 9072 83
all 9073
imp 9074 83
+ 9071 0
= 9076 8
imp 9077 83
all 9078
imp 9079 83
imp 9080 420
imp 9075 9081
+ 440 235
+ 9083 8
+ 9084 147
spec 439 9085 445
spec 9082 378 9086
= 448 9085
spec 9066 1 261
= 0 9059
= 9059 0
= 9084 473
= 9058 870
= 9059 873
imp 872 9094
imp 9093 9095
= 9070 8
= 9071 11
imp 878 9098
imp 9097 9099
all 9100
+ 884 5258
+ 9102 111
= 9103 8
+ 9103 20
= 9105 11
imp 187 9106
imp 9104 9107
all 9108
all 9109
spec 194 9084 261
spec 9110 147 9111
spec 9101 473 9112
spec 9096 483 9113
= 9058 0
+ 474 471
+ 51 9116
+ 9117 2799
+ 9116 2798
= 9119 472
+ 199 493
+ 9121 2804
= 9122 494
+ 51 9121
+ 9124 2807
= 9125 508
imp 9123 9126
imp 912 9127
+ 475 519
+ 9129 2813
= 9130 8
+ 51 9129
+ 9132 2816
= 9133 938
imp 9131 9134
imp 912 9135
all 9136
+ 476 542
+ 9138 2823
= 9139 8
+ 51 9138
+ 9141 2826
= 9142 217
imp 9140 9143
imp 943 9144
all 9145
all 9146
+ 477 564
+ 9148 96
= 9149 8
+ 51 9148
+ 9151 642
= 9152 217
imp 9150 9153
imp 943 9154
all 9155
all 9156
all 9157
spec 982 9116 983
spec 9158 2798 9159
spec 9147 1 9160
spec 9137 472 9161
spec 9128 0 9162
mp 912 9163 989
+ 51 493
+ 9165 2858
= 9166 612
imp 5855 9167
imp 488 9168
+ 51 519
+ 9170 2865
= 9171 532
imp 5861 9172
imp 488 9173
all 9174
+ 51 542
+ 9176 2873
= 9177 217
imp 5868 9178
imp 537 9179
all 9180
all 9181
+ 51 564
+ 9183 569
= 9184 217
imp 640 9185
imp 537 9186
all 9187
all 9188
all 9189
spec 585 471 598
spec 9190 2797 9191
spec 9182 54 9192
spec 9175 471 9193
spec 9169 8 9194
mp 488 9195 604
mp 5853 9196 5900
mp 9120 9164 9197
= 9083 9117
+ 474 9121
= 9057 9200
+ 9200 0
= 9058 9202
imp 187 9203
imp 9201 9204
= 9069 8
= 9070 11
imp 273 9207
imp 9206 9208
all 9209
= 9102 8
+ 9102 20
= 9212 11
imp 187 9213
imp 9211 9214
all 9215
all 9216
spec 194 9083 261
spec 9217 8 9218
spec 9210 9117 9219
spec 9205 2799 9220
= 9057 0
+ 1238 5571
+ 1237 5570
= 9224 9116
+ 1249 5576
= 9226 9121
+ 1257 5579
= 9228 9124
imp 9227 9229
imp 912 9230
+ 1264 5585
= 9232 8
+ 1272 5588
= 9234 938
imp 9233 9235
imp 912 9236
all 9237
+ 1280 5595
= 9239 8
+ 1288 5598
= 9241 217
imp 9240 9242
imp 943 9243
all 9244
all 9245
spec 1307 5570 1308
spec 9246 1 9247
spec 9238 9116 9248
spec 9231 0 9249
mp 912 9250 989
+ 1236 5569
= 9252 471
+ 1248 5575
= 9254 493
+ 1318 5614
= 9256 9165
imp 9255 9257
imp 912 9258
+ 1263 5584
= 9260 8
+ 1326 5621
= 9262 938
imp 9261 9263
imp 912 9264
all 9265
+ 1279 5594
= 9267 8
+ 1335 5629
= 9269 217
imp 9268 9270
imp 943 9271
all 9272
all 9273
spec 1352 5569 1353
spec 9274 1 9275
spec 9266 471 9276
spec 9259 8 9277
mp 912 9278 989
+ 1363 5641
= 9280 683
imp 1039 9281
imp 488 9282
+ 1371 5646
= 9284 532
imp 1046 9285
imp 488 9286
all 9287
+ 1380 5652
= 9289 217
imp 1054 9290
imp 537 9291
all 9292
all 9293
spec 1395 480 1396
spec 9294 54 9295
spec 9288 470 9296
spec 9283 20 9297
mp 488 9298 604
mp 1037 9299 1205
mp 9253 9279 9300
mp 9225 9251 9301
= 235 5571
= 9057 1494
imp 1219 9304
imp 1493 9305
= 886 0
= 9069 11
imp 9307 9308
imp 1498 9309
all 9310
spec 1509 235 1510
spec 9311 1238 9312
spec 9306 5571 9313
mp 1491 9314 2728
+ 1244 2141
+ 1243 482
= 9317 5570
+ 1254 500
= 9319 5576
+ 1258 2156
= 9321 5579
imp 9320 9322
imp 912 9323
+ 1269 526
= 9325 8
+ 1273 2168
= 9327 938
imp 9326 9328
imp 912 9329
all 9330
+ 1285 549
= 9332 8
+ 1289 2181
= 9334 217
imp 9333 9335
imp 943 9336
all 9337
all 9338
+ 489 2835
+ 477 9340
+ 9341 96
= 9342 8
+ 51 9341
+ 9344 642
= 9345 217
imp 9343 9346
imp 943 9347
all 9348
all 9349
all 9350
spec 982 1243 983
spec 9351 482 9352
spec 9339 1 9353
spec 9331 5570 9354
spec 9324 0 9355
mp 912 9356 989
+ 1242 481
= 9358 5569
+ 1253 499
= 9360 5575
+ 1319 613
= 9362 5614
imp 9361 9363
imp 912 9364
+ 1268 525
= 9366 8
+ 1327 622
= 9368 938
imp 9367 9369
imp 912 9370
all 9371
+ 1284 548
= 9373 8
+ 1336 632
= 9375 217
imp 9374 9376
imp 943 9377
all 9378
all 9379
+ 9340 96
= 9381 8
+ 51 9340
+ 9383 642
= 9384 217
imp 9382 9385
imp 943 9386
all 9387
all 9388
all 9389
spec 982 1242 983
spec 9390 481 9391
spec 9380 1 9392
spec 9372 5569 9393
spec 9365 8 9394
mp 912 9395 989
+ 1364 684
= 9397 5641
imp 2899 9398
imp 609 9399
+ 1372 693
= 9401 532
imp 2906 9402
imp 609 9403
all 9404
+ 1381 702
= 9406 217
imp 2914 9407
imp 628 9408
all 9409
all 9410
+ 55 2835
+ 9412 642
= 9413 217
imp 2923 9414
imp 628 9415
all 9416
all 9417
all 9418
spec 658 1241 671
spec 9419 480 9420
spec 9411 54 9421
spec 9405 480 9422
spec 9400 20 9423
mp 609 9424 677
mp 2897 9425 3046
mp 9359 9396 9426
mp 9318 9357 9427
= 96 2730
+ 2730 0
= 405 9430
imp 2397 9431
imp 9429 9432
= 886 11
imp 2397 9434
imp 3061 9435
all 9436
= 207 8
+ 207 20
= 9439 11
imp 187 9440
imp 9438 9441
all 9442
all 9443
spec 194 20 261
spec 9444 54 9445
spec 9437 1244 9446
spec 9433 2141 9447
mp 1490 9448 2793
mp 2373 9449 2461
subst 1219 9316 5571 9428 9450
mp 9303 9315 9451
subst 9222 9223 9117 9302 9452
mp 9199 9221 9453
mp 3050 9454 3119
subst 9115 9118 473 9198 9455
mp 9092 9114 9456
mp 868 9457 3337
subst 9091 484 465 867 9458
refl 9085
law 9460
subst 9090 9085 465 9459 9461
subst 452 465 9085 9462 5219
mp 9088 9089 9463
intro 9464
mp 9068 9087 9465
+ 9058 0
= 9467 367
imp 9468 83
all 9469
imp 9470 83
+ 9070 0
= 9472 398
imp 9473 83
all 9474
imp 9475 83
= 9076 5234
imp 9477 83
all 9478
imp 9479 83
imp 166 9480
imp 9476 9481
+ 9103 0
= 9483 425
imp 9484 83
all 9485
imp 9486 83
+ 9105 0
= 9488 5247
imp 9489 83
all 9490
imp 9491 83
imp 92 9492
imp 9487 9493
all 9494
+ 206 54
+ 5256 9496
+ 9497 207
+ 9498 0
= 9499 96
imp 9500 83
all 9501
imp 9502 83
+ 9498 20
+ 9504 0
= 9505 119
imp 9506 83
all 9507
imp 9508 83
imp 92 9509
imp 9503 9510
all 9511
all 9512
spec 128 9084 261
spec 9513 377 9514
spec 9495 147 9515
spec 9482 20 9516
= 28 207
imp 9518 83
all 9519
imp 9520 83
+ 9057 0
= 9522 366
imp 9523 83
all 9524
imp 9525 83
+ 9069 0
= 9527 397
imp 9528 83
all 9529
imp 9530 83
= 9472 5299
imp 9532 83
all 9533
imp 9534 83
imp 105 9535
imp 9531 9536
+ 9102 0
= 9538 424
imp 9539 83
all 9540
imp 9541 83
+ 9212 0
= 9543 5312
imp 9544 83
all 9545
imp 9546 83
imp 92 9547
imp 9542 9548
all 9549
+ 9497 0
= 9551 96
imp 9552 83
all 9553
imp 9554 83
+ 9497 20
+ 9556 0
= 9557 119
imp 9558 83
all 9559
imp 9560 83
imp 92 9561
imp 9555 9562
all 9563
all 9564
spec 128 9083 261
spec 9565 376 9566
spec 9550 8 9567
spec 9537 111 9568
= 5294 111
imp 9570 83
all 9571
imp 9572 83
+ 886 0
= 9574 8
imp 9575 83
all 9576
imp 9577 83
= 9527 5353
imp 9579 83
all 9580
imp 9581 83
imp 9578 9582
imp 5352 9583
spec 5373 235 5390
spec 9584 96 9585
mp 5347 9586 5470
imp 1219 9578
spec 94 235 261
spec 9588 96 9589
mp 236 9590 261
mp 9573 9587 9591
mp 9526 9569 9592
imp 187 105
spec 94 8 261
spec 9594 111 9595
mp 9041 9596 261
mp 9521 9593 9597
mp 9471 9517 9598
mp 360 9599 261
mp 9064 9466 9600
mp 374 379 9601
intro 9602
mp 361 363 9603
mp 105 356 9604
+ 9058 8
s 9606
+ 9607 0
= 9608 9606
imp 9609 83
all 9610
imp 9611 83
+ 9084 0
spec 143 9613 261
= 5515 9606
imp 9615 83
all 9616
imp 9617 83
= 9608 5514
imp 9619 83
all 9620
imp 9621 83
+ 9070 20
s 9623
+ 9624 0
= 9625 5527
imp 9626 83
all 9627
imp 9628 83
= 9625 8
imp 9630 83
all 9631
imp 9632 83
imp 5536 9633
imp 9629 9634
+ 9103 96
s 9636
+ 9637 0
= 9638 20
imp 9639 83
all 9640
imp 9641 83
= 9638 8
imp 9643 83
all 9644
imp 9645 83
imp 92 9646
imp 9642 9647
all 9648
s 9613
spec 109 9650 261
spec 9649 5557 9651
spec 9635 9613 9652
+ 9650 1
= 9654 5557
spec 9620 1 261
+ 9607 1
= 9657 0
= 9650 465
= 9607 3608
= 9657 3611
imp 3610 9661
imp 9660 9662
= 9624 8
+ 9624 1
= 9665 11
imp 3610 9666
imp 9664 9667
all 9668
= 9637 8
+ 9637 20
= 9671 11
imp 187 9672
imp 9670 9673
all 9674
all 9675
spec 194 9650 261
spec 9676 1 9677
spec 9669 465 9678
spec 9663 3343 9679
= 9607 0
+ 54 9613
+ 54 9606
= 9683 0
= 9613 3636
= 9606 0
= 9683 2376
imp 9686 9687
imp 2375 9688
= 9623 0
+ 54 9623
= 9691 11
imp 9690 9692
imp 2380 9693
all 9694
spec 2391 9613 2392
spec 9695 2141 9696
spec 9689 3636 9697
mp 2373 9698 2461
= 9606 873
imp 88 9700
imp 9093 9701
= 9623 11
imp 187 9703
imp 9097 9704
all 9705
spec 9110 0 9111
spec 9706 473 9707
spec 9702 3129 9708
mp 9092 9709 9456
mp 3293 9710 3333
subst 9686 5823 3636 5902 9711
mp 9685 9699 9712
subst 9684 3637 465 3837 9713
spec 197 9613 261
subst 9681 9682 465 9714 9715
mp 9659 9680 9716
mp 3606 9717 5217
subst 9658 3344 465 3605 9718
subst 9658 465 5557 5781 9719
mp 9655 9656 9720
intro 9721
mp 9622 9653 9722
= 5927 9058
imp 9724 83
all 9725
imp 9726 83
= 5932 9070
imp 9728 83
all 9729
imp 9730 83
+ 9070 8
= 5532 9732
imp 9733 83
all 9734
imp 9735 83
imp 5500 9736
imp 9731 9737
= 5944 9103
imp 9739 83
all 9740
imp 9741 83
+ 9103 8
= 5949 9743
imp 9744 83
all 9745
imp 9746 83
imp 92 9747
imp 9742 9748
all 9749
spec 5975 9084 5976
spec 9750 130 9751
spec 9738 0 9752
= 2489 20
imp 9754 83
all 9755
imp 9756 83
= 5984 9057
imp 9758 83
all 9759
imp 9760 83
= 5989 9069
imp 9762 83
all 9763
imp 9764 83
+ 9069 8
= 5932 9766
imp 9767 83
all 9768
imp 9769 83
imp 5997 9770
imp 9765 9771
= 6005 9102
imp 9773 83
all 9774
imp 9775 83
+ 9102 8
= 6010 9777
imp 9778 83
all 9779
imp 9780 83
imp 92 9781
imp 9776 9782
all 9783
spec 6033 9083 6034
spec 9784 111 9785
spec 9772 8 9786
= 112 405
imp 9788 83
all 9789
imp 9790 83
spec 6058 235 6090
mp 6042 9792 6169
= 96 235
spec 6172 235 6173
= 0 405
refl 235
law 9797
subst 9796 235 96 261 9798
mp 9794 9795 9799
mp 9791 9793 9800
mp 9761 9787 9801
spec 6183 8 6184
= 0 20
refl 8
law 9805
subst 9804 8 111 261 9806
mp 3061 9803 9807
mp 9757 9802 9808
mp 9727 9753 9809
mp 5494 9810 261
mp 9618 9723 9811
mp 9612 9614 9812
intro 9813
mp 5495 5504 9814
mp 344 9605 9815
intro 9816
intro 9817
intro 9818
intro 9819
gen 9820
gen 9821
gen 9822
gen 9823
gen 9824
gen 9825
spec 9056 228 9826
spec 9049 207 9827
spec 9040 96 9828
spec 9032 20 9829
spec 9025 8 9830
spec 9018 0 9831
mp 264 9832 261
mp 262 9833 261
mp 236 9834 261
mp 258 9835 261
intro 9836
= 5407 206
imp 9838 83
all 9839
imp 9840 83
imp 9005 9841
imp 6222 9842
imp 6221 9843
= 6132 8
imp 9845 83
all 9846
imp 9847 83
+ 267 0
= 9849 20
imp 9850 83
all 9851
imp 9852 83
imp 9848 9853
imp 6235 9854
imp 6234 9855
all 9856
+ 293 0
= 9858 8
imp 9859 83
all 9860
imp 9861 83
imp 9862 101
imp 6249 9863
imp 6248 9864
all 9865
all 9866
imp 5500 101
imp 6265 9868
imp 6264 9869
all 9870
all 9871
all 9872
imp 6273 9868
imp 6272 9874
all 9875
all 9876
all 9877
all 9878
imp 6257 83
imp 5495 344
spec 184 8 261
spec 9881 20 9882
s 6304
+ 9884 0
= 9885 6304
imp 9886 83
all 9887
imp 9888 83
spec 143 6355 261
+ 6289 317
+ 9891 130
+ 9892 0
= 9893 6304
imp 9894 83
all 9895
imp 9896 83
= 9885 9892
imp 9898 83
all 9899
imp 9900 83
s 6321
+ 9902 0
+ 6314 244
+ 9904 394
= 9903 9905
imp 9906 83
all 9907
imp 9908 83
+ 9905 0
= 9910 8
imp 9911 83
all 9912
imp 9913 83
= 9903 8
imp 9915 83
all 9916
imp 9917 83
imp 9914 9918
imp 9909 9919
+ 6570 207
s 9921
+ 9922 0
= 9923 20
imp 9924 83
all 9925
imp 9926 83
= 9923 8
imp 9928 83
all 9929
imp 9930 83
imp 92 9931
imp 9927 9932
all 9933
+ 6298 394
+ 9935 9
s 6355
spec 109 9937 261
spec 9934 9936 9938
spec 9920 6355 9939
+ 9937 1
= 9941 9936
spec 9899 1 261
+ 9884 1
= 9944 0
+ 456 459
+ 455 9946
+ 454 9947
+ 453 9948
+ 55 9949
= 0 9892
= 9892 0
+ 474 6367
+ 55 9953
+ 453 7102
+ 51 9955
+ 9954 9956
+ 9953 9955
= 9958 9949
+ 55 3853
+ 51 5569
+ 9960 9961
+ 55 463
= 9962 9963
imp 5611 9964
imp 609 9965
= 5612 8
= 5615 532
imp 9967 9968
imp 609 9969
all 9970
= 5622 217
imp 5620 9972
imp 628 9973
all 9974
all 9975
+ 3878 96
= 9977 8
+ 3926 642
= 9979 217
imp 9978 9980
imp 628 9981
all 9982
all 9983
all 9984
spec 658 9953 671
spec 9985 9955 9986
spec 9976 54 9987
spec 9971 9949 9988
spec 9966 0 9989
mp 609 9990 677
+ 6367 7102
= 9992 9948
+ 51 470
+ 55 480
+ 9994 9995
+ 55 462
= 9996 9997
imp 680 9998
imp 488 9999
= 681 8
= 5642 532
imp 10001 10002
imp 488 10003
all 10004
= 5647 217
imp 691 10006
imp 537 10007
all 10008
all 10009
+ 3968 569
= 10011 217
imp 7698 10012
imp 537 10013
all 10014
all 10015
all 10016
spec 585 6367 598
spec 10017 7102 10018
spec 10010 54 10019
spec 10005 9948 10020
spec 10000 8 10021
mp 488 10022 604
+ 6366 7101
= 10024 9947
+ 6482 7178
+ 55 461
= 10026 10027
imp 726 10028
imp 609 10029
= 727 8
= 731 532
imp 10031 10032
imp 609 10033
all 10034
= 740 217
imp 737 10036
imp 628 10037
all 10038
all 10039
spec 7731 7101 7732
spec 10040 54 10041
spec 10035 9947 10042
spec 10030 20 10043
mp 609 10044 677
+ 6365 6715
= 10046 9946
+ 6518 7209
+ 55 460
= 10048 10049
imp 772 10050
imp 609 10051
= 773 8
= 777 532
imp 10053 10054
imp 609 10055
all 10056
= 786 217
imp 783 10058
imp 628 10059
all 10060
all 10061
spec 6542 6715 6543
spec 10062 54 10063
spec 10057 9946 10064
spec 10052 96 10065
mp 609 10066 677
spec 825 111 848
mp 609 10068 677
mp 818 10069 861
mp 10047 10067 10070
mp 10025 10045 10071
mp 9993 10023 10072
mp 9959 9991 10073
= 9 9956
= 9935 9954
= 9891 3854
+ 3854 0
= 9892 10078
imp 878 10079
imp 10077 10080
= 9904 8
= 9905 11
imp 5668 10083
imp 10082 10084
all 10085
+ 6337 265
= 10087 8
+ 10087 20
= 10089 11
imp 187 10090
imp 10088 10091
all 10092
all 10093
spec 194 9935 261
spec 10094 9 10095
spec 10086 9954 10096
spec 10081 9956 10097
= 9891 0
+ 8094 6945
+ 8093 6944
= 10101 9953
+ 8099 1846
= 10103 3853
+ 8102 6953
= 10105 9960
imp 10104 10106
imp 609 10107
+ 8108 1857
= 10109 8
+ 8111 1924
= 10111 532
imp 10110 10112
imp 609 10113
all 10114
+ 8118 1871
= 10116 8
+ 8121 1932
= 10118 217
imp 10117 10119
imp 628 10120
all 10121
all 10122
spec 8139 6944 8140
spec 10123 54 10124
spec 10115 9953 10125
spec 10108 0 10126
mp 609 10127 677
+ 8092 6717
= 10129 6367
+ 8098 1845
= 10131 470
+ 8150 6993
= 10133 9994
imp 10132 10134
imp 912 10135
+ 8107 1856
= 10137 8
+ 8157 1969
= 10139 938
imp 10138 10140
imp 912 10141
all 10142
+ 8117 1870
= 10144 8
+ 8165 1977
= 10146 217
imp 10145 10147
imp 943 10148
all 10149
all 10150
spec 8181 6717 8182
spec 10151 1 10152
spec 10143 6367 10153
spec 10136 8 10154
mp 912 10155 989
+ 6721 6716
= 10157 6366
+ 4586 1515
= 10159 469
+ 8192 6820
= 10161 6482
imp 10160 10162
imp 609 10163
+ 4595 1529
= 10165 8
+ 8199 2014
= 10167 532
imp 10166 10168
imp 609 10169
all 10170
+ 4607 1546
= 10172 8
+ 8207 2022
= 10174 217
imp 10173 10175
imp 628 10176
all 10177
all 10178
spec 8223 6716 8224
spec 10179 54 10180
spec 10171 6366 10181
spec 10164 20 10182
mp 609 10183 677
+ 6720 6715
= 10185 6365
+ 6861 6860
= 10187 6518
imp 1121 10188
imp 488 10189
= 1122 8
+ 4780 1744
= 10192 532
imp 10191 10193
imp 488 10194
all 10195
+ 4785 1752
= 10197 217
imp 1130 10198
imp 537 10199
all 10200
all 10201
spec 8251 6715 8252
spec 10202 54 10203
spec 10196 6365 10204
spec 10190 96 10205
mp 488 10206 604
spec 1168 111 1191
mp 609 10208 677
mp 1163 10209 1202
mp 10186 10207 10210
mp 10158 10184 10211
mp 10130 10156 10212
mp 10102 10128 10213
= 9891 8265
imp 5672 10215
imp 8264 10216
= 9904 11
imp 2138 10218
imp 8269 10219
all 10220
spec 8280 394 8281
spec 10221 8094 10222
spec 10217 6945 10223
mp 8262 10224 8761
mp 7079 10225 7332
subst 10099 10100 9954 10214 10226
mp 10076 10098 10227
+ 7104 6947
+ 7103 6946
= 10230 9955
+ 7112 6954
= 10232 9961
imp 5712 10233
imp 912 10234
= 5713 8
= 5715 938
imp 10236 10237
imp 912 10238
all 10239
= 5721 217
imp 5720 10241
imp 943 10242
all 10243
all 10244
spec 7136 6946 7137
spec 10245 1 10246
spec 10240 9955 10247
spec 10235 0 10248
mp 912 10249 989
+ 7102 6584
= 10251 7102
+ 7145 6994
= 10253 9995
imp 3205 10254
imp 488 10255
= 3206 8
= 5739 532
imp 10257 10258
imp 488 10259
all 10260
= 5743 217
imp 3213 10262
imp 537 10263
all 10264
all 10265
spec 7843 6584 7844
spec 10266 54 10267
spec 10261 7102 10268
spec 10256 8 10269
mp 488 10270 604
+ 7178 6658
= 10272 7178
imp 3233 10273
imp 912 10274
= 3236 938
imp 8603 10276
imp 912 10277
all 10278
= 3242 217
imp 3241 10280
imp 943 10281
all 10282
all 10283
spec 7202 6376 7203
spec 10284 1 10285
spec 10279 7101 10286
spec 10275 20 10287
mp 912 10288 989
mp 8598 10289 8647
mp 10252 10271 10290
mp 10231 10250 10291
= 2386 7243
imp 187 10293
imp 2396 10294
spec 5152 7104 5153
spec 10295 6947 10296
mp 7242 10297 7267
mp 7078 10298 7386
subst 5094 10229 9956 10292 10299
subst 878 3126 9956 10300 5159
mp 10075 10228 10301
subst 9952 9957 9950 10074 10302
refl 9936
law 10304
subst 9951 9936 9950 10303 10305
+ 9950 7647
+ 9949 6585
= 10308 9949
+ 9963 7651
= 10310 9963
imp 3405 10311
imp 609 10312
= 3406 8
= 3408 532
imp 10314 10315
imp 609 10316
all 10317
= 3415 217
imp 3413 10319
imp 628 10320
all 10321
all 10322
+ 3371 96
= 10324 8
+ 3422 642
= 10326 217
imp 10325 10327
imp 628 10328
all 10329
all 10330
all 10331
spec 658 9949 671
spec 10332 6585 10333
spec 10323 54 10334
spec 10318 9949 10335
spec 10313 0 10336
mp 609 10337 677
+ 9948 6584
= 10339 9948
+ 9997 6633
= 10341 9997
imp 3446 10342
imp 609 10343
= 3447 8
= 3449 532
imp 10345 10346
imp 609 10347
all 10348
= 3456 217
imp 3454 10350
imp 628 10351
all 10352
all 10353
+ 3370 96
= 10355 8
+ 3463 642
= 10357 217
imp 10356 10358
imp 628 10359
all 10360
all 10361
all 10362
spec 658 9948 671
spec 10363 6584 10364
spec 10354 54 10365
spec 10349 9948 10366
spec 10344 8 10367
mp 609 10368 677
+ 9947 6376
= 10370 9947
+ 10027 6658
= 10372 10027
imp 3487 10373
imp 609 10374
= 3488 8
= 3490 532
imp 10376 10377
imp 609 10378
all 10379
= 3497 217
imp 3495 10381
imp 628 10382
all 10383
all 10384
+ 3369 96
= 10386 8
+ 3504 642
= 10388 217
imp 10387 10389
imp 628 10390
all 10391
all 10392
all 10393
spec 658 9947 671
spec 10394 6376 10395
spec 10385 54 10396
spec 10380 9947 10397
spec 10375 20 10398
mp 609 10399 677
+ 9946 6375
= 10401 9946
+ 10049 6519
= 10403 10049
imp 3528 10404
imp 609 10405
= 3529 8
= 3531 532
imp 10407 10408
imp 609 10409
all 10410
= 3538 217
imp 3536 10412
imp 628 10413
all 10414
all 10415
+ 3368 96
= 10417 8
+ 3545 642
= 10419 217
imp 10418 10420
imp 628 10421
all 10422
all 10423
all 10424
spec 658 9946 671
spec 10425 6375 10426
spec 10416 54 10427
spec 10411 9946 10428
spec 10406 96 10429
mp 609 10430 677
spec 3573 111 3596
mp 609 10432 677
mp 3569 10433 3599
mp 10402 10431 10434
mp 10371 10400 10435
mp 10340 10369 10436
mp 10309 10338 10437
= 9937 9950
= 9884 464
+ 464 0
= 9944 10441
imp 3610 10442
imp 10440 10443
= 9902 8
+ 9902 1
= 10446 11
imp 3610 10447
imp 10445 10448
all 10449
= 9922 8
+ 9922 20
= 10452 11
imp 187 10453
imp 10451 10454
all 10455
all 10456
spec 194 9937 261
spec 10457 1 10458
spec 10450 9950 10459
spec 10444 7647 10460
= 9884 0
+ 54 6355
+ 54 6304
= 10464 0
+ 7104 6369
+ 7103 6368
= 10467 9949
+ 7112 6390
= 10469 9963
imp 3670 10470
imp 488 10471
= 3671 8
= 3673 532
imp 10473 10474
imp 488 10475
all 10476
= 3679 217
imp 3678 10478
imp 537 10479
all 10480
all 10481
spec 7806 6368 7807
spec 10482 54 10483
spec 10477 9949 10484
spec 10472 0 10485
mp 488 10486 604
+ 7102 6367
= 10488 9948
+ 7145 6440
= 10490 9997
imp 3706 10491
imp 488 10492
= 3707 8
= 3709 532
imp 10494 10495
imp 488 10496
all 10497
= 3715 217
imp 3714 10499
imp 537 10500
all 10501
all 10502
spec 7843 6367 7844
spec 10503 54 10504
spec 10498 9948 10505
spec 10493 8 10506
mp 488 10507 604
+ 7101 6366
= 10509 9947
+ 7178 6482
= 10511 10027
imp 3742 10512
imp 488 10513
= 3743 8
= 3745 532
imp 10515 10516
imp 488 10517
all 10518
= 3751 217
imp 3750 10520
imp 537 10521
all 10522
all 10523
spec 7880 6366 7881
spec 10524 54 10525
spec 10519 9947 10526
spec 10514 20 10527
mp 488 10528 604
+ 6715 6365
= 10530 9946
+ 7209 6518
= 10532 10049
imp 3778 10533
imp 488 10534
= 3779 8
= 3781 532
imp 10536 10537
imp 488 10538
all 10539
= 3787 217
imp 3786 10541
imp 537 10542
all 10543
all 10544
spec 7230 6365 7231
spec 10545 54 10546
spec 10540 9946 10547
spec 10535 96 10548
mp 488 10549 604
spec 3810 111 3823
mp 488 10551 604
mp 3806 10552 3831
mp 10531 10550 10553
mp 10510 10529 10554
mp 10489 10508 10555
mp 10468 10487 10556
= 6355 6369
= 10464 7243
imp 6371 10559
imp 2396 10560
= 6321 0
+ 54 6321
= 10563 11
imp 10562 10564
imp 2380 10565
all 10566
spec 2391 6355 2392
spec 10567 7104 10568
spec 10561 6369 10569
mp 7242 10570 7267
mp 10558 10571 7643
subst 10465 10466 9950 10557 10572
spec 197 6355 261
subst 10462 10463 9950 10573 10574
mp 10439 10461 10575
mp 7741 10576 8786
subst 9945 10307 9950 10438 10577
subst 9945 9950 9936 10306 10578
mp 9942 9943 10579
intro 10580
mp 9901 9940 10581
+ 9891 0
= 10583 6303
imp 10584 83
all 10585
imp 10586 83
+ 9904 0
= 10588 6320
imp 10589 83
all 10590
imp 10591 83
+ 6320 8
= 9910 10593
imp 10594 83
all 10595
imp 10596 83
imp 5494 10597
imp 10592 10598
+ 10087 0
= 10600 6570
imp 10601 83
all 10602
imp 10603 83
+ 10089 0
+ 6570 8
= 10605 10606
imp 10607 83
all 10608
imp 10609 83
imp 92 10610
imp 10604 10611
all 10612
+ 267 266
+ 10614 229
+ 10615 0
= 10616 96
imp 10617 83
all 10618
imp 10619 83
+ 10615 20
+ 10621 0
= 10622 119
imp 10623 83
all 10624
imp 10625 83
imp 92 10626
imp 10620 10627
all 10628
all 10629
spec 128 9935 261
spec 10630 6354 10631
spec 10613 9 10632
spec 10599 20 10633
+ 6289 0
= 10635 6302
imp 10636 83
all 10637
imp 10638 83
+ 6314 0
= 10640 6319
imp 10641 83
all 10642
imp 10643 83
= 245 8
imp 10645 83
all 10646
imp 10647 83
+ 6319 8
= 10588 10649
imp 10650 83
all 10651
imp 10652 83
imp 10648 10653
imp 10644 10654
+ 6337 0
= 10656 6569
imp 10657 83
all 10658
imp 10659 83
+ 8275 0
+ 6569 8
= 10661 10662
imp 10663 83
all 10664
imp 10665 83
imp 92 10666
imp 10660 10667
all 10668
+ 10614 0
= 10670 96
imp 10671 83
all 10672
imp 10673 83
+ 10614 20
+ 10675 0
= 10676 119
imp 10677 83
all 10678
imp 10679 83
imp 92 10680
imp 10674 10681
all 10682
all 10683
spec 128 6298 261
spec 10684 6353 10685
spec 10669 394 10686
spec 10655 0 10687
+ 6263 0
= 10689 244
imp 10690 83
all 10691
imp 10692 83
= 2489 5084
imp 10694 83
all 10695
imp 10696 83
= 253 263
imp 10698 83
all 10699
imp 10700 83
= 8899 8
imp 10702 83
all 10703
imp 10704 83
+ 263 8
= 10640 10706
imp 10707 83
all 10708
imp 10709 83
imp 10705 10710
imp 10701 10711
= 5407 266
imp 10713 83
all 10714
imp 10715 83
+ 8501 0
+ 266 8
= 10717 10718
imp 10719 83
all 10720
imp 10721 83
imp 92 10722
imp 10716 10723
all 10724
= 9849 96
imp 10726 83
all 10727
imp 10728 83
+ 267 20
+ 10730 0
= 10731 119
imp 10732 83
all 10733
imp 10734 83
imp 92 10735
imp 10729 10736
all 10737
all 10738
spec 128 111 261
spec 10739 6263 10740
spec 10725 131 10741
spec 10712 317 10742
= 111 6263
spec 6183 6263 6184
= 0 5084
refl 6263
law 10747
subst 10746 6263 111 261 10748
mp 10744 10745 10749
mp 10697 10743 10750
imp 8490 10705
spec 94 131 261
spec 10752 317 10753
mp 6273 10754 261
mp 10693 10751 10755
mp 10639 10688 10756
mp 5500 10757 261
mp 10587 10634 10758
mp 6257 10759 261
mp 9897 10582 10760
mp 9889 9890 10761
intro 10762
mp 9880 9883 10763
intro 10764
intro 10765
intro 10766
gen 10767
gen 10768
gen 10769
gen 10770
gen 10771
spec 9879 228 10772
spec 9873 206 10773
spec 9867 207 10774
spec 9857 111 10775
spec 9844 96 10776
mp 6220 10777 261
mp 264 10778 261
mp 234 10779 261
mp 257 261 10780
mp 258 9837 10781
intro 10782
mp 234 261 261
mp 236 10783 10784
mp 187 261 10785
intro 10786
mp 260 9013 10787
intro 10788
dne 10789
intro 10790
imp 259 83
imp 252 10792
mp 259 261 261
intro 10794
intro 10795
mp 10793 261 10796
intro 10797
dne 10798
mp 259 10791 10799
intro 10800
mp 252 261 261
intro 10802
intro 10803
mp 10793 261 10804
intro 10805
dne 10806
mp 252 10801 10807
intro 10808
imp 243 83
imp 237 10810
mp 243 261 261
intro 10812
intro 10813
mp 10811 261 10814
intro 10815
dne 10816
mp 243 10809 10817
intro 10818
mp 237 261 261
intro 10820
intro 10821
mp 10811 261 10822
intro 10823
dne 10824
mp 237 10819 10825
intro 10826
intro 10827
intro 10828
intro 10829
intro 10830
gen 10831
gen 10832
gen 10833
gen 10834
gen 10835
gen 10836
gen 10837
gen 10838
intro 10839
* 228 8
+ 10841 207
* 206 8
+ 10843 111
+ 10842 10844
= 10845 0
* 208 0
+ 10847 210
+ 228 206
* 10849 8
+ 207 111
+ 10850 10851
= 10852 0
+ 70 210
* 96 8
+ 10855 10851
+ 10855 0
= 10856 10857
refl 10854
law 10859
subst 10858 210 8 261 10860
+ 64 10851
= 10852 10862
refl 10848
law 10864
subst 10863 208 20 261 10865
subst 10853 10854 217 10861 10866
* 0 207
* 0 206
+ 96 111
+ 10869 10870
+ 10868 10871
= 0 10852
+ 10868 10869
+ 10874 10870
* 8 206
* 8 228
+ 10876 10877
+ 10878 0
+ 10877 0
+ 10876 10880
= 10879 10881
* 20 228
+ 10883 8
+ 10884 0
+ 10883 11
= 10885 10886
all 10887
spec 26 10868 261
spec 10888 10869 10889
spec 10882 10870 10890
+ 10874 210
+ 10878 10851
= 10893 10879
+ 0 207
= 2489 10895
spec 18 111 261
spec 10896 96 10897
refl 10892
law 10899
subst 10894 210 10870 10898 10900
+ 0 10851
= 10852 10902
= 10850 0
+ 207 206
* 10905 0
+ 206 228
* 10907 8
= 10908 0
+ 214 212
+ 10843 10841
= 10911 0
+ 10868 212
+ 10876 10841
+ 10876 0
= 10914 10915
* 228 0
* 0 228
= 10917 10918
spec 66 206 261
spec 10919 0 10920
refl 10913
law 10922
subst 10916 212 10869 10921 10923
+ 0 10841
= 10911 10925
= 212 10869
spec 66 207 261
spec 10927 0 10928
refl 10910
law 10930
subst 10926 214 10868 10929 10931
subst 10912 10913 10874 10924 10932
* 10907 0
+ 212 10917
= 10934 10935
* 8926 0
+ 10917 59
= 10937 10938
all 10939
spec 80 207 261
spec 10940 206 10941
spec 10936 0 10942
subst 10909 10910 10874 10933 10943
= 10850 64
+ 0 228
= 5407 10946
spec 18 206 261
spec 10947 207 10948
refl 10847
law 10950
subst 10945 208 10905 10949 10951
subst 10904 10906 10874 10944 10952
subst 10903 10847 10874 10953 10865
subst 10853 10892 10875 10901 10954
subst 10853 10875 10872 10891 10955
subst 10873 10848 10872 10956 10865
+ 10869 111
+ 10868 96
+ 10958 10959
+ 10877 207
+ 10876 111
+ 10961 10962
= 10963 0
+ 10868 10870
+ 10869 10965
+ 10877 10915
= 10967 10881
* 20 267
+ 10969 11
+ 10969 0
+ 8 10971
= 10970 10972
all 10973
spec 37 10869 261
spec 10974 10868 10975
spec 10968 10870 10976
+ 111 10959
+ 10869 10978
+ 207 10962
+ 10877 10980
= 10981 10880
= 10980 0
+ 10868 210
+ 10876 10851
= 10985 10915
refl 10984
law 10987
subst 10986 210 10870 10898 10988
+ 207 10915
+ 10876 2489
= 10990 10991
+ 206 11
+ 8 253
= 10993 10994
all 10995
spec 37 111 261
spec 10996 10868 10997
spec 10992 96 10998
subst 10983 10984 10965 10989 10999
refl 10979
law 11001
subst 10982 10978 10965 11000 11002
+ 10961 0
+ 10877 2489
= 11004 11005
+ 10969 8
+ 11007 0
= 11008 10970
all 11009
spec 26 10869 261
spec 11010 111 11011
spec 11006 10959 11012
subst 10964 10979 10966 11003 11013
subst 10964 10966 10872 10977 11014
+ 10958 215
+ 10961 10844
= 11017 11004
+ 0 111
= 10844 11019
refl 215
law 11021
subst 11020 214 10868 10929 11022
refl 11016
law 11024
subst 11018 215 10959 11023 11025
+ 0 10844
= 10845 11027
= 10842 10895
refl 213
law 11030
subst 11029 212 10869 10921 11031
refl 216
law 11033
subst 11028 213 10958 11032 11034
subst 10846 11016 10960 11026 11035
subst 10846 10960 10872 11015 11036
subst 10846 10872 10848 10957 11037
subst 10846 10848 217 10867 11038
intro 11039
intro 11040
gen 11041
gen 11042
gen 11043
gen 11044
gen 11045
gen 11046
gen 11047
mp 227 10840 11048
intro 11049
+ 475 8
= 0 11051
= 11051 0
spec 6 0 261
= 11051 16
refl 200
law 11056
subst 11055 199 1 2527 11057
subst 11053 5 0 11054 11058
subst 11052 200 0 11059 11057
subst 187 0 200 11060 261
intro 11061
gen 11062
gen 11063
gen 11064
mp 205 11050 11065
intro 11066
spec 18 0 261
spec 17 54 11068
= 0 250
= 250 0
s 2
s 3079
= 11073 147
refl 11072
law 11075
subst 11074 2 0 3305 11076
addS 0 1
law 11078
subst 11071 11072 147 11077 11079
refl 3827
law 11081
subst 11070 3827 147 11080 11082
subst 872 3827 196 11069 11083
gen 11084
mp 198 11067 11085
intro 11086
= 210 0
+ 8 20
+ 20 96
= 11090 28
refl 11089
law 11092
subst 11091 20 0 261 11093
+ 0 96
= 210 11095
refl 188
law 11097
subst 11096 96 8 261 11098
subst 11088 11089 11 11094 11099
intro 11100
intro 11101
gen 11102
gen 11103
gen 11104
gen 11105
mp 195 11087 11106
intro 11107
imp 158 83
spec 180 0 261
spec 179 8 11110
mp 11109 11111 261
mp 166 261 11112
intro 11113
dne 11114
intro 11115
gen 11116
gen 11117
mp 185 11108 11118
intro 11119
= 0 8
imp 11121 83
spec 169 0 261
spec 168 8 11123
imp 105 83
imp 11125 344
spec 160 8 261
spec 11126 0 11127
mp 154 11128 261
mp 158 11124 11129
spec 9594 0 9595
refl 0
law 11132
subst 11121 0 8 261 11133
mp 88 11131 11134
mp 92 261 11135
intro 11136
mp 11122 11130 11137
intro 11138
gen 11139
gen 11140
mp 181 11120 11141
intro 11142
= 131 20
imp 11144 83
all 11145
imp 11146 83
spec 143 8 261
= 5490 20
imp 11149 83
all 11150
imp 11151 83
imp 92 5494
imp 11152 11153
= 5496 20
imp 11155 83
all 11156
imp 11157 83
imp 92 5500
imp 11158 11159
all 11160
spec 109 9 261
spec 11161 0 11162
spec 11154 8 11163
imp 187 83
imp 11165 5494
imp 105 11166
spec 169 8 261
spec 11167 0 11168
mp 92 11169 261
mp 162 11170 261
mp 166 11164 11171
mp 158 11172 261
mp 11147 11148 11173
intro 11174
dne 11175
intro 11176
intro 11177
gen 11178
gen 11179
mp 174 11143 11180
intro 11181
spec 152 0 261
mp 146 11183 261
= 5496 96
imp 11185 83
all 11186
imp 11187 83
spec 11186 0 261
+ 317 8
= 11190 0
= 0 117
refl 119
law 11193
subst 11192 119 20 261 11194
subst 6175 20 119 11195 6177
= 11190 112
subst 9804 8 147 261 9806
+ 54 11095
+ 96 147
+ 111 9
= 0 11201
= 11201 0
+ 96 196
+ 111 3126
= 11205 0
+ 54 97
+ 111 8
+ 54 11208
= 11209 196
= 112 11019
spec 18 96 261
spec 11211 0 11212
refl 11207
law 11214
subst 11210 97 11095 11213 11215
+ 111 196
+ 54 112
= 11217 11218
+ 207 11
+ 8 2489
= 11220 11221
all 11222
spec 37 96 261
spec 11223 54 11224
spec 11219 0 11225
subst 11206 11207 11199 11216 11226
= 11201 112
refl 11200
law 11229
subst 11228 147 196 11084 11230
subst 11203 11204 11199 11227 11231
subst 11202 11200 11199 11232 11230
+ 1179 0
+ 2139 8
= 11235 0
+ 2139 0
= 11237 11218
+ 3126 0
+ 54 11
= 11239 11240
all 11241
spec 26 54 261
spec 11242 96 11243
spec 11238 0 11244
subst 11236 11207 11199 11216 11245
= 11190 16
spec 11211 54 11212
= 0 886
s 2578
s 2484
= 11251 147
refl 11250
law 11253
subst 11252 2578 96 2580 11254
addS 96 1
law 11256
subst 9307 11250 394 11255 11257
refl 405
law 11259
subst 11249 405 394 11258 11260
subst 5672 405 1179 11248 11261
refl 5490
law 11263
subst 11247 394 1179 11262 11264
subst 11191 11234 11199 11246 11265
subst 11191 11199 11200 11233 11266
subst 11197 147 8 11198 11267
subst 11191 119 20 11196 11268
mp 11149 11189 11269
intro 11270
mp 11188 261 11271
intro 11272
gen 11273
mp 150 11184 11274
intro 11275
dne 11276
mp 11152 261 11277
intro 11278
= 96 97
subst 11121 0 1 261 11133
= 0 2578
refl 2743
law 11283
subst 11282 2743 20 2745 11284
subst 11280 1 0 11281 11285
subst 273 28 8 261 11286
mp 40 261 11287
intro 11288
dne 11289
mp 11152 261 11290
intro 11291
mp 146 11279 11292
intro 11293
dne 11294
mp 11152 261 11295
intro 11296
gen 11297
mp 91 261 11298
intro 11299
dne 11300
intro 11301
intro 11302
gen 11303
gen 11304
mp 170 11182 11305
intro 11306
= 11 130
imp 11308 83
all 11309
imp 11310 83
imp 182 11311
all 11312
imp 160 11313
all 11314
imp 86 83
= 11 1
imp 11317 83
all 11318
imp 11319 83
imp 11316 11320
all 11321
ind 160
spec 86 0 261
mp 86 261 11324
intro 11325
dne 11326
intro 11327
gen 11328
mp 11322 11323 11329
= 28 394
imp 11331 83
all 11332
imp 11333 83
= 11 317
imp 11335 83
all 11336
imp 11337 83
spec 137 0 261
spec 136 20 11339
imp 6281 352
spec 11341 0 261
= 5496 9
imp 11343 83
all 11344
imp 11345 83
imp 348 11346
spec 137 20 261
spec 11347 0 11348
mp 105 11349 261
subst 5500 147 8 11198 11350
mp 11152 261 11351
intro 11352
mp 11125 11342 11353
mp 344 11340 11354
subst 11338 147 8 11198 11355
mp 11334 261 11356
intro 11357
gen 11358
mp 150 11184 11359
intro 11360
dne 11361
mp 11311 261 11362
intro 11363
= 11 394
imp 11365 83
all 11366
imp 11367 83
spec 86 9 261
subst 11368 1 0 11281 11369
mp 11311 261 11370
intro 11371
mp 146 11364 11372
intro 11373
dne 11374
intro 11375
gen 11376
intro 11377
gen 11378
mp 11315 11330 11379
mp 161 11307 11380
intro 11381
= 147 1
imp 11383 83
= 9 147
imp 11385 83
all 11386
imp 11387 83
imp 11384 11388
imp 152 11389
all 11390
imp 5205 83
= 1 147
imp 11393 83
all 11394
imp 11395 83
imp 11392 11396
ind 152
mp 5205 261 5211
intro 11399
dne 11400
intro 11401
mp 11397 11398 11402
= 147 147
spec 11386 0 261
refl 147
law 11406
mp 11404 11405 11407
intro 11408
intro 11409
intro 11410
gen 11411
mp 11391 11403 11412
mp 153 11382 11413
intro 11414
nz 0
law 11416
+ 8 147
= 11418 3079
+ 0 9
= 11420 2
= 9 1
imp 11421 11422
+ 0 130
= 11424 16
= 130 8
imp 11425 11426
all 11427
spec 49 147 261
spec 11428 1 11429
spec 11423 8 11430
+ 20 9
= 11432 0
= 0 2743
refl 3079
law 11435
subst 11434 3079 8 3081 11436
subst 4821 8 3079 11437 261
+ 54 16
+ 2386 8
= 11440 0
+ 54 21
= 11442 196
= 28 45
spec 18 8 261
spec 11444 0 11445
refl 11240
law 11447
subst 11443 11 16 11446 11448
+ 2386 0
+ 54 28
= 11450 11451
spec 11242 8 11243
spec 11452 0 11453
subst 11441 11240 11439 11449 11454
= 364 16
spec 11444 54 11445
s 2743
= 11458 147
refl 11073
law 11460
subst 11459 3079 8 3081 11461
addS 8 1
law 11463
subst 1213 11073 9 11462 11464
subst 6186 250 9 11465 6188
subst 878 250 3126 11457 11466
subst 11456 9 3126 11467 5467
subst 4821 11239 11439 11455 11468
subst 5465 10 11439 11469 5467
+ 8 196
+ 20 3126
= 11472 0
+ 20 196
= 11474 11451
+ 96 11
+ 8 97
= 11476 11477
all 11478
spec 37 8 261
spec 11479 54 11480
spec 11475 0 11481
subst 11473 11240 11439 11449 11482
= 11432 28
refl 11418
law 11485
subst 11484 147 196 11084 11486
subst 11433 11471 11439 11483 11487
subst 11433 11439 10 11470 11488
subst 11433 10 3079 11438 11489
mp 11419 11431 11490
mp 11383 11417 11491
mp 83 261 11492
intro 11493
gen 11494
mp 141 261 11495
intro 11496
dne 11497
intro 11498
gen 11499
mp 144 11415 11500
intro 11501
= 5490 130
imp 11503 83
all 11504
imp 11505 83
spec 11504 0 261
= 6263 147
= 0 119
refl 28
law 11510
subst 11509 28 8 261 11511
subst 9804 8 28 11512 9806
+ 54 45
s 28
s 119
= 0 11516
= 11516 0
+ 45 54
+ 8 96
+ 11520 54
= 11521 0
+ 0 2386
= 11471 11240
spec 37 0 261
spec 36 54 11525
spec 11524 20 11526
+ 0 235
+ 8 405
= 11529 11
= 97 11095
spec 18 20 261
spec 11531 54 11532
refl 11528
law 11534
subst 11530 235 2386 11533 11535
+ 11520 0
= 11537 11477
spec 26 0 261
spec 25 20 11539
spec 11538 54 11540
subst 11522 11528 11523 11536 11541
subst 11522 11523 11514 11527 11542
s 45
= 0 11521
+ 45 1
s 11546
+ 11520 1
s 11548
= 11549 147
add0 45
law 11551
refl 11547
law 11553
subst 11550 11546 45 11552 11554
addS 45 1
law 11556
subst 11522 11547 11544 11555 11557
refl 11519
law 11559
subst 11545 11519 11544 11558 11560
= 11516 147
spec 11531 0 11532
refl 11515
law 11564
subst 11562 28 45 11563 11565
subst 11518 11544 11519 11561 11566
subst 11518 11519 11514 11543 11567
subst 11517 11515 11514 11568 11565
+ 1179 8
= 11570 0
+ 54 119
= 11572 196
refl 11451
law 11574
subst 11573 28 45 11563 11575
= 11234 11207
spec 11242 20 11243
spec 11577 0 11578
subst 11571 11451 11514 11576 11579
= 6263 16
= 11250 147
refl 11458
law 11583
subst 11582 2743 20 2745 11584
addS 20 1
law 11586
subst 1219 11458 130 11585 11587
subst 9796 235 130 11588 9798
subst 5668 235 2386 11533 11589
subst 11581 130 2386 11590 8968
subst 8490 11450 11514 11580 11591
subst 8490 11514 11515 11569 11592
subst 11508 28 8 11513 11593
mp 132 11507 11594
intro 11595
mp 11506 261 11596
intro 11597
gen 11598
mp 91 261 11599
intro 11600
dne 11601
intro 11602
gen 11603
gen 11604
mp 138 11502 11605
intro 11606
+ 207 96
+ 11608 0
= 11609 117
imp 11610 83
all 11611
imp 11612 83
+ 206 111
+ 11614 0
= 11615 11608
imp 11616 83
all 11617
imp 11618 83
+ 11608 11
= 11620 117
spec 11617 11 261
+ 11614 21
= 11623 11095
+ 207 8
= 0 207
+ 206 20
= 0 11627
refl 11625
law 11629
subst 11628 11625 111 261 11630
refl 111
law 11632
subst 11626 111 11625 11631 11633
+ 11627 0
= 11623 11635
= 0 11208
refl 97
law 11638
subst 11637 97 20 261 11639
subst 6175 20 97 11640 6177
= 11623 0
+ 96 207
+ 8 11643
+ 0 11644
+ 11625 97
+ 11627 11208
= 0 11647
= 11647 0
+ 8 207
+ 11650 11095
+ 20 206
+ 8 111
+ 11652 11653
= 11654 0
+ 0 11643
+ 8 11656
spec 11479 0 11480
spec 35 11643 11658
+ 207 11095
+ 8 11660
+ 206 11653
+ 20 11662
= 11663 28
= 11662 0
+ 0 11608
+ 8 11614
= 11667 11
+ 0 206
= 253 11669
spec 18 207 261
spec 11670 96 11671
refl 11666
law 11673
subst 11668 11608 11643 11672 11674
+ 228 11
+ 8 5407
= 11676 11677
all 11678
spec 37 207 261
spec 11679 0 11680
spec 10995 96 11681
subst 11665 11666 11656 11675 11682
refl 11661
law 11684
subst 11664 11660 11656 11683 11685
+ 11652 0
+ 20 253
= 11687 11688
+ 119 0
= 11690 11476
all 11691
spec 26 8 261
spec 11692 207 11693
spec 11689 11095 11694
subst 11655 11661 11657 11686 11695
subst 11655 11657 11645 11659 11696
+ 11650 97
+ 11652 11208
= 11699 11687
refl 11698
law 11701
subst 11700 97 11095 11213 11702
+ 0 11208
= 11647 11704
spec 11670 8 11671
refl 11646
law 11707
subst 11705 11625 11650 11706 11708
subst 11649 11698 11651 11703 11709
subst 11649 11651 11645 11697 11710
subst 11648 11646 11645 11711 11708
+ 11643 16
+ 111 206
+ 11714 11089
= 11715 0
+ 0 11650
+ 96 11717
+ 8 11652
+ 111 11719
= 11720 0
+ 96 11650
+ 0 11722
+ 111 11652
+ 8 11724
= 11725 11
+ 111 28
+ 20 112
= 11727 11728
spec 11223 8 11224
spec 11729 207 11730
refl 11723
law 11732
subst 11726 11722 11644 11731 11733
+ 111 11
+ 8 112
= 11735 11736
spec 11223 0 11224
spec 11737 11650 11738
subst 11721 11723 11645 11734 11739
+ 207 16
+ 96 11741
+ 206 11089
+ 111 11743
= 11744 112
= 11743 0
+ 0 11625
+ 8 11627
= 11748 11
refl 11747
law 11750
subst 11749 11625 11650 11706 11751
spec 10995 8 11681
subst 11746 11747 11717 11752 11753
refl 11742
law 11755
subst 11745 11741 11717 11754 11756
+ 11714 0
+ 111 253
= 11758 11759
+ 11625 0
= 11761 11220
all 11762
spec 26 96 261
spec 11763 207 11764
spec 11760 16 11765
subst 11716 11742 11718 11757 11766
subst 11716 11718 11645 11740 11767
+ 11643 11
+ 11714 21
= 11770 11758
refl 11769
law 11772
subst 11771 11 16 11446 11773
+ 0 21
= 11623 11775
refl 11620
law 11777
subst 11776 11608 11643 11672 11778
subst 11642 11769 11713 11774 11779
subst 11642 11713 11645 11768 11780
subst 11642 11645 11646 11712 11781
subst 11636 97 20 11641 11782
subst 11624 11625 111 11634 11783
mp 11621 11622 11784
intro 11785
mp 11619 261 11786
intro 11787
gen 11788
mp 100 261 11789
intro 11790
dne 11791
mp 11613 261 11792
intro 11793
gen 11794
mp 115 261 11795
intro 11796
dne 11797
intro 11798
intro 11799
gen 11800
gen 11801
gen 11802
gen 11803
mp 129 11607 11804
intro 11805
= 112 20
imp 11807 83
all 11808
imp 11809 83
= 2489 96
imp 11811 83
all 11812
imp 11813 83
= 11735 20
spec 11812 11 261
+ 207 21
= 11817 0
= 11817 16
= 0 111
= 0 9439
refl 11208
law 11822
subst 11821 11208 96 261 11823
refl 96
law 11825
subst 11820 96 11208 11824 11826
+ 0 11653
+ 11208 0
+ 9439 8
= 0 11830
= 11830 0
+ 11653 0
+ 20 207
+ 11834 8
= 11835 0
+ 8 11019
spec 35 111 11658
+ 20 11625
= 11839 28
spec 10896 0 10897
refl 11736
law 11842
subst 11840 112 11019 11841 11843
+ 11834 0
+ 20 2489
= 11845 11846
spec 11692 111 11693
spec 11847 0 11848
subst 11836 11736 11837 11844 11849
subst 11836 11837 11828 11838 11850
= 11830 16
spec 10896 8 10897
refl 11829
law 11854
subst 11852 11208 11653 11853 11855
subst 11832 11833 11828 11851 11856
subst 11831 11829 11828 11857 11855
+ 111 16
+ 207 11089
= 11860 0
+ 8 9439
= 11862 11
refl 11704
law 11864
subst 11863 11208 11653 11853 11865
spec 10996 0 10997
spec 11222 8 11867
subst 11861 11704 11828 11866 11868
= 11817 2489
refl 11735
law 11871
subst 11870 11 16 11446 11872
subst 11818 11859 11828 11869 11873
subst 11818 11828 11829 11858 11874
subst 11819 11208 96 11827 11875
subst 11818 97 20 11641 11876
mp 11815 11816 11877
intro 11878
mp 11814 261 11879
intro 11880
gen 11881
mp 100 261 11882
intro 11883
dne 11884
mp 11810 261 11885
intro 11886
gen 11887
mp 100 261 11888
intro 11889
dne 11890
intro 11891
intro 11892
gen 11893
gen 11894
gen 11895
mp 110 11806 11896
intro 11897
= 3079 0
spec 90 1 261
= 2743 0
subst 11901 8 0 261 3081
mp 11899 11900 11902
intro 11903
intro 11904
gen 11905
gen 11906
mp 95 11898 11907
intro 11908
spec 84 0 261
mp 6 11910 11054
intro 11911
gen 11912
mp 87 11909 11913
intro 11914
* 188 8
= 11916 0
* 0 21
* 8 188
= 11919 0
* 0 20
+ 11921 64
* 8 96
* 8 20
+ 11923 11924
= 11925 0
+ 70 64
+ 10855 11924
= 11928 10857
spec 66 0 261
spec 65 8 11930
refl 11927
law 11932
subst 11929 64 59 11931 11933
+ 0 11924
= 11925 11935
spec 65 20 11930
refl 11922
law 11938
subst 11936 11921 70 11937 11939
subst 11926 11927 77 11934 11940
* 8 97
+ 11923 59
= 11942 11943
spec 74 0 261
spec 73 20 11945
spec 11944 8 11946
subst 11920 11922 77 11941 11947
* 188 0
* 0 188
= 11949 11950
spec 66 21 261
spec 11951 0 11952
subst 11917 11918 77 11948 11953
gen 11954
gen 11955
gen 11956
mp 81 11915 11957
intro 11958
* 20 11418
* 20 147
+ 69 11961
= 11960 11962
imp 72 11963
all 11964
* 8 2
* 8 1
+ 59 11967
= 11966 11968
ind 72
* 20 3079
= 11971 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 11975 11976
* 20 1
= 0 11978
mul0 8
law 11980
refl 11967
law 11982
subst 11979 11967 1 11981 11983
refl 11974
law 11985
subst 11977 1 11967 11984 11986
= 0 11975
add0 59
law 11989
subst 11988 11974 59 11990 11986
subst 11973 11974 11968 11987 11991
= 11971 70
refl 11966
law 11994
subst 11993 2 0 3305 11995
subst 11972 59 11968 11992 11996
mp 11969 11970 11997
* 96 11432
= 11999 0
* 20 12
s 21
* 96 12002
= 12003 0
+ 68 20
* 96 21
+ 12006 96
= 12007 0
+ 71 20
* 96 20
+ 12010 10855
+ 12011 96
= 12012 0
+ 70 20
+ 69 12014
+ 10855 96
+ 12010 12016
+ 12010 0
= 12017 12018
* 96 9
= 0 12020
mulS 20 0
law 12022
refl 11961
law 12024
subst 12021 11961 12014 12023 12025
refl 12015
law 12027
subst 12019 12014 11961 12026 12028
+ 12011 0
+ 12010 10857
= 12030 12031
* 111 96
+ 12033 8
+ 12034 0
+ 12033 11
= 12035 12036
all 12037
spec 26 69 261
spec 12038 70 12039
spec 12032 20 12040
subst 12013 12015 11962 12029 12041
= 12007 11095
refl 12005
law 12044
subst 12043 68 71 261 12045
subst 12008 12009 11962 12042 12046
mulS 20 11
law 12048
subst 12004 12005 11962 12047 12049
* 96 0
= 11999 12051
addS 8 0
law 12053
refl 11960
law 12055
subst 12052 11418 12 12054 12056
subst 12000 12001 11962 12050 12057
intro 12058
gen 12059
mp 11965 11998 12060
gen 12061
gen 12062
mp 75 11959 12063
intro 12064
* 8 147
* 147 8
= 12066 12067
imp 65 12068
all 12069
* 0 1
= 12071 51
ind 65
= 11967 0
= 0 474
refl 51
law 12076
subst 12075 51 1 2549 12077
mul0 0
law 12079
subst 12074 1 51 12078 12080
mp 12072 12073 12081
* 20 9
= 12083 0
+ 59 8
+ 69 20
= 12086 0
+ 64 8
* 9 20
= 0 12089
spec 62 0 261
spec 61 8 12091
refl 12067
law 12093
subst 12090 12067 12088 12092 12094
= 12086 45
refl 12085
law 12097
subst 12096 59 64 261 12098
subst 12087 12088 12067 12095 12099
mulS 8 0
law 12101
subst 12084 12085 12067 12100 12102
intro 12103
gen 12104
mp 12070 12082 12105
gen 12106
mp 67 12065 12107
intro 12108
* 9 147
+ 12066 147
= 12110 12111
imp 61 12112
all 12113
* 147 1
+ 12071 1
= 12115 12116
ind 61
* 9 1
= 12119 0
+ 11967 1
= 0 12121
add0 12071
law 12123
refl 12116
law 12125
subst 12122 12116 12071 12124 12126
= 0 11967
refl 12071
law 12129
subst 12128 12071 1 12080 12130
subst 3610 12071 12116 12127 12131
mul0 147
law 12133
subst 12120 1 12116 12132 12134
mp 12117 12118 12135
* 130 9
= 12137 0
+ 58 9
* 130 8
+ 12140 130
= 12141 0
+ 60 9
+ 69 8
+ 12144 130
= 12145 0
+ 60 8
s 12147
+ 12144 20
s 12149
= 12150 0
+ 12085 0
s 12152
+ 12086 8
s 12154
= 12155 0
+ 12085 147
+ 12086 9
= 12158 11420
= 0 12083
refl 12066
law 12161
subst 12160 12066 12085 12102 12162
refl 12157
law 12164
subst 12159 12085 12066 12163 12165
= 0 12158
addS 12085 0
law 12168
subst 12167 12157 12153 12169 12165
subst 12156 12157 12111 12166 12170
= 12150 147
+ 12144 0
+ 11976 8
= 12173 12174
+ 12010 8
+ 12176 0
+ 12018 8
= 12177 12178
all 12179
spec 32 59 261
spec 12180 0 12181
spec 12175 8 12182
refl 12148
law 12184
subst 12172 12147 12152 12183 12185
subst 12151 12153 12111 12171 12186
addS 60 8
law 12188
subst 12146 12148 12111 12187 12189
= 12141 11424
refl 12139
law 12192
subst 12191 58 60 261 12193
subst 12142 12143 12111 12190 12194
mulS 9 0
law 12196
subst 12138 12139 12111 12195 12197
intro 12198
gen 12199
mp 12114 12136 12200
gen 12201
mp 63 12109 12202
intro 12203
* 54 147
= 12205 147
imp 56 12206
all 12207
* 54 1
= 12209 1
ind 56
mul0 54
law 12212
mp 12210 12211 12213
* 54 9
= 12215 0
+ 453 54
= 12217 0
s 1785
+ 453 1
s 12220
= 12221 0
s 55
s 453
= 12224 147
refl 12223
law 12226
subst 12225 55 0 261 12227
= 12221 147
add0 55
law 12230
refl 12219
law 12232
subst 12229 1785 55 12231 12233
subst 12222 12223 147 12228 12234
addS 55 1
law 12236
subst 12218 12219 147 12235 12237
mulS 54 0
law 12239
subst 12216 1164 147 12238 12240
intro 12241
gen 12242
mp 12208 12214 12243
mp 57 12204 12244
intro 12245
* 1 147
= 12247 1
imp 52 12248
all 12249
* 1 1
= 12251 1
ind 52
mul0 1
law 12254
mp 12252 12253 12255
* 1 9
= 12257 0
+ 474 1
= 12259 0
add0 51
law 12261
subst 12260 51 1 261 12262
mulS 1 0
law 12264
subst 12258 1464 1 12263 12265
intro 12266
gen 12267
mp 12250 12256 12268
mp 53 12246 12269
intro 12270
= 97 28
imp 12272 6171
= 112 11
imp 12274 3061
all 12275
spec 43 20 261
spec 12276 8 12277
spec 12273 0 12278
= 119 0
= 11520 0
spec 17 8 11068
subst 12281 16 11 12282 261
subst 12280 45 11 12283 11563
mp 39 12279 12284
intro 12285
gen 12286
gen 12287
gen 12288
mp 50 12271 12289
intro 12290
+ 20 147
= 12292 11418
imp 12293 40
imp 41 12294
all 12295
= 3079 2
imp 12297 88
ind 41
subst 11901 2 0 3305 261
subst 187 3079 0 12300 11437
intro 12301
mp 12298 12299 12302
= 11515 12
inj 28 11
law 12305
+ 96 9
= 12307 0
subst 12308 11418 12 12054 261
= 0 12307
addS 20 0
law 12311
refl 12292
law 12313
subst 12310 12292 11515 12312 12314
subst 11518 12292 12 12309 12315
mp 12304 12306 12316
mp 39 261 12317
intro 12318
intro 12319
gen 12320
mp 12296 12303 12321
gen 12322
gen 12323
mp 44 12291 12324
intro 12325
+ 96 21
= 12327 0
+ 188 8
= 12329 0
+ 11089 0
+ 11090 0
+ 20 97
= 12332 12333
spec 11692 20 11693
spec 12334 0 12335
= 12329 16
spec 11531 8 11532
refl 22
law 12339
subst 12337 21 11089 12338 12340
subst 12330 12331 34 12336 12341
= 0 12329
+ 188 0
+ 96 28
= 12344 12345
= 11829 11735
all 12347
spec 26 20 261
spec 12348 8 12349
spec 12346 0 12350
subst 12343 22 23 12351 12340
subst 12328 22 34 12342 12352
gen 12353
gen 12354
gen 12355
mp 38 12326 12356
intro 12357
+ 20 16
+ 119 20
= 0 12360
spec 12348 0 12349
spec 11691 8 12362
refl 29
law 12364
subst 12361 29 12359 12363 12365
= 12327 97
refl 23
law 12368
subst 12367 11 16 11446 12369
subst 12328 12359 29 12366 12370
subst 12330 23 29 12371 12351
gen 12372
gen 12373
gen 12374
mp 33 12358 12375
intro 12376
+ 21 147
+ 20 11418
= 12378 12379
imp 24 12380
all 12381
+ 11 1
+ 8 2
= 12383 12384
ind 24
+ 21 1
= 12387 0
= 21 28
= 0 3079
refl 2
law 12391
subst 12390 2 0 3305 12392
refl 11
law 12394
subst 12389 0 2 12393 12395
add0 11
law 12397
subst 12388 11 12384 12396 12398
mp 12385 12386 12399
+ 188 9
= 12401 0
s 22
s 12329
= 12404 0
s 23
s 12327
= 12407 0
+ 20 12
+ 96 12002
= 12410 97
= 0 11432
subst 12412 11418 12 12054 11486
refl 12409
law 12414
subst 12411 12 11418 12413 12415
= 0 12410
addS 20 11
law 12418
subst 12417 12409 12406 12419 12415
subst 12408 12409 12379 12416 12420
= 12404 147
refl 12403
law 12423
subst 12422 22 23 261 12424
subst 12405 12406 12379 12421 12425
addS 21 0
law 12427
subst 12402 12403 12379 12426 12428
intro 12429
gen 12430
mp 12382 12400 12431
gen 12432
gen 12433
mp 27 12377 12434
intro 12435
+ 147 8
= 11418 12437
imp 17 12438
all 12439
= 2 5
ind 17
= 0 3073
refl 5
law 12444
subst 12443 5 0 11054 12445
subst 11899 0 5 12446 3305
mp 12441 12442 12447
= 12002 0
s 16
+ 9 20
= 0 12451
spec 14 0 261
spec 13 8 12453
refl 12437
law 12455
subst 12452 12437 12450 12454 12456
= 12002 147
refl 12
law 12459
subst 12458 11 16 261 12460
subst 12449 12450 12437 12457 12461
subst 11433 12 12437 12462 12054
intro 12463
gen 12464
mp 12440 12448 12465
gen 12466
mp 19 12436 12467
intro 12468
+ 9 147
s 11418
= 12470 12471
imp 13 12472
all 12473
+ 147 1
= 12475 11072
ind 13
+ 9 1
= 12478 0
subst 11385 0 2 12393 11407
add0 147
law 12481
subst 12479 147 11072 12480 12482
mp 12476 12477 12483
+ 130 9
= 12485 0
s 10
s 364
= 12488 0
s 12
s 12002
= 12491 147
refl 12490
law 12493
subst 12492 12 11418 12413 12494
= 12488 147
refl 12487
law 12497
subst 12496 10 12 261 12498
subst 12489 12490 12471 12495 12499
addS 9 0
law 12501
subst 12486 12487 12471 12500 12502
intro 12503
gen 12504
mp 12474 12484 12505
gen 12506
mp 15 12469 12507
intro 12508
+ 1 147
= 12510 147
imp 6 12511
all 12512
ind 6
mp 912 12514 2493
+ 1 9
= 12516 0
s 5
s 3073
= 12519 147
refl 12518
law 12521
subst 12520 5 0 261 12522
addS 1 0
law 12524
subst 12517 12518 147 12523 12525
intro 12526
gen 12527
mp 12513 12515 12528
mp 7 12509 12529
intro 12530
gen 3305
mp 4 12531 12532"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = n0) → ((((Nat.succ n2) + n4) = (Nat.succ n0)) → ((((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = n4) → False)) → False) → ((n5 + (Nat.succ 0)) = n4)) → ((((∀ n8 : Nat, (((n4 + n8) = n1) → False)) → False) → (n5 = n4)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → ((n6 + (Nat.succ 0)) = n2)) → ((((∀ n8 : Nat, (((n2 + n8) = n3) → False)) → False) → (n6 = n2)) → False)) → False) → ((((Nat.succ n6) + n7) = n0) → (n5 = n7)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((Nat.succ n1) + n3) = n0) → ((((Nat.succ n2) + n4) = (Nat.succ n0)) → ((((∃ n8 : Nat, (((Nat.succ n1) + n8) = n4)) → ((n5 + (Nat.succ 0)) = n4)) ∧ ((∃ n8 : Nat, ((n4 + n8) = n1)) → (n5 = n4))) → ((((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → ((n6 + (Nat.succ 0)) = n2)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n3)) → (n6 = n2))) → ((((Nat.succ n6) + n7) = n0) → (n5 = n7)))))))))))))) :=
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
